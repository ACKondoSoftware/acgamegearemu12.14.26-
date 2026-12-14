#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
cat's blue gear emu 0.1 - Sega Game Gear emulator in one Python file.
[C] 1999-2026 A.C Kondo Software / Team Flames

Run:      python cats_bluegear_emu0_1.py [game.gg|game.sms|game.bin]
          (no ROM -> built-in demo cart)
          python cats_bluegear_emu0_1.py --scale 3 game.gg
Needs:    Python 3.10+ with tkinter.   Optional sound: pip install pygame-ce
Keys:     Arrows=D-Pad  Z=Button 1  X=Button 2  Enter=Start
          P=Pause  R=Reset  F5=Save state  F7=Load state  F12=Screenshot  Esc=Quit
          Ctrl/Cmd+O = open a ROM
Tests:    python cats_bluegear_emu0_1.py --selftest
          python cats_bluegear_emu0_1.py --headless 300 --shot out.png --wav out.wav [rom]

Status of 0.1: the Z80 core covers the base set, CB, DD/FD (IX/IY), DDCB and ED.
The VDP draws one whole frame at a time (no mid-frame raster effects yet).
Sound is a simple SN76489 model. Pure Python means heavy games run below full
speed; the window skips drawing when it falls behind, but the game keeps running.
"""

import sys
import os
import time
import zlib
import struct
import pickle
import argparse
import wave
from array import array

APP = "cat's blue gear emu 0.1"
COPY = "[C] 1999-2026 A.C Kondo Software / Team Flames"

CLOCK = 3579545                  # Z80 / VDP master clock, Hz
LINES = 262                      # NTSC lines per frame
CYC_LINE = 228                   # CPU cycles per line (59736 per frame)
FRAME_HZ = CLOCK / (LINES * CYC_LINE)   # ~59.92
SCR_W, SCR_H = 160, 144          # Game Gear visible window
VIS_X0, VIS_Y0 = 48, 24          # window offset inside the 256x192 map
AUDIO_RATE = 44100
SAMPLES_PER_FRAME = int(round(AUDIO_RATE / FRAME_HZ))

PVT = [0x04 if bin(i).count("1") % 2 == 0 else 0 for i in range(256)]


def _base_cycles(op):
    """Base T-states for unprefixed opcodes, not-taken values for conditionals."""
    x, y, z = op >> 6, (op >> 3) & 7, op & 7
    if x == 1:
        if op == 0x76:
            return 4
        return 7 if (y == 6 or z == 6) else 4
    if x == 2:
        return 7 if z == 6 else 4
    if x == 0:
        if z == 0:
            return (4, 4, 8, 12, 7, 7, 7, 7)[y]
        if z == 1:
            return 10 if y % 2 == 0 else 11
        if z == 2:
            return (7, 7, 7, 7, 16, 16, 13, 13)[y]
        if z == 3:
            return 6
        if z in (4, 5):
            return 11 if y == 6 else 4
        if z == 6:
            return 10 if y == 6 else 7
        return 4
    if z == 0:
        return 5
    if z == 1:
        return (10, 10, 10, 4, 10, 4, 10, 6)[y]
    if z == 2:
        return 10
    if z == 3:
        return (10, 4, 11, 11, 19, 4, 4, 4)[y]
    if z == 4:
        return 10
    if z == 5:
        return 11 if y % 2 == 0 else 17
    if z == 6:
        return 7
    return 11


BASE_T = [_base_cycles(i) for i in range(256)]
BLOCK_OPS = frozenset((0xA0, 0xA1, 0xA2, 0xA3, 0xA8, 0xA9, 0xAA, 0xAB,
                       0xB0, 0xB1, 0xB2, 0xB3, 0xB8, 0xB9, 0xBA, 0xBB))


# ---------------------------------------------------------------- Z80 core

class Z80:
    """Zilog Z80: documented set plus IX/IY forms, CB, DDCB and ED."""

    def __init__(self, bus):
        self.bus = bus
        self.rdm = bus.rd
        self.wrm = bus.wr
        self.R = [0] * 8          # B C D E H L - A   (index 6 = (HL), unused)
        self.Rs = [0] * 8         # shadow set for EXX
        self.F = 0xFF
        self.Fs = 0xFF
        self.ix = 0
        self.iy = 0
        self.sp = 0xDFF0
        self.pc = 0
        self.i = 0
        self.r = 0
        self.iff1 = 0
        self.iff2 = 0
        self.im = 0
        self.halted = False
        self.nointr = False       # set by EI: skip interrupt check once
        self.cyc = 0
        self.t = 0
        self.pfx = 0              # 0 none, 1 = IX (DD), 2 = IY (FD)
        self.memop = False        # current prefixed op uses (IX+d)
        self.ea = 0

    def reset(self):
        self.pc = 0
        self.sp = 0xDFF0
        self.F = 0xFF
        self.R[7] = 0xFF
        self.iff1 = self.iff2 = 0
        self.im = 0
        self.halted = False
        self.nointr = False

    # -- fetch / memory helpers
    def fetch(self):
        v = self.rdm(self.pc)
        self.pc = (self.pc + 1) & 0xFFFF
        return v

    def fetch16(self):
        lo = self.fetch()
        return lo | (self.fetch() << 8)

    def _sd(self):
        v = self.fetch()
        return v - 256 if v & 0x80 else v

    def _rd16(self, a):
        return self.rdm(a) | (self.rdm((a + 1) & 0xFFFF) << 8)

    def _wr16(self, a, v):
        self.wrm(a, v & 0xFF)
        self.wrm((a + 1) & 0xFFFF, (v >> 8) & 0xFF)

    def push(self, v):
        sp = (self.sp - 1) & 0xFFFF
        self.wrm(sp, v >> 8)
        sp = (sp - 1) & 0xFFFF
        self.wrm(sp, v & 0xFF)
        self.sp = sp

    def pop(self):
        sp = self.sp
        v = self.rdm(sp) | (self.rdm((sp + 1) & 0xFFFF) << 8)
        self.sp = (sp + 2) & 0xFFFF
        return v

    # -- register access, honouring DD/FD substitution
    def _ixv(self):
        return self.ix if self.pfx == 1 else self.iy

    def _rg(self, i):
        if i == 6:
            return self.rdm(self.ea if self.pfx else ((self.R[4] << 8) | self.R[5]))
        if self.pfx and (i == 4 or i == 5) and not self.memop:
            v = self._ixv()
            return (v >> 8) if i == 4 else (v & 0xFF)
        return self.R[i]

    def _wg(self, i, v):
        v &= 0xFF
        if i == 6:
            self.wrm(self.ea if self.pfx else ((self.R[4] << 8) | self.R[5]), v)
            return
        if self.pfx and (i == 4 or i == 5) and not self.memop:
            if self.pfx == 1:
                if i == 4:
                    self.ix = (self.ix & 0x00FF) | (v << 8)
                else:
                    self.ix = (self.ix & 0xFF00) | v
            else:
                if i == 4:
                    self.iy = (self.iy & 0x00FF) | (v << 8)
                else:
                    self.iy = (self.iy & 0xFF00) | v
            return
        self.R[i] = v

    def _rp(self, p):
        if p == 0:
            return (self.R[0] << 8) | self.R[1]
        if p == 1:
            return (self.R[2] << 8) | self.R[3]
        if p == 2:
            if self.pfx:
                return self._ixv()
            return (self.R[4] << 8) | self.R[5]
        return self.sp

    def _setrp(self, p, v):
        v &= 0xFFFF
        R = self.R
        if p == 0:
            R[0] = v >> 8
            R[1] = v & 0xFF
        elif p == 1:
            R[2] = v >> 8
            R[3] = v & 0xFF
        elif p == 2:
            if self.pfx == 1:
                self.ix = v
            elif self.pfx == 2:
                self.iy = v
            else:
                R[4] = v >> 8
                R[5] = v & 0xFF
        else:
            self.sp = v

    def _rp2(self, p):
        if p == 3:
            return (self.R[7] << 8) | self.F
        return self._rp(p)

    def _setrp2(self, p, v):
        if p == 3:
            self.R[7] = (v >> 8) & 0xFF
            self.F = v & 0xFF
        else:
            self._setrp(p, v)

    # -- flag helpers
    def _add(self, a, v, c):
        r = a + v + c
        res = r & 0xFF
        self.F = ((res & 0xA8) | (0x40 if res == 0 else 0)
                  | ((a ^ v ^ res) & 0x10)
                  | (((a ^ res) & (v ^ res) & 0x80) >> 5)
                  | (r >> 8))
        return res

    def _sub(self, a, v, c):
        r = a - v - c
        res = r & 0xFF
        self.F = ((res & 0xA8) | (0x40 if res == 0 else 0)
                  | ((a ^ v ^ res) & 0x10)
                  | (((a ^ v) & (a ^ res) & 0x80) >> 5)
                  | 0x02
                  | (0x01 if r < 0 else 0))
        return res

    def _inc(self, v):
        r = (v + 1) & 0xFF
        self.F = ((self.F & 0x01) | (r & 0xA8) | (0x40 if r == 0 else 0)
                  | (0x10 if (v & 0x0F) == 0x0F else 0)
                  | (0x04 if v == 0x7F else 0))
        return r

    def _dec(self, v):
        r = (v - 1) & 0xFF
        self.F = ((self.F & 0x01) | (r & 0xA8) | (0x40 if r == 0 else 0)
                  | (0x10 if (v & 0x0F) == 0 else 0)
                  | (0x04 if v == 0x80 else 0) | 0x02)
        return r

    def _add16(self, a, b):
        r = a + b
        h = 0x10 if ((a & 0xFFF) + (b & 0xFFF)) > 0xFFF else 0
        self.F = (self.F & 0xC4) | h | ((r >> 8) & 0x28) | (0x01 if r > 0xFFFF else 0)
        return r & 0xFFFF

    def _adc_hl(self, a, b):
        c = self.F & 1
        r = a + b + c
        res = r & 0xFFFF
        h = 0x10 if ((a & 0xFFF) + (b & 0xFFF) + c) > 0xFFF else 0
        self.F = (((res >> 8) & 0xA8) | (0x40 if res == 0 else 0) | h
                  | (((a ^ res) & (b ^ res) & 0x8000) >> 13)
                  | (0x01 if r > 0xFFFF else 0))
        return res

    def _sbc_hl(self, a, b):
        c = self.F & 1
        r = a - b - c
        res = r & 0xFFFF
        h = 0x10 if ((a & 0xFFF) - (b & 0xFFF) - c) < 0 else 0
        self.F = (((res >> 8) & 0xA8) | (0x40 if res == 0 else 0) | h
                  | (((a ^ b) & (a ^ res) & 0x8000) >> 13)
                  | 0x02
                  | (0x01 if r < 0 else 0))
        return res

    def _cc(self, y):
        f = self.F
        if y == 0:
            return not (f & 0x40)
        if y == 1:
            return bool(f & 0x40)
        if y == 2:
            return not (f & 0x01)
        if y == 3:
            return bool(f & 0x01)
        if y == 4:
            return not (f & 0x04)
        if y == 5:
            return bool(f & 0x04)
        if y == 6:
            return not (f & 0x80)
        return bool(f & 0x80)

    def _alu(self, k, v):
        R = self.R
        a = R[7]
        if k == 0:
            R[7] = self._add(a, v, 0)
        elif k == 1:
            R[7] = self._add(a, v, self.F & 1)
        elif k == 2:
            R[7] = self._sub(a, v, 0)
        elif k == 3:
            R[7] = self._sub(a, v, self.F & 1)
        elif k == 4:
            r = a & v
            R[7] = r
            self.F = (r & 0xA8) | (0x40 if r == 0 else 0) | 0x10 | PVT[r]
        elif k == 5:
            r = a ^ v
            R[7] = r
            self.F = (r & 0xA8) | (0x40 if r == 0 else 0) | PVT[r]
        elif k == 6:
            r = a | v
            R[7] = r
            self.F = (r & 0xA8) | (0x40 if r == 0 else 0) | PVT[r]
        else:
            self._sub(a, v, 0)
            self.F = (self.F & ~0x28) | (v & 0x28)

    def _rot_a(self, y):
        R = self.R
        a = R[7]
        f = self.F
        if y == 0:
            c = a >> 7
            a = ((a << 1) | c) & 0xFF
        elif y == 1:
            c = a & 1
            a = (a >> 1) | (c << 7)
        elif y == 2:
            c = a >> 7
            a = ((a << 1) | (f & 1)) & 0xFF
        else:
            c = a & 1
            a = (a >> 1) | ((f & 1) << 7)
        R[7] = a
        self.F = (f & 0xC4) | (a & 0x28) | c

    def _rot_cb(self, y, v):
        cin = self.F & 1
        if y == 0:
            c = v >> 7
            r = ((v << 1) | c) & 0xFF
        elif y == 1:
            c = v & 1
            r = (v >> 1) | (c << 7)
        elif y == 2:
            c = v >> 7
            r = ((v << 1) | cin) & 0xFF
        elif y == 3:
            c = v & 1
            r = (v >> 1) | (cin << 7)
        elif y == 4:
            c = v >> 7
            r = (v << 1) & 0xFF
        elif y == 5:
            c = v & 1
            r = (v >> 1) | (v & 0x80)
        elif y == 6:
            c = v >> 7
            r = ((v << 1) | 1) & 0xFF
        else:
            c = v & 1
            r = v >> 1
        self.F = (r & 0xA8) | (0x40 if r == 0 else 0) | PVT[r] | c
        return r

    def _daa(self):
        R = self.R
        a = R[7]
        f = self.F
        n = f & 0x02
        c = f & 0x01
        h = f & 0x10
        corr = 0
        carry = 0
        if h or (a & 0x0F) > 9:
            corr |= 0x06
        if c or a > 0x99:
            corr |= 0x60
            carry = 1
        res = ((a - corr) if n else (a + corr)) & 0xFF
        nh = (a ^ res) & 0x10
        R[7] = res
        self.F = (res & 0xA8) | (0x40 if res == 0 else 0) | nh | PVT[res] | n | carry

    def _exx(self):
        R = self.R
        S = self.Rs
        for k in range(6):
            R[k], S[k] = S[k], R[k]

    def _cb(self, op, ea):
        x = op >> 6
        y = (op >> 3) & 7
        z = op & 7
        if ea is not None:                      # DDCB/FDCB: always (IX+d)
            addr = ea
            v = self.rdm(addr)
        elif z == 6:
            addr = (self.R[4] << 8) | self.R[5]
            v = self.rdm(addr)
        else:
            addr = None
            v = self.R[z]
        if x == 1:
            bit = (v >> y) & 1
            self.F = ((self.F & 0x01) | 0x10 | (v & 0x28)
                      | (0x44 if not bit else 0)
                      | (0x80 if (y == 7 and bit) else 0))
            return
        if x == 0:
            r = self._rot_cb(y, v)
        elif x == 2:
            r = v & ~(1 << y) & 0xFF
        else:
            r = v | (1 << y)
        if addr is not None:
            self.wrm(addr, r)
        if z != 6:                              # DDCB r-forms also copy to r
            self.R[z] = r

    # -- instruction execution
    def interrupt(self):
        """Maskable interrupt acknowledge. Returns cycles used."""
        self.iff1 = self.iff2 = 0
        self.halted = False
        self.push(self.pc)
        if self.im == 2:
            vec = (self.i << 8) | 0xFF
            self.pc = self._rd16(vec)
            return 19
        self.pc = 0x0038
        return 13

    def step(self):
        """Execute one instruction. Returns T-states used."""
        if self.halted:
            self.r = (self.r & 0x80) | ((self.r + 1) & 0x7F)
            return 4
        self.memop = False
        self.pfx = 0
        self.t = 0
        op = self.fetch()
        self.r = (self.r & 0x80) | ((self.r + 1) & 0x7F)
        if op == 0xCB:
            op2 = self.fetch()
            self.t = 15 if (op2 & 7) == 6 else 8
            self._cb(op2, None)
        elif op == 0xED:
            self.t = 8
            self._ed()
        elif op == 0xDD or op == 0xFD:
            self._prefixed(1 if op == 0xDD else 2)
        else:
            self.t = BASE_T[op]
            self._base(op)
        return self.t

    def _prefixed(self, mode):
        self.pfx = mode
        self.t += 4
        op = self.fetch()
        if op == 0xDD or op == 0xFD:      # an earlier prefix is ignored
            self._prefixed(1 if op == 0xDD else 2)
            return
        if op == 0xED:
            self.pfx = 0
            self._ed()
            return
        if op == 0xCB:
            d = self._sd()
            op3 = self.fetch()
            self.ea = (self._ixv() + d) & 0xFFFF
            self.t = 23
            self._cb(op3, self.ea)
            self.pfx = 0
            return
        x = op >> 6
        y = (op >> 3) & 7
        z = op & 7
        mem = ((x == 1 and op != 0x76 and (y == 6 or z == 6))
               or (x == 0 and z in (4, 5, 6) and y == 6)
               or (x == 2 and z == 6))
        if mem:
            d = self._sd()
            self.ea = (self._ixv() + d) & 0xFFFF
            self.memop = True
            self.t += 8
        self.t += BASE_T[op]
        self._base(op)
        self.memop = False
        self.pfx = 0

    def _base(self, op):
        x = op >> 6
        y = (op >> 3) & 7
        z = op & 7
        if x == 1:
            if op == 0x76:
                self.halted = True
                return
            self._wg(y, self._rg(z))
        elif x == 2:
            self._alu(y, self._rg(z))
        elif x == 0:
            self._x0(y, z)
        else:
            self._x3(y, z)

    def _x0(self, y, z):
        R = self.R
        if z == 0:
            if y == 0:
                return
            if y == 1:
                R[7], self.Rs[7] = self.Rs[7], R[7]
                self.F, self.Fs = self.Fs, self.F
                return
            if y == 2:
                R[0] = (R[0] - 1) & 0xFF
                d = self._sd()
                if R[0]:
                    self.pc = (self.pc + d) & 0xFFFF
                    self.t += 5
                return
            d = self._sd()
            if y == 3 or self._cc(y - 4):
                self.pc = (self.pc + d) & 0xFFFF
                if y != 3:
                    self.t += 5
            return
        if z == 1:
            p = y >> 1
            if (y & 1) == 0:
                self._setrp(p, self.fetch16())
            else:
                self._setrp(2, self._add16(self._rp(2), self._rp(p)))
            return
        if z == 2:
            if y < 4:
                addr = self._rp(0) if y < 2 else self._rp(1)
                if (y & 1) == 0:
                    self.wrm(addr, R[7])
                else:
                    R[7] = self.rdm(addr)
            elif y == 4:
                nn = self.fetch16()
                self._wr16(nn, self._rp(2))
            elif y == 5:
                nn = self.fetch16()
                self._setrp(2, self._rd16(nn))
            elif y == 6:
                nn = self.fetch16()
                self.wrm(nn, R[7])
            else:
                nn = self.fetch16()
                R[7] = self.rdm(nn)
            return
        if z == 3:
            p = y >> 1
            delta = 1 if (y & 1) == 0 else -1
            self._setrp(p, self._rp(p) + delta)
            return
        if z == 4:
            self._wg(y, self._inc(self._rg(y)))
            return
        if z == 5:
            self._wg(y, self._dec(self._rg(y)))
            return
        if z == 6:
            self._wg(y, self.fetch())
            return
        # z == 7
        if y < 4:
            self._rot_a(y)
        elif y == 4:
            self._daa()
        elif y == 5:
            a = (~R[7]) & 0xFF
            R[7] = a
            self.F = (self.F & 0xC5) | 0x12 | (a & 0x28)
        elif y == 6:
            self.F = (self.F & 0xC4) | 0x01 | (R[7] & 0x28)
        else:
            c = self.F & 1
            self.F = ((self.F & 0xC4) | (0x10 if c else 0)
                      | (0x00 if c else 0x01) | (R[7] & 0x28))

    def _x3(self, y, z):
        R = self.R
        if z == 0:
            if self._cc(y):
                self.pc = self.pop()
                self.t += 6
            return
        if z == 1:
            if (y & 1) == 0:
                self._setrp2(y >> 1, self.pop())
            elif y == 1:
                self.pc = self.pop()
            elif y == 3:
                self._exx()
            elif y == 5:
                self.pc = self._rp(2)
            else:
                self.sp = self._rp(2)
            return
        if z == 2:
            nn = self.fetch16()
            if self._cc(y):
                self.pc = nn
            return
        if z == 3:
            if y == 0:
                self.pc = self.fetch16()
            elif y == 2:
                n = self.fetch()
                self.bus.port_out((R[7] << 8) | n, R[7])
            elif y == 3:
                n = self.fetch()
                R[7] = self.bus.port_in((R[7] << 8) | n)
            elif y == 4:
                sp = self.sp
                lo = self.rdm(sp)
                hi = self.rdm((sp + 1) & 0xFFFF)
                v = self._rp(2)
                self.wrm(sp, v & 0xFF)
                self.wrm((sp + 1) & 0xFFFF, v >> 8)
                self._setrp(2, lo | (hi << 8))
            elif y == 5:
                R[2], R[4] = R[4], R[2]
                R[3], R[5] = R[5], R[3]
            elif y == 6:
                self.iff1 = self.iff2 = 0
            elif y == 7:
                self.iff1 = self.iff2 = 1
                self.nointr = True
            return
        if z == 4:
            nn = self.fetch16()
            if self._cc(y):
                self.push(self.pc)
                self.pc = nn
                self.t += 7
            return
        if z == 5:
            if (y & 1) == 0:
                self.push(self._rp2(y >> 1))
            elif y == 1:
                nn = self.fetch16()
                self.push(self.pc)
                self.pc = nn
            return
        if z == 6:
            self._alu(y, self.fetch())
            return
        self.push(self.pc)
        self.pc = y * 8

    def _ed(self):
        op = self.fetch()
        R = self.R
        self.t = 8
        if (op & 0xC7) == 0x40:                 # IN r,(C)
            y = (op >> 3) & 7
            v = self.bus.port_in((R[0] << 8) | R[1])
            if y != 6:
                self._wg(y, v)
            self.F = (self.F & 0x01) | (v & 0x80) | (0x40 if v == 0 else 0) | (v & 0x28) | PVT[v]
            self.t = 12
        elif (op & 0xC7) == 0x41:               # OUT (C),r
            y = (op >> 3) & 7
            self.bus.port_out((R[0] << 8) | R[1], 0 if y == 6 else self._rg(y))
            self.t = 12
        elif (op & 0xCF) == 0x42:               # SBC HL,rr
            self._setrp(2, self._sbc_hl(self._rp(2), self._rp((op >> 4) & 3)))
            self.t = 15
        elif (op & 0xCF) == 0x4A:               # ADC HL,rr
            self._setrp(2, self._adc_hl(self._rp(2), self._rp((op >> 4) & 3)))
            self.t = 15
        elif (op & 0xCF) == 0x43:               # LD (nn),rr
            self._wr16(self.fetch16(), self._rp((op >> 4) & 3))
            self.t = 20
        elif (op & 0xCF) == 0x4B:               # LD rr,(nn)
            self._setrp((op >> 4) & 3, self._rd16(self.fetch16()))
            self.t = 20
        elif (op & 0xC7) == 0x44:               # NEG
            R[7] = self._sub(0, R[7], 0)
        elif (op & 0xC7) == 0x45:               # RETN / RETI
            self.iff1 = self.iff2
            self.pc = self.pop()
            self.t = 14
        elif (op & 0xC7) == 0x46:               # IM n
            self.im = (0, 0, 1, 2, 0, 0, 1, 2)[(op >> 3) & 7]
        elif op == 0x47:
            self.i = R[7]
            self.t = 9
        elif op == 0x4F:
            self.r = R[7]
            self.t = 9
        elif op == 0x57:
            R[7] = self.i
            self._ld_ai_flags()
            self.t = 9
        elif op == 0x5F:
            R[7] = self.r
            self._ld_ai_flags()
            self.t = 9
        elif op == 0x67:                        # RRD
            hl = (R[4] << 8) | R[5]
            m = self.rdm(hl)
            a = R[7]
            self.wrm(hl, ((a & 0x0F) << 4) | (m >> 4))
            R[7] = (a & 0xF0) | (m & 0x0F)
            self._rld_flags()
            self.t = 18
        elif op == 0x6F:                        # RLD
            hl = (R[4] << 8) | R[5]
            m = self.rdm(hl)
            a = R[7]
            self.wrm(hl, ((m << 4) | (a & 0x0F)) & 0xFF)
            R[7] = (a & 0xF0) | (m >> 4)
            self._rld_flags()
            self.t = 18
        elif op in BLOCK_OPS:
            self._block(op)
        # other ED opcodes behave as 2-byte NOPs

    def _ld_ai_flags(self):
        a = self.R[7]
        self.F = (self.F & 0x01) | (a & 0x80) | (0x40 if a == 0 else 0) | (a & 0x28) | (0x04 if self.iff2 else 0)

    def _rld_flags(self):
        a = self.R[7]
        self.F = (self.F & 0x01) | (a & 0x80) | (0x40 if a == 0 else 0) | (a & 0x28) | PVT[a]

    def _block(self, op):
        R = self.R
        kind = op & 3
        step = -1 if (op & 0x08) else 1
        rep = (op & 0x10) != 0
        hl = (R[4] << 8) | R[5]
        again = False
        if kind == 0:                           # LDI / LDD / LDIR / LDDR
            v = self.rdm(hl)
            de = (R[2] << 8) | R[3]
            self.wrm(de, v)
            n = (R[7] + v) & 0xFF
            de = (de + step) & 0xFFFF
            bc = (((R[0] << 8) | R[1]) - 1) & 0xFFFF
            R[0] = bc >> 8
            R[1] = bc & 0xFF
            R[2] = de >> 8
            R[3] = de & 0xFF
            self.F = (self.F & 0xC1) | (n & 0x08) | ((n << 4) & 0x20) | (0x04 if bc else 0)
            again = rep and bc != 0
        elif kind == 1:                         # CPI / CPD / CPIR / CPDR
            v = self.rdm(hl)
            r = (R[7] - v) & 0xFF
            h = (R[7] ^ v ^ r) & 0x10
            bc = (((R[0] << 8) | R[1]) - 1) & 0xFFFF
            R[0] = bc >> 8
            R[1] = bc & 0xFF
            n = (r - (1 if h else 0)) & 0xFF
            self.F = ((self.F & 0x01) | (r & 0x80) | (0x40 if r == 0 else 0) | h
                      | (0x04 if bc else 0) | 0x02 | (n & 0x08) | ((n << 4) & 0x20))
            again = rep and bc != 0 and r != 0
        elif kind == 2:                         # INI / IND / INIR / INDR
            v = self.bus.port_in((R[0] << 8) | R[1])
            self.wrm(hl, v)
            R[0] = (R[0] - 1) & 0xFF
            self.F = (R[0] & 0xA8) | (0x40 if R[0] == 0 else 0) | 0x02
            again = rep and R[0] != 0
        else:                                   # OUTI / OUTD / OTIR / OTDR
            v = self.rdm(hl)
            R[0] = (R[0] - 1) & 0xFF
            self.bus.port_out((R[0] << 8) | R[1], v)
            self.F = (R[0] & 0xA8) | (0x40 if R[0] == 0 else 0) | 0x02
            again = rep and R[0] != 0
        hl = (hl + step) & 0xFFFF
        R[4] = hl >> 8
        R[5] = hl & 0xFF
        if again:
            self.pc = (self.pc - 2) & 0xFFFF
            self.t = 21
        else:
            self.t = 16


# ---------------------------------------------------------------- VDP

class VDP:
    """Game Gear video chip (Mode 4 tiles, sprites, scrolling, interrupts)."""

    def __init__(self):
        self.vram = bytearray(0x4000)
        self.cram = bytearray(64)
        self.regs = [0] * 16
        self.regs[10] = 0xFF
        self.addr = 0
        self.code = 0
        self.rbuf = 0
        self.latch = None
        self.frame_flag = False
        self.line_flag = False
        self.lc = 0xFF

    def ctrl(self, v):
        if self.latch is None:
            self.latch = v
            return
        first = self.latch
        self.latch = None
        if (v & 0xC0) == 0x80:                  # register write
            self.regs[v & 0x0F] = first
            return
        self.addr = ((v & 0x3F) << 8) | first
        self.code = v >> 6
        if self.code == 0:
            self.rbuf = self.vram[self.addr & 0x3FFF]

    def data_write(self, v):
        self.latch = None
        if self.code == 3:
            self.cram[self.addr & 0x3F] = v
        else:
            self.vram[self.addr & 0x3FFF] = v
        self.addr = (self.addr + 1) & 0x3FFF

    def data_read(self):
        self.latch = None
        v = self.rbuf
        self.rbuf = self.vram[self.addr & 0x3FFF]
        self.addr = (self.addr + 1) & 0x3FFF
        return v

    def status(self):
        self.latch = None
        s = 0x80 if self.frame_flag else 0
        self.frame_flag = False
        return s

    def irq(self):
        return ((self.frame_flag and bool(self.regs[1] & 0x20))
                or (self.line_flag and bool(self.regs[0] & 0x10)))

    def end_line(self, y):
        if y < 192:
            self.lc -= 1
            if self.lc < 0:
                self.lc = self.regs[10]
                self.line_flag = True
        if y == 191:
            self.frame_flag = True

    def palette_rgb(self):
        c = self.cram
        out = []
        for i in range(32):
            lo = c[2 * i]
            hi = c[2 * i + 1]
            out.append(((lo & 0x0F) * 17, (lo >> 4) * 17, (hi & 0x0F) * 17))
        return out

    def _sprites(self):
        """Return a 256x192 map of sprite palette indices (0 = nothing)."""
        spr = bytearray(256 * 192)
        vram = self.vram
        regs = self.regs
        sat = (regs[5] & 0x7E) << 7
        tall = bool(regs[1] & 0x02)
        h = 16 if tall else 8
        tbase = 256 if (regs[6] & 0x04) else 0
        shift = 8 if (regs[0] & 0x08) else 0
        for i in range(64):
            y = vram[(sat + i) & 0x3FFF]
            if y == 0xD0:
                break
            sy = y + 1
            if sy > 255:
                sy -= 256
            x = vram[(sat + 0x80 + 2 * i) & 0x3FFF] - shift
            t = vram[(sat + 0x81 + 2 * i) & 0x3FFF]
            if tall:
                t &= 0xFE
            t += tbase
            for row in range(h):
                py = sy + row
                if py < 0 or py >= 192:
                    continue
                tile = (t + (row >> 3)) & 0x1FF
                base = tile * 32 + (row & 7) * 4
                b0 = vram[base]
                b1 = vram[base + 1]
                b2 = vram[base + 2]
                b3 = vram[base + 3]
                for col in range(8):
                    px = x + col
                    if px < 0 or px >= 256:
                        continue
                    bit = 7 - col
                    c = (((b0 >> bit) & 1) | (((b1 >> bit) & 1) << 1)
                         | (((b2 >> bit) & 1) << 2) | (((b3 >> bit) & 1) << 3))
                    if c:
                        idx = py * 256 + px
                        if spr[idx] == 0:
                            spr[idx] = 16 + c
        return spr

    def render(self):
        """Render the 160x144 window. Returns rows of palette indices 0..31."""
        regs = self.regs
        vram = self.vram
        backdrop = 16 + (regs[7] & 0x0F)
        if not (regs[1] & 0x40):
            return [[backdrop] * SCR_W for _ in range(SCR_H)]
        spr = self._sprites()
        nt = (regs[2] & 0x0E) << 10
        sx = regs[8]
        sy = regs[9]
        rows = []
        for oy in range(SCR_H):
            vy = oy + VIS_Y0
            my = (vy + sy) % 224
            trow = my >> 3
            ly = my & 7
            row = [backdrop] * SCR_W
            for ox in range(SCR_W):
                vx = ox + VIS_X0
                s = spr[vy * 256 + vx]
                if s:
                    row[ox] = s
                    continue
                mx = (vx - sx) & 0xFF
                e = nt + ((trow * 32 + (mx >> 3)) << 1)
                ent = vram[e & 0x3FFF] | (vram[(e + 1) & 0x3FFF] << 8)
                tile = ent & 0x1FF
                lx = mx & 7
                yy = (7 - ly) if (ent & 0x400) else ly
                if ent & 0x200:
                    lx = 7 - lx
                base = tile * 32 + yy * 4
                bit = 7 - lx
                c = (((vram[base] >> bit) & 1) | (((vram[base + 1] >> bit) & 1) << 1)
                     | (((vram[base + 2] >> bit) & 1) << 2) | (((vram[base + 3] >> bit) & 1) << 3))
                if c:
                    row[ox] = ((ent >> 11) & 1) * 16 + c
            rows.append(row)
        return rows


# ---------------------------------------------------------------- PSG (SN76489)

class PSG:
    """Texas SN76489 sound: three square tones and one noise channel."""

    def __init__(self):
        self.tone = [0, 0, 0]
        self.vol = [15, 15, 15, 15]
        self.ch = 0
        self.typ = 0
        self.ph = [0.0, 0.0, 0.0, 0.0]
        self.lfsr = 0x8000
        self.ctrl = 0
        self.pan = [3, 3, 3, 3]   # per channel: bit0 = right, bit1 = left

    def stereo(self, v):
        """Game Gear port $06: bits 0-3 right enables, bits 4-7 left enables."""
        for c in range(4):
            self.pan[c] = ((v >> c) & 1) | (((v >> (c + 4)) & 1) << 1)

    def write(self, v):
        if v & 0x80:
            self.ch = (v >> 5) & 3
            self.typ = (v >> 4) & 1
            d = v & 0x0F
            if self.typ:
                self.vol[self.ch] = d
            elif self.ch == 3:
                self.ctrl = d & 0x07
                self.lfsr = 0x8000
            else:
                self.tone[self.ch] = (self.tone[self.ch] & 0x3F0) | d
        else:
            if self.typ == 0 and self.ch < 3:
                self.tone[self.ch] = (self.tone[self.ch] & 0x00F) | ((v & 0x3F) << 4)
            elif self.typ == 0 and self.ch == 3:
                self.ctrl = v & 0x07
                self.lfsr = 0x8000

    @staticmethod
    def _freq(n):
        return CLOCK / (32.0 * (n if n else 1024))

    def gen(self, n):
        amp = [0.0 if v == 15 else 0.25 * (10 ** (-0.1 * v)) for v in range(16)]
        inc = [self._freq(t) / AUDIO_RATE for t in self.tone]
        ninc = self._freq(self.tone[2] if self.ctrl == 3 else (512 << self.ctrl)) / AUDIO_RATE
        out = array("h")
        ph = self.ph
        pan = self.pan
        for _ in range(n):
            sl = 0.0
            sr = 0.0
            for c in range(3):
                p = ph[c] + inc[c]
                if p >= 1.0:
                    p -= int(p)
                ph[c] = p
                a = amp[self.vol[c]]
                s = a if p < 0.5 else -a
                if pan[c] & 2:
                    sl += s
                if pan[c] & 1:
                    sr += s
            p = ph[3] + ninc
            if p >= 1.0:
                p -= int(p)
                if self.ctrl & 4:
                    fb = (self.lfsr ^ (self.lfsr >> 3)) & 1
                else:
                    fb = self.lfsr & 1
                self.lfsr = (self.lfsr >> 1) | (fb << 15)
            ph[3] = p
            na = amp[self.vol[3]]
            s = na if (self.lfsr & 1) else -na
            if pan[3] & 2:
                sl += s
            if pan[3] & 1:
                sr += s
            out.append(int(max(-1.0, min(1.0, sl * 0.8)) * 32767))
            out.append(int(max(-1.0, min(1.0, sr * 0.8)) * 32767))
        return out.tobytes()


# ---------------------------------------------------------------- Game Gear

class GameGear:
    """Bus, memory mapper, I/O ports and the frame loop."""

    def __init__(self, rom=None):
        if rom is None:
            rom = build_demo()
        n = max(1, (len(rom) + 0x3FFF) // 0x4000)
        self.rom = bytes(rom) + b"\xff" * (n * 0x4000 - len(rom))
        self.nbanks = n
        self.ram = bytearray(0x2000)
        self.banks = [0, 1 % n, 2 % n]
        self.vdp = VDP()
        self.psg = PSG()
        self.joy = 0              # bit0 up, 1 down, 2 left, 3 right, 4 B1, 5 B2
        self.start = False
        self.cur_line = 0
        self.frames = 0
        self.screen = [[0] * SCR_W for _ in range(SCR_H)]
        self.audio = b""
        self.cpu = Z80(self)
        self.cpu.reset()

    # -- memory
    def rd(self, a):
        a &= 0xFFFF
        if a >= 0xC000:
            return self.ram[a & 0x1FFF]
        if a < 0x0400:
            return self.rom[a]
        return self.rom[self.banks[a >> 14] * 0x4000 + (a & 0x3FFF)]

    def wr(self, a, v):
        a &= 0xFFFF
        if a < 0xC000:
            return                # ROM space ignores writes
        self.ram[a & 0x1FFF] = v & 0xFF
        if a >= 0xFFFC:           # Sega mapper registers
            slot = a - 0xFFFD
            if 0 <= slot <= 2:
                self.banks[slot] = (v & 0xFF) % self.nbanks

    # -- ports
    def port_in(self, p):
        p &= 0xFF
        if p == 0x00:
            return 0x7F if self.start else 0xFF
        if p == 0x7E:
            return min(self.cur_line, 0xFF)
        if p == 0x7F:
            return 0x80
        if 0x80 <= p <= 0xBF:
            return self.vdp.data_read() if (p & 1) == 0 else self.vdp.status()
        if p >= 0xC0 and (p & 1) == 0:
            return (~self.joy & 0x3F) | 0xC0
        return 0xFF

    def port_out(self, p, v):
        p &= 0xFF
        if p == 0x06:
            self.psg.stereo(v)
        elif 0x40 <= p <= 0x7F:
            self.psg.write(v)
        elif 0x80 <= p <= 0xBF:
            if (p & 1) == 0:
                self.vdp.data_write(v)
            else:
                self.vdp.ctrl(v)

    # -- frame loop
    def run_line(self):
        cpu = self.cpu
        target = cpu.cyc + CYC_LINE
        vdp = self.vdp
        while cpu.cyc < target:
            if cpu.nointr:
                cpu.nointr = False
            elif cpu.iff1 and vdp.irq():
                vdp.line_flag = False
                cpu.cyc += cpu.interrupt()
            cpu.cyc += cpu.step()

    def run_frame(self):
        for y in range(LINES):
            self.cur_line = y
            self.run_line()
            self.vdp.end_line(y)
            if y == 191:
                self.screen = self.vdp.render()
        self.audio = self.psg.gen(SAMPLES_PER_FRAME)
        self.frames += 1
        return self.screen

    def reset(self):
        self.cpu.reset()
        self.vdp.frame_flag = False
        self.vdp.line_flag = False

    # -- output helpers
    def palette_hex(self):
        return ["#%02x%02x%02x" % c for c in self.vdp.palette_rgb()]

    def rgb_bytes(self):
        pal = self.vdp.palette_rgb()
        out = bytearray()
        for row in self.screen:
            for p in row:
                out += bytes(pal[p])
        return bytes(out)

    # -- save states (pickled dict, not interchangeable between versions)
    def save_state(self, path):
        c = self.cpu
        st = {
            "R": c.R[:], "Rs": c.Rs[:], "F": c.F, "Fs": c.Fs,
            "ix": c.ix, "iy": c.iy, "sp": c.sp, "pc": c.pc, "i": c.i, "r": c.r,
            "iff1": c.iff1, "iff2": c.iff2, "im": c.im, "halted": c.halted,
            "ram": bytes(self.ram), "banks": self.banks[:],
            "vram": bytes(self.vdp.vram), "cram": bytes(self.vdp.cram),
            "vregs": self.vdp.regs[:], "vaddr": self.vdp.addr, "vcode": self.vdp.code,
            "lc": self.vdp.lc,
        }
        with open(path, "wb") as f:
            pickle.dump(st, f)

    def load_state(self, path):
        with open(path, "rb") as f:
            st = pickle.load(f)
        c = self.cpu
        c.R = st["R"]
        c.Rs = st["Rs"]
        c.F = st["F"]
        c.Fs = st["Fs"]
        c.ix = st["ix"]
        c.iy = st["iy"]
        c.sp = st["sp"]
        c.pc = st["pc"]
        c.i = st["i"]
        c.r = st["r"]
        c.iff1 = st["iff1"]
        c.iff2 = st["iff2"]
        c.im = st["im"]
        c.halted = st["halted"]
        self.ram[:] = st["ram"]
        self.banks = st["banks"]
        self.vdp.vram[:] = st["vram"]
        self.vdp.cram[:] = st["cram"]
        self.vdp.regs = st["vregs"]
        self.vdp.addr = st["vaddr"]
        self.vdp.code = st["vcode"]
        self.vdp.lc = st["lc"]


# ---------------------------------------------------------------- built-in demo cart

def build_demo():
    """
    16 KB demo cart. Sets up VDP registers, palette, four tiles, a checker
    name table and one sprite, then loops: wait for vblank, move the sprite,
    rewrite its X position. A PSG tone plays on channel 0.
    """
    rom = bytearray(b"\xff" * 0x4000)
    segments = [
        (0x0000, "F3 31 F0 DF ED 56 21 00 01 06 0B 0E 80 7E D3 BF 79 D3 BF 23 0C 10 F6"),
        (0x0017, "21 20 01 06 40 3E 00 D3 BF 3E C0 D3 BF 7E D3 BE 23 10 FA"),
        (0x002A, "21 60 01 06 80 3E 00 D3 BF 3E 40 D3 BF 7E D3 BE 23 10 FA"),
        (0x003D, "3E 00 D3 BF 3E 78 D3 BF 01 80 03 1E 01 7B D3 BE AF D3 BE 7B EE 03 5F 0B 78 B1 20 F1"),
        (0x0059, "3E 00 D3 BF 3E 7F D3 BF 3E 40 D3 BE 3E 01 D3 BF 3E 7F D3 BF 3E D0 D3 BE"),
        (0x0071, "3E 00 32 00 C0 3E 8A D3 7F 3E 05 D3 7F 3E 90 D3 7F"),
        (0x0082, "DB BF B7 F2 82 00 3A 00 C0 3C 32 00 C0 3E 80 D3 BF 3E 7F D3 BF 3A 00 C0 D3 BE 3E 03 D3 BE C3 82 00"),
    ]
    regtab = bytes([0x04, 0x60, 0x0E, 0xFF, 0xFF, 0xFF, 0xFB, 0x00, 0x00, 0x00, 0xFF])
    palette = (bytes([0x00, 0x00, 0xFF, 0x00, 0x00, 0x0F, 0xFF, 0x0F]) + bytes(24)
               + bytes([0x00, 0x00, 0xFF, 0x0F]) + bytes(28))
    tiles = (bytes(32) + bytes([0xFF, 0, 0, 0]) * 8 + bytes([0, 0xFF, 0, 0]) * 8
             + bytes([0xFF, 0, 0, 0]) * 8)
    for addr, hx in segments:
        data = bytes.fromhex(hx)
        rom[addr:addr + len(data)] = data
    rom[0x0100:0x0100 + len(regtab)] = regtab
    rom[0x0120:0x0120 + len(palette)] = palette
    rom[0x0160:0x0160 + len(tiles)] = tiles
    return bytes(rom)


# ---------------------------------------------------------------- PNG output

def write_png(path, w, h, rgb):
    raw = bytearray()
    stride = w * 3
    for y in range(h):
        raw.append(0)
        raw += rgb[y * stride:(y + 1) * stride]

    def chunk(tag, data):
        return (struct.pack(">I", len(data)) + tag + data
                + struct.pack(">I", zlib.crc32(tag + data) & 0xFFFFFFFF))

    png = (b"\x89PNG\r\n\x1a\n"
           + chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0))
           + chunk(b"IDAT", zlib.compress(bytes(raw), 9))
           + chunk(b"IEND", b""))
    with open(path, "wb") as f:
        f.write(png)


def scale_rgb(rgb, w, h, s):
    out = bytearray()
    for y in range(h):
        line = bytearray()
        for x in range(w):
            px = rgb[(y * w + x) * 3:(y * w + x) * 3 + 3]
            line += px * s
        for _ in range(s):
            out += line
    return bytes(out), w * s, h * s


def load_rom(path):
    if not path:
        return None
    with open(path, "rb") as f:
        return f.read()


# ---------------------------------------------------------------- self tests

def _mk(segments):
    rom = bytearray(b"\xff" * 0x4000)
    for addr, data in segments:
        rom[addr:addr + len(data)] = data
    return GameGear(bytes(rom))


def _run(gg, max_steps=20000):
    cpu = gg.cpu
    for _ in range(max_steps):
        if cpu.halted and not (cpu.iff1 and gg.vdp.irq()):
            break
        if cpu.nointr:
            cpu.nointr = False
        elif cpu.iff1 and gg.vdp.irq():
            cpu.cyc += cpu.interrupt()
        cpu.cyc += cpu.step()
    return cpu


def selftest():
    h = bytes.fromhex
    results = []

    def check(name, segs, verdict, setup=None):
        gg = _mk(segs)
        if setup:
            setup(gg)
        c = _run(gg)
        try:
            ok = bool(verdict(gg, c))
            err = ""
        except Exception as e:
            ok = False
            err = " (%s)" % e
        results.append((name, ok, err))

    check("ADD A,n", [(0, h("3E 05 C6 03 76"))],
          lambda g, c: c.R[7] == 8 and not c.F & 0x40 and not c.F & 0x01)
    check("INC wraps to zero", [(0, h("3E FF 3C 76"))],
          lambda g, c: c.R[7] == 0 and c.F & 0x40 and c.F & 0x10)
    check("ADD HL,DE", [(0, h("21 34 12 11 01 01 19 76"))],
          lambda g, c: ((c.R[4] << 8) | c.R[5]) == 0x1335)
    check("DAA after BCD add", [(0, h("3E 15 C6 27 27 76"))],
          lambda g, c: c.R[7] == 0x42)
    check("PUSH BC / POP DE", [(0, h("01 EF BE C5 D1 76"))],
          lambda g, c: ((c.R[2] << 8) | c.R[3]) == 0xBEEF)
    check("RLCA", [(0, h("3E 81 07 76"))],
          lambda g, c: c.R[7] == 0x03 and c.F & 0x01)
    check("NEG", [(0, h("3E 01 ED 44 76"))],
          lambda g, c: c.R[7] == 0xFF and c.F & 0x01)
    check("CP equal sets Z", [(0, h("3E 05 FE 05 76"))],
          lambda g, c: c.F & 0x40)
    check("DJNZ loop", [(0, h("06 03 10 FE 76"))],
          lambda g, c: c.R[0] == 0)
    check("CALL and RET", [(0, h("CD 10 00 76")), (0x10, h("3E 42 C9"))],
          lambda g, c: c.R[7] == 0x42)
    check("LDIR copies", [(0, h("21 00 C0 11 00 C1 01 03 00 ED B0 76"))],
          lambda g, c: bytes(g.ram[0x100:0x103]) == b"\x01\x02\x03",
          setup=lambda g: [g.wr(0xC000 + i, 1 + i) for i in range(3)])
    check("IX displacement store and load", [(0, h("DD 21 00 C0 DD 36 05 77 DD 7E 05 76"))],
          lambda g, c: c.R[7] == 0x77 and g.ram[5] == 0x77)
    check("CB BIT 7 sets S", [(0, h("3E 80 CB 7F 76"))],
          lambda g, c: c.F & 0x80 and not c.F & 0x40)

    def irq_setup(g):
        g.vdp.frame_flag = True
        g.vdp.regs[1] = 0x60
    check("IM1 interrupt and EI delay",
          [(0, h("31 00 DF ED 56 FB 00 76")), (0x38, h("3E 99 C9"))],
          lambda g, c: c.R[7] == 0x99 and c.iff1 == 0, setup=irq_setup)

    def demo_ok(g, c):
        for _ in range(4):
            g.run_frame()
        return len(set(g.screen[0] + g.screen[70])) > 1
    results.append(("demo cart draws", demo_ok(GameGear(), None), ""))

    failed = 0
    for name, ok, err in results:
        print(("PASS " if ok else "FAIL ") + name + err)
        if not ok:
            failed += 1
    print("%d/%d passed" % (len(results) - failed, len(results)))
    return 1 if failed else 0


# ---------------------------------------------------------------- headless run

def headless(rom_path, frames, shot, wavpath, scale):
    gg = GameGear(load_rom(rom_path))
    audio = bytearray()
    t0 = time.perf_counter()
    for _ in range(frames):
        gg.run_frame()
        audio += gg.audio
    dt = max(1e-9, time.perf_counter() - t0)
    fps = frames / dt
    print("%d frames in %.2fs = %.1f fps (%.0f%% of Game Gear speed)"
          % (frames, dt, fps, fps / FRAME_HZ * 100))
    if shot:
        rgb, w, h = scale_rgb(gg.rgb_bytes(), SCR_W, SCR_H, scale)
        write_png(shot, w, h, rgb)
        print("wrote", shot)
    if wavpath:
        with wave.open(wavpath, "wb") as wf:
            wf.setnchannels(2)
            wf.setsampwidth(2)
            wf.setframerate(AUDIO_RATE)
            wf.writeframes(bytes(audio))
        print("wrote", wavpath)
    return 0


# ---------------------------------------------------------------- sound (optional)

class Audio:
    def __init__(self):
        self.ok = False
        self.pg = None
        try:
            import pygame
            pygame.mixer.pre_init(AUDIO_RATE, -16, 2, 1024)
            pygame.mixer.init()
            self.pg = pygame
            self.ok = True
        except Exception:
            self.ok = False

    def push(self, buf):
        if not self.ok or not buf:
            return
        snd = self.pg.mixer.Sound(buffer=bytes(buf))
        ch = self.pg.mixer.find_channel(True)
        if ch is None:
            return
        if ch.get_busy():
            ch.queue(snd)
        else:
            ch.play(snd)


# ---------------------------------------------------------------- window

def gui(rom_path, scale):
    import tkinter as tk
    from tkinter import filedialog, messagebox

    root = tk.Tk()
    root.title(APP)
    holder_title = {"fmt": "cat's blue gear emu 0.1: %s"}
    root.configure(bg="#202020")

    holder = {"gg": GameGear(load_rom(rom_path)), "rom": rom_path, "img": None}
    audio = Audio()
    state = {"paused": False, "skip": 0, "next": time.perf_counter(), "shots": 0,
             "fps_t": time.perf_counter(), "fps_n": 0, "fps": 0.0}
    mute_var = tk.BooleanVar(master=root, value=True)     # ROM audio muted by default
    scale_var = tk.IntVar(master=root, value=min(2, max(1, scale)))

    view = tk.Label(root, bd=0, bg="black")
    view.pack(expand=True, fill="both")
    status = tk.Label(root, text="", anchor="w", fg="#d0d0d0", bg="#303030",
                      font=("Menlo", 11), padx=6)
    status.pack(side="bottom", fill="x")

    KEYS = {"up": 0x01, "down": 0x02, "left": 0x04, "right": 0x08, "z": 0x10, "x": 0x20}

    def make_image():
        s = scale_var.get()
        holder["img"] = tk.PhotoImage(master=root, width=SCR_W * s, height=SCR_H * s)
        view.config(image=holder["img"])

    def draw():
        gg = holder["gg"]
        s = scale_var.get()
        pal = gg.palette_hex()
        rows = []
        for row in gg.screen:
            parts = []
            for p in row:
                parts.extend([pal[p]] * s)
            line = "{" + " ".join(parts) + "}"
            rows.extend([line] * s)
        holder["img"].put(" ".join(rows))

    def update_status():
        gg = holder["gg"]
        name = os.path.basename(holder["rom"]) if holder["rom"] else "demo cart"
        run = "Paused" if state["paused"] else "Running"
        sound = "Sound muted" if mute_var.get() else "Sound on"
        root.title(holder_title["fmt"] % name)
        status.config(text="%s   |   Frame %d   |   %.1f fps (%.0f%%)   |   %s   |   %s" % (
            name, gg.frames, state["fps"], state["fps"] / FRAME_HZ * 100, run, sound))

    def toggle_pause():
        state["paused"] = not state["paused"]

    def reset():
        holder["gg"].reset()

    def save_state():
        holder["gg"].save_state("bluegear.state")

    def load_state():
        try:
            holder["gg"].load_state("bluegear.state")
        except OSError:
            messagebox.showinfo(APP, "No save state yet (bluegear.state).")

    def screenshot():
        rgb, w, h = scale_rgb(holder["gg"].rgb_bytes(), SCR_W, SCR_H, 3)
        state["shots"] += 1
        write_png("bluegear_shot_%d.png" % state["shots"], w, h, rgb)

    def open_rom():
        path = filedialog.askopenfilename(
            title="Open a Game Gear ROM",
            filetypes=[("Game Gear / SMS ROMs", "*.gg *.sms *.bin"), ("All files", "*.*")])
        if path:
            holder["gg"] = GameGear(load_rom(path))
            holder["rom"] = path

    def about():
        messagebox.showinfo("About", APP + "\n" + COPY +
                            "\n\nSega Game Gear emulator in one Python file.")

    # FCEUX-style menu bar: File / Emulation / Config / Help
    menubar = tk.Menu(root)
    file_m = tk.Menu(menubar, tearoff=0)
    file_m.add_command(label="Open ROM...", accelerator="Ctrl+O", command=open_rom)
    file_m.add_separator()
    file_m.add_command(label="Save State", accelerator="F5", command=save_state)
    file_m.add_command(label="Load State", accelerator="F7", command=load_state)
    file_m.add_command(label="Screenshot", accelerator="F12", command=screenshot)
    file_m.add_separator()
    file_m.add_command(label="Exit", accelerator="Esc", command=root.destroy)
    menubar.add_cascade(label="File", menu=file_m)

    gg_m = tk.Menu(menubar, tearoff=0)
    gg_m.add_command(label="Pause", accelerator="P", command=toggle_pause)
    gg_m.add_command(label="Reset", accelerator="R", command=reset)
    menubar.add_cascade(label="Game Gear", menu=gg_m)

    cfg_m = tk.Menu(menubar, tearoff=0)
    cfg_m.add_checkbutton(label="Mute Sound", accelerator="M", variable=mute_var)
    cfg_m.add_separator()
    scale_m = tk.Menu(cfg_m, tearoff=0)
    for s in (1, 2):
        scale_m.add_radiobutton(label="%dx" % s, variable=scale_var, value=s,
                                command=make_image)
    cfg_m.add_cascade(label="Video Scale", menu=scale_m)
    menubar.add_cascade(label="Config", menu=cfg_m)

    tools_m = tk.Menu(menubar, tearoff=0)
    tools_m.add_command(label="Show Status Bar", command=lambda: status.pack_forget()
                        if status.winfo_ismapped() else status.pack(side="bottom", fill="x", before=view))
    menubar.add_cascade(label="Tools", menu=tools_m)

    debug_m = tk.Menu(menubar, tearoff=0)
    debug_m.add_command(label="Frame Info", command=lambda: messagebox.showinfo(
        APP, "Frame %d\n%.1f fps" % (holder["gg"].frames, state["fps"])))
    menubar.add_cascade(label="Debug", menu=debug_m)

    help_m = tk.Menu(menubar, tearoff=0)
    help_m.add_command(label="About", command=about)
    menubar.add_cascade(label="Help", menu=help_m)
    root.config(menu=menubar)

    make_image()
    root.update_idletasks()
    width, height = 600, 400
    x = max(0, (root.winfo_screenwidth() - width) // 2)
    y = max(0, (root.winfo_screenheight() - height) // 2)
    root.geometry(f"{width}x{height}+{x}+{y}")
    root.resizable(False, False)

    def on_key(e, down):
        gg = holder["gg"]
        k = e.keysym.lower()
        if k in KEYS:
            if down:
                gg.joy |= KEYS[k]
            else:
                gg.joy &= ~KEYS[k]
        elif k == "return":
            gg.start = down
        elif down:
            if k == "p":
                toggle_pause()
            elif k == "r":
                reset()
            elif k == "m":
                mute_var.set(not mute_var.get())
            elif k == "f5":
                save_state()
            elif k == "f7":
                load_state()
            elif k == "f12":
                screenshot()
            elif k == "escape":
                root.destroy()

    root.bind("<KeyPress>", lambda e: on_key(e, True))
    root.bind("<KeyRelease>", lambda e: on_key(e, False))
    root.bind("<Control-o>", lambda e: open_rom())
    root.bind("<Command-o>", lambda e: open_rom())

    def tick():
        now = time.perf_counter()
        if state["paused"]:
            state["next"] = now
        else:
            behind = now - state["next"]
            gg = holder["gg"]
            gg.run_frame()
            if not mute_var.get():
                audio.push(gg.audio)
            state["next"] += 1.0 / FRAME_HZ
            if behind > 0.25:
                state["next"] = time.perf_counter()
            if behind < 0.03 or state["skip"] >= 2:
                draw()
                state["skip"] = 0
            else:
                state["skip"] += 1
            state["fps_n"] += 1
            if now - state["fps_t"] >= 1.0:
                state["fps"] = state["fps_n"] / (now - state["fps_t"])
                state["fps_n"] = 0
                state["fps_t"] = now
                update_status()
        delay = max(1, int((state["next"] - time.perf_counter()) * 1000))
        root.after(delay, tick)

    root.protocol("WM_DELETE_WINDOW", root.destroy)
    update_status()
    root.after(10, tick)
    root.mainloop()


# ---------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser(prog="cats_bluegear_emu0_1.py",
                                 description=APP + " " + COPY)
    ap.add_argument("rom", nargs="?", help="Game Gear / SMS ROM (default: demo cart)")
    ap.add_argument("--headless", type=int, metavar="FRAMES",
                    help="run N frames without a window (benchmark / tests)")
    ap.add_argument("--shot", metavar="PNG", help="with --headless: save a screenshot")
    ap.add_argument("--wav", metavar="WAV", help="with --headless: save the audio")
    ap.add_argument("--scale", type=int, default=3, help="window or screenshot scale")
    ap.add_argument("--selftest", action="store_true", help="run the CPU and VDP checks")
    args = ap.parse_args()
    if args.selftest:
        return selftest()
    if args.headless is not None:
        return headless(args.rom, args.headless, args.shot, args.wav, max(1, args.scale))
    gui(args.rom, max(1, args.scale))
    return 0


if __name__ == "__main__":
    sys.exit(main())
