# Part of this repository. New here (night note `mxor`). MIT OR Apache-2.0; see AGENTS.md.
"""Row counter for the membership circuit under "nets": every cell in exactly two XOR nets.

Model (docs/night/mxor.md, section 2): cells are the four cells X, Y, C, V of a row with the gate
V = Y + C + X*C; each cell lies in exactly two nets (its "own" net and its pointer's net); a net says the
XOR of its cells (and of the constant 1 where marked) is zero. Ports a cell does not need go to one "root"
net, whose equation is implied by all the others (every cell is in two nets, characteristic 2).

This script builds the whole membership statement (y = H(x|0x11..), the leaf H(x|0x22..), 32 levels of the
path, the packing of the 8 public words, the anchors) with the gadget of mxor.md section 3, checks on random
witnesses that every net and every gate holds on the honest values and that the digests are Keccak-256's, that
every cell is in exactly two nets, and counts the rows.

It does NOT model the own-label structure a cheap verifier needs (a low-degree tau): see mxor.md section 2.3.
Run: python3 -I count_nets.py [--levels 32] [--seed 1]
"""
import random, sys
from array import array

# ---------------------------------------------------------------- Keccak reference
RC = [0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B,
      0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088,
      0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
      0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
      0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]
ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56], [27, 20, 39, 8, 14]]  # ROT[x][y]
M64 = (1 << 64) - 1


def rol(v, r):
    r %= 64
    return ((v << r) | (v >> (64 - r))) & M64 if r else v


def keccak_f_ref(A):  # A[x][y] lanes
    A = [row[:] for row in A]
    for rc in RC:
        C = [A[x][0] ^ A[x][1] ^ A[x][2] ^ A[x][3] ^ A[x][4] for x in range(5)]
        D = [C[(x - 1) % 5] ^ rol(C[(x + 1) % 5], 1) for x in range(5)]
        A = [[A[x][y] ^ D[x] for y in range(5)] for x in range(5)]
        B = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                B[y][(2 * x + 3 * y) % 5] = rol(A[x][y], ROT[x][y])
        A = [[B[x][y] ^ (~B[(x + 1) % 5][y] & B[(x + 2) % 5][y] & M64) for y in range(5)] for x in range(5)]
        A[0][0] ^= rc
    return A


def keccak256(data: bytes) -> bytes:
    assert len(data) < 136
    block = bytearray(data) + bytearray(136 - len(data))
    block[len(data)] ^= 0x01
    block[135] ^= 0x80
    A = [[0] * 5 for _ in range(5)]
    for i in range(17):
        A[i % 5][i // 5] = int.from_bytes(block[8 * i:8 * i + 8], 'little')
    A = keccak_f_ref(A)
    return b''.join(A[i % 5][i // 5].to_bytes(8, 'little') for i in range(4))


assert keccak256(b'').hex() == 'c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470'


def target(x, y, z):  # where a[x][y] bit z lands after rho and pi
    return (y, (2 * x + 3 * y) % 5, (z + ROT[x][y]) % 64)


# ---------------------------------------------------------------- the net circuit
class Val:
    """A bit: cells holding `base` with spare ports (a cell listed twice has two), plus a constant."""
    __slots__ = ('h', 'c', 'bit')

    def __init__(self, h, c, bit):
        self.h, self.c, self.bit = h, c, bit


class Circ:
    def __init__(self):
        self.rows = {}          # kind -> count
        self.nrows = 0
        self.val = bytearray()  # honest bit of each cell
        self.ports = bytearray()
        self.nets = 0
        self.root = 0           # ports sent to the root net
        self.root_xor = 0
        self.one = None

    def row(self, kind, x, y, c):
        """A row with honest values x, y, c and v = y ^ (c & ~x); returns its first cell (X, Y, C, V)."""
        base = len(self.val)
        v = y ^ (c & (1 - x))
        self.val.extend((x, y, c, v))
        self.ports.extend((0, 0, 0, 0))
        self.rows[kind] = self.rows.get(kind, 0) + 1
        self.nrows += 1
        return base

    def net(self, cells, const=0):
        if const:
            cells = cells + [self.take(self.one)]
        s = 0
        for c in cells:
            assert self.ports[c] < 2, 'a cell in three nets'
            self.ports[c] += 1
            s ^= self.val[c]
        assert s == 0, 'net does not hold'
        self.nets += 1

    def pendant(self, cell):  # a cell forced to zero: alone in a net
        assert self.val[cell] == 0
        self.net([cell])

    def take(self, v):
        if v is self.one and len(v.h) == 1:
            self.fanout(v)
        assert v.h, 'value with no port left'
        return v.h.pop()

    def ensure(self, v, k):
        while len(v.h) < k:
            self.fanout(v)

    def fanout(self, v):
        """X = 0, C = 0, Y := a copy of v's base, V = Y: one port in, three out."""
        assert v.h, 'value with no port left'
        r = self.row('fanout', 0, self.val[v.h[-1]], 0)
        self.net([r + 1, v.h.pop()])
        self.pendant(r)
        self.pendant(r + 2)
        v.h += [r + 1, r + 3, r + 3]

    def define(self, cell, vals, extra_const=0):
        """Net {cell} + one port of each val: cell := XOR of the vals' bases and constants."""
        const = extra_const
        cells = [cell]
        for v in vals:
            if v.h:
                cells.append(self.take(v))
            const ^= v.c
        self.net(cells, const)

    def finish(self):
        for c in range(len(self.ports)):
            while self.ports[c] < 2:
                self.ports[c] += 1
                self.root += 1
                self.root_xor ^= self.val[c]
        assert self.root_xor == 0


def const_val(bit):
    return Val([], bit, bit)


# ---------------------------------------------------------------- Keccak-f by the gadget
PRUNE = True  # the last round computes only the digest's four lanes


def keccak_f(cc: Circ, a_in):
    """a_in[x][y][z]: a Val with two ports (its column's P-net and its target) or a constant Val.

    The gadget (mxor.md section 3): rows of round k at (x, y, z) are X = b[x+1], C = b[x+2] (the "holders" of
    the b values), Y = b[x][y] (lane y = 0) or b[x][y] + D_x(z) (y > 0), V = Y + p. One theta row a column
    (0, P_{x-1}(z), P_{x+1}(z-1), D_x(z)) and fan-out rows (0, D, 0, D) for D's five uses.
    """
    bits = [[sum(a_in[x][y][z].bit << z for z in range(64)) for y in range(5)] for x in range(5)]
    def theta(a):
        P = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
        D = [P[(x - 1) % 5] ^ rol(P[(x + 1) % 5], 1) for x in range(5)]
        b = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                b[y][(2 * x + 3 * y) % 5] = rol(a[x][y] ^ D[x], ROT[x][y])
        return P, D, b
    P_m1, D_m1, b = theta(bits)
    rounds = []  # (b, a after iota, P, D)
    for k in range(24):
        a = [[b[x][y] ^ (~b[(x + 1) % 5][y] & b[(x + 2) % 5][y] & M64) for y in range(5)] for x in range(5)]
        a[0][0] ^= RC[k]
        P, D, bn = theta(a)
        rounds.append((b, a, P, D))
        b = bn
    assert [[rounds[23][1][x][y] for y in range(5)] for x in range(5)] == keccak_f_ref(bits)
    bit = lambda w, z: (w >> z) & 1
    POS = [(x, y, z) for x in range(5) for y in range(5) for z in range(64)]

    def needed_rows(k):
        if k == 23 and PRUNE:
            return {(x, 0, z) for x in range(4) for z in range(64)}
        return set(POS)

    def a_rows(P):
        A = {}
        for x in range(5):
            for z in range(64):
                A[x, z] = cc.row('theta', 0, bit(P[(x - 1) % 5], z), bit(P[(x + 1) % 5], (z - 1) % 64))
                cc.pendant(A[x, z])
        for x in range(5):
            for z in range(64):  # C_A copies the Y_A where that P is defined
                cc.net([A[x, z] + 2, A[(x + 2) % 5, (z - 1) % 64] + 1])
        return A

    def chi_rows(k):
        b = rounds[k][0]
        R = {}
        for (x, y, z) in sorted(needed_rows(k)):
            yv = bit(b[x][y], z)
            if k < 23 and y > 0:
                yv ^= bit(rounds[k][3][x], z)
            R[x, y, z] = cc.row('chi', bit(b[(x + 1) % 5][y], z), yv, bit(b[(x + 2) % 5][y], z))
        return R

    def holders(R, X, Y, Z):  # the cells of round R holding b[X][Y][Z]: X of row X-1, C of row X-2
        cells = []
        if ((X - 1) % 5, Y, Z) in R:
            cells.append(R[(X - 1) % 5, Y, Z])
        if ((X - 2) % 5, Y, Z) in R:
            cells.append(R[(X - 2) % 5, Y, Z] + 2)
        return cells

    def set_b(Rn, t, vals, bitv):
        """Define b' at t in round Rn: the first holder := XOR of vals, the second copies it."""
        hs = holders(Rn, *t)
        if not hs:
            return None
        cc.define(hs[0], vals)
        for h in hs[1:]:
            cc.net([h, hs[0]])
        return Val([hs[-1]], 0, bitv)

    def theta_out(k, Rn, src_val, D, Dv):
        """b^{k+1} at the targets: Val per target. src_val(x, y, z) gives the a- or V-side Val of a source."""
        bv = {}
        for (x, y, z) in POS:
            t = target(x, y, z)
            vals = src_val(x, y, z)
            bv[t] = set_b(Rn, t, vals, bit(rounds[k + 1][0][t[0]][t[1]], t[2]))
        return bv

    # theta before round 0: P from the input bits, every target := a + D
    A = a_rows(P_m1)
    for x in range(5):
        for z in range(64):
            cc.define(A[(x + 1) % 5, z] + 1, [a_in[x][y][z] for y in range(5)])
    R = chi_rows(0)
    Dv = {}
    for x in range(5):
        for z in range(64):
            Dv[x, z] = Val([A[x, z] + 3, A[x, z] + 3], 0, bit(D_m1[x], z))
            cc.ensure(Dv[x, z], 5)
    bv = {}
    for (x, y, z) in POS:
        t = target(x, y, z)
        bv[t] = set_b(R, t, [a_in[x][y][z], Dv[x, z]], bit(rounds[0][0][t[0]][t[1]], t[2]))
    for k in range(24):
        if k == 23:
            for (x, y, z), r in R.items():  # Y := b, so V = a (iota as a constant)
                cc.net([r + 1, cc.take(bv[x, y, z])])
            return [[[Val([R[x, y, z] + 3, R[x, y, z] + 3], (RC[23] >> z) & 1 if (x, y) == (0, 0) else 0,
                          bit(rounds[23][1][x][y], z)) if (x, y, z) in R else None
                      for z in range(64)] for y in range(5)] for x in range(5)]
        A = a_rows(rounds[k][2])
        Rn = chi_rows(k + 1)
        Dv = {(x, z): Val([A[x, z] + 3, A[x, z] + 3], 0, bit(rounds[k][3][x], z)) for x in range(5) for z in range(64)}
        for x in range(5):  # D's uses: the Y-nets of lanes 1..4 and lane 0's target
            for z in range(64):
                uses = 4 + (1 if holders(Rn, *target(x, 0, z)) else 0)
                cc.ensure(Dv[x, z], uses)
        for (x, y, z), r in R.items():
            if y == 0:
                cc.net([r + 1, cc.take(bv[x, y, z])])            # Y = b
            else:
                cc.define(r + 1, [bv[x, y, z], Dv[x, z]])        # Y = b + D
        for x in range(5):
            for z in range(64):  # P-net: the five V (a_0 - iota, a_y + D for y > 0; 4 D cancel), plus iota
                iota = (RC[k] >> z) & 1 if x == 0 else 0
                cc.net([A[(x + 1) % 5, z] + 1] + [R[x, y, z] + 3 for y in range(5)], iota)
        bvn = {}
        for (x, y, z) in POS:
            t = target(x, y, z)
            bt = bit(rounds[k + 1][0][t[0]][t[1]], t[2])
            V = Val([R[x, y, z] + 3], 0, 0)
            if y == 0:
                iota = (RC[k] >> z) & 1 if x == 0 else 0
                bvn[t] = set_b(Rn, t, [V, Dv[x, z], const_val(iota)], bt)   # b' = V + D (+ iota)
            else:
                bvn[t] = set_b(Rn, t, [V], bt)                               # b' = V
        R, bv = Rn, bvn


# ---------------------------------------------------------------- the membership statement
def bits_of(bs):
    return [(bs[i // 8] >> (i % 8)) & 1 for i in range(8 * len(bs))]


def membership(levels, seed):
    rng = random.Random(seed)
    cc = Circ()
    for k in range(11):
        cc.row('anchor', 0, 0, 0)  # the pins (their cells' nets are not modelled: 11 rows)
    one = cc.row('anchor', 0, 0, 1)   # a pinned 1 (its V); modelled as a value with two ports
    cc.one = Val([one + 3, one + 3], 0, 1)
    cc.ports[one] = cc.ports[one + 1] = cc.ports[one + 2] = 2

    def inp(b):
        r = cc.row('input', b, b, b)
        cc.net([r, r + 3]); cc.net([r + 1, r]); cc.net([r + 2, r + 1])
        return Val([r + 2, r + 3], 0, b)

    def state(msg):  # 64-byte message as 512 Vals
        st = [[[const_val(0) for _ in range(64)] for _ in range(5)] for _ in range(5)]
        for i, v in enumerate(msg):
            st[(i // 64) % 5][(i // 64) // 5][i % 64] = v
        st[8 % 5][8 // 5][0] = const_val(1)
        st[16 % 5][16 // 5][63] = const_val(1)
        return st

    def digest(out):
        return [out[(i // 64) % 5][(i // 64) // 5][i % 64] for i in range(256)]

    def check(dig, ref):
        got = [cc.val[v.h[0]] ^ v.c if v.h else v.c for v in dig]
        assert got == bits_of(ref), 'digest differs from Keccak-256'

    xb = bytes(rng.randrange(256) for _ in range(32))
    x = [inp(b) for b in bits_of(xb)]
    for v in x:  # four uses: two hashes, each its P-net and its target
        while len(v.h) < 4:
            cc.fanout(v)
    y = digest(keccak_f(cc, state(x[:] + [const_val(b) for b in bits_of(bytes([0x11]) * 32)])))
    check(y, keccak256(xb + bytes([0x11]) * 32))
    node = digest(keccak_f(cc, state(x[:] + [const_val(b) for b in bits_of(bytes([0x22]) * 32)])))
    node_bytes = keccak256(xb + bytes([0x22]) * 32)
    check(node, node_bytes)
    for _ in range(levels):
        sb = bytes(rng.randrange(256) for _ in range(32))
        sib = [inp(b) for b in bits_of(sb)]
        d = rng.randrange(2)
        dv = inp(d)
        left, right, prev_x = [], [], None
        # selection: S = (keep, node, differ) -> left; R = (0, left, differ) -> right
        for i in range(256):
            n, s = node[i].bit, sib[i].bit
            diff = n ^ s
            S = cc.row('select', 1 - d, n, diff)
            if prev_x is None:
                cc.define(S, [dv], extra_const=1)       # keep = not direction
            else:
                cc.net([S, prev_x])                     # the keep chain through the X cells
            prev_x = S
            cc.define(S + 2, [node[i], sib[i]])         # differ
            cc.define(S + 1, [node[i]])                 # Y = node
            l = cc.val[S + 3]
            Rr = cc.row('select', 0, l, diff)
            cc.pendant(Rr)
            cc.net([Rr + 1, S + 3])
            cc.net([Rr + 2, S + 2])
            left.append(Val([S + 3, Rr + 1], 0, l))
            right.append(Val([Rr + 3, Rr + 3], 0, l ^ diff))
        nb = bytes(node_bytes)
        lb, rb = (sb, nb) if d else (nb, sb)
        node = digest(keccak_f(cc, state(left + right)))
        node_bytes = keccak256(lb + rb)
        check(node, node_bytes)
    # the packing of the eight public words: 63 rows a word, X the constant 3 (a chain), bits one port each
    for word in range(8):
        src = y if word < 4 else node
        bits = [src[8 * (8 * (word % 4) + 7 - j // 8) + j % 8] for j in range(64)]
        for j in range(63):
            r = cc.row('packing', 0, 0, 0)  # over K: values not modelled, ports counted
            cc.ports[r] = 2
            if bits[62 - j].h:
                cc.take(bits[62 - j]); cc.ports[r + 1] = 2
    cc.finish()
    return cc


if __name__ == '__main__':
    levels = int(sys.argv[sys.argv.index('--levels') + 1]) if '--levels' in sys.argv else 32
    seed = int(sys.argv[sys.argv.index('--seed') + 1]) if '--seed' in sys.argv else 1
    cc = membership(levels, seed)
    perms = 2 + levels
    print(f'levels {levels}, Keccak-f {perms}, ANDs {perms * 24 * 1600}')
    for k, n in sorted(cc.rows.items()):
        print(f'  {k:8s} {n:10,d}')
    print(f'rows {cc.nrows:,d} of 2^21 = {1 << 21:,d}: {cc.nrows / (1 << 21):.1%}, '
          f'{cc.nrows / (perms * 24 * 1600):.4f} a Keccak AND; nets {cc.nets:,d}, root ports {cc.root:,d}')
    print('every net and gate holds on the honest values, every cell in two nets, digests = Keccak-256')
