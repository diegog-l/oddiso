# Exact checks of the facts about the p-group P used in the paper.
# A~ = R5 u + R2 y + R3 w  (F_p^10, row vectors, right action).
import itertools, sys

def run(p):
    n = 10
    U = [0, 1, 2, 3, 4]; Y = [5, 6]; W = [7, 8, 9]
    def zero(): return [[0]*n for _ in range(n)]
    def ident():
        m = zero()
        for i in range(n): m[i][i] = 1
        return m
    def mul(A, B):
        return [[sum(A[i][k]*B[k][j] for k in range(n)) % p for j in range(n)] for i in range(n)]
    def add(A, B, c=1):
        return [[(A[i][j] + c*B[i][j]) % p for j in range(n)] for i in range(n)]
    def power(A, e):
        R = ident()
        for _ in range(e): R = mul(R, A)
        return R
    def vm(v, A):
        return [sum(v[k]*A[k][j] for k in range(n)) % p for j in range(n)]
    # T: row i -> image of basis vector i
    T = zero()
    for blk in (U, Y, W):
        for a, b in zip(blk, blk[1:]): T[a][b] = 1
    D = zero()
    D[5][4] = (-1) % p          # D(y) = -T^4 u
    D[7][2] = 1; D[8][3] = 1; D[9][4] = 1   # D(T^k w) = T^{k+2} u
    I = ident()
    T2 = mul(T, T)
    Sm = ident()
    for i in U + W:
        for j in range(n): Sm[i][j] = (I[i][j] + T2[i][j]) % p
    Tm = add(I, T)
    Am = add(I, D)
    assert mul(T, D) == mul(D, T), "D is T-linear"
    for A_, B_ in itertools.combinations((Sm, Tm, Am), 2):
        assert mul(A_, B_) == mul(B_, A_), "actions commute"
    tau = 2 if p == 3 else 1
    assert power(Sm, p) == I and power(Am, p) == I and power(Tm, p**tau) == I
    assert power(Tm, p**(tau-1)) != I
    def e(i):
        v = [0]*n; v[i] = 1; return v
    z0, z1, v, m, y = e(4), e(6), e(9), e(3), e(5)
    sub = lambda A: add(A, I, -1)
    S1, T1, A1 = sub(Sm), sub(Tm), sub(Am)
    # (b)
    for g in (S1, T1, A1):
        assert vm(z0, g) == [0]*n and vm(z1, g) == [0]*n
    assert vm(v, S1) == [0]*n and vm(v, T1) == [0]*n and vm(v, A1) == z0
    # (c) table
    neg = lambda x: [(-c) % p for c in x]
    assert (vm(y, S1), vm(y, T1), vm(y, A1)) == ([0]*n, z1, neg(z0))
    assert (vm(m, S1), vm(m, T1), vm(m, A1)) == ([0]*n, z0, [0]*n)
    # rank / span helpers
    def rref(rows):
        rows = [r[:] for r in rows]; piv = []; r = 0
        ncol = len(rows[0]) if rows else 0
        for c in range(ncol):
            pr = next((i for i in range(r, len(rows)) if rows[i][c] % p), None)
            if pr is None: continue
            rows[r], rows[pr] = rows[pr], rows[r]
            inv = pow(rows[r][c], -1, p)
            rows[r] = [(x*inv) % p for x in rows[r]]
            for i in range(len(rows)):
                if i != r and rows[i][c] % p:
                    f = rows[i][c]
                    rows[i] = [(a-f*b) % p for a, b in zip(rows[i], rows[r])]
            piv.append(c); r += 1
        return rows[:r], piv
    def in_span(vec, rows):
        r1, _ = rref(rows) if rows else ([], [])
        r2, _ = rref(rows + [vec])
        return len(r1) == len(r2)
    # (d'): for c = a^l s^i t^j, i != 0:  z0 in (R5u)(c-1),  v in (R3w+R5u)(c-1)
    cnt = 0
    for l in range(p):
        for i in range(1, p):
            for j in range(p**tau):
                c = mul(mul(power(Am, l), power(Sm, i)), power(Tm, j))
                c1 = sub(c)
                MU = [vm(e(k), c1) for k in U]
                MW = [vm(e(k), c1) for k in U + W]
                assert in_span(z0, MU), ("d1", l, i, j)
                assert in_span(v, MW), ("d2", l, i, j)
                cnt += 1
    # stabilizers in <s,t> of characters of R5u non-trivial on z0 are trivial:
    # equivalent to z0 in (R5u)(c-1) for every c = s^i t^j != 1 (as an operator on R5u)
    for i in range(p):
        for j in range(p**tau):
            if i == 0 and j == 0: continue
            c1 = sub(mul(power(Sm, i), power(Tm, j)))
            assert in_span(z0, [vm(e(k), c1) for k in U]), ("stab", i, j)
    # (e): no pairwise commuting a' in aN, s' in svN, t' in tN
    NT = U + Y                      # coordinates of N~
    es = range(p) if p == 3 else [0]
    for e1, e2, e3 in itertools.product(es, repeat=3):
        c1 = mul(Sm, power(Tm, p*e1)); c2 = power(Tm, 1 + p*e2); c3 = mul(Am, power(Tm, p*e3))
        g1, g2, g3 = sub(c1), sub(c2), sub(c3)
        # unknowns nu1,nu2,nu3 in N~ (7 coords each). alpha1 = v + nu1, alpha2 = nu2, alpha3 = nu3
        # [c a, c' a'] = a(c'-1) - a'(c-1)
        eqs = []
        def lin(k, g, sign):      # coefficient rows for nu_k * g with sign
            rows = []
            for comp in range(n):
                row = [0]*21
                for idx, b in enumerate(NT):
                    row[7*k + idx] = (sign * g[b][comp]) % p
                rows.append(row)
            return rows
        def combine(r1, r2, const):
            return [[(a+b) % p for a, b in zip(x, y)] + [cst % p] for x, y, cst in zip(r1, r2, const)]
        # [s',t'] = (v+nu1) g2 - nu2 g1 = 0  ->  nu1 g2 - nu2 g1 = - v g2
        eqs += combine(lin(0, g2, 1), lin(1, g1, -1), neg(vm(v, g2)))
        # [t',a'] = nu2 g3 - nu3 g2 = 0
        eqs += combine(lin(1, g3, 1), lin(2, g2, -1), [0]*n)
        # [s',a'] = (v+nu1) g3 - nu3 g1 = 0 -> nu1 g3 - nu3 g1 = - v g3
        eqs += combine(lin(0, g3, 1), lin(2, g1, -1), neg(vm(v, g3)))
        _, piv = rref(eqs)
        assert 21 in piv, ("commuting lifts exist!", e1, e2, e3)
    # W0: exponent.  (g rho)^p = rho (g-1)^{p-1} on R3
    return cnt

for p in (3, 5, 7, 11):
    c = run(p)
    print("p = %d: all checks passed (%d elements c outside S tested)" % (p, c))
