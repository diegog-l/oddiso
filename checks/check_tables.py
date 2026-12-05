"""Exact check of the tables of Proposition prop:six and Appendix A of odd_iso_family.tex.

All modules are monomial in the bases of Lemma lem:models, so every identity is an
identity between exponents of omega modulo p.  We check, for each odd prime p <= pmax:

  * the 4 x 6 intertwiners of the table are homomorphisms V -> V^{rho_r}
    (F(b g) = F(b) rho_r(g) for b a basis vector, g in {w0, s, t});
  * the action on H_1 (pi_phi -> pi_phi') for all six rho_r;
  * the action on H_2 (sigma_Phi -> sigma_Phi') for rho_1,2,3,4,6;
  * the action of rho_5 on H_2 (Fourier side), exactly, over a prime field F_l with
    l = 1 mod p (omega = an element of order p), for a random odd function Phi.

Pure Python 3, no dependencies.  Usage: python check_tables.py [pmax]   (default 11)
"""
import sys

def primes(lo, hi):
    return [n for n in range(lo, hi + 1) if all(n % d for d in range(2, int(n ** .5) + 1))]

def run(p):
    inv = lambda x: pow(x % p, p - 2, p)
    i2, i4, i8 = inv(2), inv(4), inv(8)
    B = lambda n: n * (n + 1) * i2 % p                  # binom(n+1, 2)
    C = lambda j: j * (j + 1) * (j + 2) * inv(6) % p    # binom(j+2, 3), p >= 5
    F = range(p)
    ok = {}

    # --- modules: generator -> (basis index -> (new index, exponent)) -------------
    def modU():
        lam = 1
        return {'w0': lambda m: (m, -m), 'w1': lambda m: (m, 1), 'v': lambda m: (m, 0),
                's': lambda m: (m, 0), 't': lambda m: ((m + 1) % p, 0),
                'z': lambda m: (m, lam), 'zi': lambda m: (m, -lam)}, list(F)
    def modV(c, lam):
        return {'w0': lambda b: (b, c * (B(b[1]) - b[0])), 'w1': lambda b: (b, -c * b[1]),
                'v': lambda b: (b, c), 's': lambda b: (((b[0] + 1) % p, b[1]), 0),
                't': lambda b: ((b[0], (b[1] + 1) % p), 0),
                'z': lambda b: (b, lam), 'zi': lambda b: (b, -lam)}, [(i, j) for i in F for j in F]
    mods = {'U1': modU(), 'U2': modV(1, 1), 'T1': modV(1, 2), 'T2': modV(2, 2)}

    # vectors: dict index -> exponent (each coefficient is a single power of omega)
    def act(vec, word, M):
        out = {}
        for b, e in vec.items():
            for g in word:
                b, de = M[g](b); e += de
            assert b not in out
            out[b] = e % p
        return out

    rho = {1: {'w0': ['w0', 'z']}, 2: {'t': ['t', 'z']}, 3: {'s': ['s', 'v']},
           4: {'t': ['t', 's']}, 5: {'w0': ['s', 'w0']},
           6: {'s': ['s', 'w1', 'zi'], 't': ['t', 'w0']}}
    rs = [1, 2, 3, 4, 5] + ([6] if p >= 5 else [])

    def K(c):
        return lambda b: {((b[0] + n) % p, b[1]): (-c * B(n)) % p for n in F}
    mono = lambda fn: (lambda b: dict([fn(b)]))
    sh = lambda b, di, dj: ((b[0] + di) % p, (b[1] + dj) % p)
    table = {
        1: {'U1': mono(lambda m: ((m + 1) % p, 0)), 'U2': mono(lambda b: (sh(b, 1, 0), 0)),
            'T1': mono(lambda b: (sh(b, 2, 0), 0)), 'T2': mono(lambda b: (sh(b, 1, 0), 0))},
        2: {'U1': mono(lambda m: (m, m)), 'U2': mono(lambda b: (b, b[1])),
            'T1': mono(lambda b: (b, 2 * b[1])), 'T2': mono(lambda b: (b, 2 * b[1]))},
        3: {'U1': mono(lambda m: (m, 0)), 'U2': mono(lambda b: (b, b[0])),
            'T1': mono(lambda b: (b, b[0])), 'T2': mono(lambda b: (b, 2 * b[0]))},
        4: {'U1': mono(lambda m: (m, 0)), **{k: mono(lambda b: (sh(b, b[1] + 1, 1), 0)) for k in ('U2', 'T1', 'T2')}},
        5: {'U1': mono(lambda m: (m, 0)), 'U2': K(1), 'T1': K(1), 'T2': K(2)},
    }
    if p >= 5:
        table[6] = {'U1': mono(lambda m: (m, -B(m))),
                    'U2': mono(lambda b: (b, -b[0] * (b[1] + 1) + C(b[1]))),
                    'T1': mono(lambda b: (b, -b[0] * (b[1] + 2) + C(b[1]))),
                    'T2': mono(lambda b: (b, -2 * b[0] * (b[1] + 1) + 2 * C(b[1])))}

    def apply_f(f, vec):
        out = {}
        for b, e in vec.items():
            for b2, e2 in f(b).items():
                assert b2 not in out
                out[b2] = (e + e2) % p
        return out

    # --- 1. intertwiners ---------------------------------------------------------
    good = True
    for r in rs:
        for name, (M, basis) in mods.items():
            f = table[r][name]
            for b in basis:
                for g in ('w0', 's', 't'):
                    lhs = apply_f(f, act({b: 0}, [g], M))
                    rhs = act(apply_f(f, {b: 0}), rho[r].get(g, [g]), M)
                    good &= (lhs == rhs)
    ok['intertwiners'] = good

    # --- 2. H_1 ------------------------------------------------------------------
    # claimed: phi'(y) = omega^{mu(y)} phi(y - a), up to a global scalar
    H1 = {1: (1, lambda y: 0), 2: (0, lambda y: -y), 3: (0, lambda y: y),
          4: (-1, lambda y: 0), 6: (0, lambda y: y * (y - 1) * i2)}
    good = True
    for r in [x for x in rs if x != 5]:
        a, mu = H1[r]
        consts = set()
        for m in F:
            for i in F:
                for j in F:
                    (m2, e1), = table[r]['U1'](m).items()
                    ((i2_, j2), e2), = table[r]['U2']((i, j)).items()
                    y = (m2 - j2) % p
                    lhs_idx = ((i2_ + m2 - j2) % p, (j2 - 1) % p)
                    x = (m - j) % p
                    (rhs_idx, e3), = table[r]['T1'](((i + x) % p, (j - 1) % p)).items()
                    good &= (lhs_idx == rhs_idx) and ((y - a) % p == x)
                    consts.add((e3 - e1 - e2 - mu(y)) % p)
        good &= len(consts) == 1
    # rho_5: f1 = id and f2 = g1 = K_1 commute with pi_phi(u_m (x) .) -- exact, phi generic
    for m in F:
        for i in F:
            for j in F:
                x = (m - j) % p
                lhs = {((b[0] + x) % p, (b[1] - 1) % p): e for b, e in K(1)((i, j)).items()}
                rhs = K(1)(((i + x) % p, (j - 1) % p))
                good &= lhs == rhs
    ok['H1'] = good

    # --- 3. H_2, monomial cases ---------------------------------------------------
    def sig_idx(b1, b2):
        (i, j), (k, l) = b1, b2
        bb = (j - l) % p
        return ((i - k) % p, bb), (((i + k) * i2 - bb * bb * i8) % p, (j + l) * i2 % p)
    # claimed: Phi'(A, Bb) = omega^{nu(A, Bb)} Phi(Tinv(A, Bb)), up to a global scalar
    H2 = {1: (lambda A, Bb: (A, Bb), lambda A, Bb: 0), 2: (lambda A, Bb: (A, Bb), lambda A, Bb: 0),
          3: (lambda A, Bb: (A, Bb), lambda A, Bb: -Bb * Bb * i4),
          4: (lambda A, Bb: ((A - Bb) % p, Bb), lambda A, Bb: 0),
          6: (lambda A, Bb: (A, Bb), lambda A, Bb: A * Bb * i2)}
    good = True
    V = [(i, j) for i in F for j in F]
    for r in [x for x in rs if x != 5]:
        Tinv, nu = H2[r]
        consts = set()
        for b1 in V:
            for b2 in V:
                if b1 == b2:
                    continue
                (c1, e1), = table[r]['U2'](b1).items()
                (c2, e2), = table[r]['U2'](b2).items()
                (A, Bb), lidx = sig_idx(c1, c2)
                ab, ridx0 = sig_idx(b1, b2)
                (ridx, e3), = table[r]['T2'](ridx0).items()
                good &= (lidx == ridx) and (Tinv(A, Bb) == ab)
                consts.add((e3 - e1 - e2 - nu(A, Bb)) % p)
        good &= len(consts) == 1
    ok['H2 (rho 1,2,3,4,6)'] = good

    # --- 4. rho_5 on H_2, exactly, over a prime field F_l with l = 1 mod p ----------
    isprime = lambda n: n > 1 and all(n % dd for dd in range(2, int(n ** .5) + 1))
    l = next(n for n in range(p + 1, 10 ** 6, p) if isprime(n))
    g = next(x for x in range(2, l) if pow(x, (l - 1) // p, l) != 1)
    w = pow(g, (l - 1) // p, l)                      # an element of order p
    W = [pow(w, e, l) for e in range(p)]
    import random
    rnd = random.Random(p)
    Phi = [[0] * p for _ in F]
    for a in F:
        for b in F:
            if (a, b) < ((-a) % p, (-b) % p):
                x = rnd.randrange(1, l)
                Phi[a][b] = x; Phi[(-a) % p][(-b) % p] = (-x) % l
    Pt = [[sum(Phi[a][b] * W[d * a % p] for a in F) % l for b in F] for d in F]      # Pt[d][b]
    Pt2 = [[W[(-d * d) % p] * Pt[d][b] % l for b in F] for d in F]
    pinv = pow(p, l - 2, l)
    Phi2 = [[sum(Pt2[d][b] * W[(-d * a) % p] for d in F) * pinv % l for b in F] for a in F]
    def Kvec(c, vec):
        out = {}
        for b, x in vec.items():
            for b2, e in K(c)(b).items():
                out[b2] = (out.get(b2, 0) + x * W[e % p]) % l
        return out
    def sigma(Ph, u, v):
        out = {}
        for b1, x in u.items():
            for b2, y in v.items():
                if b1 == b2:
                    continue
                (A, Bb), t = sig_idx(b1, b2)
                out[t] = (out.get(t, 0) + x * y * Ph[A][Bb]) % l
        return out
    good = True; ratio = None
    for b1 in V:
        for b2 in V:
            if b1 >= b2:
                continue
            lhs = sigma(Phi2, Kvec(1, {b1: 1}), Kvec(1, {b2: 1}))
            rhs = Kvec(2, sigma(Phi, {b1: 1}, {b2: 1}))
            for t in set(lhs) | set(rhs):
                x, y = lhs.get(t, 0), rhs.get(t, 0)
                if y:
                    r_ = x * pow(y, l - 2, l) % l
                    if ratio is None:
                        ratio = r_
                    good &= (r_ == ratio)
                else:
                    good &= (x == 0)
    good &= ratio not in (None, 0)
    ok['H2 rho5 (exact, mod %d)' % l] = good
    return ok


if __name__ == '__main__':
    pmax = int(sys.argv[1]) if len(sys.argv) > 1 else 11
    allok = True
    for p in primes(3, pmax):
        res = run(p)
        allok &= all(res.values())
        print('p = %d:' % p, res)
    print('ALL OK' if allok else 'FAILURE')
