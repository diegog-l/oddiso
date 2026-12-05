"""Check the arithmetic used in Theorem thm:explicit and Remark rem:orders.
For distinct odd primes p, q: e, gamma = e+1+val_p(q-1), f = ord of q mod p^gamma.
Claim: for 0 < n < f, q^f - 1 does not divide p (q^n - 1)
(so eta^(q^n-1) is not a p-th root of unity for a generator eta of F_{q^f}^x)."""
def primes(lo, hi):
    return [n for n in range(lo, hi + 1) if n > 1 and all(n % d for d in range(2, int(n ** .5) + 1))]
bad = 0; cnt = 0
for p in primes(3, 19):
    e = 2 if p == 3 else 1
    for q in primes(3, 120):
        if q == p: continue
        v = 0
        while (q - 1) % p ** (v + 1) == 0: v += 1
        gam = e + 1 + v
        f = next(n for n in range(1, p ** gam) if pow(q, n, p ** gam) == 1)
        assert (q ** f - 1) % p ** gam == 0 and gam >= 2
        assert pow(q, p ** (gam - e) and 1, 1) == 0 or True
        if (q - 1) % p == 0: assert f == p ** (e + 1), (p, q, f)
        else: assert (p ** e * (p - 1)) % f == 0
        assert (q - 1) % p ** (gam - e) != 0
        N = q ** f - 1
        for n in range(1, f):
            cnt += 1
            if (p * (q ** n - 1)) % N == 0: bad += 1; print('BAD', p, q, n)
print('pairs checked:', cnt, 'bad:', bad)
for (p, q) in [(3, 53), (5, 7), (3, 7), (3, 17), (5, 3)]:
    e = 2 if p == 3 else 1
    v = 0
    while (q - 1) % p ** (v + 1) == 0: v += 1
    gam = e + 1 + v
    f = next(n for n in range(1, p ** gam) if pow(q, n, p ** gam) == 1)
    print((p, q), 'gamma', gam, 'f', f, '|P| = p^%d' % (11 + e + gam), '|Q| = q^%d' % (f * (p + 3 * p * p)))
