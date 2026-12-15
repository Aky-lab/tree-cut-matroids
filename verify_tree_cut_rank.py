"""Independent finite-field checks for the tree cut rank theorem."""

from functools import lru_cache
from itertools import combinations
from math import comb
from random import Random

from helpers import trees_up_to
from helpers import det, incidence, prod, transformed

P = 2147483647
rng = Random(60130)


def splits(n, S):
    out = []
    for i, (u, v) in enumerate(S):
        side = 1 << v
        for _ in range(n):
            for j, (x, y) in enumerate(S):
                if i != j and (side >> x & 1 or side >> y & 1):
                    side |= (1 << x) | (1 << y)
        assert not (side >> u & 1)
        out.append(side)
    return out


def factors(S):
    return [[(rng.randrange(P), rng.randrange(P)) for _ in range(2)] for _ in S]


def mul(seq):
    v = [1]
    for a, b in seq:
        v = [(a * x + b * y) % P for x, y in zip(v + [0], [0] + v)]
    return v


def vectors(n, sides, C, skip=-1):
    return [
        mul(C[j][s >> i & 1] for j, s in enumerate(sides) if j != skip)
        for i in range(n)
    ]


def admissibility(n, S, pairs):
    parts = [
        w
        for w in range(1, 1 << n)
        if sum((w >> i) & (w >> j) & 1 for i, j in S) + 1 == w.bit_count()
    ]
    rules = {}
    for A in parts:
        bits = sum(
            1 << l for l, (i, j) in enumerate(pairs) if A >> i & 1 and A >> j & 1
        )
        if bits:
            rules[bits] = A.bit_count() - 1
    for A, B in combinations(parts, 2):
        if A & B:
            continue
        bits = sum(
            1 << l
            for l, (i, j) in enumerate(pairs)
            if (A >> i & 1 and B >> j & 1) or (B >> i & 1 and A >> j & 1)
        )
        rules[bits] = A.bit_count() + B.bit_count() - 1
    return rules


def rankrows(w, rows):
    pivots = {}
    while w:
        b = w & -w
        w -= b
        v = rows[b]
        while any(v):
            j = next(i for i, t in enumerate(v) if t)
            if j not in pivots:
                pivots[j] = v
                break
            u = pivots[j]
            v = [(x * u[j] - y * v[j]) % P for x, y in zip(v, u)]
    return len(pivots)


def complete(n, S):
    pairs = list(combinations(range(n), 2))
    sides = splits(n, S)
    K = transformed(vectors(n, sides, factors(S)))
    rows = {1 << i: [x % P for x in K[e]] for i, e in enumerate(pairs)}
    rules = admissibility(n, S, pairs)
    watch = {b: [] for b in rows}
    for R, k in rules.items():
        for b, bucket in watch.items():
            if b & R:
                bucket.append((R, k))

    @lru_cache(None)
    def cover(mask):
        if mask == 0:
            return 0
        return min(k + cover(mask & ~R) for R, k in watch[mask & -mask])

    def passes(v):
        return all(
            (v & w).bit_count() <= k for w, k in rules.items() if w.bit_count() > k
        )

    total = indep = 0
    if n <= 6:
        masks = range(1 << len(pairs))
    else:
        masks = (sum(L) for L in combinations(rows, n - 1))
    for mask in masks:
        r = rankrows(mask, rows)
        assert (r == mask.bit_count()) == passes(mask), (n, S, mask)
        if n <= 6:
            assert r == cover(mask)
        total += 1
        indep += int(r == mask.bit_count())
    cover.cache_clear()
    return total, indep


def scalar(a, b, flip=False):
    return a[0] * b[1] - a[1] * b[0] if not flip else a[0] * b[0] - a[1] * b[1]


def evalp(row, x):
    val = 0
    for a in reversed(row):
        val = (val * x + a) % P
    return val


def orient(S):
    rng.shuffle(S)
    return [e if rng.randrange(2) else e[::-1] for e in S]


def path_tree(n):
    v = list(range(n))
    rng.shuffle(v)
    return orient([(rng.choice(v[:i]), v[i]) for i in range(1, n)])


def check_factors(n):
    S = path_tree(n)
    sides = splits(n, S)
    C = factors(S)
    X = vectors(n, sides, C)
    K = transformed(X)
    left = det(X, P)
    inc = det(incidence(n, S), P)
    eprod = prod((scalar(a, b) for a, b in C), P)
    iprod = 1
    for i, j in combinations(range(n - 1), 2):
        a = C[i][sides[i] >> S[j][0] & 1]
        b = C[j][sides[j] >> S[i][0] & 1]
        iprod = iprod * scalar(a, b, True) % P
        eprod = eprod * scalar(a, b) % P
    assert left in {eprod, -eprod % P}
    assert det([K[e] for e in S], P) == left * inc * iprod % P


def derivative(n, use_tree):
    m = n - 1
    S = path_tree(n)
    R = (
        path_tree(n)
        if use_tree
        else orient(rng.sample(list(combinations(range(n), 2)), m))
    )
    sides = splits(n, S)
    C = factors(S)
    j = rng.randrange(m)
    B = sides[j]
    c = rng.randrange(2, P - 1)
    h = pow(c, -1, P)
    Y = vectors(n, sides, C, j)
    K = {e: row[:-1] for e, row in transformed([v + [0] for v in Y]).items()}
    terms = [0, 0]
    for k, (u, v) in enumerate(R):
        dx = 0
        if B >> v & 1:
            dx += evalp(Y[u], c) * evalp(Y[v], h)
        if B >> u & 1:
            dx -= evalp(Y[v], c) * evalp(Y[u], h)
        minor = det([K[t] for t in R[:k] + R[k + 1 :]], P)
        terms[((B >> u) & (B >> v) & 1)] += (-1) ** (m + k + 1) * dx * minor
    expected = sum(terms) * pow(c, m - 1, P) % P
    coeff = 0
    # Degree <= 2m since both endpoints may vary. Constant term zero.
    for t in range(2 * m + 1):
        C[j] = [(1, -c), (1, t - c)]
        X = vectors(n, sides, C)
        M = transformed(X)
        value = det([M[p] for p in R], P)
        if t == 0:
            assert value == 0
        else:
            coeff += value * comb(2 * m, t) * (-1) ** (t - 1) * pow(t, -1, P)
    assert coeff % P == expected
    return int(terms[1] % P != 0), int(coeff % P != 0)


def binary_checks():
    # A second representation, directly over GF(2^8).
    # All nonzero residues are powers of x modulo x^8+x^4+x^3+x^2+1.
    exp = [1]
    for _ in range(255):
        a = exp[-1] << 1
        exp.append(a if a < 256 else a ^ 0x11D)
    assert exp[-1] == 1 and set(exp) == set(range(1, 256))
    log = {x: j for j, x in enumerate(exp[:-1])}
    tab = [
        [exp[(log[x] + log[y]) % 255] if x and y else 0 for x in range(256)]
        for y in range(256)
    ]
    gen = Random(6920)

    def simulate(n, S, pairs):
        sides = splits(n, S)
        params = gen.sample(range(1, 256), 2 * len(S))
        V = []
        for i in range(n):
            v = [1]
            for j, s in enumerate(sides):
                t = tab[params[2 * j + (s >> i & 1)]]
                v = [t[x] ^ y for x, y in zip(v + [0], [0] + v)]
            V.append(v)
        rows = {}
        for j, (a, b) in enumerate(pairs):
            r = [0] * (n - 1)
            for x, y in pairs:
                r[y - x - 1] ^= tab[V[a][x]][V[b][y]] ^ tab[V[b][x]][V[a][y]]
            rows[1 << j] = r
        return rows

    def brank(w, rows):
        p = {}
        while w:
            b = w & -w
            w -= b
            v = rows[b]
            for i in range(len(v)):
                a = v[i]
                if not a:
                    continue
                if i not in p:
                    p[i] = v
                    break
                u = p[i]
                v = [tab[x][u[i]] ^ tab[y][a] for x, y in zip(v, u)]
        return len(p)

    ct = 0
    for n, ts in trees_up_to(6):
        if n < 2:
            continue
        pairs = list(combinations(range(n), 2))
        for S in ts:
            rules = admissibility(n, S, pairs)
            samples = [simulate(n, S, pairs) for _ in range(6)]
            for indices in combinations(range(len(pairs)), n - 1):
                w = sum(1 << j for j in indices)
                yes = all((w & b).bit_count() <= k for b, k in rules.items())
                actual = any(brank(w, r) == n - 1 for r in samples)
                assert actual == yes
                ct += 1
    print("characteristic two", ct)


def leaf_products():
    gen = Random(6251)
    ct = 0
    for p in (2, 7, 10007):
        for h in range(2, 10):
            for k in range(1, 7):
                m = h + k - 1
                H = [(gen.randrange(i), i) for i in range(1, h)]
                Y = [[gen.randrange(p) for _ in range(h)] for _ in range(h)]
                if p == 2:
                    Y = [
                        [int(i == j) if j >= i else gen.randrange(2) for j in range(h)]
                        for i in range(h)
                    ]
                if det(Y, p) == 0:
                    Y = [[int(i == j) for j in range(h)] for i in range(h)]
                a = [gen.randrange(p) for _ in range(k)]
                F = [1]
                for r in a:
                    F = [(u - r * v) % p for u, v in zip(F + [0], [0] + F)]
                t = [gen.randrange(p) for _ in range(h)]

                def combo(W, t=t, p=p):
                    return [sum(c * z for c, z in zip(t, col)) % p for col in zip(*W)]

                X = []
                for v in Y:
                    w = [0] * (m + 1)
                    for i, b in enumerate(v):
                        for j, f in enumerate(F):
                            w[i + j] += b * f
                    X.append([b % p for b in w])
                y = combo(Y)
                d = transformed(Y)
                base = det([d[e] for e in H], p)
                for case in range(3):
                    if case == 0:
                        Z = [[int(j == h + i) for j in range(m + 1)] for i in range(k)]
                    elif case == 1:
                        Z = [[gen.randrange(p) for _ in range(m + 1)] for _ in range(k)]
                    else:
                        Z = [X[0]] * k
                    V = X + Z
                    K = transformed(V)
                    old = [K[e] for e in H]
                    V1 = [combo(X)] + V[1:]
                    J = transformed(V1)
                    actual = det(old + [J[0, i] for i in range(h, m + 1)], p)
                    rhs = (
                        base
                        * det(V, p)
                        * prod((1 - i * j for i, j in combinations(a, 2)), p)
                        * prod(
                            (sum(b * pow(r, i, p) for i, b in enumerate(y)) for r in a),
                            p,
                        )
                    )
                    assert actual * det(Y, p) % p == rhs % p
                    ct += 1
    print("leaf products", ct)


def main():
    leaf_products()
    binary_checks()
    for n in range(2, 20):
        for _ in range(6):
            check_factors(n)
    stats = [derivative(n, r % 2) for n in range(3, 14) for r in range(20)]
    print(
        "factorizations",
        18 * 6,
        "derivatives",
        len(stats),
        *map(sum, zip(*stats)),
        flush=True,
    )
    total = indep = 0
    for n, ts in trees_up_to(7):
        if n < 2:
            continue
        for S in ts:
            g, b = complete(n, S)
            total += g
            indep += b
        print(n, total, indep, flush=True)


if __name__ == "__main__":
    main()
