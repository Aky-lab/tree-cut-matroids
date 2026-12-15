"""Replay with python verify_tree_cut_field_size.py, standard library only."""
from itertools import combinations, permutations
from math import prod
from random import Random
from verify_tree_cut_rank import (admissibility, factors, P, splits, transformed,
                                  trees_up_to, vectors)


def oracle(n, S, edges):
    adj = [set() for _ in range(n)]
    for i, j in S:
        adj[i].add(j)
        adj[j].add(i)

    def parents(x):
        par = {x: None}
        queue = [x]
        for i in queue:
            for j in adj[i] - par.keys():
                par[j] = i
                queue.append(j)
        return par

    roots = [parents(i) for i in range(n)]
    for seeds in [(i,) for i in range(n)] + list(combinations(range(n), 2)):
        side = {x: x for x in seeds}
        queue = list(seeds)
        par = {}
        for i in queue:
            for j in adj[i] - side.keys():
                if len(seeds) == 2 and roots[sum(seeds)-side[i]][i] == j:
                    continue
                side[j] = side[i]
                par[j] = i
                queue.append(j)
        eligible = [(i, j) for i, j in edges if i in side and j in side
                    and (len(seeds) == 1 or side[i] != side[j])]
        if len(eligible) < len(seeds):
            continue
        cap = [{} for _ in range(n+len(eligible)+2)]
        src, sink = len(cap)-2, len(cap)-1
        inf = n+len(edges)+1

        def arc(i, j, c):
            cap[i][j] = c
            cap[j][i] = 0

        for x in seeds:
            arc(src, x, inf)
        for i in side:
            arc(i, sink, 1)
            if i in par:
                arc(i, par[i], inf)
        for k, (i, j) in enumerate(eligible, n):
            arc(src, k, 1)
            arc(k, i, inf)
            arc(k, j, inf)
        for _ in range(len(eligible)+1):
            prev = {src: None}
            bfs = [src]
            for i in bfs:
                for j, c in cap[i].items():
                    if c and j not in prev:
                        prev[j] = i
                        bfs.append(j)
            if sink not in prev:
                return False
            j = sink
            while j != src:
                i = prev[j]
                cap[i][j] -= 1
                cap[j][i] += 1
                j = i
    return True


def check_gains(n, S, K):
    tree = {tuple(sorted(e)) for e in S}
    leaves = [i for i in range(n) if sum(i in e for e in tree) == 1]
    basis = {}
    for k, edge in enumerate(sorted(tree)):
        row = [x % P for x in K[edge]] + [int(i == k) for i in range(n-1)]
        for j, b in basis.items():
            row = [(x-row[j]*y) % P for x, y in zip(row, b)]
        j = next(i for i in range(n-1) if row[i])
        inv = pow(row[j], -1, P)
        basis[j] = [x*inv % P for x in row]
    pos = {v: k for k, e in enumerate(sorted(tree)) for v in e if v in leaves}
    gain = {}
    for i, j in combinations(leaves, 2):
        row = [x % P for x in K[i, j]] + [0]*(n-1)
        for c, b in basis.items():
            row = [(x-row[c]*y) % P for x, y in zip(row, b)]
        coeff = {v: row[n-1+pos[v]] for v in leaves}
        assert {v for v in leaves if coeff[v]} == {i, j}
        gain[i, j] = -coeff[j]*pow(coeff[i], -1, P) % P
    r = len(leaves)//2
    colors = {}
    for p in permutations(leaves[-r:]):
        color = prod(gain[i, j] for i, j in zip(leaves[:r], p)) % P
        for other in colors.setdefault(color, []):
            change = {x: y for x, y in zip(p, other) if x != y}
            x = next(iter(change))
            while x in change:
                x = change.pop(x)
            assert change
        colors[color].append(p)


def check(n, S, path=False):
    pairs = list(combinations(range(n), 2))
    rules = admissibility(n, S, pairs)
    if path:
        F = {e for e in pairs if e[1]-e[0] == 3}
        omit = {(i, i+2) for i in range(1, n-3)}
        E = set(pairs) - F - omit
        assert len(E) == len(pairs)-2*n+7
    else:
        for v in range(n):
            for k in range(1 << n):
                A = [i for i in range(n) if k >> i & 1]
                B = [i for i in range(n) if i != v and i not in A]
                if v in A or 3*min(len(A), len(B)) < n-1:
                    continue
                E = {tuple(sorted((i, j))) for i in A for j in B}
                if not any(tuple(sorted(e)) in E for e in S):
                    break
            else:
                continue
            break
        else:
            raise AssertionError(S)
        F = set(zip(A, A[1:])) | set(zip(B, B[1:]))
        assert 9*len(E) >= 2*(n-1)**2
    f, e = (sum(1 << pairs.index(p) for p in T) for T in (F, E))
    assert all((f&r).bit_count()+min(2, (e&r).bit_count()) <= c
               for r, c in rules.items())
    K = transformed(vectors(n, splits(n, S), factors(S)))
    check_gains(n, S, K)
    pivots = {}

    def reduce_row(p):
        row = [x % P for x in K[p]]
        for j, basis in pivots.items():
            row = [(x-row[j]*y) % P for x, y in zip(row, basis)]
        j = next(i for i, x in enumerate(row) if x)
        inv = pow(row[j], -1, P)
        return j, tuple(x*inv % P for x in row)

    for p in sorted(F):
        j, row = reduce_row(p)
        pivots[j] = row
    assert len(pivots) == n-3
    assert len({reduce_row(p) for p in E}) == len(E)
    if path:
        for i, j in omit:
            assert reduce_row((i, j)) == reduce_row((i-1, j+1))
    trials = range(1 << len(pairs)) if n <= 5 else [
        sum(1 << i for i in rng.sample(range(len(pairs)), rng.randrange(1, n+1)))
        for _ in range(12)]
    for w in trials:
        edges = [p for i, p in enumerate(pairs) if w >> i & 1]
        assert oracle(n, S, edges) == all((w&r).bit_count() <= c for r, c in rules.items())
    return len(trials)


if __name__ == '__main__':
    rng = Random(1976)
    count = trials = 0
    for n, trees in trees_up_to(9):
        if n >= 4:
            for S in trees:
                trials += check(n, S)
                count += 1
    for n in range(4, 17):
        trials += check(n, [(i, i+1) for i in range(n-1)], True)
    for n in (11, 13, 15, 17):
        S = [(0, i) for i in range(1, n)]
        check_gains(n, S, transformed(vectors(n, splits(n, S), factors(S))))
    print(count, 'shapes, 13 paths,', trials, 'oracle comparisons')
