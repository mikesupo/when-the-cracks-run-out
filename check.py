"""Independent finite checks for the private fixed-size follow-up.
Standard Python 3.10+. No Lean interface or external packages.
Every object has a separate index, including repeated gains and workspaces.
"""
from itertools import permutations, combinations_with_replacement
from collections import defaultdict

A = ((1, 15), (15, 15), (29, 43), (43, 1), (50, 1), (50, 8), (43, 22))
B = ((1, 43), (15, 1), (29, 1), (43, 8), (50, 22), (50, 15), (43, 15))


def check(ok, *info):
    if not ok:
        raise AssertionError(info)


def signature(pool):
    return tuple(tuple(sorted(row)) for row in
                 ([s for s, g in pool], [g for s, g in pool], [s+g for s, g in pool]))


def remaining(pool, i):
    return pool if i is None else pool[:i] + pool[i+1:]


def direct(pool, d):
    # Starting with each possible free balance, enumerate every order.
    # Stopping is allowed at any prefix. Continue enumerating after successes.
    success = [False] * (d+1)
    trials = 0
    for order in permutations(range(len(pool))):
        for start in range(d+1):
            trials += 1
            f = start
            for i in order:
                if f >= d:
                    break
                s, g = pool[i]
                if f < s:
                    break
                f += g
            if f >= d:
                success[start] = True
    r = success.index(True)
    check(success == [i >= r for i in range(d+1)], pool, d)
    return r, trials


def schedule(pool, d):
    # Exact threshold for a fixed ascending-workspace order via all prefixes.
    need, added, best = 0, 0, d
    for s, g in sorted(pool):
        need = max(need, s-added)
        added += g
        best = min(best, max(need, d-added))
    return best


def outcomes(pool, d):
    return [schedule(remaining(pool, i), d) for i in [None, *range(len(pool))]]


def verify_seven():
    sig = ((1,15,29,43,43,50,50), (1,1,8,15,15,22,43), (16,30,44,51,58,65,72))
    check(signature(A) == signature(B) == sig)
    total = 0
    for label, pool, exp in [('A', A, [1,15,14,1,1,1,1,13]),
                             ('B', B, [1,1,1,41,1,1,1,1])]:
        values = []
        for i in [None] + sorted(range(7), key=lambda j: sum(pool[j])):
            rem = remaining(pool, i)
            r, count = direct(rem, 51)
            total += count
            check(r == schedule(rem, 51), label, i, r)
            values.append(r)
        check(values == exp, label, values)
        print(label, 'intact then losses by ascending size', values, 'worst', max(values))
    check(total == 1048320, total)
    print('All-order trials for seven objects, including starts 0 through 51:', total)


def verify_three():
    for d in range(4, 201):
        a = ((1,2), (2,d-1), (d-1,1))
        b = ((1,d-1), (2,1), (d-1,2))
        check(signature(a) == signature(b) and signature(a)[2].count(d) == 1)
        ra, rb = outcomes(a,d), outcomes(b,d)
        check((ra[0], rb[0], ra[3], rb[1]) == (1,1,1,d-2), d, ra, rb)
        check((max(ra), max(rb)) == (max(2,d-3),d-2), d, ra, rb)
        if d == 100:
            print('D=100 specified 100-block lock', ra[3], rb[1], 'robust', max(ra), max(rb))
    print('Three-object family checked for every D from 4 through 200')


def verify_ladder():
    for k in range(1, 101):
        n = 2*k+1
        h = (k+1)*n + 2*k + 1
        d = (n+2)*h+2
        gap = n*(h-1)
        check((k+1)*gap-k*d == 1 and 3*n+2 == 6*k+5, k)
    print('Ladder arithmetic checked for k from 1 through 100')


def grid():
    # Complete lists up to permutation, including repeated identical jobs.
    # Within each signature the range of reserves compares all pairs at once.
    checked = paired = locks = 0
    for d in range(3, 7):
        jobs = [(s,g) for s in range(1,d) for g in range(1,d)]
        for n in range(1, 7):
            groups = {}
            for pool in combinations_with_replacement(jobs,n):
                checked += 1
                sig = signature(pool)
                if sig not in groups:
                    groups[sig] = pool
                else:
                    old = groups[sig]
                    if isinstance(old, tuple):
                        groups[sig] = [old, pool]
                    else:
                        old.append(pool)
            for sig, ps in groups.items():
                if isinstance(ps, tuple):
                    continue
                paired += 1
                intact, robust, by_size = set(), [], defaultdict(list)
                for p in ps:
                    rs = outcomes(p,d)
                    intact.add(rs[0])
                    robust.append(max(rs))
                    for j, job in enumerate(p):
                        e = sum(job)
                        if sig[2].count(e) == 1:
                            by_size[e].append(rs[j+1])
                check(len(intact) == 1 and 2*(max(robust)-min(robust)) <= d, sig)
                for e, vals in by_size.items():
                    locks += 1
                    check(len(vals) == len(ps) and max(vals)-min(vals) <= d-3, sig, e)
            del groups
    print('Grid D=3..6, N=1..6, all positive s,g below D')
    print('Pools', checked, 'shared signatures', paired, 'shared unique-size comparisons', locks)


if __name__ == '__main__':
    verify_seven()
    verify_three()
    verify_ladder()
    grid()
    print('All finite checks passed.')
