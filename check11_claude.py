"""Claude's numeric check of the Cracks v1.1 integrated draft (Manuscript.txt, 26 Dec 2026).
Standard library only. Run with: python3 -I check11_claude.py   (a few seconds)

Every number below is read from the manuscript page named in the line it prints.
Reserves come from an exact subset search (every set of jobs run, binary search on the
start) for pools of up to eight jobs, and from the full-credit formula of page 4 for the
17-job example, where the two were already shown to agree in v1.0.
"""
from itertools import combinations


def ok(c, *info):
    if not c:
        raise AssertionError(info)


def reaches(pool, d, f):
    if f >= d:
        return True
    n = len(pool)
    seen = {0}
    stack = [0]
    while stack:
        m = stack.pop()
        bal = f + sum(pool[i][1] for i in range(n) if m >> i & 1)
        if bal >= d:
            return True
        for i in range(n):
            if not m >> i & 1 and bal >= pool[i][0]:
                mm = m | 1 << i
                if mm not in seen:
                    seen.add(mm)
                    stack.append(mm)
    return False


def F_exact(pool, d):
    lo, hi = 0, d
    while lo < hi:
        mid = (lo + hi) // 2
        if reaches(pool, d, mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def R_exact(pool, d):
    return max([F_exact(pool, d)] + [F_exact(pool[:i] + pool[i + 1:], d) for i in range(len(pool))])


def F_formula(pool, d):
    return max([0] + [x - sum(g for s, g in pool if s < x) for x in range(1, d + 1)])


def R_formula(pool, d):
    best = 0
    for x in range(1, d + 1):
        cs = [g if s < x else 0 for s, g in pool]
        best = max(best, x - (sum(cs) - max(cs)))
    return best


def sig(pool):
    return (sorted(s for s, g in pool), sorted(g for s, g in pool), sorted(s + g for s, g in pool))


def in_range(pool, d):
    return all(1 <= s < d and 1 <= g < d for s, g in pool)


def without_size(pool, e):
    idx = [i for i, (s, g) in enumerate(pool) if s + g == e]
    ok(len(idx) == 1, 'size not unique', e)
    return pool[:idx[0]] + pool[idx[0] + 1:]


def ladder(h, n):
    u = lambda i: 1 + i * h
    T = u(n + 1)
    A = [(1, h), (1, h + 1)]
    B = [(1, h), (1, T)]
    for i in range(1, n + 1):
        A += [(u(i), h + 1), (T, u(i + 1)), (T + h, 1)]
        B += [(u(i), 1), (T, h + 1), (T + h, u(i))]
    return A, B, T + h + 1, T


# page 1 and page 7: the 17-job example
A, B, D, T = ladder(14, 5)
ok((D, T, len(A)) == (100, 85, 17) and sig(A) == sig(B) and in_range(A, D))
ok((F_formula(A, D), F_formula(B, D)) == (1, 1))
ok((R_formula(A, D), R_formula(B, D)) == (1, 66))
ok((F_formula(without_size(A, 86), D), F_formula(without_size(B, 86), D)) == (1, 66))
print('p1, p7: 17 jobs, D=100, intact 1 and 1, one lock 1 and 66, unique 86-block lock 1 and 66')

# page 6: the sharp limiting share
for p in range(1, 1001):
    n, h = 4 * p, 4 * p + 1
    gap, tgt = n * (h - 1), (n + 1) * h + 1 + h + 1
    ok(gap == 16 * p * p and tgt == 16 * p * p + 12 * p + 4 and p * tgt <= (p + 1) * gap)
    ok((p * tgt == (p + 1) * gap) == (p == 1))
ok(ladder(5, 4)[2] == 32)
print('p6: n=4p, h=4p+1 gives gap 16p^2 >= p/(p+1) of target 16p^2+12p+4 (p <= 1000), equality only at p=1 (32, 16)')

# page 8: the seven-job example and the three-to-six-job maximum at D = 100
A7 = [(1, 29), (29, 29), (57, 85), (85, 1), (99, 1), (99, 15), (85, 43)]
B7 = [(1, 85), (29, 1), (57, 1), (85, 15), (99, 43), (99, 29), (85, 29)]
ok(sig(A7) == sig(B7) and in_range(A7, 100))
ok(sig(A7)[2] == [30, 58, 86, 100, 114, 128, 142])
ok((R_exact(A7, 100), R_exact(B7, 100)) == (29, 83))
ok(F_exact(A7[1:], 100) == 29 and F_exact(B7[1:], 100) == 83)
print('p8: seven jobs, sources 30..142, R(A)=29 (losing the first job), R(B)=83 (losing the first job), G=54')

# page 12: attainment, and page 8's 48 at D = 100
for d in list(range(3, 61)) + [100, 101]:
    p = (d - 1) // 2
    for n in range(3, 7):
        pad = [(d - 1, 1)] * (n - 3)
        a = [(1, p), (p, d - 1), (d - 1, 1)] + pad
        b = [(1, d - 1), (p, 1), (d - 1, p)] + pad
        ok(sig(a) == sig(b) and in_range(a, d))
        ok((R_exact(a, d), R_exact(b, d)) == (d - 1 - p, d - 2), d, n)
        if d in (3, 4):
            ok(sorted(a) == sorted(b))
print('p8, p12: attaining pairs for D=3..60, 100, 101 and N=3..6 give D-1-p and D-2, gap floor((D-3)/2); D=100 gives 50 and 98; D=3, 4 coincide')

# page 2 and page 8: the four-job example is outside the range, and the range is needed
for m in range(2, 51):
    d = 2 * m
    a = [(1, m - 1), (1, m), (m, 2 * m), (2 * m, 1)]
    b = [(1, m - 1), (1, 2 * m), (m, 1), (2 * m, m)]
    ok(sig(a) == sig(b) and not in_range(a, d) and not in_range(b, d))
    ra, rb = R_exact(a, d), R_exact(b, d)
    ok((ra, rb) == (1, m) and rb - ra == (d - 3) // 2 + 1, m)
print('p2 vs p8: four jobs at D=2m (m=2..50) have reserves 1 and m; gap m-1 = floor((D-3)/2)+1, so Theorem 3 needs 1 <= s, g < D (D=100: 49 > 48)')

# page 10: the ceiling for fixed N
for N in range(4, 3001):
    k = (N - 1) // 3
    ok(N <= 3 * k + 3 and 3 * k + 4 > N and k == -(-N // 3) - 1)
print('p10: k = floor((N-1)/3) satisfies N <= 3k+3 and k/(k+1) = 1 - 1/ceil(N/3) for N = 4..3000')

# page 13: the specified-lock family and its table
for d in range(4, 121):
    a = [(1, 2), (2, d - 1), (d - 1, 1)]
    b = [(1, d - 1), (2, 1), (d - 1, 2)]
    ok(sig(a) == sig(b) and in_range(a, d))
    ok((F_exact(without_size(a, d), d), F_exact(without_size(b, d), d)) == (1, d - 2))
    ok((R_exact(a, d), R_exact(b, d)) == (max(2, d - 3), d - 2))
    ok(R_exact(b, d) - R_exact(a, d) <= 1)
print('p13: three jobs, D=4..120: unique size D locked gives 1 and D-2; robust max(2,D-3) and D-2 (D=100: 1/98/97 and 97/98/1)')

# page 14: ladder identity and table
for k in range(1, 2001):
    n = 2 * k + 1
    h = (k + 1) * n + 2 * k + 1
    ok((k + 1) * n * (h - 1) - k * ((n + 2) * h + 2) == 1 and 3 * n + 2 == 6 * k + 5)
    ok(ladder(h, n)[2] == (n + 2) * h + 2 if k <= 5 else True)
rows = {1: (7, 7), 2: (10, 17), 9: (31, 59), 99: (301, 599)}
for k, (need, known) in rows.items():
    ok(3 * k + 4 == need and (6 * k + 5 == known or (k == 1 and known == 7)))
print('p14: (k+1)n(h-1) - k((n+2)h+2) = 1 for k <= 2000; table rows 7/7, 10/17, 31/59, 301/599')
print('All Claude v1.1 manuscript checks passed.')
