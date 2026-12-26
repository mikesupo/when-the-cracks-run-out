"""Claude's independent checks for "How Many Objects Does One Lock Need?" (private 0.1).
Standard library only. Run with: python3 -I check_fsv_claude.py
Methods differ from the package's check.py on purpose:
  * exact reachability by a subset (bitmask) search, not permutations or a sorted schedule;
  * reserves by the full-credit formula R = max_x (x - surviving credit below x).
Every job is a separate occurrence (repeats allowed).
"""
from itertools import combinations_with_replacement
from collections import defaultdict
import sys

def ok(c, *info):
    if not c:
        raise AssertionError(info)

# ---------- exact reachability by subset search ----------
def reach_min(pool, d):
    """Least start f in 0..d from which some order of distinct jobs reaches d.
    Job (s,g) may run when balance >= s and balance < d. Exact for any gains >= 0."""
    n = len(pool)
    best = None
    for f in range(d + 1):
        if f >= d:
            return f
        seen = {0}
        stack = [0]
        hit = False
        while stack and not hit:
            m = stack.pop()
            bal = f + sum(pool[i][1] for i in range(n) if m >> i & 1)
            if bal >= d:
                hit = True
                break
            for i in range(n):
                if not m >> i & 1 and bal >= pool[i][0]:
                    mm = m | 1 << i
                    if mm not in seen:
                        seen.add(mm); stack.append(mm)
        if hit:
            return f
    return d

# ---------- full-credit formula ----------
def credit(x, job):
    s, g = job
    return g if s < x else 0

def F_formula(pool, d):
    return max([0] + [x - sum(credit(x, j) for j in pool) for x in range(1, d + 1)])

def R_formula(pool, d):
    # omit at most one occurrence: surviving credit = total minus the largest credit below x
    best = 0
    for x in range(1, d + 1):
        cs = [credit(x, j) for j in pool]
        best = max(best, x - (sum(cs) - (max(cs) if cs else 0)))
    return best

def sig(pool):
    return (tuple(sorted(s for s, g in pool)), tuple(sorted(g for s, g in pool)),
            tuple(sorted(s + g for s, g in pool)))

def drop(pool, i):
    return pool[:i] + pool[i + 1:]

# ---------- Section 3: seven jobs, D = 51 ----------
A7 = [(1,15),(15,15),(29,43),(43,1),(50,1),(50,8),(43,22)]
B7 = [(1,43),(15,1),(29,1),(43,8),(50,22),(50,15),(43,15)]
def seven():
    D = 51
    ok(sig(A7) == sig(B7))
    ok(sig(A7)[1] == (1,1,8,15,15,22,43))
    sizes = sorted(s + g for s, g in A7)
    ok(sizes == [16,30,44,51,58,65,72] and len(set(sizes)) == 7)
    for P in (A7, B7):
        for s, g in P:
            ok(1 <= s < D and 1 <= g < D)
    rows = {}
    for name, P in (('A', A7), ('B', B7)):
        intact = reach_min(P, D)
        ok(intact == F_formula(P, D))
        by = {}
        for i, j in enumerate(P):
            v = reach_min(drop(P, i), D)
            ok(v == F_formula(drop(P, i), D))
            by[j[0] + j[1]] = v
        rows[name] = [intact] + [by[e] for e in sizes]
        ok(max(rows[name]) == R_formula(P, D))
    ok(rows['A'] == [1,15,14,1,1,1,1,13], rows)
    ok(rows['B'] == [1,1,1,41,1,1,1,1], rows)
    RA, RB = max(rows['A']), max(rows['B'])
    ok((RA, RB) == (15, 41) and RB - RA == 26 and 2 * 26 > D)
    spec = [abs(b - a) for a, b in zip(rows['A'][1:], rows['B'][1:])]
    ok(max(spec) == 40 and spec[sizes.index(44)] == 40)
    # control: the maximum of differences is a different quantity (40, not 26)
    ok(max(spec) != RB - RA)
    print('S3 seven jobs D=51: tables', rows['A'], rows['B'], 'robust 15 vs 41, gap 26 > 25.5;'
          ' worst specified lock 44 gives 40 (control: max of differences != difference of maxima)')

# ---------- the seven-job witness is one member of a one-parameter family ----------
def family7(u):
    h = 2 * u - 2
    D = 1 + 3 * h + u
    A = [(1,1+h),(1+h,1+h),(1+2*h,1+3*h),(1+3*h,1),(D-1,1),(D-1,u),(1+3*h,u+h)]
    B = [(1,1+3*h),(1+h,1),(1+2*h,1),(1+3*h,u),(D-1,u+h),(D-1,1+h),(1+3*h,1+h)]
    return A, B, D, h

def family():
    first = None
    for u in range(2, 61):
        A, B, D, h = family7(u)
        ok(sig(A) == sig(B), u)
        ok(all(1 <= s < D and 1 <= g < D for s, g in A + B), u)
        ok(len(set(s + g for s, g in A)) == 7 or u < 4, u)
        ra, rb = R_formula(A, D), R_formula(B, D)
        if u <= 12:
            ok(ra == max([reach_min(A, D)] + [reach_min(drop(A, i), D) for i in range(7)]), u)
            ok(rb == max([reach_min(B, D)] + [reach_min(drop(B, i), D) for i in range(7)]), u)
        ok((ra, rb) == (1 + h, 3 * h - 1), u, ra, rb)
        gap = rb - ra
        ok(gap == 4 * u - 6 and D == 7 * u - 5)
        ok((2 * gap > D) == (u >= 8), u)
        if 2 * gap > D and first is None:
            first = (u, D, gap)
    ok(first == (8, 51, 26))
    A, B, D, h = family7(8)
    ok(sorted(A) == sorted(A7) and sorted(B) == sorted(B7))
    print('Family u>=2 (h=2u-2, D=7u-5): R(A)=1+h, R(B)=3h-1, gap 4u-6; first strict case u=8 is the D=51 '
          'witness; ratio -> 4/7')

# ---------- Theorem C: three-job family ----------
def theoremC_family():
    for D in range(4, 301):
        A = [(1,2),(2,D-1),(D-1,1)]
        B = [(1,D-1),(2,1),(D-1,2)]
        ok(sig(A) == sig(B))
        ok([s + g for s, g in A].count(D) == 1)
        ia = [s + g for s, g in A].index(D)
        ib = [s + g for s, g in B].index(D)
        fa = reach_min(drop(A, ia), D); fb = reach_min(drop(B, ib), D)
        ok((fa, fb) == (1, D - 2), D)
        ra = max([reach_min(A, D)] + [reach_min(drop(A, i), D) for i in range(3)])
        rb = max([reach_min(B, D)] + [reach_min(drop(B, i), D) for i in range(3)])
        ok((ra, rb) == (max(2, D - 3), D - 2), D)
        ok(abs(rb - ra) <= 1)
        if D == 100:
            ok((fa, fb, ra, rb) == (1, 98, 97, 98))
    print('Theorem C family D=4..300: specified lock 1 vs D-2, robust max(2,D-3) vs D-2; D=100 gives 1/98 and 97/98')

# ---------- arithmetic: ceiling, table, ladder ----------
def arithmetic():
    for N in range(4, 10001):
        k = (N - 1) // 3
        ok(k == -(-N // 3) - 1)
        ok(N <= 3 * k + 3 and (k == 1 or N > 3 * (k - 1) + 3))
    table = {1: (7, 11), 2: (10, 17), 9: (31, 59), 99: (301, 599)}
    for k, (nec, suf) in table.items():
        ok(nec == 3 * k + 4)
        ok(suf == 6 * k + 5 or k == 1)
    for k in range(1, 2001):
        n = 2 * k + 1
        h = (k + 1) * n + 2 * k + 1
        D = (n + 2) * h + 2
        gap = n * (h - 1)
        ok((k + 1) * gap - k * D == 1)
        # n = 2k is not enough for any h in the ladder: k(n+2)h - (k+1)n(h-1) = 2k*... > 0
        n2 = 2 * k
        for hh in (1, 2, 10, 10**6):
            ok((k + 1) * n2 * (hh - 1) <= k * ((n2 + 2) * hh + 2))
    print('Arithmetic: floor((N-1)/3) = ceil(N/3)-1 for 4<=N<=10000; table rows; ladder identity k<=2000; '
          'n=2k never clears k/(k+1)')

# ---------- independent replication of the small grid ----------
def grid(Dmax=6, Nmax=6):
    pools = shared = locks = 0
    best_ratio = defaultdict(lambda: (0, None))
    equal_half = defaultdict(int)
    spec_best = defaultdict(int)
    for D in range(3, Dmax + 1):
        jobs = [(s, g) for s in range(1, D) for g in range(1, D)]
        for N in range(1, Nmax + 1):
            groups = defaultdict(list)
            for P in combinations_with_replacement(jobs, N):
                pools += 1
                groups[sig(P)].append(P)
            for S, Ps in groups.items():
                if len(Ps) < 2:
                    continue
                shared += 1
                Fs, Rs = set(), []
                lockvals = defaultdict(list)
                for P in Ps:
                    P = list(P)
                    Fs.add(F_formula(P, D))
                    Rs.append(R_formula(P, D))
                    ends = [s + g for s, g in P]
                    for i, e in enumerate(ends):
                        if S[2].count(e) == 1:
                            lockvals[e].append(F_formula(drop(P, i), D))
                ok(len(Fs) == 1, S)
                G = max(Rs) - min(Rs)
                ok(2 * G <= D, S)
                if 2 * G == D:
                    equal_half[(D, N)] += 1
                cur = best_ratio[N]
                if cur[1] is None or G * cur[1] > cur[0] * D:
                    best_ratio[N] = (G, D)
                for e, vals in lockvals.items():
                    locks += 1
                    ok(len(vals) == len(Ps))
                    ok(max(vals) - min(vals) <= max(0, D - 3), S, e)
                    spec_best[(D, N)] = max(spec_best[(D, N)], max(vals) - min(vals))
    ok((pools, shared, locks) == (816105, 65767, 195010), pools, shared, locks)
    print('Grid D=3..6, N=1..6 (full-credit formula):', pools, 'pools,', shared, 'shared signatures,',
          locks, 'unique-size comparisons; robust 2G<=D and specified gap<=max(0,D-3) everywhere')
    print('  best robust G/D by N:', {N: best_ratio[N] for N in sorted(best_ratio)})
    print('  cases with 2G = D exactly:', dict(sorted(equal_half.items())))
    print('  specified-lock maximum by (D,N):', dict(sorted(spec_best.items())))

# ---------- the k = 1 ceiling is approached by three to six jobs inside the paper's class ----------
def half_approached():
    for m in range(2, 61):
        D = 2 * m + 1
        A = [(1, m), (m, 2 * m), (2 * m, 1)]          # [1], page 2 (poolA / poolB in Endpoints.lean)
        B = [(1, 2 * m), (m, 1), (2 * m, m)]
        for pad in range(0, 4):                        # extra copies of the job (2m, 1) in both pools
            P, Q = A + [(2 * m, 1)] * pad, B + [(2 * m, 1)] * pad
            ok(sig(P) == sig(Q))
            ok(all(1 <= s < D and 1 <= g < D for s, g in P + Q))
            ra, rb = R_formula(P, D), R_formula(Q, D)
            if m <= 8:
                ok(ra == max([reach_min(P, D)] + [reach_min(drop(P, i), D) for i in range(len(P))]))
                ok(rb == max([reach_min(Q, D)] + [reach_min(drop(Q, i), D) for i in range(len(Q))]))
            ok((ra, rb) == (m, 2 * m - 1), m, pad, ra, rb)
            ok(2 * (rb - ra) < D)                      # never above one half, as Theorem A says
    print('Half approached: N = 3..6 jobs in range, D = 2m+1, robust m vs 2m-1, gap/D = (m-1)/(2m+1) -> 1/2 '
          '(m = 2..60); so the k=1 ceiling is the exact supremum for 3 <= N <= 6')

# ---------- the proof's quantities on the seven-job witness ----------
def proof_quantities():
    D = 51
    r, RB = R_formula(A7, D), R_formula(B7, D)
    G = RB - r; Q = D - G
    # level x attaining R(B) and the omitted job b
    for x in range(1, D + 1):
        cs = [credit(x, j) for j in B7]
        if x - (sum(cs) - max(cs)) == RB:
            break
    b = B7[[credit(x, j) for j in B7].index(max(cs))]
    z = sum(cs) - max(cs); w = D - x
    cap = lambda j: min(j[1], max(0, x - j[0]))
    C = sum(cap(j) for j in A7)
    ok(C == sum(cap(j) for j in B7))
    M = r + C - x
    early = sum(1 for s, g in B7 if s < x)
    late_small = sum(1 for s, g in B7 if s >= x and g <= M)
    late_big = sum(1 for s, g in B7 if s >= x and g > M)
    ok((x, z, w, M, b) == (43, 2, 8, 16, (1, 43)))
    ok(x == r + G + z and Q == r + z + w and 0 <= M <= r + z <= Q and b[1] >= G + M)
    ok((early, late_small, late_big) == (3, 3, 1))
    print('Proof quantities on the witness: x=43, z=2, w=8, M=16, b=(1,43); groups I/II/III = 3/3/1 '
          '(the m = k+2 case, where the proof gives 4k+3 = 7)')

if __name__ == '__main__':
    seven(); family(); proof_quantities(); theoremC_family(); arithmetic(); half_approached()
    if '--no-grid' not in sys.argv:
        grid()
    print('All Claude checks passed.')
