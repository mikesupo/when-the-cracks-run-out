"""Claude's independent checks for Astra's private review 02 of
"How Many Objects Does One Lock Need?" (exact gap through six jobs).
Standard library only. Run with: python3 -I check02_claude.py   (about 6 s)

Methods differ from her verify.py / test_sharp.py on purpose:
  * reserves by exact subset (bitmask) reachability with a binary search on the start,
    not by permutations of orders;
  * a second, formula-based reserve (full-credit test) is used where speed matters
    (parts C and D); part A cross-checks it against the subset search for D <= 120;
  * the proof quantities of Section 3 are recomputed from the definitions on the
    instances with D <= 2G+2 listed in part C (seven or more jobs), for every maximizing
    level x and every admissible pivot.
"""
import random
from itertools import permutations

def ok(c, *info):
    if not c:
        raise AssertionError(info)


# ---------------- exact semantics: subset reachability ----------------
def reaches(pool, d, f):
    """True if some order of distinct jobs, each run only when balance >= s, takes
    start f to at least d (stopping allowed as soon as d is reached)."""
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
    lo, hi = 0, d          # reaches(pool, d, d) is always True
    while lo < hi:
        mid = (lo + hi) // 2
        if reaches(pool, d, mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def R_exact(pool, d):
    return max([F_exact(pool, d)] + [F_exact(pool[:i] + pool[i + 1:], d) for i in range(len(pool))])


# ---------------- full-credit formula (fast) ----------------
def R_formula(pool, d):
    best = 0
    for x in range(1, d + 1):
        cs = [g if s < x else 0 for s, g in pool]
        best = max(best, x - (sum(cs) - max(cs)))
    return best


def sig(pool):
    return (tuple(sorted(s for s, g in pool)), tuple(sorted(g for s, g in pool)),
            tuple(sorted(s + g for s, g in pool)))


def in_range(pool, d):
    return all(1 <= s < d and 1 <= g < d for s, g in pool)


# ---------------- A. attainment (Section 2), exact semantics ----------------
def witness(d, n):
    p = (d - 1) // 2
    pad = [(d - 1, 1)] * (n - 3)
    A = [(1, p), (p, d - 1), (d - 1, 1)] + pad
    B = [(1, d - 1), (p, 1), (d - 1, p)] + pad
    return A, B


def attainment():
    targets = list(range(3, 201)) + [255, 256, 999, 1000, 4095, 4096]
    count = 0
    for d in targets:
        for n in range(3, 7):
            A, B = witness(d, n)
            ok(sig(A) == sig(B) and in_range(A, d) and in_range(B, d), d, n)
            ra, rb = R_exact(A, d), R_exact(B, d)
            p = (d - 1) // 2
            ok((ra, rb) == (d - 1 - p, d - 2), d, n, ra, rb)
            ok(rb - ra == (d - 3) // 2, d, n)
            if d <= 120:
                ok((R_formula(A, d), R_formula(B, d)) == (ra, rb), 'formula', d, n)
            count += 1
    # D = 3, 4: the two pools are the same multiset, gap 0
    for d in (3, 4):
        for n in range(3, 7):
            A, B = witness(d, n)
            ok(sorted(A) == sorted(B))
    A, B = witness(100, 6)
    print('A. attainment, exact subset search: %d pairs (D = 3..200, 255, 256, 999, 1000, '
          '4095, 4096; N = 3..6); D=100 N=6 reserves %d %d gap %d; D=3,4 pools coincide'
          % (count, R_exact(A, 100), R_exact(B, 100), R_exact(B, 100) - R_exact(A, 100)))


# ---------------- B. the D = 100 seven-job pair (Section 4) ----------------
A100 = [(1, 29), (29, 29), (57, 85), (85, 1), (99, 1), (99, 15), (85, 43)]
B100 = [(1, 85), (29, 1), (57, 1), (85, 15), (99, 43), (99, 29), (85, 29)]


def o3_pair(u):
    """Claude Review 01 family O3: h = 2u-2, D = 7u-5 (seven jobs)."""
    h = 2 * u - 2
    D = 7 * u - 5
    s = [1, 1 + h, 1 + 2 * h, 1 + 3 * h, D - 1, D - 1, 1 + 3 * h]
    ga = [h + 1, h + 1, 3 * h + 1, 1, 1, u, (3 * h) // 2 + 1]
    gb = [3 * h + 1, 1, 1, u, (3 * h) // 2 + 1, h + 1, h + 1]
    return list(zip(s, ga)), list(zip(s, gb)), D


def seven100():
    a, b, D = o3_pair(15)
    ok(D == 100 and sorted(a) == sorted(A100) and sorted(b) == sorted(B100))
    ok(sig(A100) == sig(B100) and in_range(A100, 100) and in_range(B100, 100))
    ok(sorted(s + g for s, g in A100) == [30, 58, 86, 100, 114, 128, 142])
    ra, rb = R_exact(A100, 100), R_exact(B100, 100)
    ok((ra, rb) == (29, 83))
    print('B. D=100 seven-job pair = O3 member u=15; exact reserves %d %d, gap %d > 48' % (ra, rb, rb - ra))


# ---------------- C. Section 3 quantities on instances with D <= 2G+2 ----------------
def quantities(A, B, d):
    """All (x, pivot) frames for the ordered pair R(A) = r < R(B) = r+G.
    Returns a list of dicts of the proof quantities, one per maximizing level and pivot."""
    r, rb = R_formula(A, d), R_formula(B, d)
    G = rb - r
    out = []
    for x in range(1, d + 1):
        cs = [g if s < x else 0 for s, g in B]
        if not any(cs):
            continue
        low = sum(cs) - max(cs)
        if x - low != rb:
            continue
        top = max(cs)
        for i, (sb, hb) in enumerate(B):
            if not (sb < x and hb == top):
                continue
            z = low
            capA = [min(g, max(0, x - s)) for s, g in A]
            capB = [min(g, max(0, x - s)) for s, g in B]
            C = sum(capA)
            ok(C == sum(capB), 'capped totals differ')
            M = r + C - x
            y = x - M
            surv = B[:i] + B[i + 1:]
            q = dict(d=d, x=x, r=r, G=G, z=z, M=M, y=y, w=d - x, sb=sb, hb=hb, eb=sb + hb,
                     m=sum(1 for s, g in A if s < x),
                     c=sum(1 for s, g in A if s < y),
                     L=sum(1 for s, g in surv if s >= x and g <= M),
                     H=sum(1 for s, g in surv if s >= x and g > M),
                     surv_early=[g for s, g in surv if s < x],
                     capA=capA, A=A, B=B, N=len(A))
            out.append(q)
    return out


def audit(q):
    d, x, r, G, z, M, y, w = (q[k] for k in 'd x r G z M y w'.split())
    m, c, L, H, N = q['m'], q['c'], q['L'], q['H'], q['N']
    A = q['A']
    ok(x == r + G + z)                                   # x = r+G+z
    ok(max(q['capA']) <= M)                              # every capped A credit <= M
    ok(q['hb'] >= G + M and q['sb'] + M <= r + z)        # pivot facts
    ok(M <= r + z - 1)
    ok(all(g <= M and s + g < x for s, g in A if s < y))  # jobs below y
    ok(all(s >= y for s, g in A if g > M))
    ok(N == m + L + H)
    ok(w >= 1 and r >= 1 and z >= m - 1 and M >= 2)      # basic inequalities
    ok(G >= r + z + w - 2 >= M + w - 1)
    ok(m >= 3 and z >= 2 and all(g <= z - 1 for g in q['surv_early']) and c >= 2)
    ok(L >= 2)                                           # Step I
    if H == 0:
        ok(c <= m - 2)                                   # Step II
    if m == 3 or c == 2:
        ok(L >= 2 * c - 1)                               # Step III
    ok(N >= 7)                                           # Finish


def ladder(l, n):
    """Ladder pair of When the Cracks Run Out (Lean ladderA / ladderB), 3n+2 jobs."""
    pt = lambda i: 1 + i * l
    t = pt(n + 1)
    A = [(1, l), (1, l + 1)]
    B = [(1, l), (1, t)]
    for i in range(1, n + 1):
        A += [(pt(i), l + 1), (t, pt(i + 1)), (t + l, 1)]
        B += [(pt(i), 1), (t, l + 1), (t + l, pt(i))]
    return A, B, t + l + 1


def proof_audit():
    frames = 0
    seeds = []
    for u in range(5, 41):                    # O3 family: D <= 2G+2 exactly when u >= 5
        seeds.append(o3_pair(u))
    seeds.append(([(1, 15), (15, 15), (29, 43), (43, 1), (50, 1), (50, 8), (43, 22)],
                  [(1, 43), (15, 1), (29, 1), (43, 8), (50, 22), (50, 15), (43, 15)], 51))
    for n in range(1, 6):
        for l in range(2, 25):
            seeds.append(ladder(l, n))
    rng = random.Random(20261222)
    instances = []
    for A, B, D in seeds:
        if R_formula(A, D) > R_formula(B, D):
            A, B = B, A
        G = R_formula(B, D) - R_formula(A, D)
        if G > 0 and D <= 2 * G + 2:
            instances.append((A, B, D, 'seed'))
    base = list(instances)
    extra = 0
    for A, B, D, _ in base:                   # add one or two common jobs to both pools
        for _ in range(12):
            add = [(rng.randrange(1, D), rng.randrange(1, D)) for _ in range(rng.choice([1, 2]))]
            A2, B2 = A + add, B + add
            ra, rb = R_formula(A2, D), R_formula(B2, D)
            if ra > rb:
                A2, B2, ra, rb = B2, A2, rb, ra
            if rb - ra > 0 and D <= 2 * (rb - ra) + 2:
                instances.append((A2, B2, D, 'mutant'))
                extra += 1
    shapes = set()
    h0 = s3 = 0
    for A, B, D, _ in instances:
        ok(sig(A) == sig(B) and in_range(A, D) and in_range(B, D))
        G = R_formula(B, D) - R_formula(A, D)
        ok(G > 0 and D <= 2 * G + 2, D, G)
        qs = quantities(A, B, D)
        ok(qs)
        for q in qs:
            audit(q)
            shapes.add((q['m'], q['c'], q['L'], q['H']))
            h0 += q['H'] == 0
            s3 += q['m'] == 3 or q['c'] == 2
        frames += len(qs)
    print('C. Section 3 quantities rechecked on %d pairs with D <= 2G+2 (%d seeds: O3 u=5..40, '
          'D=51 witness, ladders; %d with one or two common jobs added), %d frames (every '
          'maximizing level and pivot), %d distinct (m,c,L,H) shapes; Step II premise H = 0 in %d '
          'frames, Step III premise (m = 3 or c = 2) in %d: basic inequalities, Steps I-III and '
          'N >= 7 hold in every frame' % (len(instances), len(base), extra, frames, len(shapes), h0, s3))
    return shapes


# ---------------- D. randomized falsification of the N <= 6 bound ----------------
def falsify():
    """Two random generators of matching pairs, N = 3..6, D = 5..60.
    (i) transposed pools: A has equal start and gain multisets, B swaps every (s,g) to (g,s);
        the Section 2 witness is of this kind;
    (ii) generic pools: random A, B over every end-preserving permutation of A's gains.
    Pairs where B is the same multiset of jobs as A are skipped."""
    rng = random.Random(7)
    tested = eq = 0
    worst = {}
    rounds = 150000

    def record(A, B, d):
        nonlocal tested, eq
        if sorted(A) == sorted(B):
            return                        # the same pool twice: not a real comparison
        G = abs(R_formula(B, d) - R_formula(A, d))
        tested += 1
        ok(G <= (d - 3) // 2, 'counterexample', A, B, d, G)
        if G == (d - 3) // 2 and G > 0:
            eq += 1
        n = len(A)
        worst[n] = max(worst.get(n, (0, 1)), (G, d), key=lambda t: t[0] / t[1])

    for k in range(rounds):
        n = rng.randrange(3, 7)
        d = rng.randrange(5, 61)
        if k % 2 == 0:
            V = [rng.choice([1, d - 1, (d - 1) // 2, rng.randrange(1, d)]) for _ in range(n)]
            P = V[:]
            rng.shuffle(P)
            A = list(zip(V, P))
            B = [(g, s) for s, g in A]
            ok(sig(A) == sig(B))
            record(A, B, d)
        else:
            S = [rng.choice([1, d - 1, rng.randrange(1, d)]) for _ in range(n)]
            g0 = [rng.choice([1, d - 1, (d - 1) // 2, rng.randrange(1, d)]) for _ in range(n)]
            A = list(zip(S, g0))
            E = sorted(s + g for s, g in A)
            seen = set()
            for p in permutations(g0):
                if p in seen:
                    continue
                seen.add(p)
                B = list(zip(S, p))
                if sorted(s + g for s, g in B) == E:
                    record(A, B, d)
    print('D. randomized search, N = 3..6, D = 5..60: %d matching pairs of different pools, none above floor((D-3)/2); '
          '%d attain it with G > 0; best (G, D) by N %s'
          % (tested, eq, dict(sorted(worst.items()))))


if __name__ == '__main__':
    attainment()
    seven100()
    proof_audit()
    falsify()
    print('All Claude Review 02 checks passed.')
