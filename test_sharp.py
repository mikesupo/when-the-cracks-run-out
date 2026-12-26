"""Direct minimization over all ordered prefixes. No reserve formula."""
from itertools import permutations

def run(jobs, d):
    best = d
    for order in permutations(jobs):
        need = added = 0
        for s, g in order:
            need = max(need, s-added)
            added += g
            best = min(best, max(need, d-added))
    return best

def robust(jobs, d):
    return max(run(jobs[:i]+jobs[i+1:],d) for i in range(len(jobs)+1))

def signature(jobs):
    return [sorted(row) for row in zip(*[(s,g,s+g) for s,g in jobs])]

pairs=0
for d in [*range(3,151),999,1000,10001]:
    m=(d-1)//2
    for n in range(3,7):
        extra = [(d-1,1)]*(n-3)
        a = extra+[(1,m),(m,d-1),(d-1,1)]
        b = extra+[(1,d-1),(m,1),(d-1,m)]
        ra,rb = robust(a,d),robust(b,d)
        if (signature(a)!=signature(b) or (ra,rb,rb-ra)!=(d-1-m,d-2,(d-3)//2)):
            raise ValueError((d,n,ra,rb))
        pairs += 1
        if d==100:
            print('D=100 N=',n,'robust reserves',ra,rb,'gap',rb-ra)
print('Exact family checks passed for',pairs,'pairs.')
