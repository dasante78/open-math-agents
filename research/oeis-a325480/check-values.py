"""Independently verify the maxima below the all-start density cutoffs using a rolling count."""
from pathlib import Path
from collections import Counter
D=Path(__file__).resolve().parent
def load(name):
 return [list(map(int,l.split())) for l in (D/name).read_text().splitlines() if l and not l.startswith('#')]
alg={r[0]:r for r in load('extended.log')}
cut=dict(load('cross53.log'))
assert all(alg[n][2]==bound for n,bound in cut.items())
limit=max(cut.values())+113
fac=[[] for _ in range(limit+1)]
for p in range(2,limit+1):
 if not fac[p]:
  for j in range(p,limit+1,p):fac[j].append(p)
for n in range(40,114):
 count=Counter(q for v in range(1,n+1) for q in fac[v])
 M=0;valid=0
 for m in range(1,cut[n]+1):
  if len(count)<=n:M=m;valid+=1
  for q in fac[m]:
   count[q]-=1
   if not count[q]:del count[q]
  count.update(fac[m+n])
 assert (M,valid)==(alg[n][-1],alg[n][-2])
print('All 74 all-start density cutoffs agree. All 74 maxima and qualifying-window counts agree with direct factorization through the resulting cutoffs.')
print('First unpublished table entry a(51) =',alg[51][-1],'; a(113) =',alg[113][-1])
