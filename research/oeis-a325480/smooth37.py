'''Verify the 37 A325480 maxima using the complete 37-smooth ABC table of von Känel–Matschke. Python 3 standard library, no other dependencies.'''
from pathlib import Path
from math import gcd,isqrt
from bisect import bisect_left,bisect_right
from hashlib import sha256
from functools import lru_cache
import re,sys

PP=[2,3,5,7,11,13,17,19,23,29,31,37]
values=[16,24,24,45,48,49,120,120,125,189,240,240,350,350,350,350,374,494,494,714,714,714,714,825,832,1078,1078,1078,1078,1425,1440,1440,1856,2175,2175,2175,2175]
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('vkm37.txt');data=path.read_bytes();assert sha256(data).hexdigest()=='ad932153b6b295489bcb89a5a54ebc098d837b9d413d994bac1114a0ef7f5198'
@lru_cache(None)
def smoothrad(v):
 w=v;r=1
 for p in PP:
  if w%p==0:
   r*=p
   while w%p==0:w//=p
 assert w==1
 return r
triples=[];alltriples=set();pat=re.compile(r'^(\d+): (\d+) \+ (\d+) = (\d+) \([\d.]+\)$')
for line in data.decode().splitlines():
 if not line or line.startswith('#'):continue
 r,a,b,c=map(int,pat.fullmatch(line).groups());assert 1<=a<=b<c and a+b==c and gcd(a,b)==1 and r==smoothrad(a)*smoothrad(b)*smoothrad(c)
 assert (a,b) not in alltriples;alltriples.add((a,b))
 if a<39:triples.append((a,b,c,max((p for p in PP if r%p==0),default=1)))
assert len(alltriples)==95358
@lru_cache(None)
def omega_factors(n):
 ans=set();q=2
 while q*q<=n:
  if n%q==0:
   ans.add(q)
   while n%q==0:n//=q
  q+=1+(q!=2)
 if n>1:ans.add(n)
 return frozenset(ans)
print('length\tends\tcandidates\tmax candidate\tvalid starts\tmax valid')
for n in range(3,40):
 h=bisect_right(PP,n); E=set()
 for a,b,c,pmax in triples:
  if pmax>n:continue
  for d,t in {(a,b),(b,a)}:
   for g in range(1,(n-1)//d+1): E.update((g*t,g*c))
 E=sorted(E); starts=set()
 for r in range(h-1,len(E)):
  # The h consecutive endpoints E[r-h+1] through E[r] simultaneously occur in each listed window.
  starts.update(range(max(1,E[r]-n+1),E[r-h+1]+1))
 assert starts
 valid=[m for m in starts if len(frozenset.union(*(omega_factors(m+j) for j in range(n))))<=n]
 M=max(valid);print(n,len(E),len(starts),max(starts),len(valid),M,sep='\t');assert M==values[n-3]
print('All 37 all-start claims verified; completeness of the 37-smooth primitive triples is the cited input.')
