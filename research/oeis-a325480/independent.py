"""A second proof by reviewing only windows near a pair at distance <= 3.
Download Table 1, row n=12, from von Känel and Matschke's data page and
pass the original .txt file as an argument. Python 3 standard library.
"""
from pathlib import Path
from functools import lru_cache
from hashlib import sha256
from math import gcd, prod
from itertools import chain
import re, sys

PRIMES=(2,3,5,7,11,13,17,19,23,29,31,37)
TERMS=[16,24,24,45,48,49,120,120,125,189,240,240,350,350,350,350,374,494,494,714,714,714,714,825,832,1078,1078,1078,1078,1425,1440,1440,1856,2175,2175,2175,2175]
def smooth_cutoff(x):
    high=1
    for p in PRIMES:
        if x%p==0:
            high=p
            while x%p==0:x//=p
    return high if x==1 else 100
@lru_cache(None)
def factors(x):
    d=2;s=set()
    while d*d<=x:
        if x%d==0:
            s.add(d)
            while x%d==0:x//=d
        d+=1
    if x>1:s.add(x)
    return s
def verify(path):
    b=path.read_bytes()
    assert sha256(b).hexdigest()=='ad932153b6b295489bcb89a5a54ebc098d837b9d413d994bac1114a0ef7f5198'
    pairs=set();prim_count=0;count=0
    for line in b.decode().splitlines():
        if not line or line.startswith('#'):continue
        atoms=list(map(int,re.findall(r'\d+',line.split('(')[0])))
        rad,a,b,c=atoms;count+=1
        assert 0<a<=b and gcd(a,b)==1 and a+b==c
        if a>3: continue
        assert smooth_cutoff(a)<=37 and smooth_cutoff(b)<=37 and smooth_cutoff(c)<=37
        prim_count+=1
        for u,v in {(a,b),(b,a)}:
            for t in range(1,3//u+1):pairs.add((t*v,t*c))
    assert count==95358 and prim_count==1001
    assert max(x for x,y in pairs)==10389599997
    candidates=sorted(set(g for x,y in pairs for g in range(max(1,y-38),x+1)))
    # Every qualifying window has a pair at distance <=3 (proved in SmoothGap).
    # Every possible start is therefore in this list, with no imposed global cutoff.
    sc=lru_cache(None)(smooth_cutoff)
    print(f'{len(pairs)} distinct pairs; {len(candidates)} positive candidate starts across all lengths.')
    for n,M in enumerate(TERMS,3):
        pi=sum(p<=n for p in PRIMES)
        assert pi>(n+3)//4
        winners=[];bad=[]
        for m in candidates:
            if sum(sc(x)<=n for x in range(m,m+n))<pi:continue
            if len(set.union(*(factors(x) for x in range(m,m+n))))<=n:winners.append(m)
            elif m>M: bad.append(m)
        assert winners and max(winners)==M
        print(n,M,len(winners),bad,sep='\t')
    print('All 37 maxima verified; the only external classification is completeness of the published S-unit table.')
if __name__=='__main__':verify(Path(sys.argv[1]))
