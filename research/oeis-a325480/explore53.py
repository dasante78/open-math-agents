import re,sys,math
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
d=Path(__file__).parent
data=(d/'vkm53.txt').read_bytes();assert sha256(data).hexdigest()=="80f3cd4e2535285f9a5c5811d9646b60523f7caef6fb0506202af761a743da98";T=defaultdict(set);ct=0; sub=0
for line in data.splitlines():
 if not line or line[:1]==b'#':continue
 ct+=1
 ab=line.split(b': ',1)[1].split(b' = ',1)[0].split(b' + ');a=int(ab[0])
 if a>58:continue
 b=int(ab[1]);sub+=1
 for t,u in {(a,b),(b,a)}:
  for k in range(1,58//t+1):
   T[t*k].add(k*u)
assert ct==1663449 and sub==32490
print(sha256(data).hexdigest(),ct,sub,sum(map(len,T.values())),max(max(v) for v in T.values()))
for width,gap in [(58,3),(100,15),(113,56)]:
 intervals=sorted((max(1,m+dd-width+1), m) for dd,V in T.items() if dd<=gap for m in V)
 merged=[]
 for x,y in intervals:
  if merged and x<=merged[-1][1]+1:merged[-1]=(merged[-1][0],max(merged[-1][1],y))
  else:merged.append((x,y))
 print(width,gap,len(intervals),len(merged),sum(y-x+1 for x,y in merged),max(y for x,y in merged))
with (d/'close53pairs.txt').open('w') as w:
 for k in sorted(T):
  for x in sorted(T[k]):print(x,k,file=w)
