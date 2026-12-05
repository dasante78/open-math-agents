'''Exact independent controls: direct factor counts, conservative score bounds, and published windows. Python 3, standard library.'''
from math import isqrt, prod
from random import Random
from pathlib import Path
from bisect import bisect
M=1000000
prime=bytearray(b'\1')*(M+1);prime[:2]=b'\0\0'
for p in range(2,isqrt(M)+1):
 if prime[p]: prime[p*p::p]=bytes((M-p*p)//p+1)
primes=[p for p in range(2,M+1) if prime[p]]

def factors(n):
 a=[]
 for q in primes:
  if q*q>n: break
  while n%q==0:a.append(q);n//=q
 if n>1:a.append(n)
 return a

def score1(n,up):
 cap=32;total=0
 for prime,exp in ((2,4),(3,3),(5,2)):
  for j in range(1,exp+1):
   if n%prime**j==0:total-= (prime**4).bit_length()-1
 for p in primes[3:bisect(primes,255)]:
  if n%p==0:total+=33-(p**4).bit_length()
 return ((up**4).bit_length()-1+total)//32

def weighted2(n):return sum(21-(p*p).bit_length() for p in primes[3:bisect(primes,1023)] if n%p==0)

def one(m):
 fs=[factors(i) for i in range(m,m+5)]
 assert all(prod(l)==i for i,l in zip(range(m,m+5),fs))
 d=len(set(p for k in fs for p in k));large=[len(set(k)-{2,3,5}) for k in fs];assert d==3+sum(large)
 u=[score1(m+j,m+4) for j in range(5)];assert all(a<=b for a,b in zip(large,u)),m
 S=sum(weighted2(m+j) for j in range(5));assert 20*sum(large)-S <= (prod(range(m,m+5))**2//120**2).bit_length()-1
 return d, u,S

assert one(847744334359)[0]==31
assert one(1300739029707)[0]==30
assert one(1073111417507)[0]==30
assert one(195922147770)[0]==29
assert one(842)[0]==len({p for t in range(842,847) for p in factors(t)})
r=Random(407314)
for m in range(1,2500):one(m)
for m in (r.randrange(1,847744334360) for _ in range(350)):one(m)
print('All 2854 windows passed independent checks, including the quoted 29-, 30-, and 31-factor windows.')
