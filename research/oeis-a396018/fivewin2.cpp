// Independent window-level sieve. Standard C++17, no SIMD intrinsics, no dependency on fivewin.cpp.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <vector>
using u64=uint64_t;
struct PrimeWeight{int prime,weight;};
int logfloor(u64 z){int c=0;while(z>=2){z/=2;++c;}return c;}
bool isprime(u64 n){if(n<2)return false; for(u64 q=2;q*q<=n;q+=1+(q!=2))if(n%q==0)return false;return true;}
int countlarge(u64 n){int c=0;while(n%2==0)n/=2;for(u64 p=3;p*p<=n;p+=2){if(n%p)continue;c+=(p>5);do n/=p;while(n%p==0);}return c+(n>5);}
int main(int argc,char**argv){if(argc!=3)return 2;u64 first=strtoull(argv[1],nullptr,10),end=strtoull(argv[2],nullptr,10);if(first<1||end<first||end>1500000000000ULL)return 2;
 const unsigned block=180000; std::vector<PrimeWeight> weights;for(int p=7;p<1024;p+=2)if(isprime(p))weights.push_back({p,20-logfloor(p*p)});
 std::vector<uint8_t> score(block+4);u64 possible=0,candidates=0,hits=0;
 auto begin=std::chrono::steady_clock::now();for(u64 a=first;a<=end;a+=block){unsigned len=std::min<u64>(end-a+1,block);std::fill(score.begin(),score.begin()+len+4,0);for(auto q:weights){u64 x=a+(q.prime-a%q.prime)%q.prime;for(;x<a+len+4;x+=q.prime)score[x-a]+=q.weight;}
 // If the high-prime count is >=27, the score is at least 540 - floor(2 log2(P/120)), where P=prod(a+i) at the start in question. Here hi<2^(bitlength hi), and 120^2>=2^13. The coarser integer threshold below is conservative.
 int lower=540-10*(logfloor(a+len+3)+1)+13;
 for(unsigned i=0;i<len;i++){if(score[i]+score[i+1]+score[i+2]+score[i+3]+score[i+4]<lower)continue; possible++;
  std::array<u64,5> cof; int got=0;for(unsigned j=0;j<5;j++)cof[j]=a+i+j;for(int p:{2,3,5})for(auto& z:cof)while(z%p==0)z/=p;
  for(auto q:weights)for(auto& z:cof)if(z%q.prime==0){got++;do z/=q.prime;while(z%q.prime==0);}
  int bound=got;for(u64 z:cof){while(z>=1024){bound++;z/=1024;}}
  if(bound<27)continue;candidates++;int actual=got+3;for(auto z:cof)actual+=countlarge(z);if(actual>=30){printf("WINDOW %llu %d\n",(unsigned long long)(a+i),actual);fflush(stdout);hits++;}}
 if((a-first)/block%5000==4999||a+len-1==end){double d=std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count();fprintf(stderr,"PASS %llu..%llu possible %llu candidates %llu hits %llu seconds %.2f\n",(unsigned long long)first,(unsigned long long)(a+len-1),(unsigned long long)possible,(unsigned long long)candidates,(unsigned long long)hits,d);}}
}
