// Single-threaded exact exclusion for OEIS A396018. See the accompanying explanation.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <numeric>
#include <chrono>
#if defined(__aarch64__)
#include <arm_neon.h>
#endif
using namespace std;using Z=uint64_t;using W=__uint128_t;
static int floorlog(Z n){return 63-__builtin_clzll(n);}static int floorlog128(W n){return n>>64?64+floorlog(n>>64):floorlog(n);}
int uppercost(Z n){int s=max(0,floorlog(n)-29);Z q=(n+(1ULL<<s)-1)>>s;W z=(W)q*q;return floorlog128(z*z)+4*s;}
vector<int> primes;int omega(Z n){int c=0;for(int p:primes){if((Z)p*p>n)break;if(n%p==0){if(p>5)c++;do{n/=p;}while(n%p==0);}}return c+(n>5);}
struct add{int p,w;};int main(int argc,char**argv){if(argc!=3)return 1;Z lo0=strtoull(argv[1],0,10),end=strtoull(argv[2],0,10);if(lo0<1||end>1500000000000ULL||end<lo0)return 1;Z step=1<<17;vector<uint8_t> sieve(1300001),a(step+20);for(int i=2;i<=1300000;i++){if(sieve[i])continue;primes.push_back(i);if((Z)i*i<=1300000)for(int j=i*i;j<=1300000;j+=i)sieve[j]=1;}
 vector<add> ops;for(int p:{2,3,5}){int e=(p==2?4:p==3?3:2),d=1;for(int j=0;j<e;j++){d*=p;ops.push_back({d,-floorlog((Z)p*p*p*p)});}}for(int p:primes){if(p>255)break;if(p>5)ops.push_back({p,32-floorlog((Z)p*p*p*p)});}
 // Bake the low periods into a single table. Its period is 16*27*25 = 10800.
 vector<uint8_t> base(10800);for(int i=0;i<10800;i++){int v=54;for(auto e:ops)if(e.w<0&&i%e.p==0)v+=e.w;base[i]=v;}
 Z candidates=0,hit30=0,hit31=0;auto start=chrono::steady_clock::now();
 for(Z lo=lo0;lo<=end;lo+=step){int n=min(step,end-lo+1);int j=0,r=lo%base.size();while(j<n+4){int count=min<int>(base.size()-r,n+4-j);__builtin_memcpy(a.data()+j,base.data()+r,count);r=0;j+=count;}
 for(auto v:ops){if(v.w<0)continue;for(int i=(v.p-lo%v.p)%v.p;i<n+4;i+=v.p)a[i]+=v.w;}
 const int c=uppercost(lo+n+3)-54; for(int i=0;i<n+4;i++)a[i]=(int(a[i])+c)/32;
 auto test=[&](int i){candidates++;int count=3;for(int j=0;j<5;j++)count+=omega(lo+i+j);if(count>=30){printf("EXACT %llu %d\n",(unsigned long long)(lo+i),count);fflush(stdout);hit30+=count==30;hit31+=count>=31;}};
 int rem=0;
#if defined(__aarch64__)
 for(;rem+16<=n;rem+=16){uint8x16_t v=vld1q_u8(&a[rem]);for(int d=1;d<=4;d++)v=vaddq_u8(v,vld1q_u8(&a[rem+d]));if(vmaxvq_u8(v)<27)continue;uint8_t out[16];vst1q_u8(out,v);for(int k=0;k<16;k++)if(out[k]>=27)test(rem+k);}
#endif
 for(;rem<n;rem++)if(a[rem]+a[rem+1]+a[rem+2]+a[rem+3]+a[rem+4]>=27)test(rem);
 if(((lo-lo0)/step+1)%4096==0||lo+n-1==end){double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();fprintf(stderr,"CHECK %llu..%llu candidates %llu eq30 %llu ge31 %llu seconds %.3f\n",(unsigned long long)lo0,(unsigned long long)(lo+n-1),(unsigned long long)candidates,(unsigned long long)hit30,(unsigned long long)hit31,sec);fflush(stderr);}}
}
