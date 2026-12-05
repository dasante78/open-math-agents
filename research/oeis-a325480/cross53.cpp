// Second verification of the global dense-window cutoffs. Enumerates every 53-smooth number
// by unique factorization up to the single published short-pair bound, with no pair-table lookups.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using Z=uint64_t;using V=std::vector<Z>;
const Z B=109622322265625ULL, N=113;
const int p[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53};
void gen(int i,int e,Z x,V& out){if(i==e){out.push_back(x);return;}while(true){gen(i+1,e,x,out);if(x>(B+112)/p[i])break;x*=p[i];}}
int main(){
 V left,right;gen(0,7,1,left);gen(7,16,1,right);std::sort(right.begin(),right.end());
 std::vector<std::pair<Z,Z>> ranges;
 Z ante=0,prev=0,total=0;
 for(Z lo=1;lo<=B+112;lo*=2){
  Z hi=std::min(B+112,2*lo-1);V bin;
  for(Z a:left){if(a>hi)continue;
   auto first=std::lower_bound(right.begin(),right.end(),(lo+a-1)/a),last=std::upper_bound(right.begin(),right.end(),hi/a);
   for(;first!=last;first++)bin.push_back(a**first);
  }
  std::sort(bin.begin(),bin.end());
  for(Z x:bin){total++;assert(prev<x);
    if(ante&&x-ante<=112){Z l=x>112?x-112:1, u=ante;
       if(!ranges.empty()&&l<=ranges.back().second+1)ranges.back().second=std::max(ranges.back().second,u);
       else ranges.emplace_back(l,u);}
    ante=prev;prev=x;
  }
 }
 std::vector<unsigned> primes;for(unsigned d=2;d<=113;d++){bool q=true;for(unsigned k=2;k<d;k++)if(d%k==0)q=false;if(q)primes.push_back(d);}
 Z M[114]={},nstarts=0;
 for(auto [a,b]:ranges){
  auto len=b-a+113;nstarts+=b-a+1;
  std::vector<uint8_t> thresh(len,1);
  for(Z j=0;j<len;j++){Z x=a+j;for(unsigned q:primes)if(x%q==0){thresh[j]=q;while(x%q==0)x/=q;}if(x!=1)thresh[j]=255;}
  for(unsigned n=40;n<=113;n++){
   unsigned pi=std::upper_bound(primes.begin(),primes.end(),n)-primes.begin(), c=0;
   for(unsigned j=0;j<n;j++)c+=thresh[j]<=n;
   for(Z i=0;i<=b-a;i++){
    if(c>=pi)M[n]=a+i;
    if(i!=b-a)c=(c-(thresh[i]<=n))+(thresh[i+n]<=n);
   }
  }
 }
 std::cout<<"# "<<total<<" smooth integers, "<<ranges.size()<<" merged intervals containing triples, "<<nstarts<<" candidate starts.\n";
 for(unsigned n=40;n<=113;n++){assert(M[n]);std::cout<<n<<" "<<M[n]<<"\n";}
}
