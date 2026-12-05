// Evaluate starts obtained from the published 53-smooth short-pair classification.
// usage: extended close53pairs.txt ; reconstruction instructions in the accompanying readme
#include <algorithm>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <unordered_map>
#include <vector>
#include <utility>
using U=uint64_t;using I=std::pair<U,U>;
int main(int argc,char**argv){
 assert(argc==2);std::vector<unsigned> pp;
 for(unsigned p=2;p<=113;p++){bool prime=true;for(unsigned q=2;q*q<=p;q++)if(p%q==0)prime=false;if(prime)pp.push_back(p);}
 const unsigned N=113;
 unsigned h[N+1]={}, pi[N+1]={},dmax=0;
 for(unsigned n=40;n<=N;n++){int small=0,extra=0;for(auto p:pp)if(p<=n){pi[n]++; if(p<=53)small++;else extra+=(n-1)/p;}
   h[n]=small-extra;assert(h[n]>=3);unsigned d=(n-1)/(h[n]-1);assert(d<=58);dmax=std::max(dmax,d);}
 std::ifstream in(argv[1]);assert(in);U x,d;std::vector<I> ranges;
 while(in>>x>>d)if(d<=dmax){U start=x+d>N-1?x+d-(N-1):1;ranges.emplace_back(start,x);}
 std::sort(ranges.begin(),ranges.end());std::vector<I> merged;
 for(auto t:ranges)if(!merged.empty()&&t.first<=merged.back().second+1)merged.back().second=std::max(t.second,merged.back().second);else merged.push_back(t);
 std::unordered_map<U,std::vector<U>> cache;
 auto greater=[&](U v,unsigned n){
  auto it=cache.find(v);
  if(it==cache.end()){U a=v;std::vector<U> f;for(U p=2;p*p<=a;p+=(p==2?1:2))if(a%p==0){f.push_back(p);do{a/=p;}while(a%p==0);}if(a>1)f.push_back(a);it=cache.emplace(v,std::move(f)).first;}
  return unsigned(it->second.end()-std::upper_bound(it->second.begin(),it->second.end(),n));
 };
 U makes[N+1]={},valid[N+1]={},M[N+1]={},maxcand[N+1]={};
 U total=0;
 for(auto [a,b]:merged){
   assert(a>=1&&a<=b&&b<200000000000000ULL);
   size_t count=b-a+1,len=count+N-1;total+=count;
   std::vector<U> residual(len);std::vector<uint8_t> largest(len,1);
   for(size_t j=0;j<len;j++)residual[j]=a+j;
   for(auto p:pp)for(size_t j=(p-a%p)%p;j<len;j+=p){
     do{residual[j]/=p;}while(residual[j]%p==0);largest[j]=p;}
   for(size_t j=0;j<len;j++)if(residual[j]>1)largest[j]=255;
   for(unsigned n=40;n<=N;n++){
    unsigned freq=0;for(unsigned j=0;j<n;j++)freq+=largest[j]<=n;
    for(size_t k=0;k<count;k++){
      if(freq>=pi[n]){
        U m=a+k;makes[n]++;maxcand[n]=m;unsigned om=pi[n];
        for(unsigned j=0;j<n&&om<=n;j++)om+=greater(m+j,n);
        if(om<=n){valid[n]++;M[n]=m;}
      }
      if(k+1<count){freq-=largest[k]<=n;freq+=largest[k+n]<=n;}
    }
   }
 }
 std::cout<<"# all starts represented by "<<total<<" positive integers in "<<merged.size()<<" merged intervals; pair-gap cutoff "<<dmax<<"; exact trial-division cache "<<cache.size()<<" entries\n";
 std::cout<<"# n smooth53_lower max_dense candidates valid maximum\n";
 for(unsigned n=40;n<=N;n++){assert(M[n]);std::cout<<n<<" "<<h[n]<<" "<<maxcand[n]<<" "<<makes[n]<<" "<<valid[n]<<" "<<M[n]<<"\n";}
}
