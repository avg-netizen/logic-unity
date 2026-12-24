// transfer.cpp N: Laver table A_N by rows of one period. Which critical points n < N are values f(m), m < N,
// for f in Inv_i (all solutions of u_i f = u_{i+1} f in A_N: an upper bound), and for f = u_i c (all c: attained), and for the closure of
// {u_k : k > i} and {u_i c} under application (N small)?  v(x) = 2-adic valuation; value 2^N means "n >= N".
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std; typedef unsigned u;
int N; u S; vector<vector<u>> R;
u ap(u a,u b){ if(a==S) return b; auto&r=R[a]; return r[(b-1)%r.size()]; }
int v(u x){ return __builtin_ctz(x); }
int main(int c,char**g){ N=atoi(g[1]); int cl=c>2?atoi(g[2]):0; S=1u<<N; R.resize(S+1);
  for(u a=S-1;a>=1;a--){ auto&r=R[a]; u x=a+1; r.push_back(x); while(x!=S){ x=ap(x,a+1); r.push_back(x);} }
  vector<u> w{1}; for(int k=0;k<4;k++) w.push_back(ap(1,w.back()));
  printf("A_%d  u0..u4 =",N); for(u x:w) printf(" %u",x); printf("\n");
  for(int i=0;i<4;i++){ printf(" u%d on criticals:",i); for(int m=0;m<N;m++) printf(" %d",v(ap(w[i],1u<<m))); printf("\n"); }
  for(int i=0;i<3;i++){
    vector<char> in(S+1),im(S+1); long cnt=0;
    for(u f=1;f<=S;f++){ if(ap(w[i],f)==ap(w[i+1],f)) in[f]=1,cnt++; im[ap(w[i],f)]=1; }
    vector<char> gen; 
    if(cl){ gen=im; for(int k=i+1;k<5;k++) gen[w[k]]=1; u x=w[4]; for(int k=0;k<40;k++){ x=ap(1,x); gen[x]=1; }
      vector<u> q; for(u f=1;f<=S;f++) if(gen[f]) q.push_back(f);
      for(size_t a=0;a<q.size();a++) for(size_t b=0;b<=a;b++) for(int s=0;s<2;s++){ u y=s?ap(q[b],q[a]):ap(q[a],q[b]); if(!gen[y]) gen[y]=1,q.push_back(y); } }
    printf(" i=%d: solutions %ld",i,cnt); if(cl) printf(", closure %ld",(long)count(gen.begin(),gen.end(),1)); printf(", images u_i c %ld\n",(long)count(im.begin(),im.end(),1));
    for(int m=0;m<N;m++){ vector<u> A(N+1),B(N+1),C(N+1);
      for(u f=1;f<=S;f++){ int n=v(ap(f,1u<<m)); if(n>=N) continue; if(in[f]&&!A[n]) A[n]=f; if(im[f]&&!B[n]) B[n]=f; if(cl&&gen[f]&&!C[n]) C[n]=f; }
      printf("   m=%2d  sol:",m); for(int n=0;n<N;n++) if(A[n]&&n!=m) printf(" %d",n);
      printf("  | u_i c:"); for(int n=0;n<N;n++) if(B[n]&&n!=m) printf(" %d(%u)",n,B[n]);
      if(cl){ printf("  | closure:"); for(int n=0;n<N;n++) if(C[n]&&n!=m) printf(" %d(%u)",n,C[n]); } printf("\n"); } } }
