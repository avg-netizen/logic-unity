// for maps f of P to Q: rows after z against rows after f(z)
#define NOMAIN
#define NOMAIN2
#include "su.cpp"
mt19937 rng;
bool gor(const T&a,const T&b,int i){ if(i>a.n)return true; if(++nodes>200000)return false; int z=a.pt[i],fz=z<2?z:ff[z]; int A=num(a,i); vector<int> qs; for(int q=max(ff[i-1]+1,3);q<=b.n-(a.n-i);q++)qs.push_back(q); if(rng()%2)shuffle(qs.begin(),qs.end(),rng); for(int q:qs){ if(!okk(a,i,b,q))continue; int r=b.pt[q]; while(r>fz&&r>=3&&num(b,r)>=A)r=b.pt[r]; if(r!=fz)continue; ff[i]=q; if(gor(a,b,i+1))return true; } return false; }
int main(int c,char**v){ L=atoi(v[1]); VAR=0; int cnt0=atoi(v[2]); rng.seed(atoi(v[3])); int cut=atoi(v[4]); int mn=atoi(v[5]); P start=getenv("START")?parse(getenv("START")):fam(L); P p=start; map<string,pair<T,U>> col; long st=0; 
 while((int)col.size()<cnt0&&st<6000000){ st++; int cc=casev(p); if(cc==0||(int)p.size()<mn){p=start;continue;} if((int)rng()%100<cut)p.resize(p.size()-1-rng()%min<int>(6,p.size()-6)); else p=nxt(p,cc); if(rng()%3==0){T w=mk(p); if(!w.v)col[w.s]={w,mk2(p)};} }
 map<string,long> cnt; map<string,string> ex; map<string,size_t> el; long maps=0; vector<pair<T,U>> ts; for(auto&x:col)ts.push_back(x.second);
 for(auto&A:ts)for(auto&Bb:ts){ const T&a=A.first,&b=Bb.first; if(a.n>b.n)continue; nodes=0; ff[1]=1;ff[2]=2; if(!gor(a,b,3))continue; maps++; auto na=[&](int i){return A.second.nm[i]=="N^";}; auto nb=[&](int i){return Bb.second.nm[i]=="N^";};
  for(int z=2;z<=a.n;z++){ int w=ff[z]; string res; for(int i=1;z+i<=a.n;i++){ int za=a.pt[z+i]; bool ia=za>=z; if(!ia&&!na(z+i))break; if(w+i>b.n){res="end";break;} int zb=b.pt[w+i]; bool ib=zb>=w; if(!ia){ if(ib)break; if(!nb(w+i)){res="closed at outer N^";break;} if(zb==ff[za])continue; if(zb>ff[za])break; res="lower head at outer N^";break; } if(!ib){res="outside";break;} if(za-z==zb-w&&num(a,z+i)==num(b,w+i))continue; if(zb-w>za-z||(zb-w==za-z&&num(b,w+i)>num(a,z+i)))break; res="smaller"; break; }
   if(!res.empty()){ string k=res+" | "+A.second.nm[z]+" -> "+Bb.second.nm[w]; string s=to_string(z)+"->"+to_string(w)+" "+a.s+" INTO "+b.s; if(!cnt[k]++||s.size()<el[k]){el[k]=s.size();ex[k]=s;} } } }
 printf("tapes %zu maps %ld\n",ts.size(),maps); for(auto&x:cnt)printf("%-40s %ld  %s\n",x.first.c_str(),x.second,ex[x.first].c_str()); }
