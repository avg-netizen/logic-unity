// SU in the raw references: rows after q against rows after p; N of a head that refers before q: compared if both refer to the same head
#define NOMAIN
#define NOMAIN2
#include "su.cpp"
int main(int c,char**v){ L=atoi(v[1]); long N=atol(v[2]); mt19937 rng(atoi(v[3])); int cut=atoi(v[4]); int mn=atoi(v[5]); P start=getenv("START")?parse(getenv("START")):fam(L); P p=start; map<string,long> cnt; map<string,string> ex; map<string,size_t> el; set<string> seen;
 for(long st=0;st<N;st++){ int cc=casev(p); if(cc==0||(int)p.size()<mn){p=start;continue;} U u=mk2(p); T t=mk(p); string s; for(size_t i=0;i<p.size();i++)s+=shp(p[i],i+1)+" "; vector<int> d(t.n+1,0); for(int i=3;i<=t.n;i++)d[i]=d[t.pt[i]]+1;
  auto nh=[&](int i){return u.nm[i]=="N^";};
  if(s.find('V')==string::npos&&seen.insert(s).second){ auto add=[&](string k,int a,int b){ if(!cnt[k]++||s.size()<el[k]){el[k]=s.size();ex[k]="("+to_string(a)+","+to_string(b)+") "+s;} };
  for(int a=3;a<=t.n;a++){ for(int q=a+1;q<=t.n;q++){ if(d[q]<d[a]&&!nh(q))break; if(d[q]<d[a])continue; if(num(t,a)>num(t,q))continue; bool ok=true; int r=t.pt[q]; while(r>=a&&ok){ if(num(t,r)<num(t,a))ok=false; r=t.pt[r]; } if(!ok)continue; 
    // is q in the scope: r now the last row on the way below a
    bool in=false; for(int r=q;r>=3;r=t.pt[r])if(r==a||t.pt[r]==t.pt[a]){in=true;break;} if(!in)continue;
    string rel=d[q]==d[a]?"sib ":"deep "; if(d[q]==d[a]&&num(t,q)>num(t,a))add("SIB "+u.nm[a]+" "+u.nm[q],a,q);
    for(int i=1;q+i<=t.n;i++){ int zq=t.pt[q+i],za=t.pt[a+i]; bool iq=zq>=q,ia=za>=a; if(!iq&&!nh(q+i))break; if(!iq){ if(ia)break; if(nh(a+i)&&za==zq)continue; break; } if(ia&&za-a==zq-q&&num(t,a+i)==num(t,q+i))continue; if(!ia||zq-q>za-a||(zq-q==za-a&&num(t,q+i)>num(t,a+i)))add("SU "+rel+u.nm[a]+(num(t,a)==num(t,q)?" = ":" < ")+u.nm[q],a,q); break; } } } }
  if((int)rng()%100<cut)p.resize(p.size()-1-rng()%min<int>(6,p.size()-6)); else p=nxt(p,cc);} printf("tapes %zu\n",seen.size()); for(auto&x:cnt)printf("%-34s %ld  %s\n",x.first.c_str(),x.second,ex[x.first].substr(0,150).c_str()); }
