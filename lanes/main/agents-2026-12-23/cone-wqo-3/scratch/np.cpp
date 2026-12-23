// all states of the cut walk: closed form of the hung row (last), chain form, preorder, and which rows are jumped
#define NOMAIN
#define NOMAIN2
#include "su.cpp"
map<string,long> cnt; map<string,string> ex; 
void chk(const P&p){ T t=mk(p); if(t.v)return; int n=t.n; vector<int> hd(n+1,0),a(n+1,0),b(n+1,0),kd=t.kd,la(n+1,0),ch(n+1,0); vector<char> nh(n+1,0);
 for(int i=1;i<=n;i++){ string s=shp(p[i-1],i); int x=0,y=0; if(s.size()>1)sscanf(s.c_str()+1,"%d,%d",&x,&y); if(s[0]=='F'||s[0]=='S')hd[i]=x; }
 auto add=[&](string k,int i,int r){ if(!cnt[k]++||t.s.size()<ex[k].size()-12)ex[k]="("+to_string(r)+","+to_string(i)+")        "+t.s; };
 for(int i=3;i<=n;i++){ int z=t.pt[i]; nh[i]=kd[i]==1&&kd[z]==3; la[i]=ch[i]=z; if(nh[i]){ int q=i-1; while(q>z&&hd[q]!=z)q--; la[i]=q; q=i-1; while(q>z&&hd[q]!=z)q=ch[q]; ch[i]=q; if(q<z)add("chain misses the head",i,z); if(ch[i]!=la[i])add("last and chain differ",i,la[i]); } }
 for(int i=3;i<=n;i++)for(int r=la[i]+1;r<i;r++)if(la[r]<la[i])add("last: not preorder",i,r);
 for(int i=3;i<=n;i++)for(int r=ch[i]+1;r<i;r++)if(ch[r]<ch[i])add("chain: not preorder",i,r);
 string nm="?NSKFV"; for(int i=3;i<=n;i++)for(int r=t.pt[i]+1;r<i;r++)if(t.pt[r]<t.pt[i])add(string("jumped ")+(nh[r]?"N^":string(1,nm[kd[r]]))+" by "+(nh[i]?"N^":string(1,nm[kd[i]])),i,r); }
int main(int c,char**v){ L=atoi(v[1]); long N=atol(v[2]); P st=getenv("START")?parse(getenv("START")):fam(L); if((int)st.size()>L)st.resize(L); P p=st; long m=0; if(!N){ for(;;){ int cc=casev(p); chk(p); m++; if(!cc)break; p=nxt(p,cc);} }
 else { mt19937 rng(atoi(v[3])); int cut=atoi(v[4]); for(;m<N;m++){ int cc=casev(p); if(!cc||(int)p.size()<9){p=st;continue;} chk(p); if((int)rng()%100<cut)p.resize(p.size()-1-rng()%min<int>(6,p.size()-6)); else p=nxt(p,cc);} }
 printf("L %d states %ld\n",L,m); for(auto&x:cnt)printf("%-30s %ld %s\n",x.first.c_str(),x.second,ex[x.first].c_str()); }
