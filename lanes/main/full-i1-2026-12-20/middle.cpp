// Only the middle -> output instance of RealizeQiCompletion.
// g++ -O3 -std=c++17 middle.cpp -o /tmp/middle && /tmp/middle 24
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using U = uint32_t;
const U B=27, mask=(1u<<B)-1;
int n;
vector<U> rows;
U per(U p) { return 1u << (rows[p] >> B); }
int bit(U p) { assert(p); return __builtin_ctz(p); }
U top(U p) { return 1u << (31-__builtin_clz(p)); }
// p stands for 2^n-a, j is the zero-based column.
// Return 2^n - (a * (j+1)). An entire row fits in one length and
// one cut, by projection modulo the leading bit and strict increase.
U get(U p, U j) {
    U result=0;
    for (;;) {
        U b=top(p);
        j &= per(p)-1;
        if (p==b) return result | (p-j-1);
        if (j < (rows[p]&mask)) result|=b;
        p^=b;
    }
}
void build() {
    for (U b=1; b<rows.size(); b*=2) {
        rows[b]=U(bit(b))<<B;
        for (U p=b+1;p<2*b;++p) {
            U q=p-1, h=0;
            do {
                ++h;
                // Next entry is q's row at column a+1, a=-p modulo its period.
                q=get(q,0u-p);
            } while (q>=b);
            U d=per(p-b);
            if(h>d){cerr<<"bad "<<p<<" h "<<h<<" d "<<d<<" low "<<p-b<<endl;exit(2);}
            rows[p]=((U(bit(d))+(h==d))<<B)|h;
        }
        cerr<<"built through exponent "<<bit(b)+1<<endl;
    }
}
int act(U p,int i) {
    if(i>=n || (rows[p]>>B)<=U(i))return n;
    for(;;) {
        U b=top(p);
        if(p==b)return i;
        p^=b;
        if ((rows[p]>>B)<=U(i))return bit(b);
    }
}
void checksmall() {
    // Independent standard positive-table recursion, through exponent 17.
    int m=min(n,17);
    U N=1u<<m;
    vector<vector<U>> a(N+1);
    for(U i=1;i<=N;++i)a[N].push_back(i);
    for(U i=N-1;i;--i) {
        for(U z=i+1;;z=a[z][i%a[z].size()]) {
            U j=a[i].size();
            assert(get(N-i,j)==N-z);
            a[i].push_back(z);
            if(z==N)break;
        }
        assert(a[i].size()==per(N-i));
        for(int k=0;k<m;++k)
            assert(bit(a[i][((1u<<k)-1)%a[i].size()])==min(m,act(N-i,k)));
    }
    cout<<"positive recursion agrees through exponent "<<m<<endl;
}
struct Base {
    int c,x,y,z;
    U a;
    array<U,30> third{};
};
int main(int argc,char **argv) {
    if(argc!=2 || (n=atoi(argv[1]))<9 || n>27) return 1;
    U N=1u<<n;
    rows.resize(N);
    build();
    checksmall();
    vector<Base> bases;
    static bool have[28][28][28][28];
    for(U a=1;a<N;++a){
        int c=bit(a), x=act(a,c), y=act(a,x), z=act(a,y);
        if(2*z-c>=n || have[c][x][y][z]) continue;
        bases.push_back({c,x,y,z,a});
        have[c][x][y][z]=true;
    }
    // Index possible bases by the first arrow of the third or fourth row.
    vector<int> pre[28][28],last[28][28];
    for(int i=0;i<int(bases.size());++i){
        auto &b=bases[i];
        pre[b.c][b.y].push_back(i);
    }
    for(U a=1;a<N;++a) {
        int c=bit(a),y=act(a,c);
        if(y==n)continue;
        for(int i:pre[c][y]) {
            auto &b=bases[i];
            int z=act(a,b.x);
            if(z==b.z)b.third[act(a,y)]=a;
        }
    }
    for(int i=0;i<int(bases.size());++i) {
        auto &b=bases[i];
        cout<<"base "<<b.c<<" "<<b.x<<" "<<b.y<<" "<<b.z<<" possible fifth indices";
        for(int t=b.z+1;t<=n;++t) if(b.third[t]){
            if(t==n)cout<<" >="<<n;
            else cout<<" "<<t;
        }
        cout<<"\n";
        if(any_of(b.third.begin(),b.third.begin()+n,[](U t){return t!=0;}))
            last[b.c][b.z].push_back(i);
    }
    array<int,7> best{n};
    int idx=-1;
    for(U a=1;a<N;++a) {
        int c=bit(a),z=act(a,c);
        if(z==n)continue;
        for(int i:last[c][z]) {
            auto &b=bases[i];
            int t=act(a,b.x);
            if(t==n || !b.third[t])continue;
            int p=act(a,z);
            if(p==n)continue;
            // Positive representative on the exact cutoff for the final row.
            int u=int((1u<<(p+1)) - (a% (1u<<(p+1))));
            array<int,7> key{p,t,z,b.y,b.x,c,u};
            if(key<best) {best=key;idx=i;}
        }
    }
    if(idx<0){cout<<"no middle chart with top < "<<n<<endl;return 0;}
    auto [p,t,z,y,x,c,u]=best;
    U bound=1u<<(p+1);
    auto &b=bases[idx];
    int r=act(bound-u,y);
    cout<<"least input "<<c<<" "<<x<<" "<<y<<" "<<z<<" "<<t<<" "<<p
        <<" positive witnesses at exponent "<<n<<": "<<N-b.a<<" "<<N-b.third[t]
        <<", last positive representative at exponent "<<p+1<<": "<<u<<" reply "<<r<<endl;
    assert(t<r && r<p);
    for(int i=t+1;i<r;++i) {
        for(U a=bound-1;a;--a) if(bit(a)==c && act(a,c)==z && act(a,x)==t &&
                                    act(a,y)==i && act(a,z)==p) {
            cout<<"smaller reply "<<i<<" works with "<<bound-a<<endl;
            return 0;
        }
        cout<<"reply "<<i<<" fails"<<endl;
    }
    cout<<"no smaller reply"<<endl;
}
