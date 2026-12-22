// Standalone optional density audit. Compile with c++ -std=c++17 -O2.
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using Z = std::uint64_t;
constexpr unsigned depth = 24;
constexpr Z mod = Z(1)<<depth;
static std::vector<unsigned char> quick(mod);
static Z counts[depth+1], isolated = 0;
Z T(Z a){return a%2 ? (3*a+1)/2 : a/2;}

// At this node x=a+A*t, y=b+B*t, index r+2^d*t.
void visit(unsigned d,Z r,Z a,Z A,Z b,Z B) {
    if (a==b && A==B) {
        counts[d]+=mod>>d;
        for(Z n=r; n<mod; n+=(Z(1)<<d)) quick[n]=1;
        return;
    }
    if(d==depth) {
        if (A!=B && ((a>=b && A<B && (a-b)%(B-A)==0) ||
                     (b>=a && B<A && (b-a)%(A-B)==0))) ++isolated;
        return;
    }
    for (Z bit=0; bit<2; ++bit) {
        Z u=a+A*bit, v=b+B*bit;
        // The largest next slope is 3^34. The reduced offsets are
        // at most that slope plus 59049 by the affine step recurrence.
        assert(u<Z(1)<<57 && v<Z(1)<<57);
        visit(d+1,r+(bit<<d),T(u),u%2?3*A:A,T(v),v%2?3*B:B);
    }
}
int main() {
    visit(0,0,506,19683,1516,59049);
    Z total=0;
    for(unsigned d=0;d<=depth;d++) total+=counts[d];
    std::cout<<"uniform direct residues " <<total<<" / "<<mod<<"\n";
    std::cout<<"further isolated indices "<<isolated<<"\n";
    // Count intersections of the uniform residues with each high progression.
    std::string line,a,b,rest;
    std::ifstream f("links.tsv");
    assert(std::getline(f,line));
    std::ofstream out("quick_intersections.tmp");
    unsigned j=0;
    while (f>>a>>b && std::getline(f,rest)){
        auto rem=[](std::string s) {
            Z x=0;
            for(char c:s) x=(10*x+(c-'0'))%mod;
            return x;
        };
        Z r=rem(a), step=rem(b),hits=0,tries=0,w=r;
        do {++tries;hits+=quick[w];w=(w+step)%mod;} while(w!=r);
        out<<hits<<' '<<tries<<'\n';
        ++j;
    }
    assert(j==352);
    std::cout<<"progressions meeting uniform residues tested "<<j<<"\n";
}
