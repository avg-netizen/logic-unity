// Independent literal integer replay of Lean's RawBLP, not a rank proof.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <optional>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Index = std::uint32_t;
struct Row { std::vector<Index> a; std::size_t step; bool operator==(const Row&) const = default; };
using Pattern = std::vector<Row>;

Index from_end(const Row& r, std::size_t n) {
    if (n > r.a.size()) return r.a.empty() ? 0 : r.a.front(); // Nat subtraction in fromEnd
    return n == 0 ? 0 : r.a[r.a.size()-n];
}
Index get(const Row& r, std::size_t i) { return i < r.a.size() ? r.a[i] : 0; }
bool suitable(const Row& r) { return r.a.size() > 3 && r.a.size() % 2; }
std::pair<Index,Index> window(const Row& r) {
    if (r.step+2 > r.a.size()) return {0,0};
    return {from_end(r,r.step+2),from_end(r,r.step+1)};
}
std::optional<Pattern> copied_rows(const Pattern& p) {
    if (p.size()==2 || p.empty()) return {};
    const auto& t=p.back();
    const auto [a,b]=window(t);
    if (!a) return {};
    Index branch=from_end(t,2);
    Pattern rows;
    for (std::size_t i=a-1;i<a-1+(b<a?0:b-a) && i<p.size();++i) {
        Row q;
        q.step=p[i].step;
        q.a.reserve(p[i].a.size());
        for (Index x:p[i].a) {
            if (x>b) return {};
            if (x<t.a.front()) q.a.push_back(x);
            else if (x<a) {
                auto pos=std::find(t.a.begin(),t.a.end(),x);
                if (pos==t.a.end()) return {};
                q.a.push_back(get(t,std::size_t(pos-t.a.begin())+t.step));
            } else {
                auto y=std::uint64_t(branch)+x-a;
                if (y>std::numeric_limits<Index>::max()) throw std::overflow_error("copy address");
                q.a.push_back(Index(y));
            }
        }
        rows.push_back(std::move(q));
    }
    return rows;
}
std::string kind(const Pattern& p) {
    if (p.size()==2) return "zero";
    if (!p.empty()) {
        const auto& r=p.back();
        if (r.a.size()>=3 && r.a[0]==0 && r.a[1]==1 && r.a[2]==2) {
            if (r.a.size()==6 && r.step==3) return "limit";
            if (r.a.size()==5) return "successor";
        }
    }
    return "M";
}
void replace_last(Pattern& p,Pattern&& copied) {
    p.pop_back();
    for (auto& r:copied) p.push_back(std::move(r));
}
Pattern E(Pattern p,unsigned m) {
    Index pivot=from_end(p.back(),3);
    p.pop_back();
    for (unsigned j=0;j<m;++j) {
        auto s=Index(p.size());
        p.push_back({{pivot,s+1,s+2},1});
        auto c=copied_rows(p);
        if (!c) throw std::runtime_error("E failed");
        replace_last(p,std::move(*c));
    }
    return p;
}
bool stable_row(const Pattern& p,std::size_t i) {
    const auto& r=p[i];
    if (!suitable(r)) return true;
    Index hi=get(r,r.step),lo=get(r,r.step?r.step-1:0);
    if (hi<=lo) return true;
    return hi<=i+1 && from_end(p[hi-1],3)<=lo;
}
bool stable_prefix(const Pattern& p,std::size_t from) {
    for (std::size_t i=from;i+1<p.size();++i) if (!stable_row(p,i)) return false;
    return true;
}
bool complete(Pattern& p,std::size_t i) {
    const auto& rr=p[i];
    Index lo=get(rr,rr.step?rr.step-1:0),hi=get(rr,rr.step),x=hi;
    std::vector<Index> chain{hi};
    auto fuel=hi;
    while (fuel && lo<x) {
        x = x && x<=p.size() ? from_end(p[x-1],3) : 0;
        chain.push_back(x);
        --fuel;
    }
    if (chain.size()<=2) return false;
    chain.pop_back(); chain.erase(chain.begin());
    std::sort(chain.begin(),chain.end());
    const Row r=rr;
    std::vector<Row> tail;
    auto n=chain.size();
    for (std::size_t j=i+1;j<p.size();++j) {
        auto q=std::move(p[j]);
        for (auto& z:q.a) if (i+1<z) z+=Index(n);
        tail.push_back(std::move(q));
    }
    p.resize(i);
    auto row_at=[&](std::size_t entries,std::size_t own,std::size_t step) {
        Row q{{},step};
        auto b=std::min(r.step,r.a.size());
        q.a.insert(q.a.end(),r.a.begin(),r.a.begin()+b);
        q.a.insert(q.a.end(),chain.begin(),chain.begin()+entries);
        if (b<r.a.size()) q.a.insert(q.a.end(),r.a.begin()+b,r.a.end()-1);
        for (std::size_t j=0;j<own;++j) q.a.push_back(Index(i+2+j));
        p.push_back(std::move(q));
    };
    for (std::size_t j=0;j<n;++j) row_at(j+1,j+1,r.step+j+1);
    row_at(n,n+1,r.step+n);
    for (auto& q:tail) p.push_back(std::move(q));
    return true;
}
std::size_t advance(Pattern& p,Pattern&& c,bool stable) {
    std::size_t old=p.size()-1;
    replace_last(p,std::move(c));
    std::size_t n=0;
    auto lower=stable?old:0;
    for (std::size_t i=p.size();i>lower;--i) {
        if (suitable(p[i-1])) n+=complete(p,i-1);
    }
    return n;
}
void print_row(const Row& r) {
    std::cout<<" [";
    for (std::size_t i=0;i<r.a.size();++i) std::cout<<(i?",":"")<<r.a[i];
    std::cout<<"]/"<<r.step;
}
int main(int argc,char** argv) {
    if (argc!=4 && (argc!=5 || std::string(argv[4])!="--events"))
        throw std::runtime_error("usage: replay first-limit.txt child-index maximum-moves [--events]");
    const bool events_enabled=argc==5;
    std::vector<std::pair<unsigned,std::size_t>> events;
    std::ifstream in(argv[1]); std::size_t rows;
    if (!(in>>rows) || rows!=71) throw std::runtime_error("expected 71 rows");
    Pattern p;
    for (std::size_t i=0;i<rows;++i) {
        std::size_t n,s;
        if (!(in>>n>>s)) throw std::runtime_error("missing row");
        Row r{{},s};
        for (std::size_t j=0;j<n;++j) { Index x; if (!(in>>x)) throw std::runtime_error("missing entry"); r.a.push_back(x); }
        p.push_back(std::move(r));
    }
    unsigned m=std::stoul(argv[2]); unsigned cap=std::stoul(argv[3]);
    p=E(std::move(p),m);
    bool stable=stable_prefix(p,0);
    std::size_t changes=0,fallback=0; unsigned last_change=0;
    for (unsigned j=0;j<=cap;++j) {
        auto c=copied_rows(p);
        auto cls=c?kind(p):(p.size()==2?"zero":"del");
        if (j==143 || j==231 || j==255 || j==100000 || j==686433 || j==686434 || j==cap || cls!="M") {
            auto [a,b]=window(p.back());
            std::cout<<"child "<<m<<" after "<<j<<" rows "<<p.size()<<" case "<<cls<<" window ["<<a<<","<<b<<")";
            print_row(p.back()); std::cout<<" completions "<<changes<<" last "<<last_change<<" fallback "<<fallback<<std::endl;
        }
        if (j==cap || cls!="M") {
            std::uint32_t hash=2166136261u;
            auto feed=[&](std::uint32_t x){ hash=(hash^x)*16777619u; };
            for (const auto& row:p) {
                feed(std::uint32_t(row.a.size())); feed(std::uint32_t(row.step));
                for (Index x:row.a) feed(x);
            }
            std::cout<<"checksum "<<std::hex<<hash<<std::dec<<"\n";
            if (events_enabled) {
                std::cout<<"events";
                for (auto [step,count]:events) std::cout<<" "<<step<<":"<<count;
                std::cout<<"\n";
            }
            return 0;
        }
        auto old=p.size()-1;
        const auto old_changes=changes;
        if (!stable) ++fallback;
        if (j<256) {
            Pattern q=p; Pattern cc=*c;
            auto nf=advance(q,std::move(cc),false);
            auto n=advance(p,std::move(*c),stable);
            if (n!=nf || q!=p) throw std::runtime_error("full-scan mismatch");
            changes+=n;if (n) last_change=j+1;
        } else {
            auto n=advance(p,std::move(*c),stable);
            changes+=n;if (n) last_change=j+1;
        }
        if (events_enabled && old_changes!=changes) events.emplace_back(j+1,changes-old_changes);
        stable=stable_prefix(p,stable?old:0);
    }
}
