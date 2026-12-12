// Exact slice-backed replay of Lean's RawBLP, not a rank proof.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <utility>
#include <unordered_map>
#include <vector>

using Index = std::uint32_t;
// Completion writes a triangular family. All generated rows use
// slices of one source and one sorted chain, plus their own final run.
// A slice owns its backing data, so earlier vector reallocations are safe.
struct CompletionData {
    std::vector<Index> source, chain;
    std::size_t split, address;
    std::size_t source_size() const { return source.size()-(split<source.size()); }
};
struct Entries {
    std::vector<Index> literal;
    std::shared_ptr<const CompletionData> packed;
    std::size_t chain_count=0, own_count=0;

    Entries() = default;
    Entries(std::initializer_list<Index> xs):literal(xs){}
    Entries(std::shared_ptr<const CompletionData> data,std::size_t count,std::size_t own):
        packed(std::move(data)),chain_count(count),own_count(own){}
    std::size_t size() const {
        if (!packed) return literal.size();
        return packed->source_size()+chain_count+own_count;
    }
    bool empty() const { return size()==0; }
    Index operator[](std::size_t i) const {
        if (!packed) return literal[i];
        if (i<packed->split) return packed->source[i];
        i-=packed->split;
        if (i<chain_count) return packed->chain[i];
        i-=chain_count;
        std::size_t tail=packed->source_size()-packed->split;
        if (i<tail) return packed->source[packed->split+i];
        return Index(packed->address+i-tail);
    }
    Index front() const { return (*this)[0]; }
    void reserve(std::size_t n) { literal.reserve(n); }
    void push_back(Index x) { literal.push_back(x); }
    std::size_t first(Index target) const {
        if (!packed) return std::find(literal.begin(),literal.end(),target)-literal.begin();
        const auto& src=packed->source;
        const auto& chain=packed->chain;
        auto prefix_end=src.begin()+packed->split;
        auto i=std::find(src.begin(),prefix_end,target);
        if (i!=prefix_end) return i-src.begin();
        auto chain_end=chain.begin()+chain_count;
        auto j=std::lower_bound(chain.begin(),chain_end,target);
        if (j!=chain_end && *j==target) return packed->split+(j-chain.begin());
        auto source_end=src.begin()+packed->source_size();
        i=std::find(prefix_end,source_end,target);
        if (i!=source_end) return (i-src.begin())+chain_count;
        if (target>=packed->address && target-packed->address<own_count)
            return packed->source_size()+chain_count+(target-packed->address);
        return size();
    }
    std::vector<Index> unpack() const {
        if (!packed) return literal;
        std::vector<Index> out; out.reserve(size());
        for (std::size_t i=0;i<size();++i) out.push_back((*this)[i]);
        return out;
    }
    void shift_after(std::size_t cut,Index delta) {
        if (packed) { literal=unpack(); packed.reset(); }
        for (auto& x:literal) if (cut<x) x+=delta;
    }
    bool operator==(const Entries& rhs) const {
        if (size()!=rhs.size()) return false;
        for (std::size_t i=0;i<size();++i) if ((*this)[i]!=rhs[i]) return false;
        return true;
    }
};
struct Row { Entries a; std::size_t step; bool operator==(const Row&) const = default; };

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
    std::unordered_map<Index,std::size_t> first_index;
    bool make_index=false;
    if (t.a.size()>=512) {
        for (std::size_t i=a-1;i<a-1+(b<a?0:b-a) && i<p.size();++i) {
            if (p[i].a.size()>=128) {make_index=true; break;}
        }
    }
    if (make_index) {
        first_index.reserve(t.a.size());
        for (std::size_t j=0;j<t.a.size();++j) first_index.try_emplace(t.a[j],j);
    }
    const auto first=[&](Index x) {
        if (!make_index) return t.a.first(x);
        auto it=first_index.find(x);
        return it==first_index.end()?t.a.size():it->second;
    };
    for (std::size_t i=a-1;i<a-1+(b<a?0:b-a) && i<p.size();++i) {
        Row q;
        q.step=p[i].step;
        q.a.reserve(p[i].a.size());
        for (std::size_t k=0;k<p[i].a.size();++k) {
            auto x=p[i].a[k];
            if (x>b) return {};
            if (x<t.a.front()) q.a.push_back(x);
            else if (x<a) {
                auto pos=first(x);
                if (pos==t.a.size()) return {};
                q.a.push_back(get(t,pos+t.step));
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
bool verify_slices=false;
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
    const bool strictly_descending=std::adjacent_find(chain.begin(),chain.end(),
        [](Index x,Index y){return x<=y;})==chain.end();
    std::sort(chain.begin(),chain.end());
    if (verify_slices && chain.size()>=10000) {
        std::cout<<"large completion "<<chain.size()<<" links"
                 <<(strictly_descending?" descending":" not descending")
                 <<" lo "<<lo<<" hi "<<hi<<" spans";
        for (std::size_t k=0;k<chain.size();) {
            std::size_t j=k+1;
            while (j<chain.size() && chain[j]==chain[j-1]+1) ++j;
            std::cout<<" "<<chain[k]<<":"<<(j-k);
            k=j;
        }
        std::cout<<std::endl;
    }
    const Row r=rr;
    std::vector<Row> tail;
    auto n=chain.size();
    for (std::size_t j=i+1;j<p.size();++j) {
        auto q=std::move(p[j]);
        q.a.shift_after(i+1,Index(n));
        tail.push_back(std::move(q));
    }
    p.resize(i);
    auto input=r.a.unpack();
    if (input.empty()) throw std::runtime_error("cannot complete empty row");
    auto split=std::min(r.step,input.size());
    auto data=std::make_shared<CompletionData>(
        CompletionData{std::move(input),std::move(chain),split,i+2});
    auto emit=[&](std::size_t count,std::size_t own,std::size_t step) {
        Entries e(data,count,own);
        if (verify_slices) {
            // Independent materialization of the raw comp formula, one row at a time.
            const auto& source=data->source;
            const auto& sorted=data->chain;
            std::vector<Index> expected;
            const auto split_at=std::min(r.step,source.size());
            expected.insert(expected.end(),source.begin(),source.begin()+split_at);
            expected.insert(expected.end(),sorted.begin(),sorted.begin()+count);
            if (split_at<source.size()) expected.insert(expected.end(),source.begin()+split_at,source.end()-1);
            for (std::size_t j=0;j<own;++j) expected.push_back(Index(i+2+j));
            if (e.unpack()!=expected) throw std::runtime_error("completion slice mismatch");
        }
        p.push_back({std::move(e),step});
    };
    for (std::size_t j=0;j<n;++j) emit(j+1,j+1,r.step+j+1);
    emit(n,n+1,r.step+n);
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
    if (argc<4)
        throw std::runtime_error("usage: replay first-limit.txt child-index maximum-moves [--events] [--verify-slices]");
    bool events_enabled=false;
    for (int i=4;i<argc;++i) {
        std::string opt(argv[i]);
        if (opt=="--events") events_enabled=true;
        else if (opt=="--verify-slices") verify_slices=true;
        else throw std::runtime_error("unknown option: "+opt);
    }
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
        if (j==143 || j==231 || j==255 || j==100000 || j==686433 || j==686434 || j==6460473 || j==6460474 || j==cap || cls!="M") {
            auto [a,b]=window(p.back());
            std::cout<<"child "<<m<<" after "<<j<<" rows "<<p.size()<<" case "<<cls<<" window ["<<a<<","<<b<<")";
            print_row(p.back()); std::cout<<" completions "<<changes<<" last "<<last_change<<" fallback "<<fallback<<std::endl;
        }
        if (j==cap || cls!="M") {
            std::uint32_t hash=2166136261u;
            auto feed=[&](std::uint32_t x){ hash=(hash^x)*16777619u; };
            for (const auto& row:p) {
                feed(std::uint32_t(row.a.size())); feed(std::uint32_t(row.step));
                for (std::size_t i=0;i<row.a.size();++i) feed(row.a[i]);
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
