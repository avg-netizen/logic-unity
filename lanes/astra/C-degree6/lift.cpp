// Dixon lifting in base two for the correction B x = -A q.
// At each step the parity table multiplies by B^{-1} mod 2. All carries are checked.
#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <cstring>
#include <string>
#include <stdexcept>
#include <vector>

template<class T> void read(std::ifstream &in, T *p, size_t n) {
    if (!in.read(reinterpret_cast<char*>(p),n*sizeof(T))) throw std::runtime_error("read");
}
template<class T> void upper_zeta(std::vector<T> &a) {
    int n=a.size();
    for (int step=1; step<n; step*=2)
        for (int j=0; j<n; j+=2*step)
            for (int h=0; h<step; ++h) a[j+h] += a[j+step+h];
}
int main(int argc, char **argv) {
    if (argc<2 || argc>3) return 1;
    const std::string mode=argc==3 ? argv[2] : "initial";
    bool transpose=mode=="probe", direct=mode.starts_with("short_");
    if (mode!="initial" && !transpose && !direct) return 1;
    const int maxbits=std::stoi(argv[1]);
    if (maxbits<=0 || maxbits%1024) return 1;
    std::ifstream in("system.bin",std::ios::binary), inv("inverse.bin",std::ios::binary);
    int k,r,e; read(in,&k,1); read(in,&r,1); read(in,&e,1);
    int n=1<<k, words=(r+63)/64;
    std::vector<int> masks(r), src(e), dst(e), piv(r), ps(r), pt(r), rhs(r);
    std::vector<int64_t> q(e), initial(n);
    read(in,masks.data(),r); read(in,src.data(),e); read(in,dst.data(),e); read(in,q.data(),e);
    read(inv,piv.data(),r);
    for (int i=0; i<e; ++i) {
        initial[src[i]]-=q[i]; initial[dst[i]]+=q[i];
    }
    upper_zeta(initial);
    for (int i=0;i<r;++i) {
        if (std::abs(initial[masks[i]])>10000000) throw std::runtime_error("large initial residual");
        rhs[i]=initial[masks[i]]; ps[i]=src[piv[i]]; pt[i]=dst[piv[i]];
    }
    if (transpose) {
        uint32_t state=170413;
        for (int i=0;i<r;++i) {
            state=state*1664525u+1013904223u;
            rhs[i]=int(state>>24)-128;
        }
    }
    std::ifstream incoming;
    if (direct) {
        incoming.open(mode+"_rhs.bin",std::ios::binary);
        std::fill(rhs.begin(),rhs.end(),0);
    }
    constexpr int block=6, width=1<<block;
    int groups=(r+block-1)/block;
    std::vector<uint64_t> table(size_t(groups)*width*words);
    auto entry = [&](int g,int s) {return table.data()+(size_t(g)*width+s)*words;};
    std::vector<uint64_t> packed(words);
    for (int i=0;i<r;++i) {
        read(inv,packed.data(),words);
        if (transpose) {
            std::memcpy(entry(i/block,1<<(i%block)),packed.data(),words*8);
            continue;
        }
        for (int j=0;j<r;++j) {
            if ((packed[j/64]>>(j%64))&1)
                entry(j/block,1<<(j%block))[i/64] |= uint64_t(1)<<(i%64);
        }
    }
    for (int g=0;g<groups;++g) for (int s=1;s<width;++s) {
        if (std::has_single_bit(unsigned(s))) continue;
        auto *a=entry(g,s&(s-1)), *b=entry(g,s&-s), *out=entry(g,s);
        for (int j=0;j<words;++j) out[j]=a[j]^b[j];
    }
    std::ofstream out(transpose ? "probe_digits.bin" : direct ? mode+"_digits.bin" : "digits.bin",std::ios::binary);
    if (!out) throw std::runtime_error("digits");
    std::vector<uint8_t> digit_byte(r);
    std::vector<int> hist(n), padded(groups*block);
    auto start=std::chrono::steady_clock::now();
    std::vector<uint8_t> input_byte(r);
    for (int bit=0;bit<maxbits;++bit) {
        if (direct) {
            if (bit%8==0) read(incoming,input_byte.data(),r);
            for (int i=0;i<r;++i) rhs[i]+=(input_byte[i]>>(bit%8))&1;
        }
        std::copy(rhs.begin(),rhs.end(),padded.begin());
        std::fill(packed.begin(),packed.end(),0);
        for (int g=0;g<groups;++g) {
            int s=0;
            for (int h=0;h<block;++h) s|=(padded[g*block+h]&1)<<h;
            auto *part=entry(g,s);
            for (int j=0;j<words;++j) packed[j]^=part[j];
        }
        std::fill(hist.begin(),hist.end(),0);
        for (int i=0;i<r;++i) {
            int d=(packed[i/64]>>(i%64))&1;
            digit_byte[i] |= d<<(bit%8);
            if (transpose) hist[masks[i]]=d;
            else {hist[ps[i]]+=d; hist[pt[i]]-=d;}
        }
        if (transpose) {
            for (int step=1;step<n;step*=2)
                for (int j=0;j<n;j+=2*step)
                    for (int h=0;h<step;++h) hist[j+step+h]+=hist[j+h];
        } else upper_zeta(hist);
        for (int i=0;i<r;++i) {
            int v=rhs[i]-(transpose ? hist[ps[i]]-hist[pt[i]] : hist[masks[i]]);
            if (v%2) throw std::runtime_error("nonintegral carry");
            rhs[i]=v/2;
        }
        if (bit%8==7) {
            out.write(reinterpret_cast<char*>(digit_byte.data()),r);
            std::fill(digit_byte.begin(),digit_byte.end(),0);
        }
        if (bit%1024==1023) {
            out.flush();
            if (!out) throw std::runtime_error("digits write");
            std::cout<<bit+1<<" bits, seconds "<<std::chrono::duration<double>(
                std::chrono::steady_clock::now()-start).count()<<std::endl;
        }
    }
}
