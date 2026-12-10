// Select independent columns in descending nominated weight order and invert modulo 2.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstring>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Row = std::vector<uint64_t>;

static void add(uint64_t *a, const uint64_t *b, int width) {
    for (int j=0; j<width; ++j) a[j] ^= b[j];
}
int main() {
    std::ifstream input("system.bin", std::ios::binary);
    int k, r, e;
    auto read = [&](auto *p, size_t n) {
        if (!input.read(reinterpret_cast<char*>(p), n*sizeof(*p))) throw std::runtime_error("system read");
    };
    read(&k,1); read(&r,1); read(&e,1);
    std::vector<int> mask(r), src(e), dst(e), piv;
    read(mask.data(),r); read(src.data(),e); read(dst.data(),e);
    const int offset=(e+63)/64, iw=(r+63)/64, width=offset+iw;
    std::vector<Row> mat(r, Row(width));
    for (int i=0; i<r; ++i) {
        int m = mask[i];
        for (int j=0; j<e; ++j) {
            bool differing = ((src[j]&m)==m) != ((dst[j]&m)==m);
            mat[i][j/64] |= uint64_t(differing)<<(j%64);
        }
        mat[i][offset+i/64] = uint64_t(1)<<(i%64);
    }
    std::vector<Row> tab(256, Row(width));
    std::vector<int> pattern(256);
    for (int j=0; j<e && int(piv.size())<r; j+=8) {
        int base=piv.size(), independent=0;
        auto panel = [&](int i) {return int((mat[i][j/64]>>(j%64)) & 255);};
        // Choose rows spanning the panel on the unprocessed rows.
        int echelon[8]={};
        for (int i=base; i<r && independent<8; ++i) {
            int b=panel(i);
            while (b) {
                int t=std::countr_zero(unsigned(b));
                if (echelon[t]) {b^=echelon[t]; continue;}
                echelon[t]=b;
                std::swap(mat[base+independent], mat[i]);
                ++independent;
                break;
            }
        }
        if (!independent) continue;
        int count=0, positions[8]={};
        for (int bit=0; bit<8 && count<independent; ++bit) {
            int q=count;
            while (q<independent && !(panel(base+q)&(1<<bit))) ++q;
            if (q==independent) continue;
            std::swap(mat[base+q],mat[base+count]);
            for (int i=0; i<independent; ++i)
                if (i!=count && (panel(base+i)&(1<<bit)))
                    add(mat[base+i].data(),mat[base+count].data(),width);
            positions[count++]=bit;
            piv.push_back(j+bit);
        }
        if (count!=independent) throw std::runtime_error("panel rank");
        for (int b=1; b<(1<<count); ++b) {
            int bit=std::countr_zero(unsigned(b));
            auto &prev=tab[b^(1<<bit)], &v=mat[base+bit], &out=tab[b];
            for (int h=0; h<width; ++h) out[h]=prev[h]^v[h];
        }
        for (int b=0; b<256; ++b) {
            int s=0;
            for (int h=0; h<count; ++h) s |= ((b>>positions[h])&1)<<h;
            pattern[b]=s;
        }
        for (int i=0; i<r; ++i) if (i<base || i>=base+count) {
            int s=pattern[panel(i)];
            if (s) add(mat[i].data(),tab[s].data(),width);
        }
    }
    std::cout<<"rank "<<piv.size()<<" rows "<<r<<" edges "<<e<<std::endl;
    if (int(piv.size())!=r) return 2;
    // Check the selected columns of the reduced matrix are exactly the identity.
    for (int i=0; i<r; ++i) for (int h=0; h<r; ++h) {
        int j=piv[h];
        if (((mat[i][j/64]>>(j%64))&1) != (i==h)) throw std::runtime_error("RREF");
    }
    std::ofstream out("inverse.bin",std::ios::binary);
    out.write(reinterpret_cast<char*>(piv.data()),r*sizeof(int));
    for (auto &row : mat) out.write(reinterpret_cast<char*>(row.data()+offset),iw*8);
    if (!out) throw std::runtime_error("inverse write");
    std::cout<<"last pivot "<<piv.back()<<std::endl;
}
