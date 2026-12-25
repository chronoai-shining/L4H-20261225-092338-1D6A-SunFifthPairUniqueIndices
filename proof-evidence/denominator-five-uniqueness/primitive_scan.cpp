#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>

using Word = std::uint64_t;

struct Pools {
    std::vector<Word> left;
    std::vector<Word> support;
    std::vector<Word> multiple;
};

Word fourth(Word x) { return x*x*x*x; }

void insert(std::vector<Word>& support, std::vector<Word>& multiple, Word value) {
    auto block=value/64;
    auto bit=Word{1}<<(value%64);
    multiple[block]|=support[block]&bit;
    support[block]|=bit;
}

Word shift(const std::vector<Word>& mask, std::size_t i, unsigned offset) {
    Word word=mask[i]<<offset;
    if (offset && i) word |= mask[i-1]>>(64-offset);
    return word;
}

int main() {
    constexpr std::size_t limit=100000000;
    constexpr Word primitive_mask=0xfffefffefffefffeULL;
    constexpr std::size_t block_count=limit/64+1;
    std::vector<Word> ls(block_count),lm(block_count),rs(block_count),rm(block_count);
    for (Word a=0; fourth(a)<=limit; ++a)
        for (Word b=0; fourth(a)+b*b<=limit; ++b)
            insert(ls,lm,fourth(a)+b*b);
    for (Word c=0; fourth(c)<=5*limit; ++c)
        for (Word d=0; fourth(c)+d*d<=5*limit; ++d)
            if ((fourth(c)+d*d)%5==0) insert(rs,rm,(fourth(c)+d*d)/5);

    std::vector<Word> once(block_count),twice(block_count);
    std::vector<std::size_t> unresolved;
    for (std::size_t i=0; i<block_count; ++i) {
        unresolved.push_back(i);
        twice[i]=~primitive_mask;
    }
    twice[0]|=Word{1}<<8;
    twice.back()=~Word{0};
    auto seed=[&](int n) {
        unsigned total=0;
        for (int a=0; a<=n; ++a)
            total+=(((ls[0]>>a)&1)+((lm[0]>>a)&1))*
                   (((rs[0]>>(n-a))&1)+((rm[0]>>(n-a))&1));
        return total;
    };
    if (seed(0)!=1 || seed(8)!=1) throw std::runtime_error("seed check failed");

    std::size_t updates=0, terms=0;
    for (std::size_t i=0; i<block_count && !unresolved.empty(); ++i) {
        for (Word bits=ls[i]; bits && !unresolved.empty(); bits&=bits-1) {
            unsigned offset=__builtin_ctzll(bits);
            bool duplicate=(lm[i]>>offset)&1;
            ++terms;
            std::size_t keep=0;
            for (auto block:unresolved) {
                if (block>=i) {
                    ++updates;
                    Word add=shift(rs,block-i,offset);
                    Word doubled=duplicate ? add : shift(rm,block-i,offset);
                    twice[block] |= (once[block]&add)|doubled;
                    once[block] |= add;
                }
                if (twice[block]!=~Word{0}) unresolved[keep++]=block;
            }
            unresolved.resize(keep);
        }
    }
    std::cout<<"coverage through "<<limit<<" terms "<<terms<<" block updates "<<updates
             <<" unresolved blocks "<<unresolved.size()<<std::endl;
    if (!unresolved.empty()) {
        for (auto block:unresolved)
            for (Word bits=~twice[block]; bits; bits&=bits-1)
                std::cout<<"unresolved "<<64*block+__builtin_ctzll(bits)<<'\n';
        return 1;
    }
    std::cout<<"Unique indices: 0";
    for (Word n=8; n<=limit; n*=16) std::cout<<' '<<n;
    std::cout<<std::endl;
}
