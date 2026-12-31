"""Exact prime Paley search with direction ordering, word blocks and Klein reduction.

The graph and reduction are inherited from Klein.py. Each invocation handles one
prime and (optionally) one half-open interval of anchor orbits. Use Python -B.
"""
import hashlib
from pathlib import Path
import sys

here = Path(__file__).parent
if hashlib.sha256((here/"Klein.py").read_bytes()).hexdigest() != "6815d0a94485973c204edbfda29cd80a02824bf82fe8dfede51f8a39dabba4bd":
    raise ValueError("Klein source changed")
from Klein import variant as src

if hashlib.sha256(src.encode("ascii")).hexdigest() != "507829d1b289d309acde9e8636ddff02b08b13bb5fb6ac36d3b405e8be7b461d":
    raise ValueError("Original C++ on stdin changed")


def change(old, new):
    global src
    if src.count(old) != 1:
        raise ValueError(old)
    src = src.replace(old, new)


# In the prime case, g^(2i)/g has exponent 2i-1. Group its elements by
# the coefficient on g. Differences in the same group are nonsquares.
# The grouping is used for ordering only. All actual adjacencies are checked.
change("vector<int> minus;", "vector<int> minus, order;")
change("require(xi<=2*n && table[0]==1 && table[n]==p-1);", r"""
        require(xi<=2*n && table[0]==1 && table[n]==p-1 && p==q);
        order.reserve(n-1);
        for(int i=1;i<n;++i) if(inverse[table[2*i]]==2*i) order.push_back(i);
        require(int(order.size())==n-1);
#ifndef NATURAL_ORDER
        std::stable_sort(order.begin(),order.end(),
            [&](int i,int j) { return table[2*i-1]/q < table[2*j-1]/q; });
#endif
""")
change("for(int y=1;y<f.n;++y)", "for(int y:f.order)")

change("word charts=0;", "word charts=0; vector<int> scratch;")
change("++charts;", "++charts; scratch.resize(n);")

# An induced row contains a diagonal bit too. Recursion always removes
# a selected vertex before intersecting its neighbourhood. The extra bit
# removes that vertex immediately from its own independent set candidates.
change("auto& row=edges[k++];", "auto& row=edges[k]; row.add(k); ++k;")
a = src.index("        Bits<B> r=all;")
b = src.index("        for(int i=r.first();", a)
src = src[:a] + r"""
        static_assert(B%8==0);
        Bits<B> r=all;
        int pending=0;
        for(auto z:r.v) pending+=std::popcount(z);
        if(pending<need) return;
        for(int c=1;c<need;++c) {
            int* picks=scratch.data(); int taken=0;
            for(int j=0;j<B;j+=8) {
                __m512i live=_mm512_loadu_si512(r.v.data()+j);
                for(int s=0;s<taken;++s)
                    live=_mm512_andnot_si512(_mm512_loadu_si512(edges[picks[s]].v.data()+j),live);
                for(;;) {
                    unsigned mask=_mm512_test_epi64_mask(live,live);
                    if(!mask) break;
                    word low=static_cast<word>(_mm_cvtsi128_si64(_mm512_castsi512_si128(
                        _mm512_maskz_compress_epi64(static_cast<__mmask8>(mask),live))));
                    int ix=64*(j+std::countr_zero(mask))+std::countr_zero(low);
                    picks[taken++]=ix;
                    r.erase(ix);
                    live=_mm512_andnot_si512(_mm512_loadu_si512(edges[ix].v.data()+j),live);
                }
            }
            pending-=taken;
            if(pending+c<need) return;
        }
""" + src[b:]
a = src.index("        if(n<=64*4)")
b = src.index("        return pack<W>", a)
src = src[:a] + "".join(
    "        if(n<=64*%d) return pack<%d>(mask,n);\n" % (k,k)
    for k in (8,16,24,32,40,48,56,64,80,96,128)
) + src[b:]
src = src[:src.index("int main(")] + r"""
int main(int argc,char** argv) {
    require(argc==2 || argc==4);
    int p=std::atoi(argv[1]);
    require(p>=29 && p<=317 && (p&1));
    Check<208> solver(p,p);
    if(argc==4) {
        solver.firstOrbit=std::atoi(argv[2]); solver.endOrbit=std::atoi(argv[3]);
        require(0<=solver.firstOrbit && solver.firstOrbit<solver.endOrbit);
    }
    std::cout<<"p xi orbits charts nodes colors terminal two-anchors-only"<<std::endl;
    solver.run();
}
"""

if __name__ == "__main__":
    sys.stdout.buffer.write(src.encode("ascii"))
