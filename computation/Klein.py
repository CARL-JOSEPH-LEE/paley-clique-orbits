"""Exact finite classification, with an orbit reduction and induced bit graphs."""
from pathlib import Path
import hashlib
import sys

src = Path(__file__).with_name("Extend.py")
if hashlib.sha256(src.read_bytes()).hexdigest() != "2fc70967fcb06ce205b859dc4006bde65eed0a608e5cf1135da54461f3dad6aa":
    raise RuntimeError("Extension source changed")
from Extend import program

# Keep the checked cyclic model, orbit labels, graph and terminal test.
a = program.index("    void search(Set")
b = program.index("    void run() {", a)
c = program.index("            search(all,m-3);", b)
e = program.index("int main(", c)
variant = program[:a].replace("#include <array>", "#include <array>\n#include <immintrin.h>")
variant += r"""
    int firstOrbit=0, endOrbit=1000000;
    word charts=0;

    template<int B>
    void descend(Bits<B> all,int need,const Bits<B>* edges,const int* key) {
        ++nodes;
        if(!need) { classify(); return; }
        Bits<B> r=all;
        for(int c=1;c<need;++c) {
            Bits<B> pool=r;
            int i=pool.first();
            if(i<0) return;
            do {
                ++visits;
                r.erase(i); pool.erase(i);
                pool.remove(edges[i],i/64);
                i=pool.first(i/64);
            } while(i>=0);
        }
        for(int i=r.first();i>=0;i=r.first(i/64)) {
            r.erase(i); all.erase(i);
            chosen.push_back(key[i]);
            descend(all.meet(edges[i]),need-1,edges,key);
            chosen.pop_back();
        }
    }

    // Compress exactly the graph on allowed bits, in increasing order of index.
    template<int B>
    void pack(Set mask,int n) {
        require(0<n && n<=64*B);
        using Row=Bits<B>;
        vector<Row> edges(n);
        vector<int> key(n);
        int block[W], offset[W], shift[W], used=0, at=0;
        for(int i=0;i<W;++i) if(mask.v[i]) {
            block[used]=i; offset[used]=at/64; shift[used]=at%64;
            at+=std::popcount(mask.v[i]);
            ++used;
        }
        require(at==n);
        Set left=mask;
        Row full;
        int k=0;
        for(int j=left.first();j>=0;j=left.first(j/64)) {
            left.erase(j);
            const auto& old=adjacency[j];
            key[k]=vertex[j];
            full.add(k);
            auto& row=edges[k++];
            for(int t=0;t<used;++t) {
                int i=block[t],h=offset[t],s=shift[t];
                word part=_pext_u64(old.v[i],mask.v[i]);
                row.v[h] |= part<<s;
                if(s && h+1<B) row.v[h+1] |= part>>(64-s);
            }
        }
        require(k==n);
        descend(full,m-4,edges.data(),key.data());
    }

    void packed(Set mask) {
        int n=0;
        for(word x:mask.v)n+=std::popcount(x);
        if(n<m-4) return;
        ++charts;
        if(n<=64*4) return pack<4>(mask,n);
        if(n<=64*8) return pack<8>(mask,n);
        if(n<=64*12) return pack<12>(mask,n);
        if(n<=64*16) return pack<16>(mask,n);
        if(n<=64*20) return pack<20>(mask,n);
        if(n<=64*24) return pack<24>(mask,n);
        if(n<=64*28) return pack<28>(mask,n);
        if(n<=64*32) return pack<32>(mask,n);
        if(n<=64*36) return pack<36>(mask,n);
        if(n<=64*40) return pack<40>(mask,n);
        if(n<=64*48) return pack<48>(mask,n);
        if(n<=64*56) return pack<56>(mask,n);
        if(n<=64*64) return pack<64>(mask,n);
        if(n<=64*80) return pack<80>(mask,n);
        return pack<W>(mask,n);
    }

    // At {infinity,0,1,x} the three nontrivial maps of a four-group are
    // x/y, (y-x)/(y-1), and x(y-1)/(y-x). Check the induced orbits.
    void root(Set all) {
        ++nodes;
        Set r=all;
        for(int c=1;c<m-3;++c) {
            Set pool=r;
            int i=pool.first();
            if(i<0) return;
            do {
                ++visits;
                r.erase(i); pool.erase(i);
                pool.remove(adjacency[i],i/64);
                i=pool.first(i/64);
            } while(i>=0);
        }
        if(r.first()<0) return;
        int x=A[3];
        vector<int> ids(f.n,-1);
        for(int i=0;i<int(vertex.size());++i) ids[vertex[i]]=i;
        auto orbit=[&](int i) {
            int y=vertex[i], u=f.ratio(y,x,0);
            std::array<int,4> ans{i,ids[f.sub(x,y)],ids[u],ids[f.sub(x,u)]};
            for(int j:ans) require(j>=0);
            std::sort(ans.begin(),ans.end());
            return ans;
        };
        for(int i=r.first();i>=0;i=r.first(i/64)) {
            auto block=orbit(i);
            for(int j:block) {
                require(orbit(j)==block);
                r.erase(j);
            }
            chosen.push_back(vertex[i]);
            packed(all.meet(adjacency[i]));
            chosen.pop_back();
            for(int j:block) all.erase(j);
        }
    }

"""
variant += program[b:c].replace("for(int h=0;h<int(o.list.size());", "for(int h=firstOrbit;h<endOrbit && h<int(o.list.size());").replace(
    "            adjacency.assign(n,Set{});", "            if(n<m-3) continue;\n            adjacency.assign(n,Set{});"
)
variant += "            root(all);" + program[c+len("            search(all,m-3);"):e].replace(
    '<<nodes<<" "<<visits', '<<charts<<" "<<nodes<<" "<<visits'
)
variant += r"""
int main(int argc,char **argv) {
    require(argc==3 || argc==5);
    int lo=std::atoi(argv[1]), hi=std::atoi(argv[2]);
    require(lo>=25 && lo<=hi && hi<=255);
    std::cout<<"q xi orbits charts nodes colors terminal two-anchors-only"<<std::endl;
    for(int q=lo+(1-lo%2);q<=hi;q+=2) {
        int p=3;
        while(q%p) p+=2;
        int r=q;
        while(r%p==0) r/=p;
        if(r>1) continue;
        Check<144> solver(p,q);
        if(argc==5) {
            solver.firstOrbit=std::atoi(argv[3]); solver.endOrbit=std::atoi(argv[4]);
            require(0<=solver.firstOrbit && solver.firstOrbit<solver.endOrbit);
        }
        solver.run();
    }
}
"""
if __name__ == "__main__":
    sys.stdout.buffer.write(variant.encode("ascii"))
