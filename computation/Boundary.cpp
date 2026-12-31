// Enumerate a prescribed projective Paley clique boundary, C++20.
// The finite checks include only the parameters in main.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using std::vector;
using word = std::uint64_t;
static void require(bool ok) { if (!ok) std::abort(); }

constexpr int infinity = -2, zero = -1;
constexpr int pairs[6][2] = {{1,0},{2,0},{3,0},{1,2},{1,3},{2,3}};

struct Field {
    int p, q, n, d, xi;
    vector<int> minus;
    Field(int p, int q):p(p),q(q),n((q*q-1)/2),d((q+1)/2),minus(n,-1) {
        require(p>=3 && p%2==1 && q<=127);
        for(int i=2;i*i<=p;++i) require(p%i!=0);
        int power=p;
        while(power<q) power*=p;
        require(power==q);
        vector<int> table(2*n), inverse(q*q);
        // xi encodes the coefficients of the relation X^(2e)=xi(X).
        for(xi=1;xi<=2*n;++xi) {
            if(xi%p==0) continue;
            std::fill(inverse.begin(),inverse.end(),-1);
            int t=1, j=0;
            for(;j<2*n && t && inverse[t]<0;++j) {
                table[j]=t;
                inverse[t]=j;
                int carry=t*p/(q*q), rest=t*p%(q*q);
                t=0;
                for(int w=1;w<q*q;w*=p)
                    t+=w*((rest/w%p+carry*(xi/w%p))%p);
            }
            if(j==2*n && t==1) break;
        }
        require(xi<=2*n && table[0]==1 && table[n]==p-1);
        for(int i=1;i<n;++i) {
            int v=table[2*i], a=inverse[v%p ? v-1 : v+p-1];
            require(a>=0);
            if(!(a&1)) minus[i]=a/2;
        }
    }

    // Half-logarithms of nonzero squares are taken modulo n.
    int sub(int x,int y) const { return x>=y ? x-y : x+n-y; }
    int delta(int x,int a) const {
        require(x!=a);
        if(x==infinity || a==infinity) return 0;
        if(a==zero) return x;
        if(x==zero) return (a+n/2)%n;
        int k=minus[sub(x,a)];
        require(k>=0);
        return (a+k)%n;
    }
    int ratio(int y,int a,int b) const {
        return sub(delta(y,a),delta(y,b));
    }
};

struct Orbits {
    const Field& f;
    vector<int> rank;
    vector<vector<int>> list;
    Orbits(const Field& F):f(F),rank(f.n,-1) {
        int all=0, line=0;
        for(int i=1;i<f.n;++i) if(f.minus[i]>=0) {
            ++all;
            if(i%f.d==0) { rank[i]=f.n; ++line; continue; }
            if(rank[i]!=-1) continue;
            vector<int> group{i};
            rank[i]=0;
            for(std::size_t j=0;j<group.size();++j) {
                int x=group[j];
                for(int y:{f.n-x,(f.n/2+f.minus[x])%f.n,x*f.p%f.n}) {
                    require(y>0 && y%f.d!=0 && f.minus[y]>=0);
                    if(rank[y]<0) { rank[y]=0; group.push_back(y); }
                }
            }
            list.push_back(group);
        }
        require(all==(f.q*f.q-5)/4 && line==f.q-2);
        std::stable_sort(list.begin(),list.end(),
            [](const auto& a,const auto& b){return a.size()>b.size();});
        for(int h=0;h<int(list.size());++h) for(int i:list[h]) rank[i]=h;
    }
};

template<int W> struct Bits {
    std::array<word,W> v{};
    void add(int i){ v[i/64] |= word(1)<<(i%64); }
    void erase(int i){ v[i/64] &= ~(word(1)<<(i%64)); }
    int first(int start=0) const {
        for(int i=start;i<W;++i) if(v[i]) return 64*i+std::countr_zero(v[i]);
        return -1;
    }
    Bits meet(const Bits& b) const {
        Bits z;
        for(int i=0;i<W;++i) z.v[i]=v[i]&b.v[i];
        return z;
    }
    void remove(const Bits& b,int start) {
        for(int i=start;i<W;++i) v[i]&=~b.v[i];
    }
};

template<int W> struct Check {
    using Set=Bits<W>;
    Field f;
    Orbits o;
    int A[4]={infinity,zero,0,0};
    int m,limit;
    vector<int> vertex;
    vector<Set> adjacency;
    vector<int> chosen;
    word nodes=0, visits=0, terminal=0, pairOnly=0;
    Check(int p,int q):f(p,q),o(f),m((q+q%4)/2),limit(q%4/2+1) {}

    // Two of the four anchors must be on a proposed subline.
    void classify() {
        ++terminal;
        require(int(chosen.size())==m-3);
        bool byTwo=false;
        for(auto& p:pairs) {
            int a=A[p[0]], b=A[p[1]];
            int freq[64]={}, fixed[64]={};
            for(int y:A) if(y!=a && y!=b) {
                int t=f.ratio(y,a,b)%f.d;
                ++freq[t]; ++fixed[t];
            }
            for(int y:chosen) ++freq[f.ratio(y,a,b)%f.d];
            for(int i=0;i<f.d;++i) if(freq[i]+2+limit>=m+1) {
                if(fixed[i]) return;
                byTwo=true;
            }
        }
        if(byTwo) { ++pairOnly; return; }
        std::cerr<<"Unclassified mark set at q="<<f.q<<" xi="<<f.xi<<" x="<<A[3];
        for(int y:chosen) std::cerr<<" "<<y;
        std::cerr<<std::endl;
        std::exit(1);
    }

    void search(Set all,int need) {
        ++nodes;
        if(!need) { classify(); return; }
        Set r=all;
        for(int c=1;c<need;++c) {
            Set offer=r;
            int i=offer.first();
            if(i<0) return;
            do {
                ++visits;
                r.erase(i); offer.erase(i);
                offer.remove(adjacency[i],i/64);
                i=offer.first(i/64);
            } while(i>=0);
        }
        // Some clique vertex must survive the need-1 independent sets.
        for(int i=r.first();i>=0;i=r.first(i/64)) {
            r.erase(i); all.erase(i);
            chosen.push_back(vertex[i]);
            search(all.meet(adjacency[i]),need-1);
            chosen.pop_back();
        }
    }

    void run() {
        for(int h=0;h<int(o.list.size());++h) {
            int x=A[3]=o.list[h][0];
            vertex.clear();
            vector<std::array<int,6>> codes;
            for(int y=1;y<f.n;++y) {
                if(o.rank[y]<h || o.rank[f.sub(y,x)]<h) continue;
                int u=f.sub(f.minus[y],f.minus[x]);
                if(o.rank[u]<h || o.rank[f.sub(f.sub(y,x),u)]<h) continue;
                vertex.push_back(y);
                std::array<int,6> c;
                for(int t=0;t<6;++t) c[t]=f.ratio(y,A[pairs[t][0]],A[pairs[t][1]]);
                codes.push_back(c);
            }
            int n=int(vertex.size());
            require(n<=64*W);
            adjacency.assign(n,Set{});
            Set all;
            for(int i=0;i<n;++i) {
                all.add(i);
                for(int j=0;j<i;++j) {
                    bool ok=true;
                    for(int k=0;k<6;++k) if(o.rank[f.sub(codes[i][k],codes[j][k])]<h) {
                        ok=false; break;
                    }
                    if(ok) { adjacency[i].add(j); adjacency[j].add(i); }
                }
            }
            search(all,m-3);
        }
        std::cout<<f.q<<" "<<f.xi<<" "<<o.list.size()<<" "<<nodes<<" "<<visits
            <<" "<<terminal<<" "<<pairOnly<<std::endl;
    }
};

int main() {
    std::cout<<"q xi orbits nodes colors terminal two-anchors-only"<<std::endl;
    Check<2>(5,25).run();
    Check<2>(3,27).run();
    Check<6>(7,49).run();
    Check<16>(3,81).run();
    for(int p=29;p<89;p+=2) {
        bool prime=true;
        for(int d=3;d*d<=p;d+=2) if(p%d==0) prime=false;
        if(prime) Check<16>(p,p).run();
    }
}
