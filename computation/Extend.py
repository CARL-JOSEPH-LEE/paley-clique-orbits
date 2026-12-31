"""Extend the integer check for small Paley boundary sizes.

Use e.g. python -B Extend.py | g++ -x c++ - -o Check.exe -std=c++20 -O3
and run Check.exe 89 149. Input is checked before template substitution.
"""
from pathlib import Path
import hashlib
import sys

source = Path(__file__).with_name('Boundary.cpp').read_bytes()
if hashlib.sha256(source).hexdigest() != '555cd3f449e6f3918c0afedf394a2055d4a30d75f7a5c2d48b6654b7bbc4770a':
    raise ValueError("Original integer enumeration changed")
program = source.decode('ascii').split('int main() {')[0]
# The largest integer product in Field and Orbits is at most q^3.
for before, after in [
    ('q<=127', 'q<=511'),
    ('freq[64]={}, fixed[64]={}', 'freq[256]={}, fixed[256]={}'),
]:
    if program.count(before) != 1:
        raise ValueError(before)
    program = program.replace(before, after)

program += r"""
// Every resulting graph is in the common neighborhood of four anchors.
// Retain the checked bound at entry and fail closed if it is too small.
int main(int argc, char **argv) {
    require(argc == 3);
    int lo=std::atoi(argv[1]), hi=std::atoi(argv[2]);
    require(lo>=25 && lo<=hi && hi<=511);
    std::cout<<"q xi orbits nodes colors terminal two-anchors-only"<<std::endl;
    for(int q=lo+(1-lo%2);q<=hi;q+=2) {
        int p=3;
        while(q%p) p+=2;
        int r=q;
        while(r%p==0) r/=p;
        if(r>1) continue;
        int max=q*q+8*q+128;
        if(max<=512*32) Check<32>(p,q).run();
        else if(max<=512*48) Check<48>(p,q).run();
        else if(max<=512*64) Check<64>(p,q).run();
        else if(max<=512*96) Check<96>(p,q).run();
        else if(max<=512*128) Check<128>(p,q).run();
        else if(max<=512*256) Check<256>(p,q).run();
        else Check<544>(p,q).run();
    }
}
"""
if __name__ == '__main__':
    sys.stdout.buffer.write(program.encode('ascii'))
