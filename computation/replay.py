"""Reproduce the finite computations. See README.md for the host requirements."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run Python with assertions enabled")

def run(*cmd):
    return subprocess.check_output(list(map(str,cmd)), cwd=HERE).replace(b"\r\n",b"\n")

def source(name, *args):
    return run(sys.executable,"-B",name,*args)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def build(name,folder):
    bmi = "-O3 -Wall -march=x86-64-v2 -mbmi -mbmi2"
    native = "-O3 -Wall -march=native -Wno-uninitialized -Wno-maybe-uninitialized -fno-exceptions -fno-rtti"
    flags = dict(Boundary="-O2 -Wall -Wextra -pedantic", Check=bmi, Klein=bmi,
                 Wide=native+" -Wl,--stack,67108864 -mprefer-vector-width=128 -mstringop-strategy=libcall",
                 Gram=native+" -Wno-cast-function-type")
    generators = dict(Check="Extend.py",Klein="Klein.py",Wide="Bands.py",Gram="KleinGram.py")
    data = (HERE/"Boundary.cpp").read_bytes() if name=="Boundary" else source(generators[name])
    exe = folder/(name+".exe")
    print(name,"generated C++ SHA256",digest(data),flush=True)
    subprocess.run(["g++","-std=c++20",*flags[name].split(),"-x","c++","-","-o",str(exe)],
                   cwd=HERE,input=data,check=True)
    return exe

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("part",choices=["small","systems","cpu","index","gram","wide"])
    parser.add_argument("--from-prime",type=int,default=251)
    parser.add_argument("--through",type=int,default=863)
    args=parser.parse_args()
    if args.part=="small":
        data=source("SmallOrbits.py")
        if data!=(HERE/"SmallOrbits.txt").read_bytes(): raise SystemExit("orbit table mismatch")
        print("All 30 representatives match.")
        print(source("SmallChecks.py").decode("ascii").strip())
    elif args.part=="systems":
        for file in ("Systems.py","CrossArithmetic.py"):
            print(source(file).decode("ascii").strip())
    elif args.part=="index":
        print(source("CheckGramRuns.py","--through",863).decode("ascii").strip())
    elif args.part=="cpu":
        with tempfile.TemporaryDirectory() as d:
            programs = {}
            commands = json.loads((HERE/"cpu.json").read_text("ascii"))
            if len(commands)!=11: raise SystemExit("CPU manifest has changed")
            for cmd,expected in commands.items():
                name,*params=cmd.split()
                if name not in programs: programs[name]=build(name,Path(d))
                data=run(programs[name],*params)
                print(data.decode("ascii").strip(),flush=True)
                if digest(data.replace(b"\n",b"\r\n"))!=expected:raise SystemExit("Mismatch for "+cmd)
                print("Verified",cmd,flush=True)
    elif args.part=="wide":
        with tempfile.TemporaryDirectory() as d:
            gram=build("Gram",Path(d))
            row=run(gram,863,0,1,0).decode("ascii").strip()
            if row.split()!="863 866 58 15552 0 1 1 0 4 10545243305965255376".split():
                raise SystemExit("Mismatch at rank zero of 863")
            print("Verified",row)
    elif args.part=="gram":
        print(source("CheckGramRuns.py","--through",863).decode("ascii").strip())
        rows=[s.split() for s in (HERE/"GramRuns.txt").read_text("ascii").splitlines()[1:]]
        selected=[r for r in rows if args.from_prime<=int(r[0])<=args.through]
        if not selected: raise SystemExit("No ranks selected")
        with tempfile.TemporaryDirectory() as d:
            gram=build("Gram",Path(d))
            for r in selected:
                output=run(gram,r[0],r[4],r[5],0).decode("ascii").splitlines()
                if len(output)!=1 or output[0].split()!=r:raise SystemExit("Gram mismatch for "+r[0])
                print("Verified",output[0],flush=True)
        print("Recomputed",len(selected),"of",len(rows),"Gram intervals.")

if __name__=="__main__":
    main()
