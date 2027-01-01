"""Run the release checks after 'lake exe cache get'. Python 3.10+."""
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT=Path(__file__).resolve().parent
TARGETS={"obstruction","core_iff","large_sets","prescribed","spanning"}
ALLOWED={"propext","Classical.choice","Quot.sound"}

def main():
    os.chdir(ROOT)
    env=os.environ.copy()
    env.setdefault("LEAN_NUM_THREADS","1")
    subprocess.run(["lake","build","PrescribedPaths"],env=env,check=True)
    p=subprocess.run(["lake","env","lean","Audit.lean"],env=env,check=True,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    raw=p.stdout.decode("utf8")
    print(raw,end="")
    pairs=re.findall(r"'PrescribedPaths\.(\w+)' depends on axioms: \[([^\]]*)\]",raw)
    if {n for n,_ in pairs}!=TARGETS or len(pairs)!=len(TARGETS):
        raise SystemExit("Unexpected audit coverage. Check the pinned Lean version.")
    for name,axioms in pairs:
        if not set(axioms.split(", ")) <= ALLOWED:
            raise SystemExit("Unexpected axiom for "+name)
    print("PASS. Five declarations and two expanded statements checked.")
    subprocess.run([sys.executable,"examples/groups.py"],check=True)

if __name__=="__main__":
    main()
