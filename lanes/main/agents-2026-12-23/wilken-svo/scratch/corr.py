import subprocess
C=[
("ROADMAP-DETAILS.md",
"Known [as filed]: agreement through φ(1,0,0,0,0) (A-R2294, 2296); for finite arities below SVO only the location of the indices with a given lower bound for μ (A-R2317, 2323); below the Bachmann–Howard ordinal",
"Known: κ and the last point agree at all indices below SVO, and all four functions at all epsilon numbers there (`complete_below_svo`) [Lean, no second reader; N:wilken-svo]. As filed: below the Bachmann–Howard ordinal"),
("ROADMAP-DETAILS.md",
"Not identified: the functions at all indices from φ(1,0,0,0,0) on. The full correspondence",
"Not identified: the functions at all indices from SVO on. The full correspondence"),
("ROADMAP-DETAILS.md",
"Scope, table of gaps and a first theorem (agreement at all indices below SVO, no use in the programme): N:wilken-scope",
"Scope and table of gaps: N:wilken-scope"),
("ROADMAP-DETAILS.md",
"Because no other target is free, decision 4 applies, and its first theorem (all indices below SVO) is tried since 24 December, N:wilken-svo",
"Because no other target was free, decision 4 applied, and its first theorem (all indices below SVO) was proved on 24 December (N:wilken-svo). The next gap, from SVO to the Bachmann–Howard ordinal, is not started and has no user"),
("ROADMAP.md",
"First step done: source, target and operation are named, no use was found (N:wilken-scope) |",
"Source, target and operation are named, no use was found (N:wilken-scope). Agreement at all indices below SVO is proved in Lean, no second reader (N:wilken-svo) |"),
]
if __name__=="__main__":
    for f,a,b in C:
        t=subprocess.run(["git","show","HEAD:"+f],capture_output=True,text=True,check=True).stdout
        print(f,t.count(a),"in new:",t.count(b)); print("OLD:",a); print("NEW:",b); print()
