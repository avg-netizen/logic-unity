import subprocess
C=[
("ROADMAP-DETAILS.md",
"*Target:* A translation between the native rows and Wilken's arithmetic. Known: agreement through φ(1,0,0,0,0) and for finite arities below SVO under stated hypotheses (A-R2294–2296, 2317, 2323); μ at all epsilon indices is not identified. Its first consumer, HEIGHT, is done without it",
"*Target:* For the two rows ≤₁, ≤₂ of pure R₂ (not the rows of E and I): the first point κ, the points ν, their number μ and the last point of each ≤₁-component, computed from Wilken's notations (*Pure Σ₂-elementarity beyond the core*, 2021, in a repaired version). Known [as filed]: agreement through φ(1,0,0,0,0) (A-R2294, 2296); for finite arities below SVO only the location of the indices with a given lower bound for μ (A-R2317, 2323); below the Bachmann–Howard ordinal agreement reduces to exact walls at limit epsilon numbers (A-R2131) and holds at all successor epsilon numbers (A-R1880). Not identified: the functions at all indices from φ(1,0,0,0,0) on. The full correspondence is a published theorem (Carlson and Wilken 2012; Wilken 2021, Theorem 4.2) [source, proofs not checked]. Its first consumer, HEIGHT, is done without it, and no other was found. Scope, table of gaps and a first theorem (agreement at all indices below SVO, no use in the programme): N:wilken-scope"),
("ROADMAP-DETAILS.md",
"when nothing else is left to formalize. The first step is to name source, target and the operation to be transported",
"when nothing else is left to formalize. The first step, to name source, target and operation, is done (N:wilken-scope); it recommends to wait for a target that needs values of κ or μ"),
("ROADMAP.md",
"| lowest priority (decision 4). First step: name source, target and the operation to be transported |",
"| lowest priority (decision 4). First step done: source, target and operation are named, no use was found (N:wilken-scope) |"),
]
if __name__=="__main__":
    for f,a,b in C:
        t=subprocess.run(["git","show","HEAD:"+f],capture_output=True,text=True,check=True).stdout
        print(f,t.count(a),"in new:",t.count(b)); print("OLD:",a); print("NEW:",b); print()
