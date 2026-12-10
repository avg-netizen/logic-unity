"""Emit the mixed-prefix rank certificate."""
from mixed_rank import mixed_path
from prefix_geometry import NAMES,bits

prefixes=['<','<f','<tf']
pairs=[(9,94),(15,183),(7,60)]


def leanword(w):
    names={'<':'lmark','>':'rmark','2':'d2'}
    return '['+', '.join('.'+names.get(a,a) for a in w)+']'


def emit():
    print("import LogicUnity.TrackC.ProofsReal\n\nnamespace LogicUnity.Lanes.AstraC2\n\nopen LogicUnity.TrackC\n")
    print("set_option maxRecDepth 100000\nset_option maxHeartbeats 2000000\n")
    print("def rankPrefix : Fin 3 → List Sym := !["+','.join(map(leanword,prefixes))+"]")
    for i,name in [(0,'X'),(1,'Y')]:
        print(f"def rank{name} : Fin 3 → List Sym := !["+','.join(leanword(bits(ab[i])+'>') for ab in pairs)+"]")
    print("def rankWord (i : Fin 3) (s : List Sym) := (rankPrefix i ++ [.d2]) ++ s\n")
    for j,(a,b) in enumerate(pairs):
        for i,p in enumerate(prefixes):
            flip=i!=j
            x,y=[p+'2'+bits(s)+'>' for s in (a,b)]
            if flip: x,y=y,x
            path=mixed_path(x,y)
            name=f"rankPath{i}{j}"
            entries=[f"(.{r},{at})" for r,at in path]
            print(f"private def {name} : List (Rule × ℕ) := [")
            for z in range(0,len(entries),10):
                print("  "+", ".join(entries[z:z+10])+(',' if z+10<len(entries) else ']'))
            left,right=("Y","X") if flip else ("X","Y")
            print(f"private theorem run{i}{j} : runDerivation {name} (rankWord {i} (rank{left} {j})) = "
                  f"some (rankWord {i} (rank{right} {j})) := by decide")
            print(f"private def pos{i}{j} : Rule → ℕ")
            for r in NAMES: print(f"  | .{r} => {next(at for s,at in path if s==r)}")
            print(f"private theorem mem{i}{j} (r : Rule) : (r,pos{i}{j} r) ∈ {name} := by cases r <;> decide\n")
    print("""theorem rank_path_signs (I : MatrixInterp 3) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r} (hs : I.StrictlyOrients r) (i j : Fin 3) :
    let g := I.eval (rankWord i (rankX j)) 0 3 - I.eval (rankWord i (rankY j)) 0 3
    if i = j then 0 < g else g < 0 := by
  have step {s e} (p : List (Rule × ℕ)) (h : runDerivation p s = some e)
      (pos : Rule → ℕ) (hm : ∀ r, (r,pos r) ∈ p) : I.eval e 0 3 < I.eval s 0 3 :=
    lt_of_not_ge fun hn => no_strict_of_cert I hw h00 p s e h pos hm hn r hs
  fin_cases i <;> fin_cases j""")
    for i in range(3):
        for j in range(3):
            order="sub_pos" if i==j else "sub_neg"
            print(f"  · exact {order}.mpr (step _ run{i}{j} _ mem{i}{j})")
    print("\nend LogicUnity.Lanes.AstraC2\n\n#print axioms LogicUnity.Lanes.AstraC2.rank_path_signs")


if __name__=="__main__":
    emit()
