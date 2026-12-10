"""Emit the fixed integer certificate and its kernel replay for the full theorem."""
from pathlib import Path
import json
from prefix_geometry import bits,derive,NAMES


def emit():
    cert=json.loads(Path(__file__).with_name("bit_moments.json").read_text())
    routes=[derive("<"+bits(a)+">","<"+bits(b)+">") for a,b,_ in cert]
    first=next(i for i in range(len(cert)) if {r for r,_ in routes[i]}==set(NAMES))
    order=[first]+[i for i in range(len(cert)) if i!=first]
    print("""import LogicUnity.Lanes.AstraC2.BitPolynomial

namespace LogicUnity.Lanes.AstraC2

open LogicUnity.TrackC

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

private structure RoutedEdge where
  edge : BitEdge
  path : List (Rule × ℕ)

private def word8 (n : ℕ) := [.lmark] ++ binLetters (bits8 n) ++ [.rmark]
private def valid (e : RoutedEdge) : Bool :=
  decide (runDerivation e.path (word8 e.edge.src) = some (word8 e.edge.dst))
""")
    for j,i in enumerate(order):
        a,b,w=cert[i]
        entries=[f"(.{r},{k})" for r,k in routes[i]]
        print(f"private def edge{j} : RoutedEdge := ⟨⟨{a},{b},{w}⟩,[")
        for k in range(0,len(entries),10):
            print("  "+", ".join(entries[k:k+10])+("," if k+10 < len(entries) else "]⟩"))
    print("private def others : List RoutedEdge := [")
    entries=["edge"+str(j) for j in range(1,len(cert))]
    for k in range(0,len(entries),10):
        print("  "+", ".join(entries[k:k+10])+("," if k+10<len(entries) else "]"))
    print("private def data := (edge0 :: others).map RoutedEdge.edge")
    print("private def position : Rule → ℕ")
    for r in NAMES:
        print(f"  | .{r} => {next(k for s,k in routes[first] if s==r)}")
    print("""
private theorem selected_uses (r : Rule) : (r,position r) ∈ edge0.path := by cases r <;> decide
private theorem selected_valid : valid edge0 = true := by decide
private theorem others_valid : others.all valid = true := by decide

private def agrees (m : List Bool) := decide
  (m.count true ≤ 3 → moment data BitEdge.src m = moment data BitEdge.dst m)

private theorem all_moments : (masks 8).all agrees = true := by decide

/-- No real dimension-three interpretation with first entries at least one can
weakly orient the system and strictly orient any one of its eleven rules. -/
theorem dim3_no_strict (I : MatrixInterp 3) (h00 : ∀ a, 1 ≤ I.mat a 0 0) (hw : I.WeaklyOrients) :
    ∀ r, ¬ I.StrictlyOrients r := by
  apply no_strict_of_cubic_moments I hw h00 data
  · intro m hm
    exact of_decide_eq_true (List.all_eq_true.mp all_moments m hm)
  · intro r hs
    have weak (e : RoutedEdge) (he : e ∈ others) :
        (e.edge.weight : ℝ) * bitValue I (bits8 e.edge.dst) ≤
        (e.edge.weight : ℝ) * bitValue I (bits8 e.edge.src) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact I.rewrites_matGE hw (runDerivation_sound _ _ _
        (of_decide_eq_true (List.all_eq_true.mp others_valid e he))) 0 3
    have decrease : bitValue I (bits8 edge0.edge.dst) < bitValue I (bits8 edge0.edge.src) :=
      lt_of_not_ge fun hn => no_strict_of_cert I hw h00 edge0.path _ _
        (of_decide_eq_true selected_valid) position selected_uses hn r hs
    have pos : (0 : ℝ) < edge0.edge.weight := by exact_mod_cast (show 0 < edge0.edge.weight by decide)
    simpa only [data,List.map_cons,List.map_map,Function.comp_def,List.sum_cons] using
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left decrease pos) (List.sum_le_sum weak)

end LogicUnity.Lanes.AstraC2

#print axioms LogicUnity.Lanes.AstraC2.dim3_no_strict
""")


if __name__=="__main__":
    emit()
