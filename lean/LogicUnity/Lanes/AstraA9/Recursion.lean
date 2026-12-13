import LogicUnity.Lanes.AstraA9.Residual

/-! Same-clause calls with strictly longer ranked histories, already
under the second bare pattern. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves RawRelativeClosure RawUnderExact
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare)
open LogicUnity.Lanes.AstraA (Named.bo)
variable {P Q H U V : Pat} {r : R} {x y z i j k h n : ℕ}
open RawOrderedCopy RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption (pt rt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved (Branch limit_branch)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open Two (Assignment image placed)
open LogicUnity.Lanes.AstraA8 (node_run)
namespace Examples

theorem ranked_two : Ranked (Floor.bare 2) :=
  (ranked_iff_child (Two.bare_under 2).2.1 (by decide) (Two.bare_call 0).2).mpr Two.one_cap

def walk (X : Pat) : ℕ → Option Pat
  | 0 => some X
  | j+1 => (walk X j).bind (fun Y => rawStep Y 0)

theorem walked (e : walk P n=some U) : Under P U := by
  induction n generalizing U with
  | zero => obtain rfl := Option.some.inj e; exact .self
  | succ n ih =>
    rw [walk] at e
    cases d : walk P n with
    | none => simp [d] at e
    | some V =>
      rw [d] at e
      exact .step (ih d) ⟨0,e⟩

def A := install (Floor.bare 1) 5 base++[w5 5 6 7 8,w6 5 6 7 8 9,w5 5 6 7 10]
def B := A++[w4 5 6 11]
def C := B++[w5 5 6 11 12]
def D := C++[w6 5 6 11 12 13]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem reached : Under (Floor.bare 2) D := by
  have e : walk (Floor.bare 2) 13=some (D++[w5 5 6 11 14]) := by decide +kernel
  exact .pre (walked e) (List.prefix_append ..) ⟨D.drop 2,by decide +kernel⟩

/-- The child contains the new occurrence. For the pair, count both
steps through the cap. -/
def Returns (P : Pat) (r : R) (Q : Pat) (s : R) (k : ℕ) : Prop :=
  Book P ∧ Book Q ∧ P <+: Q ∧ P.length<Q.length ∧ Ranked P ∧ Ranked Q ∧
  Under Floor.F (P++[r]) ∧ Under Floor.F (Q++[s]) ∧
  Raw.case (P++[r])=.M ∧ Raw.case (Q++[s])=.M ∧ ∃ T, walk (P++[r]) k=some (Q++[s]++T)

theorem returns_of_path {s : R} {T : Pat} (u : Under (Floor.bare 2) (P++[r]))
    (b : base <+: P) (p : P <+: Q) (l : P.length<Q.length)
    (c : Raw.case (P++[r])=.M) (d : Raw.case (Q++[s])=.M)
    (e : walk (P++[r]) k=some (Q++[s]++T)) : Returns P r Q s k := by
  obtain ⟨a,v,t⟩ := Two.bare_under 2
  have x := under_trans a u
  have y := Under.pre (under_trans u (walked e)) (List.prefix_append ..)
    ((b.trans p).trans (List.prefix_append ..))
  have z := under_trans a y
  have r2 := under_ranked v t ranked_two
  exact ⟨(under_floor _ x).strict (List.prefix_append ..) b (by simp),
    (under_floor _ z).strict (List.prefix_append ..) (b.trans p) (by simp),p,l,
    (r2 _ (.pre u (List.prefix_append ..) b)).2.2,
    (r2 _ (.pre y (List.prefix_append ..) (b.trans p))).2.2,x,z,c,d,T,e⟩

set_option maxRecDepth 5000
theorem entry_return :
    Returns A (w4 5 6 11) (A++[pt 6 11]) (w4 6 11 12) 1 := by
  apply returns_of_path (T:=[w5 6 11 12 13,w6 6 11 12 13 14,w5 6 11 12 15]) (.pre reached ((List.prefix_append ..).trans (List.prefix_append ..))
    ⟨B.drop 2,by decide +kernel⟩) ⟨A.drop 2,by decide +kernel⟩ (List.prefix_append ..)
    (by simp) <;> decide +kernel

theorem root_return :
    Returns B (w5 5 6 11 12) (B++[pt 11 12,w4 11 12 13]) (w5 11 12 13 14) 1 := by
  apply returns_of_path (T:=[w6 11 12 13 14 15,w5 11 12 13 16]) (.pre reached (List.prefix_append ..) ⟨C.drop 2,by decide +kernel⟩)
    ⟨B.drop 2,by decide +kernel⟩ (List.prefix_append ..) (by simp) <;> decide +kernel

theorem node_return :
    Returns C (w6 5 6 11 12 13)
      (C++[pt 12 13,w4 12 13 14,w5 12 13 14 15]) (w6 12 13 14 15 16) 1 := by
  apply returns_of_path (T:=[w5 12 13 14 17]) reached ⟨C.drop 2,by decide +kernel⟩ (List.prefix_append ..)
    (by simp) <;> decide +kernel

theorem pair_return :
    Returns (Floor.bare 1++[rt 5]) (w4 2 5 6)
      (Floor.bare 1++[rt 5]++[pt 5 6,w4 5 6 7,w5 5 6 7 8]) (w4 7 8 9) 2 := by
  apply returns_of_path (T:=[]) (show Under (Floor.bare 2) (Floor.bare 2) from .self)
    ⟨[rt 3,w4 2 3 4,rt 5],rfl⟩ (List.prefix_append ..) (by simp) <;> decide +kernel

#print axioms ranked_two
#print axioms walked
#print axioms reached
#print axioms returns_of_path
#print axioms entry_return
#print axioms root_return
#print axioms node_return
#print axioms pair_return
end Examples
end LogicUnity.Lanes.AstraA9
