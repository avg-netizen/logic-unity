import LogicUnity.CrossRepo.JointPinsCardinalExclusions

/-!
# The remaining probes

Only a fact atom, an existential formula or a row with an inner
moving pin can be needed. Boolean operations preserve eventual
agreement. All the other basic probes admit a common measure-one
set of eventual agreement.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

namespace Traces.Width
variable {H : Set Ω}

def Basic : Probe → Prop
  | .inl (.neg _,_) => False
  | .inl (.and _ _,_) => False
  | _ => True

def Deep : Probe → Prop
  | .inl (.fact _ _,_) => True
  | .inl (.ex _,_) => True
  | .inl _ => False
  | .inr (n,L,K) => ¬ Outer n L K

def Residual (M : NormalMeasure Ω) :=
  ∃ P : Probe, Deep P ∧ ∃ H ∈ M.U, Shatters (family Ω P) H

theorem deep (M : NormalMeasure Ω) {P : Probe} (b : Basic P)
    (h : ∃ H ∈ M.U, Shatters (family Ω P) H) : Deep P := by
  rcases P with ⟨φ,L⟩|⟨n,L,K⟩
  · cases φ with
    | lt i j => exact ((order_excluded M L i j).1 h).elim
    | eq i j => exact ((order_excluded M L i j).2 h).elim
    | fact _ _ => trivial
    | neg _ => exact b.elim
    | and _ _ => exact b.elim
    | ex _ => trivial
  exact fun o => outer_excluded M o h

theorem basic_common (h : ¬ Residual M) :
    ∃ H ∈ M.U, ∀ P, Basic P → Uniform M (family Ω P) H := by
  obtain ⟨A,m,q⟩ := countable (M:=M) (fun P : {P // Basic P} => family Ω P.val)
    (fun P w => h ⟨P.val,deep M P.property w,w⟩)
  exact ⟨A,m,fun P v => q ⟨P,v⟩⟩

theorem eventual (h : H ∈ M.U) (u : ∀ P, Basic P → Uniform M (family Ω P) H)
    (P : Probe) (t : Basic P) (x y : ℕ → I) {p : Prop}
    (w : {a | p ↔ truth P (konst M a) x y} ∈ M.U) :
    ∃ b, ∀ a ∈ H, b < a → (p ↔ truth P (konst M a) x y) := by
  obtain ⟨b,v⟩ := u P t _ (approximation P x y)
  obtain ⟨c,⟨m,k⟩,l⟩ := M.above (M.U.inter_mem h w) b
  exact ⟨b,fun a g r => (Iff.trans k (v _ m l)).trans (v _ g r).symm⟩

theorem basic_fm (h : H ∈ M.U) (u : ∀ P, Basic P → Uniform M (family Ω P) H)
    (φ : Fm) (x : ℕ → I) (m : ∀ i, x i ∈ zone M)
    (b : ∀ L, Basic (.inl (φ,L))) :
    ∃ c, ∀ a ∈ H, c < a → (Sat φ x ↔ Sat φ (dropFirst a ∘ x)) := by
  classical
  let B := ((List.range (bd φ)).map x).toFinset
  have v : (B : Set I) ⊆ zone M := by
    intro p l
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp l)
    exact m _
  obtain ⟨L,z,e⟩ := positions x (bd φ)
  let P : Probe := .inl (φ,L)
  have t (a) : Sat φ (dropFirst a ∘ x) ↔ truth P (konst M a) z z := sat_congr φ (e a)
  obtain ⟨c,w⟩ := eventual (p:=Sat φ x) h u P (b _) z z
    (Filter.mem_of_superset (finite_return B v) fun a g =>
      (DiagramOn.formulas g φ x fun i l => List.mem_toFinset.mpr
        (List.mem_map_of_mem (List.mem_range.mpr l))).trans (t a))
  exact ⟨c,fun a p l => (w a p l).trans (t a).symm⟩

end Traces.Width

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.deep
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.basic_common
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Width.basic_fm
