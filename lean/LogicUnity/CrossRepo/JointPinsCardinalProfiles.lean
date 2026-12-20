import LogicUnity.CrossRepo.JointPinsCardinalRamsey

/-!
# Unary sections of the native formulas and rows

A fixed list of positions receives the varying point. Every other
argument is a parameter. A trace cut out by parameters in the measured
iterate and tested at constant points is finitely approximated by the
same section with parameters on the ground order.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

namespace Traces

abbrev Probe := (Fm × List ℕ) ⊕ (ℕ × List ℕ × List ℕ)

def plug {X : Type u} (L : List ℕ) (a : X) (x : ℕ → X) (i : ℕ) :=
  if i ∈ L then a else x i

def truth {X : Type u} [LinearOrder X] [WellFoundedLT X] :
    Probe → X → (ℕ → X) → (ℕ → X) → Prop
  | .inl (φ,L), a, x, _ => Sat φ (plug L a x)
  | .inr (n,L,K), a, x, y => E n (plug L a x) (plug K a y)

def family (Ω : Type u) [LinearOrder Ω] [WellFoundedLT Ω] (P : Probe) : Set (Set Ω) :=
  {S | ∃ x y : ℕ → Ω, S = {a | truth P a x y}}

def Independent (M : NormalMeasure Ω) :=
  ∃ (P : Probe) (H : Set Ω), H ∈ M.U ∧ Shatters (family Ω P) H

theorem plug_val (L : List ℕ) (a : Ω) (x : ℕ → I) {t : ℕ → Ω}
    (h : val (konst M a) t = a) :
    FactLogic.vals (plug L (konst M a) x) t = plug L a (FactLogic.vals x t) := by
  funext i
  by_cases w : i ∈ L
  · simp only [FactLogic.vals,plug,w,if_true,h]
  simp only [FactLogic.vals,plug,w,if_false]

theorem truth_ae (P : Probe) (a : Ω) (x y : ℕ → I) :
    AE M {t | truth P (konst M a) x y ↔ truth P a (FactLogic.vals x t) (FactLogic.vals y t)} := by
  rcases P with ⟨φ,L⟩|⟨n,L,K⟩
  · refine ((ae_fm φ (plug L (konst M a) x)).inter (val_konst a)).mono ?_
    rintro t ⟨u,v⟩
    change Sat φ _ ↔ Sat φ (FactLogic.vals _ t) at u
    rw [plug_val _ _ _ v] at u
    exact u
  refine ((ae_row n (plug L (konst M a) x) (plug K (konst M a) y)).inter (val_konst a)).mono ?_
  rintro t ⟨u,v⟩
  change E n _ _ ↔ E n (FactLogic.vals _ t) (FactLogic.vals _ t) at u
  rw [plug_val _ _ _ v,plug_val _ _ _ v] at u
  exact u

theorem approximation (P : Probe) (x y : ℕ → I) :
    Approximates (family Ω P) {a | truth P (konst M a) x y} := by
  intro L
  obtain ⟨t,w⟩ := (AE.list (M:=M) L (fun a =>
    {t | truth P (konst M a) x y ↔ truth P a (FactLogic.vals x t) (FactLogic.vals y t)})
    (fun _ _ => truth_ae _ _ _ _)).nonempty
  exact ⟨_,⟨FactLogic.vals x t,FactLogic.vals y t,rfl⟩,fun a m => (w a m).symm⟩

theorem common (h : ¬ Independent M) : ∃ H ∈ M.U, ∀ P, Uniform M (family Ω P) H :=
  countable (family Ω) fun P w => h ⟨P,w⟩

theorem curve {H : Set Ω} (h : H ∈ M.U) (u : ∀ P, Uniform M (family Ω P) H)
    (P : Probe) (x y : ℕ → I) {p : Prop}
    (w : {a | p ↔ truth P (konst M a) x y} ∈ M.U) :
    ∃ b, ∀ a ∈ H, b < a → (p ↔ truth P (konst M a) x y) := by
  obtain ⟨b,v⟩ := u P _ (approximation P x y)
  obtain ⟨c,⟨m,k⟩,l⟩ := M.above (M.U.inter_mem h w) b
  exact ⟨b,fun a g r => (Iff.trans k (v _ m l)).trans (v _ g r).symm⟩

end Traces

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.truth_ae
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.approximation
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.common
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.curve
