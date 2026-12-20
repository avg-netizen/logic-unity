import LogicUnity.CrossRepo.JointPinsFullLimitStageRequest

/-!
Exact realization and transfer for the combined finite tests.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type} [LinearOrder X] {Y : Type} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}

variable {e d : X ↪o Y}
variable {Z : Type} [LinearOrder Z]
open RnDilatorIteratedCollapse (idEmb compEmb finsetEmb)
namespace Stages
universe u₀ u₁ u₂ u₃
variable {P : Type u₀} {Q : Type u₁} {R : Type u₂} {T : Type u₃}
variable {C : ComposeLaws D} (l : Laver D C)
open RealizeQiUniversality (initial root ops build)
open RealizeQiLeast (initial_gamma)
variable {α : Type u₀} [LinearOrder α] [WellFoundedLT α] {B : EmbeddingAlgebra.{u₀,u₁} α}
variable (L : Leveled)
local notation "j₀" => root L
local notation "D₀" => initial L
open RealizeQiComparison (numeral index_numeral)
local notation "codeIndex" => RealizeQiComparison.index

variable {U V : Finset X}
open RealizeRestriction (record level solution output sufficient)
variable {E : EmbeddingAlgebra.{u,w} A} {J : ComposeLaws E} {gen₁ : E.A}
variable (v : Full.Pattern H A E gen₁) (laws₀ : Laver E J) {w₁ w₂ : Word X}
variable {input : A} {S : Finset ℕ}
variable {T : Set (IterUlt M)} {κ : Cardinal.{u}}
variable {p₀ : Finset ℕ → A} (u : Samples H A p₀)
abbrev Goal (X : Type) := Finset X × Request X × Bool

def validAt (L : Leveled) (q : Goal X) :=
  decide (q.2.1.scope ⊆ q.1) && (Request.test L q.1 q.2.1 == q.2.2)

def accepts (L : Leveled) (d : List (Goal X)) := d.all (validAt L)

def satisfies (H : Set (IterUlt M)) (J : ComposeLaws E) (g : E.A)
    (p₀ : Finset ℕ → A) (q : Goal X) : Prop :=
  q.2.1.scope ⊆ q.1 ∧ (q.2.1.meaning H J g p₀ q.1 ↔ q.2.2 = true)

include v laws₀ u in
theorem validAt_iff (q : Goal X) : validAt L q = true ↔ satisfies H J gen₁ p₀ q := by
  rw [validAt,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,satisfies]
  exact and_congr_right fun m => Request.signed L v laws₀ u m _

def simultaneous (T : Set (IterUlt M)) (κ : Cardinal.{u}) (D : Set (Goal X)) :=
  ∃ (H A : Set (IterUlt M)) (E : EmbeddingAlgebra.{u,0} A) (J : ComposeLaws E)
    (g : E.A) (p₀ : Finset ℕ → A), T ⊆ H ∧ #A ≤ κ ∧
    Full.Solution H A E J g ∧ Samples H A p₀ ∧ ∀ q ∈ D, satisfies H J g p₀ q

variable (hκ : ℵ₀ ≤ κ) (size : #T ≤ κ) (cap : κ ≤ #Ω)
include hκ size cap

theorem all_at_once (D : Set (Goal X)) :
    simultaneous T κ D ↔ ∀ q ∈ D, validAt L q = true := by
  constructor
  · rintro ⟨H,A,E,J,g,p,_,_,v,u,r⟩ q m
    exact (validAt_iff L v.toPattern v.laver u q).mpr (r _ m)
  intro w
  obtain ⟨H,A,E,J,g,p,t,k,v,u⟩ :=
    (sampled hκ size cap).mp (omega_forces D₀ j₀)
  exact ⟨H,A,E,J,g,p,t,k,v,u,fun q m => (validAt_iff L v.toPattern v.laver u q).mp (w _ m)⟩

theorem finite_test (d : List (Goal X)) :
    accepts L d = true ↔ simultaneous T κ {q | q ∈ d} := by
  rw [all_at_once L hκ size cap,accepts,List.all_eq_true]
  rfl

omit hκ size cap in
theorem absolute {Ω' : Type v} [LinearOrder Ω'] [WellFoundedLT Ω']
    {N : NormalMeasure Ω'} {T' : Set (IterUlt N)} {κ' : Cardinal.{v}}
    (b : ℵ₀ ≤ κ) (f : #T ≤ κ) (a : κ ≤ #Ω)
    (b' : ℵ₀ ≤ κ') (f' : #T' ≤ κ') (a' : κ' ≤ #Ω') (D : Set (Goal X)) :
    simultaneous T κ D ↔ simultaneous T' κ' D := by
  by_cases t : FTotal
  · exact (all_at_once (leveled_of_F t) b f a D).trans
      (all_at_once (leveled_of_F t) b' f' a' D).symm
  constructor <;> rintro ⟨_,_,_,_,_,_,_,_,v,_,_⟩ <;> exact (t v.forces).elim

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.validAt_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.all_at_once
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.finite_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.absolute
