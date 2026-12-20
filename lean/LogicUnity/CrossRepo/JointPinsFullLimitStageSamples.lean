import LogicUnity.CrossRepo.JointPinsFullLimitStageObserve
import LogicUnity.CrossRepo.RealizeFullSupport

/-!
One faithful model testing every finite old support.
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
def Samples (H A : Set (IterUlt M)) (p : Finset ℕ → A) :=
  ∀ S, (p S).val ∈ H ∧ slots (p S).val = S

theorem sampled (l : ℵ₀ ≤ κ) (size : #T ≤ κ) (cap : κ ≤ #Ω) :
    FTotal ↔ ∃ (H A : Set (IterUlt M)) (E : EmbeddingAlgebra.{u,0} A)
      (J : ComposeLaws E) (g : E.A) (p : Finset ℕ → A),
      T ⊆ H ∧ #A ≤ κ ∧ Full.Solution H A E J g ∧ Samples H A p := by
  constructor
  · intro h
    choose a ha using RealizePair.every_slots M
    have k : #(Set.range a) ≤ κ := (le_aleph0_iff_set_countable.mpr (Set.countable_range a)).trans l
    have kt := (mk_union_le T (Set.range a)).trans (add_le_of_le l size k)
    obtain ⟨H,A,E,J,g,sub,sz,v⟩ := (Full.strength l kt cap).mp h
    have incl (i) : a i ∈ H := sub (Or.inr ⟨i,rfl⟩)
    exact ⟨H,A,E,J,g,fun i => ⟨a i,v.subset (incl i)⟩,fun _ e => sub (Or.inl e),sz,v,
      fun i => ⟨incl i,ha i⟩⟩
  rintro ⟨_,_,_,_,_,_,_,_,v,_⟩
  exact v.forces

theorem sampled_countable (size : T.Countable) :
    FTotal ↔ ∃ (H A : Set (IterUlt M)) (E : EmbeddingAlgebra.{u,0} A)
      (J : ComposeLaws E) (g : E.A) (p : Finset ℕ → A),
      T ⊆ H ∧ A.Countable ∧ Full.Solution H A E J g ∧ Samples H A p := by
  haveI := infinite_base M
  simpa only [le_aleph0_iff_set_countable] using
    (sampled le_rfl (le_aleph0_iff_set_countable.mpr size) (aleph0_le_mk Ω))

end Stages

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.sampled
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.sampled_countable
