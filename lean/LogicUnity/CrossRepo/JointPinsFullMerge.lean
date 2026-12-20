import LogicUnity.CrossRepo.JointPinsFullStrength
import LogicUnity.CrossRepo.RealizeRestrictionRange

/-!
Resolving partial slot maps by a pair of total finite shifts.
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
local notation "s₀" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)

open RealizeRestriction (TotalMap peel eventual_id skip Record rename)
variable {B : EmbeddingAlgebra.{u,w} A} {C : ComposeLaws B} {z : B.A}
variable {x y : A} {b c : B.A} {F : Finset ℕ} {σ : ℕ → ℕ}
variable (v : Pattern H A B z)
local notation "orb" => kappa B z
/-- Interpolate by two shifts that coincide on the common coordinates. -/
def stretch (F : Finset ℕ) (p q : ℕ → ℕ) (j : ℕ) :=
  j + ((F.filter (fun i => p i ≤ j)).sup q + 1)

theorem stretch_total (F : Finset ℕ) (p q : ℕ → ℕ) : TotalMap (stretch F p q) := by
  constructor
  · intro i j h
    apply Nat.add_lt_add_of_lt_of_le h
    apply Nat.succ_le_succ
    exact Finset.sup_mono (Finset.monotone_filter_right F (fun _ _ a => a.trans h.le))
  refine ⟨F.sup q + 1,Nat.succ_pos _,F.sup p,fun i h => ?_⟩
  rw [stretch,Finset.filter_eq_self.mpr (fun j u => (Finset.le_sup (f:=p) u).trans h)]

theorem stretch_at (u : i ∈ F) (d : StrictMonoOn p (F : Set ℕ))
    (e : StrictMonoOn q (F : Set ℕ)) :
    stretch F p q (p i) = p i + (q i + 1) := by
  unfold stretch
  congr 2
  refine le_antisymm (Finset.sup_le fun j m => ?_) (Finset.le_sup
    (Finset.mem_filter.mpr ⟨u,le_rfl⟩))
  obtain ⟨t,h⟩ := Finset.mem_filter.mp m
  exact e.monotoneOn t u ((d.le_iff_le t u).mp h)

theorem merge (F : Finset ℕ) (d : StrictMonoOn σ (F : Set ℕ)) :
    ∃ p q, TotalMap p ∧ TotalMap q ∧ ∀ i ∈ F, p (σ i) = q i := by
  refine ⟨_,_,stretch_total F σ id,stretch_total F id σ,fun i u => ?_⟩
  have h := strictMono_id.strictMonoOn (s:=(F : Set ℕ))
  rw [stretch_at u d h,←id_eq i,stretch_at u h d]
  simp only [id_eq]
  omega

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.stretch_total
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.stretch_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.merge
