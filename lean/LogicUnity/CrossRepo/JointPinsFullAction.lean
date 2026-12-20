import LogicUnity.CrossRepo.JointPinsFullMerge

/-!
Every increasing eventual positive translation is realized literally on the old hull.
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
namespace Pattern

def Extends (H : Set (IterUlt M)) (B : EmbeddingAlgebra A) (z b : B.A) (m : StrictMono p) :=
  (∀ i, B.act b (kappa B z i) = kappa B z (p i)) ∧
  ∀ a : A, a.val ∈ H → (B.act b a).val = shift M p m a.val

include v

theorem skipped (j : ℕ) :
    Extends H B z (uWord B z j) (skipAt_mono j) :=
  ⟨fun i => orbit_shift z j i,v.shifts j⟩

theorem multiply (C : ComposeLaws B) {m : StrictMono p} {l : StrictMono q}
    (t : Extends H B z b m) (u : Extends H B z c l) :
    Extends H B z (C.comp b c) (m.comp l) := by
  constructor
  · intro i
    rw [C.act_comp,u.1,t.1]; rfl
  intro x hx
  have s : (B.act c x).val ∈ H := by
    rw [u.2 x hx]
    exact v.smaller.maps l hx
  rw [C.act_comp,t.2 _ s,u.2 x hx,shift_comp]

theorem all_shifts {i₀ : ℕ} (C : ComposeLaws B) (m : StrictMono p) (h : ∀ i ≥ n, p i = i+(i₀+1)) :
    ∃ b, Extends H B z b m := by
  induction i₀ generalizing p with
  | zero =>
    obtain ⟨j,g,d,t,rfl⟩ := peel m h
    have e := eventual_id d t
    subst g
    exact ⟨_,v.skipped j⟩
  | succ j ih =>
    obtain ⟨i,g,d,t,rfl⟩ := peel m h
    obtain ⟨b,w⟩ := ih d t
    exact ⟨_,v.multiply C (v.skipped i) w⟩

theorem total (C : ComposeLaws B) (m : TotalMap p) :
    ∃ b, Extends H B z b m.1 := by
  rcases m with ⟨d,_|k,h,n,g⟩
  · exact False.elim ((Nat.lt_irrefl 0) h)
  exact v.all_shifts C d g

end Pattern

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.skipped
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.multiply
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.all_shifts
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.total
