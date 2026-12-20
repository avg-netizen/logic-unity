import LogicUnity.CrossRepo.JointPinsFullReturn
import LogicUnity.CrossRepo.RealizeRestrictionOutputs

/-!
Finite records read the actual graph of each compiler word on the given hull.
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
include v
open RealizeRestriction (check checked record level read_entry output same_output solution sufficient)
variable (law : Laver B C) {d e : Code} {R : Record} {k : ℕ}
include law
theorem allowed (a : check n d = some R) (hx : x.val ∈ H) :
    (B.act (eval C z d) x).val ∈ H ↔ R.covers (slots x.val) := by
  rw [v.test _ x hx,Record.covers]
  exact forall₂_congr fun i _ => by
    rw [Option.ne_none_iff_exists']
    exact exists_congr fun j => eq_comm.trans (checked z law a i j).symm

omit v in
theorem reads (a : check n d = some R) (c : R.covers F) :
    ∀ i ∈ F, B.act (eval C z d) (orb i) = orb (R.address i) := by
  intro i m
  obtain ⟨j,u⟩ := Option.ne_none_iff_exists'.mp (c i m)
  rw [Record.address,u]
  exact (checked z law a i j).mp u

theorem records (a : check n d = some R) (hx : x.val ∈ H) (hy : y.val ∈ H) :
    B.act (eval C z d) x = y ↔
      R.covers (slots x.val) ∧ rename R.address x.val = y.val := by
  constructor
  · intro e
    have h := (v.allowed law a hx).mp (e.symm ▸ hy)
    exact ⟨h,(v.forced C hx (reads law a h)).symm.trans (congrArg Subtype.val e)⟩
  rintro ⟨h,t⟩
  exact Subtype.ext ((v.forced C hx (reads law a h)).trans t)

theorem recorded_support (a : check n d = some R) (hx : x.val ∈ H)
    (c : R.covers (slots x.val)) :
    slots (B.act (eval C z d) x).val = (slots x.val).image R.address :=
  v.image_support C hx (reads law a c)

theorem outputs (L : Leveled) (d e : Code) (hx : x.val ∈ H) :
    B.act (eval C z d) x = B.act (eval C z e) x ↔
      ∀ i ∈ slots x.val, output (level L d) d i = output (level L e) e i := by
  rw [v.compare _ _ x hx]
  exact forall₂_congr fun i _ => (same_output z law (sufficient L d) (sufficient L e) i i).symm

end Pattern

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.allowed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.reads
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.records
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.recorded_support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.outputs
