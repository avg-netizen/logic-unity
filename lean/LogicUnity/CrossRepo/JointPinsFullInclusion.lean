import LogicUnity.CrossRepo.JointPinsFullRecord

/-!
A single finite record compares the partial functions on the original hull.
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

theorem old_seed (i : ℕ) : (orb i).val ∈ H := (v.seeds i).symm ▸ v.smaller.seeds i

include law

theorem extends_graph (a : check n d = some R) {T : Record} (g : check k e = some T) :
    R.refines T = true ↔
      ∀ x : A, x.val ∈ H → (B.act (eval C z d) x).val ∈ H →
        B.act (eval C z d) x = B.act (eval C z e) x := by
  rw [RealizeRestriction.refines_iff]
  constructor
  · intro w x hx h
    have ok := (v.allowed law a hx).mp h
    apply (v.compare _ _ _ hx).mpr
    intro i m
    obtain ⟨j,u⟩ := Option.ne_none_iff_exists'.mp (ok _ m)
    rw [(checked z law a _ _).mp u,(checked z law g _ _).mp (w _ _ u)]
  intro w i j u
  have t := (checked z law a _ _).mp u
  exact (checked z law g _ _).mpr
    ((w _ (v.old_seed i) (t.symm ▸ v.old_seed j)).symm.trans t)

theorem same_on_hull (L : Leveled) (d e : Code) :
    RealizeRestriction.same (level L d) d (level L e) e = true ↔
      ∀ x : A, x.val ∈ H → B.act (eval C z d) x = B.act (eval C z e) x := by
  rw [RealizeRestriction.same_iff z law (sufficient L d) (sufficient L e)]
  exact ⟨fun h x hx => (v.compare _ _ _ hx).mpr (fun i _ => h i),
    fun h i => h _ (v.old_seed i)⟩

theorem by_slots (a : check n d = some R) (hx : x.val ∈ H) (xs : List ℕ)
    (q : xs.toFinset = slots x.val) :
    R.allows xs = true ↔ (B.act (eval C z d) x).val ∈ H := by
  rw [RealizeRestriction.allows_iff,q,v.allowed law a hx]

end Pattern

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.old_seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.extends_graph
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.same_on_hull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Pattern.by_slots
