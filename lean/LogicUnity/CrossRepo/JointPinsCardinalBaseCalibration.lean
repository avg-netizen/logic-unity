import LogicUnity.CrossRepo.JointPinsCardinalBaseThreshold

/-!
# Collapse of the native support hierarchy to one cofinality

At each finite level the full signed threshold, the single-slot
threshold and the varying native test threshold coincide. No
cardinal arithmetic or extra filter assumption is needed.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Families
namespace Blocks
variable {F H : Set (IterUlt M)} {p q : ℕ → ℕ}

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open ImageMover RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root ops build)
open Full (Pattern Frame Solution NativeOn FaithfulOn Matches)
variable {c : Cardinal.{u}} {i : ℕ}

open Traces.Layer (number)
local notation "δ" => Order.cof (Set.Iio (s 1))

theorem on_below (b : #F < δ) (n : ℕ) : Traces.Layer.On n F := by
  obtain ⟨g,l,d⟩ := Ground.inverse b
  have w : DiagramOn Set.univ (Direct.advance M n) := DiagramOn.reindex (Direct.right n)
  refine ⟨Direct.advance M n ∘ g,d.comp w (fun _ _ => trivial),fun x => ?_⟩
  rw [Function.comp_apply,l]

variable (M)
theorem native_size (n : ℕ) : size M n = δ := by
  refine le_antisymm ((sandwich M n).2.trans (Traces.Layer.bounds M n).2) ?_
  obtain ⟨F,e,r⟩ := (least M n).1
  exact le_of_not_gt fun h => r (on_below (e.trans_lt h) n)

theorem native_number (n : ℕ) : number M n = δ :=
  le_antisymm (Traces.Layer.bounds M n).2 ((native_size M n).symm.trans_le (sandwich M n).2)

theorem native_cost (n : ℕ) : cost M n = δ :=
  le_antisymm ((costs M n).2.trans_eq (native_size M n))
    ((native_size M 0).symm.trans_le (costs M n).1)

theorem criterion (p : ℕ → ℕ) :
    Allowed M c p ↔ StrictMono p ∧ p 0 = 0 ∧ (p = id ∨ c < δ) := by
  constructor
  · rintro ⟨h,z,w⟩
    refine ⟨h,z,or_iff_not_imp_right.mpr fun e => ?_⟩
    funext i
    change p i = i
    induction i with
    | zero => exact z
    | succ i ih =>
      have v : ¬p i + 1 < p (i+1) := fun m => e ((w i m).trans_eq (native_cost M i))
      have t : p i+1 ≤ p (i+1) := h (Nat.lt_succ_self i)
      exact (le_antisymm (le_of_not_gt v) t).trans (congrArg Nat.succ ih)
  rintro ⟨h,z,l⟩
  refine ⟨h,z,fun i g => ?_⟩
  rcases l with rfl|w
  · exact (lt_irrefl _ g).elim
  exact w.trans_eq (native_cost M i).symm

theorem all_frames (b : #H < δ) (v : SeedHull H) :
    ∃ f : (ℕ → ℕ) → H → I,
      (∀ p, StrictMono p → p 0 = 0 → Full.Frame p H (f p)) ∧
      ∀ p q, StrictMono p → p 0 = 0 → StrictMono q → q 0 = 0 → ∀ i,
        (∀ j ≤ i, p j = q j) → ∀ x : H, x.val < s (p i+1) → f p x = f q x := by
  have t (p) (k : StrictMono p) (e : p 0 = 0) : Allowed M (#H) p :=
    (criterion M p).mpr ⟨k,e,Or.inr b⟩
  obtain ⟨f,w,u⟩ := frames v
  exact ⟨f,fun p k e => w p (t _ k e),fun p q j z k l => u p q (t _ j z) (t _ k l)⟩

theorem every_frame (l : ℵ₀ ≤ c) (p : ℕ → ℕ) :
    Universal M p c ↔ StrictMono p ∧ p 0 = 0 ∧ (p = id ∨ c < δ) :=
  (universal M p l).trans (criterion M p)

theorem many_native (l : ℵ₀ ≤ c) (b : #F ≤ c) (h : c < δ) :
    FTotal ↔ FaithfulOn ∅ F c :=
  faithful l b (h.trans_eq (native_cost M 1).symm)

theorem full_support (l : ℵ₀ ≤ c) :
    (∀ F : Set I, #F ≤ c → FaithfulOn ∅ F c) ↔ FTotal ∧ c < δ := by
  constructor
  · intro h
    have a := (h ∅ (by simp)).native
    obtain ⟨_,_,_,_,_,_,_,p,_⟩ := a
    refine ⟨p.forces,lt_of_not_ge fun e => ?_⟩
    obtain ⟨F,t,r⟩ := (signed_exact M).1
    exact r (Native.signed_native (h F (t.trans_le ((Ground.canonical M).trans_le e))).native)
  rintro ⟨t,b⟩ F h
  exact (many_native M l h b).mp t

end Blocks
end Families

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.on_below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.native_size
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.native_number
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.native_cost
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.criterion
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.all_frames
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.every_frame
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.many_native
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Families.Blocks.full_support
