import LogicUnity.CrossRepo.JointPinsIntervalRepresentation

/-!
# All interval movers on the same native carrier

The new actions include the original restricted shifts and all the
restricted second applications. The old seeds are the endpoints.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
open PairSlots ImageMover
namespace Intervals
open Slots
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n d e : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff)
local notation "K" => omitSlot M
open RealizePair (atSeed pair iterate)
local notation "Ft" => SubtleOmega.Fact
variable {A : Set (IterUlt M)} {F : ℕ → IterUlt M → IterUlt M}

variable {x y z : Segment} {m : ℕ}

noncomputable def act (v : SeedHull H) (x : Segment) := v.act (Slots.strict x)

theorem on_hull (v : SeedHull H) : Represents v.point (act v) := by
  refine ⟨v.point_strict,fun _ _ => v.act_point _ _,?_,?_,fun _ => v.elementary _⟩
  · intro x y z h r p
    unfold Square act
    rw [←v.act_comp,←v.act_comp]
    exact congrFun (v.act_congr _ _ (funext (h.good r))) p
  intro x
  exact v.moverE _ (fun _ l => Slots.early l)
    (show P x.lo < run x (P x.lo) by rw [moves];exact inc x.lt)

namespace Native
variable (v : Copy H f)

noncomputable def iso : H ≃o Set.range f := v.elementary.mono.orderIso f

noncomputable def full (x : Segment) : Set.range f → Set.range f :=
  iso v ∘ act v.toSeedHull x ∘ (iso v).symm

noncomputable def loc (i : ℕ) : Set.range f := iso v (v.point i)

noncomputable def first (n : ℕ) :=
  (v.shifts (skipAt_mono n)).restrict (K n) (Set.range f) (Set.range f)

noncomputable def second (n : ℕ) :=
  (v.stable n).restrict (v.action n) (Set.range f) (Set.range f)

theorem carry (x : Segment) (a : H) : full v x (iso v a) = iso v (act v.toSeedHull x a) := by
  simp only [full,Function.comp_apply,OrderIso.symm_apply_apply]

theorem represents : Represents (loc v) (full v) :=
  (on_hull v.toSeedHull).transport (iso v) (Products.more v) (carry v)

theorem at_seed (n : ℕ) : (loc v (P n)).val = s n := v.seed_at n

theorem single (n : ℕ) : full v (gen n) = first v n := by
  funext i
  obtain ⟨a,rfl⟩ := (iso v).surjective i
  rw [carry,act,v.act_congr _ (J_strict n) (Slots.single n)]
  exact Subtype.ext (v.carryJ n a).symm

theorem double (n : ℕ) : full v (twice n) = second v n := by
  funext i
  obtain ⟨a,rfl⟩ := (iso v).surjective i
  rw [carry,act,v.act_congr _ (PairSlots.strict n) (Slots.double n)]
  exact Subtype.ext (v.carry n a).symm

theorem exact_length :
    (∃ G, Extension m (first v) (second v) G) ↔ m ≤ 3 := by
  refine ⟨fun ⟨G,h⟩ => ?_,fun l => ⟨_,(represents v).realizes l (single v) (double v)⟩⟩
  by_contra! u
  obtain ⟨L,Q,a,b,c⟩ := h.obligations u 0
  exact Obstruction.no_inside v 0 L Q (fun i => congrArg Subtype.val (a i))
    (fun i => congrArg Subtype.val (b i)) (fun i => congrArg Subtype.val (c i))

end Native

end Intervals

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.on_hull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Native.represents
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Native.at_seed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Native.single
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Native.double
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Intervals.Native.exact_length
