import LogicUnity.CrossRepo.JointPinsPairLaws

/-!
# Global agreement, with the original shifts unchanged
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
namespace PairSlots
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n a b : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff)
local notation "K" => omitSlot M


namespace Copy
variable (v : Copy H f)

open Classical in
noncomputable def action (n : ℕ) (x : I) : I :=
  if h : x ∈ Set.range f then f (v.actR n h.choose) else outer n x

theorem carry (n : ℕ) (x : H) : v.action n (f x) = f (v.actR n x) := by
  have h : f x ∈ Set.range f := ⟨_,rfl⟩
  rw [action,dif_pos h,v.elementary.mono.injective h.choose_spec]

theorem off (n : ℕ) {x : I} (l : x ∉ Set.range f) : v.action n x = outer n x := by
  rw [action,dif_neg l]

theorem global (x : I) : LawsAt K v.action x := by
  by_cases h : x ∈ Set.range f
  · obtain ⟨z,rfl⟩ := h
    exact (v.laws z).transfer f v.carryJ v.carry
  have a (n : ℕ) : K n x ∉ Set.range f :=
    fun b => h ((v.preimage (skipAt_mono n) _).mp b)
  have b (n : ℕ) : outer n x ∉ Set.range f := fun l => h ((v.outer_iff _ _).mp l)
  have laws0 := outer_laws x
  refine ⟨laws0.jj,fun n => ?_,fun {i n} l => ?_,fun {i n} l => ?_,fun {i n} l => ?_⟩
  · rw [v.off _ (a _),laws0.own]
  · rw [v.off _ (a _),v.off _ h,laws0.early l]
  · rw [v.off _ (a _),v.off _ h,laws0.late l]
  · rw [v.off i h,v.off n h,v.off _ (b _),v.off _ (b _),laws0.far l]

theorem returns (n : ℕ) (x : I) : v.action n x ∈ Set.range f ↔ x ∈ Set.range f := by
  by_cases h : x ∈ Set.range f
  · obtain ⟨z,rfl⟩ := h
    rw [v.carry]
    exact iff_of_true ⟨_,rfl⟩ ⟨_,rfl⟩
  rw [v.off _ h,v.outer_iff]

theorem stable (n : ℕ) : Set.MapsTo (v.action n) (Set.range f) (Set.range f) :=
  fun _ => (v.returns n _).mpr

theorem original : ∀ z, v.action 0 (kShift M z) = kShift M (up M z) := by
  have j0 : K 0 = up M := by
    funext x
    apply (slot_agree (skipAt_mono 0) succ_strict x).mpr
    intro i _
    simp [skipAt]
  have j1 : K 1 = kShift M := by
    funext x
    apply (slot_agree (skipAt_mono 1) skipSecond_strict x).mpr
    rintro (_|i) _ <;> simp [skipAt,skipSecond]
  intro z
  rw [←j0,←j1]
  exact (v.global z).own 0

theorem rows (n m : ℕ) (x y : ℕ → H) :
    E m (f ∘ x) (f ∘ y) ↔ E m (f ∘ v.actR n ∘ x) (f ∘ v.actR n ∘ y) :=
  (v.signs _ _ _).symm.trans ((v.toSeedHull.signed (strict n) m x y).trans (v.signs _ _ _))

theorem diagram (n : ℕ) : DiagramOn (Set.range f) (v.action n) := by
  classical
  haveI : Nonempty H := ⟨v.point 0⟩
  let u := Function.invFun f
  have b (x : I) (i : x ∈ Set.range f) : f (u x) = x := Function.invFun_eq i
  have c (x : I) (i : x ∈ Set.range f) : f (v.actR n (u x)) = v.action n x :=
    (v.carry _ _).symm.trans (congrArg (v.action n) (b x i))
  constructor
  · intro φ x l
    let z := u ∘ x
    have a := (v.elementary φ z).trans
      ((v.elementary.comp (v.toSeedHull.elementary (strict n))) φ z).symm
    exact (sat_congr φ (v:=x) (w:=f ∘ z) (fun i t => (b _ (l i t)).symm)).trans
      (a.trans (sat_congr φ (fun i t => c _ (l i t))))
  intro m x y l
  have a := v.rows n m (u ∘ x) (u ∘ y)
  exact ⟨fun t => (a.mp (t.congr (fun i w => (b _ (l i w).1).symm)
      (fun i w => (b _ (l i w).2).symm))).congr
        (fun i w => c _ (l i w).1) (fun i w => c _ (l i w).2),
    fun t => (a.mpr (t.congr (fun i w => (c _ (l i w).1).symm)
      (fun i w => (c _ (l i w).2).symm))).congr
        (fun i w => b _ (l i w).1) (fun i w => b _ (l i w).2)⟩

end Copy


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.global
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.returns
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.stable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.original
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.diagram
