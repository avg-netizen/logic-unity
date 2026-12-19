import LogicUnity.CrossRepo.JointPinsPairPatch

/-!
# The original-domain graph at every translation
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


theorem old_zero (M : NormalMeasure Ω) : omitSlot M 0 = up M := by
  funext x
  apply (slot_agree (skipAt_mono 0) succ_strict x).mpr
  intro i _
  simp [skipAt]

theorem old_one (M : NormalMeasure Ω) : omitSlot M 1 = kShift M := by
  funext x
  apply (slot_agree (skipAt_mono 1) skipSecond_strict x).mpr
  rintro (_|j) _ <;> simp [skipAt,skipSecond]

theorem omit_low {x : I} (h : x < s n) : K n x = x :=
  shift_fix_lt_seed _ _ (skipAt_mono n) n (fun _ l => if_pos l) h

namespace Copy
variable (v : Copy H f)

theorem act_at (n i : ℕ) :
    v.action n (f (v.point i)) = f (v.point (R n i)) := by
  rw [v.carry,actR,v.toSeedHull.act_point]

theorem shift_at (n i : ℕ) : K n (f (v.point i)) = f (v.point (J n i)) := by
  rw [v.carryJ,actJ,v.toSeedHull.act_point]

theorem critical (n : ℕ) : v.action n (s n) = s (n+2) := by
  rw [←v.seed_at n,v.act_at,own,v.seed_at]

theorem new (n : ℕ) : v.action n (s (n+1)) = f (v.point (D n)) := by
  rw [←v.seed_at (n+1),v.act_at,fresh]

theorem subsequent (n i : ℕ) (l : n+2 ≤ i) : v.action n (s i) = s (i+1) := by
  rw [←v.seed_at i,v.act_at,late l,v.seed_at]

theorem fixed {x : I} (l : x < s n) : v.action n x = x := by
  have b := l.trans (seed_strictMono M (Nat.lt_succ_self n))
  simpa only [omit_low l,omit_low b] using (v.global x).own n

theorem graph (n : ℕ) {x y : I} (a : x ∈ H) (b : y ∈ H) :
    v.action n x = y ↔ ∃ z, x = K (n+1) z ∧ y = K (n+1) (K n z) := by
  constructor
  · intro e
    have u : v.actR n (v.toSeedHull.act inc ⟨x,a⟩) =
        v.toSeedHull.act inc ⟨y,b⟩ := by
      apply v.elementary.mono.injective
      rw [←v.carry,v.back,v.back]
      exact e
    have zz : shift M _ (strict n) (shift M _ inc x) = shift M _ inc y :=
      congrArg Subtype.val u
    have p := congrArg slots zz
    rw [slots_shift,slots_shift,slots_shift] at p
    have miss : n+1 ∉ slots x := by
      intro t
      have h := Finset.mem_image_of_mem (R n) (Finset.mem_image_of_mem P t)
      rw [p] at h
      obtain ⟨j,_,m⟩ := Finset.mem_image.mp h
      exact (R_range n (n+1)).mp ⟨j,m⟩ rfl
    obtain ⟨z,rfl⟩ := (omit_range _ _).mpr miss
    exact ⟨z,rfl,e.symm.trans ((v.global z).own n)⟩
  rintro ⟨z,rfl,rfl⟩
  exact (v.global z).own n

theorem returns_small (n : ℕ) {x : I} (a : x ∈ H) :
    v.action n x ∈ H ↔ n+1 ∉ slots x := by
  constructor
  · intro b
    obtain ⟨z,h,_⟩ := (v.graph n a b).mp rfl
    exact (omit_range _ _).mp ⟨z,h.symm⟩
  intro l
  obtain ⟨z,rfl⟩ := (omit_range _ _).mpr l
  rw [(v.global z).own n]
  exact v.maps (skipAt_mono _) (v.maps (skipAt_mono _) (v.reflects (skipAt_mono _) _ a))

end Copy


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.old_zero
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.old_one
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.critical
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.new
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.subsequent
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.graph
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.returns_small
