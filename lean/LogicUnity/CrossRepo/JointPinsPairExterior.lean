import LogicUnity.CrossRepo.JointPinsPairPreimage

/-!
# An exterior action for the translated equations

On the image of the shift omitting n+1 the equation forces the value.
Elsewhere use the shift omitting n+2. These maps serve only outside
the signed domain. No order property is assumed there.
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


theorem omits (i j : ℕ) (h : i ≤ j) (x : I) :
    K (j+1) (K i x) = K i (K j x) := by
  simp only [omitSlot,←shift_comp,slot_agree,Function.comp_apply,skipAt]
  intro k _
  split_ifs <;> omega

theorem omit_strict (M : NormalMeasure Ω) (n : ℕ) :
    StrictMono (omitSlot M n) := shift_strictMono M _ _

theorem omit_range (n : ℕ) (x : I) : x ∈ Set.range (K n) ↔ n ∉ slots x := by
  rw [omitSlot,range_iff]
  simp only [skip_range]
  exact ⟨fun h u => h n u rfl,by rintro h _ m rfl;exact h m⟩

theorem omit_slot (x : I) (i j : ℕ) :
    skipAt i j ∈ slots (K i x) ↔ j ∈ slots x := by
  rw [omitSlot,slots_shift,Finset.mem_image]
  exact ⟨by rintro ⟨a,m,e⟩; exact (skipAt_mono i).injective e ▸ m,fun m => ⟨_,m,rfl⟩⟩

open Classical in
noncomputable def outer (n : ℕ) (x : I) : I :=
  if h : x ∈ Set.range (K (n+1)) then K n (K n h.choose) else K (n+2) x

theorem outer_forced (n : ℕ) (x : I) :
    outer n (K (n+1) x) = K n (K n x) := by
  have e : K (n+1) x ∈ Set.range (K (n+1)) := ⟨_,rfl⟩
  rw [outer,dif_pos e,(omit_strict M _).injective e.choose_spec]

theorem outer_free {x : I} (e : n+1 ∈ slots x) : outer n x = K (n+2) x := by
  rw [outer,dif_neg (fun h => (omit_range _ _).mp h e)]

theorem outer_cases {x : I} (n : ℕ) : (∃ y, x = K (n+1) y) ∨ n+1 ∈ slots x := by
  by_cases h : n+1 ∈ slots x
  · exact .inr h
  obtain ⟨y,e⟩ := (omit_range _ _).mpr h
  exact .inl ⟨_,e.symm⟩

theorem outer_early (h : i ≤ n) (x : I) :
    outer (n+1) (K i x) = K i (outer n x) := by
  rcases outer_cases (x:=x) n with ⟨y,rfl⟩|e
  · rw [←omits i (n+1) (by omega),outer_forced,outer_forced,omits i n h,omits i n h]
  have l := (omit_slot x i (n+1)).mpr e
  rw [skipAt,if_neg (by omega : ¬n+1 < i)] at l
  rw [outer_free l,outer_free e]
  exact omits i (n+2) (by omega) x

theorem outer_late (h : n+2 ≤ i) (x : I) :
    outer n (K i x) = K (i+1) (outer n x) := by
  rcases i with _|i
  · omega
  rcases outer_cases (x:=x) n with ⟨y,rfl⟩|e
  · rw [omits _ i (by omega : n+1 ≤ i),outer_forced,outer_forced,
      omits n (i+1) (by omega),omits n i (by omega)]
  have l := (omit_slot x (i+1) (n+1)).mpr e
  rw [skipAt,if_pos (by omega : n+1 < i+1)] at l
  rw [outer_free l,outer_free e,omits (n+2) (i+1) h]

theorem outer_mem (h : i < n) (x : I) : i ∈ slots (outer n x) ↔ i ∈ slots x := by
  have w (m) (l : i < m) (y : I) : i ∈ slots (K m y) ↔ i ∈ slots y := by
    simpa only [skipAt,if_pos l] using omit_slot y m i
  rcases outer_cases (x:=x) n with ⟨y,rfl⟩|e
  · rw [outer_forced,w _ h,w _ h,w (n+1) (by omega)]
  rw [outer_free e,w (n+2) (by omega)]

theorem outer_far (h : i+2 ≤ n) (x : I) :
    outer (n+1) (outer i x) = outer i (outer n x) := by
  rcases n with _|n
  · omega
  rcases outer_cases (x:=x) i with ⟨y,rfl⟩|e
  · rw [outer_forced,outer_early (by omega : i ≤ n+1),outer_early (by omega : i ≤ n),
      outer_early (by omega : i+1 ≤ n),outer_forced]
  rw [outer_free e,outer_free ((outer_mem (by omega : i+1 < n+1) _).mpr e),outer_early h]


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.omits
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.omit_range
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.outer_forced
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.outer_early
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.outer_late
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.outer_far
