import LogicUnity.CrossRepo.WidePacketMacro
import LogicUnity.CrossRepo.WideFourthEndpoints

/-! The original literal wide seed is reduced to the
unpacked older prefixes that its packet macros actually reach. -/
namespace LogicUnity.CrossRepo.WideFourthBare

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideFourthEndpoints WidePacketMacro WideCompletionWord RawMacroLeaves
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

theorem width_even (m : ℕ) : 2^(m+1)-2=2*(2^m-1) := by
  rw [pow_succ]
  have := Nat.two_pow_pos m
  omega

noncomputable def fourthState (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ)
    (y : Choices (2^(j+1)-1)) (z t : ℕ) (w : Choices (2^(t+1)-1)) :
    State (2^(m+1)-2) :=
  .cold (Classical.choose (fourthCold_word_origin m l x j y z t w))

theorem fourthState_code (m l : ℕ) (x : Choices (2^(l+1))) (j : ℕ)
    (y : Choices (2^(j+1)-1)) (z t : ℕ) (w : Choices (2^(t+1)-1)) :
    (fourthState m l x j y z t w).code=fourthCold m l x j y z t w := rfl

theorem seed_rank_iff_bare_reachable :
    Ranked seed ↔
      ∀ m l : ℕ,∀ x : Choices (2^(l+1)),∀ j : ℕ,∀ y : Choices (2^(j+1)-1),
      ∀ z t : ℕ,∀ w : Choices (2^(t+1)-1),
      ∀ (R : State (2^(m+1)-2)) (P : Pat),
        Relation.ReflTransGen (compiled (width_even m)).next R (fourthState m l x j y z t w) →
        (compiled (width_even m)).exit R=some P → Ranked P := by
  -- The arrows below retain both directions and all original raw choices.
  change (∃ α, HasRankRaw seed α) ↔ _
  rw [seed_rank_iff_fourth_cold]
  constructor
  · intro all m l x j y z t w R P path ex
    have h : Ranked (fourthState m l x j y z t w).code := all m l x j y z t w
    exact (packet_rank_iff_bare (width_even m) _).mp h R P path ex
  · intro all m l x j y z t w
    have h := (packet_rank_iff_bare (width_even m) (fourthState m l x j y z t w)).mpr
      (all m l x j y z t w)
    exact h

end LogicUnity.CrossRepo.WideFourthBare

#print axioms LogicUnity.CrossRepo.WideFourthBare.seed_rank_iff_bare_reachable
