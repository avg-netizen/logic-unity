import LogicUnity.CrossRepo.RealizeCompletionGapVerdict

/-!
# A common absolute floor over all admitted inputs

For a row fixing the initial address, the shared origin gives the
same power-of-two lower bound throughout the source interval on
every admitted chart. A roof attaining it forces equality at all
earlier addresses and at all requested images.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open RoadmapFront (MinimalChart front exact_front)
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}

open RealizeAdmittedChart (read_last)
open RealizeTapePointwise (read_lt)

variable {us vs : List ℕ} {p q : ℕ}

open RealizeTapePointwise (Triple origin origin_gap factor)
variable {i n : ℕ} {s : Step P k}

namespace Step
variable {j t : ℕ} {f : (initial H).A}

open RealizeTapePointwise (minimum_position)

def dyadic (s : Step P k) (i : ℕ) := 2^(k+(i-s.lo))

def AtFloor (s : Step P k) (xs : List ℕ) : Prop :=
  Admitted P xs ∧ ¬s.starts ∧ read xs (k+2) ≤ s.dyadic s.hi

theorem Matches.dyadic_lower (d : s.Matches H xs f) (a : Admitted P xs)
    (z : ¬s.starts) (l : s.lo ≤ i) (u : i ≤ s.hi) :
    read xs 0 + s.dyadic i ≤ (initial H).act f (read xs i) := by
  have w := s.fit
  have b := minimum_position (n:=k) a (by rw [a.length];omega)
  have e := d.lower a l u
  have m := Nat.pow_le_pow_left (s.rate_ge xs) (i-s.lo)
  have n := Nat.mul_le_mul m (show 2^k ≤ read xs (k+1) - read xs 0 by omega)
  rw [Nat.mul_comm,←pow_add] at n
  unfold boundAt baseImage at e
  unfold starts at z
  rw [if_neg z] at e
  exact (Nat.add_le_add_left n _).trans e

theorem roof_floor (s : Step P k) (H : Leveled) (a : Admitted P xs) (z : ¬s.starts) :
    read xs 0 + s.dyadic s.hi ≤ read xs (k+2) := by
  obtain ⟨f,d⟩ := s.admitted_matches H a
  exact (d.dyadic_lower a z s.pins.2.1.le le_rfl).trans_eq d.bounds.2

theorem AtFloor.ends (h : s.AtFloor xs) (H : Leveled) :
    read xs 0 = 0 ∧ read xs (k+2) = s.dyadic s.hi := by
  have a := s.roof_floor H h.1 h.2.1
  have b := h.2.2
  omega

theorem AtFloor.all_images (h : s.AtFloor xs) (d : s.Matches H xs f)
    (l : s.lo ≤ i) (u : i ≤ s.hi) :
    (initial H).act f (read xs i) = s.dyadic i := by
  have z := (h.ends H).1
  have a := d.dyadic_lower h.1 h.2.1 l u
  rw [z,Nat.zero_add] at a
  apply le_antisymm _ a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (s.hi-i))
  have w := d.factors h.1 z l u le_rfl
  rw [d.bounds.2,(h.ends H).2] at w
  unfold dyadic at w ⊢
  rwa [←pow_add,show s.hi-i+(k+(i-s.lo)) = k+(s.hi-s.lo) by omega]

theorem AtFloor.owner (h : s.AtFloor xs) (H : Leveled) : read xs (k+1) = 2^k := by
  obtain ⟨f,d⟩ := s.admitted_matches H h.1
  simpa only [d.bounds.1,dyadic,Nat.sub_self,Nat.add_zero] using
    h.all_images d le_rfl s.pins.2.1.le

theorem AtFloor.earlier (h : s.AtFloor xs) (H : Leveled) (b : i ≤ k) :
    read xs (i+1) = 2^i := by
  have fit := s.fit
  have g := h.1.length
  have v := minimum_position (n:=i) h.1 (by omega)
  have w := factor (i:=i+1) (n:=k-i) h.1 (by omega) (by omega)
  rw [show i+1+(k-i)=k+1 by omega,h.owner H,(h.ends H).1,Nat.sub_zero,Nat.sub_zero] at w
  apply le_antisymm _ (by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (k-i))
  rwa [←pow_add,Nat.sub_add_cancel b]

theorem AtFloor.reply (h : s.AtFloor xs) (r : s.Feasible H xs us) :
    us = (ask P k).map s.dyadic := by
  apply r.profile
  intro f d i m
  obtain ⟨l,v⟩ := s.gap.2 _ m
  exact h.all_images d l.le v.le

end Step
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.AtFloor.all_images
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.AtFloor.earlier
