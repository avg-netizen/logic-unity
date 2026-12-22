import LogicUnity.CrossRepo.RealizeCompletionFullGrowth

/-!
# A common lower bound on all requested images

This test uses the raw address distance, even when a request is
skipped. The origin of the image chart is determined by the row,
so the same bound applies to every competing word. No assumption
on the first chart entry is required.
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


def baseImage (s : Step P k) (xs : List ℕ) :=
  if (P[k]'s.fit).1.getD 0 0 = 0 then read xs s.hi else read xs 0

def rate (s : Step P k) (xs : List ℕ) :=
  if 0 < s.baseImage xs ∧ 2*s.baseImage xs ≤ read xs (k+1) then 3 else 2

def boundAt (s : Step P k) (xs : List ℕ) (i : ℕ) :=
  s.baseImage xs + s.rate xs ^ (i-s.lo) * (read xs (k+1)-s.baseImage xs)

def near (s : Step P k) (xs : List ℕ) :=
  read xs (k+2) < s.boundAt xs s.hi + s.rate xs

theorem rate_ge (s : Step P k) (xs : List ℕ) : 2 ≤ s.rate xs := by
  unfold rate;split <;> decide

theorem Matches.start_value (d : s.Matches H xs f) (a : Admitted P xs) :
    (initial H).act f (read xs 0) = s.baseImage xs := by
  rw [d.origin_image a,baseImage]
  split <;> split <;> first | rfl | contradiction

theorem Matches.start_lt (d : s.Matches H xs f) (a : Admitted P xs)
    (l : s.lo ≤ i) (u : i ≤ s.hi) : s.baseImage xs < (initial H).act f (read xs i) := by
  have r := s.pins
  have g := s.fit
  rw [←d.start_value a]
  exact (initial H).act_strictMono _ (read_lt a.sorted (by omega) (by rw [a.length];omega))

theorem Matches.scale (d : s.Matches H xs f) (a : Admitted P xs)
    (l : s.lo ≤ i) (h : i ≤ j) (v : j ≤ s.hi) :
    s.rate xs ^ (j-i) * ((initial H).act f (read xs i)-s.baseImage xs) ≤
      (initial H).act f (read xs j)-s.baseImage xs := by
  let A := initial H
  have b := map_admitted a f
  have r := s.pins
  have g := s.fit
  have w := a.length
  have y : i+(j-i) < (xs.map (A.act f)).length := by rw [List.length_map];omega
  have z : read (xs.map (A.act f)) 0 = s.baseImage xs := by
    rw [read_map (by omega : 0 < xs.length),d.start_value a]
  have e : read (xs.map (A.act f)) i = A.act f (read xs i) := read_map (by omega)
  have o : read (xs.map (A.act f)) (i+(j-i)) = A.act f (read xs j) := by
    rw [Nat.add_sub_of_le h,read_map (by omega : j < xs.length)]
  unfold rate
  split
  · next u =>
    have k : read xs (k+1) ≤ A.act f (read xs i) := by
      rw [←d.bounds.1]
      refine (A.act_strictMono _).monotone ?_
      rcases l.eq_or_lt with g|g
      · rw [g]
      exact (read_lt a.sorted g (by omega)).le
    have t := RealizeTapePointwise.triple_factor b (u.1.trans_eq z.symm)
      (i:=i) (by rw [z,e];exact u.2.trans k) y
    rwa [z,o,e] at t
  have t := factor b (r.1.trans_le l) y
  rwa [z,o,e] at t

theorem Matches.lower (d : s.Matches H xs f) (a : Admitted P xs)
    (l : s.lo ≤ i) (u : i ≤ s.hi) : s.boundAt xs i ≤ (initial H).act f (read xs i) := by
  have w := d.scale a le_rfl l u
  have v := d.start_lt a l u
  rw [d.bounds.1] at w
  unfold boundAt
  omega

theorem Matches.exact_at (d : s.Matches H xs f) (a : Admitted P xs)
    (l : s.lo ≤ i) (u : i < s.hi) (t : s.near xs) :
    (initial H).act f (read xs i) = s.boundAt xs i := by
  refine le_antisymm ?_ (d.lower a l u.le)
  by_contra! h
  have w := d.scale a l u.le le_rfl
  rw [d.bounds.2] at w
  have lt : s.rate xs ^ (i-s.lo)*(read xs (k+1)-s.baseImage xs)+1 ≤
      (initial H).act f (read xs i) - s.baseImage xs := by unfold boundAt at h;omega
  have y := Nat.mul_le_mul_left (s.rate xs ^ (s.hi-i)) lt
  rw [Nat.mul_succ,←Nat.mul_assoc,←pow_add,show s.hi-i+(i-s.lo) = s.hi-s.lo by omega] at y
  have q := Nat.pow_le_pow_right (show 0 < s.rate xs from by have := s.rate_ge xs;omega)
    (show 1 ≤ s.hi-i by omega)
  rw [pow_one] at q
  have z := d.start_lt a s.pins.2.1.le le_rfl
  rw [d.bounds.2] at z
  unfold near boundAt at t
  omega

end Step
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.Matches.scale
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.Matches.exact_at
