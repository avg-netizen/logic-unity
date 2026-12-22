import LogicUnity.CrossRepo.RealizeCompletionCommonSetup

/-!
# Any one of the intermediate dyadic chart entries can be requested

The only differing triple is the one whose second pin is at the
end of the initial run of doublings. All the later triples can be
chosen identically before the active row is appended.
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
open RealizeTapePointwise (read_lt read_prefix read_attach read_end last_attach take_admitted
  tower tower_lt Triple doubled doubled_valid doubled_length powers powers_last
  base_valid base_sharp attach attach_iff attach_valid attach_length)
open RawCompletionPrefix (inserted_prefix)

namespace DyadicTests
variable {Q : Pat} {i j m n b e p y : ℕ} {r : Row × ℕ}

def beginTape (m : ℕ) := doubled base m
def values (m : ℕ) := powers [0,1,2,4] 2 m
def mark (m : ℕ) := (beginTape m).length+1
def stem (m i : ℕ) := attach (beginTape m) i
def prior (m i k : ℕ) := Force.suffix (stem m i) k
def tape (m i k : ℕ) := put (prior m i k) (mark m)
def levels (m k : ℕ) := Force.chart (values m ++ [Force.start k]) k

@[simp] theorem begin_length (m : ℕ) : (beginTape m).length = 2 + m := doubled_length base m
@[simp] theorem mark_eq (m : ℕ) : mark m = 2+m+1 := by simp [mark]
@[simp] theorem stem_length (m i : ℕ) : (stem m i).length = mark m := attach_length ..
@[simp] theorem prior_length (m i k : ℕ) : (prior m i k).length = mark m + 2^k + 1 := by
  rw [prior,Force.suffix,attach_length,doubled_length,stem_length]

def index (m k : ℕ) := mark m + 2^k + 1

theorem prev_old (P : Pat) (a : ℕ) (l : 1 ≤ i) (w : i ≤ P.length) :
    predecessor (attach P a) i = predecessor P i := by
  unfold predecessor attach
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by omega : i-1 < P.length)]

theorem prev_top (P : Pat) (a : ℕ) : predecessor (attach P a) (P.length+1) = a := by
  unfold predecessor attach
  rw [Nat.add_sub_cancel,List.getD_eq_getElem?_getD,
    List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem prev_low (m : ℕ) (l : 1 < i) (w : i ≤ (beginTape m).length) :
    predecessor (beginTape m) i ≤ 1 := by
  induction m with
  | zero =>
    rw [begin_length] at w
    obtain rfl : i = 2 := by omega
    exact le_rfl
  | succ m ih =>
    change predecessor (attach (beginTape m) 0) i ≤ 1
    rcases eq_or_lt_of_le w with eq|h
    · change i = (attach (beginTape m) 0).length at eq
      rw [eq,attach_length,prev_top];decide
    · change i < (attach (beginTape m) 0).length at h
      rw [attach_length] at h
      rw [prev_old _ _ l.le (by omega)]
      exact ih (by omega)

theorem path (l : 1 < i) (w : i < mark m) :
    inserted (stem m i) 1 (mark m) = [i] := by
  have h : i ≤ (beginTape m).length := Nat.le_of_lt_succ w
  have s : predecessor (stem m i) i ≤ 1 := by
    rw [stem,prev_old _ _ l.le h];exact prev_low _ l h
  have bound := l.trans w
  have stop (x : ℕ) (a : x ≤ 1) (n : ℕ) : chainXs (stem m i) 1 n x = [x] := by
    cases n with
    | zero => rfl
    | succ n => rw [chainXs,if_neg a.not_gt]
  have e : chainXs (stem m i) 1 (mark m) (mark m) =
      [mark m,i,predecessor (stem m i) i] := by
    rw [show mark m = (2+m)+1 from mark_eq _,chainXs,if_pos (by omega)]
    change _ :: chainXs _ _ _ (predecessor (stem m i) (2+m+1)) = _
    rw [←mark_eq,show predecessor (stem m i) (mark m) = i from prev_top ..,
      show 2+m = m+1+1 by omega,chainXs,if_pos l]
    exact congrArg (fun r => mark m :: i :: r) (stop _ s _)
  rw [inserted,e];rfl

theorem valid_prior (k : ℕ) (w : i < mark m) : Valid (prior m i k) :=
  Force.valid (attach_valid (doubled_valid base_valid _) (Nat.le_of_lt_succ w)) k

theorem active (k : ℕ) (l : 1 < i) (w : i < mark m) :
    Step (tape m i k) (index m k) ∧ ask (tape m i k) (index m k) = [i] := by
  have v : Valid (stem m i) := attach_valid (doubled_valid base_valid _)
    (Nat.le_of_lt_succ w)
  have a := inserted_prefix v (Force.original (stem m i) k)
    (l:=1) (h:=mark m) (by rw [stem_length])
  have b : mark m ≤ (prior m i k).length := by rw [prior_length];have := Nat.two_pow_pos k;omega
  rw [show index m k = (prior m i k).length from (prior_length ..).symm]
  exact step (valid_prior _ w) (l.trans w) b (a.symm.trans (path l w))

end DyadicTests
end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.path
#print axioms LogicUnity.CrossRepo.RealizeCompletion.DyadicTests.active
