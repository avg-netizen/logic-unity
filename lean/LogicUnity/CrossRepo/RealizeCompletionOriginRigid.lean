import LogicUnity.CrossRepo.RealizeCompletionOrigin

/-!
# Width-independent forward and reverse criteria near the doubling bound

At a slot with d steps remaining to the old roof, less than 2^d
excess forces the precise coordinate. Less than two forces the
whole vector. A tight lower chart can also dominate a minimal
completion only when the projection is already that chart.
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

def Close (P : Pat) (k : ℕ) (xs : List ℕ) (room : ℕ) : Prop :=
  read xs (k+2)-read xs 0 <
    2^((ask P k).length+1)*(read xs (k+1)-read xs 0)+room

theorem Step.Feasible.start_lt (f : s.Feasible H xs us) (a : Admitted P xs)
    (t : i < us.length) : read xs 0 < read us i := by
  obtain ⟨z,_,_,c⟩ := f.positions a
  rw [←z,←c _ t]
  apply read_lt (s.lift a f).sorted (by omega)
  rw [len_splice]
  exact s.slot_lt (t.trans_eq f.len)

theorem Step.Feasible.exact_slot (f : s.Feasible H xs us) (a : Admitted P xs)
    (t : i < us.length) (h : Close P k xs (2^((ask P k).length-i))) :
    read us i = read xs 0 + 2^(i+1)*(read xs (k+1)-read xs 0) := by
  have v := f.start_lt a t
  obtain ⟨_,_,d,e⟩ := f.bounds a t
  suffices read us i-read xs 0 ≤ 2^(i+1)*(read xs (k+1)-read xs 0) by omega
  by_contra! w
  have g := Nat.mul_le_mul_left (2^(us.length-i)) (Nat.succ_le_of_lt w)
  rw [Nat.mul_succ,←Nat.mul_assoc,←pow_add,show us.length-i+(i+1) = us.length+1 by omega]
    at g
  unfold Close at h
  rw [←f.len] at h
  exact h.not_ge (g.trans e)

theorem Step.Feasible.tight (f : s.Feasible H xs us) (a : Admitted P xs)
    (h : Close P k xs 2) (t : i < us.length) :
    read us i = read xs 0 + 2^(i+1)*(read xs (k+1)-read xs 0) := by
  apply f.exact_slot a t
  have g : 2 ≤ 2^((ask P k).length-i) :=
    RealizeTapePointwise.pow_le (by rw [←f.len];omega : 1 ≤ (ask P k).length-i)
  exact lt_of_lt_of_le h (Nat.add_le_add_left g _)

theorem Step.Feasible.eq_tight (f : s.Feasible H xs us) (g : s.Feasible H xs vs)
    (a : Admitted P xs) (h : Close P k xs 2) : us = vs :=
  ext_read (f.len.trans g.len.symm) fun _ t =>
    (f.tight a h t).trans (g.tight a h (t.trans_eq (f.len.trans g.len.symm))).symm

theorem Step.tight_forward (s : Step P k) (m : xs ∈ front H P) (h : Close P k xs 2) :
    forward H P k xs ∈ front H (target P k) := by
  have a := ((exact_front H).mp m).1
  exact (s.preservation_iff m).mpr (fun _ r _ => r.eq_tight (s.chosen_ok H a) a h)

theorem Step.Feasible.le_tight (f : s.Feasible H xs us) (g : s.Feasible H ys vs)
    (a : Admitted P xs) (b : Admitted P ys) (h : Close P k xs 2)
    (z : read xs 0 ≤ read ys 0)
    (u : read xs (k+1)-read xs 0 ≤ read ys (k+1)-read ys 0) :
    us ⊑ vs := by
  have e := f.len.trans g.len.symm
  apply (pointwise_iff e).mpr
  intro i t
  have w := (g.bounds b (t.trans_eq e)).2.2.1
  rw [f.tight a h t]
  have l := Nat.mul_le_mul_left (2^(i+1)) u
  have d := g.start_lt b (t.trans_eq e)
  omega

/-- A local test on any old dominator, even a nonminimal one. -/
theorem Step.tight_projection (s : Step P k) (m : zs ∈ front H (target P k))
    (a : Admitted P xs) (h : Close P k xs 2)
    (d : xs ⊑ project P k zs)
    (l : read xs (k+1)-read xs 0 ≤ read (project P k zs) (k+1)-read (project P k zs) 0) :
    project P k zs = xs := by
  have b := s.projected H ((exact_front H).mp m).1
  have w := s.escape_of_minimal m
  have z := (pointwise_iff d.length_eq).mp d 0 (by rw [a.length];omega)
  have f := s.chosen_ok H a
  exact (Classical.byContradiction fun ne => w.2 _ a d ne _ f (f.le_tight w.1 a b h z l)).symm

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.Feasible.exact_slot
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.tight_forward
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.tight_projection
