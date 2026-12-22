import LogicUnity.CrossRepo.RealizeCompletionPlan
import LogicUnity.CrossRepo.RawCompletionConfluence

/-!
# The other row problems are invariant under one full completion

All further active rows descend from different old rows. Their
ordered requests are exactly the shifted old ones. With the old
coordinates fixed, their feasible and minimal replies are unchanged.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)


variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable (s : Step P k) {i j : ℕ} {us : List ℕ}

include s

theorem Step.other_row (t : i < P.length) (n : i ≠ k) :
    (target P k)[carry P k i]? = some (laterRow (k+1) (ask P k).length P[i]) := by
  have d := List.getElem?_eq_getElem t
  rcases Nat.lt_or_gt_of_ne n with l|l
  · have e : P[i].1.map (shift P k) = P[i].1 := by
      refine (List.map_congr_left (g:=id) ?_).trans (List.map_id _)
      intro x m
      have h : x ≤ k+1 := ((s.valid.rows i t).entry_le m).trans (by omega)
      exact if_neg (not_lt.mpr h)
    rw [s.before l,d]
    simp only [laterRow,←show shift P k = bump (k+1) (ask P k).length from rfl,e]
  · rw [s.after l,d,Option.map_some]

theorem Step.carry_requests (t : i < P.length) (a : suitable P[i].1 = true)
    (n : i ≠ k) :
    requests (target P k) (carry P k i) = (requests P i).map (shift P k) := by
  have u := s.fit
  have g := (gap_bounds (s.valid.rows i t) a).2.1
  have d : gapHi P[i] ≤ P.length := by omega
  have b : (ask P k).length = (inserted P (gapLo P[k]) (gapHi P[k])).length := by
    rw [ask,List.length_insertionSort,requests,List.getD_eq_getElem _ _ u]
  have l := RawCompletionConfluence.fullcomp_shift s.valid u s.suit (l:=gapLo P[i]) d
  have m := RawStableSweep.later_gaps (i:=k) (h:=(ask P k).length) (s.valid.rows i t)
  rw [requests,requests,List.getD_eq_getElem _ _ t,List.getD_eq_getElem?_getD,
    s.other_row t n,Option.getD_some,m.1,m.2,shift,RawCompletionLocality.bump_eq,b]
  exact l.symm

theorem Step.carry_ask (t : i < P.length) (a : suitable P[i].1 = true)
    (n : i ≠ k) :
    ask (target P k) (carry P k i) = (ask P i).map (shift P k) := by
  rw [ask,s.carry_requests t a n,ask]
  exact (RawReplicaCompletion.sort_map (shift P k) (bump_increasing _ _) _).symm

theorem Step.prior (q : Step (target P k) j) :
    ∃ i, Step P i ∧ i ≠ k ∧ carry P k i = j := by
  obtain ⟨i,t,a,e⟩ := s.from_suitable q.fit q.suit
  subst j
  have n : i ≠ k := by
    rintro rfl
    have b := s.fit
    have d : carry P i i ≤ i+(inserted P (gapLo P[i]) (gapHi P[i])).length := by
      rw [carry,if_neg (lt_irrefl _),ask,List.length_insertionSort,
        requests,List.getD_eq_getElem _ _ b]
    have g := RawCompletionNormal.complete_family s.valid b s.suit
      (show i ≤ carry P i i by unfold carry;split <;> omega) d
    have r : suitable ((target P i).getD (carry P i i) ([],0)).1 = true := by
      rw [List.getD_eq_getElem _ _ q.fit]
      exact q.suit
    exact q.active (g r)
  refine ⟨i,⟨s.valid,t,a,?_⟩,n,rfl⟩
  intro h
  exact q.active (by rw [s.carry_requests t a n,h,List.map_nil])

theorem Step.reindex (p : Step P i) (q : Step (target P k) (carry P k i))
    (n : i ≠ k) (ys : List ℕ) :
    let X := read (project P k ys)
    let Y := read ys
    ((target P k)[carry P k i]'q.fit).2 = (P[i]'p.fit).2 ∧
    ((target P k)[carry P k i]'q.fit).1.map Y = (P[i]'p.fit).1.map X ∧
    (ask (target P k) (carry P k i)).map Y = (ask P i).map X := by
  have eq := Option.some.inj ((List.getElem?_eq_getElem q.fit).symm.trans
    (s.other_row p.fit n))
  rw [eq,s.carry_ask p.fit p.suit n]
  simp only [laterRow,List.map_map,true_and]
  constructor
  · apply List.map_congr_left
    exact fun x hx => (read_project (Nat.lt_succ_of_le (valid_bounded s.valid _
      (List.getElem_mem p.fit) x hx))).symm
  · apply List.map_congr_left
    exact fun _ h => (read_project (Nat.lt_succ_of_le (p.request_lt h))).symm

theorem Step.same_options (p : Step P i) (q : Step (target P k) (carry P k i))
    (n : i ≠ k) (e : project P k ys = xs) :
    q.Feasible H ys us ↔ p.Feasible H xs us := by
  subst xs
  obtain ⟨l,b,r⟩ := s.reindex p q n ys
  rw [Step.Feasible,Step.Feasible,l,b,r]

theorem Step.same_min (p : Step P i) (q : Step (target P k) (carry P k i))
    (n : i ≠ k) (e : project P k ys = xs) :
    q.MinReply H ys us ↔ p.MinReply H xs us := by
  simp only [Step.MinReply,s.same_options p q n e]

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.carry_ask
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.prior
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.same_min
