import LogicUnity.CrossRepo.RealizeCompletionMinimal

/-!
# A finite test of the old row alone

Once the input has been checked, the final odd row suffices to
test a proposed vector of replies. The search interval is the
open gap between two consecutive old values.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)
open RoadmapFront (MinimalChart front exact_front)

variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}
open RealizeTapePointwise (pointwise_iff read_pos)
local infix:50 " ⊑ " => List.Forall₂ (· ≤ ·)

variable (s : Step P k) {us vs : List ℕ}

def lastRow (P : Pat) (k : ℕ) := finalRow (P.getD k ([],0)) (k+1) (ask P k)

def tryReply (P : Pat) (k : ℕ) (xs us : List ℕ) :=
  test (splice P k xs us) (lastRow P k)

theorem test_iff (H : Leveled) (r : Row × ℕ) :
    (test xs r).isSome = true ↔
      ∃ w, RowActs (initial H) w (r.1.map (read xs)) r.2 := by
  have lh : Laver (initial H) (ops H) := laver _
  rw [test,RealizeRowSolver.witness_code_iff (root H) lh]
  have g : gamma (initial H) (root H) = id := funext (initial_gamma H)
  rw [g,List.map_id]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨build H w,h⟩
  · rintro ⟨w,h⟩
    obtain ⟨v,rfl⟩ := RealizeQiUniversality.generated H w
    exact ⟨v,h⟩

theorem Step.final_witness (l : xs.length = P.length+2)
    (u : us.length = (ask P k).length) {w : (initial H).A}
    (h : RowActs (initial H) w ((lastRow P k).1.map (read (splice P k xs us)))
      (lastRow P k).2) :
    RowActs (initial H) w ((P[k]'s.fit).1.map (read xs)) (P[k]'s.fit).2 ∧
      ((ask P k).map (read xs)).map ((initial H).act w) = us := by
  rw [lastRow,List.getD_eq_getElem _ _ s.fit] at h
  obtain ⟨a,b⟩ := recover (s.valid.rows k s.fit) s.suit s.gap.1 s.gap.2 h
  have e : ∀ i ≤ P.length+1,
      read xs i = (read (splice P k xs us) ∘ shift P k) i := by
    intro i hi
    have d := read_project (P:=P) (k:=k) (ys:=splice P k xs us) (Nat.lt_succ_of_le hi)
    rwa [s.project_splice l] at d
  obtain ⟨c,d⟩ := s.adjust e
  rw [c,d]
  exact ⟨a,b.trans (s.replies_splice _ u)⟩

theorem Step.try_iff (H : Leveled) (a : Admitted P xs) (u : us.length = (ask P k).length) :
    (tryReply P k xs us).isSome = true ↔ s.Feasible H xs us := by
  constructor
  · intro t
    obtain ⟨w,b⟩ := (test_iff H _).mp t
    exact ⟨w,s.final_witness a.length u b⟩
  · intro f
    have m : lastRow P k ∈ target P k := by
      rw [lastRow,List.getD_eq_getElem _ _ s.fit]
      exact s.final_mem
    exact (s.lift a f).rows _ m

def openSlots (k : ℕ) (xs : List ℕ) :=
  (List.range (read xs (k+2))).filter fun i => decide (read xs (k+1) < i)

theorem in_gap {i : ℕ} :
    i ∈ openSlots k xs ↔ read xs (k+1) < i ∧ i < read xs (k+2) := by
  simp only [openSlots,List.mem_filter,List.mem_range,decide_eq_true_eq,and_comm]

theorem Step.interval (a : Admitted P xs) (f : s.Feasible H xs us) :
    List.Sublist us (openSlots k xs) := by
  let z := splice P k xs us
  have b := s.lift a f
  have t := s.fit
  have r (i : ℕ) (hi : i < us.length) : read us i = read z (k+2+i) := by
    have e := read_replies (P:=P) (k:=k) (ys:=z) (hi.trans_eq f.len)
    rwa [show replies P k z = us from s.replies_splice _ f.len] at e
  have old (i : ℕ) (hi : i < P.length+2) : read xs i = read z (shift P k i) := by
    have e := read_project (P:=P) (k:=k) (ys:=z) hi
    rwa [show project P k z = xs from s.project_splice a.length us] at e
  have inc : us.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj h
    rw [←read_pos hi,←read_pos hj,r i hi,r j hj]
    exact RealizeTapePointwise.read_lt b.sorted (by omega)
      ((s.slot_lt (hj.trans_eq f.len)).trans_eq b.length.symm)
  have sub : us ⊆ openSlots k xs := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    rw [in_gap,←read_pos hi,r i hi,old (k+1) (by omega),old (k+2) (by omega)]
    have hh := (s.shift_lt (by omega : k+2 < P.length+2)).trans_eq b.length.symm
    have l : shift P k (k+1) = k+1 := by simp [shift,bump]
    have d : k+2+i < shift P k (k+2) := by
      have := hi.trans_eq f.len
      simp only [shift,bump,if_pos (show k+1 < k+2 by omega)]
      omega
    exact ⟨RealizeTapePointwise.read_lt b.sorted (by omega) (d.trans hh),
      RealizeTapePointwise.read_lt b.sorted d hh⟩
  exact List.sublist_of_subperm_of_pairwise (inc.nodup.subperm sub) inc
    (List.pairwise_lt_range.sublist (List.filter_sublist ..))

def options (P : Pat) (k : ℕ) (xs : List ℕ) :=
  ((openSlots k xs).sublistsLen (ask P k).length).filter fun us => (tryReply P k xs us).isSome

theorem Step.option_iff (H : Leveled) (a : Admitted P xs) :
    us ∈ options P k xs ↔ s.Feasible H xs us := by
  rw [options,List.mem_filter,List.mem_sublistsLen]
  exact ⟨fun h => (s.try_iff H a h.1.2).mp h.2,
    fun f => ⟨⟨s.interval a f,f.len⟩,(s.try_iff H a f.len).mpr f⟩⟩

def passes (P : Pat) (k : ℕ) (xs us : List ℕ) :=
  (options P k xs).all fun vs => decide (RoadmapFront.below vs us → vs = us)

include s in
theorem Step.passes_iff (m : xs ∈ front H P) :
    passes P k xs (chosen H P k xs) = true ↔ forward H P k xs ∈ front H (target P k) := by
  have a := ((exact_front H).mp m).1
  rw [s.preservation_iff m,passes,List.all_eq_true]
  simp only [decide_eq_true_eq,s.option_iff H a]
  apply forall_congr'
  intro vs
  apply forall_congr'
  intro h
  rw [pointwise_iff (h.len.trans len_chosen.symm)]
  simp only [RoadmapFront.below,List.mem_range]

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.final_witness
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.try_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.option_iff
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.passes_iff
