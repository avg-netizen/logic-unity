import LogicUnity.CrossRepo.RealizeCompletionRestart

/-!
# Reload at every full completion or retain the entire inherited deck

Both executions give identical critical names after every applicable
list of full completions. This includes the descending completion
schedule on an admitted input. The input deck here is loaded from
the given chart. No assumption about a preceding copy is implicit.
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

variable {D : Deck} {ks : List ℕ}

def allowed : Pat → List ℕ → Prop
  | _,[] => True
  | P,k::ks => (∃ b : k < P.length, suitable P[k].1 = true) ∧ allowed (target P k) ks

def endTape (P : Pat) (ks : List ℕ) := ks.foldl target P

def reload (H : Leveled) : Pat → List ℕ → List ℕ → List ℕ
  | _,xs,[] => xs
  | P,xs,k::ks => reload H (target P k) (forward H P k xs) ks

theorem Aligned.finish (h : Aligned H P D xs) (l : allowed P ks) :
    Aligned H (endTape P ks) (RealizeQiTrace.finish ks P D) (reload H P xs ks) := by
  induction ks generalizing P D xs with
  | nil => exact h
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,q⟩,t⟩ := l
    exact ih (h.next b q) t

theorem no_restart_cost (H : Leveled) (a : Admitted P xs) (l : allowed P ks) :
    let Q := endTape P ks
    let D := RealizeQiTrace.finish ks P (deck P xs)
    let y := reload H P xs ks
    Admitted Q y ∧ sample (Q.length+2) (numbers H D) = y ∧
      numbers H D = numbers H (deck Q y) ∧
      ∀ j, ∀ b : j < Q.length, suitable Q[j].1 = true → D.2[j]? = (deck Q y).2[j]? := by
  have e := (start H a).finish l
  exact ⟨e.admitted,e.sample_eq,e.values.trans (start H e.admitted).values.symm,e.codes⟩

theorem allowed_of_descending (v : Valid P) (order : ks.Pairwise (· > ·))
    (items : ∀ k ∈ ks, ∃ h : k < P.length, suitable P[k].1 = true) :
    allowed P ks := by
  induction ks generalizing P with
  | nil => trivial
  | cons k ks ih =>
    obtain ⟨hk,s⟩ := items k (by simp)
    obtain ⟨g,keep,len⟩ := fullcomp_post v hk s
    rw [allowed]
    refine ⟨⟨hk,s⟩,ih g (List.pairwise_cons.mp order).2 ?_⟩
    intro i hi
    obtain ⟨ip,sp⟩ := items i (by simp [hi])
    have lt := (List.pairwise_cons.mp order).1 i hi
    have eq := keep.getElem (i:=i) (by rw [List.length_take]; omega)
    rw [List.getElem_take] at eq
    exact ⟨ip.trans_le len,(congrArg (fun r : Row × ℕ => suitable r.1) eq.symm).trans sp⟩

theorem schedule_allowed (v : Valid P) : allowed P (schedule P) := by
  apply allowed_of_descending v
  · exact List.Pairwise.sublist (List.filter_sublist ..) List.pairwise_lt_range.reverse
  · intro i hi
    obtain ⟨m,s⟩ := List.mem_filter.mp hi
    have idx := List.mem_range.mp (List.mem_reverse.mp m)
    exact ⟨idx,by simpa only [List.getD_eq_getElem _ _ idx] using s⟩

theorem schedule_exact (H : Leveled) (a : Admitted P xs) :
    numbers H (RealizeQiTrace.finish (schedule P) P (deck P xs)) =
      extend (reload H P xs (schedule P)) :=
  ((start H a).finish (schedule_allowed a.valid)).values

theorem restart_at_cut (H : Leveled) (a : Admitted P xs) (l : allowed P ks)
    {ls : List ℕ} (b : allowed (endTape P ks) ls) :
    let Q := endTape P ks
    let D := RealizeQiTrace.finish ks P (deck P xs)
    let y := sample (Q.length+2) (numbers H D)
    numbers H (RealizeQiTrace.finish ls Q D) =
      numbers H (RealizeQiTrace.finish ls Q (deck Q y)) := by
  have h := (start H a).finish l
  dsimp only
  rw [h.sample_eq]
  exact (h.finish b).values.trans ((start H h.admitted).finish b).values.symm

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.no_restart_cost
#print axioms LogicUnity.CrossRepo.RealizeCompletion.schedule_exact
#print axioms LogicUnity.CrossRepo.RealizeCompletion.restart_at_cut
