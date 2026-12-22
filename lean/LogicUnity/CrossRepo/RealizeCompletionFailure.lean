import LogicUnity.CrossRepo.RealizeCompletionCommon

/-!
# Locating a single failed transition

For the forward test compare the row words on the input itself.
For a failure of the converse, walk back from a minimal endpoint
by projecting away suffixes of the given legal schedule.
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


open JointPinsRoom.Full.Critical (load)
variable {D F : Deck} {i : ℕ} {ks : List ℕ}

def failedRows (P : Pat) (xs : List ℕ) :=
  (List.range P.length).filter fun k => decide (boundedWord P xs k ≠ choice P k xs)

theorem word_at (H : Leveled) (a : Admitted P xs) (b : k < P.length) :
    boundedWord P xs k = prepareWord H P xs k := by
  rw [←get_prepared H xs b,←bounded_eq H a]
  have d : k < (boundedList P xs).length := by simpa [boundedList] using b
  rw [List.getD_eq_getElem _ _ d]
  simp only [boundedList,List.getElem_map,List.getElem_range]

theorem failedRows_iff (m : xs ∈ front H P) :
    k ∈ failedRows P xs ↔ Step P k ∧ forward H P k xs ∉ front H (target P k) := by
  have a := ((exact_front H).mp m).1
  simp only [failedRows,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨b,n⟩
    have g : suitable P[k].1 = true ∧ requests P k ≠ [] := by
      by_contra h
      exact n (by rw [boundedWord,List.getD_eq_getElem _ _ b,if_neg h])
    have s := Step.mk a.valid b g.1 g.2
    rw [word_at H a b] at n
    exact ⟨s,fun h => n ((s.word_iff m).mpr h)⟩
  · rintro ⟨s,h⟩
    refine ⟨s.fit,?_⟩
    rw [word_at H a s.fit]
    exact fun e => h ((s.word_iff m).mp e)

theorem failedRows_empty (m : xs ∈ front H P) :
    failedRows P xs = [] ↔ universalCheck P xs = true := by
  have a := ((exact_front H).mp m).1
  rw [universalCheck,decide_eq_true_eq,bounded_eq H a,unchanged_iff m]
  constructor
  · intro e i s
    by_contra h
    have d := (failedRows_iff m).mpr ⟨s,h⟩
    rw [e] at d
    exact List.not_mem_nil d
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i d
    obtain ⟨s,n⟩ := (failedRows_iff m).mp d
    exact n (h i s)

theorem failedRows_witness (m : xs ∈ front H P) (d : k ∈ failedRows P xs) :
    corrected H P k xs ∈ front H (target P k) ∧ project P k (corrected H P k xs) = xs ∧
      corrected H P k xs ⊑ forward H P k xs ∧ corrected H P k xs ≠ forward H P k xs := by
  obtain ⟨s,n⟩ := (failedRows_iff m).mp d
  obtain ⟨b,p,u,e⟩ := s.repair_spec m
  exact ⟨b,p,u,fun x => n (e.mp x)⟩

def locate (H : Leveled) : Pat → List ℕ → List ℕ → Pat × ℕ × List ℕ
  | P,[],ys => (P,0,ys)
  | P,k::ks,ys =>
    let zs := projectAll (target P k) ks ys
    if zs ∈ front H (target P k) then (P,k,zs)
    else locate H (target P k) ks ys

theorem locate_spec (v : Valid P) (l : allowed P ks) (m : ys ∈ front H (endTape P ks))
    (n : projectAll P ks ys ∉ front H P) :
    let (Q,i,zs) := locate H P ks ys
    Step Q i ∧ zs ∈ front H (target Q i) ∧ project Q i zs ∉ front H Q ∧
      ∃ as bs, ks = as ++ i::bs ∧ Q = endTape P as ∧ zs = projectAll (target Q i) bs ys := by
  induction ks generalizing P with
  | nil => exact (n m).elim
  | cons k ks ih =>
    rw [allowed] at l
    obtain ⟨⟨b,q⟩,l⟩ := l
    rw [locate]
    by_cases h : projectAll (target P k) ks ys ∈ front H (target P k)
    · simp only [if_pos h]
      rw [projectAll] at n
      have u : requests P k ≠ [] := by
        intro e
        apply n
        simp only [if_pos e]
        rw [(empty_step b e).1] at h ⊢
        exact h
      simp only [if_neg u] at n
      exact ⟨⟨v,b,q,u⟩,h,n,[],ks,rfl,rfl,rfl⟩
    · simp only [if_neg h]
      have g := ih (P:=target P k) (fullcomp_post v b q).1 l m h
      generalize locate H (target P k) ks ys = w at g ⊢
      obtain ⟨Q,i,zs⟩ := w
      obtain ⟨s,a,d,as,bs,e,f,r⟩ := g
      exact ⟨s,a,d,k::as,bs,congrArg (List.cons k) e,f,r⟩

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.failedRows_empty
#print axioms LogicUnity.CrossRepo.RealizeCompletion.failedRows_witness
#print axioms LogicUnity.CrossRepo.RealizeCompletion.locate_spec
