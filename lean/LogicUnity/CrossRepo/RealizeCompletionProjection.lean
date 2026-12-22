import LogicUnity.CrossRepo.RealizeCompletionDelete

/-!
# Projection across a genuine full completion

Slots are indexed from zero. The row at k owns k+1. Its inserted
slots start at k+2. The final odd row recovers the original row
even for a deck whose intermediate labels are unrelated.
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

abbrev target (P : Pat) (k : ℕ) := fullcomp P (k+1)

def ask (P : Pat) (k : ℕ) := (requests P k).insertionSort (· ≤ ·)

def shift (P : Pat) (k : ℕ) := bump (k+1) (ask P k).length

structure Step (P : Pat) (k : ℕ) : Prop where
  valid : Valid P
  fit : k < P.length
  suit : suitable (P[k]'fit).1 = true
  active : requests P k ≠ []

variable (s : Step P k)

include s in
theorem Step.nz : (ask P k).length ≠ 0 := by
  rw [ask,List.length_insertionSort]
  exact fun h => s.active (List.length_eq_zero_iff.mp h)

include s in
theorem Step.eq_comp : target P k = comp P (k+1) (requests P k) := by
  rw [target,fullcomp,requests,List.getD_eq_getElem _ _ s.fit,Nat.add_sub_cancel,
    List.getElem?_eq_getElem s.fit]
  rfl

theorem Step.shape :
    target P k = (P.take k ++ compBlock (P[k]'s.fit) (k+1) (ask P k)) ++
      (P.drop (k+1)).map (laterRow (k+1) (ask P k).length) := by
  rw [s.eq_comp]
  unfold Raw.comp
  have nz := s.nz
  unfold ask at nz
  rw [if_neg nz,Nat.add_sub_cancel,List.getElem?_eq_getElem s.fit]
  simp only [compBlock,completedCore,List.append_assoc]
  rfl

include s in
theorem Step.size : (target P k).length = P.length + (ask P k).length := by
  rw [s.shape]
  simp only [List.length_append,List.length_take,comp_block_length,List.length_map,
    List.length_drop]
  have := s.fit
  omega

theorem Step.gap :
    Increasing (ask P k) ∧
      ∀ x ∈ ask P k, gapLo (P[k]'s.fit) < x ∧ x < gapHi (P[k]'s.fit) := by
  have t := s.fit
  have b : gapHi P[k] ≤ P.length := by
    have := (gap_bounds (s.valid.rows k t) s.suit).2.1
    omega
  rw [ask,requests,List.getD_eq_getElem _ _ t]
  exact inserted_sort s.valid b

theorem Step.final_mem : finalRow (P[k]'s.fit) (k+1) (ask P k) ∈ target P k := by
  rw [s.shape]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_singleton_self _)))

def Supported {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (E : EmbeddingAlgebra α) (P : Pat) (θ : ℕ → α) : Prop :=
  ∀ r ∈ P, ∃ w, RowActs E w (r.1.map θ) r.2

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}

theorem Step.pull {ψ : ℕ → α} (h : Supported E (target P k) ψ) :
    let θ := ψ ∘ shift P k
    Supported E P θ ∧ ∃ w, RowActs E w ((P[k]'s.fit).1.map θ) (P[k]'s.fit).2 ∧
      ((ask P k).map θ).map (E.act w) = answers (k+1) (ask P k).length ψ := by
  let θ := ψ ∘ shift P k
  have t := s.fit
  obtain ⟨w,hw⟩ := h _ s.final_mem
  obtain ⟨a,b⟩ := recover (s.valid.rows k t) s.suit s.gap.1 s.gap.2 hw
  refine ⟨?_,w,a,b⟩
  intro r m
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp m
  rcases lt_trichotomy j k with l|rfl|l
  · have mem : P[j] ∈ P.take k :=
      List.mem_iff_getElem.mpr ⟨j,by simp [hj,l],List.getElem_take⟩
    have v : P[j] ∈ target P k := by
      rw [s.shape]
      exact List.mem_append_left _ (List.mem_append_left _ mem)
    have e : P[j].1.map θ = P[j].1.map ψ := by
      apply List.map_congr_left
      intro x mx
      have le : x ≤ k+1 := ((s.valid.rows j hj).entry_le mx).trans (by omega)
      simp only [θ,Function.comp_apply,shift,bump,if_neg (not_lt.mpr le)]
    change ∃ u, RowActs E u (P[j].1.map θ) _
    rw [e]
    exact h _ v
  · exact ⟨w,a⟩
  · have mem : P[j] ∈ P.drop (k+1) := by
      apply List.mem_iff_getElem.mpr
      refine ⟨j-(k+1),by simp only [List.length_drop];omega,?_⟩
      rw [List.getElem_drop]
      congr 1
      omega
    have v : laterRow (k+1) (ask P k).length P[j] ∈ target P k := by
      rw [s.shape]
      exact List.mem_append_right _ (List.mem_map_of_mem mem)
    simpa only [laterRow,List.map_map,shift] using h _ v

def sample (n : ℕ) (θ : ℕ → ℕ) := (List.range n).map θ

def project (P : Pat) (k : ℕ) (ys : List ℕ) :=
  sample (P.length+2) (read ys ∘ shift P k)

def replies (P : Pat) (k : ℕ) (ys : List ℕ) :=
  answers (k+1) (ask P k).length (read ys)

theorem read_sample {n i : ℕ} {θ : ℕ → ℕ} (lt : i < n) :
    read (sample n θ) i = θ i := by
  rw [RealizeTapeRecognition.read,sample,List.getD_eq_getElem _ _ (by simpa using lt),List.getElem_map,List.getElem_range]

theorem supported_iff (H : Leveled) :
    Admitted P xs ↔ Valid P ∧ xs.length = P.length+2 ∧ xs.Pairwise (· < ·) ∧
      Supported (initial H) P (read xs) := by
  have lh : Laver (initial H) (ops H) := laver _
  rw [RealizeTapeRecognition.generated (root H) lh]
  have e : gamma (initial H) (root H) ∘ read xs = read xs := funext fun _ => initial_gamma _ _
  rw [e]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro f r m
    obtain ⟨w,d⟩ := f r m
    exact ⟨build H w,d⟩
  · intro f r m
    obtain ⟨w,d⟩ := f r m
    obtain ⟨v,rfl⟩ := RealizeQiUniversality.generated H w
    exact ⟨v,d⟩

theorem sampled (v : Valid P) {θ : ℕ → ℕ}
    (m : ∀ i j, i < j → j < P.length+2 → θ i < θ j)
    (u : Supported (initial H) P θ) :
    Admitted P (sample (P.length+2) θ) := by
  refine (supported_iff H).mpr ⟨v,by simp [sample],?_,?_⟩
  · rw [List.pairwise_iff_getElem]
    intro i j a b lt
    simp only [sample,List.length_map,List.length_range] at b
    simp only [sample,List.getElem_map,List.getElem_range]
    exact m _ _ lt b
  · intro r hr
    have e : r.1.map (read (sample (P.length+2) θ)) = r.1.map θ := by
      apply List.map_congr_left
      exact fun x hx => read_sample (Nat.lt_succ_of_le (valid_bounded v r hr x hx))
    rw [e]
    exact u r hr

include s in
theorem Step.shift_lt {i : ℕ} (hi : i < P.length+2) :
    shift P k i < (target P k).length+2 := by
  rw [s.size]
  unfold shift bump
  split <;> omega

include s in
theorem Step.projected (H : Leveled) (a : Admitted (target P k) ys) :
    Admitted P (project P k ys) := by
  have h := ((supported_iff H).mp a).2.2.2
  refine sampled s.valid ?_ (s.pull h).1
  intro i j lt b
  have d : shift P k i < shift P k j := bump_increasing _ _ lt
  have e := (s.shift_lt b).trans_eq a.length.symm
  simp only [Function.comp_apply,RealizeTapeRecognition.read,List.getD_eq_getElem _ _ e,
    List.getD_eq_getElem _ _ (d.trans e)]
  exact List.pairwise_iff_getElem.mp a.sorted _ _ _ _ d

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.pull
#print axioms LogicUnity.CrossRepo.RealizeCompletion.Step.projected
