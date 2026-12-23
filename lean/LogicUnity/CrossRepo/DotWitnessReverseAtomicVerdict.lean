import LogicUnity.CrossRepo.DotWitnessReversePartialSnoc
import LogicUnity.CrossRepo.RealizeCompletionConverse

namespace LogicUnity.CrossRepo.DotWitnessReverseAtomicVerdict

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RealizeCompletion RealizeTapeRecognition RoadmapFront
open DotWitnessReversePartialCut DotWitnessReversePartialSnoc

variable {P : Pat} {k : ℕ} {S : Row} {H : Leveled}

private theorem cut_empty (C : Cut P k []) : cutTape P k [] = P := by
  rw [cut_shape C]
  have V : compBlock (P[k]'C.fit) (k+1) [] = [P[k]'C.fit] := by
    have A := old_shape (C.valid.rows k C.fit) C.suit
    rw [show k+1+1=k+2 by omega] at A
    simp [compBlock,completedCore,A]
  rw [V]
  have E : laterRow (k+1) 0 = id := by
    funext r
    have F : bump (k+1) 0 = id := by
      funext x
      unfold bump
      split <;> simp
    simp [laterRow,F]
  rw [List.length_nil,E,List.map_id_fun,List.append_assoc]
  simp only [id_eq,List.singleton_append]
  rw [←List.drop_eq_getElem_cons C.fit,List.take_append_drop]

private theorem cut_proj_empty {ys : List ℕ} (L : ys.length = P.length+2) :
    cutProject P k 0 ys = ys := by
  unfold cutProject
  rw [←L]
  apply List.ext_getElem (by simp [sample])
  intro j J K
  simp only [sample,List.getElem_map,List.getElem_range,Function.comp_apply,
    RealizeTapeRecognition.read]
  have B : bump (k+1) 0 j=j := by unfold bump;split <;> simp
  rw [B,List.getD_eq_getElem _ _ K]

private theorem composite_bump (k n i : ℕ) :
    bump (k+n+1) 1 (bump (k+1) n i) = bump (k+1) (n+1) i := by
  unfold bump
  by_cases A : k+1 < i
  · simp only [A,if_true]
    rw [if_pos (by omega : k+n+1 < i+n)]
    omega
  · simp only [A,if_false]
    rw [if_neg (by omega : ¬ k+n+1 < i)]

theorem project_snoc (C : Cut P k S) (ys : List ℕ) :
    cutProject P k S.length (cutProject (cutTape P k S) (k+S.length) 1 ys) =
      cutProject P k (S.length+1) ys := by
  unfold cutProject
  apply List.map_congr_left
  intro i I
  have L : i<P.length+2 := List.mem_range.mp I
  have B : bump (k+1) S.length i < (cutTape P k S).length + 2 := by
    rw [(cut_valid C).2]
    unfold bump
    split <;> omega
  simp only [Function.comp_apply]
  rw [read_sample B,Function.comp_apply,composite_bump]

/-- Every singleton insertion along the sorted original request list
preserves minimality under old-coordinate projection. These may be
proper partial completions, not necessarily full one-request passes. -/
def AlongSafe (H : Leveled) (P : Pat) (k : ℕ) (S : Row) : Prop :=
  ∀ T x U, S = (T++[x])++U →
    ∀ y ∈ front H (cutTape (cutTape P k T) (k+T.length) [x]),
      cutProject (cutTape P k T) (k+T.length) 1 y ∈ front H (cutTape P k T)

theorem along_safe (C : Cut P k S) (A : AlongSafe H P k S)
    {ys : List ℕ} (Y : ys ∈ front H (cutTape P k S)) :
    cutProject P k S.length ys ∈ front H P := by
  induction S using List.reverseRecOn generalizing ys with
  | nil =>
    rw [cut_empty C] at Y
    rw [List.length_nil,cut_proj_empty (((exact_front H).mp Y).1.length)]
    exact Y
  | append_singleton T x IH =>
    have C0 := cut_prefix C
    obtain ⟨_,E⟩ := next_atomic C
    rw [←E] at Y
    have Z := A T x [] (by simp) ys Y
    have A0 : AlongSafe H P k T := by
      intro V y U Q ys K
      exact A V y (U++[x]) (by simp [Q,List.append_assoc]) ys K
    have F := IH C0 A0 Z
    rw [project_snoc C0] at F
    simpa only [List.length_append,List.length_singleton] using F

theorem full_of_along (s : Step P k) (H : Leveled) (A : AlongSafe H P k (ask P k)) :
    Descends H P k := by
  have C : Cut P k (ask P k) := ⟨s.valid,s.fit,s.suit,s.gap.1,s.gap.2⟩
  have E : cutTape P k (ask P k) = target P k := (cut_shape C).trans s.shape.symm
  intro y Y
  exact along_safe C A (E.symm ▸ Y)

/-- A failed full reverse projection forces failure at one actual
singleton insertion in its sorted chain, after a valid prefix of
partial insertions. This is not the stronger assertion that the
selected singleton is itself a full completion. -/
theorem failure_localizes (s : Step P k) (H : Leveled) (F : ¬ Descends H P k) :
    ∃ T x U, ask P k = (T++[x])++U ∧
      Cut (cutTape P k T) (k+T.length) [x] ∧
      ∃ y ∈ front H (cutTape (cutTape P k T) (k+T.length) [x]),
        cutProject (cutTape P k T) (k+T.length) 1 y ∉ front H (cutTape P k T) := by
  classical
  have N : ¬ AlongSafe H P k (ask P k) := fun A => F (full_of_along s H A)
  unfold AlongSafe at N
  push Not at N
  obtain ⟨T,x,U,E,y,Y,Z⟩ := N
  have A : Cut P k (T++[x]) := ⟨s.valid,s.fit,s.suit,
    (List.pairwise_append.mp (E ▸ s.gap.1)).1,
    fun t M => s.gap.2 t (E.symm ▸ List.mem_append_left _ M)⟩
  exact ⟨T,x,U,E,(next_atomic A).1,y,Y,Z⟩

/-- The localization can preserve the original projected chart of
the given counterexample. Work backwards through its actual labels:
stop at the first nonminimal prefix, rather than choosing another
counterexample from a wider pool. -/
theorem local_witness {S : Row} (C : Cut P k S) {ys : List ℕ}
    (Y : ys ∈ front H (cutTape P k S)) (No : cutProject P k S.length ys ∉ front H P) :
    ∃ T x U, S = (T++[x])++U ∧
      Cut (cutTape P k T) (k+T.length) [x] ∧
      ∃ z ∈ front H (cutTape (cutTape P k T) (k+T.length) [x]),
        cutProject (cutTape P k T) (k+T.length) 1 z ∉ front H (cutTape P k T) ∧
        cutProject P k (T.length+1) z = cutProject P k S.length ys := by
  classical
  induction S using List.reverseRecOn generalizing ys with
  | nil =>
    rw [cut_empty C] at Y
    have Eq := cut_proj_empty (P:=P) (k:=k) (((exact_front H).mp Y).1.length)
    exact (No (by rw [List.length_nil,Eq]; exact Y)).elim
  | append_singleton T x IH =>
    have C0 := cut_prefix C
    obtain ⟨C1,E⟩ := next_atomic C
    rw [←E] at Y
    let old := cutProject (cutTape P k T) (k+T.length) 1 ys
    by_cases Good : old ∈ front H (cutTape P k T)
    · have Bad : cutProject P k T.length old ∉ front H P := by
        intro A
        exact No (by simpa only [old,project_snoc C0,List.length_append,List.length_singleton] using A)
      obtain ⟨V,b,U,Q,Pc,z,Z,Nz,R⟩ := IH C0 Good Bad
      refine ⟨V,b,U++[x],by rw [Q,List.append_assoc],Pc,z,Z,Nz,?_⟩
      rw [R]
      change cutProject P k T.length (cutProject (cutTape P k T) (k+T.length) 1 ys) = _
      rw [project_snoc C0,List.length_append,List.length_singleton]
    · exact ⟨T,x,[],by simp,C1,ys,Y,Good,by simp⟩

#print axioms local_witness

#print axioms project_snoc
#print axioms along_safe
#print axioms failure_localizes

end LogicUnity.CrossRepo.DotWitnessReverseAtomicVerdict

