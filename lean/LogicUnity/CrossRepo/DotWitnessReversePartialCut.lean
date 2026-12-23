import LogicUnity.CrossRepo.DotWitnessReverseAtomicRaw
import LogicUnity.CrossRepo.RealizeCompletionProjection

namespace LogicUnity.CrossRepo.DotWitnessReversePartialCut

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RealizeCompletion
open RealizeTapeRecognition
open DotWitnessReverseAtomicRaw

universe u

structure Cut (P : Pat) (k : ℕ) (S : Row) : Prop where
  valid : Valid P
  fit : k<P.length
  suit : suitable P[k].1=true
  ord : Increasing S
  window : ∀ t∈S, gapLo P[k]<t ∧ t<gapHi P[k]

variable {P : Pat} {k : ℕ} {S : Row}

def cutTape (P : Pat) (k : ℕ) (S : Row) :=
  P.take k ++ compBlock (P.getD k ([],0)) (k+1) S ++
    (P.drop (k+1)).map (laterRow (k+1) S.length)

def cutProject (P : Pat) (k n : ℕ) (ys : List ℕ) :=
  sample (P.length+2) (read ys ∘ bump (k+1) n)

theorem cut_shape (C : Cut P k S) : cutTape P k S =
    P.take k ++ compBlock (P[k]'C.fit) (k+1) S ++ (P.drop (k+1)).map (laterRow (k+1) S.length) := by
  rw [cutTape,List.getD_eq_getElem _ _ C.fit]

theorem cut_valid (C : Cut P k S) :
    Valid (cutTape P k S) ∧ (cutTape P k S).length=P.length+S.length := by
  have K := splice_valid C.valid (i:=k+1) (by omega) C.fit (P[k]'C.fit)
    (by simp) C.suit C.ord C.window
  exact ⟨by simpa only [cut_shape C,Nat.add_sub_cancel] using K.1,
    by simpa only [cut_shape C,Nat.add_sub_cancel] using K.2.2⟩

theorem cut_pull {α : Type u} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
    (C : Cut P k S) {ψ : ℕ→α} (H : Supported E (cutTape P k S) ψ) :
    Supported E P (ψ ∘ bump (k+1) S.length) := by
  let θ := ψ ∘ bump (k+1) S.length
  have last : finalRow (P[k]'C.fit) (k+1) S ∈ cutTape P k S := by
    rw [cut_shape C,block_split]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_singleton_self _)))
  obtain ⟨w,W⟩ := H _ last
  have A := (recover (C.valid.rows k C.fit) C.suit C.ord C.window W).1
  intro r M
  obtain ⟨j,J,rfl⟩ := List.mem_iff_getElem.mp M
  rcases lt_trichotomy j k with L|rfl|L
  · have K : P[j] ∈ P.take k :=
      List.mem_iff_getElem.mpr ⟨j,by simp [J,L],List.getElem_take⟩
    have Q : P[j] ∈ cutTape P k S := by
      rw [cut_shape C]
      exact List.mem_append_left _ (List.mem_append_left _ K)
    have E1 : P[j].1.map θ = P[j].1.map ψ := by
      apply List.map_congr_left
      intro x X
      have U := (C.valid.rows j J).entry_le X
      have F : ¬k+1<x := by omega
      simp [θ,bump,F]
    change ∃ w, RowActs E w (P[j].1.map θ) _
    rw [E1]
    exact H _ Q
  · exact ⟨w,A⟩
  · have K : P[j]∈P.drop (k+1) := by
      apply List.mem_iff_getElem.mpr
      refine ⟨j-(k+1),by simp only [List.length_drop];omega,?_⟩
      rw [List.getElem_drop]
      congr 1
      omega
    have Q : laterRow (k+1) S.length P[j]∈cutTape P k S := by
      rw [cut_shape C]
      exact List.mem_append_right _ (List.mem_map_of_mem K)
    simpa only [laterRow,List.map_map] using H _ Q

/-- Partial completion projects admitted charts, without claiming
that the partial request list was a full predecessor sweep. -/
theorem cut_projected (H : Leveled) (C : Cut P k S)
    {ys : List ℕ} (Y : Admitted (cutTape P k S) ys) :
    Admitted P (cutProject P k S.length ys) := by
  have A := (supported_iff H).mp Y
  refine sampled C.valid ?_ (cut_pull C A.2.2.2)
  intro i j L J
  have M := bump_increasing (k+1) S.length L
  have Len := (cut_valid C).2
  have B : bump (k+1) S.length j < ys.length := by
    rw [Y.length,Len]
    unfold bump
    split <;> omega
  simp only [Function.comp_apply,RealizeTapeRecognition.read,List.getD_eq_getElem _ _ B,
    List.getD_eq_getElem _ _ (M.trans B)]
  exact List.pairwise_iff_getElem.mp Y.sorted _ _ _ _ M

#print axioms cut_valid
#print axioms cut_projected

end LogicUnity.CrossRepo.DotWitnessReversePartialCut

