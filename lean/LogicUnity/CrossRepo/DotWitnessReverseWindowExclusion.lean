import LogicUnity.CrossRepo.DotWitnessReverseChartTranslation
import LogicUnity.CrossRepo.DotWitnessReverseAtomicExact

namespace LogicUnity.CrossRepo.DotWitnessReverseWindowExclusion

open LogicUnity.TrackA.Raw AppDyadicCritical
open RawBLPWellFormed RealizeCompletion RealizeTapeRecognition RealizeTapePointwise RoadmapFront
open DotWitnessReversePartialCut DotWitnessReverseChartTranslation

variable {P : Pat} {k : ℕ} {S : Row}

private theorem read_le {xs : List ℕ} (S : xs.Pairwise (·<·))
    {i j : ℕ} (IJ : i ≤ j) (J : j < xs.length) : read xs i ≤ read xs j := by
  rcases IJ.eq_or_lt with rfl|L
  · exact le_rfl
  · exact (read_lt S L J).le

/-- No singleton or full partial lift can leave a numerical interval
that contains the retained old endpoints. -/
theorem retained_band (C : Cut P k S) {ys : List ℕ} (Y : Admitted (cutTape P k S) ys)
    {p q : ℕ} (B : ∀ i∈cutProject P k S.length ys, p ≤ i ∧ i < q) :
    ∀ i∈ys, p ≤ i ∧ i < q := by
  have Len : ys.length=P.length+S.length+2 := Y.length.trans
    (congrArg (·+2) (cut_valid C).2)
  have Hi : k+1 < P.length+1 := by have := C.fit; omega
  have E0 : read (cutProject P k S.length ys) 0=read ys 0 := by
    rw [show read (cutProject P k S.length ys) 0 = (read ys ∘ bump (k+1) S.length) 0
      by exact read_sample (by omega : 0 < P.length+2)]
    simp [bump]
  have E1 : read (cutProject P k S.length ys) (P.length+1) = read ys (ys.length-1) := by
    rw [show read (cutProject P k S.length ys) (P.length+1) =
      (read ys ∘ bump (k+1) S.length) (P.length+1) by exact read_sample (by omega)]
    simp only [Function.comp_apply,bump,Hi,if_true]
    rw [Len,show P.length+S.length+2-1=P.length+1+S.length by omega]
  have B0 : p ≤ read ys 0 := by
    rw [←E0]
    have Q : 0 < (cutProject P k S.length ys).length := by simp [cutProject,sample]
    rw [read_pos Q]
    exact (B _ (List.getElem_mem _)).1
  have B1 : read ys (ys.length-1) < q := by
    rw [←E1]
    have Q : P.length+1 < (cutProject P k S.length ys).length := by simp [cutProject,sample]
    rw [read_pos Q]
    exact (B _ (List.getElem_mem _)).2
  intro j J
  obtain ⟨i,IL,rfl⟩ := List.mem_iff_getElem.mp J
  rw [←read_pos IL]
  exact ⟨B0.trans (read_le Y.sorted (Nat.zero_le i) IL),
    (read_le Y.sorted (by omega) (by omega : ys.length-1 < ys.length)).trans_lt B1⟩

/-- A genuine reverse-projection obstruction cannot be a chart
wholly confined to a positive aligned dyadic block: the completed
chart would fit there too and could be lowered all at once. -/
theorem minimal_projection_exits (C : Cut P k S) {p n : ℕ} (AP : 0 < p) (D : 2^n ∣ p)
    {ys : List ℕ} (Y : MinimalChart (cutTape P k S) ys) :
    ∃ i∈cutProject P k S.length ys, i < p ∨ p+2^n ≤ i := by
  classical
  by_contra! No
  obtain ⟨i,I,L⟩ := minimal_exits_aligned AP D Y
  have B := retained_band C Y.1 No i I
  omega

#print axioms retained_band
#print axioms minimal_projection_exits

end LogicUnity.CrossRepo.DotWitnessReverseWindowExclusion

