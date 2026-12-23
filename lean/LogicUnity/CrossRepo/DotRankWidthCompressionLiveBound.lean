import LogicUnity.CrossRepo.DotRankWidthCompressionPruneBound

namespace LogicUnity.CrossRepo.DotRankWidthCompressionLiveBound
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawStableFrontier
open LogicUnity.Lanes.AstraA2
open DotRankWidthCompressionColumns DotRankWidthCompressionPrune DotRankWidthCompressionPruneBound

def liveExternal (P : Pat) (r : Row×ℕ) : Row :=
  (liveNames (P++[r]) r).filter (fun x=>r.1.headD 0≤x ∧ x<cutLo r)

theorem source_external {A : Pairs} {J : Row} {i : ℕ} {q : ℕ×ℕ}
    (V : RowAt i (rig A J i)) (M : q∈A) :
    (rig A J i).1.headD 0≤q.1 ∧ q.1<cutLo (rig A J i) := by
  have X : q.1∈lefts A := List.mem_map.mpr ⟨q,M,rfl⟩
  rw [←rig_left A J i] at X
  obtain ⟨j,Jj,E⟩ := List.getElem_of_mem X
  simp only [rig_len,rig_step,show 2*A.length+J.length+2-(A.length+J.length+2)=A.length by omega,
    List.length_take] at Jj E
  have JA : j<A.length := by omega
  have I : j<(rig A J i).1.length := by simp;omega
  have F : (rig A J i).1[j]=q.1 := by simpa only [List.getElem_take] using E
  have C : cutLo (rig A J i)=(rig A J i).1[A.length]'(by simp;omega) := by
    unfold cutLo fromEnd
    have K : (rig A J i).1.length-((rig A J i).2+2)=A.length := by simp;omega
    rw [K]
    exact List.getD_eq_getElem _ _ _
  constructor
  · rw [head_getD,List.getD_eq_getElem _ _ (by simp),←F]
    rcases Nat.eq_zero_or_pos j with rfl|H
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp V.increasing _ _ _ _ H).le
  · rw [C,←F]
    exact List.pairwise_iff_getElem.mp V.increasing _ _ _ _ JA

theorem external_selection {P : Pat} {A : Pairs} {J : Row} {i : ℕ}
    (V : RowAt i (rig A J i)) :
    selectPairs A (liveNames (P++[rig A J i]) (rig A J i)) =
      selectPairs A (liveExternal P (rig A J i)) := by
  unfold selectPairs
  congr 1
  apply List.filter_congr
  intro q M
  have H := source_external V (List.mem_of_mem_drop M)
  apply Bool.eq_iff_iff.mpr
  simp only [liveExternal,List.mem_filter,decide_eq_true_eq,H.1,H.2,and_true,and_self]

/-- Actual terminal high-row compression. The width of its replacement
is bounded by twice the number of distinct live external names plus
eight, not by the old width or the size of the donor interval.

The entire copied tape and therefore the entire M child are identical,
and the stable raw rank is preserved in both directions. -/
theorem terminal_compress {P Q : Pat} {r : Row×ℕ}
    (VP : Valid P) (V : RowAt (P.length+1) r)
    (ST : Stable (P++[r])) (High : 3≤r.1.headD 0)
    (C : copied (P++[r])=some Q) :
    ∃ s : Row×ℕ, RowAt (P.length+1) s ∧ Stable (P++[s]) ∧
        s.1.length≤2*(liveExternal P r).toFinset.card+8 ∧
        copied (P++[s])=some Q ∧ M (P++[s])=M (P++[r]) ∧
        (∀ b : Ordinal.{0}, HasRankRaw (P++[s]) b ↔ HasRankRaw (P++[r]) b) := by
  obtain ⟨A,J,N,T,E⟩ := as_rig V
  subst r
  by_cases H : 2≤A.length
  · let r := rig A J (P.length+1)
    let live := liveNames (P++[r]) r
    let s := rig (selectPairs A live) J (P.length+1)
    have U : RowAt (P.length+1) s := selected_row H T V
    have K : copied (P++[s])=some Q := selected_copy VP H T V C
    have B : s.1.length≤2*(liveExternal P r).toFinset.card+8 := by
      change (rig (selectPairs A live) J (P.length+1)).1.length≤_
      rw [external_selection V]
      exact width_selected H T V _
    refine ⟨s,U,selected_stable VP H T V ST,B,K,?_,?_⟩
    · unfold M
      rw [K,C]
    · intro b
      exact (selected_rank (b:=b) VP H T V High C).symm
  · refine ⟨rig A J (P.length+1),V,ST,?_,C,rfl,fun _=>Iff.rfl⟩
    rw [rig_len]
    omega

#print axioms source_external
#print axioms external_selection
#print axioms terminal_compress
end LogicUnity.CrossRepo.DotRankWidthCompressionLiveBound
