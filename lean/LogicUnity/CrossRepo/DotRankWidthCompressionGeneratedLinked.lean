import LogicUnity.CrossRepo.DotRankWidthCompressionGenerated
import LogicUnity.CrossRepo.RankLinkedStable

namespace LogicUnity.CrossRepo.DotRankWidthCompressionGeneratedLinked
open LogicUnity.TrackA.Raw RawBLPWellFormed RawStableCopy RawMacroLeaves
open LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6.BlockAmplification
open BOPath.Above.Product ClaudeRank2Linked ClaudeRank2Sum
open DotRankWidthCompressionGenerated
open DotRankWidthUpperLive (drive)
open LogicUnity.Lanes.AstraA2
open DotRankWidthCompressionLiveBound DotRankWidthCompressionPrune DotRankWidthCompressionNecessary

private theorem cut_shift {r : Row×ℕ} {i : ℕ} (V : RowAt i r) (N : r.1.length≠3) :
    cutLo (la r)=cutLo r+3 ∧ cutHi (la r)=cutHi r+3 := by
  rw [la_long N]
  constructor
  · unfold cutLo
    exact fromEnd_map up r.1 (by omega) V.step_fits
  · unfold cutHi
    exact fromEnd_map up r.1 (by omega) (by have := V.step_fits;omega)

theorem span_lam {D : Pat} {r : Row×ℕ} {i : ℕ} (V : RowAt i r) (N : r.1.length≠3) :
    spanRows (lam (D++[r])) (la r)=(spanRows (D++[r]) r).map la := by
  have C := cut_shift V N
  have P := cut_pos V N
  change 0<cutLo r at P
  unfold spanRows
  rw [C.1,C.2,List.map_take,List.map_drop]
  unfold lam
  rw [List.drop_append,List.drop_of_length_le (by rw [ClaudeRank2Linked.stem_len];omega),ClaudeRank2Linked.stem_len,List.nil_append]
  rw [show cutHi r+3-(cutLo r+3)=cutHi r-cutLo r by omega,
    show cutLo r+3-1-3=cutLo r-1 by omega]

theorem bank_native (a i : ℕ) : la (bankRow a i)=nodeRow (a+3) (i+3) := by
  rw [la_short rfl]
  simp [bankRow,nodeRow,up]

private theorem generated_cut (n : ℕ) :
    cutLo (wide n)=4+n ∧ cutHi (wide n)=b n+1 := by
  have E : (wide n).1.length=7+2*n := by simp [wide];omega
  have L : (wide n).2=n+3 := rfl
  have Shape : (wide n).1 = ([0,1]++List.range' 4 (n+1))++([b n+1,b n+2]++List.range' (b n+3) (n+2)) := by simp [wide,List.append_assoc]
  unfold cutLo cutHi fromEnd
  rw [E,L,show 7+2*n-(n+3+2)=2+n by omega,show 7+2*n-(n+3+1)=2+(n+1) by omega,Shape]
  constructor
  · change (([0,1]++List.range' 4 (n+1))++([b n+1,b n+2]++List.range' (b n+3) (n+2))).getD (2+n) 0=_
    rw [List.getD_append _ _ _ _ (by simp;omega)]
    rw [List.getD_append_right _ _ _ _ (by simp),show 2+n-([0,1] : Row).length=n by simp]
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_range']
    simp
  · change (([0,1]++List.range' 4 (n+1))++([b n+1,b n+2]++List.range' (b n+3) (n+2))).getD (2+(n+1)) 0=_
    rw [show 2+(n+1)=([0,1]++List.range' 4 (n+1) : Row).length by simp;omega,
      List.getD_append_right _ _ _ _ le_rfl,Nat.sub_self]
    rfl

/-- Every earlier alias is still an external register after taking
the standard linked copy. Each donor bank row is now a native link. -/
theorem linked_live_spike {n : ℕ} {D : Pat}
    (E : child (n+1)=D++[wide (n+1)]) :
    n+1≤(liveExternal (lam D) (la (wide (n+1)))).toFinset.card := by
  let j := n+1
  have CV := M_valid (input_valid j) (move j)
  have V : RowAt (D.length+1) (wide j) := by
    rw [E] at CV
    simpa using CV.rows D.length (by simp)
  have F : (wide j).1.length≠3 := by simp [wide];omega
  have S := span_lam (D:=D) V F
  rw [lam_snoc,←E,span_succ n] at S
  have C := cut_shift V F
  have WideHead : (la (wide j)).1.headD 0=3 := by rw [la_long F];rfl
  have Lo : cutLo (wide j)=4+j := (generated_cut j).1
  have Sub : (List.range' 7 (n+1)).toFinset ⊆ (liveExternal (lam D) (la (wide j))).toFinset := by
    intro x X
    obtain ⟨k,K,rfl⟩ := List.mem_range'.mp (List.mem_toFinset.mp X)
    apply List.mem_toFinset.mpr
    unfold liveExternal liveNames
    rw [S]
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_flatMap.mpr
      let t := bankRow (4+k) (5+j+k)
      have M : t∈bank j := List.mem_map.mpr ⟨k,List.mem_range.mpr (by unfold j;omega),rfl⟩
      refine ⟨la t,List.mem_map.mpr ⟨t,List.mem_append_left _ (List.mem_append_right _ M),rfl⟩,?_⟩
      rw [show la t=nodeRow (4+k+3) (5+j+k+3) from bank_native _ _]
      simp [nodeRow,show 4+k+3≠0 by omega,Nat.one_mul]
      omega
    · rw [decide_eq_true_eq,WideHead,C.1,Lo]
      unfold j
      constructor <;> omega
  have Card := Finset.card_le_card Sub
  have Nd : (List.range' 7 (n+1)).Nodup := (show RawOrderedCopy.Increasing (List.range' 7 (n+1)) from List.pairwise_lt_range').nodup
  simpa only [List.toFinset_card_of_nodup Nd,List.length_range'] using Card

/-- The entire generator has a linked initial tape of width six. Its one
actual M child has arbitrarily many live named registers, in a span that
contains native link rows reading the aliases. Its next ordinary copy is
defined, and every same-cut same-copy replacement needs arbitrarily
large width. If all linked width-six tapes are ranked, so are these
particular narrow generators and their descendants. -/
theorem linked_generated (w : ℕ) :
    ∃ U D r T, Linked U ∧ Valid (stem++U) ∧ Stable (stem++U) ∧
      (∀ t∈stem++U,t.1.length≤6) ∧ case (stem++U)=.M ∧
      M (stem++U)=some (D++[r]) ∧ copied (D++[r])=some T ∧
      w<(liveExternal D r).toFinset.card ∧
      (LinkedRankedAt 6 → Ranked (stem++U)) := by
  let j := w+1
  let U := (input j).map la
  have E : stem++U=lam (input j) := rfl
  obtain ⟨D,HD⟩ := child_last j
  have V := M_valid (input_valid j) (move j)
  have B : 2≤D.length := by
    have H : before j<+:child j := List.prefix_append ..
    have L := H.length_le
    rw [HD,before_len,List.length_append,List.length_singleton] at L
    unfold b at L
    omega
  have M : M (lam (input j))=some (lam (child j)) := by
    rw [input,M_up (input_valid j) (by rw [before_len];unfold b;omega) (by simp [drive]),←input,move j]
    rfl
  obtain ⟨T,CT⟩ := wide_copyable_succ w
  have C : copied (lam (child j))=some (lam T) := by
    have V' : Valid (D++[wide j]) := HD ▸ V
    rw [HD,copied_up V' B (by simp [wide];omega),←HD,CT]
    rfl
  have K : case (lam (input j))=.M := by
    have V' := input_valid j
    have copy := copied_up V' (by rw [before_len];unfold b;omega) (by simp [drive])
    rw [←input,copy_input j] at copy
    rw [input,lam_snoc]
    apply high_case_M (lam_valid (before_valid j)) _ (by simpa only [input,lam_snoc,Option.map_some] using copy)
    rw [la_long (by simp [drive])]
    change 3≤6
    decide
  have LL : Linked U := lam_linked (input_valid j)
  have VV : Valid (stem++U) := E.symm ▸ lam_valid (input_valid j)
  have SS : Stable (stem++U) := E.symm ▸ lam_stable (input_valid j) (input_stable j)
  have WW : ∀ t∈stem++U,t.1.length≤6 := E.symm ▸ lam_width (by decide) (input_width j)
  refine ⟨U,lam D,la (wide j),lam T,LL,VV,SS,WW,E.symm ▸ K,?_,?_,?_,?_⟩
  · rw [E,←lam_snoc,←HD]
    exact M
  · rw [←lam_snoc,←HD]
    exact C
  · exact (Nat.lt_succ_self _).trans_le (linked_live_spike HD)
  · intro H
    exact H U LL VV SS WW

#print axioms span_lam
#print axioms bank_native
#print axioms linked_live_spike
#print axioms linked_generated
end LogicUnity.CrossRepo.DotRankWidthCompressionGeneratedLinked
