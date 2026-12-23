import LogicUnity.CrossRepo.DotRankWidthCompressionRegisters
import LogicUnity.CrossRepo.RawFrozenSuffixMoves
import LogicUnity.CrossRepo.DotRankWidthCompressionFrozen

namespace LogicUnity.CrossRepo.DotRankWidthCompressionFamily
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawStableCopy
open LogicUnity.Lanes.AstraA2 RawFrozenSuffixCopy
open BOPath.Above.Product
open DotRankWidthCompressionRegisters DotRankWidthCompressionExternal

def link (i : ℕ) : Row×ℕ := ([0,1,2,i-1,i,i+1],3)
def links (a n : ℕ) : Pat := (List.range' a n).map link
def source (k : ℕ) : Row×ℕ := (List.range' 3 (k+2),(k+1)/2)
def target (k : ℕ) : Row×ℕ := (List.range' (k+3) (k+2),(k+1)/2)
def early (k : ℕ) : Pat := stem++links 4 (k-1)
def preTape (k : ℕ) : Pat := (early k++[source k])++links (k+4) (k-1)
def input (k : ℕ) : Pat := preTape k++[wideRow k]
def child (k : ℕ) : Pat := preTape k++[target k]

private theorem rangeD {a n i : ℕ} (H : i<n) :
    (List.range' a n).getD i 0=a+i := by
  rw [List.getD_eq_getElem _ _ (by simpa using H)]
  simp

private theorem link_at {i : ℕ} (H : 4 ≤ i) : RowAt i (link i) := by
  refine ⟨?_,by simp [link],?_,?_,by simp [link,StepAllowed]⟩
  · simp [link,Increasing,List.pairwise_cons]; omega
  · simp [link,fromEnd]
  · simp [link,fromEnd]

private theorem valid_links {P : Pat} (V : Valid P) (L : 4≤P.length+1) (n : ℕ) :
    Valid (P++links (P.length+1) n) := by
  induction n with
  | zero => simpa [links] using V
  | succ n IH =>
    rw [links,List.range'_concat,List.map_append,List.map_singleton,←List.append_assoc]
    apply valid_snoc IH
    simp only [links,List.length_append,List.length_map,List.length_range',Nat.one_mul]
    convert link_at (show 4≤P.length+1+n by omega) using 1 <;> omega

theorem early_len {k : ℕ} (H : 2≤k) : (early k).length=k+2 := by
  simp [early,links,stem,BOPath.Above.leaf,base]
  omega

private theorem stem_valid : Valid stem := valid_iff_syntax.mpr (by decide)

theorem early_valid (k : ℕ) : Valid (early k) := by
  exact valid_links stem_valid (by decide) _

private theorem source_at {k : ℕ} (H : 2≤k) : RowAt (k+3) (source k) := by
  refine ⟨List.pairwise_lt_range',by simp [source];omega,?_,?_,?_⟩
  · simp only [source,fromEnd,List.length_range']
    rw [rangeD (by omega)];omega
  · simp only [source,fromEnd,List.length_range']
    rw [rangeD (by omega)];omega
  · simp [source,StepAllowed];omega

theorem pre_len {k : ℕ} (H : 2≤k) : (preTape k).length=2*k+2 := by
  simp only [preTape,List.length_append,List.length_singleton,early_len H,links,List.length_map,List.length_range']
  omega

theorem pre_valid {k : ℕ} (H : 2≤k) : Valid (preTape k) := by
  have V := valid_snoc (early_valid k) (by rw [early_len H];exact source_at H)
  have L : (early k++[source k]).length+1=k+4 := by simp [early_len H]
  simpa only [L,preTape] using valid_links V (by omega : 4≤(early k++[source k]).length+1) (k-1)

theorem input_valid {k : ℕ} (H : 2≤k) : Valid (input k) := by
  apply valid_snoc (pre_valid H)
  rw [pre_len H]
  exact wide_at H

private theorem row_local_range {P : Pat} (V : Valid P) {a n l i : ℕ}
    (T : RowAt i (List.range' a n,l)) (U : i≤P.length) (S : suitable (List.range' a n)=true) :
    Local P (List.range' a n,l) := by
  have L := T.step_pos
  have F := T.step_fits
  change 0<l at L
  change l+2 ≤ (List.range' a n).length at F
  rw [List.length_range'] at F
  have Hi : (List.range' a n).getD l 0=a+l := rangeD (by omega)
  have Lo : (List.range' a n).getD (l-1) 0=a+(l-1) := rangeD (by omega)
  have Ti : a+l ≤ i := by
    have D := T.own
    simp only [fromEnd,List.length_range'] at D
    rw [rangeD (by omega)] at D
    omega
  unfold Local
  simp only [Hi,Lo]
  right
  have P' := predecessor_lt V (show 0<a+l by omega) (Ti.trans U)
  exact ⟨by omega,by change predecessor P (a+l)≤a+(l-1);omega⟩

private theorem local_links {a n : ℕ} {r : Row×ℕ} (M : r∈links a n) :
    suitable r.1=false := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp M
  simp [link,suitable]

private theorem local_stem {P : Pat} (V : Valid P) (M : stem<+:P) :
    ∀ r∈stem,suitable r.1=true → Local P r := by
  intro r R S
  have E : r=([0,1,2,3,4],2) := by
    simp [stem,base,BOPath.Above.leaf,nodeRow,suitable] at R
    rcases R with rfl|rfl|rfl <;> simp [suitable] at S ⊢
  subst r
  change 2≤1 ∨ (2-1<P.length ∧ fromEnd (P.getD (2-1) ([],0)).1 3≤1)
  have L : 1<P.length := by have := M.length_le; change 3≤P.length at this;omega
  right
  refine ⟨L,?_⟩
  have T := predecessor_lt V (by decide : 0<2) (by omega : 2≤P.length)
  change predecessor P 2≤1
  omega

theorem input_stable {k : ℕ} (H : 2≤k) : Stable (input k) := by
  have V := input_valid H
  apply stable_of_local
  intro r M S
  simp only [input,preTape,early,List.mem_append,List.mem_singleton] at M
  rcases M with (((M|M)|rfl)|M)|rfl
  · exact local_stem V ((List.prefix_append ..).trans ((List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..)))) r M S
  · rw [local_links M] at S; contradiction
  · exact row_local_range V (source_at H) (by simp [input,pre_len H];omega) S
  · rw [local_links M] at S; contradiction
  · simp [wideRow,suitable] at S

theorem copy_family {k : ℕ} (H : 2≤k) : copied (input k)=some (child k) := by
  have L := pre_len H
  have E := wide_cuts H
  have A : (wideRow k).1.length=2*k+2 := by simp [wideRow]
  have Z : spanRows (input k) (wideRow k)=[source k] := by
    unfold spanRows
    rw [E.1,E.2,show k+4-(k+3)=1 by omega,show k+3-1=(early k).length by rw [early_len H];omega]
    simp [input,preTape,List.append_assoc]
  have T : ap (source k).1 (wideRow k).1 (wideRow k).2=some (target k).1 := by
    unfold ap
    have C : ¬((wideRow k).1.length < (wideRow k).2+2 ∨ fromEnd (wideRow k).1 ((wideRow k).2+2)=0) := by
      change ¬((wideRow k).1.length<k+2 ∨ cutLo (wideRow k)=0)
      rw [A,E.1]
      omega
    rw [if_neg C]
    exact move_source H
  unfold input
  rw [show wideRow k=(List.range' 3 (2*k+2),k) by rfl,copied_concat (by omega)]
  change (if (wideRow k).1.length<(wideRow k).2+2 ∨ cutLo (wideRow k)<1 then none else
      (optMap (remap (wideRow k)) (spanRows (input k) (wideRow k))).map
      ((input k).dropLast++·))=_
  rw [if_neg (by rw [E.1,A];change ¬(2*k+2<k+2 ∨ k+3<1);omega),Z]
  simp only [optMap,remap,T,Option.map_some,input,List.dropLast_concat,child]
  rfl

theorem child_valid {k : ℕ} (H : 2≤k) : Valid (child k) :=
  copied_valid (input_valid H) (copy_family H)

private theorem target_at {k : ℕ} (H : 2≤k) : RowAt (2*k+3) (target k) := by
  refine ⟨List.pairwise_lt_range',by simp [target];omega,?_,?_,?_⟩
  · simp only [target,fromEnd,List.length_range']
    rw [rangeD (by omega)];omega
  · simp only [target,fromEnd,List.length_range']
    rw [rangeD (by omega)];omega
  · simp [target,StepAllowed];omega

theorem child_stable {k : ℕ} (H : 2≤k) : Stable (child k) := by
  have V := child_valid H
  apply stable_of_local
  intro r M S
  simp only [child,preTape,early,List.mem_append,List.mem_singleton] at M
  rcases M with (((M|M)|rfl)|M)|rfl
  · exact local_stem V ((List.prefix_append ..).trans ((List.prefix_append ..).trans ((List.prefix_append ..).trans (List.prefix_append ..)))) r M S
  · rw [local_links M] at S; contradiction
  · exact row_local_range V (source_at H) (by simp [child,pre_len H];omega) S
  · rw [local_links M] at S; contradiction
  · exact row_local_range V (target_at H) (by simp [child,pre_len H]) S

theorem actual_M {k : ℕ} (H : 2≤k) :
    case (input k)=.M ∧ M (input k)=some (child k) := by
  constructor
  · unfold case
    rw [if_neg (by simp [input,pre_len H]),copy_family H,if_neg (by simp)]
    unfold input
    rw [show wideRow k=(List.range' 3 (2*k+2),k) by rfl,
      kind_concat (by rw [pre_len H];omega)]
    simp [List.length_range',List.range'_succ]
  · rw [M,copy_family H,Option.map_some]
    have F := finish_before_cut (D:=[]) (child_stable H) (is:=schedule (child k)) (fun _=>schedule_hit)
    simpa only [List.append_nil,finish,schedule] using congrArg some F

theorem actual_obstruction {k n : ℕ} (H : 2≤k) (N : 4≤n) (B : n/2≤k) :
    Valid (input k) ∧ Stable (input k) ∧ case (input k)=.M ∧ M (input k)=some (child k) ∧
      ¬ ExternalPath n (regs k) (imageRegs k) :=
  ⟨input_valid H,input_stable H,(actual_M H).1,(actual_M H).2,no_fixed_external H N B⟩

theorem no_frozen_replay {k n : ℕ} (H : 2≤k) (N : 4≤n) (B : n/2≤k) :
    ¬ DotRankWidthCompressionFrozen.SuffixPath n (2*k+2) (regs k) (imageRegs k) := by
  intro S
  have G : ∀ y∈imageRegs k, y≤2*k+2 := by
    intro y Y
    obtain ⟨j,J,rfl⟩ := List.mem_range'.mp Y
    omega
  exact no_fixed_external H N B (DotRankWidthCompressionFrozen.suffix_external S G).2

#print axioms no_frozen_replay
#print axioms input_valid
#print axioms input_stable
#print axioms copy_family
#print axioms actual_M
#print axioms actual_obstruction
end LogicUnity.CrossRepo.DotRankWidthCompressionFamily
