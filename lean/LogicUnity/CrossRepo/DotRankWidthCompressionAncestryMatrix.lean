import LogicUnity.CrossRepo.DotRankWidthCompressionNecessary
import LogicUnity.CrossRepo.DotRankWidthCompressionFamily
import LogicUnity.CrossRepo.RawFrozenSuffixMoves
import LogicUnity.CrossRepo.RawPointerAccessible

namespace LogicUnity.CrossRepo.DotRankWidthCompressionAncestryMatrix
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy
open LogicUnity.Lanes.AstraA2 RawFrozenSuffixCopy RawMacroLeaves RawNodeProjection RawPointerAccessible
open LogicUnity.Lanes.AstraA6.BlockAmplification
open BOPath.Above.Product
open DotRankWidthCompressionColumns DotRankWidthCompressionNecessary
open DotRankWidthCompressionExternal
open DotRankWidthCompressionExternalGeneral (names_capacity)
open DotRankWidthCompressionFamily (early early_len early_valid)

def c (k : ℕ) := k+3
def d (k : ℕ) := 2*k+3
def owner (k : ℕ) := 3*k+4

def edge (x i : ℕ) : Row×ℕ := ([0,1,2,x,i,i+1],3)
def bank (a b n : ℕ) : Pat := (List.range n).map (fun j=>edge (a+j) (b+j))
def donor (k : ℕ) : Pat := bank 3 (c k) k
def pad (k : ℕ) : Pat := bank (d k-1) (d k) (k+1)
def prefixTape (k : ℕ) : Pat := (early k++donor k)++pad k
def pairs (k : ℕ) : Pairs := (List.range k).map (fun j=>(3+j,d k+1+j))
def driver (k : ℕ) : Row×ℕ := rig (pairs k) [c k,d k] (owner k)
def input (k : ℕ) : Pat := prefixTape k++[driver k]
def result (k : ℕ) : Pat := prefixTape k++bank (d k+1) (owner k) k

@[simp] theorem bank_length (a b n : ℕ) : (bank a b n).length=n := by simp [bank]
@[simp] theorem pairs_length (k : ℕ) : (pairs k).length=k := by simp [pairs]
theorem prefix_length {k : ℕ} (H : 2≤k) : (prefixTape k).length=owner k-1 := by
  simp [prefixTape,donor,pad,early_len H,owner];omega

private theorem edge_at {x i : ℕ} (H : 3≤x) (L : x < i) : RowAt i (edge x i) := by
  refine ⟨?_,by change 3≤6;decide,by simp [edge,fromEnd],by simp [edge,fromEnd],by change StepAllowed 6 3;simp [StepAllowed]⟩
  simp [edge,Increasing,List.pairwise_cons];omega

private theorem bank_valid {P : Pat} {a b : ℕ} (VP : Valid P) (B : b=P.length+1)
    (H : 3≤a) (L : a<b) (n : ℕ) : Valid (P++bank a b n) := by
  subst b
  induction n with
  | zero => simpa [bank] using VP
  | succ n IH =>
    unfold bank at *
    rw [List.range_succ,List.map_append,List.map_singleton,←List.append_assoc]
    apply valid_snoc IH
    simp only [List.length_append,List.length_map,List.length_range]
    convert edge_at (show 3≤a+n by omega) (show a+n<P.length+1+n by omega) using 1 <;> omega

private theorem bank_stable {P : Pat} (S : Stable P) (a b n : ℕ) :
    Stable (P++bank a b n) := by
  intro D r M H
  rcases List.mem_append.mp M with old|new
  · simpa only [List.append_assoc] using S (bank a b n++D) r old H
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp new
    simp [edge,suitable] at H

theorem prefix_valid {k : ℕ} (H : 2≤k) : Valid (prefixTape k) := by
  have X : c k=(early k).length+1 := by rw [early_len H];simp [c]
  have V := bank_valid (early_valid k) X (by decide : 3≤3) (by simp [c];omega : 3<c k) k
  have D : d k=(early k++donor k).length+1 := by simp [early_len H,donor,d];omega
  exact bank_valid V D (by unfold d;omega) (by unfold d;omega) (k+1)

theorem prefix_stable {k : ℕ} (H : 2≤k) : Stable (prefixTape k) := by
  have S : Stable stem := stable_of_local (by decide)
  have E : Stable (early k) := by
    unfold early DotRankWidthCompressionFamily.links
    intro D r M Su
    rcases List.mem_append.mp M with L|R
    · simpa only [List.append_assoc] using S _ r L Su
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp R
      simp [DotRankWidthCompressionFamily.link,suitable] at Su
  exact bank_stable (bank_stable E _ _ _) _ _ _


private theorem left_pairs (k : ℕ) : lefts (pairs k)=List.range' 3 k := by
  simp only [lefts,pairs,List.map_map,Function.comp_apply,List.range'_eq_map_range,Nat.add_comm]
  rfl

private theorem right_pairs (k : ℕ) : rights (pairs k)=List.range' (d k+1) k := by
  simp only [rights,pairs,List.map_map,Function.comp_apply,List.range'_eq_map_range,Nat.add_comm]
  rfl

theorem driver_at {k : ℕ} (H : 2≤k) : RowAt (owner k) (driver k) := by
  apply rig_row (by simpa using H) (by simp)
  change Increasing (lefts (pairs k)++([c k,d k]++(rights (pairs k)++[owner k,owner k+1])))
  rw [left_pairs,right_pairs]
  have CD : c k<d k := by unfold c d;omega
  have DO : d k<owner k := by unfold d owner;omega
  have LR : ∀ x∈List.range' 3 k, x<c k := by
    intro x X
    obtain ⟨j,J,rfl⟩ := List.mem_range'.mp X
    unfold c
    omega
  have HR : ∀ x∈List.range' (d k+1) k, d k<x ∧ x<owner k := by
    intro x X
    obtain ⟨j,J,rfl⟩ := List.mem_range'.mp X
    unfold d owner
    omega
  have Mid : ∀ x∈[c k,d k], c k≤x ∧ x≤d k := by
    intro x X
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at X
    rcases X with rfl|rfl <;> omega
  have End : ∀ x∈[owner k,owner k+1], owner k≤x := by
    intro x X
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at X
    rcases X with rfl|rfl <;> omega
  have Z : Increasing (List.range' (d k+1) k++[owner k,owner k+1]) := by
    refine List.pairwise_append.mpr ⟨List.pairwise_lt_range',by simp [Increasing],?_⟩
    intro x X y Y
    exact (HR x X).2.trans_le (End y Y)
  have Y : Increasing ([c k,d k]++(List.range' (d k+1) k++[owner k,owner k+1])) := by
    refine List.pairwise_append.mpr ⟨by simpa [Increasing] using CD,Z,?_⟩
    intro x X y M
    rcases List.mem_append.mp M with R|R
    · exact (Mid x X).2.trans_lt (HR y R).1
    · exact (Mid x X).2.trans_lt (DO.trans_le (End y R))
  refine List.pairwise_append.mpr ⟨List.pairwise_lt_range',Y,?_⟩
  intro x X y M
  rcases List.mem_append.mp M with R|R
  · exact (LR x X).trans_le (Mid y R).1
  · rcases List.mem_append.mp R with W|W
    · exact ((LR x X).trans CD).trans (HR y W).1
    · exact (((LR x X).trans CD).trans DO).trans_le (End y W)

theorem driver_cuts (k : ℕ) : cutLo (driver k)=c k ∧ cutHi (driver k)=d k := by
  unfold driver
  rw [cut_lo,cut_hi]
  exact ⟨rfl,rfl⟩

theorem input_valid {k : ℕ} (H : 2≤k) : Valid (input k) := by
  apply valid_snoc (prefix_valid H)
  have P := prefix_length H
  convert driver_at H using 1 <;> simp [owner] at * <;> omega

theorem input_stable {k : ℕ} (H : 2≤k) : Stable (input k) := by
  apply stable_append_unsuitable (prefix_stable H)
  simp [suitable,driver,rig_len]

theorem donor_entry {k j : ℕ} (H : 2≤k) (J : j<k) :
    apEntry (driver k).1 (driver k).2 (3+j)=some (d k+1+j) :=
  pair_image (driver_at H) (List.mem_map.mpr ⟨j,List.mem_range.mpr J,rfl⟩)

theorem edge_remap {k j : ℕ} (H : 2≤k) (J : j<k) :
    remap (driver k) (edge (3+j) (c k+j)) =
      some (edge (d k+1+j) (owner k+j)) := by
  have V := driver_at H
  have C := driver_cuts k
  have HD : (driver k).1.headD 0=3 := by
    change (lefts (pairs k)++_).headD 0=3
    rw [left_pairs]
    obtain ⟨n,rfl⟩ : ∃ n,k=n+1 := ⟨k-1,by omega⟩
    simp [List.range'_succ]
  have Low : ∀ x<3, apEntry (driver k).1 (driver k).2 x=some x := by
    intro x X
    have B : x≤fromEnd (driver k).1 ((driver k).2+1) := by change x≤cutHi (driver k);rw [C.2];simp [d];omega
    simp only [apEntry,if_neg (not_lt.mpr B),HD,if_pos X]
  have A1 := entry_affine V.increasing V.step_fits (show cutLo (driver k)≤c k+j by rw [C.1];omega)
    (show c k+j≤cutHi (driver k) by rw [C.2];simp [c,d];omega)
  have A2 := entry_affine V.increasing V.step_fits (show cutLo (driver k)≤c k+j+1 by rw [C.1];omega)
    (show c k+j+1≤cutHi (driver k) by rw [C.2];simp [c,d];omega)
  have E1 : apEntry (driver k).1 (driver k).2 (c k+j)=some (owner k+j) := by
    rw [V.own] at A1
    change apEntry (driver k).1 (driver k).2 (c k+j)=some (owner k+(c k+j)-cutLo (driver k)) at A1
    rw [C.1] at A1
    convert A1 using 2 <;> omega
  have E2 : apEntry (driver k).1 (driver k).2 (c k+j+1)=some (owner k+j+1) := by
    rw [V.own] at A2
    change apEntry (driver k).1 (driver k).2 (c k+j+1)=some (owner k+(c k+j+1)-cutLo (driver k)) at A2
    rw [C.1] at A2
    convert A2 using 2 <;> omega
  unfold remap ap
  have D : ¬((driver k).1.length<(driver k).2+2 ∨ fromEnd (driver k).1 ((driver k).2+2)=0) := by
    change ¬((driver k).1.length<(driver k).2+2 ∨ cutLo (driver k)=0)
    have := V.step_fits
    rw [C.1];simp [c];omega
  rw [if_neg D]
  simp only [edge,optMap,Low 0 (by decide),Low 1 (by decide),Low 2 (by decide),
    donor_entry H J,E1,E2,Option.map_some]

theorem donor_span {k : ℕ} (H : 2≤k) : spanRows (input k) (driver k)=donor k := by
  obtain ⟨L,R⟩ := driver_cuts k
  unfold spanRows
  rw [L,R,show c k-1=(early k).length by rw [early_len H];simp [c],
    show d k-c k=k by simp [c,d];omega]
  simp [input,prefixTape,List.append_assoc,donor]



private theorem optMap_map {α β γ : Type} (f : β→Option γ) (g : α→β) (h : α→γ)
    (xs : List α) (K : ∀ x∈xs,f (g x)=some (h x)) :
    optMap f (xs.map g)=some (xs.map h) := by
  induction xs with
  | nil => rfl
  | cons x xs IH =>
    simp only [List.map_cons,optMap,K x (by simp),IH (fun y Y=>K y (List.mem_cons_of_mem _ Y))]

theorem actual_copy {k : ℕ} (H : 2≤k) : copied (input k)=some (result k) := by
  have V := driver_at H
  have Len := prefix_length H
  have C := driver_cuts k
  have W : optMap (remap (driver k)) (donor k)=some (bank (d k+1) (owner k) k) := by
    unfold donor bank
    exact optMap_map _ _ _ _ (fun j J=>edge_remap H (List.mem_range.mp J))
  have B : (prefixTape k).length≠1 := by unfold owner at Len;omega
  unfold input
  rw [show driver k=((driver k).1,(driver k).2) by rfl,copied_concat B]
  change (if (driver k).1.length<(driver k).2+2 ∨ cutLo (driver k)<1 then none else
      (optMap (remap (driver k)) (spanRows (input k) (driver k))).map
      ((input k).dropLast++·))=_
  rw [if_neg (by have := V.step_fits;rw [C.1];unfold c;omega),donor_span H,W]
  simp [input,result]

theorem actual_M {k : ℕ} (H : 2≤k) :
    case (input k)=.M ∧ M (input k)=some (result k) := by
  have High : 3≤(driver k).1.headD 0 := by
    change 3≤(lefts (pairs k)++_).headD 0
    rw [left_pairs]
    obtain ⟨n,rfl⟩ : ∃ n,k=n+1 := ⟨k-1,by omega⟩
    simp [List.range'_succ]
  constructor
  · exact DotRankWidthCompressionPrune.high_case_M (prefix_valid H) High (actual_copy H)
  · rw [M,actual_copy H,Option.map_some]
    have E := finish_before_cut (D:=[]) (bank_stable (prefix_stable H) (d k+1) (owner k) k)
      (is:=schedule (result k)) (fun _=>schedule_hit)
    simpa only [result,List.append_nil,finish,schedule] using congrArg some E

/-- The source and output predecessor of each donor may be retained
without retaining any other coordinate of its original row. -/
def AncestorReplay (k : ℕ) (s : Row×ℕ) : Prop :=
  ∀ j<k, ∃ u v : Row×ℕ, 3≤u.1.length ∧
    fromEnd u.1 3=3+j ∧ fromEnd v.1 3=d k+1+j ∧ remap s u=some v

theorem actual_replay {k : ℕ} (H : 2≤k) : AncestorReplay k (driver k) := by
  intro j J
  exact ⟨edge (3+j) (c k+j),edge (d k+1+j) (owner k+j),by simp [edge],
    by simp [edge,fromEnd],by simp [edge,fromEnd],edge_remap H J⟩

/-- Even if all other donor columns are dropped or rewritten, preserving
the donor's predecessor and its copied image forces k live external
registers. This is an obstruction to a static ancestry-preserving
same-cut replay, not to rank compression. -/
theorem ancestry_width {k i : ℕ} {s : Row×ℕ} (H : 2≤k)
    (W : RowAt i s) (C : cutLo s=c k) (A : AncestorReplay k s) :
    k≤s.1.length/2-1 := by
  let pre := s.1.take (s.1.length-(s.2+2))
  have Sub : (List.range' 3 k).toFinset ⊆ pre.toFinset := by
    intro x X
    obtain ⟨j,J,rfl⟩ := List.mem_range'.mp (List.mem_toFinset.mp X)
    obtain ⟨u,v,Len,Pu,Pv,M⟩ := A j J
    obtain ⟨z,Q,E⟩ := Option.map_eq_some_iff.mp M
    obtain rfl := E.symm
    have K := ap_fromEnd Q (j:=3) (by decide) Len
    rw [Pu] at K
    change fromEnd z 3=d k+1+j at Pv
    rw [Pv] at K
    have Low : s.1.headD 0≤3+j := by
      by_contra! L
      unfold apEntry at K
      split at K
      · contradiction
      · have Eq := Option.some.inj K
        unfold d at Eq
        omega
    have Bound : 3+j<cutLo s := by rw [C];unfold c;omega
    simp only [Nat.one_mul]
    exact List.mem_toFinset.mpr (external_named W Low Bound K)
  have Card := Finset.card_le_card Sub
  have Nd : (List.range' 3 k).Nodup := (show Increasing (List.range' 3 k) from List.pairwise_lt_range').nodup
  rw [List.toFinset_card_of_nodup Nd,List.length_range'] at Card
  have Cap := names_capacity W (n:=s.1.length) le_rfl
  have LL : pre.length≤s.1.length-(s.2+2) := by unfold pre; rw [List.length_take];exact Nat.min_le_left ..
  exact Card.trans ((List.toFinset_card_le pre).trans (LL.trans Cap))

private theorem pure_bank {a b n : ℕ} (H : 3≤a) : skeleton (bank a b n)=bank a b n := by
  unfold skeleton bank
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  change skeletal (edge (a+j) (b+j))=edge (a+j) (b+j)
  have G : edge (a+j) (b+j)=nodeRow (a+j) (b+j) := by simp [edge,nodeRow,show a≠0 by omega,show a+j≠0 by omega]
  rw [G,skeletal_node (by omega)]

private theorem pure_append {P Q : Pat} (A : skeleton P=P) (B : skeleton Q=Q) :
    skeleton (P++Q)=P++Q := by
  unfold skeleton at *
  rw [List.map_append,A,B]

theorem result_pure {k : ℕ} (H : 2≤k) : Pure (result k) := by
  have E : skeleton (early k)=early k := by
    unfold early
    apply pure_append (by decide : skeleton stem=stem)
    unfold skeleton DotRankWidthCompressionFamily.links
    rw [List.map_map]
    apply List.map_congr_left
    intro j M
    obtain ⟨m,_,rfl⟩ := List.mem_range'.mp M
    simp only [Function.comp_apply,Nat.one_mul]
    change skeletal (DotRankWidthCompressionFamily.link (4+m))=_
    have G : DotRankWidthCompressionFamily.link (4+m)=nodeRow (4+m-1) (4+m) := by
      simp [DotRankWidthCompressionFamily.link,nodeRow,show 4+m-1≠0 by omega]
    rw [G,skeletal_node (by omega)]
  exact pure_append (pure_append (pure_append E (pure_bank (by decide : 3≤3)))
    (pure_bank (by unfold d;omega))) (pure_bank (by unfold d;omega))

/-- The matrix family is unconditionally ranked, by the pure narrow
M output. Its wide named action is indispensable for this exact replay
but NOT for its ordinal rank. -/
theorem input_ranked {k : ℕ} (H : 2≤k) : Ranked (input k) := by
  obtain ⟨a,R⟩ := pure_ranked (result k) (copied_valid (input_valid H) (actual_copy H)) (result_pure H)
  exact ⟨a,.trans (actual_M H).1 (actual_M H).2 R⟩

theorem result_width (k : ℕ) : ∀ t∈result k,t.1.length≤6 := by
  intro t M
  simp only [result,prefixTape,early,List.mem_append] at M
  rcases M with (((M|M)|M)|M)|M
  · exact (by decide : ∀ t∈stem,t.1.length≤6) t M
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp M
    simp [DotRankWidthCompressionFamily.link]
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp M
    simp [edge]
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp M
    simp [edge]
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp M
    simp [edge]

theorem exact_rank {k : ℕ} (H : 2≤k) (a : Ordinal.{0}) :
    HasRankRaw (input k) a ↔ HasRankRaw (result k) a := by
  obtain ⟨K,M⟩ := actual_M H
  constructor
  · intro R
    cases R with
    | zero E | del E _ | succ E _ | lim _ _ E _ _ => simp [K] at E
    | trans _ E R => exact (Option.some.inj (E.symm.trans M)) ▸ R
  · exact HasRankRaw.trans K M

#print axioms result_width
#print axioms exact_rank
#print axioms input_valid
#print axioms input_stable
#print axioms actual_M
#print axioms ancestry_width
#print axioms input_ranked
end LogicUnity.CrossRepo.DotRankWidthCompressionAncestryMatrix
