import LogicUnity.CrossRepo.RawOutside805Rank

/-! The outside805 limit is not tied to a finite
standard-base computation. It is a rank-exact append
operation above any valid stable ranked prefix. -/
namespace LogicUnity.CrossRepo.RawDoubleOverlapAttach
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawThreePairFirst
open _root_.LogicUnity.CrossRepo.RawDoubleOverlapPairs hiding run
open RawStableCopy
local notation "run" => RawDoubleOverlapPairs.run
open LogicUnity.Lanes.AstraA7.Resumption LogicUnity.Lanes.AstraA6.BlockAmplification
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {U : Pat} {n : ℕ}

def appendBoundary (U : Pat) : Pat :=
  run U 1 ++ [nodeRow (U.length+3) (U.length+5)]

theorem boundary_len (U : Pat) : (run U 1).length=U.length+4 := by
  simp [RawDoubleOverlapPairs.run]

theorem appendBoundary_valid (v : Valid U) (s : Stable U) : Valid (appendBoundary U) := by
  apply valid_snoc (run_valid_stable v s 1).1
  have b := v.base_len
  change RowAt ((run U 1).length+1) (nodeRow (U.length+3) (U.length+5))
  rw [boundary_len,nodeRow,if_neg (by omega)]
  refine ⟨?_,by change 3≤6;decide,?_,?_,by change StepAllowed 6 3;simp [StepAllowed]⟩
  · simp [Increasing,List.pairwise_cons]
  · simp [fromEnd]
  · simp [fromEnd]

private theorem pair_shift (h b n : ℕ) (hh : 3≤h) (e : b=h+1) :
    (pair h b (b+1)).map (mapRow (sh (b+1) (2*n)))=pair h b (b+1+2*n) := by
  simp [pair,rt,wide,mapRow,sh,show 0 < b+1 by omega,show 1 < b+1 by omega,
    show 2 < b+1 by omega,show h < b+1 by omega]
  all_goals split_ifs <;> omega

private theorem copies_all (h b n : ℕ) (hh : 3≤h) (e : b=h+1) :
    copies (b+1) (pair h b (b+1)) n=pairs h b (b+1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [RawTransientClosure.copies,ih,pairs]
    congr 1
    have sz : (pair h b (b+1)).length=2 := rfl
    rw [sz]
    exact pair_shift h b n hh e

theorem appendBoundary_expand (v : Valid U) (s : Stable U) (m : ℕ) :
    rawStep (appendBoundary U) m=some (run U (2^(m+1))) := by
  let Y := run U 1
  let h := U.length+1
  let b := h+1
  let k := b+1
  have sz : Y.length=U.length+4 := boundary_len U
  have eq : appendBoundary U=Y++[nodeRow k (Y.length+1)] := by
    rw [sz];rfl
  have above := v.base_len
  have e := node_step (eq ▸ appendBoundary_valid v s) (by change 3≤U.length+3;omega)
    (by change k≤Y.length;simp [k,b,h,sz]) m
  have pre : Y=run U 0++pair h b k := by
    simp only [Y,RawDoubleOverlapPairs.run,pairs,List.append_nil,List.nil_append,h,b,k,Nat.mul_zero,Nat.add_zero]
  have atPre : (run U 0).length=k-1 := by
    simp only [RawDoubleOverlapPairs.run,pairs,List.append_nil,List.length_append,List.length_cons,List.length_nil,k,b,h];omega
  have prefixEq : Y.take (k-1)=run U 0 := by
    rw [pre]
    exact List.take_left' atPre
  have tailEq : Y.drop (k-1)=pair h b k := by
    rw [pre]
    exact List.drop_left' atPre
  rw [←eq,prefixEq,tailEq,copies_all h b _ (by omega) rfl] at e
  simpa only [RawDoubleOverlapPairs.run,pairs,List.append_nil,h,b,k] using e

theorem appendBoundary_rank {β : O} (v : Valid U) (s : Stable U) (rank : HasRankRaw U β) :
    HasRankRaw (appendBoundary U) (β+ω*ω) := by
  let a (m : ℕ) : O := β+ω*((2^(2^(m+1)):ℕ):O)
  have proof (m : ℕ) : HasRankRaw (run U (2^(m+1))) (a m) :=
    run_exact_rank _ v s rank
  have kind : Raw.case (appendBoundary U)=.limit := by
    have eq : appendBoundary U=run U 1++[nodeRow (U.length+3) ((run U 1).length+1)] := by
      rw [boundary_len];rfl
    obtain ⟨X,x⟩ := (run_valid_stable v s 1).1.starts
    rw [eq,←x,case_node,if_neg (by omega)]
  have cofinal : (⨆ m,a m)=β+ω*ω := by
    have core : (⨆ m : ℕ,ω*((2^(2^(m+1)):ℕ):O))=ω*ω := by
      rw [←iSup_mul_natCast]
      apply le_antisymm
      · exact Ordinal.iSup_le fun m=>Ordinal.le_iSup (fun k : ℕ=>ω*(k:O)) (2^(2^(m+1)))
      · apply Ordinal.iSup_le
        intro k
        have bound : k ≤ 2^(2^(k+1)) :=
          (Nat.lt_two_pow_self (n:=k)).le.trans <|
            (Nat.pow_le_pow_right (by decide) (by have := Nat.lt_two_pow_self (n:=k+1);omega))
        exact (mul_le_mul_right (by exact_mod_cast bound) ω).trans
          (Ordinal.le_iSup (fun m : ℕ=>ω*((2^(2^(m+1)):ℕ):O)) k)
    have bounded : BddAbove (Set.range fun m : ℕ=>ω*((2^(2^(m+1)):ℕ):O)) := by
      refine ⟨ω*ω,?_⟩
      rintro _ ⟨m,rfl⟩
      rw [←iSup_mul_natCast]
      exact Ordinal.le_iSup _ (2^(2^(m+1)))
    rw [←core,(Ordinal.isNormal_add_right β).map_iSup bounded]
  rw [←cofinal]
  exact .lim a (fun m=>run U (2^(m+1))) kind
    (fun m=>by simpa [rawStep,kind] using appendBoundary_expand v s m) proof

def outsideOver (U : Pat) : Pat :=
  let h := U.length+1
  let b := h+1
  let j := b+1
  let p := j+2
  run U 1++[([h,b,j,p,p+1],2)]

theorem outsideOver_move (v : Valid U) (s : Stable U) :
    Raw.case (outsideOver U)=.M ∧ M (outsideOver U)=some (appendBoundary U) := by
  let h := U.length+1
  let b := h+1
  let j := b+1
  let p := j+2
  let Z := run U 1
  let r : Row×ℕ := ([h,b,j,p,p+1],2)
  have hb : 3≤h := by have := v.base_len;omega
  have cp : copied (Z++[r])=some (Z++[pt j p]) := by
    let P := U++[rt h]
    let S := pair h b j
    have eq : Z=P++[pt h b]++S := by
      simp only [Z,P,S,RawDoubleOverlapPairs.run,pairs,List.append_nil,List.nil_append,
        Nat.mul_zero,Nat.add_zero,h,b,j,List.append_assoc,List.cons_append]
    have remap : optMap (fun r : Row×ℕ=>(ap r.1 [h,b,j,p,p+1] 2).map (fun w=>(w,r.2))) [pt h b]
        =some [pt j p] := by
      simp [optMap,ap,apEntry,fromEnd,List.getD,pt,
        show 0<h by omega,show 1<h by omega,show 2<h by omega,show 0<b by omega,
        show h<b by omega,show ¬j<h by omega,show ¬j<b by omega,show ¬b<h by omega,
        show ¬j<0 by omega,show ¬j<1 by omega,show ¬j<2 by omega,
        show ¬h<0 by omega,show ¬h<1 by omega,show ¬h<2 by omega,
        show (p+b)-b=p by omega,show (p+(b+1))-b=p+1 by omega,
        show b≠h by omega,j]
    have no1 : P.length+[pt h b].length+S.length≠1 := by
      simp only [P,S,pair,List.length_append,List.length_cons,List.length_nil];omega
    have cp := copied_block (pre:=P) (blk:=[pt h b]) (mid:=S) (t:=[h,b,j,p,p+1]) (l:=2) (by change 4≤5;decide)
      (show P.length+1=b by simp [P,h,b])
      (show 1=j-b by omega) no1 remap
    change copied (P++[pt h b]++S++[r])=some (P++[pt h b]++S++[pt j p]) at cp
    rwa [←eq] at cp
  have sz : Z.length≥2 := (run_valid_stable v s 1).1.base_len
  have st : Stable (Z++[pt j p]) := by
    intro D r mr su
    rcases List.mem_append.mp mr with old|new
    · simpa only [List.append_assoc] using (run_valid_stable v s 1).2 ([pt j p]++D) r old su
    obtain rfl := List.mem_singleton.mp new
    simp [pt,suitable] at su
  have caseM : Raw.case (Z++[r])=.M := by
    rw [Raw.case,if_neg (by simp only [List.length_append,List.length_singleton];omega),
      cp,if_neg (by simp)]
    change kind (Z++[([h,b,j,p,p+1],2)])=.M
    rw [kind_concat (by omega)]
    simp [show h≠0 by omega]
  change Raw.case (Z++[r])=.M ∧ M (Z++[r])=some (Z++[pt j p])
  exact ⟨caseM,M_of_triv cp (by simpa only [List.append_nil] using st [])⟩

theorem outsideOver_rank {β : O} (v : Valid U) (s : Stable U) (rr : HasRankRaw U β) :
    HasRankRaw (outsideOver U) (β+ω*ω) :=
  .trans (outsideOver_move v s).1 (outsideOver_move v s).2 (appendBoundary_rank v s rr)

theorem appendBoundary_stable (v : Valid U) (s : Stable U) : Stable (appendBoundary U) := by
  intro D r mr su
  change r ∈ run U 1++[nodeRow (U.length+3) (U.length+5)] at mr
  rcases List.mem_append.mp mr with old|new
  · simpa only [appendBoundary,List.append_assoc] using
      (run_valid_stable v s 1).2 ([nodeRow (U.length+3) (U.length+5)]++D) r old su
  obtain rfl := List.mem_singleton.mp new
  simp [nodeRow,suitable] at su

theorem outsideOver_valid (v : Valid U) (s : Stable U) : Valid (outsideOver U) := by
  apply valid_snoc (run_valid_stable v s 1).1
  rw [boundary_len]
  refine ⟨?_,by change 3≤5;decide,?_,?_,by change StepAllowed 5 2;simp [StepAllowed]⟩
  · simp [Increasing,List.pairwise_cons]
  · simp [fromEnd]
  · simp [fromEnd]

theorem outsideOver_stable (v : Valid U) (s : Stable U) : Stable (outsideOver U) := by
  let h := U.length+1
  let b := h+1
  let j := b+1
  let p := j+2
  let Z := run U 1
  let r : Row×ℕ := ([h,b,j,p,p+1],2)
  change Stable (Z++[r])
  intro D x mx su
  rcases List.mem_append.mp mx with old|new
  · simpa only [List.append_assoc] using (run_valid_stable v s 1).2 ([r]++D) x old su
  obtain rfl := List.mem_singleton.mp new
  have splitZ : Z=(U++[rt h,pt h b])++[rt j,wide h b j] := by
    simp [Z,RawDoubleOverlapPairs.run,pairs,pair,h,b,j]
  have len : (U++[rt h,pt h b]).length=j-1 := by simp [j,b,h]
  have eq : predecessor ((Z++[r])++D) j=2 := by
    rw [splitZ,List.append_assoc,List.append_assoc]
    unfold predecessor
    rw [show (j - 1) = (U++[rt h,pt h b]).length from len.symm,
      List.getD_append_right _ _ _ _ (by rfl : (U++[rt h,pt h b]).length ≤ (U++[rt h,pt h b]).length),
      Nat.sub_self]
    rfl
  exact triv_of_predecessor (r:=r) (by change b<j;omega)
    (by change predecessor ((Z++[r])++D) j≤b;rw [eq];omega)

def stacked (U : Pat) : ℕ → Pat
  | 0 => U
  | n+1 => outsideOver (stacked U n)

theorem stacked_exact {β : O} (v : Valid U) (s : Stable U) (rr : HasRankRaw U β) (n : ℕ) :
    Valid (stacked U n) ∧ Stable (stacked U n) ∧
      HasRankRaw (stacked U n) (β+(ω*ω)*(n:O)) := by
  induction n with
  | zero => simpa [stacked] using And.intro v (And.intro s rr)
  | succ n ih =>
    rcases ih with ⟨vn,sn,rn⟩
    refine ⟨outsideOver_valid vn sn,outsideOver_stable vn sn,?_⟩
    simpa only [stacked,Nat.cast_succ,mul_add,mul_one,←add_assoc] using outsideOver_rank vn sn rn

#print axioms appendBoundary_rank
#print axioms outsideOver_rank
end LogicUnity.CrossRepo.RawDoubleOverlapAttach
