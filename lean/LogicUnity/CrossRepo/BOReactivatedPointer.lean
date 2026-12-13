import LogicUnity.CrossRepo.BOStageMatchedRanks

/-! Repeating a block is not merely additive if each new
copy starts with a pointer into the old prefix. The pointer
is reactivated afresh, and sees all previous copies. This
ranks their effect from below without assigning an ordinal
to any intermediate completion trace. -/
namespace LogicUnity.CrossRepo.BOReactivatedPointer
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7.Resumption
open LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawStableFrontier RawTransientClosure RawReplicaSweep
open BOGainMultiplication BOGainLimit RawIsolatedProduct RawFrozenSuffixCopy
open scoped Ordinal

private abbrev O := Ordinal.{0}
private def H : Pat := base++[rt 3]
private def tape (B : Pat) (n : ℕ) := H++RawTransientClosure.copies 4 B n

private theorem high_shift {s : Row} (h : High s) {a d : ℕ} : High (s.map (sh a d)) := by
  intro x m
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  have q := h _ my
  unfold sh
  split <;> omega

theorem shell_shift {r : Row×ℕ} (s : Shell r) {a d : ℕ} (lo : 3≤a) :
    Shell (mapRow (sh a d) r) := by
  have low : ([0,1,2] : Row).map (sh a d)=[0,1,2] := by
    simp [sh,show 0<a by omega,show 1<a by omega,show 2<a by omega]
  cases s with
  | high hi => exact .high (high_shift hi)
  | @root z len hi =>
    simp only [mapRow,List.map_append,low]
    exact .root (by simpa only [List.length_map] using len) (high_shift hi)
  | @node z len hi =>
    simp only [mapRow,List.map_append,low]
    exact .node (by simpa only [List.length_map] using len) (high_shift hi)
  | @mixed z l ll len hi =>
    simp only [mapRow,List.map_append,low]
    exact .mixed ll (by simpa only [List.length_map] using len) (high_shift hi)

private theorem copies_prefix {B : Pat} {n m : ℕ} (le : n≤m) : RawTransientClosure.copies 4 B n<+:RawTransientClosure.copies 4 B m := by
  induction le with
  | refl => exact List.prefix_rfl
  | step _ ih =>
    exact ih.trans (by rw [RawTransientClosure.copies];exact List.prefix_append ..)

private theorem tape_prefix {B : Pat} {n m : ℕ} (le : n≤m) : tape B n<+:tape B m := by
  obtain ⟨R,e⟩ := copies_prefix (B:=B) le
  refine ⟨R,?_⟩
  simp only [tape, List.append_assoc, e]

private theorem tape_shape {B : Pat} (v : Valid (H++B)) (s : Stable (H++B)) (iso : Isolated B)
    (n : ℕ) : Valid (tape B n) ∧ Stable (tape B n) ∧ Isolated (RawTransientClosure.copies 4 B n) := by
  induction n with
  | zero =>
    have vH : Valid H := valid_iff_syntax.mpr (by decide)
    have sH : Stable H := stable_of_local (by decide)
    simpa [tape,RawTransientClosure.copies,Isolated] using And.intro vH sH
  | succ n ih =>
    have cs := copies_len 4 B n
    have v' := valid_concat ih.1 v
    have s' := stable_concat v s ih.2.1
    refine ⟨?_,?_,?_⟩
    · simpa only [tape,RawTransientClosure.copies,←List.append_assoc,cs,show H.length+1=4 from rfl] using v'
    · simpa only [tape,RawTransientClosure.copies,←List.append_assoc,cs,show H.length+1=4 from rfl] using s'
    · rw [RawTransientClosure.copies]
      apply isolated_append ih.2.2
      intro r h
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
      exact shell_shift (iso _ m) (by decide)

def p4 (B : Pat) := (H++B)++[nodeRow 4 ((H++B).length+1)]

private theorem e4 {B : Pat} (v : Valid (H++B)) (pos : 0<B.length) (m : ℕ) :
    E (p4 B) m=some (tape B (2^m)) := by
  have bd := valid_suffix_bounds v rfl (show H.length+1=4 from rfl)
  simpa only [p4,tape,layout_copies 4 B pos bd] using
    (E_suffix (U:=H) (B:=B) (h:=4) rfl (by decide) pos bd ((H++B).length+1) m)

private theorem p4_limit (B : Pat) : Raw.case (p4 B)=.limit := by
  unfold p4 H
  rw [List.append_assoc base]
  simpa using case_node ([rt 3]++B) 4 ((base++[rt 3]++B).length+1)

private theorem next_has_pointer {B D : Pat} (e : B=[pt 3 4]++D) (n : ℕ) :
    tape B n++[nodeRow 3 ((tape B n).length+1)]<+:tape B (n+1) := by
  have len : (tape B n).length+1=4+B.length*n := by
    simp [tape,copies_len,show H.length=3 from rfl]
    omega
  have map : mapRow (sh 4 (B.length*n)) (pt 3 4)=pt 3 (4+B.length*n) := by
    simp [mapRow,pt,sh]
    omega
  have step : tape B (n+1)=tape B n++B.map (mapRow (sh 4 (B.length*n))) := by
    simp only [tape,RawTransientClosure.copies,List.append_assoc]
  have head : B.map (mapRow (sh 4 (B.length*n)))=
      [pt 3 (4+B.length*n)]++D.map (mapRow (sh 4 (B.length*n))) := by
    conv_lhs => arg 2;rw [e]
    simp only [List.map_append,List.map_singleton,map]
  rw [step,head,←List.append_assoc,nodeRow,if_neg (by decide : (3:ℕ)≠0),len]
  exact List.prefix_append ..

theorem reactivated_pointer_bound {B D : Pat} {α β : O}
    (e : B=[pt 3 4]++D) (v : Valid (H++B)) (s : Stable (H++B)) (iso : Isolated B)
    (baseRank : HasRankRaw (H++B) β) (limitRank : HasRankRaw (p4 B) α) :
    β*ω^ω≤α := by
  have pos : 0<B.length := by rw [e];simp
  have bounded (n : ℕ) : ∃ ρ ≤ α,HasRankRaw (tape B n) ρ := by
    have p := tape_prefix (B:=B) (show n≤2^(n+1) by have := Nat.lt_two_pow_self (n:=n+1);omega)
    have ⟨w,_,_⟩ := tape_shape v s iso n
    exact Below.comp (below_prefix (tape_shape v s iso n).2.1 w.base_len p)
      (below_E n (p4_limit B) (e4 v pos (n+1))) limitRank
  have liftRank (n : ℕ) {ρ : O} (rank : HasRankRaw (tape B n) ρ) :
      HasRankRaw (tape B n++[nodeRow 3 ((tape B n).length+1)]) (ρ*ω) := by
    let T := [rt 3]++RawTransientClosure.copies 4 B n
    have t : base++T=tape B n := by simp only [T,tape,H,List.append_assoc]
    obtain ⟨vn,sn,si⟩ := tape_shape v s iso n
    have iT : Isolated T := isolated_append
      (fun r m=>by obtain rfl := List.mem_singleton.mp m;exact .root (z:=[3,4]) rfl (by simp [High])) si
    have h := omega_pointer_rank (D:=T) (by simp [T]) (t.symm ▸ vn) (t.symm ▸ sn) iT (t.symm ▸ rank)
    simpa only [omegaPointer,t] using h
  have growth (n : ℕ) : ∃ ρ ≤ α,HasRankRaw (tape B (n+1)) ρ ∧ β*ω^n≤ρ := by
    induction n with
    | zero =>
      have h : HasRankRaw (tape B 1) β := by simpa only [tape,copies_one] using baseRank
      obtain ⟨ρ,le,hr⟩ := bounded 1
      exact ⟨ρ,le,hr,by rw [pow_zero,mul_one,hasRankRaw_unique h hr]⟩
    | succ n ih =>
      obtain ⟨ρ,_,hr,h⟩ := ih
      obtain ⟨σ,le,hs⟩ := bounded (n+1+1)
      have child := liftRank (n+1) hr
      have pre := next_has_pointer e (n+1)
      have st : Stable (tape B (n+1)++[nodeRow 3 ((tape B (n+1)).length+1)]) :=
        stable_append_unsuitable (tape_shape v s iso (n+1)).2.1 (by simp [nodeRow,suitable])
      have len := (tape_shape v s iso (n+1)).1.base_len
      obtain ⟨τ,lt,ww⟩ := below_prefix st (by simp only [List.length_append,List.length_singleton];omega) pre hs
      rw [hasRankRaw_unique ww child] at lt
      refine ⟨σ,le,hs,?_⟩
      rw [pow_succ,←mul_assoc]
      exact (mul_le_mul_left h ω).trans lt
  by_cases zero : β=0
  · simp [zero]
  have norm := Ordinal.isNormal_mul_right (lt_of_le_of_ne (zero_le : (0:O)≤β) (Ne.symm zero))
  rw [←Ordinal.iSup_pow_natCast (Ordinal.omega0_pos : (0:O)<ω),norm.map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun n=>let ⟨_,le,_,hx⟩ := growth n;hx.trans le

private def body (n : ℕ) : Pat := [pt 3 4,([3,4,5,6],1)]++pairs 6 n

private theorem body_eq (n : ℕ) : H++body n=compact n := by
  simp only [H,body,compact,BOGainLimit.seed,List.append_assoc,List.cons_append,List.nil_append]

private theorem high_pairs (j n : ℕ) (bound : 5<j) : Isolated (pairs j n) := by
  induction n with
  | zero => intro _ m; contradiction
  | succ n ih =>
    rw [pairs]
    apply isolated_append ih
    intro r m
    simp only [BOGainLimit.pair,List.mem_cons,List.mem_nil_iff,or_false] at m
    rcases m with rfl|rfl
    · exact .high (by simp [High,rooted];omega)
    · exact .high (by simp [High];omega)

private theorem body_iso (n : ℕ) : Isolated (body n) := by
  apply isolated_append ?_ (high_pairs 6 n (by decide))
  intro r m
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl|rfl
  · exact .node (z:=[3,4,5]) rfl (by simp [High])
  · exact .high (by simp [High])

theorem compact_gain_reactivates (n : ℕ) : BOCutSeries.gain (n+1)*ω^ω≤BOCutSeries.gain (n+2) := by
  let B := body (n+1)
  have e : H++B=compact (n+1) := body_eq _
  have shape : p4 B=part (n+1) 4 := by simp only [p4,part,atCut,e]
  obtain ⟨α,le,r⟩ := below_fourth (n+1) (BOGainLimit.compact_rank (n+1))
  have lower := reactivated_pointer_bound (B:=B)
    (D:=[([3,4,5,6],1)]++pairs 6 (n+1)) rfl (e.symm ▸ compact_valid _)
    (e.symm ▸ compact_stable _) (body_iso _) (e.symm ▸ BOGainLimit.compact_rank n) (shape.symm ▸ r)
  exact lower.trans le

theorem compact_limit_closed_mul_omega_pow_omega {x : O} (hx : x<BOGainSeriesValue.ν) :
    x*ω^ω<BOGainSeriesValue.ν := by
  have e : ∃ k,x<BOCutSeries.gain (k+1) := by
    by_contra! no
    exact hx.not_ge (Ordinal.iSup_le no)
  obtain ⟨k,hk⟩ := e
  exact ((mul_le_mul_left hk.le _).trans (compact_gain_reactivates k)).trans_lt
    (gain_strict_below_compact_limit (k+2))

#print axioms reactivated_pointer_bound
#print axioms compact_gain_reactivates
end LogicUnity.CrossRepo.BOReactivatedPointer
