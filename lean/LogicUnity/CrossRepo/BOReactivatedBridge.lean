import LogicUnity.CrossRepo.BOReactivatedPointer

/-! The first row of the next BO copy can be a transient
bridge rather than an ordinary pointer. Its M output
reactivates the fourth pointer over the entire accumulated
prefix. Thus the same ordinal iteration works even through
literal M completions of the copied suffix. -/
namespace LogicUnity.CrossRepo.BOReactivatedBridge
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7.Resumption
open LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawStableFrontier RawTransientClosure RawReplicaSweep
open BOGainMultiplication BOGainLimit RawIsolatedProduct RawFrozenSuffixCopy
open scoped Ordinal

private abbrev O := Ordinal.{0}

private def H : Pat := stem4
private def tape (B : Pat) (n : ℕ) := H++RawTransientClosure.copies 5 B n
private noncomputable def ξ : O := ω^ω

private theorem ξ_pos : 0<ξ := opow_pos _ omega0_pos
private theorem copies_prefix {B : Pat} {n m : ℕ} (le : n≤m) : RawTransientClosure.copies 5 B n<+:RawTransientClosure.copies 5 B m := by
  induction le with
  | refl => exact List.prefix_rfl
  | step _ ih =>
    exact ih.trans (by rw [RawTransientClosure.copies];exact List.prefix_append ..)

private theorem tape_prefix {B : Pat} {n m : ℕ} (le : n≤m) : tape B n<+:tape B m := by
  obtain ⟨R,e⟩ := copies_prefix (B:=B) le
  refine ⟨R,?_⟩
  simp only [tape, List.append_assoc, e]

private theorem tape_shape {B : Pat} (v : Valid (H++B)) (s : Stable (H++B)) (iso : Isolated B)
    (n : ℕ) : Valid (tape B n) ∧ Stable (tape B n) ∧ Isolated (RawTransientClosure.copies 5 B n) := by
  induction n with
  | zero =>
    have vH : Valid H := valid_iff_syntax.mpr (by decide)
    have sH : Stable H := stable_of_local (by decide)
    simpa [tape,RawTransientClosure.copies,Isolated] using And.intro vH sH
  | succ n ih =>
    have cs := copies_len 5 B n
    have v' := valid_concat ih.1 v
    have s' := stable_concat v s ih.2.1
    refine ⟨?_,?_,?_⟩
    · simpa only [tape,RawTransientClosure.copies,←List.append_assoc,cs,show H.length+1=5 from rfl] using v'
    · simpa only [tape,RawTransientClosure.copies,←List.append_assoc,cs,show H.length+1=5 from rfl] using s'
    · rw [RawTransientClosure.copies]
      apply isolated_append ih.2.2
      intro r h
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
      exact BOReactivatedPointer.shell_shift (iso _ m) (by decide)

def p5 (B : Pat) := (H++B)++[nodeRow 5 ((H++B).length+1)]

private theorem e5 {B : Pat} (v : Valid (H++B)) (pos : 0<B.length) (m : ℕ) :
    E (p5 B) m=some (tape B (2^m)) := by
  have bd := valid_suffix_bounds v rfl (show H.length+1=5 from rfl)
  simpa only [p5,tape,layout_copies 5 B pos bd] using
    (E_suffix (U:=H) (B:=B) (h:=5) rfl (by decide) pos bd ((H++B).length+1) m)

private theorem p5_limit (B : Pat) : Raw.case (p5 B)=.limit := by
  have eq : H++B=base++([rt 3,pt 3 4]++B) := rfl
  unfold p5
  rw [eq,case_node,if_neg (by decide : (5:ℕ)≠0)]

private theorem next_has_bridge {B D : Pat} (e : B=[stub 5]++D) (n : ℕ) :
    tape B n++[stub ((tape B n).length+1)]<+:tape B (n+1) := by
  have len : (tape B n).length+1=5+B.length*n := by
    simp [tape,copies_len,show H.length=4 from rfl]
    omega
  have map : mapRow (sh 5 (B.length*n)) (stub 5)=stub (5+B.length*n) := by
    simp [mapRow,stub,sh]
    omega
  have step : tape B (n+1)=tape B n++B.map (mapRow (sh 5 (B.length*n))) := by
    simp only [tape,RawTransientClosure.copies,List.append_assoc]
  have head : B.map (mapRow (sh 5 (B.length*n)))=
      [stub (5+B.length*n)]++D.map (mapRow (sh 5 (B.length*n))) := by
    conv_lhs => arg 2;rw [e]
    simp only [List.map_append,List.map_singleton,map]
  rw [step,head,←List.append_assoc,len]
  exact List.prefix_append ..

private theorem bridge_factor {T : Pat} {α β : O}
    (v : Valid (H++T)) (s : Stable (H++T)) (i : Isolated T)
    (r : HasRankRaw (H++T) β)
    (top : HasRankRaw ((H++T)++[stub ((H++T).length+1)]) α) :
    β*ξ≤α := by
  let P := H++T
  let C := [pt 3 4]++T
  let A := base++[rt 3]
  have e : A++C=P := rfl
  obtain ⟨Q,kind,move,pre⟩ := bridge_move_at v s
  obtain ⟨u,hu,ru⟩ := below_M kind move top
  have st : Stable (P++[nodeRow 4 (P.length+1)]) :=
    stable_append_unsuitable s (by simp [nodeRow,suitable])
  have big : 2≤(P++[nodeRow 4 (P.length+1)]).length := by
    have := v.base_len
    simp only [P,List.length_append,List.length_singleton]
    simp only [List.length_append] at this
    omega
  obtain ⟨τ,le,rank⟩ := below_prefix st big pre ru
  have isC : Isolated C := isolated_append
    (fun r m=>by obtain rfl := List.mem_singleton.mp m
                 exact .node (z:=[3,4,5]) rfl (by simp [High])) i
  have eq : BOReactivatedPointer.p4 C=P++[nodeRow 4 (P.length+1)] := by
    change (A++C)++[nodeRow 4 ((A++C).length+1)]=_
    rw [e]
  have lower := BOReactivatedPointer.reactivated_pointer_bound
    (B:=C) (D:=T) rfl (e.symm ▸ v) (e.symm ▸ s) isC (e.symm ▸ r) (eq.symm ▸ rank)
  exact lower.trans (le.trans hu)

theorem reactivated_bridge_bound {B D : Pat} {α β : O}
    (e : B=[stub 5]++D) (v : Valid (H++B)) (s : Stable (H++B)) (iso : Isolated B)
    (baseRank : HasRankRaw (H++B) β) (limitRank : HasRankRaw (p5 B) α) :
    β*ξ^ω≤α := by
  have pos : 0<B.length := by rw [e];simp
  have bounded (n : ℕ) : ∃ ρ ≤ α,HasRankRaw (tape B n) ρ := by
    have p := tape_prefix (B:=B) (show n≤2^(n+1) by have := Nat.lt_two_pow_self (n:=n+1);omega)
    have ⟨w,_,_⟩ := tape_shape v s iso n
    exact Below.comp (below_prefix (tape_shape v s iso n).2.1 w.base_len p)
      (below_E n (p5_limit B) (e5 v pos (n+1))) limitRank
  have growth (n : ℕ) : ∃ ρ ≤ α,HasRankRaw (tape B (n+1)) ρ ∧ β*ξ^n≤ρ := by
    induction n with
    | zero =>
      have h : HasRankRaw (tape B 1) β := by simpa only [tape,copies_one] using baseRank
      obtain ⟨ρ,le,hr⟩ := bounded 1
      exact ⟨ρ,le,hr,by rw [pow_zero,mul_one,hasRankRaw_unique h hr]⟩
    | succ n ih =>
      obtain ⟨ρ,_,hr,h⟩ := ih
      obtain ⟨σ,le,hs⟩ := bounded (n+1+1)
      have pre := next_has_bridge e (n+1)
      have st : Stable (tape B (n+1)++[stub ((tape B (n+1)).length+1)]) :=
        stable_append_unsuitable (tape_shape v s iso (n+1)).2.1 (by simp [stub,suitable])
      have len := (tape_shape v s iso (n+1)).1.base_len
      obtain ⟨τ,lt,ww⟩ := below_prefix st (by simp only [List.length_append,List.length_singleton];omega) pre hs
      obtain ⟨vv,ss,ii⟩ := tape_shape v s iso (n+1)
      have grow := bridge_factor (T:=RawTransientClosure.copies 5 B (n+1)) vv ss ii hr ww
      refine ⟨σ,le,hs,?_⟩
      rw [pow_succ,←mul_assoc]
      exact (mul_le_mul_left h ξ).trans (grow.trans lt)
  by_cases zero : β=0
  · simp [zero]
  have norm := Ordinal.isNormal_mul_right (lt_of_le_of_ne (zero_le : (0:O)≤β) (Ne.symm zero))
  rw [←Ordinal.iSup_pow_natCast ξ_pos,norm.map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun n=>let ⟨_,le,_,hx⟩ := growth n;hx.trans le


private def body (n : ℕ) : Pat := [stub 5]++pairs 6 n

private theorem body_eq (n : ℕ) : H++body n=compact n := by
  simp only [H,stem4,body,stub,compact,BOGainLimit.seed,List.append_assoc]
  rfl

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

private theorem body_iso (n : ℕ) : Isolated (body n) :=
  isolated_append (fun r m=>by
    obtain rfl := List.mem_singleton.mp m
    exact .high (by simp [High,stub])) (high_pairs 6 n (by decide))

theorem compact_gain_bridge_reactivates (n : ℕ) : BOCutSeries.gain (n+1)*(ω^ω)^ω≤BOCutSeries.gain (n+2) := by
  let B := body (n+1)
  have e : H++B=compact (n+1) := body_eq _
  have shape : p5 B=part (n+1) 5 := by simp only [p5,part,atCut,e]
  obtain ⟨α,le,r⟩ := below_fifth (n+1) (BOGainLimit.compact_rank (n+1))
  have lower := reactivated_bridge_bound (B:=B) (D:=pairs 6 (n+1)) rfl
    (e.symm ▸ compact_valid _) (e.symm ▸ compact_stable _) (body_iso _)
    (e.symm ▸ BOGainLimit.compact_rank n) (shape.symm ▸ r)
  exact lower.trans le

theorem compact_limit_closed_bridge_factor {x : O} (hx : x<BOGainSeriesValue.ν) :
    x*(ω^ω)^ω<BOGainSeriesValue.ν := by
  have e : ∃ k,x<BOCutSeries.gain (k+1) := by
    by_contra! no
    exact hx.not_ge (Ordinal.iSup_le no)
  obtain ⟨k,hk⟩ := e
  exact ((mul_le_mul_left hk.le _).trans (compact_gain_bridge_reactivates k)).trans_lt
    (gain_strict_below_compact_limit (k+2))

#print axioms reactivated_bridge_bound
#print axioms compact_gain_bridge_reactivates
end LogicUnity.CrossRepo.BOReactivatedBridge
