import LogicUnity.Lanes.AstraA7.UniformClosure
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
namespace Uniform
variable {h b c d i j k p n m : ℕ} {U V W D E F P Q S T : Pat} {f g : ℕ → ℕ}


open RawRelativeClosure
variable {a N : ℕ}

def largeCap (a b : ℕ) : R := ([0,1,2,a,b,b+1,b+2],3)
def largeFace (a h b c : ℕ) : R := ([0,1,2,a,h,b,c,c+1],4)
def rename (h b c x : ℕ) := if x=0 then h else if x=1 then b else c+(x-2)

theorem gap_two {r : R} (u : RowAt i r) (s : suitable r.1=true) : 2≤gapHi r := by
  obtain ⟨sz,l⟩ := suitable_size u s
  have m : r.2<r.1.length := by omega
  have t := List.pairwise_iff_getElem.mp u.increasing
  have z := t 0 1 (by omega) (by omega) (by omega)
  have y := t 1 r.2 (by omega) m (by omega)
  rw [gapHi,List.getD_eq_getElem _ _ m];omega

theorem big_copy {t : R} (ad : U.length+1=a) (pre : U <+: V) (sz : V.length+1=c)
    (v : Valid (V++[t])) (s : Stable (V++[t]))
    (shape : (t=largeCap h b ∧ a=h ∧ c=b+1) ∨ t=largeFace a h b c) :
    Raw.case (V++[t])=.M ∧
    M (V++[t])=some (V++tr (rename h b c) (U.drop 1)) := by
  have st := stable_prefix v s (List.prefix_append ..)
  have inc := (rowAt_last v).increasing
  have ha : 2<a := by
    rcases shape with ⟨rfl,rfl,_⟩|rfl <;>
      simp [largeCap,largeFace,Increasing,List.pairwise_cons] at inc <;> omega
  have p := pre.trans (List.prefix_append V [t])
  have vu := v.prefix (List.prefix_of_prefix_length_le v.starts p (by change 2≤_;omega)) p
  have len : V.length≠1 := by have := pre.length_le;omega
  have lo : cutLo t=2 := by rcases shape with ⟨rfl,_⟩|rfl <;> rfl
  have hi : cutHi t=a := by rcases shape with ⟨rfl,rfl,_⟩|rfl <;> rfl
  have cp : copied (V++[t])=some (V++tr (rename h b c) (U.drop 1)) := by
    obtain ⟨T,e⟩ := pre
    have l : (U.take 1).length=1 := by rw [List.length_take];omega
    have bounds := valid_suffix_bounds vu (List.take_append_drop 1 U).symm
      (show (U.take 1).length+1=2 by omega)
    have eq : U.take 1++U.drop 1++T=V := by rw [List.take_append_drop,e]
    rw [←eq]
    apply copied_block (pre:=U.take 1) (blk:=U.drop 1) (mid:=T) (t:=t.1) (l:=t.2)
      (rowAt_last v).step_fits (by change _=cutLo t;omega)
      (by change _=cutHi t-cutLo t;rw [List.length_drop];omega)
      (by rw [List.length_drop];omega)
    apply optMap_eq_map (g:=mapRow (rename h b c))
    intro r hr
    rw [ap_of_entries (g:=rename h b c) (by have := (rowAt_last v).step_fits;unfold cutLo at lo;omega) (by
      intro x hx
      have bx := bounds r hr x hx
      rw [List.length_drop] at bx
      have ax : ¬a<x := by omega
      rcases shape with ⟨rfl,rfl,rfl⟩|rfl <;>
        rcases x with _|_|x <;> simp [largeCap,largeFace,apEntry,fromEnd,rename] <;> omega)]
    rfl
  have ma := Five.scheduled v st cp (by
    intro r hr su mv
    have sub : r∈V := List.mem_of_mem_drop (List.mem_of_mem_take hr)
    obtain ⟨i,k,e⟩ := List.getElem_of_mem sub
    have u : RowAt (i+1) r := by
      have w := v.rows i (by rw [List.length_append];omega)
      rwa [List.getElem_append_left k,e] at w
    have := gap_two u su
    have := mv.2
    omega)
  refine ⟨?_,ma⟩
  rw [Raw.case,if_neg (by simp;omega),cp,if_neg (by simp)]
  rcases shape with ⟨rfl,_⟩|rfl <;> rw [kind_concat len] <;> simp [largeCap,largeFace]


theorem lower_pair (x : Lower i D) : pair i <+: D := by
  induction x with
  | start => exact List.prefix_rfl
  | add _ _ ih => exact ih.trans (List.prefix_append ..)

theorem head_pre (x : Stock (N+1) V n) : head5 <+: front V n := by
  obtain ⟨⟨D,k,l,b,z⟩,_⟩ := x
  have p := RawLimitCofinal.copies_prefix 5 D (show 1≤k by omega)
  rw [copies_one] at p
  have t : Stages.startTape 1++pair 5 <+: Stages.startTape 1++copies 5 D k :=
    (List.prefix_append_right_inj _).mpr ((lower_pair l).trans p)
  exact (t.trans (ledger_pre z)).trans (List.prefix_append ..)

theorem stock_rank_bo (x : Stock (N+1) V n) (r : Ranked (front V n)) :
    Ranked AstraA.Named.bo := by
  obtain ⟨_,k⟩ := r
  obtain ⟨β,_,q⟩ := below_prefix (p:=Floor.F) (stable_of_local (by decide)) (by decide)
    ((List.prefix_append ..).trans (head_pre x)) k
  exact ⟨β,(Floor.floor_bo β).mp q⟩

def restart (a : ℕ) : Pat :=
  [rt a,Stages.pair 2 a (a+1),pt a (a+2),largeCap a (a+2)]

theorem restart_pre (x : Stock (N+1) V n) (m) :
    front V n++restart ((front V n).length+1) <+: shifted V n m := by
  obtain ⟨D,e⟩ := head_pre x
  let B : Pat := [rt 3,Stages.pair 2 3 4,pt 3 5,cap 5]
  have z : head5=base++B := by rfl
  rw [z,List.append_assoc] at e
  rw [shifted,←e]
  have drop : (base++(B++D)).drop 2=B++D := by change (base++(B++D)).drop base.length=_;rw [List.drop_left]
  rw [drop]
  have k := RawLimitCofinal.copies_prefix 3 (B++D)
    (show 1+1≤2^(m+1) by rw [pow_succ];have := Nat.two_pow_pos (m+1);omega)
  rw [RawTransientClosure.copies,copies_one,Nat.mul_one,List.map_append] at k
  apply List.IsPrefix.trans _ ((List.prefix_append_right_inj _).mpr k)
  rw [List.append_assoc]
  apply (List.prefix_append_right_inj _).mpr
  apply (List.prefix_append_right_inj _).mpr
  suffices restart ((base++(B++D)).length+1)=B.map (mapRow (sh 3 (B++D).length)) by
    rw [this];exact List.prefix_append ..
  simp [restart,B,base,rt,cap,largeCap,pt,Stages.pair,mapRow,sh];omega

theorem restart_call (x : Stock (N+1) V n) (m) :
    let U := front V n
    let a := U.length+1
    let P := U++restart a
    Under (shifted V n m) P ∧ Valid P ∧ Stable P ∧ Raw.case P=.M ∧
      M P=some (P.dropLast++tr (rename a (a+2) (a+3)) (U.drop 1)) := by
  intro U a P
  have pre := restart_pre x m
  have e := shift_step x m
  obtain ⟨v,s⟩ := stock_path x
  have w := raw_call_valid v e
  have t := raw_stable v s (show StepR rawStep _ _ from ⟨m,e⟩)
  have b : base<+:P := List.prefix_of_prefix_length_le w.starts pre
    (by change 2≤P.length;simp [P,restart])
  have z : Valid P := w.prefix b pre
  have l : Stable P := stable_prefix w t pre
  refine ⟨.pre .self pre b,z,l,?_⟩
  let Y := U++[rt a,Stages.pair 2 a (a+1),pt a (a+2)]
  have eq : P=Y++[largeCap a (a+2)] := by simp [P,restart,Y]
  rw [eq] at z l ⊢
  rw [List.dropLast_concat]
  exact big_copy (a:=a) rfl (List.prefix_append ..)
    (by simp [Y,a]) z l (.inl ⟨rfl,rfl,rfl⟩)

#print axioms gap_two
#print axioms big_copy
#print axioms lower_pair
#print axioms head_pre
#print axioms stock_rank_bo
#print axioms restart_pre
#print axioms restart_call

end Uniform
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
