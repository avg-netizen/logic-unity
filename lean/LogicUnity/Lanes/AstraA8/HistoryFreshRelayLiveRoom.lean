import LogicUnity.Lanes.AstraA8.HistoryFreshRelaySparseRoom

/-! Count only eligible old heads in the right
archive. Canonical padding consumes physical address
space but cannot create a charged donor. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {Γ : List ℕ} {P K V : Pat} {r t : R} {a i : ℕ} {g : ℕ→ℕ}

def headCount (a : ℕ) (D : Pat) : ℕ :=
  (D.filter (fun t=>decide (a≤hd t))).length

def liveRightRoom (a c : ℕ) (D : Pat) : ℕ := headCount a (D.drop (c-1))

theorem headCount_append (a : ℕ) (U V : Pat) :
    headCount a (U++V)=headCount a U+headCount a V := by
  simp [headCount,List.filter_append]

theorem headCount_zero_of_low (low : ∀ t∈V,hd t<a) : headCount a V=0 := by
  rw [headCount,List.filter_eq_nil_iff.mpr (fun t mt=>by simp [(low _ mt).not_ge])]
  rfl

theorem headCount_retains_order {U : Pat} (m : U.Sublist V) :
    headCount a U≤headCount a V :=
  (m.filter _).length_le

theorem headCount_map_of_membership
    (eq : ∀ t∈V, b≤hd (mapRow g t) ↔ a≤hd t) :
    headCount b (V.map (mapRow g))=headCount a V := by
  unfold headCount
  rw [List.filter_map,List.length_map]
  congr 1
  exact List.filter_congr (fun t m=>by simp [Function.comp_apply,eq _ m])

theorem headCount_sparse_map (move : SparseMove Γ i V g) (name : Names Γ i V a) :
    headCount (g a) (V.map (mapRow g))=headCount a V := by
  apply headCount_map_of_membership
  intro t mt
  have ht : Names Γ i V (hd t) := by
    unfold hd
    cases e : t.1 with
    | nil => exact .inl (by decide)
    | cons x T => exact .inr (.inr (.inr ⟨t,mt,by rw [e];simp⟩))
  rw [move.ren.head]
  simpa only [not_lt] using (move.ren.cmp ht name).not

/-- Counting is independent of the discarded low rows. -/
theorem headCount_of_filtered_eq {U : Pat}
    (eq : U.filter (fun t=>decide (a≤hd t))=V.filter (fun t=>decide (a≤hd t))) :
    headCount a U=headCount a V :=
  congrArg List.length eq

/-- Inserting any number of low-headed rows at any
point in the right suffix cannot buy a new charge. -/
theorem headCount_insert_low (L M R : Pat) (low : ∀ t∈M,hd t<a) :
    headCount a (L++M++R)=headCount a (L++R) := by
  rw [headCount_append,headCount_append,headCount_append,headCount_zero_of_low low,Nat.add_zero]

private theorem act_owner_affine {Q : Pat} (vq : Valid Q) (vr : Valid (Q++[r]))
    (hi : 3≤hd r) {z : R} (m : z∈spanRows Q r) :
    fromEnd (mapRow (act r) z).1 2=fromEnd z.1 2+(Q.length+1-cutLo r) := by
  have row := rowAt_last vr
  have zero : act r 0=0 := (act_ren row hi).fix _ (by omega)
  rw [RawNodeProjection.mapped_fromEnd _ zero]
  obtain ⟨j,jl,rfl⟩ := List.getElem_of_mem m
  obtain ⟨dj,e⟩ := span_get j jl
  rw [e,(vq.rows _ dj).own]
  unfold act
  rw [if_neg (by omega),row.own]

/-- The entire right archive after an affine return,
not just its set of potential owners. It is a
contiguous image of strictly older rows. -/
theorem affine_bounce_exact_right_slice
    (v : Valid P) (vr : Valid (P++[r])) (high : 3≤hd r)
    (out : Valid (P++(spanRows P r).map (mapRow (act r))))
    (pre : K++[mapRow (act r) t]<+:P++(spanRows P r).map (mapRow (act r)))
    (mt : t∈spanRows P r) (affine : cutLo r≤cutHi t) :
    K.drop (cutHi (mapRow (act r) t)-1)=
      ((P.drop (cutHi t-1)).take (fromEnd t.1 2-cutHi t)).map (mapRow (act r)) := by
  let D := P++(spanRows P r).map (mapRow (act r))
  have kpre : K<+:D := (List.prefix_append K [_]).trans pre
  have kk : K.length<(K++[mapRow (act r) t]).length := by simp
  have tag : RowAt (K.length+1) ((K++[mapRow (act r) t])[K.length]) :=
    (pre.getElem kk).symm ▸ out.rows K.length (kk.trans_le pre.length_le)
  have own : fromEnd (mapRow (act r) t).1 2=K.length+1 := by
    simpa only [List.getElem_concat_length] using tag.own
  rw [act_owner_affine v vr high mt] at own
  have row := rowAt_last vr
  have zero : act r 0=0 := (act_ren row high).fix _ (by omega)
  have upper : cutHi (mapRow (act r) t)=cutHi t+(P.length+1-cutLo r) := by
    change fromEnd (mapRow (act r) t).1 (t.2+1)=_
    rw [RawNodeProjection.mapped_fromEnd _ zero]
    change act r (cutHi t)=_
    rw [act,if_neg (by omega),row.own]
  have bot : hd r≤cutLo r := head_le_cut row.increasing row.step_fits
  have top := (cuts row).2
  have ordered := (cuts row).1
  have addTop : cutLo r+(P.length+1-cutLo r)=P.length+1 := by omega
  have after : P.length≤cutHi (mapRow (act r) t)-1 := by omega
  have newLen : K.length-(cutHi (mapRow (act r) t)-1)=fromEnd t.1 2-cutHi t := by omega
  have dropLen : cutHi (mapRow (act r) t)-1-P.length=cutHi t-cutLo r := by
    rw [upper]
    omega
  have nativeMax : fromEnd t.1 2<cutHi r := by
    obtain ⟨j,jl,e⟩ := List.getElem_of_mem mt
    obtain ⟨dj,h⟩ := span_get j jl
    rw [←e,h,(v.rows _ dj).own]
    have le : j<cutHi r-cutLo r := by
      dsimp [spanRows] at jl
      rw [List.length_take] at jl
      omega
    omega
  conv_lhs => rw [List.prefix_iff_eq_take.mp kpre]
  rw [List.drop_take,newLen]
  change ((P++(spanRows P r).map (mapRow (act r))).drop _).take _=_
  rw [List.drop_append,List.drop_of_length_le after,List.nil_append,dropLen,
    ←List.map_drop,←List.map_take]
  unfold spanRows
  rw [List.drop_take,List.drop_drop,List.take_take]
  have add : cutLo r-1+(cutHi t-cutLo r)=cutHi t-1 := by omega
  have min : min (fromEnd t.1 2-cutHi t) (cutHi r-cutLo r-(cutHi t-cutLo r))=
      fromEnd t.1 2-cutHi t := by omega
  rw [add,min]

private theorem slice_and_donor_sublist (v : Valid P) (mt : t∈P)
    {c l : ℕ} (pos : 0<l) (le : l≤c) (up : c≤fromEnd t.1 2) :
    (((P.drop (c-1)).take (fromEnd t.1 2-c))++[t]).Sublist (P.drop (l-1)) := by
  obtain ⟨j,jl,e⟩ := List.getElem_of_mem mt
  have addr := (v.rows j jl).own
  rw [←e,addr] at up ⊢
  have idx : j+1-c<(P.drop (c-1)).length := by rw [List.length_drop];omega
  have found : (P.drop (c-1))[j+1-c]=P[j] := by
    rw [List.getElem_drop]
    congr 1
    omega
  rw [←found,←List.take_succ_eq_append_getElem]
  have sub : (P.drop (c-1)).Sublist (P.drop (l-1)) := by
    have shift : l-1+(c-l)=c-1 := by omega
    rw [←shift,←List.drop_drop]
    exact List.drop_sublist _ _
  exact (List.take_sublist _ _).trans sub

/-- A same-head affine bounce loses at least the
charged donor that made the bounce. Its remaining
right rows retain their eligibility under the copy
action. This counts live rows, not physical slots. -/
theorem affine_bounce_spends_live_room {A B : Pat}
    (old : Valid A) (v : Valid (A++B)) (vr : Valid (A++B++[r]))
    (aHigh : 3≤a) (ahead : a<hd r) (tHigh : a≤hd t)
    (out : Valid ((A++B)++(spanRows (A++B) r).map (mapRow (act r))))
    (pre : K++[mapRow (act r) t]<+:(A++B)++(spanRows (A++B) r).map (mapRow (act r)))
    (fit : Fits r (spanRows (A++B) r)) (m : t∈spanRows (A++B) r) (mOld : t∈A)
    (affine : cutLo r≤cutHi t) :
    liveRightRoom a (cutHi (mapRow (act r) t)) K < liveRightRoom a (cutLo r) A := by
  have row := rowAt_last vr
  have rHigh : 3≤hd r := by omega
  have start : hd r≤cutLo r := head_le_cut row.increasing row.step_fits
  obtain ⟨j,trow⟩ := row_mem old mOld
  have addr : fromEnd t.1 2≤A.length := (Five.addr old mOld).2.1
  have c := (cuts trow).2
  rw [←trow.own] at c
  have bound : cutHi t-1≤A.length := by omega
  let S := (A.drop (cutHi t-1)).take (fromEnd t.1 2-cutHi t)
  have same : ((A++B).drop (cutHi t-1)).take (fromEnd t.1 2-cutHi t)=S := by
    rw [List.drop_append_of_le_length bound,List.take_append_of_le_length]
    rw [List.length_drop]
    omega
  have sl := affine_bounce_exact_right_slice v vr rHigh out pre m affine
  rw [same] at sl
  have take_sub : S.Sublist (spanRows (A++B) r) := by
    have ownHi : fromEnd t.1 2<cutHi r := by
      obtain ⟨k,kl,e⟩ := List.getElem_of_mem m
      obtain ⟨z,h⟩ := span_get k kl
      rw [←e,h,(v.rows _ z).own]
      simp only [spanRows,List.length_take] at kl
      omega
    unfold spanRows
    rw [←same]
    have drop : cutHi t-1=cutLo r-1+(cutHi t-cutLo r) := by omega
    conv_lhs => rw [drop,←List.drop_drop,List.take_drop]
    have within : cutHi t-cutLo r+(fromEnd t.1 2-cutHi t)≤cutHi r-cutLo r := by omega
    exact (List.drop_sublist _ _).trans (List.take_sublist_take_left within)
  have keep : headCount a (S.map (mapRow (act r)))=headCount a S := by
    apply headCount_map_of_membership
    intro u mu
    rw [(act_ren row rHigh).head]
    by_cases h : hd u<hd r
    · rw [Loose.fix row h]
    have du := take_sub.subset mu
    obtain ⟨_,ur⟩ := row_mem v (sub_span du)
    have dom := fit.dom _ du _ (head_mem ur)
    have lo := act_band row dom (by omega)
    exact ⟨fun _=>by omega,fun _=>by omega⟩
  have sub := slice_and_donor_sublist old mOld (l:=cutLo r)
    (by omega) affine c
  have charge : headCount a [t]=1 := by simp [headCount,tHigh]
  have spent := headCount_retains_order (a:=a) sub
  rw [headCount_append,charge] at spent
  unfold liveRightRoom
  rw [sl,keep]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) spent

#print axioms affine_bounce_exact_right_slice
#print axioms affine_bounce_spends_live_room
#print axioms headCount_sparse_map
#print axioms headCount_insert_low

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
