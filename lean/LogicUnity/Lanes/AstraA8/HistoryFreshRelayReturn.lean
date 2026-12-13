import LogicUnity.Lanes.AstraA8.HistoryFreshExitRelay

/-! A non-earlier Fresh relay can return to its old head
only via a new read in the right part of the old archive,
not via the rows it just copied. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {W B : Pat} {q r t : R}

theorem step_two_target_eq_upper (width : q.1.length=6) (step : q.2=2) :
    History.receiving q=cutHi q := by
  unfold History.receiving cutHi fromEnd
  rw [width,step]

private theorem actual_donor_owner {Q : Pat} (v : Valid Q) (vr : Valid (Q++[r])) (pos : 0<cutLo r)
    (m : t∈spanRows Q r) : cutLo r≤fromEnd t.1 2 ∧ fromEnd t.1 2<cutHi r := by
  obtain ⟨j,jl,rfl⟩ := List.getElem_of_mem m
  obtain ⟨k,e⟩ := span_get j jl
  have row := v.rows _ k
  rw [e,row.own]
  have cut : cutHi r≤Q.length+1 := (cuts (rowAt_last vr)).2
  have len : (spanRows Q r).length=cutHi r-cutLo r := by
    unfold spanRows
    simp only [List.length_take,List.length_drop]
    omega
  rw [len] at jl
  omega

private theorem old_row_suffix (v : Valid W) (m : t∈W) {p : ℕ}
    (lo : p≤fromEnd t.1 2) : t∈W.drop (p-1) := by
  obtain ⟨j,jl,rfl⟩ := List.getElem_of_mem m
  rw [(v.rows j jl).own] at lo
  let k := j-(p-1)
  have pos : p-1+k=j := by unfold k;omega
  have lk : k<(W.drop (p-1)).length := by rw [List.length_drop];unfold k;omega
  have e : (W.drop (p-1))[k]=W[j] := by rw [List.getElem_drop];congr 1
  exact e ▸ List.getElem_mem lk

/-- An earlier head read by a relay is either earlier
than the original head too, or is genuinely from the
old archive at or after the original upper cut. The
second alternative cannot be a row copied by the
first call. -/
theorem relay_return_right_archive
    (v : Valid W) (start : Valid (W++[q]))
    (placed : Valid (W++B)) (next : Valid (W++B++[r]))
    (high : 3≤hd q) (width : q.1.length=6) (step : q.2=2)
    (fit : Fits q (spanRows W q))
    (copies : B⊆(spanRows W q).map (mapRow (act q)))
    (relayHead : hd r=cutLo q) (relaySource : src r=History.receiving q)
    (m : t∈spanRows (W++B) r) (earlier : hd t<hd r) :
    hd t<hd q ∨ t∈W.drop (cutHi q-1) := by
  have row := rowAt_last start
  have rank : 3≤hd r := by
    rw [relayHead]
    exact high.trans (head_le_cut row.increasing row.step_fits)
  have cut : cutLo r=History.receiving q := by
    have e : src r=cutLo r := if_neg (by omega)
    exact e.symm.trans relaySource
  rcases List.mem_append.mp (sub_span m) with old|fresh
  · refine .inr (old_row_suffix v old ?_)
    have l : hd r≤cutLo r := head_le_cut (rowAt_last next).increasing (rowAt_last next).step_fits
    have e := (actual_donor_owner placed next (by omega) m).1
    rw [cut,step_two_target_eq_upper width step] at e
    exact e
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp (copies fresh)
  have dom := (act_ren row high)
  obtain ⟨_,ru⟩ := row_mem v (sub_span mu)
  have du := fit.dom _ mu _ (head_mem ru)
  rw [dom.head,relayHead] at earlier
  have low : hd u<hd q := by
    by_contra! wrong
    exact earlier.not_ge (act_band row du wrong)
  exact .inl (by rw [dom.head,Loose.fix row low];exact low)

/-- The same localization applies to the second
call's marked exit after arbitrary internal donor
moves. Only the original donor's old head/source
stamp is used; no finite bound on internal moves is
needed. -/
theorem marked_relay_return_right_archive
    (v : Valid W) (start : Valid (W++[q]))
    (placed : Valid (W++B)) (next : Valid (W++B++[r]))
    (high : 3≤hd q) (width : q.1.length=6) (step : q.2=2)
    (fit : Fits q (spanRows W q))
    (copies : B⊆(spanRows W q).map (mapRow (act q)))
    (relayHead : hd r=cutLo q) (relaySource : src r=History.receiving q)
    {p b : ℕ} {shape : Stamp} (origin : Unbounded.ActualDonorOrigin (W++B) r p b shape)
    (earlier : b<hd r) :
    b<hd q ∨ ∃ u∈W.drop (cutHi q-1),src u=p ∧ hd u=b ∧ stamp u=shape := by
  obtain ⟨u,m,e1,e2,e3⟩ := origin
  rcases relay_return_right_archive v start placed next high width step fit copies relayHead relaySource m
      (e2.symm ▸ earlier) with low|old
  · exact .inl (e2 ▸ low)
  exact .inr ⟨u,old,e1,e2,e3⟩

#print axioms relay_return_right_archive
#print axioms marked_relay_return_right_archive
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
