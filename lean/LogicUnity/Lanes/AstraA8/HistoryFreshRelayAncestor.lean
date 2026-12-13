import LogicUnity.Lanes.AstraA8.HistoryFreshRelaySourceFork

/-! A relay bounce with an affine upper cut does not
open a new right archive. The right archive remaining
when the return is reached is an exact mapped slice
strictly before the return's own donor. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {P K : Pat} {r t u : R}

private theorem span_owner_interval (v : Valid P) (vr : Valid (P++[r]))
    (pos : 0<cutLo r) (m : t∈spanRows P r) :
    cutLo r≤fromEnd t.1 2 ∧ fromEnd t.1 2<cutHi r := by
  obtain ⟨j,jl,rfl⟩ := List.getElem_of_mem m
  obtain ⟨k,e⟩ := span_get j jl
  rw [e,(v.rows _ k).own]
  have cut : cutHi r≤P.length+1 := (cuts (rowAt_last vr)).2
  have len : (spanRows P r).length=cutHi r-cutLo r := by
    simp only [spanRows,List.length_take,List.length_drop]
    omega
  rw [len] at jl
  omega

private theorem owner_in_prefix (v : Valid P) (pre : K<+:P) (m : u∈P)
    (lo : fromEnd u.1 2≤K.length) : u∈K := by
  obtain ⟨j,jl,rfl⟩ := List.getElem_of_mem m
  rw [(v.rows j jl).own] at lo
  have jk : j<K.length := by omega
  exact pre.getElem jk ▸ List.getElem_mem jk

/-- An advancing old source uses the head of the relay
as its native source. Any later native column, in
particular the excluded upper endpoint, is affine.
The conclusion applies to every legal returned width. -/
theorem relay_advance_has_affine_upper (v : Valid P) (vr : Valid (P++[r]))
    (width : r.1.length=6) (step : r.2=3)
    (fit : Fits r (spanRows P r)) (m : t∈spanRows P r)
    (p : src t=hd r) (head : 3≤hd t) : cutLo r≤cutHi t := by
  obtain ⟨i,tag⟩ := row_mem v (sub_span m)
  have eq : src t=cutLo t := if_neg (by omega)
  have h : cutLo t<cutHi t := (cuts tag).1
  by_contra! old
  have dom := fit.dom _ m _ (end_mem (by have := tag.step_pos;omega)
    (by have := tag.step_fits;omega) : cutHi t∈t.1)
  have le := (step_three_old_read (rowAt_last vr) width step old dom).1
  omega

/-- When the bounce's upper cut is affine, the exact
right donor candidates in its prefix are copies of
earlier native donors from the preceding read. No
untouched old archive row belongs to this interval.
The excluded upper cut of the bounce is *included*
in the lower bound for the next right read. -/
theorem affine_bounce_right_donors_iff
    (v : Valid P) (vr : Valid (P++[r])) (high : 3≤hd r)
    (out : Valid (P++(spanRows P r).map (mapRow (act r))))
    (pre : K++[mapRow (act r) t]<+:P++(spanRows P r).map (mapRow (act r)))
    (mt : t∈spanRows P r) (affine : cutLo r≤cutHi t) :
    u∈K.drop (cutHi (mapRow (act r) t)-1) ↔
      ∃ z∈spanRows P r, cutHi t≤fromEnd z.1 2 ∧
        fromEnd z.1 2<fromEnd t.1 2 ∧ u=mapRow (act r) z := by
  let D := P++(spanRows P r).map (mapRow (act r))
  have row := rowAt_last vr
  have baseCut : hd r≤cutLo r := head_le_cut row.increasing row.step_fits
  have cutPos : 0<cutLo r := by omega
  have zero : act r 0=0 := (act_ren row high).fix _ (by omega)
  let δ := (P.length+1-cutLo r)
  have shift {x : ℕ} (lo : cutLo r≤x) : act r x=x+δ := by
    rw [act,if_neg (by omega),row.own]
  have upper : cutHi (mapRow (act r) t)=cutHi t+δ := by
    change fromEnd (mapRow (act r) t).1 (t.2+1)=_
    rw [RawNodeProjection.mapped_fromEnd _ zero]
    exact shift affine
  have owner {z : R} (m : z∈spanRows P r) :
      fromEnd (mapRow (act r) z).1 2=fromEnd z.1 2+δ := by
    rw [RawNodeProjection.mapped_fromEnd _ zero]
    exact shift (span_owner_interval v vr cutPos m).1
  have finalLen : fromEnd (mapRow (act r) t).1 2=K.length+1 := by
    have kk : K.length<(K++[mapRow (act r) t]).length := by simp
    have atEnd := out.rows K.length (kk.trans_le pre.length_le)
    have tag : RowAt (K.length+1) ((K++[mapRow (act r) t])[K.length]) :=
      (pre.getElem kk).symm ▸ atEnd
    simpa only [List.getElem_concat_length] using tag.own
  have kPre : K<+:D := (List.prefix_append K [_]).trans pre
  have kValid : Valid K := by
    have oldLen : P.length≤K.length := by
      rw [owner mt] at finalLen
      have tag := (span_owner_interval v vr cutPos mt).1
      have limit := (cuts row).2
      dsimp [δ] at finalLen
      omega
    exact out.prefix (List.prefix_of_prefix_length_le out.starts kPre
      (v.base_len.trans oldLen)) kPre
  constructor
  · intro m
    have mK := List.mem_of_mem_drop m
    have incl : u∈D := kPre.subset mK
    have low := Five.drop_addr kValid m
    have hi := (Five.addr kValid mK).2.1
    rw [upper] at low
    have notOld : u∉P := by
      intro old
      have own := (Five.addr v old).2.1
      have limit := (cuts row).2
      dsimp [δ] at low
      omega
    change u∈P++(spanRows P r).map (mapRow (act r)) at incl
    obtain ⟨z,mz,eq⟩ := List.mem_map.mp ((List.mem_append.mp incl).resolve_left notOld)
    rw [←eq,owner mz] at low hi
    rw [owner mt] at finalLen
    exact ⟨z,mz,by omega,by omega,eq.symm⟩
  · rintro ⟨z,mz,le,lt,rfl⟩
    have mD : mapRow (act r) z∈D :=
      List.mem_append_right _ (List.mem_map_of_mem mz)
    apply Five.in_drop kValid (owner_in_prefix out kPre mD ?_)
    · rw [upper,owner mz]
      omega
    rw [owner mz]
    rw [owner mt] at finalLen
    omega

/-- Number of addresses available for a same-head
right-archive restart in a literal caller. -/
def rightRoom (q : R) : ℕ := fromEnd q.1 2-cutHi q

/-- The right archive strictly shrinks at every
literal non-earlier relay followed by a same-head (or
in-between) affine bounce. The width of the caller's
old right archive, not the size of either new copy,
is the descent measure. -/
theorem affine_bounce_shrinks_right_room {W B : Pat} {q : R}
    (v : Valid W) (start : Valid (W++[q])) (placed : Valid (W++B))
    (next : Valid (W++B++[r])) (high : 3≤hd q)
    (width : q.1.length=6) (step : q.2=2) (fit : Fits q (spanRows W q))
    (copies : B⊆(spanRows W q).map (mapRow (act q)))
    (rHead : hd r=cutLo q) (rSource : src r=History.receiving q)
    (mt : t∈spanRows (W++B) r) (bounce : hd q≤hd t) (earlier : hd t<hd r)
    (affine : cutLo r≤cutHi t) :
    rightRoom (mapRow (act r) t)<rightRoom q := by
  have old := (relay_return_right_archive v start placed next high width step
    fit copies rHead rSource mt earlier).resolve_left (not_lt.mpr bounce)
  have tMax := (Five.addr v (List.mem_of_mem_drop old)).2.1
  have rHigh : 3≤hd r := by
    rw [rHead]
    exact high.trans (head_le_cut (rowAt_last start).increasing (rowAt_last start).step_fits)
  have rCut : cutLo r=cutHi q := by
    have e : src r=cutLo r := if_neg (by omega)
    exact e.symm.trans (rSource.trans (step_two_target_eq_upper width step))
  have pos : 0<cutLo r := by
    have e : hd r≤cutLo r := head_le_cut (rowAt_last next).increasing
      (rowAt_last next).step_fits
    omega
  have tOwn := (span_owner_interval placed next pos mt).1
  have rn := rowAt_last next
  let δ := (W++B).length+1-cutLo r
  have shift {x : ℕ} (lo : cutLo r≤x) : act r x=x+δ := by
    rw [act,if_neg (by omega),rn.own]
  have zero : act r 0=0 := (act_ren rn rHigh).fix _ (by omega)
  have e : cutHi (mapRow (act r) t)=cutHi t+δ := by
    change fromEnd (mapRow (act r) t).1 (t.2+1)=_
    rw [RawNodeProjection.mapped_fromEnd _ zero]
    exact shift affine
  unfold rightRoom
  rw [e,RawNodeProjection.mapped_fromEnd _ zero,shift tOwn,(rowAt_last start).own]
  rw [rCut] at affine
  omega

/-- In particular, even when the source moves forward,
an exact pair of literal calls spends old right room.
Every non-root high advance meets the affine premise. -/
theorem advancing_bounce_shrinks_right_room {W B : Pat} {q : R}
    (v : Valid W) (start : Valid (W++[q])) (placed : Valid (W++B))
    (next : Valid (W++B++[r])) (high : 3≤hd q)
    (width : q.1.length=6) (step : q.2=2) (fit : Fits q (spanRows W q))
    (copies : B⊆(spanRows W q).map (mapRow (act q)))
    (rHead : hd r=cutLo q) (rSource : src r=History.receiving q)
    (rWidth : r.1.length=6) (rStep : r.2=3) (rFit : Fits r (spanRows (W++B) r))
    (mt : t∈spanRows (W++B) r) (bounce : hd q≤hd t) (earlier : hd t<hd r)
    (advance : src t=hd r) :
    rightRoom (mapRow (act r) t)<rightRoom q :=
  affine_bounce_shrinks_right_room v start placed next high width step fit copies rHead
    rSource mt bounce earlier
    (relay_advance_has_affine_upper placed next rWidth rStep rFit mt advance (high.trans bounce))

#print axioms relay_advance_has_affine_upper
#print axioms affine_bounce_right_donors_iff
#print axioms advancing_bounce_shrinks_right_room

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
