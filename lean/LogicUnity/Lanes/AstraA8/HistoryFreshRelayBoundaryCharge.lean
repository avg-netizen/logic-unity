import LogicUnity.Lanes.AstraA8.HistoryFreshRelayLiveRoom

/-! Track the old head itself. Even a non-affine
return spends this charge if its upper cut is still
outside the untouched old archive. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds

open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide

variable {A B K V : Pat} {r t q : R} {a n i : ℕ} {Γ : List ℕ} {g : ℕ→ℕ}

def sameHeadCount (a : ℕ) (V : Pat) : ℕ :=
  (V.filter (fun t=>decide (hd t=a))).length

def sameHeadRight (a c : ℕ) (V : Pat) : ℕ := sameHeadCount a (V.drop (c-1))

theorem sameHeadCount_append (a : ℕ) (U V : Pat) :
    sameHeadCount a (U++V)=sameHeadCount a U+sameHeadCount a V := by
  simp [sameHeadCount,List.filter_append]

theorem sameHeadCount_free (gap : ∀ t∈V, hd t≠a) : sameHeadCount a V=0 := by
  rw [sameHeadCount,List.filter_eq_nil_iff.mpr (fun t mt=>by simp [gap _ mt])]
  rfl

theorem sameHeadCount_sublist {U : Pat} (m : U.Sublist V) :
    sameHeadCount a U≤sameHeadCount a V :=
  (m.filter _).length_le

private theorem Ren.reflect_eq {D : ℕ→Prop} {m : ℕ} (F : Ren n m D g)
    {x y : ℕ} (dx : D x) (dy : D y) : g x=g y ↔ x=y := by
  constructor
  · intro e
    have a := (F.cmp dx dy).not.mp (by rw [e];exact Nat.lt_irrefl _)
    have b := (F.cmp dy dx).not.mp (by rw [e];exact Nat.lt_irrefl _)
    omega
  · rintro rfl
    rfl

private theorem sameHeadCount_ren {D : ℕ→Prop} {m : ℕ} (F : Ren n m D g)
    (da : D a) (dh : ∀ t∈V,D (hd t)) :
    sameHeadCount (g a) (V.map (mapRow g))=sameHeadCount a V := by
  unfold sameHeadCount
  rw [List.filter_map,List.length_map]
  congr 1
  apply List.filter_congr
  intro t mt
  simp only [Function.comp_apply,F.head,(Ren.reflect_eq F (dh _ mt) da)]

theorem sameHeadCount_sparse_move (move : SparseMove Γ i V g) (name : Names Γ i V a) :
    sameHeadCount (g a) (V.map (mapRow g))=sameHeadCount a V := by
  apply sameHeadCount_ren move.ren name
  intro t mt
  unfold hd
  cases e : t.1 with
  | nil => exact .inl (by decide)
  | cons x T => exact .inr (.inr (.inr ⟨t,mt,by rw [e];simp⟩))

/-- Prefix exposed just before a copied donor becomes
terminal, regardless of which of its upper columns
were affine. -/
theorem prefix_before_return_is_mapped_prefix {P : Pat}
    (v : Valid P) (vr : Valid (P++[r])) (high : 3≤hd r)
    (out : Valid (P++(spanRows P r).map (mapRow (act r))))
    (pre : K++[mapRow (act r) t]<+:P++(spanRows P r).map (mapRow (act r)))
    (mt : t∈spanRows P r) :
    K=P++((spanRows P r).take (fromEnd t.1 2-cutLo r)).map (mapRow (act r)) := by
  have kk : K.length<(K++[mapRow (act r) t]).length := by simp
  have on : RowAt (K.length+1) ((K++[mapRow (act r) t])[K.length]) :=
    (pre.getElem kk).symm ▸ out.rows K.length (kk.trans_le pre.length_le)
  have image : fromEnd (mapRow (act r) t).1 2=K.length+1 := by
    simpa only [List.getElem_concat_length] using on.own
  have row := rowAt_last vr
  have zero : act r 0=0 := (act_ren row high).fix _ (by omega)
  rw [RawNodeProjection.mapped_fromEnd _ zero] at image
  have own : cutLo r≤fromEnd t.1 2 := by
    obtain ⟨j,jl,e⟩ := List.getElem_of_mem mt
    obtain ⟨z,h⟩ := span_get j jl
    rw [←e,h,(v.rows _ z).own]
    omega
  rw [act,if_neg (by omega),row.own] at image
  have cutsR := cuts row
  have len : K.length=P.length+(fromEnd t.1 2-cutLo r) := by omega
  have eqK := List.prefix_iff_eq_take.mp ((List.prefix_append K [_]).trans pre)
  rw [len,List.take_append,List.take_of_length_le (by omega),←List.map_take] at eqK
  simpa only [Nat.add_sub_cancel_left] using eqK

/-- The same-head charge decreases whenever the
returned upper cut remains outside the untouched old
archive. This includes a boundary-hitting non-affine
rewind, because the intermediate block has no row
with the old head. -/
theorem bounce_outside_archive_spends_same_head
    (vA : Valid A) (v : Valid (A++B)) (vr : Valid (A++B++[r]))
    (high : 3≤a) (ahead : a<hd r) (head : hd t=a)
    (gap : HeadGap B a (hd r))
    (fit : Fits r (spanRows (A++B) r))
    (out : Valid ((A++B)++(spanRows (A++B) r).map (mapRow (act r))))
    (pre : K++[mapRow (act r) t]<+:(A++B)++(spanRows (A++B) r).map (mapRow (act r)))
    (m : t∈spanRows (A++B) r) (outside : A.length<cutHi (mapRow (act r) t)) :
    sameHeadRight a (cutHi (mapRow (act r) t)) K<sameHeadRight a (cutLo r) A := by
  have row := rowAt_last vr
  have rHigh : 3≤hd r := by omega
  have bound : hd r≤cutLo r := head_le_cut row.increasing row.step_fits
  have pos : 0<cutLo r := by omega
  have old := right_donor_of_head_gap vA v pos gap m (by omega) (by omega)
  have own := (Five.addr vA (List.mem_of_mem_drop old)).2.1
  have oldLo := Five.drop_addr vA old
  let L := (spanRows (A++B) r).take (fromEnd t.1 2-cutLo r)
  have eq := prefix_before_return_is_mapped_prefix v vr rHigh out pre m
  change K=(A++B)++L.map (mapRow (act r)) at eq
  have exposed : K.drop A.length=B++L.map (mapRow (act r)) := by
    rw [eq,List.append_assoc,List.drop_left]
  have sub : (K.drop (cutHi (mapRow (act r) t)-1)).Sublist (K.drop A.length) := by
    let d := cutHi (mapRow (act r) t)-1-A.length
    have e : A.length+d=cutHi (mapRow (act r) t)-1 := by dsimp [d];omega
    rw [←e,←List.drop_drop]
    exact List.drop_sublist _ _
  have bNone : sameHeadCount a B=0 := sameHeadCount_free
    (fun z mz=>fun e=>(gap _ mz).elim (by omega) (by omega))
  have dom : Dom r a := by
    intro below
    refine ⟨a,?_⟩
    have notPast : ¬fromEnd r.1 (r.2+1)<a := by
      change ¬cutHi r<a
      have := (cuts row).1
      omega
    have b : a<r.1.headD 0 := ahead
    rw [apEntry,if_neg notPast,if_pos b]
  have copyEq : sameHeadCount a (L.map (mapRow (act r)))=sameHeadCount a L := by
    rw [←Loose.fix row ahead]
    conv_rhs => rw [Loose.fix row ahead]
    apply sameHeadCount_ren (act_ren row rHigh) dom
    intro z mz
    have ms := List.mem_of_mem_take mz
    obtain ⟨_,zrow⟩ := row_mem v (sub_span ms)
    exact fit.dom _ ms _ (head_mem zrow)
  have listLimit : (L++[t]).Sublist (A.drop (cutLo r-1)) := by
    have also : (spanRows (A++B) r).take ((fromEnd t.1 2-cutLo r)+1)=L++[t] := by
      obtain ⟨j,jl,e⟩ := List.getElem_of_mem m
      obtain ⟨k,h⟩ := span_get j jl
      have idx : fromEnd t.1 2-cutLo r=j := by
        rw [←e,h,(v.rows _ k).own]
        omega
      unfold L
      rw [idx,List.take_succ_eq_append_getElem jl,e]
    rw [←also,spanRows,List.take_take,List.drop_append_of_le_length (by
      omega),List.take_append_of_le_length]
    · exact List.take_sublist _ _
    rw [List.length_drop]
    omega
  have cap := sameHeadCount_sublist (a:=a) sub
  rw [exposed,sameHeadCount_append,bNone,Nat.zero_add,copyEq] at cap
  have spend := sameHeadCount_sublist (a:=a) listLimit
  have one : sameHeadCount a [t]=1 := by simp [sameHeadCount,head]
  rw [sameHeadCount_append,one] at spend
  exact lt_of_le_of_lt cap (lt_of_lt_of_le (Nat.lt_succ_self _) spend)

/-- A width-six step-two action does not create any
strictly later old image: an image above its upper
cut is in the new affine tail. -/
theorem step_two_above_upper_is_affine {x : ℕ}
    (row : RowAt n q) (width : q.1.length=6) (step : q.2=2)
    (d : Dom q x) (late : cutHi q<act q x) : cutLo q≤x := by
  have hcut : hd q≤cutLo q := head_le_cut row.increasing row.step_fits
  by_contra! old
  by_cases below : x<hd q
  · rw [Loose.fix row below] at late
    have := (cuts row).1
    omega
  have two := step_two_exact row width step
  rcases step_two_inputs_all row width step (by omega) old d with e|e
  · rw [e,two.2.1] at late
    have := (cuts row).1
    omega
  rw [e,two.2.2.1,step_two_target_eq_upper width step] at late
  omega

/-- At a sparsely reindexed supported relay the
receiving column lands in the new block, not in the
old arbitrary test archive. The more general support
test may already have changed every unmapped address. -/
theorem sparse_relay_receiving_in_new_band {u : R} {m : ℕ}
    (row : RowAt n q) (width : q.1.length=6) (step : q.2=2)
    (dom : ∀ x∈u.1,Dom q x)
    (move : SparseMove Γ n ((V++[u]).map (mapRow (act q))) g)
    (pin : A.length+1=g n) (upper : cutHi q∈Γ)
    (eq : r=mapRow (g∘act q) u) (tag : RowAt m r)
    (rWidth : r.1.length=6) (rStep : r.2=3) (rHigh : 3≤hd r)
    (cut : cutLo r=g (cutHi q)) : A.length<History.receiving r := by
  have mem : History.receiving r∈r.1 := by
    unfold History.receiving
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have beyond : g (cutHi q)<History.receiving r := by
    have c := (cuts tag).1
    have h := History.step_three_upper tag rWidth rStep rHigh
    omega
  rw [eq] at mem beyond ⊢
  obtain ⟨x,hx,img⟩ := List.mem_map.mp mem
  change g (act q x)=_ at img
  have nm : Names Γ n ((V++[u]).map (mapRow (act q))) (act q x) :=
    .inr (.inr (.inr ⟨mapRow (act q) u,List.mem_map_of_mem (by simp),List.mem_map_of_mem hx⟩))
  have past : cutHi q<act q x :=
    (move.ren.cmp (.inr (.inl upper)) nm).mp (by rwa [img])
  have affine := step_two_above_upper_is_affine row width step (dom _ hx) past
  have b := (cuts row)
  have tail : n≤act q x := by
    rw [act,if_neg (by omega),row.own]
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le tail
  change g (act q x)=_ at img
  rw [e,move.tail,←pin] at img
  omega

/-- Unless a same-head return strictly rewinds its
upper cut to the left of the relay head, it spends an
old same-head donor. This includes the non-affine
boundary case: that upper cut jumps into the new band
even though the source stays fixed to its left. -/
theorem same_head_bounce_spends_or_strict_left
    (vA : Valid A) (v : Valid (A++B)) (vr : Valid (A++B++[r]))
    (high : 3≤a) (ahead : a<hd r) (head : hd t=a)
    (gap : HeadGap B a (hd r)) (rWidth : r.1.length=6) (rStep : r.2=3)
    (recv : A.length<History.receiving r)
    (fit : Fits r (spanRows (A++B) r))
    (out : Valid ((A++B)++(spanRows (A++B) r).map (mapRow (act r))))
    (pre : K++[mapRow (act r) t]<+:(A++B)++(spanRows (A++B) r).map (mapRow (act r)))
    (mt : t∈spanRows (A++B) r) :
    sameHeadRight a (cutHi (mapRow (act r) t)) K<sameHeadRight a (cutLo r) A ∨
      (cutHi t<hd r ∧ cutHi (mapRow (act r) t)=cutHi t ∧
        cutLo (mapRow (act r) t)=cutLo t) := by
  have row := rowAt_last vr
  have rHigh : 3≤hd r := by omega
  have zero : act r 0=0 := (act_ren row rHigh).fix _ (by omega)
  have hiMap : cutHi (mapRow (act r) t)=act r (cutHi t) := by
    change fromEnd (mapRow (act r) t).1 (t.2+1)=_
    exact RawNodeProjection.mapped_fromEnd _ zero _ _
  have tRow := (row_mem v (sub_span mt)).choose_spec
  by_cases rewind : cutHi t<hd r
  · exact .inr ⟨rewind,hiMap.trans (Loose.fix row rewind),
      (Five.map_cut tRow _).trans (Loose.fix row ((cuts tRow).1.trans rewind))⟩
  apply Or.inl
  apply bounce_outside_archive_spends_same_head vA v vr high ahead head gap fit out pre mt
  rw [hiMap]
  by_cases affine : cutLo r≤cutHi t
  · rw [act,if_neg (by omega),row.own,List.length_append]
    have b := (cuts row)
    rw [List.length_append] at b
    omega
  have tm : cutHi t∈t.1 :=
    end_mem (by have := tRow.step_pos;omega) (by have := tRow.step_fits;omega)
  obtain ⟨le,e⟩ := step_three_old_read row rWidth rStep (by omega) (fit.dom _ mt _ tm)
  rw [e,replaceHead,if_pos (by omega)]
  exact recv

#print axioms prefix_before_return_is_mapped_prefix
#print axioms bounce_outside_archive_spends_same_head
#print axioms step_two_above_upper_is_affine
#print axioms sparse_relay_receiving_in_new_band
#print axioms same_head_bounce_spends_or_strict_left

end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
