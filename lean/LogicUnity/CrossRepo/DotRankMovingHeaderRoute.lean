import LogicUnity.Lanes.AstraA7.OrbitRootEdgeMap

/-! Complete defect accounting for wide columns: replace equality of
named predecessor edges by an actual finite route ending below the
old mapped edge.  The repair is the route clipped by the particular
row's lower gap, not a uniform inserted point guessed from width. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawCompletionPrefix
open LogicUnity.Lanes.AstraA
open Packets Band

variable {Z U D : Pat} {t : R} {l : Site} {B : List ℕ}

def PredRoute (Z:Pat) (h:ℕ) : List ℕ→ℕ→Prop
  | [],z => predecessor Z h=z
  | x::xs,z => predecessor Z h=x ∧ PredRoute Z x xs z

private theorem chain_low {x lo n:ℕ} (q:x≤lo) :
    chainXs Z lo n x=[x] := by
  cases n with
  | zero => rfl
  | succ n => rw [chainXs,if_neg (not_lt.mpr q)]

private theorem route_chain_drop (v:Valid Z) {lo h n z:ℕ} {C:List ℕ}
    (route:PredRoute Z h C z) (stop:z≤lo) (hh:lo<h)
    (bound:h≤Z.length) (fuel:h≤n) :
    (chainXs Z lo n h).dropLast=h::C.takeWhile (fun u=>decide (lo<u)) := by
  induction C generalizing h n with
  | nil =>
    cases n with
    | zero => omega
    | succ n =>
      rw [chainXs,if_pos hh]
      change (h::chainXs Z lo n (predecessor Z h)).dropLast=_
      have r:predecessor Z h=z:=route
      rw [r,chain_low stop]
      rfl
  | cons a C ih =>
    obtain ⟨edge,rest⟩:=route
    have down:a<h:=edge ▸ predecessor_lt v (by omega:0<h) bound
    cases n with
    | zero => omega
    | succ n =>
      rw [chainXs,if_pos hh]
      change (h::chainXs Z lo n (predecessor Z h)).dropLast=_
      rw [edge]
      by_cases yes:lo<a
      · have result:=ih (h:=a) (n:=n) rest yes (by omega) (by omega)
        have ne:chainXs Z lo n a≠[]:=chain_nonempty Z lo n a
        cases e:chainXs Z lo n a with
        | nil => contradiction
        | cons u W =>
          try rw [e] at result
          simp only [List.takeWhile_cons,decide_eq_true yes,if_true]
          change h::(u::W).dropLast=h::a::C.takeWhile (fun u=>decide (lo<u))
          rw [result]
      · rw [chain_low (not_lt.mp yes)]
        simp [List.takeWhile_cons,yes]

/-- Exact completion for an arbitrary supplied predecessor route.
The path can be longer than the gap that actually needs repair;
the semantics clips it, once, at the actual lower endpoint. -/
theorem inserted_of_route (v:Valid Z) {lo h z:ℕ} {C:List ℕ}
    (route:PredRoute Z h C z) (stop:z≤lo) (hh:lo<h) (bound:h≤Z.length) :
    inserted Z lo h=C.takeWhile (fun u=>decide (lo<u)) := by
  unfold inserted
  rw [List.dropLast_drop_eq_drop_dropLast,route_chain_drop v route stop hh bound le_rfl]
  rfl

/-- Each named receiving edge is witnessed by a finite actual path
ending no later than the mapped old predecessor. -/
def RouteNamedStops (t:R) (Z:Pat) (keys:List ℕ) (rho:ℕ→List ℕ) : Prop :=
  ∀ x∈keys,Admitted t (predecessor Z x) ∧
    ∃ z,PredRoute Z (CapMap t x) (rho x) z ∧ z≤CapMap t (predecessor Z x)

theorem route_external_plan
    (pre:U++D<+:Z) (v:Valid (Z++[t])) (s:Stable Z)
    (atLo:cutLo t=U.length+1) (pos:3≤cutLo t)
    (fit:AdmittedBody t D) (shape:StackPortable l B (cutLo t) D)
    (high:∀ r∈D,suitable r.1=true→l.c≤gapHi r)
    {rho:ℕ→List ℕ} (ok:RouteNamedStops t Z (l.c::B) rho)
    {r:R} (mem:r∈D) (su:suitable r.1=true) (ext:gapHi r<cutLo t) :
    inserted Z (gapLo (mapRow (CapMap t) r)) (gapHi (mapRow (CapMap t) r)) =
      (rho (gapHi r)).takeWhile (fun u=>decide (CapMap t (gapLo r)<u)) := by
  have past:r∈Z:=pre.sublist.subset (List.mem_append_right U mem)
  have zn:2≤Z.length:=by have :=pre.length_le;simp only [List.length_append] at this;omega
  have vz:=v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) zn) (List.prefix_append ..)
  obtain ⟨j,hj,e⟩:=List.getElem_of_mem past
  have atRow:RowAt (j+1) r:=e ▸ vz.rows j hj
  have bounds:=gap_bounds atRow su
  have hiMem:gapHi r∈r.1:=by
    unfold gapHi
    rw [List.getD_eq_getElem _ _ (by have :=atRow.step_fits;omega)]
    exact List.getElem_mem ..
  have loMem:gapLo r∈r.1:=by
    unfold gapLo
    rw [List.getD_eq_getElem _ _ (by have :=atRow.step_fits;omega)]
    exact List.getElem_mem ..
  have key:gapHi r∈l.c::B:=by
    have ar:=l.ord
    have gh:=high _ mem su
    rcases shape _ mem _ hiMem with a|a|a|a|a|a
    · omega
    · omega
    · omega
    · simp [a]
    · exact List.mem_cons_of_mem _ a
    · omega
  obtain ⟨fitPrev,z,route,stop⟩:=ok _ key
  have prev_le:predecessor Z (gapHi r)≤gapLo r:=
    (triv_iff_predecessor vz bounds.1 (by omega)).mp (by
      simpa only [List.append_nil] using s [] r past su)
  have q:=rowAt_last v
  have mono:=table_mono_on q fitPrev (fit _ mem _ loMem) prev_le
  have bounded:Admitted t (cutLo t):=⟨(cuts q).1.le,.inr (.inr le_rfl)⟩
  have upper:CapMap t (gapHi r)<Z.length+1:=by
    rw [←(table_tail q).1]
    exact apEntry_strict q.increasing q.step_pos q.step_fits ext
      (actual_table_entry (fit _ mem _ hiMem)) (actual_table_entry bounded)
  have lower:CapMap t (gapLo r)<CapMap t (gapHi r):=
    apEntry_strict q.increasing q.step_pos q.step_fits bounds.1
      (actual_table_entry (fit _ mem _ loMem)) (actual_table_entry (fit _ mem _ hiMem))
  have gl:gapLo (mapRow (CapMap t) r)=CapMap t (gapLo r):=by
    change (r.1.map (CapMap t)).getD (r.2-1) 0=CapMap t (r.1.getD (r.2-1) 0)
    exact map_getD _ _ (by have :=atRow.step_fits;omega)
  have gh:gapHi (mapRow (CapMap t) r)=CapMap t (gapHi r):=by
    change (r.1.map (CapMap t)).getD r.2 0=CapMap t (r.1.getD r.2 0)
    exact map_getD _ _ (by have :=atRow.step_fits;omega)
  rw [gl,gh]
  exact inserted_of_route vz route (stop.trans mono) lower (by omega)

theorem route_named_plan
    (pre:U++D<+:Z) (v:Valid (Z++[t])) (s:Stable Z)
    (atLo:cutLo t=U.length+1) (pos:3≤cutLo t)
    (fit:AdmittedBody t D) (shape:StackPortable l B (cutLo t) D)
    (high:∀ r∈D,suitable r.1=true→l.c≤gapHi r)
    {rho:ℕ→List ℕ} (ok:RouteNamedStops t Z (l.c::B) rho)
    (k:ℕ) (hk:k<D.length) (su:suitable D[k].1=true) :
    plan Z t (Z.length+k) (mapRow (CapMap t) D[k]) =
      if moved t (gapHi D[k]) then
        (rho (gapHi D[k])).takeWhile (fun a=>decide (CapMap t (gapLo D[k])<a))
      else [] := by
  have ii:U.length+k<(U++D).length:=by simp;omega
  have iz:U.length+k<Z.length:=ii.trans_le pre.length_le
  have hr:Z.getD (cutLo t-1+(Z.length+k-Z.length)) ([],0)=D[k]:=by
    rw [atLo,Nat.add_sub_cancel,Nat.add_sub_cancel_left,List.getD_eq_getElem _ _ iz]
    exact (pre.getElem ii).symm.trans (by rw [List.getElem_append_right (by omega)];congr 1;omega)
  unfold plan
  rw [hr]
  by_cases m:moved t (gapHi D[k])
  · rw [if_pos m,if_pos m]
    exact route_external_plan pre v s atLo pos fit shape high ok (List.getElem_mem hk) su m.2
  · simp [m]

#print axioms inserted_of_route
#print axioms route_external_plan
#print axioms route_named_plan
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
