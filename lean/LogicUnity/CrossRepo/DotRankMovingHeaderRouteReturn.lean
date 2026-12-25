import LogicUnity.CrossRepo.DotRankMovingHeaderRoute

namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawCompletionPrefix
open LogicUnity.Lanes.AstraA
open Packets Band

variable {Z U D : Pat} {t : R} {l : Site} {B : List ℕ}

def routeRepair (t:R) (rho:ℕ→List ℕ) (r:R) : Row :=
  if suitable r.1=true ∧ moved t (gapHi r) then
    (rho (gapHi r)).takeWhile (fun a=>decide (CapMap t (gapLo r)<a))
  else []

/-- Direct rendering of the donor, with its named routes. It neither
reads the recipient tape nor performs a search through raw calls. -/
def routeReturn (t:R) (rho:ℕ→List ℕ) : ℕ→Pat→Pat
  | _,[]=>[]
  | i,r::D=>
    let w:=mapRow (CapMap t) r
    let T:=routeRepair t rho r
    faces w (i+1) T++(routeReturn t rho (i+1) D).map (laterRow (i+1) T.length)

private theorem render_route (p:ℕ→R→Row) (i:ℕ) (D:Pat)
    (rho:ℕ→List ℕ)
    (work:∀ k (hk:k<D.length),suitable D[k].1=true→
      p (i+k) (mapRow (CapMap t) D[k]) =
        if moved t (gapHi D[k]) then
          (rho (gapHi D[k])).takeWhile (fun u=>decide (CapMap t (gapLo D[k])<u))
        else []) :
    attach p i (tr (CapMap t) D)=routeReturn t rho i D := by
  induction D generalizing i with
  | nil => rfl
  | cons r D ih =>
    have rest:=ih (i+1) (fun k hk su=>by
      have q:=work (k+1) (by simp;omega) (by exact su)
      change p (i+(k+1)) (mapRow (CapMap t) D[k]) =
        (if moved t (gapHi D[k]) then (rho (gapHi D[k])).takeWhile (fun u=>decide (CapMap t (gapLo D[k])<u)) else []) at q
      simpa only [Nat.add_assoc,Nat.add_comm 1 k] using q)
    change attach p i (mapRow (CapMap t) r::tr (CapMap t) D)=_
    rw [attach,routeReturn,rest]
    by_cases su:suitable r.1=true
    · have h:=work 0 (by simp) su
      simp only [Nat.add_zero,List.getElem_cons_zero] at h
      have sm:suitable (mapRow (CapMap t) r).1=true:=by simpa [mapRow,suitable] using su
      rw [if_pos sm,h]
      simp only [routeRepair,su,true_and]
      rfl
    · have no:=Bool.eq_false_of_not_eq_true su
      have sm:suitable (mapRow (CapMap t) r).1=false:=by simpa [mapRow,suitable] using no
      simp only [sm,Bool.false_eq_true,if_false,routeRepair,no,false_and]

/-- Exact raw M for every admissible portable donor with the given
finite named routes, including arbitrarily many non-silent edges. -/
theorem route_return_M
    (pre:U++D<+:Z) (v:Valid (Z++[t])) (s:Stable Z)
    (atLo:cutLo t=U.length+1) (atHi:cutHi t=U.length+D.length+1)
    (pos:3≤cutLo t) (fit:AdmittedBody t D)
    (shape:StackPortable l B (cutLo t) D)
    (high:∀ r∈D,suitable r.1=true→l.c≤gapHi r)
    {rho:ℕ→List ℕ} (ok:RouteNamedStops t Z (l.c::B) rho) :
    M (Z++[t])=some (Z++routeReturn t rho Z.length D) := by
  have cp:=actual_table_copy pre atLo atHi pos fit v
  rw [M_attach v s cp,render_route _ _ _ rho
    (work:=by exact fun k hk su=>route_named_plan pre v s atLo pos fit shape high ok k hk su)]

private theorem route_faces_len (r:R) (i:ℕ) (T:Row) :
    (faces r i T).length=T.length+1 := by
  by_cases q:T=[]
  · simp [faces,q]
  · rw [faces,if_neg q]
    have len:((T.insertionSort (·≤·)).length)=T.length:=(List.perm_insertionSort ..).length_eq
    simp [compBlock,len]

theorem route_return_len (rho:ℕ→List ℕ) (i:ℕ) (D:Pat) :
    (routeReturn t rho i D).length=D.length+(D.map (fun r=>(routeRepair t rho r).length)).sum := by
  induction D generalizing i with
  | nil => rfl
  | cons r D ih =>
    rw [routeReturn,List.length_append,List.length_map,route_faces_len,ih]
    simp
    omega

#print axioms route_return_M
#print axioms route_return_len
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
