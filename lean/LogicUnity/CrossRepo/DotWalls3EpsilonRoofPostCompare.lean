import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostSites
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n m:ℕ} {L K H J A A' s:O}
namespace PostSite
theorem compare (F:FullPost R n L H A m) (G:FullPost R n K J A' m)
    (reach:R 1 A (A+postWidth L m+s)) (reachK:R 1 A' (A'+postWidth K m+s))
    {u v:PostSite} (uL:fits L m s u) (vL:fits L m s v) (uK:fits K m s u) (vK:fits K m s v)
    (uv:point A L u < point A L v):
    point A' K u < point A' K v∧∀ j,1≤j→j≤n→(R j (point A' K u) (point A' K v)↔R j (point A L u) (point A L v)):=by
  let B:=F.geometry.peak
  let D:=G.geometry.peak
  cases u with
  | finite k a=>
    cases v with
    | finite l b=>
      let m:=max k l+1
      have kL:MultiFrame.fits L m 0 (k,a):=⟨by dsimp [m];omega,fun _=>uL,fun e=>False.elim (by dsimp [m] at e;omega)⟩
      have lL:MultiFrame.fits L m 0 (l,b):=⟨by dsimp [m];omega,fun _=>vL,fun e=>False.elim (by dsimp [m] at e;omega)⟩
      have kK:MultiFrame.fits K m 0 (k,a):=⟨by dsimp [m];omega,fun _=>uK,fun e=>False.elim (by dsimp [m] at e;omega)⟩
      have lK:MultiFrame.fits K m 0 (l,b):=⟨by dsimp [m];omega,fun _=>vK,fun e=>False.elim (by dsimp [m] at e;omega)⟩
      exact FullAnchor.point_compare B.base.hR B.base.hn B.base D.base (B.frames m) (D.frames m) kL lL kK lK uv
    | peak=>exact ⟨finite_lt D k uK,fun j j1 jn=>(finite_peak_edge D uK j1 jn).trans (finite_peak_edge B uL j1 jn).symm⟩
    | post l b=>exact ⟨(finite_lt D k uK).trans (peak_lt_post K A' l b),
        fun j j1 jn=>(finite_post_edge G uK vK reachK j1 jn).trans (finite_post_edge F uL vL reach j1 jn).symm⟩
  | peak=>
    cases v with
    | finite k a=>exact False.elim ((finite_lt B k vL).not_gt uv)
    | peak=>exact False.elim (lt_irrefl _ uv)
    | post k a=>exact ⟨peak_lt_post K A' k a,
        fun j j1 jn=>(peak_post_edge D j1 jn).trans (peak_post_edge B j1 jn).symm⟩
  | post k a=>
    cases v with
    | finite l b=>exact False.elim (((finite_lt B l vL).trans (peak_lt_post L A k a)).not_gt uv)
    | peak=>exact False.elim ((peak_lt_post L A k a).not_gt uv)
    | post l b=>
      have op:L*(k:O)+a < L*(l:O)+b:=(add_lt_add_iff_left (A+(L*ω+1))).1 (by simpa [point,postWidth,add_assoc] using uv)
      have e:MultiFrame.Earlier (k,a) (l,b):=(MultiFrame.off_lt_iff B.base.pos uL vL).mp op
      have kp:K*(k:O)+a < K*(l:O)+b:=(MultiFrame.off_lt_iff D.base.pos uK vK).mpr e
      refine ⟨?_,fun j j1 jn=>(later_edge G uK vK e j1 jn).trans (later_edge F uL vL e j1 jn).symm⟩
      simpa [point,postWidth,add_assoc] using (add_lt_add_iff_left (A'+(K*ω+1))).2 kp

#print axioms compare
end PostSite
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
