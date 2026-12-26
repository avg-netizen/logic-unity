import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostLocal
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n m:ℕ} {L K H J A A' s:O}
namespace PostSite
def localFits (L:O) (m:ℕ):PostSite→Prop
  | .finite _ a=>a<L
  | .peak=>True
  | .post k a=>MultiFrame.fits L m 0 (k,a)

theorem localK {k:ℕ} {a:O} (h:localFits L m (.post k a)):k<m:=by
  have f:MultiFrame.fits L m 0 (k,a):=h
  rcases f.1.lt_or_eq with low|eq
  · exact low
  · exact False.elim (not_lt_zero (f.2.2 eq))

theorem local_compare (F:PostGeometry R n L H A m) (G:PostGeometry R n K J A' m)
    {u v:PostSite} (uL:localFits L m u) (vL:localFits L m v) (uK:localFits K m u) (vK:localFits K m v)
    (uv:point A L u < point A L v):
    point A' K u < point A' K v∧∀ j,1≤j→j≤n→(R j (point A' K u) (point A' K v)↔R j (point A L u) (point A L v)):=by
  let B:=F.peak
  let D:=G.peak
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
        fun j j1 jn=>(local_finite_post_edge G uK (localK vK) (vK.2.1 (localK vK)) j1 jn).trans (local_finite_post_edge F uL (localK vL) (vL.2.1 (localK vL)) j1 jn).symm⟩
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
      refine ⟨?_,fun j j1 jn=>(local_later_edge G uK vK e j1 jn).trans (local_later_edge F uL vL e j1 jn).symm⟩
      simpa [point,postWidth,add_assoc] using (add_lt_add_iff_left (A'+(K*ω+1))).2 kp

#print axioms local_compare
end PostSite
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
