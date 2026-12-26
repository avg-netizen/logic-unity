-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightExpandAdjoint; 54 of 72 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightExpandGeometry

/-! # DotWilkenHeightExpandAdjoint

7 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`lower_lift_cut`, `lower_mono`, `expand_code`, `expand_fixed`, `expand_ge_base`, `relative_project_fixed`,
`relative_project_root`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonIncompressible

theorem lower_lift_cut {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x y : O} (aa : α<A) (ep : (ω:O)^α=α) (vx : v≤x) :
    lowerChart rows α v x<y ↔ x<liftChart rows α v y := by
  exact not_le.symm.trans ((not_congr (chart_adjunction hR aa ep vx)).symm.trans not_le)

theorem lower_mono {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x y : O} (aa : α<A) (ep : (ω:O)^α=α) (vx : v≤x) (xy : x≤y) :
    lowerChart rows α v x≤lowerChart rows α v y :=
  (chart_adjunction hR aa ep (vx.trans xy)).mp ((chart_lower_bound hR aa ep vx).trans xy)

theorem expand_code {rows : Rows} (hR : presents (·≤2) false rows)
    {α v L : O} (aa : α<A) (ep : (ω:O)^α=α) {Z : Finset O} {g : O→O}
    (E : Expansion (rows:=rows) α v L Z g) {z : O} (hz : z∈Z) :
    lowerChart rows α v (expandCover rows α v g z)=g (lowerChart rows α v z) := by
  let k := kappaVal rows α
  let low := lowerChart rows α v
  let p := pin v k
  let r := rem v k
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  obtain ⟨a,e⟩ := E.constants z hz
  have direct : expandCover rows α v g z=(v+k*a)+r z := by
    change liftChart rows α v (g (low (p z)))+r z=_
    rw [e,←add_zero (α*a),lift_mul_add ap,kappaVal_zero hR,add_zero]
  have c := chart_coords (v:=v) (q:=a) (r:=r z) (rem_lt kp)
  rw [direct,lowerChart,c.1,c.2,E.clip _ hz,e]

theorem expand_fixed {rows : Rows} (hR : presents (·≤2) false rows)
    {α v : O} (aa : α<A) (ep : (ω:O)^α=α) {g : O→O} {z : O}
    (vz : v≤z) (e : g (lowerChart rows α v (pin v (kappaVal rows α) z)) =
          lowerChart rows α v (pin v (kappaVal rows α) z)) :
    expandCover rows α v g z=z := by
  rw [expandCover,e,chart_anchors hR aa ep,slot_split vz]

theorem expand_ge_base (rows : Rows) (α v : O) (g : O→O) (z : O) :
    v≤expandCover rows α v g z := (chart_base_le ..).trans le_self_add

theorem relative_project_fixed {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x : O} (aa : α<A) (ep : (ω:O)^α=α) {f : O→O}
    (e : f (liftChart rows α v (rhoPin α x))=liftChart rows α v (rhoPin α x)) :
    pullRelative rows α v f x=x := by
  rw [pullRelative,e,(chart_coordinates hR aa ep).1]
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  have c := chart_coords (v:=0) (q:=x/α) (r:=0) ap
  simp only [zero_add,add_zero,slot,Ordinal.sub_zero] at c
  rw [rhoPin,c.1,Ordinal.div_add_mod]

theorem relative_project_root {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x : O} (aa : α<A) (ep : (ω:O)^α=α) {f : O→O}
    (d : α∣x) (fv : v≤f (liftChart rows α v x)) (fd : kappaVal rows α∣f (liftChart rows α v x))
    (vd : kappaVal rows α∣v) :
    liftChart rows α v (pullRelative rows α v f x)=f (liftChart rows α v x) := by
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  rw [pullRelative,rhoPin_eq_of_dvd ap d]
  have rz : x%α=0 := (RnCarlson2016Part1Sec2.rem_eq_zero_iff_dvd ap).mpr d
  rw [rz,lift_mul_add ap,kappaVal_zero hR,add_zero]
  have E := slot_split (k:=kappaVal rows α) fv
  rw [(rem_eq_zero_iff (zero_lt_one.trans (native_kappa_gt_one hR aa ep)) vd fv).mpr fd,
    add_zero] at E
  exact E

end LogicUnity.CrossRepo.DotWilkenHeight
