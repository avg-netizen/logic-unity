-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightCommonOffset; 168 of 185 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightOrderReductionBar

/-! # DotWilkenHeightCommonOffset

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`bar_inside_core`, `common_offset_rows`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A rel1 rel2 admissible_epsilon native_kappa_gt_one)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

open RnKappaIndex (laws)

open RnSerialCalibration (rows_le rows_refl rows2_rows1)

open RnCarlsonRecurrence (smallInterval_recurrence)

theorem bar_inside_core {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ x : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (hx : x∈blockJBar rows α ξ) : x<Alexander313.Carlson.coreBound := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  exact ((mem_compI_iff_exists_blockJBar hR a1 aa ai).2 ⟨ξ,ξμ,hx⟩).2.trans_lt
    (lhVal_lt_coreBound aa)

theorem native_grid_to_residual {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ i j s : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (ip : 0 < i) (sk : s<kappaVal rows α)
    (hy : nuVal rows α ξ+kappaVal rows α*j+s∈blockJBar rows α ξ) :
    (rows 1 (nuVal rows α ξ+kappaVal rows α*i)
      (nuVal rows α ξ+kappaVal rows α*j+s) ↔ rel1 α (α*i) (α*j+kIndex s)) ∧
    (rows 2 (nuVal rows α ξ+kappaVal rows α*i)
      (nuVal rows α ξ+kappaVal rows α*j+s) ↔ s=0 ∧ rel2 α (α*i) (α*j)) := by
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let l := liftChart rows α v
  have m := chart_strictMono (v:=v) hR aa ep
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vd := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have ki := (lt_kappaVal_iff_kIndex_lt hR aa).1 sk
  have li : l (α*i)=v+k*i := by
    change liftChart rows α v (α*i)=_
    rw [←add_zero (α*i),lift_mul_add ap,kappaVal_zero hR,add_zero]
  have lj : l (α*j)=v+k*j := by
    change liftChart rows α v (α*j)=_
    rw [←add_zero (α*j),lift_mul_add ap,kappaVal_zero hR,add_zero]
  have lys : l (α*j+kIndex s)=v+k*j+kappaVal rows (kIndex s) := lift_mul_add ki
  have kLe := kappaVal_le_of_kIndex_eq hR (ki.trans aa) (rfl : kIndex s=kIndex s)
  have jbar : l (α*j+kIndex s)∈blockJBar rows α ξ :=
    bar_down hy (chart_base_le ..) (lys.trans_le ((add_le_add_iff_left _).2 kLe))
  have p : 0<α*i := mul_pos ap ip
  have E := (chart_order_reduction_bar hR aa ep ξμ p jbar (bar_inside_core hR aa ep ξμ jbar)).1
  refine ⟨?_,?_⟩
  · constructor
    · intro rr
      have xd : k∣v+k*i := dvd_add vd (dvd_mul_right _ _)
      have xle : v+k*i≤v+k*j+s := (laws hR).le rr
      have pp : v+k*i≤pin v k (v+k*j+s) := dvd_le_pin kp vd xd le_self_add xle
      have es : pin v k (v+k*j+s)=v+k*j := by
        change v+k*slot v k (v+k*j+s)=_
        rw [(chart_coords sk).1]
      rw [es] at pp
      apply E.2
      change rows 1 (l (α*i)) (l (α*j+kIndex s))
      rw [li]
      have bnd : v+k*j≤l (α*j+kIndex s) := lys.symm ▸ (le_self_add : v+k*j≤(v+k*j)+kappaVal rows (kIndex s))
      exact (laws hR).between rr (pp.trans bnd)
        (lys.trans_le ((add_le_add_iff_left _).2 kLe))
    · intro rr
      have cr := E.1 rr
      change rows 1 (l (α*i)) (l (α*j+kIndex s)) at cr
      rw [li,lys] at cr
      exact (laws hR).trans cr (residual_from_root hR aa ep (dvd_add vd (dvd_mul_right _ _)) sk)
  · constructor
    · intro rr
      have out := dvd_of_rowTwo_dvd hR a1 aa ai (dvd_add vd (dvd_mul_right _ _)) rr
      have z := (rem_eq_zero_iff kp vd (show v≤v+k*j+s from le_self_add.trans le_self_add)).2 out
      rw [(chart_coords sk).2] at z
      refine ⟨z,?_⟩
      subst s
      simp only [add_zero] at hy rr
      have jy := (lj.symm ▸ hy : l (α*j)∈blockJBar rows α ξ)
      exact (chart_order_reduction_bar hR aa ep ξμ p jy (bar_inside_core hR aa ep ξμ jy)).2.2
        (by change rows 2 (l (α*i)) (l (α*j)); rwa [li,lj])
    · rintro ⟨rfl,rr⟩
      simp only [add_zero] at hy ⊢
      have jy := (lj.symm ▸ hy : l (α*j)∈blockJBar rows α ξ)
      have nat := (chart_order_reduction_bar hR aa ep ξμ p jy (bar_inside_core hR aa ep ξμ jy)).2.1 rr
      change rows 2 (l (α*i)) (l (α*j)) at nat
      rwa [li,lj] at nat

theorem native_offset_comparison {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ x y : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (xy : x<y) (hy : nuVal rows α ξ+y∈blockJBar rows α ξ) :
    let k := kappaVal rows α
    let i := x/k
    let j := y/k
    let r := x%k
    let s := y%k
    (rows 1 (nuVal rows α ξ+x) (nuVal rows α ξ+y) ↔
      if x=0 then True else if r=0 then rel1 α (α*i) (α*j+kIndex s) else i=j ∧ rows 1 r s) ∧
    (rows 2 (nuVal rows α ξ+x) (nuVal rows α ξ+y) ↔
      if x=0 then s=0 else if r=0 then s=0 ∧ rel2 α (α*i) (α*j) else i=j ∧ rows 2 r s) := by
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let i := x/k
  let j := y/k
  let r := x%k
  let s := y%k
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vd := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have rk : r<k := Ordinal.mod_lt _ kp.ne'
  have sk : s<k := Ordinal.mod_lt _ kp.ne'
  have ex : k*i+r=x := Ordinal.div_add_mod x k
  have ey : k*j+s=y := Ordinal.div_add_mod y k
  dsimp only
  by_cases xz : x=0
  · simp only [xz,add_zero,if_pos]
    have E := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aa ai ξμ).trans (and_iff_right hy)
    have z := (rem_eq_zero_iff kp vd (show v≤v+y from le_self_add))
    have e : rem v k (v+y)=s := by nth_rw 1 [←ey]; rw [←add_assoc,(chart_coords sk).2]
    exact ⟨iff_of_true (bar_rowone hR a1 aa ai ξμ hy) trivial,E.trans (z.symm.trans (by rw [e]))⟩
  · simp only [xz,if_false]
    by_cases rz : r=0
    · have xE : x=k*i := by rw [rz,add_zero] at ex; exact ex.symm
      have ip : 0 < i := pos_iff_ne_zero.mpr fun z=>xz (by rw [xE,z,mul_zero])
      have hy' : v+k*j+s∈blockJBar rows α ξ := (by rw [add_assoc,ey]; exact hy)
      have F := native_grid_to_residual hR aa ep ξμ ip sk hy'
      change (rows 1 (v+x) (v+y) ↔ (if r=0 then rel1 α (α*i) (α*j+kIndex s) else i=j ∧ rows 1 r s)) ∧
        (rows 2 (v+x) (v+y) ↔ (if r=0 then s=0 ∧ rel2 α (α*i) (α*j) else i=j ∧ rows 2 r s))
      simp only [rz,if_pos]
      change (rows 1 (v+k*i) (v+k*j+s) ↔ rel1 α (α*i) (α*j+kIndex s)) ∧
        (rows 2 (v+k*i) (v+k*j+s) ↔ s=0 ∧ rel2 α (α*i) (α*j)) at F
      rw [add_assoc,ey] at F
      rw [xE]
      exact F
    · have rp := pos_iff_ne_zero.mpr rz
      change (rows 1 (v+x) (v+y) ↔ (if r=0 then rel1 α (α*i) (α*j+kIndex s) else i=j ∧ rows 1 r s)) ∧
        (rows 2 (v+x) (v+y) ↔ (if r=0 then s=0 ∧ rel2 α (α*i) (α*j) else i=j ∧ rows 2 r s))
      simp only [rz,if_false]
      have ij : i≤j := by
        by_contra! e
        have z := cell_order (v:=0) (s:=r) kp sk e
        simp only [zero_add,ex,ey] at z
        exact xy.not_gt z
      rcases ij.lt_or_eq with ij|eq
      · have cut : v+x<v+k*(i+1) := by
          rw [←ex,←add_assoc,mul_add_one,←add_assoc]
          exact (add_lt_add_iff_left _).2 rk
        have toY : v+k*(i+1)≤v+y := by
          rw [←ey,←add_assoc]
          exact ((DotAnswerCoreWall.grid_mono kp v).monotone (Order.add_one_le_of_lt ij)).trans le_self_add
        have nr : ¬rows 1 (v+x) (v+y) := by
          intro h
          have dc := dvd_of_rowOne_dvd hR a1 aa ai (dvd_add vd (dvd_mul_right _ _))
            ((laws hR).between h cut.le toY)
          have rem0 := (rem_eq_zero_iff kp vd (show v≤v+x from le_self_add)).2 dc
          have e : rem v k (v+x)=r := by nth_rw 1 [←ex]; rw [←add_assoc,(chart_coords rk).2]
          exact rz (e.symm.trans rem0)
        exact ⟨iff_of_false nr (fun q=>ij.ne q.1),
          iff_of_false (fun h=>nr (rows2_rows1 hR h)) (fun q=>ij.ne q.1)⟩
      · have d : k∣v+k*i := dvd_add vd (dvd_mul_right _ _)
        obtain ⟨n,en⟩ := d
        have xs : v+x=k*n+r := by rw [←en,add_assoc,ex]
        have ys : v+y=k*n+s := by rw [←en,eq,add_assoc,ey]
        have rs : r≤s := by
          have t := (add_lt_add_iff_left (k*n)).1 (xs.symm.trans_lt
            (((add_lt_add_iff_left v).2 xy).trans_eq ys))
          exact t.le
        rw [xs,ys]
        have out := smallInterval_recurrence hR a1 aa ai n _ _ rp rs sk.le
        exact ⟨out.1.trans ⟨fun h=>⟨eq,h⟩,And.right⟩,out.2.trans ⟨fun h=>⟨eq,h⟩,And.right⟩⟩

theorem common_offset_rows {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ ζ x y : O} (aa : α<A) (ep : (ω:O)^α=α)
    (ξμ : ξ≤muVal rows α) (ζμ : ζ≤muVal rows α)
    (xy : x<y) (hy : nuVal rows α ξ+y∈blockJBar rows α ξ)
    (hy' : nuVal rows α ζ+y∈blockJBar rows α ζ) :
    (rows 1 (nuVal rows α ξ+x) (nuVal rows α ξ+y) ↔
      rows 1 (nuVal rows α ζ+x) (nuVal rows α ζ+y)) ∧
    (rows 2 (nuVal rows α ξ+x) (nuVal rows α ξ+y) ↔
      rows 2 (nuVal rows α ζ+x) (nuVal rows α ζ+y)) :=
  ⟨(native_offset_comparison hR aa ep ξμ xy hy).1.trans
      (native_offset_comparison hR aa ep ζμ xy hy').1.symm,
    (native_offset_comparison hR aa ep ξμ xy hy).2.trans
      (native_offset_comparison hR aa ep ζμ xy hy').2.symm⟩

end LogicUnity.CrossRepo.DotWilkenHeight
