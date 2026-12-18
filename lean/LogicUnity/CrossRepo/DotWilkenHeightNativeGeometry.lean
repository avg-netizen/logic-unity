import LogicUnity.CrossRepo.DotWilkenHeightExpand
import LogicUnity.CrossRepo.DotWilkenHeightExpandAdjoint

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one grid_mono on_grid)
open RnKappaIndex (laws)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnCarlsonRecurrence (smallInterval_recurrence)
open RnCarlson2016BasicLemmasDeferred (rows1_imp_rel1)
open RnSerialCalibration (rows2_rows1 rows_le)
open RnRowKComponents (rootK_le rootK_eq_of_rowK rootK_eq_self_iff)

theorem native_no_external_second {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ x y : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (xv : x<nuVal rows α ξ) (yJ : y∈blockJ rows α ξ) : ¬ rows 2 x y := by
  intro h
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  have vSpec := nuVal_mem_nuSet hR a1 aa ai ξμ
  have x1 := (laws hR).between (rows2_rows1 hR h) xv.le yJ.1
  have xd := dvd_of_rowOne_dvd hR a1 aa ai vSpec.2.1 x1
  have yd := dvd_of_rowTwo_dvd hR a1 aa ai xd h
  have vr := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai ξμ).2 ⟨yJ,yd⟩
  have vroot : RnRowKComponents.rootK rows 2 v=v :=
    (rootK_eq_self_iff hR (by decide) (by decide) _).mpr vSpec.2.2
  have eq := (rootK_eq_of_rowK hR (k:=2) (by decide) (fun _ _ j=>j) vr).symm.trans vroot
  change x<v at xv
  exact xv.not_ge (eq ▸ rootK_le _ h)

theorem native_strict_chart_source {rows : Rows} (hR : presents (·≤2) false rows)
    {α v a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ab : a<b)
    (r : rows 1 (liftChart rows α v a) (liftChart rows α v b))
    (vd : kappaVal rows α∣v) : α∣a := by
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  let k := kappaVal rows α
  let p := liftChart rows α v
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  by_contra! no
  have pr : 0<a%α := pos_iff_ne_zero.mpr fun h =>
    no ((RnCarlson2016Part1Sec2.rem_eq_zero_iff_dvd ap).mp h)
  have qle : a/α≤b/α := by
    by_contra! gt
    have lt := cell_order (v:=0) (s:=a%α) ap (Ordinal.mod_lt b ap.ne') gt
    simp only [zero_add,Ordinal.div_add_mod] at lt
    exact ab.not_gt lt
  have pos := (zero_le (a:=kappaVal rows 0)).trans_lt
    (kappaVal_strictMono hR pr ((Ordinal.mod_lt a ap.ne').trans aa))
  have lt : kappaVal rows (a%α)<k := kappaVal_strictMono hR (Ordinal.mod_lt _ ap.ne') aa
  rcases qle.lt_or_eq with q|q
  · let u := v+k*(a/α+1)
    have au : p a<u := by
      change (v+k*(a/α))+kappaVal rows (a%α)<v+k*(a/α+1)
      rw [mul_add_one,←add_assoc]
      exact (add_lt_add_iff_left _).mpr lt
    have ub : u≤p b :=
      ((grid_mono kp v).monotone (Order.add_one_le_of_lt q)).trans le_self_add
    have d := dvd_of_rowOne_dvd hR a1 aa ai (dvd_add vd (dvd_mul_right _ _))
      ((laws hR).between r au.le ub)
    have rm := (rem_eq_zero_iff kp vd (chart_base_le rows α v a)).mpr d
    have e := (chart_coordinates hR (v:=v) (x:=a) aa ep).2
    exact pos.ne' (e.symm.trans rm)
  · have rlt : a%α<b%α := by
      apply (add_lt_add_iff_left (α*(b/α))).mp
      exact ((congrArg (·+a%α) (congrArg (α*·) q.symm)).trans
        (Ordinal.div_add_mod a α)).trans_lt (ab.trans_eq (Ordinal.div_add_mod b α).symm)
    have dr : k∣v+k*(b/α) := dvd_add vd (dvd_mul_right _ _)
    obtain ⟨i,e⟩ := dr
    change rows 1 (v+k*(a/α)+kappaVal rows (a%α)) (v+k*(b/α)+kappaVal rows (b%α)) at r
    rw [q,e] at r
    have z := (smallInterval_recurrence hR a1 aa ai i _ _ pos
      (kappaVal_strictMono hR rlt ((Ordinal.mod_lt b ap.ne').trans aa)).le
      (kappaVal_strictMono hR (Ordinal.mod_lt b ap.ne') aa).le).1.mp r
    exact (kappaVal_spec hR ((Ordinal.mod_lt b ap.ne').trans aa)).1 _
      (kappaVal_strictMono hR rlt ((Ordinal.mod_lt b ap.ne').trans aa)) z

theorem native_grid_cofinal {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJ rows α ξ)
    (r : rows 1 (liftChart rows α (nuVal rows α ξ) a) (liftChart rows α (nuVal rows α ξ) b)) :
    ∀ x<liftChart rows α (nuVal rows α ξ) a, ∃ q,
      x<nuVal rows α ξ+kappaVal rows α*q ∧
      nuVal rows α ξ+kappaVal rows α*q<liftChart rows α (nuVal rows α ξ) a := by
  classical
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  let k := kappaVal rows α
  let v := nuVal rows α ξ
  let lift := liftChart rows α v
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have lt := (chart_strictMono (v:=v) hR aa ep) ab
  have vl : v<lift a := (chart_zero rows hR).symm.trans_lt
    ((chart_strictMono (v:=v) hR aa ep) pa)
  have ad := native_strict_chart_source hR aa ep ab r vd
  have xj : lift a∈blockJ rows α ξ := ⟨vl.le,lt.le.trans bJ.2⟩
  have vg := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai ξμ).mpr
    ⟨xj,chart_dvd hR (zero_lt_one.trans a1) vd ad⟩
  intro x xa
  let X : Finset O := {v,x}
  let Y : Finset O := {lift a}
  have xb : ∀ z∈X,z<lift a := by
    intro z hz
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact vl
    · exact xa
  obtain ⟨f,F,gt,bl⟩ := (rows1_imp_rel1 hR r).2 X Y xb (by simpa [Y] using And.intro le_rfl lt)
  have fv := F.2 v (by simp [X])
  have row := F.1.2.2 v (Finset.mem_union_left _ (by simp [X])) (lift a)
    (Finset.mem_union_right _ (by simp [Y])) vg
  rw [fv] at row
  have dd := dvd_of_rowTwo_dvd hR a1 aa ai vd row
  have lo := gt v (by simp [X]) (lift a) (by simp [Y])
  obtain ⟨q,e⟩ := on_grid kp vd dd lo.le
  exact ⟨q,(gt x (by simp [X]) (lift a) (by simp [Y])).trans_eq e,
    e.symm.trans_lt (bl (lift a) (by simp [Y]))⟩

#print axioms native_no_external_second
#print axioms native_strict_chart_source
#print axioms native_grid_cofinal
end LogicUnity.CrossRepo.DotWilkenHeight
