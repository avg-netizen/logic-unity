import LogicUnity.CrossRepo.DotWilkenHeightLocal

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open RnCarlsonIncompressible RnKappaRecursion RnCarlsonRow2Recurrence
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid grid_mono)
open RnCarlson2016Part1Sec2 (div_rem_unique)

noncomputable def liftChart (rows : Rows) (α v x : O) : O :=
  v+kappaVal rows α*(x/α)+kappaVal rows (x%α)

noncomputable def lowerChart (rows : Rows) (α v x : O) : O :=
  α*slot v (kappaVal rows α) x+kIndex (rem v (kappaVal rows α) x)

theorem cell_order {k v d e r s : O} (kp : 0<k) (rk : r<k) (de : d<e) :
    (v+k*d)+r < (v+k*e)+s := by
  calc
    (v+k*d)+r < (v+k*d)+k := (add_lt_add_iff_left _).mpr rk
    _ = v+k*(d+1) := by rw [mul_add_one,add_assoc]
    _ ≤ v+k*e := (grid_mono kp v).monotone (Order.add_one_le_of_lt de)
    _ ≤ _ := le_self_add

theorem kappa_le_iff_index {rows : Rows} (hR : presents (·≤2) false rows) {r γ : O}
    (γA : γ<A) : kappaVal rows γ≤r ↔ γ≤kIndex r :=
  not_lt.symm.trans (((not_congr (lt_kappaVal_iff_kIndex_lt hR γA)).trans not_lt))

theorem chart_base_le (rows : Rows) (α v x : O) : v≤liftChart rows α v x :=
  le_self_add.trans le_self_add

theorem chart_adjunction {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x y : O} (aa : α<A) (eα : (ω:O)^α=α) (vy : v≤y) :
    liftChart rows α v x≤y ↔ x≤lowerChart rows α v y := by
  let k := kappaVal rows α
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa eα)
  have ap : 0<α := zero_lt_one.trans (admissible_epsilon eα).1
  let d := x/α
  let s := x%α
  let e := slot v k y
  let r := rem v k y
  let j := kIndex r
  have sa : s<α := Ordinal.mod_lt _ ap.ne'
  have ja : j<α := (lt_kappaVal_iff_kIndex_lt hR aa).1 (rem_lt kp)
  have xeq : α*d+s=x := Ordinal.div_add_mod x α
  have yeq : (v+k*e)+r=y := slot_split vy
  change (v+k*d)+kappaVal rows s ≤ y ↔ x ≤ α*e+j
  rw [←xeq,←yeq]
  rcases lt_trichotomy d e with de|de|de
  · exact iff_of_true (cell_order kp (kappaVal_strictMono hR sa aa) de).le
      (by simpa only [zero_add] using (cell_order (v:=0) (s:=j) ap sa de).le)
  · rw [de,add_le_add_iff_left,add_le_add_iff_left]
    exact kappa_le_iff_index hR (sa.trans aa)
  · exact iff_of_false (cell_order kp (rem_lt kp) de).not_ge
      (by simpa only [zero_add] using (cell_order (v:=0) (s:=s) ap ja de).not_ge)

theorem chart_coords {v k q r : O} (kr : r<k) :
    slot v k (v+k*q+r) = q ∧ rem v k (v+k*q+r)=r := by
  have sub : ((v+k*q+r)-v) = k*q+r := by rw [add_assoc,Ordinal.add_sub_cancel]
  have hk := kr.trans_le (le_refl k)
  constructor
  · rw [slot,sub]
    exact (div_rem_unique kr (rfl : k*q+r=k*q+r)).1.symm
  · rw [rem,sub]
    exact (div_rem_unique kr (rfl : k*q+r=k*q+r)).2.symm

theorem chart_coordinates {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x : O} (aa : α<A) (eα : (ω:O)^α=α) :
    slot v (kappaVal rows α) (liftChart rows α v x)=x/α ∧
    rem v (kappaVal rows α) (liftChart rows α v x)=kappaVal rows (x%α) := by
  have xp : x%α<α := Ordinal.mod_lt _ (zero_lt_one.trans (admissible_epsilon eα).1).ne'
  exact chart_coords (kappaVal_strictMono hR xp aa)

theorem chart_inverse {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x : O} (aa : α<A) (eα : (ω:O)^α=α) :
    lowerChart rows α v (liftChart rows α v x)=x := by
  have w := chart_coordinates hR (v:=v) (x:=x) aa eα
  have xp : x%α<α := Ordinal.mod_lt _ (zero_lt_one.trans (admissible_epsilon eα).1).ne'
  rw [lowerChart,w.1,w.2,kIndex_kappaVal hR (xp.trans aa),Ordinal.div_add_mod]

theorem chart_strictMono {rows : Rows} (hR : presents (·≤2) false rows)
    {α v : O} (aa : α<A) (eα : (ω:O)^α=α) :
    StrictMono (liftChart rows α v) := by
  intro x y xy
  by_contra! h
  have z := (chart_adjunction hR aa eα (chart_base_le rows α v x)).1 h
  rw [chart_inverse hR aa eα] at z
  exact xy.not_ge z

theorem chart_lower_bound {rows : Rows} (hR : presents (·≤2) false rows)
    {α v x : O} (aa : α<A) (eα : (ω:O)^α=α) (vx : v≤x) :
    liftChart rows α v (lowerChart rows α v x)≤x :=
  (chart_adjunction hR aa eα vx).2 le_rfl

theorem chart_iSup {ι : Type} [Nonempty ι] {rows : Rows} (hR : presents (·≤2) false rows)
    {α v : O} (aa : α<A) (eα : (ω:O)^α=α) (f : ι→O) :
    liftChart rows α v (⨆ j,f j) = ⨆ j,liftChart rows α v (f j) := by
  apply le_antisymm _ (Ordinal.iSup_le fun j=>(chart_strictMono hR aa eα).monotone
    (Ordinal.le_iSup f j))
  let y := ⨆ j,liftChart rows α v (f j)
  have vy : v≤y := (chart_base_le ..).trans (Ordinal.le_iSup _ (Classical.arbitrary ι))
  apply (chart_adjunction hR aa eα vy).2
  exact Ordinal.iSup_le fun j=>(chart_adjunction hR aa eα vy).1 (Ordinal.le_iSup _ j)

theorem chart_zero (rows : Rows) (hR : presents (·≤2) false rows) {α v : O} :
    liftChart rows α v 0=v := by simp [liftChart,kappaVal_zero hR]

#print axioms chart_adjunction
#print axioms chart_iSup
end LogicUnity.CrossRepo.DotWilkenHeight
