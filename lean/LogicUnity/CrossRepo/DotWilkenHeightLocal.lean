import LogicUnity.CrossRepo.DotWilkenHeightResidual

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open RnCarlsonIncompressible RnKappaRecursion RnCarlsonRow2Recurrence
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid grid_mono)

noncomputable def slot (v k x : O) : O := (x-v)/k
noncomputable def rem (v k x : O) : O := (x-v)%k
noncomputable def pin (v k x : O) : O := v+k*slot v k x

theorem slot_split {v k x : O} (vx : v≤x) : pin v k x+rem v k x=x := by
  rw [pin, add_assoc,slot,rem,Ordinal.div_add_mod,Ordinal.add_sub_cancel_of_le vx]

theorem rem_lt {v k x : O} (kp : 0<k) : rem v k x<k :=
  Ordinal.mod_lt _ kp.ne'

theorem pin_le {v k x : O} (vx : v≤x) : pin v k x≤x := by
  exact (show pin v k x≤pin v k x+rem v k x from le_self_add).trans_eq (slot_split vx)

theorem pin_dvd {v k x : O} (d : k∣v) : k∣pin v k x :=
  dvd_add d (dvd_mul_right _ _)

theorem lt_chart_cut {rows : Rows} (hR : presents (·≤2) false rows)
    {α x v q γ : O} (aa : α<A) (eα : (ω:O)^α=α)
    (vx : v≤x) (xcut : x<v+kappaVal rows α*q+kappaVal rows γ) (ga : γ<α)
    {t : O} (tbound : kIndex t ≤ kIndex (rem v (kappaVal rows α) x)) :
    pin v (kappaVal rows α) x+t < v+kappaVal rows α*q+kappaVal rows γ := by
  let k := kappaVal rows α
  let e := slot v k x
  let r := rem v k x
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa eα)
  have γk : kappaVal rows γ<k := kappaVal_strictMono hR ga aa
  have eBound : e≤q := by
    by_contra! gt
    have ee : v+k*(q+1)≤v+k*e := (grid_mono kp v).monotone (Order.add_one_le_of_lt gt)
    rw [mul_add_one,←add_assoc] at ee
    have ex : v+k*e≤x := pin_le vx
    exact (xcut.trans ((add_lt_add_iff_left _).mpr γk)).not_ge (ee.trans ex)
  rcases eBound.lt_or_eq with eQ|eQ
  · have rk : r<k := rem_lt kp
    have tk : t<k := (lt_kappaVal_iff_kIndex_lt hR aa).2
      (tbound.trans_lt ((lt_kappaVal_iff_kIndex_lt hR aa).1 rk))
    calc
      pin v k x+t < (v+k*e)+k := (add_lt_add_iff_left _).mpr tk
      _ = v+k*(e+1) := by rw [mul_add_one,add_assoc]
      _ ≤ v+k*q := (grid_mono kp v).monotone (Order.add_one_le_of_lt eQ)
      _ ≤ _ := le_self_add
  · have ex : v+k*e+r=x := slot_split vx
    rw [eQ] at ex
    have rγ : r<kappaVal rows γ := (add_lt_add_iff_left _).mp (ex.symm ▸ xcut)
    have tγ : t<kappaVal rows γ := (lt_kappaVal_iff_kIndex_lt hR (ga.trans aa)).2
      (tbound.trans_lt ((lt_kappaVal_iff_kIndex_lt hR (ga.trans aa)).1 rγ))
    change (v+k*e)+t<(v+k*q)+kappaVal rows γ
    rw [eQ]
    exact (add_lt_add_iff_left _).mpr tγ

structure LocallyRigid (rows : Rows) (v k : O) (Z X : Finset O) : Prop where
  base : v∈Z
  contain : X⊆Z
  pin_in : ∀ x∈X,pin v k x∈Z
  fixedIndex : ∀ f : O→O, IsCovering rows Z f →
    (∀ x∈X,k∣f (pin v k x)) →
    ∀ x∈X, f (pin v k x)+kappaVal rows (kIndex (rem v k x)) ≤ f x

/-- Simultaneous local incompressibility strictly below a chart boundary.
No auxiliary pin falls on or beyond the clipping cut. -/
theorem finite_local_completion {rows : Rows} (hR : presents (·≤2) false rows)
    {α v q γ : O} (aa : α<A) (eα : (ω:O)^α=α) (ga : γ<α)
    (vd : kappaVal rows α∣v) {X : Finset O}
    (range : ∀ x∈X, v≤x ∧ x<v+kappaVal rows α*q+kappaVal rows γ)
    (nonempty_window : v<v+kappaVal rows α*q+kappaVal rows γ) :
    ∃ Z : Finset O, LocallyRigid rows v (kappaVal rows α) Z X ∧
      ∀ z∈Z,v≤z ∧ z<v+kappaVal rows α*q+kappaVal rows γ := by
  classical
  let k := kappaVal rows α
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa eα)
  let T (x : O) : Finset O := Classical.choose
    (residue_witness hR aa (r:=rem v k x) (rem_lt kp))
  have TW (x : O) := Classical.choose_spec (residue_witness hR aa (r:=rem v k x) (rem_lt kp))
  let P (x : O) : Finset O := insert (pin v k x) ((T x).image (pin v k x+·))
  let Z : Finset O := insert v (X.biUnion P)
  have PX (x : O) (hx : x∈X) : P x⊆Z :=
    fun _ h=>Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x,hx,h⟩)
  refine ⟨Z,⟨Finset.mem_insert_self _ _,?_,?_,?_⟩,?_⟩
  · intro x hx
    have w := (TW x).2.1
    exact PX x hx (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨rem v k x,w,slot_split (range _ hx).1⟩))
  · intro x hx
    exact PX x hx (Finset.mem_insert_self _ _)
  · intro f fc fd x hx
    obtain ⟨inc,rt,pt,lim⟩ := TW x
    have R := residue_witness_rigid hR aa eα inc rt pt lim (pin_dvd vd)
      (fd _ hx) (fc.mono_set (PX x hx))
    rwa [slot_split (range _ hx).1] at R
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact ⟨le_rfl,nonempty_window⟩
    · obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ⟨le_self_add,(pin_le (range _ hx).1).trans_lt (range _ hx).2⟩
      · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
        exact ⟨le_self_add.trans le_self_add,lt_chart_cut hR aa eα
          (range _ hx).1 (range _ hx).2 ga ((TW x).2.2.2 t ht).1⟩

theorem LocallyRigid.fixed_at_nu {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (aa : α<A) (eα : (ω:O)^α=α) (j : ξ≤muVal rows α)
    {Z X : Finset O} {f : O→O}
    (H : LocallyRigid rows (nuVal rows α ξ) (kappaVal rows α) Z X)
    (ZJ : ∀ z∈Z,z∈blockJ rows α ξ) (fc : IsCovering rows Z f)
    (fix : f (nuVal rows α ξ)=nuVal rows α ξ) :
    ∀ x∈X,
      f (pin (nuVal rows α ξ) (kappaVal rows α) x) +
          kappaVal rows (kIndex (rem (nuVal rows α ξ) (kappaVal rows α) x)) ≤ f x := by
  obtain ⟨a1,ai⟩ := admissible_epsilon eα
  have vd := (nuVal_mem_nuSet hR a1 aa ai j).2.1
  apply H.fixedIndex f fc
  intro x hx
  have p := H.pin_in x hx
  have e := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai j).mpr ⟨ZJ _ p,pin_dvd vd⟩
  have he := fc.2.2 _ H.base _ p e
  rw [fix] at he
  exact dvd_of_rowTwo_dvd hR a1 aa ai vd he

#print axioms finite_local_completion
#print axioms LocallyRigid.fixed_at_nu
end LogicUnity.CrossRepo.DotWilkenHeight
