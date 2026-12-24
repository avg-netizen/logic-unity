import LogicUnity.CrossRepo.RoadCrossRootMainBenchNitLev
import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleTail

/-!
# A named map along the iterates of two levels

Two levels L_δ[V], L_δ'[V'] with one normal measure each, on κ and κ', any limits δ, δ'; θ is regular and uncountable, |δ|, |δ'| < θ, and all iterates of length < θ are well-founded.

* `two_same`: **both have the same patterns with a named map**, along every α and at the same indices. This needs no comparison and no well-foundedness.
* `init_pt`: an isomorphism of M_θ to an initial part of M'_θ takes κ_x to κ'_y **iff κ_x = κ'_y as ordinals**. By `two_theta` there is one, in one of the two directions.
* `two_zero`: the first points are κ and κ'. So if κ ≠ κ', the comparison does not take a copy that starts at 0 to the copy with the same indices.
* `two_club`: on a closed unbounded set of indices x both points are x, and there **every map `mv b h`, h strictly increasing, is the identity**, so the named map tells nothing at the common points.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoit (Stage ClubIn)
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb Right sm_lt)
open LogicUnity.CrossRepo.MainCoitPart
open LogicUnity.CrossRepo.MainCoitPart.Dir
open LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open LogicUnity.CrossRepo.MainCoitPart.Dir.Ale.Stages
open LogicUnity.CrossRepo.MainCoitPart.Rel
open LogicUnity.CrossRepo.MainCoitPart.Stg (iso_id cof_theta seq_close Norm wt tpI pl_lt pl_onto)

set_option autoImplicit false
set_option linter.unusedSectionVars false
universe u

/-- An isomorphism of a level to an initial part of a level is the identity. -/
theorem init_id {V V' : Set ZFSet.{u}} {d d' : Ordinal.{u}} {i : (levZ V d).M → (levZ V' d').M} (h : Str.Init (S := levZ V d) (T := levZ V' d') i) (x : (levZ V d).M) : (i x).1 = x.1 := by
  have key : ∀ (z : ZFSet.{u}) (hz : z ∈ Lev V d), (i ⟨z, hz⟩).1 = z := by
    intro z
    induction z using ZFSet.inductionOn with
    | _ z ih =>
      intro hz
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx⟩ := h.initial ⟨z, hz⟩ ⟨y, lev_transitive _ _ (i ⟨z, hz⟩).2 y hy⟩ hy
        have m : x.1 ∈ z := (h.mem x ⟨z, hz⟩).mpr (by rw [hx]; exact hy)
        have := ih x.1 m x.2
        rw [show (⟨x.1, x.2⟩ : (levZ V d).M) = x from rfl, hx] at this
        rw [show y = x.1 from this]; exact m
      · intro hy
        have := (h.mem ⟨y, lev_transitive _ _ hz y hy⟩ ⟨z, hz⟩).mp hy
        change (i _).1 ∈ (i _).1 at this
        rwa [ih y hy] at this
  exact key x.1 x.2

section One
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- **M_α along no index is the level itself**, so the first point is κ. -/
theorem stage_zero {I : Type u} [LinearOrder I] [IsEmpty I] [WfI hE H I] : place (cI hE H I) = place c := by
  let i : Str.Iso (levZ V (typeLT A)) (dS hE H I) := ⟨Equiv.ofBijective _ (cst_bijective hE H I), fun x y => (Ale.cst_sat hE H (I := I) (.mem 0 1 : Fm 2) ![x, y]).symm, fun x => (Ale.cst_sat hE H (I := I) (.big 0 : Fm 1) ![x]).symm⟩
  let k : Str.Iso (levZ V (typeLT A)) (levZ (VI hE H I) (typeLT (OI hE H I))) := i.trans (col hE H I)
  have h1 := iso_id k (Ale.kp V c)
  have h2 : k.e (Ale.kp V c) = Ale.kp (VI hE H I) (cI hE H I) := col_kap hE H I
  rw [h2] at h1
  exact Ordinal.toZFSet_injective h1

variable {θ : Cardinal.{u}} [wf : ∀ a : Stage θ, WfI hE H (Iio a)]

theorem kn_zero (z : 0 < θ.ord) : kn hE H (θ := θ) 0 = place c := by
  obtain ⟨a, ha⟩ := pl_onto z
  have : IsEmpty (Iio a) := ⟨fun x => absurd (place_lt.mpr (show x.1 < a from x.2)) (by rw [ha]; exact not_lt.mpr zero_le)⟩
  rw [← ha, kn_place]
  exact stage_zero hE H

theorem place_mk {o : Ordinal.{u}} (x : Iio o) : place (ToType.mk x) = (x : Ordinal.{u}) := typein_enum (α := o.ToType) (· < ·) (by rw [type_toType]; exact x.2)

/-- **The point κ_x of M_θ is the ordinal κ_x**, the image of κ in the stage x. -/
theorem kpt_theta (r : θ.IsRegular) (h : ℵ₀ < θ) [WfI hE H (Stage θ)] (x : Iio θ.ord) : ((col hE H (Stage θ)).e (kpt hE H x)).1 = (kn hE H (θ := θ) x).toZFSet := by
  have w := wf_top hE H r h
  let a : Stage θ := ToType.mk x
  have ea : kn hE H (θ := θ) x = kp hE H a := by rw [← kn_place, place_mk]
  have e1 := (stage_iso_eq hE H (wt a)).2.1
  have p := pt_col hE H (WithTop.coe_lt_top a)
  let r : Stage θ → Iio (⊤ : WithTop (Stage θ)) := fun s => ⟨s, WithTop.coe_lt_top s⟩
  have hr : StrictMono r := fun _ _ l => Subtype.mk_lt_mk.mpr (WithTop.coe_lt_coe.mpr l)
  have sr : Function.Surjective r := fun ⟨s, hs⟩ => by
    obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (show s < ⊤ from hs))
    exact ⟨s, rfl⟩
  obtain ⟨i, hi⟩ := iso_of_surj hE H hr sr
  let k : Str.Iso (levZ (VI hE H (Stage θ)) (typeLT (OI hE H (Stage θ)))) (levZ (VI hE H (Iio (⊤ : WithTop (Stage θ)))) (typeLT (OI hE H (Iio (⊤ : WithTop (Stage θ)))))) :=
    ((col hE H (Stage θ)).symm.trans i).trans (col hE H _)
  have h1 := iso_id k ((col hE H (Stage θ)).e (pt hE H a))
  have h2 : k.e ((col hE H (Stage θ)).e (pt hE H a)) = (col hE H _).e (pt hE H (r a)) := by
    change (col hE H _).e (i.e ((col hE H (Stage θ)).e.symm _)) = _
    rw [Equiv.symm_apply_apply, hi]; rfl
  rw [h2] at h1
  rw [ea]
  exact h1.symm.trans (p.trans (congrArg Ordinal.toZFSet e1.symm))

end One

section Two
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Order.IsSuccLimit (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))

/-- **Two levels have the same patterns with a named map**, along every α, at the same indices. -/
theorem two_same {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S) {α : Ordinal.{u}} (P : Nam) (x : Fin P.1.1 → Iio α) :
    (aleIts hE H).ItCopy hS P (kpt hE H ∘ x) ↔ (aleIts hE' H').ItCopy hS P (kpt hE' H' ∘ x) := (aleIts hE H).its_same hS (aleIts hE' H') P x

variable {θ : Cardinal.{u}} [wf : ∀ a : Stage θ, WfI hE H (Iio a)] [wf' : ∀ a : Stage θ, WfI hE' H' (Iio a)] (r : θ.IsRegular) (h : ℵ₀ < θ)
include r h

/-- **What an isomorphism to an initial part does with the points.** -/
theorem init_pt {i : Mi hE H θ.ord → Mi hE' H' θ.ord} (hi : Str.Init (S := dS hE H (Stage θ)) (T := dS hE' H' (Stage θ)) i) (x y : Iio θ.ord) :
    i (kpt hE H x) = kpt hE' H' y ↔ kn hE H (θ := θ) x = kn hE' H' (θ := θ) y := by
  have w := wf_theta hE H r h
  have w' := wf_theta hE' H' r h
  have k := hi.comp (col hE H (Stage θ)).symm (col hE' H' (Stage θ))
  have e := init_id k ((col hE H (Stage θ)).e (kpt hE H x))
  rw [kpt_theta hE H r h] at e
  have e : ((col hE' H' (Stage θ)).e (i (kpt hE H x))).1 = (kn hE H (θ := θ) x).toZFSet := by
    rw [← e]
    exact congrArg (fun z => ((col hE' H' (Stage θ)).e (i z)).1) ((col hE H (Stage θ)).e.symm_apply_apply _).symm
  refine (((col hE' H' (Stage θ)).e.injective.eq_iff (a := i (kpt hE H x)) (b := kpt hE' H' y)).symm.trans Subtype.ext_iff).trans ?_
  rw [e, kpt_theta hE' H' r h]
  exact Ordinal.toZFSet_injective.eq_iff

/-- **Comparison at θ, with the points.** -/
theorem two_theta (hA : #A < θ) (hB : #B < θ) :
    (∃ i : Mi hE H θ.ord → Mi hE' H' θ.ord, Str.Init (S := dS hE H (Stage θ)) (T := dS hE' H' (Stage θ)) i ∧ ∀ x y, i (kpt hE H x) = kpt hE' H' y ↔ kn hE H (θ := θ) x = kn hE' H' (θ := θ) y) ∨
    ∃ i : Mi hE' H' θ.ord → Mi hE H θ.ord, Str.Init (S := dS hE' H' (Stage θ)) (T := dS hE H (Stage θ)) i ∧ ∀ x y, i (kpt hE' H' x) = kpt hE H y ↔ kn hE' H' (θ := θ) x = kn hE H (θ := θ) y := by
  have w := wf_theta hE H r h
  have w' := wf_theta hE' H' r h
  rcases theta_compare hE H r h hE' H' hA hB w.wf w'.wf with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact .inl ⟨i, hi, init_pt hE H hE' H' r h hi⟩
  · exact .inr ⟨i, hi, init_pt hE' H' hE H r h hi⟩

/-- **At the index 0 the comparison takes point to point iff κ = κ'.** A copy that starts at 0 contains this point. -/
theorem two_zero {i : Mi hE H θ.ord → Mi hE' H' θ.ord} (hi : Str.Init (S := dS hE H (Stage θ)) (T := dS hE' H' (Stage θ)) i) {P : Nam} (n : 0 < P.1.1) {x : Fin P.1.1 → Iio θ.ord}
    {S : Ordinal.{u} → Ordinal.{u}} (hx : CopyN S P x) (e : i ∘ (kpt hE H ∘ x) = kpt hE' H' ∘ x) : place c = place c' := by
  have z : 0 < θ.ord := ord_pos.mpr (aleph0_pos.trans h)
  have := (init_pt hE H hE' H' r h hi _ _).mp (congrFun e ⟨0, n⟩)
  rwa [hx.1.2 ⟨0, n⟩ rfl, kn_zero hE H z, kn_zero hE' H' z] at this

omit wf wf' in
/-- The limits of fixed points of a normal function form a club. -/
theorem fix_club {f : Ordinal.{u} → Ordinal.{u}} (hf : Norm θ.ord f) (cl : ∀ o < θ.ord, f o < θ.ord) : ClubIn θ {l | l < θ.ord ∧ 0 < l ∧ ∀ o < l, ∃ m < l, o < m ∧ f m = m} := by
  have hc := cof_theta r h
  have fixed (o) (ho : o < θ.ord) := hf.common hf le_rfl hc cl cl ho
  refine ⟨fun l hl => hl.1, ?_, ?_⟩
  · intro t ht ne _ x hx
    by_cases xt : x ∈ t
    · exact ht xt
    have strict (y) (hy : y ∈ t) : y < x := lt_of_le_of_ne (hx.1 hy) fun e => xt (e ▸ hy)
    obtain ⟨y0, h0⟩ := ne
    refine ⟨x.2, (ht h0).2.1.trans (strict _ h0), fun o ho => ?_⟩
    obtain ⟨y, hy, oy⟩ : ∃ y ∈ t, o < y.1 := by
      by_contra k; push Not at k
      exact absurd (hx.2 (show (⟨o, lt_trans ho x.2⟩ : Iio θ.ord) ∈ upperBounds t from fun y hy => k y hy)) (not_le.mpr ho)
    obtain ⟨m, h1, h2⟩ := (ht hy).2.2 o oy
    exact ⟨m, h1.trans (strict y hy), h2⟩
  · intro o
    choose! g hg using fixed
    obtain ⟨m, hm, om, cl⟩ := seq_close hc g (fun o ho => ⟨(hg o ho).2.1, (hg o ho).1⟩) o.2
    refine ⟨⟨m, hm⟩, ⟨hm, zero_le.trans_lt om, fun x hx => ?_⟩, om.le⟩
    obtain ⟨y, h1, h2, -, h3⟩ := cl x hx
    have k := hg y (h1.trans hm)
    exact ⟨g y, h3, h2.trans k.2.1, k.2.2.1⟩

/-- **At a club of indices both points are the index, and every map `mv b h` fixes it.** -/
theorem two_club (hA : #A < θ) (hB : #B < θ) : ∃ C, ClubIn θ C ∧ ∀ x ∈ C, kn hE H (θ := θ) x = x ∧ kn hE' H' (θ := θ) x = x ∧ ∀ (b : List ℕ) (g : ℕ → ℕ), StrictMono g → mv b g x = x := by
  have hn : Norm θ.ord fun x : Ordinal.{u} => ω ^ x := by
    refine ⟨fun x y l _ => (opow_lt_opow_iff_right one_lt_omega0).mpr l, fun b _ pos lim x hx => ?_⟩
    have lb : Order.IsSuccLimit b := by
      refine Ordinal.isSuccLimit_iff.mpr ⟨pos.ne', Order.isSuccPrelimit_of_succ_lt fun a ha => ?_⟩
      obtain ⟨d, h1, h2⟩ := lim a ha
      exact (Order.succ_le_of_lt h2).trans_lt h1
    exact (lt_opow_of_isSuccLimit omega0_ne_zero lb).mp hx
  have hcl : ∀ o < θ.ord, ω ^ o < θ.ord := fun o ho => by
    rw [lt_ord] at ho ⊢
    exact (card_opow_le _ _).trans_lt (max_lt h (max_lt (by simpa using h) ho))
  have h1 := agr_club hE H hE' H' r h hA hB
  have h2 := fix_club r h hn hcl
  have cof : Order.cof (Iio θ.ord) ≠ ℵ₀ := by
    rw [cof_Iio, ← lift_cof, r.cof_ord]
    exact ne_of_gt (by simpa using h)
  refine ⟨agr hE H hE' H' (θ := θ) ∩ {l | l < θ.ord ∧ 0 < l ∧ ∀ o < l, ∃ m < l, o < m ∧ ω ^ m = m}, ⟨fun l hl => h1.1 hl.1, IsClub.inter cof h1.2 h2.2⟩, fun x hx => ?_⟩
  obtain ⟨a, rfl⟩ := pl_onto (h1.1 hx.1)
  obtain ⟨k1, k2, -⟩ := agree_at hE H hE' H' a hx.1
  refine ⟨(kn_place hE H a).trans k1, (kn_place hE' H' a).trans k2, fun b g hg => ?_⟩
  obtain ⟨h3, h4, h5⟩ := hx.2
  have e : ω ^ place a = place a := hn.fix h3 h4 fun x hx => by
    obtain ⟨m, q1, q2, q3⟩ := h5 x hx
    exact ⟨m, q1, q2, q3.trans_lt q1⟩
  have big : ω ≤ place a := by
    rw [← e]
    calc ω = ω ^ (1 : Ordinal.{u}) := (opow_one _).symm
      _ ≤ _ := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr h4)
  rw [mv]
  conv_lhs => rw [← e]
  rw [lift_pw (bar_strict hg), bar_big g big]
  exact (pw_absorb (sm_lt (MainMeasBoth.right_nl MainMeasBoth.cast_strict) fun x _ => (natCast_lt_omega0 x).trans_le big) le_rfl).trans e

end Two

end LogicUnity.CrossRepo.MainBenchMrp
