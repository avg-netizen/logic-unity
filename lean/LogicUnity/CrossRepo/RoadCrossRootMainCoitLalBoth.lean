import LogicUnity.CrossRepo.RoadCrossRootMainCoitLalLen
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLowBoth

/-!
# Two structures on κ ≤ κ', for all limit lengths from κ⁺ on

`subsets_compare`: δ and δ' are limits, V is normal on κ in L_δ[V] and V' on κ' in L_δ'[V'], the iterates are well-founded. **One of the two structures has all subsets of min(κ, κ') of the other one.**

`level_two_plus`: δ, δ' are limits, V is normal on κ in L_δ[V], V' is normal on κ' in L_δ'[V'], κ ≤ κ', **δ ≥ κ⁺ of L[V] and δ' ≥ κ'⁺ of L[V']**. Then κ' = κ_a for a stage a of the iteration of
L_δ[V] itself, V_a and V' agree on the common sets, and the shorter one of the two levels L_{δ_a}[V_a], L_δ'[V'] is an initial part of the other one.
`CoitLowBoth` has this for ω·δ = δ, ω·δ' = δ'; now for example δ = κ⁺ + ω is allowed.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale.Low
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel Dir Dir.Ale Str Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Min
open Dir.Ale.Stages
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- Along the empty order nothing happens. -/
theorem col_empty (I : Type u) [LinearOrder I] [IsEmpty I] [WfI hE H I] (x : Lev V (typeLT A)) : ((col hE H I).e (cst hE H I x)).1 = x.1 := by
  let i : Iso (levZ V (typeLT A)) (dS hE H I) := ⟨Equiv.ofBijective _ (Ale.cst_bijective hE H I), fun x y => (Ale.cst_sat hE H (.mem 0 1 : Fm 2) ![x, y]).symm,
    fun x => (Ale.cst_sat hE H (.big 0 : Fm 1) ![x]).symm⟩
  exact Stg.iso_id (i.trans (col hE H I)) x

variable {W : Type u} [LinearOrder W] [WellFoundedLT W] [wf : ∀ a : W, WfI hE H (Iio a)]

/-- The first critical point is κ. -/
theorem kp_min {a : W} (h : IsMin a) : Stages.kp hE H a = place c := by
  have : IsEmpty (Iio a) := ⟨fun i => h.not_lt i.2⟩
  have e := col_empty hE H (Iio a) (Ale.kp V c)
  rw [show cst hE H (Iio a) (Ale.kp V c) = kap hE H _ from rfl, col_k] at e
  exact Ordinal.toZFSet_injective e

/-- **Each stage has the subsets of κ of L_δ[V].** -/
theorem sub_stage (b : W) {y : ZFSet.{u}} (hy : y ⊆ (place c).toZFSet) : y ∈ Lev V (typeLT A) ↔ y ∈ Lev (vv hE H b) (dl hE H b) := by
  obtain ⟨a, -, mn⟩ := (wellFounded_lt (α := W)).has_min univ ⟨b, trivial⟩
  have ab : a ≤ b := not_lt.mp (mn b trivial)
  have m : IsMin a := fun x _ => not_lt.mp (mn x trivial)
  have : IsEmpty (Iio a) := ⟨fun i => m.not_lt i.2⟩
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (sub_iff hE H ab (by rw [kp_min hE H m]; exact hy))
  · have e := col_empty hE H (Iio a) ⟨y, h⟩
    rw [← show _ = y from e]; exact ((col hE H (Iio a)).e _).2
  · obtain ⟨q, hq⟩ := exists_col hE H ⟨y, h⟩
    obtain ⟨x, rfl⟩ := (Ale.cst_bijective hE H (Iio a)).2 q
    have e := (col_empty hE H (Iio a) x).symm.trans (congrArg Subtype.val hq)
    rw [← show x.1 = y from e]; exact x.2
end Min

section Two
open Dir.Ale.Stages
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Order.IsSuccLimit (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))

/-- **The subsets of κ are comparable**, for ω·δ = δ and ω·δ' = δ'. -/
theorem subsets_compare {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hA : #A < θ) (hB : #B < θ) [∀ a : Stage θ, WfI hE H (Iio a)] [∀ a : Stage θ, WfI hE' H' (Iio a)] :
    (∀ y, y ⊆ (place c).toZFSet → y ⊆ (place c').toZFSet → y ∈ Lev V (typeLT A) → y ∈ Lev V' (typeLT B)) ∨
      ∀ y, y ⊆ (place c).toZFSet → y ⊆ (place c').toZFSet → y ∈ Lev V' (typeLT B) → y ∈ Lev V (typeLT A) := by
  obtain ⟨C, cl, k⟩ := agree_club hE H hE' H' r h hA hB
  obtain ⟨⟨l, hl⟩, kl, -⟩ := cl.2.2 ⟨0, (isSuccLimit_ord h.le).bot_lt⟩
  obtain ⟨a, rfl⟩ := Stg.pl_onto hl
  have lv := (k a kl).2.2.2
  rcases le_total (dl hE H a) (dl hE' H' a) with le | le
  · refine .inl fun y h1 h2 hy => (sub_stage hE' H' a h2).mpr (lev_mono le ?_)
    rw [← lv _ le_rfl le]; exact (sub_stage hE H a h1).mp hy
  · refine .inr fun y h1 h2 hy => (sub_stage hE H a h1).mpr (lev_mono le ?_)
    rw [lv _ le le_rfl]; exact (sub_stage hE' H' a h2).mp hy
end Two

section Bridge
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

theorem lim_ample {E : Ordinal.{u}} (hE : Ample E) (h : 0 < E) : Order.IsSuccLimit E := (hE.closed h).limit

/-- The two constructions of the stage give isomorphic structures. -/
theorem bridge (I : Type u) [LinearOrder I] [WellFoundedLT I] [WellFoundedLT (Stg.OI hE H I)] : Nonempty (Iso (dS (lim_ample hE (pos_type c)) H I) (levS (Stg.OI hE H I) (Stg.VI hE H I))) := by
  have k : IterOf (S₀ := levS A V) (kapL c V hE) I (levS (Stg.OI hE H I) (Stg.VI hE H I)) := (siter_iterOf hE H I).iso (Stg.col hE H I)
  exact (iter_iff (lim_ample hE (pos_type c)) H I _).mp k

theorem bridge_wf (I : Type u) [LinearOrder I] [WellFoundedLT I] [WellFoundedLT (Stg.OI hE H I)] : Stages.WfI (lim_ample hE (pos_type c)) H I := by
  obtain ⟨i⟩ := bridge hE H I
  exact ⟨i.wf (InvImage.wf (fun x : Lev _ _ => x.1) ZFSet.mem_wf)⟩

theorem bridge_eq (I : Type u) [LinearOrder I] [WellFoundedLT I] [WellFoundedLT (Stg.OI hE H I)] [Stages.WfI (lim_ample hE (pos_type c)) H I] :
    place (Stages.cI (lim_ample hE (pos_type c)) H I) = place (Stg.cI hE H I) ∧
      ∀ y ∈ Lev (Stg.VI hE H I) (typeLT (Stg.OI hE H I)), y ∈ Lev (Stages.VI (lim_ample hE (pos_type c)) H I) (typeLT (Stages.OI (lim_ample hE (pos_type c)) H I)) ∧
        (y ∈ Stages.VI (lim_ample hE (pos_type c)) H I ↔ y ∈ Stg.VI hE H I) := by
  obtain ⟨i0⟩ := bridge hE H I
  let i := i0.symm.trans (Stages.col (lim_ample hE (pos_type c)) H I)
  have ag (y : Lev (Stg.VI hE H I) (typeLT (Stg.OI hE H I))) : y.1 ∈ Stages.VI (lim_ample hE (pos_type c)) H I ↔ y.1 ∈ Stg.VI hE H I := by
    have h1 := i.big y
    have h2 : (i.e y).1 = y.1 := Stg.iso_id i y
    refine Iff.trans ?_ h1.symm
    change _ ↔ (i.e y).1 ∈ Stages.VI (lim_ample hE (pos_type c)) H I
    rw [h2]
  have N := Stg.norI hE H I
  have N' := Stages.norI (lim_ample hE (pos_type c)) H I
  have T := Bnd.topd_of N (pos_of_gt (typein_lt_type (· < ·) (Stg.cI hE H I)))
  have T' := Bnd.topd_of N' (pos_of_gt (typein_lt_type (· < ·) (Stages.cI (lim_ample hE (pos_type c)) H I)))
  have le {a b : Ordinal.{u}} (h : a.toZFSet ⊆ b.toZFSet) : a ≤ b := not_lt.mp fun l => absurd (h (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)) fun k => lt_irrefl _ (Ordinal.toZFSet_mem_toZFSet_iff.mp k)
  refine ⟨le_antisymm (le ?_) (le ?_), fun y hy => ⟨?_, ag ⟨y, hy⟩⟩⟩
  · obtain ⟨x, hx⟩ := i.e.surjective ⟨_, Stages.stV_lev (lim_ample hE (pos_type c)) H I T'.top⟩
    have h2 : (i.e x).1 = x.1 := Stg.iso_id i x
    have h3 : x.1 = (place (Stages.cI (lim_ample hE (pos_type c)) H I)).toZFSet := h2.symm.trans (congrArg Subtype.val hx)
    rw [← h3]; exact T.sub _ ((ag x).mp (h3 ▸ T'.top))
  · exact T'.sub _ ((ag ⟨_, (ord_mem _ _).mpr (typein_lt_type _ _)⟩).mpr T.top)
  · have h2 : (i.e ⟨y, hy⟩).1 = y := Stg.iso_id i ⟨y, hy⟩
    rw [← h2]; exact (i.e ⟨y, hy⟩).2
end Bridge

section Both
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Order.IsSuccLimit (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))

include H' in
/-- **κ ≤ κ', lengths from κ⁺ of L[V] and κ'⁺ of L[V'] on: the second level is a stage of the first one, up to the length.** -/
theorem level_two_plus (hc : Closed (place c)) (hc' : Closed (place c')) (κκ : place c ≤ place c') (l : Bnd.plus V (place c) ≤ typeLT A) (l' : Bnd.plus V' (place c') ≤ typeLT B)
    {θ : Cardinal.{u}} (eθ : θ = Order.succ (2 ^ #(Iio c'))) :
    ∃ (_ : ∀ a : Stage θ, Stages.WfI hE H (Iio a)) (a : Stage θ), Stages.kp hE H a = place c' ∧
      (∀ y ∈ Lev (Stages.vv hE H a) (Stages.dl hE H a), y ∈ Lev V' (typeLT B) → (y ∈ Stages.vv hE H a ↔ y ∈ V')) ∧
      ∀ d ≤ Stages.dl hE H a, d ≤ typeLT B → Lev (Stages.vv hE H a) d = Lev V' d := by
  let M : Ordinal.{u} := (Order.succ (2 ^ θ : Cardinal.{u})).ord
  obtain ⟨E, hEE, a1, a2⟩ := Bnd.ample_above (typeLT A) M
  obtain ⟨E', hEE', b1, b2⟩ := Bnd.ample_above (typeLT B) M
  have tA : typeLT E.ToType = E := Ordinal.type_toType _
  have tB : typeLT E'.ToType = E' := Ordinal.type_toType _
  obtain ⟨c0, ec⟩ := place_onto (A := E.ToType) (o := place c) (by rw [tA]; exact (typein_lt_type _ c).trans a1)
  obtain ⟨c1, ec'⟩ := place_onto (A := E'.ToType) (o := place c') (by rw [tB]; exact (typein_lt_type _ c').trans b1)
  have hA0 : Ample (typeLT E.ToType) := by rw [tA]; exact hEE
  have hB0 : Ample (typeLT E'.ToType) := by rw [tB]; exact hEE'
  have card : #(Iio c1) = #(Iio c') := Cardinal.mk_congr (Equiv.ofBijective _ (pts_bij (c := c1) (c' := c') ec'.symm))
  obtain ⟨HA, w, a, k1, s1, s2, -⟩ := MainCoitPart.Low.two_plus hc hc' κκ H l (pos_type c) H' l' (pos_type c') hA0 ec hB0 ec' (θ := θ) (by rw [card]; exact eθ) (by rw [tA]; exact a2.le) (by rw [tB]; exact b2.le)
  have w0 : ∀ a : Stage θ, Stages.WfI (lim_ample hA0 (pos_type c0)) HA (Iio a) := fun a => bridge_wf hA0 HA (Iio a)
  have le : typeLT A ≤ typeLT E.ToType := by rw [tA]; exact a1.le
  have w1 : ∀ a : Stage θ, Stages.WfI hE H (Iio a) := fun a => wf_len (lim_ample hA0 (pos_type c0)) HA hE H ec.symm le
  obtain ⟨b1', b2'⟩ := bridge_eq hA0 HA (Iio a)
  obtain ⟨e1, e2, e3⟩ := kp_same (lim_ample hA0 (pos_type c0)) HA hE H ec.symm le (Iio a) (by rw [ec]; exact hc) (by rw [ec]; exact l)
  have ek : Stages.kp hE H a = place c' := e1.trans (b1'.trans k1)
  have le' : typeLT B ≤ typeLT E'.ToType := by rw [tB]; exact b1.le
  have key : ∀ y ∈ Lev (Stages.vv hE H a) (Stages.dl hE H a), y ∈ Lev V' (typeLT B) → (y ∈ Stages.vv hE H a ↔ y ∈ V') := by
    intro y hy hy'
    have main (sub : y ⊆ (place c').toZFSet) : y ∈ Stages.VI (lim_ample hA0 (pos_type c0)) HA (Iio a) ↔ y ∈ V' := by
      have m := (s1 y sub).mpr (lev_mono le' hy')
      exact (b2' y m).2.trans (s2 y m)
    constructor
    · intro h
      exact (main (ek ▸ (Stages.norI hE H (Iio a)).sub y h)).mp (e2 h)
    · intro h
      have h := (main (H'.sub y h)).mpr h
      exact (e3 y hy (Stages.stV_lev _ HA (Iio a) h)).mpr h
  exact ⟨w1, a, ek, key, Stg.lev_common key⟩
end Both


end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale.Low
