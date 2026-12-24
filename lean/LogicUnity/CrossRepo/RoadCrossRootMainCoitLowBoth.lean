import LogicUnity.CrossRepo.RoadCrossRootMainCoitLowTwo
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLowLen
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLowFirst

/-!
# Two measures, κ ≤ κ', lengths from κ⁺ on

`level_two_plus`: ω·δ = δ, ω·δ' = δ', V is normal on κ in L_δ[V], V' is normal on κ' in L_δ'[V'], κ ≤ κ', **δ ≥ κ⁺ of L[V] and δ' ≥ κ'⁺ of L[V']**. Then κ' = κ_a for a stage a of the iteration of
L_δ[V] itself, V_a and V' agree on the common sets, and the shorter one of the two levels L_{δ_a}[V_a], L_δ'[V'] is an initial part of the other one.

`short_fails`: for δ' < κ⁺ of L[V] the statement is false, with the best V: a normal measure on all subsets of κ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Cld.Low
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage)
open Rel Dir Dir.Cld Str Cert
open MainCoitPart.Low

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

section Bridge
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

theorem omc_ample {E : Ordinal.{u}} (hE : Ample E) (h : 0 < E) : Omc E := omc_of_closed (hE.closed h)

/-- The two constructions of the stage give isomorphic structures. -/
theorem bridge (I : Type u) [LinearOrder I] [WellFoundedLT I] [WellFoundedLT (Stg.OI hE H I)] : Nonempty (Iso (dS (omc_ample hE (pos_type c)).lims H I) (levS (Stg.OI hE H I) (Stg.VI hE H I))) := by
  have k : IterOf (S₀ := levS A V) (kapL c V hE) I (levS (Stg.OI hE H I) (Stg.VI hE H I)) := (siter_iterOf hE H I).iso (Stg.col hE H I)
  exact (iter_iff (omc_ample hE (pos_type c)) H I _).mp k

theorem bridge_wf (I : Type u) [LinearOrder I] [WellFoundedLT I] [WellFoundedLT (Stg.OI hE H I)] : Stages.WfI (omc_ample hE (pos_type c)) H I := by
  obtain ⟨i⟩ := bridge hE H I
  exact ⟨i.wf (InvImage.wf (fun x : Lev _ _ => x.1) ZFSet.mem_wf)⟩

theorem bridge_eq (I : Type u) [LinearOrder I] [WellFoundedLT I] [WellFoundedLT (Stg.OI hE H I)] [Stages.WfI (omc_ample hE (pos_type c)) H I] :
    place (Stages.cI (omc_ample hE (pos_type c)) H I) = place (Stg.cI hE H I) ∧
      ∀ y ∈ Lev (Stg.VI hE H I) (typeLT (Stg.OI hE H I)), y ∈ Lev (Stages.VI (omc_ample hE (pos_type c)) H I) (typeLT (Stages.OI (omc_ample hE (pos_type c)) H I)) ∧
        (y ∈ Stages.VI (omc_ample hE (pos_type c)) H I ↔ y ∈ Stg.VI hE H I) := by
  obtain ⟨i0⟩ := bridge hE H I
  let i := i0.symm.trans (Stages.col (omc_ample hE (pos_type c)) H I)
  have ag (y : Lev (Stg.VI hE H I) (typeLT (Stg.OI hE H I))) : y.1 ∈ Stages.VI (omc_ample hE (pos_type c)) H I ↔ y.1 ∈ Stg.VI hE H I := by
    have h1 := i.big y
    have h2 : (i.e y).1 = y.1 := Stg.iso_id i y
    refine Iff.trans ?_ h1.symm
    change _ ↔ (i.e y).1 ∈ Stages.VI (omc_ample hE (pos_type c)) H I
    rw [h2]
  have N := Stg.norI hE H I
  have N' := Stages.norI (omc_ample hE (pos_type c)) H I
  have T := Bnd.topd_of N (pos_of_gt (typein_lt_type (· < ·) (Stg.cI hE H I)))
  have T' := Bnd.topd_of N' (pos_of_gt (typein_lt_type (· < ·) (Stages.cI (omc_ample hE (pos_type c)) H I)))
  have le {a b : Ordinal.{u}} (h : a.toZFSet ⊆ b.toZFSet) : a ≤ b := not_lt.mp fun l => absurd (h (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)) fun k => lt_irrefl _ (Ordinal.toZFSet_mem_toZFSet_iff.mp k)
  refine ⟨le_antisymm (le ?_) (le ?_), fun y hy => ⟨?_, ag ⟨y, hy⟩⟩⟩
  · obtain ⟨x, hx⟩ := i.e.surjective ⟨_, Stages.stV_lev (omc_ample hE (pos_type c)) H I T'.top⟩
    have h2 : (i.e x).1 = x.1 := Stg.iso_id i x
    have h3 : x.1 = (place (Stages.cI (omc_ample hE (pos_type c)) H I)).toZFSet := h2.symm.trans (congrArg Subtype.val hx)
    rw [← h3]; exact T.sub _ ((ag x).mp (h3 ▸ T'.top))
  · exact T'.sub _ ((ag ⟨_, (ord_mem _ _).mpr (typein_lt_type _ _)⟩).mpr T.top)
  · have h2 : (i.e ⟨y, hy⟩).1 = y := Stg.iso_id i ⟨y, hy⟩
    rw [← h2]; exact (i.e ⟨y, hy⟩).2
end Bridge

section Both
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Omc (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))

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
  obtain ⟨HA, w, a, k1, s1, s2, -⟩ := two_plus hc hc' κκ H l (pos_type c) H' l' (pos_type c') hA0 ec hB0 ec' (θ := θ) (by rw [card]; exact eθ) (by rw [tA]; exact a2.le) (by rw [tB]; exact b2.le)
  have w0 : ∀ a : Stage θ, Stages.WfI (omc_ample hA0 (pos_type c0)) HA (Iio a) := fun a => bridge_wf hA0 HA (Iio a)
  have le : typeLT A ≤ typeLT E.ToType := by rw [tA]; exact a1.le
  have w1 : ∀ a : Stage θ, Stages.WfI hE H (Iio a) := fun a => wf_len (omc_ample hA0 (pos_type c0)) HA hE H ec.symm le
  obtain ⟨b1', b2'⟩ := bridge_eq hA0 HA (Iio a)
  obtain ⟨e1, e2, e3⟩ := kp_same (omc_ample hA0 (pos_type c0)) HA hE H ec.symm le (Iio a) (by rw [ec]; exact hc) (by rw [ec]; exact l)
  have ek : Stages.kp hE H a = place c' := e1.trans (b1'.trans k1)
  have le' : typeLT B ≤ typeLT E'.ToType := by rw [tB]; exact b1.le
  have key : ∀ y ∈ Lev (Stages.vv hE H a) (Stages.dl hE H a), y ∈ Lev V' (typeLT B) → (y ∈ Stages.vv hE H a ↔ y ∈ V') := by
    intro y hy hy'
    have main (sub : y ⊆ (place c').toZFSet) : y ∈ Stages.VI (omc_ample hA0 (pos_type c0)) HA (Iio a) ↔ y ∈ V' := by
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

/-! ### Short lengths -/

section Short
open Sam Dis
open SubtleOmega (NormalMeasure)
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- For V = `fam U` all iterates along well-orders are well-founded, at each length. -/
theorem wf_fam (U : NormalMeasure Ω) {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} (hE : Omc (typeLT A)) (H : NormalAt (fam U) (place c) (typeLT A)) (I : Type u) [LinearOrder I] [WellFoundedLT I] :
    Stages.WfI hE H I := by
  refine ⟨wf_of_common hE H fun G hG => ?_⟩
  choose Y _ h2 h3 using hG
  obtain ⟨x, hx⟩ := U.U.nonempty_of_mem (U.countable (fun n => {x : Ω | (place x).toZFSet ∈ zs c (Y n)}) fun n => (h2 n).2)
  have hx (n : ℕ) : ∃ y ∈ Y n, (place x).toZFSet = (place y.1).toZFSet := mem_zs.mp (show (place x).toZFSet ∈ zs c (Y n) from mem_iInter.mp hx n)
  obtain ⟨y, -, e⟩ := hx 0
  refine ⟨y, mem_iInter.mpr fun n => h3 n ?_⟩
  obtain ⟨y', h, e'⟩ := hx n
  rwa [show y = y' from Subtype.ext (place_inj (Ordinal.toZFSet_injective (e.symm.trans e')))]

/-- **The bound is needed.** U is a normal measure on all subsets of κ, V = `fam U`. For each e < κ⁺ of L[V] there is a length d with e, κ < d < κ⁺ of L[V], ω·d = d, such that for each A with ω·δ = δ ≥ κ⁺ of L[V]
the first stage L_{d₁}[V₁] of L_d[V] has a measure on κ₁ > κ, and κ₁ is not the image of κ in any stage of L_δ[V]. The stages exist by `wf_fam`. -/
theorem short_fails (U : NormalMeasure Ω) {e : Ordinal.{u}} (he : e < Bnd.plus (fam U) (typeLT Ω)) : ∃ (B : Type u) (_ : LinearOrder B) (_ : WellFoundedLT B) (c' : B) (hE' : Omc (typeLT B)) (H' : NormalAt (fam U) (place c') (typeLT B)),
    place c' = typeLT Ω ∧ e < typeLT B ∧ typeLT B < Bnd.plus (fam U) (typeLT Ω) ∧
    ∀ (A : Type u) [LinearOrder A] [WellFoundedLT A] (c : A) (hE : Omc (typeLT A)) (H : NormalAt (fam U) (place c) (typeLT A)), place c = typeLT Ω → Bnd.plus (fam U) (typeLT Ω) ≤ typeLT A →
    ∀ (W W' : Type u) [LinearOrder W] [WellFoundedLT W] [LinearOrder W'] [WellFoundedLT W'] [∀ a : W, Stages.WfI hE H (Iio a)] [∀ a : W', Stages.WfI hE' H' (Iio a)] (a' s' : W'), IsMin a' → a' ⋖ s' →
      typeLT Ω < Stages.kp hE' H' s' ∧ ∀ b : W, Stages.kp hE H b ≠ Stages.kp hE' H' s' := by
  obtain ⟨θ, r, h, eθ⟩ := fam_card U
  have hc : Closed (typeLT Ω) := eθ ▸ closed_card h
  have T : Bnd.Topd (fam U) (typeLT Ω) := Bnd.topd_of (fam_normal U 1) one_pos
  obtain ⟨d, h1, h2, h3, h4⟩ := exists_short T hc he
  have tB : typeLT d.ToType = d := Ordinal.type_toType _
  obtain ⟨c', ec'⟩ := place_onto (A := d.ToType) (o := typeLT Ω) (by rw [tB]; exact h2)
  refine ⟨d.ToType, inferInstance, inferInstance, c', by rw [tB]; exact h4, by rw [ec']; exact fam_normal U _, ec', by rw [tB]; exact h1, by rw [tB]; exact h3, ?_⟩
  intro A _ _ c hE H ec long W W' _ _ _ _ _ _ a' s' m hs
  have cc : (place c).card = θ := by rw [ec, ← eθ, card_ord]
  have := no_stage (W := W) hE H _ _ (by rw [cc]; exact r) (by rw [cc, ec]; exact eθ) (by rw [ec]; exact hc) (ec'.trans ec.symm)
    (by rw [ec, tB]; exact h3) (by rw [ec]; exact long) m hs
  rw [ec] at this
  exact this
end Short

end LogicUnity.CrossRepo.MainCoitPart.Dir.Cld.Low
