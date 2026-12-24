import LogicUnity.CrossRepo.RoadCrossRootMainCoitKapGap

/-!
# Two structures with one measure on κ ≤ κ'

`stage_two_kappas`: (L_δ[V], ∈, V) and (L_δ'[V'], ∈, V') have ample lengths and one normal measure, on κ and κ', κ ≤ κ'. θ is regular, uncountable, above 2^κ', all iterates of length < θ are
well-founded, and δ, δ' are at least a regular cardinal δ₀ > θ with μ^κ' < δ₀ for all μ < δ₀. **Then there is a stage N_a = (L_{δ_a}[V_a], ∈, V_a), a < θ, of the iteration of the first
structure with κ_a = κ', and N_a and the second structure have the same subsets of κ', the same large sets, and the same levels up to the smaller one of the two lengths.**

`two_kappas_explicit`: θ = (2^κ')⁺ and δ, δ' ≥ (2^θ)⁺ are enough. `two_measures`: for two normal measures on κ ≤ κ' (on all subsets) this holds with δ = δ' any large cardinal.
(The version for levels of Jech, Set Theory, Theorem 19.14(iii).)
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open SubtleOmega (NormalMeasure)
open Rel Str

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Stg

section Eq
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))
variable {I J : Type u} [LinearOrder I] [LinearOrder J]

/-- Isomorphic iterates of two structures have the same length, critical point and predicate. -/
theorem iterates_eq [WellFoundedLT (OI hE H I)] [WellFoundedLT (OI hE' H' J)] (i : Iso (siterS hE H I) (siterS hE' H' J)) (hi : i.e (SIter.kap hE H I) = SIter.kap hE' H' J) :
    typeLT (OI hE H I) = typeLT (OI hE' H' J) ∧ place (cI hE H I) = place (cI hE' H' J) ∧ VI hE H I = VI hE' H' J := by
  let k : Iso (levZ (VI hE H I) (typeLT (OI hE H I))) (levZ (VI hE' H' J) (typeLT (OI hE' H' J))) := ((col hE H I).symm.trans i).trans (col hE' H' J)
  have ek : k.e (kapL (cI hE H I) (VI hE H I) (ampI hE H I)) = kapL (cI hE' H' J) (VI hE' H' J) (ampI hE' H' J) := by
    change (col hE' H' J).e (i.e ((col hE H I).e.symm _)) = _
    rw [col_symm_kap, hi, ← col_kap]
  have kv {V V' : Set ZFSet.{u}} {d d' : Ordinal.{u}} (k : Iso (levZ V d) (levZ V' d')) (h : ∀ y ∈ V, y ∈ Lev V d) : V ⊆ V' := fun y hy => by
    have := (k.big ⟨y, h y hy⟩).mp hy
    change (k.e _).1 ∈ V' at this
    rwa [iso_id k] at this
  refine ⟨iso_len k, ?_, subset_antisymm (kv k fun y => stV_lev hE H I) (kv k.symm fun y => stV_lev hE' H' J)⟩
  have h1 := iso_id k (kapL (cI hE H I) (VI hE H I) (ampI hE H I))
  rw [ek] at h1
  exact (Ordinal.toZFSet_injective h1).symm

variable (I J) in
/-- **The iterate of a stage**: well-foundedness, length, critical point, predicate. -/
theorem add_eq [WellFoundedLT J] [WellFoundedLT (OI hE H I)] [WellFoundedLT (OI hE H (I ⊕ₗ J))] : ∃ _ : WellFoundedLT (OI (ampI hE H I) (norI hE H I) J),
    typeLT (OI (ampI hE H I) (norI hE H I) J) = typeLT (OI hE H (I ⊕ₗ J)) ∧ place (cI (ampI hE H I) (norI hE H I) J) = place (cI hE H (I ⊕ₗ J)) ∧
      VI (ampI hE H I) (norI hE H I) J = VI hE H (I ⊕ₗ J) := by
  obtain ⟨i, hi, -⟩ := stage_add hE H I J
  have w : WellFoundedLT (OI (ampI hE H I) (norI hE H I) J) := wf_ord _ _ J (i.wf (wf_set hE H))
  refine ⟨w, iterates_eq _ _ hE H i ?_⟩
  have := hi (SIter.kap hE H I)
  rw [col_kap] at this
  exact this
end Eq

section Many
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))
variable {θ : Cardinal.{u}} (h : ℵ₀ < θ)

include h in
/-- **Many common images**, for two critical points of size at most K. -/
theorem many_common [WellFoundedLT (OI hE H (Stage θ))] [WellFoundedLT (OI hE' H' (Stage θ))] {K δ₀ : Cardinal.{u}} (hK : #(Iio c) ≤ K) (hK' : #(Iio c') ≤ K) (k : Order.succ K < δ₀)
    (r₀ : δ₀.IsRegular) (hθ : θ < δ₀) (pw₀ : ∀ μ < δ₀, μ ^ K < δ₀) (hA : δ₀.ord ≤ typeLT A) (hB : δ₀.ord ≤ typeLT B) : δ₀ ≤ #(cmn (jo hE H θ) (jo hE' H' θ)) := by
  have inf := kap_inf hE H
  have inf' := kap_inf hE' H'
  have pw {L : Cardinal.{u}} (hL : L ≤ K) (iL : ℵ₀ ≤ L) (μ : Cardinal.{u}) (hμ : μ < δ₀) : μ ^ L < δ₀ := by
    rcases eq_or_ne μ 0 with rfl | n
    · rw [zero_power (aleph0_pos.trans_le iL).ne']; exact aleph0_pos.trans_le r₀.aleph0_le
    · exact (power_le_power_left n hL).trans_lt (pw₀ μ hμ)
  exact common_fixed (inf.trans hK) r₀ k hA hB (jp_mono _ _) (jp_mono _ _) (fun a ha => jp_small _ _ inf h.le hθ (pw hK inf) a ha)
    (fun a ha => jp_small _ _ inf' h.le hθ (pw hK' inf') a ha) (fun l h1 h2 => jp_fix _ _ inf l h1 fun X hX => h2 X (hX.trans hK))
    (fun l h1 h2 => jp_fix _ _ inf' l h1 fun X hX => h2 X (hX.trans hK'))
end Many

theorem card_place {A : Type u} [LinearOrder A] [WellFoundedLT A] (a : A) : #(Iio a) = (place a).card := by rw [place, card_typein]; rfl

theorem place_covby {W : Type u} [LinearOrder W] [WellFoundedLT W] {a s : W} (h : a ⋖ s) : place s = Order.succ (place a) := by
  refine le_antisymm (not_lt.mp fun l => ?_) (Order.succ_le_of_lt (place_lt.mpr h.lt))
  obtain ⟨x, hx⟩ := place_onto (l.trans (typein_lt_type _ s))
  rw [← hx] at l
  exact h.2 (place_lt.mp ((Order.lt_succ _).trans_eq hx.symm)) (place_lt.mp l)

/-- One more index. -/
theorem iio_succ {W W' : Type u} [LinearOrder W] [WellFoundedLT W] [LinearOrder W'] [WellFoundedLT W'] {a s : W} (h : a ⋖ s) {a' s' : W'} (mn : IsMin a') (h' : a' ⋖ s') :
    Nonempty (Iio a ⊕ₗ Iio s' ≃o Iio s) := by
  have : WellFoundedLT (Iio a ⊕ₗ Iio s') := ⟨Sum.lex_wf wellFounded_lt wellFounded_lt⟩
  have p0 : place a' = 0 := by
    by_contra n
    obtain ⟨x, hx⟩ := place_onto ((_root_.pos_iff_ne_zero.mpr n).trans (typein_lt_type _ a'))
    exact mn.not_lt (place_lt.mp (hx.trans_lt (_root_.pos_iff_ne_zero.mpr n)))
  have e : typeLT (Iio a ⊕ₗ Iio s') = typeLT (Iio s) := by
    have h1 : typeLT (Iio a ⊕ₗ Iio s') = typeLT (Iio a) + typeLT (Iio s') := Ordinal.type_sum_lex _ _
    have t {W : Type u} [LinearOrder W] [WellFoundedLT W] (x : W) : typeLT (Iio x) = place x := type_Iio_lt x
    rw [h1, t, t, t, place_covby h, place_covby h', p0]; simp
  obtain ⟨r⟩ := Ordinal.type_eq.mp e
  exact ⟨OrderIso.ofRelIsoLT r⟩

section Main
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Ample (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (pw : 2 ^ #(Iio c') < θ)

include r h pw in
/-- **Theorem (κ ≤ κ').** The second structure is a stage of the first one, on the common part of the levels. -/
theorem stage_two_kappas [∀ a : Stage θ, WellFoundedLT (OI hE H (Iio a))] [∀ a : Stage θ, WellFoundedLT (OI hE' H' (Iio a))] (le : place c ≤ place c') {δ₀ : Cardinal.{u}}
    (r₀ : δ₀.IsRegular) (hθ : θ < δ₀) (pw₀ : ∀ μ < δ₀, μ ^ #(Iio c') < δ₀) (hA : δ₀.ord ≤ typeLT A) (hB : δ₀.ord ≤ typeLT B) :
    ∃ a : Stage θ, kp hE H a = place c' ∧ Same (place c') (vv hE H a) V' (dl hE H a) (typeLT B) := by
  have wθ := wf_theta hE H r h
  have wθ' := wf_theta hE' H' r h
  have ls := isSuccLimit_ord h.le
  have cθ : place c' < θ.ord := by rw [lt_ord, ← card_place]; exact (cantor _).trans pw
  -- the least s with κ' < κ_s
  have ne : ({s : Stage θ | place c' < kp hE H s}).Nonempty := by
    obtain ⟨x, hx⟩ := pl_onto (ls.succ_lt cθ)
    refine ⟨x, ?_⟩
    have := (kn_norm hE H (θ := θ)).le _ (pl_lt x)
    rw [kn_place, hx] at this
    exact (Order.lt_succ _).trans_le this
  obtain ⟨s, hs, ms⟩ := (wellFounded_lt (α := Stage θ)).has_min _ ne
  have hs : place c' < kp hE H s := hs
  have nm : ¬ IsMin s := fun m => by rw [kp_min hE H m] at hs; exact absurd le (not_le.mpr hs)
  obtain ⟨a, as⟩ : ∃ a, a ⋖ s := by
    by_contra n; push Not at n
    obtain ⟨x, h1, h2⟩ := kap_lim hE H nm n hs
    exact ms x h2 h1
  have la : kp hE H a ≤ place c' := not_lt.mp fun k => ms a k as.lt
  -- the stage a as a structure
  have aθ : #(Iio a) < θ := by rw [card_place]; exact lt_ord.mp (pl_lt a)
  obtain ⟨ρ⟩ := theta_absorb h (Iio a) aθ
  have w1 : WellFoundedLT (OI hE H (Iio a ⊕ₗ Stage θ)) := wf_iso hE H ρ.symm
  obtain ⟨w2, -⟩ := add_eq hE H (Iio a) (Stage θ)
  have w3 (b : WithTop (Stage θ)) := wf_w (ampI hE H (Iio a)) (norI hE H (Iio a)) (θ := θ) b
  have hA' : δ₀.ord ≤ typeLT (OI hE H (Iio a)) := hA.trans (type_le_iff'.mpr
    ⟨(OrderEmbedding.ofStrictMono (jc (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2 (Iio a)) fun _ _ l => jc_lt _ _ _ l).ltEmbedding⟩)
  have cK : #(Iio (cI hE H (Iio a))) ≤ #(Iio c') := by rw [card_place, card_place]; exact Ordinal.card_le_card la
  have pw1 : 2 ^ #(Iio (cI hE H (Iio a))) < θ := (power_le_power_left two_ne_zero cK).trans_lt pw
  have k : Order.succ #(Iio c') < δ₀ := (Order.succ_le_of_lt (cantor _)).trans_lt (pw.trans hθ)
  have mc := many_common (ampI hE H (Iio a)) (norI hE H (Iio a)) hE' H' h cK le_rfl k r₀ hθ pw₀ hA' hB
  have mc : #(Iio (cI hE H (Iio a))) < _ := (cK.trans_lt ((Order.lt_succ _).trans k)).trans_le mc
  rcases la.eq_or_lt with e | l
  · refine ⟨a, e, ?_⟩
    have := unique_of_common (ampI hE H (Iio a)) (norI hE H (Iio a)) hE' H' e r h pw1 mc
    exact e ▸ this
  · exfalso
    obtain ⟨i₀, σ, m0, -, up⟩ := exists_shift h
    have m1 : IsMin (i₀ : WithTop (Stage θ)) := fun i hi => by
      obtain ⟨i, rfl⟩ := WithTop.ne_top_iff_exists.mp (hi.trans_lt (WithTop.coe_lt_top i₀)).ne
      exact WithTop.coe_le_coe.mpr (m0 (WithTop.coe_le_coe.mp hi))
    obtain ⟨s', hs', -⟩ := exists_next (WithTop.coe_lt_top i₀)
    refine no_gap (ampI hE H (Iio a)) (norI hE H (Iio a)) hE' H' r h pw1 pw l mc m1 hs' ?_
    -- κ₁ of the stage a is κ_s
    obtain ⟨ρ'⟩ := iio_succ as m1 hs'
    have w4 : WellFoundedLT (OI hE H (Iio a ⊕ₗ Iio s')) := wf_iso hE H ρ'.symm
    obtain ⟨_, -, e, -⟩ := add_eq hE H (Iio a) (Iio s')
    exact hs.trans_eq ((stage_iso_eq hE H ρ'.symm).2.1.trans e.symm)

/-- **Explicit bound.** -/
theorem two_kappas_explicit (eθ : θ = Order.succ (2 ^ #(Iio c'))) [∀ a : Stage θ, WellFoundedLT (OI hE H (Iio a))] [∀ a : Stage θ, WellFoundedLT (OI hE' H' (Iio a))]
    (le : place c ≤ place c') (hA : (Order.succ (2 ^ θ : Cardinal.{u})).ord ≤ typeLT A) (hB : (Order.succ (2 ^ θ : Cardinal.{u})).ord ≤ typeLT B) :
    ∃ a : Stage θ, kp hE H a = place c' ∧ Same (place c') (vv hE H a) V' (dl hE H a) (typeLT B) := by
  have inf := kap_inf hE' H'
  have i2 : ℵ₀ ≤ 2 ^ #(Iio c') := inf.trans (cantor _).le
  have pw : 2 ^ #(Iio c') < θ := eθ ▸ Order.lt_succ _
  have h : ℵ₀ < θ := i2.trans_lt pw
  refine stage_two_kappas hE H hE' H' (eθ ▸ isRegular_succ i2) h pw le (isRegular_succ (h.le.trans (cantor _).le)) ((cantor _).trans (Order.lt_succ _)) (fun μ hμ => ?_) hA hB
  refine Order.lt_succ_of_le ((power_le_power_right (Order.lt_succ_iff.mp hμ)).trans ?_)
  rw [← power_mul]
  exact power_le_power_left two_ne_zero ((mul_le_max _ _).trans (max_le (max_le le_rfl ((cantor _).trans pw).le) h.le))

end Main

/-- **Two normal measures on κ ≤ κ'** (on all subsets). -/
theorem two_measures {A : Type u} [LinearOrder A] [WellFoundedLT A] (hE : Ample (typeLT A)) {c c' : A} (le : c ≤ c') (W : NormalMeasure (Iio c)) (W' : NormalMeasure (Iio c'))
    {θ : Cardinal.{u}} (eθ : θ = Order.succ (2 ^ #(Iio c'))) (hA : (Order.succ (2 ^ θ : Cardinal.{u})).ord ≤ typeLT A) :
    ∃ (_ : ∀ a : Stage θ, WellFoundedLT (OI hE (normalAt_ofZ W (typeLT A)) (Iio a))) (a : Stage θ), kp hE (normalAt_ofZ W (typeLT A)) a = place c' ∧
      Same (place c') (vv hE (normalAt_ofZ W (typeLT A)) a) (ofZ W') (dl hE (normalAt_ofZ W (typeLT A)) a) (typeLT A) := by
  have w1 := fun a : Stage θ => ofZ_wf hE W (Iio a)
  have w2 := fun a : Stage θ => ofZ_wf hE W' (Iio a)
  exact ⟨w1, two_kappas_explicit hE _ hE (normalAt_ofZ W' _) eθ ((typein_le_typein _).mpr (not_lt.mpr le)) hA hA⟩

end Stg
end LogicUnity.CrossRepo.MainCoitPart
