import LogicUnity.CrossRepo.RoadOneMeasureBelowMap

/-!
# One measure: all short levels below θ, if some κ₀ < θ has a long measure

θ is a regular uncountable cardinal, V' a normal measure on θ at a length from θ⁺ of L[V'] on, and some κ₀ < θ has a V₀ that is normal at a length from κ₀⁺ of L[V₀] on.

* **`clubs_in`**: then every element of V' in L[V'] contains a closed unbounded subset of θ.
* **`short_below`**: so for every level L_δ[V], δ < θ a limit, V normal on any κ for it, whose iterate N of length θ is well-founded, N is L_e[V'], κ ↦ θ, and the second level is not moved.
* `short_other`: the case κ₀ = κ: a long W on κ, which need not agree with V.
* `ShortAll`, `ShortRest`, **`all_iff_rest`**: the statement for all short levels, and what is left of it.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal Set
open MainCoitPart MainCoitPart.Rel MainCoitPart.Cert
open MainCoitPart.Dir.Ale
open MainCoitPart.Dir.Ale.Stages (WfI col vv dl kp kl pi)
open MainCoit (Stage)
open Inside

set_option autoImplicit false

universe u

section Lib
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {W : Type u} [LinearOrder W] [WellFoundedLT W] [∀ a : W, WfI hE H (Iio a)]

omit [WellFoundedLT W] in
/-- The stages are at least as long as the level. -/
theorem dl_le (b : W) : typeLT A ≤ dl hE H b := by
  refine not_lt.mp fun h => ?_
  let x : Lev V (typeLT A) := ⟨(dl hE H b).toZFSet, (ord_mem _ _).mpr h⟩
  have h1 := img_rank (cst_bdd hE H (col hE H (Iio b))) _ x rfl
  have h2 := MainCoitPart.Rel.rank_lt ((col hE H (Iio b)).e (cst hE H (Iio b) x)).2
  rw [show x.1 = (dl hE H b).toZFSet from rfl, Ordinal.rank_toZFSet] at h1
  exact absurd h2 (not_lt.mpr h1)

/-- The critical points from a on, below a limit b with κ_b = θ, are closed and unbounded in θ. -/
theorem crit_clubs {θ : Cardinal.{u}} {b : W} (mn : ¬ IsMin b) (sc : ∀ a, ¬ a ⋖ b) (e : kp hE H b = θ.ord) {y : ZFSet.{u}} (hy : y ⊆ θ.ord.toZFSet) {a : W} (ha : a < b)
    (h : ∀ d, a ≤ d → d < b → (kp hE H d).toZFSet ∈ y) : y ∈ clubSets θ := by
  refine ⟨hy, {ξ | ∃ d, a ≤ d ∧ d < b ∧ ξ = kp hE H d}, ?_, fun α hα => ?_, fun ζ hζ _ k => ?_⟩
  · rintro _ ⟨d, h1, h2, rfl⟩
    exact ⟨e ▸ Stages.kap_lt hE H h2, h d h1 h2⟩
  · obtain ⟨d, h1, h2⟩ := Stages.kap_lim hE H mn sc (hα.trans_eq e.symm)
    refine ⟨_, ⟨max a d, le_max_left _ _, max_lt ha h1, rfl⟩, h2.trans_le ?_⟩
    rcases (le_max_right a d).eq_or_lt with q | q
    · rw [← q]
    · exact (Stages.kap_lt hE H q).le
  · -- the least index with ζ ≤ κ_d
    have mono {x y : W} (h : x ≤ y) : kp hE H x ≤ kp hE H y := by
      rcases h.eq_or_lt with rfl | q
      · exact le_rfl
      · exact (Stages.kap_lt hE H q).le
    obtain ⟨d, hd, low⟩ := (wellFounded_lt (α := W)).has_min {d | ζ ≤ kp hE H d} ⟨b, (hζ.trans_eq e.symm).le⟩
    have low (x : W) (hx : x < d) : kp hE H x < ζ := not_le.mp fun q => low x q hx
    have db : d < b := by
      obtain ⟨x, h1, h2⟩ := Stages.kap_lim hE H mn sc (hζ.trans_eq e.symm)
      exact (not_lt.mp fun q => absurd (low x q) (not_lt.mpr h2.le)).trans_lt h1
    have up {α : Ordinal.{u}} (hα : α < ζ) : ∃ x, a ≤ x ∧ x < d ∧ α < kp hE H x := by
      obtain ⟨_, ⟨x, h1, -, rfl⟩, h3, h4⟩ := k α hα
      exact ⟨x, h1, not_le.mp fun q => absurd (hd.trans (mono q)) (not_le.mpr h4), h3⟩
    have pos : 0 < ζ := pos_iff_ne_zero.mpr ‹_›
    obtain ⟨x0, a0, x0d, -⟩ := up pos
    refine ⟨d, a0.trans x0d.le, db, le_antisymm hd (not_lt.mp fun q => ?_)⟩
    by_cases sd : ∃ x, x ⋖ d
    · obtain ⟨x, hx⟩ := sd
      obtain ⟨z, -, h2, h3⟩ := up (low x hx.lt)
      exact absurd h3 (not_lt.mpr (mono (not_lt.mp fun q => hx.2 q h2)))
    · obtain ⟨x, h1, h2⟩ := Stages.kap_lim hE H (not_isMin_iff.mpr ⟨x0, x0d⟩) (fun x hx => sd ⟨x, hx⟩) q
      exact absurd (low x h1) (not_lt.mpr h2.le)
end Lib

/-- **Every element of V' in L[V'] contains a closed unbounded set**, if some κ₀ < θ has a long measure V₀. θ need not be regular. -/
theorem clubs_in {θ : Cardinal.{u}} {κ₀ δ₀ δ' : Ordinal.{u}} {V₀ V' : Set ZFSet.{u}} (hθ : ℵ₀ < θ) (κθ : κ₀ < θ.ord) (h : NormalFor V₀ κ₀ δ₀) (l : succL V₀ κ₀ ≤ δ₀)
    (h' : NormalFor V' θ.ord δ') (l' : succL V' θ.ord ≤ δ') {y : ZFSet.{u}} {e : Ordinal.{u}} (hy : y ∈ L V' e) (k : y ∈ V') : y ∈ clubSets θ := by
  have cl := closed_long h l
  have cl' := closed_long h' l'
  have all' := long_plain h' l'
  let D : Ordinal.{u} := max e (max (Bnd.plus V₀ κ₀) (max θ.ord (Bnd.plus V' θ.ord))) + ω
  have up {x : Ordinal.{u}} (h : x ≤ max e (max (Bnd.plus V₀ κ₀) (max θ.ord (Bnd.plus V' θ.ord)))) : x < D := h.trans_lt (lt_add_of_pos_right _ omega0_pos)
  have hD : Order.IsSuccLimit D := isSuccLimit_add _ isSuccLimit_omega0
  have eD : e < D := up (le_max_left _ _)
  have pD : Bnd.plus V₀ κ₀ < D := up ((le_max_left _ _).trans (le_max_right _ _))
  have θD : θ.ord < D := up (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have qD : Bnd.plus V' θ.ord < D := up (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  obtain ⟨c, hc, t, hE, H⟩ := dataL hD (κθ.trans θD) (long_plain h l D)
  obtain ⟨c', hc', t', hE', H'⟩ := dataL hD θD (all' D)
  obtain ⟨w, b, k1, k2, k3⟩ := MainCoitPart.Dir.Ale.Low.level_two_plus hE H H' (by rw [hc]; exact cl) (by rw [hc']; exact cl') (by rw [hc, hc']; exact κθ.le)
    (by rw [hc, t]; exact pD.le) (by rw [hc', t']; exact qD.le) rfl
  rw [hc'] at k1
  rw [t'] at k2 k3
  have Db : D ≤ dl hE H b := by have := dl_le hE H b; rwa [t] at this
  rw [L_eq] at hy
  have hyb : y ∈ Lev (vv hE H b) (dl hE H b) := lev_mono (eD.le.trans Db) (by rw [k3 e (eD.le.trans Db) eD.le]; exact hy)
  have yb : y ∈ vv hE H b := (k2 y hyb (lev_mono eD.le hy)).mpr k
  have ys : y ⊆ θ.ord.toZFSet := h'.sub y k
  have mn : ¬ IsMin b := fun m => by
    have := kp_start hE H fun i hi => (m.not_lt hi)
    rw [k1, hc] at this
    exact κθ.ne' this
  have sc (a) : ¬ a ⋖ b := fun s => by
    have aθ : kp hE H a < θ.ord := k1 ▸ Stages.kap_lt hE H s.lt
    have na : NormalFor (vv hE H a) (kp hE H a) (dl hE H a) := (normal_iff _ _ _).mpr (Stages.norI hE H (Iio a))
    have ca : Closed (kp hE H a) := closed_lim (Stages.ampI hE H (Iio a)) (typein_lt_type _ _) (Stages.norI hE H (Iio a))
    have la : succL (vv hE H a) (kp hE H a) ≤ dl hE H a := by
      rw [succL_eq]
      refine Bnd.plus_le.trans (le_trans (ord_le_ord.mpr (Order.succ_le_of_lt (lt_ord.mp aθ))) (θD.le.trans ?_))
      have := dl_le hE H a; rwa [t] at this
    have p := plus_lt hθ.le na la h' l' aθ
    have := succ_card hE H s ca
    rw [k1, card_ord] at this
    exact absurd this (not_le.mpr (max_lt hθ (lt_ord.mp p)))
  obtain ⟨a, ha, q⟩ := Stages.tail_iff hE H mn sc ⟨y, hyb⟩ (by rw [k1]; exact ys)
  exact crit_clubs hE H mn sc k1 ys ha fun d h1 h2 => (q d h1 h2).mp yb

/-- **All short levels below θ, if some κ₀ < θ has a long measure.** V₀ is normal on κ₀ < θ at a length from κ₀⁺ of L[V₀] on. V is a normal measure on κ for L_δ[V], δ < θ any limit, and the iterate N of length θ is
well-founded. Then N is L_e[V'], κ ↦ θ, for every V' normal on θ at a length from θ⁺ of L[V'] on; e depends on the first level only. -/
theorem short_below (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}) (θ : Cardinal.{u}) (r : θ.IsRegular) (hθ : ℵ₀ < θ) (low : ∃ (κ₀ δ₀ : Ordinal.{u}) (V₀ : Set ZFSet.{u}), κ₀ < θ.ord ∧ NormalFor V₀ κ₀ δ₀ ∧ succL V₀ κ₀ ≤ δ₀)
    (hδ : Order.IsSuccLimit δ) (h : NormalFor V κ δ) (δθ : δ < θ.ord) (K : (lev V δ).M) (hK : K.1 = κ.toZFSet) (N : Str.{u+1}) (j : (lev V δ).M → N.M) (hN : IsIterate K θ.ord.ToType N j) (wf : WellFounded N.E) :
    ∃ e : Ordinal.{u}, Order.IsSuccLimit e ∧ δ ≤ e ∧ θ.ord < e ∧ ∀ (V' : Set ZFSet.{u}) (δ' : Ordinal.{u}), NormalFor V' θ.ord δ' → succL V' θ.ord ≤ δ' →
      ∃ i : N.M → (lev V' e).M, IsIso i ∧ (i (j K)).1 = θ.ord.toZFSet := by
  obtain ⟨κ₀, δ₀, V₀, κθ, h0, l0⟩ := low
  obtain ⟨e, e1, e2, e3, n, -, i, hi, hiK⟩ := limit_ultrapower_theta κ δ V θ hδ h r hθ δθ K hK N j hN wf
  refine ⟨e, e1, e2, e3, fun V' δ' h' l' => ?_⟩
  have n' := long_plain h' l' e
  have g : ∀ y ∈ L (clubSets θ) e, y ∈ L V' e → (y ∈ clubSets θ ↔ y ∈ V') := fun y h1 h2 => by
    refine ⟨fun q => (one_of n' h2 q.1).resolve_right fun k => ?_, fun k => clubs_in hθ κθ h0 l0 h' l' h2 k⟩
    exact not_both n e1 e3 h1 q (clubs_in hθ κθ h0 l0 h' l' (rest_mem e1 e3 h2) k)
  have eL := agree_levels g e le_rfl le_rfl
  exact move_level eL (fun x hx => g x hx (eL ▸ hx)) i hi hiK

/-! ### What is left -/

/-- The iterate of length θ of a short level is a level of the long measure on θ. -/
def Moves (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}) (θ : Cardinal.{u}) (V' : Set ZFSet.{u}) : Prop :=
  ∀ K : (lev V δ).M, K.1 = κ.toZFSet → ∀ (N : Str.{u+1}) (j : (lev V δ).M → N.M), IsIterate K θ.ord.ToType N j → WellFounded N.E → ∃ e, ∃ i : N.M → (lev V' e).M, IsIso i ∧ (i (j K)).1 = θ.ord.toZFSet

/-- V is normal on κ at a length from κ⁺ of L[V] on. -/
def Long (V : Set ZFSet.{u}) (κ : Ordinal.{u}) : Prop := ∃ δ₀, NormalFor V κ δ₀ ∧ succL V κ ≤ δ₀

/-- **All short levels against a long measure on θ.** -/
def ShortAll : Prop := ∀ (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}) (θ : Cardinal.{u}) (V' : Set ZFSet.{u}), θ.IsRegular → ℵ₀ < θ → Order.IsSuccLimit δ → NormalFor V κ δ → δ < θ.ord → Long V' θ.ord → Moves κ δ V θ V'

/-- **What is left of it**: θ has no normal measure on all subsets, no κ₀ < θ has a long measure, and the level is not in L[V'] with its part of V. -/
def ShortRest : Prop := ∀ (κ δ : Ordinal.{u}) (V : Set ZFSet.{u}) (θ : Cardinal.{u}) (V' : Set ZFSet.{u}), θ.IsRegular → ℵ₀ < θ → Order.IsSuccLimit δ → NormalFor V κ δ → δ < θ.ord → Long V' θ.ord →
  (∀ V₀ : Set ZFSet.{u}, ¬ NormalAll V₀ θ.ord) → (∀ κ₀ < θ.ord, ∀ V₀ : Set ZFSet.{u}, ¬ Long V₀ κ₀) →
  (¬ ∃ d, ∃ m ∈ L V' d, ∃ v ∈ L V' d, (∀ z, z ∈ m ↔ z ∈ L V δ) ∧ ∀ z, z ∈ v ↔ z ∈ V ∧ z ∈ L V δ) → Moves κ δ V θ V'

/-- **The statement for all short levels is the statement for the rest.** -/
theorem all_iff_rest : ShortAll.{u} ↔ ShortRest.{u} := by
  refine ⟨fun P κ δ V θ V' r hθ hδ h l L' _ _ _ => P κ δ V θ V' r hθ hδ h l L', fun P κ δ V θ V' r hθ hδ h l L' => ?_⟩
  obtain ⟨δ', h', l'⟩ := id L'
  by_cases h1 : ∃ κ₀ < θ.ord, ∃ V₀ : Set ZFSet.{u}, Long V₀ κ₀
  · obtain ⟨κ₀, q, V₀, δ₀, n0, l0⟩ := h1
    intro K hK N j hN wf
    obtain ⟨e, -, -, -, k⟩ := short_below κ δ V θ r hθ ⟨κ₀, δ₀, V₀, q, n0, l0⟩ hδ h l K hK N j hN wf
    exact ⟨e, k V' δ' h' l'⟩
  by_cases h2 : ∃ d, ∃ m ∈ L V' d, ∃ v ∈ L V' d, (∀ z, z ∈ m ↔ z ∈ L V δ) ∧ ∀ z, z ∈ v ↔ z ∈ V ∧ z ∈ L V δ
  · intro K hK N j hN wf
    obtain ⟨e, -, -, -, k⟩ := short_inside κ δ V θ hδ h r hθ l K hK N j hN wf
    exact ⟨e, k V' δ' h' l' h2⟩
  by_cases h3 : ∃ V₀ : Set ZFSet.{u}, NormalAll V₀ θ.ord
  · intro K hK N j hN wf
    obtain ⟨e, -, -, -, -, k⟩ := short_to_measure κ δ δ' V V' θ h3 h' l' r hθ hδ h l K hK N j hN wf
    exact ⟨e, k⟩
  exact P κ δ V θ V' r hθ hδ h l L' (fun V₀ q => h3 ⟨V₀, q⟩) (fun κ₀ q V₀ k => h1 ⟨κ₀, q, V₀, k⟩) h2

/-- **Another measure on the same κ**: if some W is long on κ < θ, every short level on κ moves to the long measure on θ. W need not agree with V anywhere. -/
theorem short_other (κ δ : Ordinal.{u}) (V W : Set ZFSet.{u}) (θ : Cardinal.{u}) (V' : Set ZFSet.{u}) (r : θ.IsRegular) (hθ : ℵ₀ < θ) (κθ : κ < θ.ord) (hδ : Order.IsSuccLimit δ) (h : NormalFor V κ δ) (δθ : δ < θ.ord)
    (hW : Long W κ) (h' : Long V' θ.ord) : Moves κ δ V θ V' := by
  obtain ⟨δ₀, n0, l0⟩ := hW
  obtain ⟨δ', n', l'⟩ := h'
  intro K hK N j hN wf
  obtain ⟨e, -, -, -, k⟩ := short_below κ δ V θ r hθ ⟨κ, δ₀, W, κθ, n0, l0⟩ hδ h δθ K hK N j hN wf
  exact ⟨e, k V' δ' n' l'⟩

end LogicUnity.CrossRepo.PlainMeas

#print axioms LogicUnity.CrossRepo.PlainMeas.clubs_in
#print axioms LogicUnity.CrossRepo.PlainMeas.short_below
#print axioms LogicUnity.CrossRepo.PlainMeas.all_iff_rest
#print axioms LogicUnity.CrossRepo.PlainMeas.short_other
