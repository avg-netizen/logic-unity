import LogicUnity.CrossRepo.RoadCrossRootMainPlainMeasBase

/-!
# The statements of `RoadCrossRootMainPlainMeas` are theorems

`all_levels`, `one_measure`, `one_measure_level`, `iterates_exist`, `iterates_unique` (in `…PlainMeasBase`), `iterates_wf`, `maps_elementary`, `comparison`, `two_ordinals`.
Also: `L_zero`, `L_succ`, `L_limit`, the usual recursion for the levels, and `kap_mem`: κ is an element of L_δ[V] iff κ < δ.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart.Stg (card_place)
open MainCoitPart (place place_onto levS kapL siterS SIter siterD IsIter IterData iter_unique NormalAt Ample ample_card)
open MainCoitPart.Rel (Lev F Tr)
open MainCoitPart.Str (Iso IsUlt)

set_option autoImplicit false

universe u v w

/-! ### The levels -/

theorem L_zero (V : Set ZFSet.{u}) : L V 0 = ∅ := by rw [L_eq]; exact MainCoitPart.Rel.lev_zero
theorem L_succ (V : Set ZFSet.{u}) (α : Ordinal.{u}) : L V (Order.succ α) = Def V (L V α) := by rw [L_eq, L_eq, def_eq]; exact MainCoitPart.Rel.lev_succ α
theorem L_limit (V : Set ZFSet.{u}) {α : Ordinal.{u}} (h : Order.IsSuccLimit α) : L V α = ⋃ β ∈ Iio α, L V β := by
  simp only [L_eq]; exact MainCoitPart.Rel.lev_limit h
theorem kap_mem (V : Set ZFSet.{u}) (κ δ : Ordinal.{u}) : κ.toZFSet ∈ L V δ ↔ κ < δ := by rw [L_eq]; exact MainCoitPart.Rel.ord_mem _ _

/-! ### One ordinal κ -/

theorem all_levels : AllLevels.{u} := fun κ V h _ =>
  ⟨h.sub, h.empty, fun R T _ _ k k' => by rw [cut_and]; exact h.inter _ k _ k', fun R _ => h.ultra R, h.tail, fun f _ _ k => h.normal f k⟩

theorem one_measure : OneMeasure.{u} := by
  intro κ V V' h h' d
  have := MainCoitPart.Stg.inner_one_measure (fun δ => (normal_iff V κ δ).mp (h δ)) (fun δ => (normal_iff V' κ δ).mp (h' δ)) d
  simpa only [L_eq] using this

/-- The data of the library for a level at an uncountable cardinal: a well-order A of type ν, and the element c with the place κ. -/
theorem data {κ : Ordinal.{u}} {V : Set ZFSet.{u}} {ν : Cardinal.{u}} (hν : ℵ₀ < ν) (hκ : κ < ν.ord) (h : NormalFor V κ ν.ord) :
    ∃ c : ν.ord.ToType, place c = κ ∧ typeLT ν.ord.ToType = ν.ord ∧ Ample (typeLT ν.ord.ToType) ∧ NormalAt V (place c) (typeLT ν.ord.ToType) := by
  have t : typeLT ν.ord.ToType = ν.ord := type_toType _
  obtain ⟨c, hc⟩ := place_onto (A := ν.ord.ToType) (hκ.trans_eq t.symm)
  exact ⟨c, hc, t, by rw [t]; exact ample_card hν, by rw [hc, t]; exact (normal_iff V κ _).mp h⟩

/-- κ is infinite. -/
theorem kap_inf {κ δ : Ordinal.{u}} {V : Set ZFSet.{u}} (hδ : 0 < δ) (h : NormalFor V κ δ) : ℵ₀ ≤ κ.card := by
  have no {R : Ordinal.{u} → Prop} (k : cut κ R ∈ V) : ∃ ξ < κ, R ξ := by
    by_contra q; push Not at q
    refine h.empty (cast (congrArg (· ∈ V) (ZFSet.ext fun z => ?_)) k)
    exact ⟨fun hz => by obtain ⟨ξ, l, -, r⟩ := mem_cut.mp hz; exact absurd r (q ξ l), fun hz => absurd hz (ZFSet.notMem_empty z)⟩
  by_contra q
  have q : κ < ω := by rw [not_le, ← card_omega0] at q; exact lt_of_not_ge fun k => absurd (Ordinal.card_le_card k) (not_le.mpr q)
  obtain ⟨n, rfl⟩ := lt_omega0.mp q
  cases n with
  | zero =>
    have e (R : Ordinal.{u} → Prop) : cut ((0 : ℕ) : Ordinal.{u}) R = (0 : Ordinal.{u}).toZFSet := by
      ext z
      rw [mem_cut, Ordinal.toZFSet_zero]
      exact ⟨fun ⟨ξ, l, _⟩ => absurd l (by simp), fun hz => absurd hz (ZFSet.notMem_empty z)⟩
    rcases h.ultra (fun _ => True) (by rw [e, kap_mem]; exact hδ) with k | k <;> obtain ⟨ξ, l, -⟩ := no k <;> exact absurd l (by simp)
  | succ n =>
    obtain ⟨ξ, l, k⟩ := no (h.tail (n : Ordinal.{u}) (by exact_mod_cast n.lt_succ_self))
    rw [Nat.cast_succ] at l
    exact absurd (Order.lt_add_one_iff.mp l) (not_le.mpr k)

theorem card_chain {κ : Ordinal.{u}} {μ : Cardinal.{u}} (l : (2 : Cardinal.{u}) ^ Order.succ ((2 : Cardinal.{u}) ^ κ.card) < μ) : κ.card < μ :=
  (((cantor _).trans (Order.lt_succ _)).trans (cantor _)).trans l

theorem one_measure_level : OneMeasureLevel.{u} := by
  intro κ V V' μ μ' r r' l l' h h'
  have i : ℵ₀ ≤ κ.card := kap_inf (by rw [← ord_zero]; exact ord_lt_ord.mpr r.pos) h
  obtain ⟨c, hc, t, hE, H⟩ := data (i.trans_lt (card_chain l)) (lt_ord.mpr (card_chain l)) h
  obtain ⟨c', hc', t', hE', H'⟩ := data (i.trans_lt (card_chain l')) (lt_ord.mpr (card_chain l')) h'
  have e : #(Iio c) = κ.card := by rw [card_place, hc]
  have := MainCoitPart.Stg.inner_unique hE H r t hE' H' r' t' (hc.trans hc'.symm) (by rw [e]; exact l) (by rw [e]; exact l')
  rw [same_iff]
  rwa [hc, t, t'] at this

/-! ### Iterates -/

theorem kapL_eq {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Ample (typeLT A)) {κ : Ordinal.{u}} (hc : place c = κ)
    (K : Lev V (typeLT A)) (hK : K.1 = κ.toZFSet) : K = kapL c V hE := Subtype.ext (hK.trans (by rw [← hc]; rfl))

theorem iterates_exist : IteratesExist.{u} := by
  intro κ V ν hν hκ h
  obtain ⟨c, hc, t, hE, H⟩ := data hν hκ h
  have key : ∀ X, X = Lev V (typeLT ν.ord.ToType) → ∃ K : (on X V).M, K.1 = κ.toZFSet ∧
      ∀ (W : Type u) [LinearOrder W], ∃ N j, IsIterate (S₀ := on X V) K W N j := by
    rintro _ rfl
    exact ⟨kapL c V hE, by rw [← hc]; rfl, fun W _ => ⟨_, _, sit_iterate hE H W⟩⟩
  exact key (L V ν.ord) (by rw [L_eq, t])

theorem kap_of {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (K : (lev V δ).M) (hK : K.1 = κ.toZFSet) : κ < δ :=
  (kap_mem V κ δ).mp (hK ▸ K.2)

theorem iterates_wf : IteratesWellFounded.{u} := by
  intro κ V μ ν r le hν h K hK W _ _ N j hN
  have hκ := kap_of K hK
  have ho : ν.ord ≤ μ.ord := ord_le_ord.mpr le
  have h1 : NormalFor V κ ν.ord := (normal_iff _ _ _).mpr (MainCoitPart.Stg.NormalAt.anti ho ((normal_iff _ _ _).mp h))
  obtain ⟨c, hc, t, hE, H⟩ := data hν hκ h1
  have key : ∀ X, X = Lev V (typeLT ν.ord.ToType) → ∀ K : (on X V).M, K.1 = κ.toZFSet → ∀ j : (on X V).M → N.M, IsIterate (S₀ := on X V) K W N j → WellFounded N.E := by
    rintro _ rfl K hK j hN
    obtain rfl := kapL_eq hE hc K hK
    obtain ⟨i, -⟩ := iterate_siter hE H W hN
    exact MainCoitPart.Str.Iso.wf i.symm (MainCoitPart.Stg.wf_level hE H r (by rw [t]; exact ho) (by rw [hc]; exact (normal_iff _ _ _).mp h) W)
  exact key (L V ν.ord) (by rw [L_eq, t]) K hK j hN

theorem maps_elementary : MapsElementary.{u} := by
  intro κ V μ r hμ h K hK W _ _ D hD
  obtain ⟨c, hc, t, hE, H⟩ := data hμ (kap_of K hK) h
  have key : ∀ X, X = Lev V (typeLT μ.ord.ToType) → ∀ K : (on X V).M, K.1 = κ.toZFSet → ∀ D : System (on X V) W, IsIteration K D →
      ∀ (a b : W) (h : a ≤ b), Elementary (S := D.S a) (T := D.S b) (D.map h) := by
    rintro _ rfl K hK D hD a b l
    obtain rfl := kapL_eq hE hc K hK
    obtain ⟨k, u⟩ := iter_to hD
    obtain ⟨e, e1, -, -⟩ := iter_unique u (MainCoitPart.siter_isIter hE H W)
    have m : Elementary (S := sit hE H (Iio a)) (T := sit hE H (Iio b)) (SIter.map hE H (MainCoitPart.incl_mono l)) := fun n φ x => by
      obtain ⟨ψ, hψ⟩ := fml_to φ
      exact (hψ (sit hE H (Iio b)) _).trans ((MainCoitPart.regular_map hE H r hμ t (MainCoitPart.incl_mono l) ψ x).trans (hψ (sit hE H (Iio a)) x).symm)
    have m1 : IsIso (S := D.S a) (T := sit hE H (Iio a)) (e a).e := iso_of (S := D.S a) (T := sit hE H (Iio a)) (e a)
    have m2 : IsIso (S := sit hE H (Iio b)) (T := D.S b) (e b).symm.e := iso_of (S := sit hE H (Iio b)) (T := D.S b) (e b).symm
    have q : D.map l = fun x => (e b).symm.e (SIter.map hE H (MainCoitPart.incl_mono l) ((e a).e x)) := funext fun x => by
      change _ = (e b).e.symm _
      rw [Equiv.eq_symm_apply]
      exact e1 a b l x
    rw [q]
    exact m2.elementary.comp (m.comp m1.elementary)
  have maps := key (L V μ.ord) (by rw [L_eq, t]) K hK D hD
  refine ⟨fun a => ?_, maps⟩
  let a₀ : W := (wellFounded_lt (α := W)).min univ ⟨a, trivial⟩
  have lo (x : W) : a₀ ≤ x := not_lt.mp (wellFounded_lt.not_lt_min univ (mem_univ x))
  have : D.start a = fun x => D.map (lo a) (D.start a₀ x) := funext fun x => (hD.map_start (lo a) x).symm
  rw [this]
  exact (maps _ _ (lo a)).comp (hD.zero a₀ fun x _ => lo x).elementary

theorem comparison : Comparison.{u} := by
  intro κ κ' V V' ν ν' θ hν hν' r l l' h h' K K' hK hK' N N' j j' hN hN' wf wf'
  have go {κ : Ordinal.{u}} {V : Set ZFSet.{u}} {ν : Cardinal.{u}} {c : ν.ord.ToType} (hc : place c = κ) (t : typeLT ν.ord.ToType = ν.ord) (hE : Ample (typeLT ν.ord.ToType))
      (H : NormalAt V (place c) (typeLT ν.ord.ToType)) (K : (lev V ν.ord).M) (hK : K.1 = κ.toZFSet) {N : Str.{u+1}} {j : (lev V ν.ord).M → N.M}
      (hN : IsIterate K θ.ord.ToType N j) : MainCoitPart.IterOf (kapL c V hE) θ.ord.ToType (lib N) := by
    have key : ∀ X, X = Lev V (typeLT ν.ord.ToType) → ∀ K : (on X V).M, K.1 = κ.toZFSet → ∀ j : (on X V).M → N.M, IsIterate (S₀ := on X V) K θ.ord.ToType N j →
        MainCoitPart.IterOf (kapL c V hE) θ.ord.ToType (lib N) := by
      rintro _ rfl K hK j hN
      obtain rfl := kapL_eq hE hc K hK
      obtain ⟨i, -⟩ := iterate_siter hE H _ hN
      exact (MainCoitPart.siter_iterOf hE H _).iso i
    exact key (L V ν.ord) (by rw [L_eq, t]) K hK j hN
  obtain ⟨c, hc, t, hE, H⟩ := data hν (kap_of K hK) h
  obtain ⟨c', hc', t', hE', H'⟩ := data hν' (kap_of K' hK') h'
  have := MainCoitPart.iterated_compare hE H hE' H' r (hν.trans l) (by rw [mk_ord_toType]; exact l) (by rw [mk_ord_toType]; exact l')
    (go hc t hE H K hK hN) (go hc' t' hE' H' K' hK' hN') wf wf'
  exact this.imp (fun ⟨i, k⟩ => ⟨i, fun x y e => k.inj e, k.mem, k.big, k.initial⟩) fun ⟨i, k⟩ => ⟨i, fun x y e => k.inj e, k.mem, k.big, k.initial⟩

theorem two_ordinals : TwoOrdinals.{u} := by
  intro κ κ' V V' μ μ' θ kk eθ r r' l l' h h' K hK
  have i : ℵ₀ ≤ κ'.card := kap_inf (by rw [← ord_zero]; exact ord_lt_ord.mpr r'.pos) h'
  have kθ : κ'.card < θ := by rw [eθ]; exact (cantor _).trans (Order.lt_succ _)
  have hμ : ℵ₀ < μ := ((i.trans_lt kθ).trans (cantor _)).trans l
  have hμ' : κ'.card < μ' := (kθ.trans (cantor _)).trans l'
  obtain ⟨c, hc, t, hE, H⟩ := data hμ (kap_of K hK) h
  obtain ⟨c', hc', t', hE', H'⟩ := data (i.trans_lt hμ') (lt_ord.mpr hμ') h'
  obtain ⟨w, a, ha, s⟩ := MainCoitPart.Stg.level_two_kappas hE H r t.le (by rw [hc]; exact (normal_iff _ _ _).mp h) hE' H' r' t'.le (by rw [hc']; exact (normal_iff _ _ _).mp h') (θ := θ)
    (by rw [card_place, hc']; exact eθ) (by rw [hc, hc']; exact kk) (by rw [t]; exact ord_le_ord.mpr (Order.succ_le_of_lt l))
    (by rw [t']; exact ord_le_ord.mpr (Order.succ_le_of_lt l'))
  have := w
  let α : Ordinal.{u} := place a
  let f : α.ToType ≃o Iio a := (Ordinal.ToType.mk (o := α)).symm.trans (MainCoitPart.belowIso a).symm
  obtain ⟨g, hg⟩ := MainCoitPart.iso_of_surj hE H f.strictMono f.surjective
  let V₁ := MainCoitPart.Stg.vv hE H a
  let δ₁ := MainCoitPart.Stg.dl hE H a
  have key : ∀ X, X = Lev V (typeLT μ.ord.ToType) → ∀ Y, Y = Lev V₁ δ₁ → ∀ K : (on X V).M, K.1 = κ.toZFSet →
      ∃ j : (on X V).M → (on Y V₁).M, IsIterate (S₀ := on X V) K α.ToType (on Y V₁) j ∧ (j K).1 = κ'.toZFSet := by
    rintro _ rfl _ rfl K hK
    obtain rfl := kapL_eq hE hc K hK
    have m1 := iso_of (S := sit hE H α.ToType) (T := sit hE H (Iio a)) g
    have m2 := iso_of (S := sit hE H (Iio a)) (T := on (Lev V₁ δ₁) V₁) (MainCoitPart.Stg.col hE H (Iio a))
    refine ⟨_, ((sit_iterate hE H α.ToType).iso m1).iso m2, ?_⟩
    have e : g.e (SIter.cst hE H α.ToType (kapL c V hE)) = SIter.kap hE H (Iio a) := hg _
    change ((MainCoitPart.Stg.col hE H (Iio a)).e (g.e (SIter.cst hE H α.ToType (kapL c V hE)))).1 = _
    rw [e, MainCoitPart.Stg.col_kap, ← hc', ← ha]
    rfl
  obtain ⟨j, h1, h2⟩ := key (L V μ.ord) (by rw [L_eq, t]) (L V₁ δ₁) (L_eq _ _) K hK
  refine ⟨α, (Ordinal.typein_lt_type (α := θ.ord.ToType) (· < ·) a).trans_eq (type_toType _), V₁, δ₁, j, h1, h2, (normal_iff _ _ _).mpr ?_, ?_⟩
  · rw [← hc', ← ha]; exact MainCoitPart.Stg.norI hE H (Iio a)
  rw [same_iff]
  rwa [hc', t'] at s

end LogicUnity.CrossRepo.PlainMeas
