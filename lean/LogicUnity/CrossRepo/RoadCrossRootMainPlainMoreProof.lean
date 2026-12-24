import LogicUnity.CrossRepo.RoadCrossRootMainPlainMoreBase

/-!
# The statements of `RoadCrossRootMainPlainMore` are theorems

`normal_up`, `one_measure_plus`, `condensation`, `level_iterates_exist`, `level_iterates_wf`, `ultrapower_level`, `ultrapower_theta`, `compare_theta`, `small_level`, `maps_elementary_card`.

Comparison with the earlier statements: `OneMeasurePlus` gives `OneMeasure` and `OneMeasureLevel`, `CompareTheta` gives `Comparison`, `MapsElementaryCard` gives `MapsElementary`.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place place_onto kapL siterS SIter NormalAt Ample ample_card LimC limC_iff ample_iff clubZ ofZ IterOf iter_unique)
open MainCoitPart.Rel (Lev)
open MainCoitPart.Str (Iso)

set_option autoImplicit false

universe u v w

/-! ### One measure for κ -/

theorem omega_le {κ : Ordinal.{u}} (h : ℵ₀ ≤ κ.card) : ω ≤ κ := by
  refine not_lt.mp fun l => ?_
  obtain ⟨n, rfl⟩ := lt_omega0.mp l
  rw [card_nat] at h
  exact absurd h (not_le.mpr natCast_lt_aleph0)

theorem plus_inf {κ : Ordinal.{u}} {V : Set ZFSet.{u}} (h : NormalFor V κ (Order.succ κ.card).ord) : ω ≤ κ :=
  omega_le (kap_inf (by rw [← ord_zero]; exact ord_lt_ord.mpr (Order.bot_lt_succ _)) h)

theorem normal_up : NormalUp.{u} := fun κ V h δ =>
  (normal_iff V κ δ).mpr (MainCoitPart.Stg.normal_up (plus_inf h) ((normal_iff _ _ _).mp h) δ)

theorem one_measure_plus : OneMeasurePlus.{u} := fun κ V V' h h' d => by
  have := MainCoitPart.Stg.unique_plus (plus_inf h) ((normal_iff _ _ _).mp h) ((normal_iff _ _ _).mp h') d
  simpa only [L_eq] using this

/-- Normal for a level is normal for the lower levels. -/
theorem NormalFor.anti {κ δ δ' : Ordinal.{u}} {V : Set ZFSet.{u}} (l : δ' ≤ δ) (h : NormalFor V κ δ) : NormalFor V κ δ' :=
  (normal_iff _ _ _).mpr (MainCoitPart.Stg.NormalAt.anti l ((normal_iff _ _ _).mp h))

/-- The new statement contains the first form of uniqueness. -/
theorem one_measure_of_plus (P : OneMeasurePlus.{u}) : OneMeasure.{u} := fun κ V V' h h' => P κ V V' (h _) (h' _)

/-- Subsets of κ in L_δ[V] are in L_{κ⁺}[V]. -/
theorem sub_plus {κ δ : Ordinal.{u}} {V : Set ZFSet.{u}} (h : NormalFor V κ (Order.succ κ.card).ord) {y : ZFSet.{u}} (hy : y ∈ L V δ) (s : y ⊆ κ.toZFSet) :
    y ∈ L V (Order.succ κ.card).ord := by
  rw [L_eq] at hy ⊢
  exact MainCoitPart.Stg.small_ord h.sub (plus_inf h) le_rfl hy s

theorem L_mono {V : Set ZFSet.{u}} {α β : Ordinal.{u}} (h : α ≤ β) : L V α ⊆ L V β := by
  rw [L_eq, L_eq]; exact MainCoitPart.Rel.lev_mono h

/-- **It contains the form for one level of each**: any δ, δ' ≥ κ⁺ are enough. -/
theorem same_of_plus (P : OneMeasurePlus.{u}) {κ δ δ' : Ordinal.{u}} {V V' : Set ZFSet.{u}} (l : (Order.succ κ.card).ord ≤ δ) (l' : (Order.succ κ.card).ord ≤ δ')
    (h : NormalFor V κ δ) (h' : NormalFor V' κ δ') : Same κ V V' δ δ' := by
  have p := P κ V V' (h.anti l) (h'.anti l')
  refine ⟨fun y s => ⟨fun hy => L_mono l' ?_, fun hy => L_mono l ?_⟩, (p δ).2, fun d _ _ => (p d).1⟩
  · rw [← (p _).1]; exact sub_plus (h.anti l) hy s
  · rw [(p _).1]; exact sub_plus (h'.anti l') hy s

theorem one_measure_level_of_plus (P : OneMeasurePlus.{u}) : OneMeasureLevel.{u} := fun _ _ _ _ _ _ _ l l' h h' =>
  same_of_plus P (ord_le_ord.mpr (Order.succ_le_of_lt (card_chain l))) (ord_le_ord.mpr (Order.succ_le_of_lt (card_chain l'))) h h'

/-! ### Condensation -/

theorem ample_of {δ : Ordinal.{u}} (h : ω ^ δ = δ) : Ample δ := by
  refine (ample_iff (pos_iff_ne_zero.mpr fun e => ?_)).mpr h
  subst e
  simp at h

theorem condensation : Condensation.{u} := by
  intro κ δ V X hδ κδ hV sX hκ wit
  have t : MainCoitPart.Rel.Trans' (L V δ) := by rw [L_eq]; exact MainCoitPart.Rel.lev_transitive δ
  have s1 : MainCoitPart.Stg.Sub1 V (L V δ) X := by
    refine ⟨sX, fun n ψ v hv ⟨y, hy, k⟩ => ?_⟩
    obtain ⟨φ, b, e⟩ := bd_of ψ
    let v' : Fin n → (lev V δ).M := fun i => ⟨v i, sX (hv i)⟩
    have q (z : (lev V δ).M) : Sat (lev V δ) φ (Fin.snoc v' z) ↔ ψ.Sat (MainCoitPart.ZV V) (Fin.snoc v z.1 : Fin (n+1) → ZFSet.{u}) := by
      refine (e (lev V δ) _).trans ((MainCoitPart.Stg.trans_sat t ψ _).trans (iff_of_eq (congrArg _ (funext fun i => ?_))))
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact (congrArg Subtype.val (Fin.snoc_last (α := fun _ => (lev V δ).M) z v')).trans (Fin.snoc_last (α := fun _ => ZFSet.{u}) z.1 v).symm
      · exact (congrArg Subtype.val (Fin.snoc_castSucc (α := fun _ => (lev V δ).M) z v' i)).trans (Fin.snoc_castSucc (α := fun _ => ZFSet.{u}) z.1 v i).symm
    obtain ⟨z, hz, k'⟩ := wit n φ b v' hv ⟨⟨y, hy⟩, (q ⟨y, hy⟩).mpr k⟩
    exact ⟨z.1, hz, (q z).mp k'⟩
  rw [L_eq] at s1
  obtain ⟨d, h1, h2, h3, -, i, -, h4, h5⟩ := MainCoitPart.Stg.condensation s1 hV hκ (ample_of hδ) κδ
  have key : ∀ Y, Y = Lev V d → ∃ i : (on X V).M → (on Y V).M, IsIso i ∧ (∀ x, x.1 ⊆ κ.toZFSet → (i x).1 = x.1) ∧
      ∀ Y ⊆ X, (∀ x ∈ Y, ∀ y ∈ x, y ∈ Y) → ∀ x, x.1 ∈ Y → (i x).1 = x.1 := by
    rintro _ rfl
    exact ⟨i.e, iso_of (S := on X V) (T := on (Lev V d) V) i, h4, fun Y s t => h5 Y t s⟩
  exact ⟨d, h1, h2, h3, key _ (L_eq V d)⟩

/-! ### Iterates of a level at a closed limit -/

theorem limC_of {a δ : Ordinal.{u}} (ha : Order.IsSuccLimit a) (e : δ = ω ^ (ω ^ a)) : LimC δ := limC_iff.mpr ⟨a, ha, e⟩

/-- The data of the library for such a level. -/
theorem dataC {κ a δ : Ordinal.{u}} {V : Set ZFSet.{u}} (ha : Order.IsSuccLimit a) (e : δ = ω ^ (ω ^ a)) (hκ : κ < δ) (h : NormalFor V κ δ) :
    ∃ c : δ.ToType, place c = κ ∧ typeLT δ.ToType = δ ∧ LimC (typeLT δ.ToType) ∧ NormalAt V (place c) (typeLT δ.ToType) := by
  have t : typeLT δ.ToType = δ := type_toType _
  obtain ⟨c, hc⟩ := place_onto (A := δ.ToType) (hκ.trans_eq t.symm)
  exact ⟨c, hc, t, by rw [t]; exact limC_of ha e, by rw [hc, t]; exact (normal_iff V κ _).mp h⟩

theorem kp_eq {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} {κ : Ordinal.{u}} (hc : place c = κ)
    (K : Lev V (typeLT A)) (hK : K.1 = κ.toZFSet) : K = MainCoitPart.Dir.kp V c := Subtype.ext (hK.trans (by rw [← hc]; rfl))

theorem level_iterates_exist : LevelIteratesExist.{u} := by
  intro κ a δ V ha e hκ h
  obtain ⟨c, hc, t, hE, H⟩ := dataC ha e hκ h
  have key : ∀ X, X = Lev V (typeLT δ.ToType) → ∃ K : (on X V).M, K.1 = κ.toZFSet ∧
      ∀ (W : Type u) [LinearOrder W], ∃ N j, IsIterate (S₀ := on X V) K W N j := by
    rintro _ rfl
    exact ⟨MainCoitPart.Dir.kp V c, by rw [← hc]; rfl, fun W _ => ⟨_, _, dsit_iterate hE H W⟩⟩
  exact key (L V δ) (by rw [L_eq, t])

/-- An iterate as an iterate of the library, with the image of κ. -/
theorem toDir {κ δ : Ordinal.{u}} {V : Set ZFSet.{u}} {c : δ.ToType} (hc : place c = κ) (t : typeLT δ.ToType = δ) (hE : LimC (typeLT δ.ToType))
    (H : NormalAt V (place c) (typeLT δ.ToType)) (K : (lev V δ).M) (hK : K.1 = κ.toZFSet) {W : Type u} [LinearOrder W] [WellFoundedLT W] {N : Str.{u+1}} {j : (lev V δ).M → N.M}
    (hN : IsIterate K W N j) : IterOf (S₀ := MainCoitPart.levS δ.ToType V) (MainCoitPart.Dir.kp V c) W (lib N) ∧
      ∃ i : Iso (lib (dsit hE H W)) (lib N), i.e (MainCoitPart.Dir.cst hE H W (MainCoitPart.Dir.kp V c)) = j K := by
  have key : ∀ X, X = Lev V (typeLT δ.ToType) → ∀ K : (on X V).M, K.1 = κ.toZFSet → ∀ j : (on X V).M → N.M, IsIterate (S₀ := on X V) K W N j →
      IterOf (S₀ := MainCoitPart.levS δ.ToType V) (MainCoitPart.Dir.kp V c) W (lib N) ∧
      ∃ i : Iso (lib (dsit hE H W)) (lib N), i.e (MainCoitPart.Dir.cst hE H W (MainCoitPart.Dir.kp V c)) = j K := by
    rintro _ rfl K hK j hN
    obtain rfl := kp_eq hc K hK
    obtain ⟨i, hi⟩ := iterate_dsit hE H W hN
    exact ⟨iterOf_of hN, i, hi _⟩
  exact key (L V δ) (by rw [L_eq, t]) K hK j hN

theorem level_iterates_wf : LevelIteratesWellFounded.{u} := by
  intro κ a δ V ha e h K hK W _ _ N j hN
  obtain ⟨c, hc, t, hE, H⟩ := dataC ha e (kap_of K hK) (all_levels κ V h δ)
  subst hc
  have := (toDir rfl t hE H K hK hN).1
  have q := MainCoitPart.Dir.wf_measure hE h.measure W (N := lib N)
  rw [ofZ_measure h] at q
  exact q this

theorem ultrapower_level : UltrapowerLevel.{u} := by
  intro κ a δ V ha e h K hK W _ _ N j hN wf
  obtain ⟨c, hc, t, hE, H⟩ := dataC ha e (kap_of K hK) h
  obtain ⟨-, i, hi⟩ := toDir hc t hE H K hK hN
  obtain ⟨δ', κ', V', r, h1, h2, h3, -, h4, h5, h6, h7⟩ := MainCoitPart.Dir.iterate_map hE H W (i.wf wf)
  obtain ⟨a', ha', e'⟩ := limC_iff.mp h1
  have key : ∀ Y, Y = Lev V' δ' → ∃ i : N.M → (on Y V').M, IsIso i ∧ (i (j K)).1 = κ'.toZFSet := by
    rintro _ rfl
    let r' : Iso (lib (dsit hE H W)) (lib (on (Lev V' δ') V')) := ⟨r, h5, h6⟩
    refine ⟨(i.symm.trans r').e, iso_of (S := N) (T := on (Lev V' δ') V') _, ?_⟩
    change (r (i.e.symm (j K))).1 = _
    rw [← hi, Equiv.symm_apply_apply]
    exact h7
  exact ⟨κ', a', δ', V', ha', e', t ▸ h2, (normal_iff _ _ _).mpr h4, key _ (L_eq V' δ')⟩

/-- An isomorphism between transitive sets is the identity. -/
theorem iso_id {X Y V V' : Set ZFSet.{u}} (hX : ∀ x ∈ X, ∀ y ∈ x, y ∈ X) (hY : ∀ x ∈ Y, ∀ y ∈ x, y ∈ Y) {i : (on X V).M → (on Y V').M} (h : IsIso i) :
    ∀ x, (i x).1 = x.1 := by
  have key : ∀ (z : ZFSet.{u}) (hz : z ∈ X), (i ⟨z, hz⟩).1 = z := by
    intro z
    induction z using ZFSet.inductionOn with
    | _ z ih =>
      intro hz
      ext y
      constructor
      · intro hy
        obtain ⟨x, hx⟩ := h.bij.2 ⟨y, hY _ (i ⟨z, hz⟩).2 y hy⟩
        have m : x.1 ∈ z := (h.mem x ⟨z, hz⟩).mpr (by rw [hx]; exact hy)
        have := ih x.1 m x.2
        rw [show (⟨x.1, x.2⟩ : (on X V).M) = x from rfl, hx] at this
        rw [show y = x.1 from this]; exact m
      · intro hy
        have := (h.mem ⟨y, hX z hz y hy⟩ ⟨z, hz⟩).mp hy
        rw [← ih y hy (hX z hz y hy)]; exact this
  exact fun x => key x.1 x.2

theorem L_trans (V : Set ZFSet.{u}) (δ : Ordinal.{u}) : ∀ x ∈ L V δ, ∀ y ∈ x, y ∈ L V δ := by
  rw [L_eq]; exact MainCoitPart.Rel.lev_transitive δ

/-- κ is the largest element of a normal measure. -/
theorem kap_top {κ δ : Ordinal.{u}} {V : Set ZFSet.{u}} (hκ : κ < δ) (h : NormalFor V κ δ) : κ.toZFSet ∈ V := by
  have e : cut κ (fun _ => True) = κ.toZFSet := (cut_congr fun ξ l => ⟨fun _ => Ordinal.toZFSet_mem_toZFSet_iff.mpr l, fun _ => trivial⟩).trans (sub_cut fun _ k => k)
  rcases h.ultra (fun _ => True) (by rw [e, kap_mem]; exact hκ) with k | k
  · rwa [e] at k
  · refine absurd (cast (congrArg (· ∈ V) (ZFSet.ext fun z => ?_)) k) h.empty
    exact ⟨fun hz => by obtain ⟨_, _, _, r⟩ := mem_cut.mp hz; exact absurd trivial r, fun hz => absurd hz (ZFSet.notMem_empty z)⟩

theorem ultrapower_theta : UltrapowerTheta.{u} := by
  intro κ a δ V θ ha e h r hθ l K hK N j hN wf
  obtain ⟨c, hc, t, hE, H⟩ := dataC ha e (kap_of K hK) h
  obtain ⟨k, -⟩ := toDir hc t hE H K hK hN
  have hA : #δ.ToType < θ := by rw [mk_toType]; exact lt_ord.mp l
  obtain ⟨δ', h1, h2, h3, h4, ⟨i⟩⟩ := MainCoitPart.Dir.ultrapower_theta hE H r hθ hA k wf
  obtain ⟨a', ha', e'⟩ := limC_iff.mp h1
  rw [← clubSets_eq θ hθ.le] at h4 i
  have h4 := (normal_iff _ _ _).mpr h4
  obtain ⟨κ₁, a₁, δ₁, V₁, -, -, -, n₁, i₁, hi₁, e₁⟩ := ultrapower_level κ a δ V ha e h K hK _ N j hN wf
  have key : ∀ Y, Y = Lev (clubSets θ) δ' → ∃ i : N.M → (on Y (clubSets θ)).M, IsIso i := by
    rintro _ rfl
    exact ⟨i.e, iso_of (S := N) (T := on (Lev (clubSets θ) δ') (clubSets θ)) i⟩
  obtain ⟨i, hi⟩ := key _ (L_eq (clubSets θ) δ')
  refine ⟨a', δ', ha', e', t ▸ h2, h4, i, hi, ?_⟩
  -- the two isomorphisms are the same map
  obtain ⟨s, hs⟩ := iso_to hi₁
  have m := (iso_of (S := lev V₁ δ₁) (T := N) s.symm).trans hi
  have id := iso_id (L_trans V₁ δ₁) (L_trans (clubSets θ) δ') m
  have back (x : (lev V₁ δ₁).M) : i₁ (s.symm.e x) = x := (hs _).symm.trans (s.e.apply_symm_apply x)
  have back' (y : N.M) : s.symm.e (i₁ y) = y := by rw [← hs]; exact s.e.symm_apply_apply y
  have same (y : N.M) : (i y).1 = (i₁ y).1 := by have := id (i₁ y); rwa [back'] at this
  rw [same, e₁]
  -- κ₁ is the largest element of the measure on both sides
  have κδ : κ₁ < δ₁ := (kap_mem V₁ κ₁ δ₁).mp (e₁ ▸ (i₁ (j K)).2)
  have big (y : N.M) : (i₁ y).1 ∈ V₁ ↔ (i y).1 ∈ clubSets θ := (hi₁.pred y).symm.trans (hi.pred y)
  have p1 : κ₁.toZFSet ⊆ θ.ord.toZFSet := by
    have := (big (j K)).mp (by rw [e₁]; exact kap_top κδ n₁)
    rw [same, e₁] at this
    exact this.1
  obtain ⟨y, hy⟩ := hi.bij.2 ⟨θ.ord.toZFSet, (kap_mem _ _ _).mpr h3⟩
  have p2 : θ.ord.toZFSet ⊆ κ₁.toZFSet := by
    have := (big y).mpr (by rw [hy]; exact kap_top h3 h4)
    rw [← same, hy] at this
    exact n₁.sub _ this
  exact ZFSet.ext fun z => ⟨fun q => p1 q, fun q => p2 q⟩

theorem compare_theta : CompareTheta.{u} := by
  intro κ κ' a a' δ δ' V V' θ ha ha' e e' r hθ l l' h h' K K' hK hK' N N' j j' hN hN' wf wf'
  obtain ⟨c, hc, t, hE, H⟩ := dataC ha e (kap_of K hK) h
  obtain ⟨c', hc', t', hE', H'⟩ := dataC ha' e' (kap_of K' hK') h'
  have := MainCoitPart.Dir.compare_theta hE H r hθ hE' H' (by rw [mk_toType]; exact lt_ord.mp l) (by rw [mk_toType]; exact lt_ord.mp l')
    (toDir hc t hE H K hK hN).1 (toDir hc' t' hE' H' K' hK' hN').1 wf wf'
  exact this.imp (fun ⟨i, k⟩ => ⟨i, fun x y e => k.inj e, k.mem, k.big, k.initial⟩) fun ⟨i, k⟩ => ⟨i, fun x y e => k.inj e, k.mem, k.big, k.initial⟩

/-- An ordinal δ > 0 with ω^δ = δ has the form ω^(ω^a), a limit: a = δ. -/
theorem eps_form {δ : Ordinal.{u}} (h : ω ^ δ = δ) : Order.IsSuccLimit δ ∧ δ = ω ^ (ω ^ δ) := by
  have p : 0 < δ := pos_iff_ne_zero.mpr fun e => by subst e; simp at h
  exact ⟨((ample_of h).closed p).isLimit, by rw [h, h]⟩

theorem card_eps {ν : Cardinal.{u}} (h : ℵ₀ < ν) : ω ^ ν.ord = ν.ord :=
  (ample_iff (by rw [← ord_zero]; exact ord_lt_ord.mpr (aleph0_pos.trans h))).mp (ample_card h)

/-- The new comparison contains the one for uncountable cardinals. -/
theorem comparison_of_theta (P : CompareTheta.{u}) : Comparison.{u} := fun κ κ' V V' ν ν' θ hν hν' r l l' h h' =>
  P κ κ' ν.ord ν'.ord ν.ord ν'.ord V V' θ (eps_form (card_eps hν)).1 (eps_form (card_eps hν')).1 (eps_form (card_eps hν)).2 (eps_form (card_eps hν')).2 r (hν.trans l)
    (ord_lt_ord.mpr l) (ord_lt_ord.mpr l') h h'

/-! ### A countable level -/

theorem small_level : SmallLevel.{u} := by
  rintro ⟨κ₀, V₀, h₀⟩
  have t₀ : typeLT (Order.succ κ₀).ToType = Order.succ κ₀ := type_toType _
  obtain ⟨c₀, hc₀⟩ := place_onto (A := (Order.succ κ₀).ToType) ((Order.lt_succ κ₀).trans_eq t₀.symm)
  obtain ⟨V, κ, d, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := MainCoitPart.small_level_exists (NormalAll.measure (c := c₀) (V := V₀) (by rw [hc₀]; exact h₀))
  have hd : ω ^ d = d := (ample_iff (pos_of_gt h1)).mp h4
  have h5' := (normal_iff V κ d).mpr h5
  refine ⟨κ, d, V, h1, h2, hd, by rw [L_eq]; exact h3, h5', by rw [L_eq]; exact h6, fun K hK W _ _ N j hN => ?_, fun x => ?_, h10, fun V' q => ?_⟩
  · have t : typeLT d.ToType = d := type_toType _
    obtain ⟨c, hc⟩ := place_onto (A := d.ToType) (h1.trans_eq t.symm)
    have hE : Ample (typeLT d.ToType) := by rw [t]; exact h4
    have H : NormalAt V (place c) (typeLT d.ToType) := by rw [hc, t]; exact h5
    have key : ∀ X, X = Lev V (typeLT d.ToType) → ∀ K : (on X V).M, K.1 = κ.toZFSet → ∀ j : (on X V).M → N.M, IsIterate (S₀ := on X V) K W N j → WellFounded N.E := by
      rintro _ rfl K hK j hN
      obtain rfl := kapL_eq hE hc K hK
      obtain ⟨i, -⟩ := iterate_siter hE H W hN
      exact MainCoitPart.Str.Iso.wf i.symm (h8 d.ToType c hE H t hc W)
    exact key (L V d) (by rw [L_eq, t]) K hK j hN
  · have key : ∀ X, X = Lev V d → ∀ x : (on X V).M, ∃ φ : Fml 1, ∀ z, Sat (on X V) φ (fun _ => z) ↔ z = x := by
      rintro _ rfl x
      obtain ⟨ψ, hψ⟩ := h7 x
      obtain ⟨φ, hφ⟩ := fml_of _ ψ
      refine ⟨φ, fun z => ?_⟩
      rw [show (fun _ : Fin 1 => z) = (Fin.snoc Fin.elim0 z : Fin 1 → (on (Lev V d) V).M) from funext fun i => by
        rw [Fin.fin_one_eq_zero i]; exact (Fin.snoc_last (n := 0) (α := fun _ => (on (Lev V d) V).M) z Fin.elim0).symm]
      exact (hφ (on (Lev V d) V) _).trans (hψ z)
    exact key _ (L_eq V d) x
  · have t : typeLT d.ToType = d := type_toType _
    obtain ⟨c, rfl⟩ := place_onto (A := d.ToType) (h1.trans_eq t.symm)
    exact (h9 d.ToType c rfl).false q.measure

/-- On a countable κ there is never a normal measure for all sets and functions, whatever V is. -/
theorem no_normal_countable {κ : Ordinal.{u}} (h : κ.card ≤ ℵ₀) (V : Set ZFSet.{u}) : ¬ NormalAll V κ := by
  intro q
  have : Countable (Iio κ) := by
    rw [← mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, ← lift_aleph0.{u+1, u}, Cardinal.lift_le]; exact h
  haveI : Nonempty (Iio κ) := ⟨⟨0, omega0_pos.trans q.omega_lt⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Iio κ)
  obtain ⟨ξ, l, k⟩ := q.exists (q.countable (fun n ξ => (f n).1 < ξ) fun n => q.tail _ (f n).2)
  obtain ⟨n, e⟩ := hf ⟨ξ, l⟩
  exact absurd (k n) (by rw [e]; exact lt_irrefl _)

/-- On a countable κ > 0 the final segments of κ already have an empty intersection. So this clause of `SmallLevel` holds for every V that is normal for a level. -/
theorem tails_countable {κ δ : Ordinal.{u}} {V : Set ZFSet.{u}} (h : κ.card ≤ ℵ₀) (p : 0 < κ) (q : NormalFor V κ δ) :
    ∃ G : ℕ → ZFSet.{u}, (∀ n, G n ∈ V) ∧ ∀ z, ∃ n, z ∉ G n := by
  have : Countable (Iio κ) := by
    rw [← mk_le_aleph0_iff, Cardinal.mk_Iio_ordinal, ← lift_aleph0.{u+1, u}, Cardinal.lift_le]; exact h
  haveI : Nonempty (Iio κ) := ⟨⟨0, p⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Iio κ)
  refine ⟨fun n => cut κ fun ξ => (f n).1 < ξ, fun n => q.tail _ (f n).2, fun z => ?_⟩
  by_contra k; push Not at k
  obtain ⟨ξ, l, rfl, -⟩ := mem_cut.mp (k 0)
  obtain ⟨n, e⟩ := hf ⟨ξ, l⟩
  exact absurd (mem_cut'.mp (k n)).2 (by rw [e]; exact lt_irrefl _)

/-! ### Elementary maps -/

theorem maps_elementary_card : MapsElementaryCard.{u} := by
  intro κ V μ hμ ne h K hK W _ _ D hD
  obtain ⟨c, hc, t, hE, H⟩ := data hμ (kap_of K hK) h
  have ne' : (typeLT μ.ord.ToType).cof ≠ (place c).cof := by rw [t, hc]; exact ne
  have key : ∀ X, X = Lev V (typeLT μ.ord.ToType) → ∀ K : (on X V).M, K.1 = κ.toZFSet → ∀ D : System (on X V) W, IsIteration K D →
      ∀ (a b : W) (h : a ≤ b), Elementary (S := D.S a) (T := D.S b) (D.map h) := by
    rintro _ rfl K hK D hD a b l
    obtain rfl := kapL_eq hE hc K hK
    obtain ⟨k, u⟩ := iter_to hD
    obtain ⟨e, e1, -, -⟩ := iter_unique u (MainCoitPart.siter_isIter hE H W)
    have m : Elementary (S := sit hE H (Iio a)) (T := sit hE H (Iio b)) (SIter.map hE H (MainCoitPart.incl_mono l)) := fun n φ x => by
      obtain ⟨ψ, hψ⟩ := fml_to φ
      exact (hψ (sit hE H (Iio b)) _).trans ((MainCoitPart.card_map hE H hμ t ne' (MainCoitPart.incl_mono l) ψ x).trans (hψ (sit hE H (Iio a)) x).symm)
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

/-- The new statement contains the one for regular cardinals. -/
theorem maps_elementary_of_card (P : MapsElementaryCard.{u}) : MapsElementary.{u} := fun κ V μ r hμ h K hK =>
  P κ V μ hμ (fun e => absurd ((r.cof_ord.symm.trans e).trans_le (cof_le_card κ)) (not_le.mpr (lt_ord.mp (kap_of K hK)))) h K hK

end LogicUnity.CrossRepo.PlainMeas
