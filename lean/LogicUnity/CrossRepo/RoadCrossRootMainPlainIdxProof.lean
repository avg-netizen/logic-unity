import LogicUnity.CrossRepo.RoadCrossRootMainPlainIdxLevel
import LogicUnity.CrossRepo.RoadCrossRootMainPlainIdxLimit

/-!
# The statements of `RoadCrossRootMainPlainIdx` for levels are theorems

`index_sigma`, `start_sigma`, `index_all`, `not_all`, `rational_shift`, `critical_point`, `wf_countable`, `wf_omega_one`, `exist_large`. (For every structure S₀: `index_maps`, `index_compose`, `index_aut`, `system_maps`,
`not_in_range` in `RoadCrossRootMainPlainIdxMap`, `exist_finite` in `RoadCrossRootMainPlainIdxLimit`.) Each iterate is isomorphic to the one of the library, with the maps and the points; the
theorems on the library's iterates pass over.
-/

namespace LogicUnity.CrossRepo.PlainMeas
open Set Ordinal Cardinal
open MainCoitPart (place place_onto NormalAt LimC Ample)
open MainCoitPart.Rel (Lev)
open MainCoitPart.Dir (kp cst pt)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- A statement about L_δ[V] and κ follows from the one for the library's level. -/
theorem level_ind {κ δ : Ordinal.{u}} {V : Set ZFSet.{u}} (h : NormalFor V κ δ) (K : (lev V δ).M) (hK : K.1 = κ.toZFSet) {P : ∀ S : Str.{u+1}, S.M → Prop}
    (step : ∀ (A : Type u) [LinearOrder A] [WellFoundedLT A] (c : A), typeLT A = δ → place c = κ → NormalAt V (place c) (typeLT A) → P (levA A V) (kp V c)) : P (lev V δ) K := by
  have t : typeLT δ.ToType = δ := type_toType _
  obtain ⟨c, hc⟩ := place_onto (A := δ.ToType) ((kap_of K hK).trans_eq t.symm)
  have key : ∀ X, X = Lev V (typeLT δ.ToType) → ∀ K : (on X V).M, K.1 = κ.toZFSet → P (on X V) K := by
    rintro _ rfl K hK
    obtain rfl := kp_eq hc K hK
    exact step δ.ToType c t hc (by rw [hc, t]; exact (normal_iff V κ _).mp h)
  exact key (L V δ) (by rw [L_eq, t]) K hK

/-! ### From the library's iterates to all iterates -/

section Transfer
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : LimC (typeLT A)) (H : NormalAt V (place c) (typeLT A))
  {W W' : Type u} [LinearOrder W] [LinearOrder W'] {σ : W → W'} {N N' : Str.{u+1}} {j : Lev V (typeLT A) → N.M} {k : W → N.M} {j' : Lev V (typeLT A) → N'.M} {k' : W' → N'.M}

include hE H in
theorem from_lib (h : IsIterateAt (S₀ := levA A V) (kp V c) W N j k) :
    ∃ r : (dsit hE H W).M → N.M, IsIso (S := dsit hE H W) (T := N) r ∧ (∀ x, r (cst hE H W x) = j x) ∧ ∀ a, r (pt hE H a) = k a := by
  obtain ⟨r, r1, r2, r3, -⟩ := (dsit_at hE H W).exists_iso h
  exact ⟨r, r1, r2, r3⟩

theorem IsIso.sat {S T : Str.{v}} {r : S.M → T.M} (hr : IsIso r) {n : ℕ} (φ : Fml n) (x : Fin n → S.M) : Sat T φ (fun l => r (x l)) ↔ Sat S φ x := hr.elementary n φ x

include hE H in
/-- The index map in terms of the library's map. -/
theorem from_map (hσ : StrictMono σ) (h : IsIterateAt (S₀ := levA A V) (kp V c) W N j k) (h' : IsIterateAt (S₀ := levA A V) (kp V c) W' N' j' k') {i : N.M → N'.M}
    (hi : IsIndexMap (S₀ := levA A V) (kp V c) j k j' k' σ i) : ∃ (r : (dsit hE H W).M → N.M) (r' : (dsit hE H W').M → N'.M), IsIso (S := dsit hE H W) (T := N) r ∧
      IsIso (S := dsit hE H W') (T := N') r' ∧ (∀ x, r (cst hE H W x) = j x) ∧ (∀ x, r' (cst hE H W' x) = j' x) ∧ ∀ x, i (r x) = r' (MainCoitPart.Dir.map hE H hσ x) := by
  obtain ⟨r, r1, r2, r3⟩ := from_lib hE H h
  obtain ⟨r', r1', r2', r3'⟩ := from_lib hE H h'
  refine ⟨r, r', r1, r1', r2, r2', fun x => ?_⟩
  exact (IsIndexMap.square (dsit_at hE H W) h' (map_index hE H hσ) hi (index_of_iso r1 r2 r3) (index_of_iso r1' r2' r3') x).symm
end Transfer

theorem snoc_comp {α β : Type*} (r : α → β) {n : ℕ} (x : Fin n → α) (y : α) : (fun l => r ((Fin.snoc x y : Fin (n+1) → α) l)) = (Fin.snoc (fun l => r (x l)) (r y) : Fin (n+1) → β) :=
  funext fun l => by
    refine Fin.lastCases ?_ (fun l => ?_) l
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]

/-! ### Formulas -/

theorem index_sigma : IndexSigma.{u} := by
  intro κ a δ V ha e h K hK
  refine level_ind h K hK (P := fun S₀ K => ∀ (W W' : Type u) [LinearOrder W] [LinearOrder W'] (σ : W → W') (N N' : Str.{u+1}) (j : S₀.M → N.M) (k : W → N.M)
    (j' : S₀.M → N'.M) (k' : W' → N'.M), StrictMono σ → IsIterateAt K W N j k → IsIterateAt K W' N' j' k' → (∀ y, ∃ B, N'.E y (j' B)) ∧
      ∀ i, IsIndexMap K j k j' k' σ i → (∀ (n : ℕ) (φ : Fml n), Bounded φ → ∀ x : Fin n → N.M, Sat N' φ (fun l => i (x l)) ↔ Sat N φ x) ∧
      ∀ (n : ℕ) (φ : Fml (n+1)), Bounded φ → ∀ x : Fin n → N.M, (∃ y, Sat N' φ (Fin.snoc (fun l => i (x l)) y)) ↔ ∃ y, Sat N φ (Fin.snoc x y)) ?_
  intro A _ _ c t hc H W W' _ _ σ N N' j k j' k' hσ g g'
  have hE : LimC (typeLT A) := by rw [t]; exact limC_of ha e
  constructor
  · intro y
    obtain ⟨r, r1, r2, -⟩ := from_lib hE H g'
    obtain ⟨y, rfl⟩ := r1.bij.2 y
    obtain ⟨B, hB⟩ := cofinal hE H y
    exact ⟨B, by rw [← r2]; exact (r1.mem _ _).mp hB⟩
  · intro i hi
    obtain ⟨r, r', r1, r1', -, -, ri⟩ := from_map hE H hσ g g' hi
    constructor
    · intro n φ hφ x
      choose x₀ hx using fun l => r1.bij.2 (x l)
      obtain rfl : (fun l => r (x₀ l)) = x := funext hx
      simp only [ri]
      exact (r1'.sat φ _).trans ((map_bounded hE H hσ hφ x₀).trans (r1.sat φ x₀).symm)
    · intro n φ hφ x
      choose x₀ hx using fun l => r1.bij.2 (x l)
      obtain rfl : (fun l => r (x₀ l)) = x := funext hx
      simp only [ri]
      rw [r1'.bij.2.exists, r1.bij.2.exists]
      simp only [← snoc_comp]
      refine (exists_congr fun y => r1'.sat φ _).trans ((map_sigma_one hE H hσ hφ x₀).trans (exists_congr fun y => (r1.sat φ _).symm))

theorem start_sigma : StartSigma.{u} := by
  intro κ a δ V ha e h K hK W _ N j k g
  have g₀ := self_empty.{u+1, u, u} g
  have r := (index_sigma κ a δ V ha e h K hK PEmpty.{u+1} W PEmpty.elim (lev V δ) N (fun x => x) PEmpty.elim j k (fun x => x.elim) g₀ g).2 j fun n f b y _ hy => ?_
  · exact r
  · cases n with
    | zero => exact congrArg j hy
    | succ n => exact (b 0).elim

theorem index_all : IndexAll.{u} := by
  intro κ V ν hν ne h K hK
  refine level_ind h K hK (P := fun S₀ K => ∀ (W W' : Type u) [LinearOrder W] [LinearOrder W'] (σ : W → W') (N N' : Str.{u+1}) (j : S₀.M → N.M) (k : W → N.M)
    (j' : S₀.M → N'.M) (k' : W' → N'.M), StrictMono σ → IsIterateAt K W N j k → IsIterateAt K W' N' j' k' →
      Elementary (T := N) j ∧ ∀ i, IsIndexMap K j k j' k' σ i → Elementary (S := N) (T := N') i) ?_
  intro A _ _ c t hc H W W' _ _ σ N N' j k j' k' hσ g g'
  have hE : Ample (typeLT A) := by rw [t]; exact MainCoitPart.ample_card hν
  have hL : LimC (typeLT A) := by rw [t]; exact limC_of (eps_form (card_eps hν)).1 (eps_form (card_eps hν)).2
  have ne' : (typeLT A).cof ≠ (place c).cof := by rw [t, hc]; exact ne
  constructor
  · obtain ⟨r, r1, r2, -⟩ := from_lib hL H g
    intro n φ x
    simp only [← r2]
    exact (r1.sat φ _).trans (cst_all hE hL H W hν t ne' n φ x)
  · intro i hi n φ x
    obtain ⟨r, r', r1, r1', -, -, ri⟩ := from_map hL H hσ g g' hi
    choose x₀ hx using fun l => r1.bij.2 (x l)
    obtain rfl : (fun l => r (x₀ l)) = x := funext hx
    simp only [ri]
    exact (r1'.sat φ _).trans ((map_all hE hL H hσ hν t ne' n φ x₀).trans (r1.sat φ x₀).symm)

theorem not_all : NotAll.{u} := by
  intro κ pos
  have am := MainCoitPart.Cert.supC_ample κ
  have lt : κ < MainCoitPart.Cert.supC κ := MainCoitPart.Cert.lt_supC_self pos
  have ep : ω ^ MainCoitPart.Cert.supC κ = MainCoitPart.Cert.supC κ := (MainCoitPart.ample_iff (pos.trans lt)).mp am
  refine ⟨_, lt, ep, fun V h K hK => ?_⟩
  refine level_ind h K hK (P := fun S₀ K => ∀ (W : Type u) [LinearOrder W] [Nonempty W] (N : Str.{u+1}) (j : S₀.M → N.M) (k : W → N.M), IsIterateAt K W N j k →
    ∃ φ : Fml 1, Sat S₀ φ (fun _ => K) ∧ ¬ Sat N φ fun _ => j K) ?_
  intro A _ _ c t hc H W _ _ N j k g
  have hE : Ample (typeLT A) := by rw [t]; exact am
  have hL : LimC (typeLT A) := by rw [t]; exact limC_of (eps_form ep).1 (eps_form ep).2
  obtain ⟨r, r1, r2, -⟩ := from_lib hL H g
  obtain ⟨φ, h1, h2⟩ := not_all_dsit hE hL H W (by rw [t, hc])
  refine ⟨φ, h1, fun q => h2 ?_⟩
  rw [← r2] at q
  exact (r1.sat φ fun _ => cst hL H W (kp V c)).mp q

/-! ### The points -/

/-- No subset of κ with at most one element is large. -/
theorem no_small {V : Set ZFSet.{u}} {κ δ : Ordinal.{u}} (h : NormalFor V κ δ) (K : (lev V δ).M) (hK : K.1 = κ.toZFSet) (R : (lev V δ).M → Prop)
    (one : ∀ x y, R x → R y → x = y) : ¬ (lev V δ).Large K R := fun l => by
  by_cases q : ∃ x, R x
  · obtain ⟨x, hx⟩ := q
    exact not_one h K hK x (Str.Large.congr (fun t _ => ⟨fun ht => one t x ht hx, fun e => e ▸ hx⟩) l)
  · push Not at q
    refine not_one h K hK K (Str.Large.congr (fun t ht => ⟨fun k => absurd k (q t), fun e => ?_⟩) l)
    subst e
    exact absurd ht (ZFSet.mem_irrefl _)

theorem iterate_of {κ a δ : Ordinal.{u}} {V : Set ZFSet.{u}} (ha : Order.IsSuccLimit a) (e : δ = ω ^ (ω ^ a)) (h : NormalFor V κ δ) (K : (lev V δ).M) (hK : K.1 = κ.toZFSet)
    (W : Type u) [LinearOrder W] : ∃ N j k, IsIterateAt K W N j k := by
  obtain ⟨K', hK', q⟩ := iterates_exist_all κ a δ V ha e (kap_of K hK) h
  obtain rfl : K = K' := Subtype.ext (hK.trans hK'.symm)
  exact q W

theorem rational_shift : RationalShift.{u} := by
  intro κ a δ V ha e h K hK
  obtain ⟨N, j, k, g⟩ := iterate_of ha e h K hK (ULift.{u} ℚ)
  let up : ℚ ≃o ULift.{u} ℚ := { toEquiv := Equiv.ulift.symm, map_rel_iff' := Iff.rfl }
  have g := g.reindex up
  have inj := (not_in_range _ K ℚ (no_small h K hK)).1 N j _ g
  obtain ⟨i, ⟨i1, i2, i3⟩, -⟩ := index_aut _ K ℚ (OrderIso.addRight (1 : ℚ)) N j _ g
  exact ⟨N, j, _, g, g.reindex (OrderIso.addRight (1 : ℚ)), fun q e => absurd (inj e) (by simp), i, i1, i2, i3⟩

theorem critical_point : CriticalPoint.{u} := by
  intro κ a₀ δ V ha e h K hK W _ D k hD a b l
  have crit : ∀ (W : Type u) [LinearOrder W] (N : Str.{u+1}) (j : (lev V δ).M → N.M) (k : W → N.M), IsIterateAt K W N j k → ∀ a, N.E (k a) (j K) ∧ ∀ y, N.E y (k a) ↔
      N.E y (j K) ∧ ∃ (n : ℕ) (f : (lev V δ).M) (b : Fin n → W), (lev V δ).FunN n f K ∧ (∀ l, b l < a) ∧ N.ValN (j f) (fun l => k (b l)) y := by
    refine level_ind h K hK (P := fun S₀ K => ∀ (W : Type u) [LinearOrder W] (N : Str.{u+1}) (j : S₀.M → N.M) (k : W → N.M), IsIterateAt K W N j k → ∀ a, N.E (k a) (j K) ∧
      ∀ y, N.E y (k a) ↔ N.E y (j K) ∧ ∃ (n : ℕ) (f : S₀.M) (b : Fin n → W), S₀.FunN n f K ∧ (∀ l, b l < a) ∧ N.ValN (j f) (fun l => k (b l)) y) ?_
    intro A _ _ c t hc H W _ N j k g a
    have hE : LimC (typeLT A) := by rw [t]; exact limC_of ha e
    obtain ⟨r, r1, r2, r3⟩ := from_lib hE H g
    refine ⟨by rw [← r2, ← r3]; exact (r1.mem _ _).mp (MainCoitPart.Dir.pt_kap hE H a), fun y => ?_⟩
    obtain ⟨y, rfl⟩ := r1.bij.2 y
    simp only [← r2, ← r3]
    rw [← r1.mem, ← r1.mem]
    refine (crit_dsit hE H a y).trans (and_congr_right fun _ => ?_)
    exact exists_congr fun n => exists_congr fun f => exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ => (r1.valN _ _ _).symm
  have im := system_maps _ K W D k hD a b l.le
  have emb : Embeds (S := D.S a) (T := D.S b) (D.map l.le) := im.embeds (fun _ _ l => l) (hD.at_ a) (hD.at_ b)
  have st (x) : D.map l.le (D.start a x) = D.start b x := im.start x
  have cb := crit (Iio b) _ _ _ (hD.at_ b) ⟨a, l⟩
  refine ⟨emb, fun y => ?_, (not_in_range _ K W (no_small h K hK)).2 D k hD a b l, cb.1⟩
  constructor
  · intro hy
    obtain ⟨h1, n, f, d, hf, lt, hv⟩ := (cb.2 y).mp hy
    obtain ⟨x, hx⟩ := (hD.at_ a).value n f (fun m => ⟨(d m).1, lt m⟩) hf
    have e := (hD.at_ b).one hf (im n f _ x hf hx) hv
    exact ⟨x, (emb.mem _ _).mpr (by rw [e, st]; exact h1), e⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, f, d, hf, hv⟩ := (hD.at_ a).onto x
    exact (cb.2 _).mpr ⟨by rw [← st]; exact (emb.mem _ _).mp hx, n, f, _, hf, fun m => (d m).2, im n f d x hf hv⟩

/-! ### Well-foundedness -/

theorem wf_countable : WfCountable.{u} := by
  intro κ a δ V ha e h K hK W _ N j k g
  constructor
  · exact fun wf A _ N' j' k' g' => wf_down (σ := ((↑) : A → W)) (fun _ _ l => l) g' g wf
  · intro q
    refine wf_of_countable g fun A hA => ?_
    obtain ⟨M, l, p, m⟩ := iterate_of ha e h K hK A
    exact ⟨M, l, p, m, q A hA M l p m⟩

/-- A countable well-order is in ω₁. -/
theorem into_omega_one (W : Type u) [LinearOrder W] [WellFoundedLT W] [Countable W] : ∃ σ : W → (ℵ₁ : Cardinal.{u}).ord.ToType, StrictMono σ := by
  have l : typeLT W < typeLT (ℵ₁ : Cardinal.{u}).ord.ToType := by
    rw [type_toType, lt_ord, card_type]
    exact (mk_le_aleph0 (α := W)).trans_lt aleph0_lt_aleph_one
  obtain ⟨s⟩ := type_lt_iff.mp l
  exact ⟨s, fun _ _ h => s.map_rel_iff.mpr h⟩

theorem wf_omega_one : WfOmegaOne.{u} := by
  intro κ a δ V ha e h K hK Wf
  have up (q : ∀ (W : Type u) [LinearOrder W] [WellFoundedLT W], Countable W → Wf W) (W : Type u) [LinearOrder W] [WellFoundedLT W] : Wf W := fun N j k g =>
    (wf_countable κ a δ V ha e h K hK W N j k g).mpr fun A hA N' j' k' g' => q A hA.to_subtype N' j' k' g'
  refine ⟨⟨fun q W _ _ _ => q W, up⟩, ⟨fun q => q _, fun q => up fun W _ _ _ N j k g => ?_⟩⟩
  obtain ⟨σ, hσ⟩ := into_omega_one W
  obtain ⟨M, l, p, m⟩ := iterate_of ha e h K hK (ℵ₁ : Cardinal.{u}).ord.ToType
  exact wf_down hσ g m (q M l p m)

/-! ### Existence along larger orders -/

/-- The relation s = {x, y} is given by a bounded formula. -/
theorem two_formula : ∃ φ : Fml 3, Bounded φ ∧ ∀ (S : Str.{v}) (s x y : S.M), Sat S φ ![s, x, y] ↔ S.Two s x y := by
  have b : MainCoitPart.Bd.{v} 3 fun S v => (∀ z, S.E z (v 0) → z = v 1 ∨ z = v 2) ∧ S.E (v 1) (v 0) ∧ S.E (v 2) (v 0) := by
    refine .and (MainCoitPart.Bd.all (Q := fun S v z => z = v 1 ∨ z = v 2) ⟨0, fun _ _ => rfl⟩ ?_) (.and (.mem ⟨1, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩) (.mem ⟨2, fun _ _ => rfl⟩ ⟨0, fun _ _ => rfl⟩))
    exact .or (.eq ⟨Fin.last 3, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩) (.eq ⟨Fin.last 3, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩)
  obtain ⟨ψ, hψ⟩ := b
  obtain ⟨φ, h1, h2⟩ := bd_of.{v} ψ
  refine ⟨φ, h1, fun S s x y => (h2 S _).trans ((hψ (lib S) _).symm.trans ?_)⟩
  constructor
  · rintro ⟨q, q1, q2⟩ z
    exact ⟨q z, fun e => by rcases e with rfl | rfl; exacts [q1, q2]⟩
  · exact fun q => ⟨fun z => (q z).mp, (q x).mpr (.inl rfl), (q y).mpr (.inr rfl)⟩

theorem exist_large : ExistLarge.{u} := by
  intro κ a δ V ha e h K hK
  let up (n : ℕ) : Fin n ≃o ULift.{u} (Fin n) := { toEquiv := Equiv.ulift.symm, map_rel_iff' := Iff.rfl }
  refine exist_finite _ K (fun n => ?_) fun m n σ N N' j k j' k' i hσ g g' hi s x y q => ?_
  · obtain ⟨N, j, k, g⟩ := iterate_of ha e h K hK (ULift.{u} (Fin n))
    exact ⟨N, j, _, g.reindex (up n)⟩
  · obtain ⟨φ, h1, h2⟩ := two_formula.{u+1}
    have r := ((index_sigma κ a δ V ha e h K hK (ULift.{u} (Fin m)) (ULift.{u} (Fin n)) (fun x => ⟨σ x.1⟩) N N' j _ j' _ (fun _ _ l => hσ l) (g.reindex (up m).symm)
      (g'.reindex (up n).symm)).2 i fun n f b y hf hy => hi n f (fun l => (b l).1) y hf hy).1 3 φ h1 ![s, x, y]
    have e3 : (fun l => i (![s, x, y] l)) = ![i s, i x, i y] := by funext l; fin_cases l <;> rfl
    rw [e3, h2, h2] at r
    exact r.mpr q

end LogicUnity.CrossRepo.PlainMeas
