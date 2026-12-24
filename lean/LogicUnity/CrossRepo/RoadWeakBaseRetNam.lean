import LogicUnity.CrossRepo.RoadWeakBaseRetTyp

/-!
# WEAK BASE: good pairs give the restriction theorem for the closed sets of names with sums and marks

See `RoadWeakBaseRetTyp` for the types.

* **`ResC 𝔐 m`**: the restriction theorem for m points at this level, of the same form as `Res.ResB`.
* `lea_at`: over an order where the closed set of a type has a least copy, the points in it are the least tuple of the type.
* `tau_c`: type and closed set of a tuple over ω, as functions of the model.
* **`resC_of_good`**: good pairs for m-tuples of names over ω give `ResC 𝔐 m`, for each m ≥ 1 of the model.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Ret
open LogicUnity.CrossRepo.WeakBase Res Rea
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The statement -/

/-- s has a type in Θ. -/
def TycIn (D L Θ : Set 𝔐.N) (s : 𝔐.N) : Prop := ∃ t, t ∈ Θ ∧ Tyc D L s t
/-- ρ is minimal, place by place, among the m-tuples with a type in Θ. -/
def MinT (D L : Set 𝔐.N) (m : 𝔐.N) (Θ : Set 𝔐.N) (ρ : 𝔐.N) : Prop := (Ptn D L m ρ ∧ TycIn D L Θ ρ) ∧ ∀ s, Ptn D L m s → TycIn D L Θ s → Abv (TL L) m s ρ → s = ρ
/-- ρ is the least m-tuple of the type t, place by place. -/
def LeaT (D L : Set 𝔐.N) (m t ρ : 𝔐.N) : Prop := (Ptn D L m ρ ∧ Tyc D L ρ t) ∧ ∀ s, Ptn D L m s → Tyc D L s t → Abv (TL L) m ρ s
variable (𝔐) in
/-- **The restriction theorem for m points at the level of the closed sets of names with sums and marks.** -/
def ResC (m : 𝔐.N) : Prop := ∀ Θ : Set 𝔐.N, Θ ∈ 𝔐.sets → ∃ T : 𝔐.N, (∀ a, a < len T → ent T a ∈ Θ) ∧ ∀ D L : Set 𝔐.N, WO D L →
  (∀ ρ, MinT D L m Θ ρ ↔ ∃ a, a < len T ∧ LeaT D L m (ent T a) ρ) ∧ ∀ s, Ptn D L m s → TycIn D L Θ s → ∃ a, a < len T ∧ ∃ ρ, LeaT D L m (ent T a) ρ ∧ Abv (TL L) m ρ s

/-! ### Least tuples -/

section
variable {D L : Set 𝔐.N} (l : Lin D L) {m : 𝔐.N}
include l
theorem leaT_uniq {t a b : 𝔐.N} (h : LeaT D L m t a) (k : LeaT D L m t b) : a = b := abv_anti (td_lin l) h.1.1 k.1.1 (h.2 b k.1.1 k.1.2) (k.2 a h.1.1 h.1.2)

/-- **The points at the places of the type in the least copy are the least tuple of the type.** -/
theorem lea_at (m0 : 0 < m) {s t d ρ : 𝔐.N} (hs : Ptn D L m s) (h : Tyc D L s t) (hd : LeaD D L (fst t) d) (hρ : Ptn D L m ρ) (e : ∀ i, i < m → ent ρ i = ent d (ent (snd t) i)) : LeaT D L m t ρ := by
  refine ⟨⟨hρ, tyc_copy l l m0 hs h hd.1 hρ e⟩, fun s' hs' ⟨y, a, b, ⟨A, c⟩, g⟩ i hi q => ?_⟩
  obtain ⟨g1, g2⟩ := g.2.2 i (hs'.2.1.symm ▸ hi)
  rw [e i hi, ← g2] at q
  exact hd.2 y c _ (c.1.len ▸ g1) (lexL.mpr q)
end

/-! ### Seeds -/

/-- A seed of the closed set occurs in a point. -/
theorem seed_own {v s z : 𝔐.N} (h : HullP v z) (hs : SeedAt s z) : ∃ q, q < len v ∧ ∃ i, i < len (ent v q) ∧ fst (ent (ent v q) i) = s + 1 := by
  rcases h with c | ⟨q, hq, k, hk, c⟩ | ⟨q, hq, i, hi, k, hk, c⟩ | ⟨q, hq, i, hi, k, hk, c⟩
  · exact absurd (hs.2.1.symm.trans c.2.1) (succ_ne_zero s)
  · obtain rfl : k = 1 := c.1.symm.trans hs.1
    exact ⟨q, hq, 0, (succ_le _ _).mp (by rw [zero_add]; exact (lt_succ_le _ _).mp hk), by rw [← c.2 0 zero_lt_one', hs.2.1]⟩
  · exact ⟨q, hq, i, hi, c.2.1.symm.trans hs.2.1⟩
  · exact absurd (hs.2.1.symm.trans c.2.1) (succ_ne_zero s)

/-- A seed of a point is a name of the closed set. -/
theorem seed_in {D L : Set 𝔐.N} (l : Lin D L) {y v s q i : 𝔐.N} (hy : Pat D L y) (has : Has y v) (hq : q < len v) (hi : i < len (ent v q)) (e : fst (ent (ent v q) i) = s + 1) : ∃ p, p < len y ∧ SeedAt s (ent y p) := by
  obtain ⟨p, hp, e1⟩ := has q hq
  obtain ⟨p', hp', a1, a2⟩ := occ_term l hy p hp i (e1.symm ▸ hi)
  obtain ⟨-, r, hr, b1, b2, b3⟩ := occ_seed l hy p' hp' a1
  exact ⟨r, hr, b1, by rw [b2, a2, e1, e], b3⟩

theorem olt_nat {a b : 𝔐.N} : OLt (NLt 𝔐) a b ↔ a < b := by
  rcases zero_or_succ b with rfl | ⟨y, rfl⟩
  · exact iff_of_false (olt_zero _) (not_lt_zero _)
  rcases zero_or_succ a with rfl | ⟨x, rfl⟩
  · exact iff_of_true (zero_olt _) (pos_iff_ne_zero.mpr (succ_ne_zero _))
  · exact (olt_succ.trans nlt).trans (add_lt_add_iff_right 1).symm

/-- In a name over ω the seeds of the terms do not increase. -/
theorem tfst_anti {x i j : 𝔐.N} (hx : x ∈ NmD Set.univ (NLt 𝔐)) (hi : i < len x) (h : j ≤ i) : fst (ent x i) ≤ fst (ent x j) := by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact not_lt.mp fun q => hx.2.2 i hi j h (tl_iff.mpr (.inl (olt_nat.mpr q)))

/-- **A tuple that is place by place below κ has no larger seeds.** -/
theorem seed_le {m κ κ' n : 𝔐.N} (hκ' : Ptn Set.univ (NLt 𝔐) m κ') (a : Abv (TL (NLt 𝔐)) m κ' κ) (b : ∀ q, q < m → ∀ i, i < len (ent κ q) → fst (ent (ent κ q) i) ≤ n) : ∀ q, q < m → ∀ i, i < len (ent κ' q) → fst (ent (ent κ' q) i) ≤ n := by
  intro q hq i hi
  refine (tfst_anti (hκ'.2.2 q hq) hi _root_.zero_le).trans ?_
  have p : 0 < len (ent κ' q) := _root_.zero_le.trans_lt hi
  have no := a q hq
  rcases (_root_.zero_le (a := len (ent κ q))).eq_or_lt with e | e
  · exact absurd ⟨0, p, _root_.zero_le, fun j hj => absurd hj (not_lt_zero j), .inl e⟩ no
  · refine le_trans (not_lt.mp fun c => no ⟨0, p, _root_.zero_le, fun j hj => absurd hj (not_lt_zero j), .inr ⟨e, tl_iff.mpr (.inl (olt_nat.mpr c))⟩⟩) (b q hq 0 e)

/-! ### Types over ω as a function of the model -/

theorem ptn_sig {D L : Set 𝔐.N} (l : Lin D L) (m : 𝔐.N) : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Ptn D L m (v 0) := by
  have hD := (names_lin l).dom
  unfold NmD at hD
  unfold Ptn Pts; bdd [Fn0.memF hD, Fn0.isSeq, Fn0.len, Fn0.ent]

theorem tau_c {m : 𝔐.N} (m0 : 0 < m) : ∃ τ η : 𝔐.N → 𝔐.N, (Fn (fun v : Fin 1 → 𝔐.N => τ (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => η (v 0))) ∧
    ∀ κ, Ptn Set.univ (NLt 𝔐) m κ → Hl Set.univ (NLt 𝔐) κ (η κ) ∧ (τ κ = pair (fst (τ κ)) (snd (τ κ)) ∧ (AxD (fst (τ κ)) ∧ CopD Set.univ (NLt 𝔐) (fst (τ κ)) (η κ)) ∧ Plc (η κ) κ (snd (τ κ))) := by
  have l := nlt_lin (𝔐 := 𝔐)
  obtain ⟨g, hg, hs⟩ := fn_ch (R := fun κ x => Ptn Set.univ (NLt 𝔐) m κ → ((Pat Set.univ (NLt 𝔐) (snd x) ∧ Has (snd x) κ) ∧ ∀ p, p < len (snd x) → HullP κ (ent (snd x) p)) ∧
      (fst x = pair (fst (fst x)) (snd (fst x)) ∧ (AxD (fst (fst x)) ∧ CopD Set.univ (NLt 𝔐) (fst (fst x)) (snd x)) ∧ Plc (snd x) κ (snd (fst x))))
    (by unfold Has Plc HullP; bdd [(ptn_sig l m).app1, sig_pat l, sig_axD, sig_copD l, Fn0.one, sig_preR, sig_trmR, Fn0.mrk, Fn0.isSeq, Fn0.len, Fn0.ent, Fn0.fst, Fn0.snd]) fun κ => by
      by_cases h : Ptn Set.univ (NLt 𝔐) m κ
      · obtain ⟨t, y, h1, h2⟩ := tyc_ex l m0 h
        exact ⟨pair t y, fun _ => by rw [fst_pair, snd_pair]; exact ⟨(hl_iff l m0 h).mp h1, h2⟩⟩
      · exact ⟨0, fun k => absurd k h⟩
  exact ⟨fun κ => fst (g κ), fun κ => snd (g κ), ⟨by rdd [hg.app1], by rdd [hg.app1]⟩, fun κ h => ⟨(hl_iff l m0 h).mpr (hs κ h).1, (hs κ h).2⟩⟩

/-! ### The restriction theorem -/

/-- **Good pairs give the restriction theorem at the level of the closed sets**, for each m ≥ 1 of the model. -/
theorem resC_of_good {m : 𝔐.N} (m0 : 0 < m) (G : GoodP (TD Set.univ) (TL (NLt 𝔐)) m) : ResC 𝔐 m := by
  intro Θ hΘ
  have ln := nlt_lin (𝔐 := 𝔐)
  have lt := td_lin ln
  obtain ⟨τ, η, ⟨hτ, hη⟩, τs⟩ := tau_c (𝔐 := 𝔐) m0
  let C (κ : 𝔐.N) : Prop := Ptn Set.univ (NLt 𝔐) m κ ∧ (Low (len (η κ)) (η κ) ∧ τ κ ∈ Θ)
  have hC : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => C (v 0) := by
    have h1 := ptn_sig ln m
    have h2 : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => v 0 ∈ Θ := Fn0.memF hΘ (.var 0)
    have h3 : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Low (v 0) (v 1) := sig_low (.var 0) (.var 1)
    simp only [C]; rdd [h1.app1, h2.ap1, h3.ap2, hτ.app1, hη.app1]
  have sub (κ : 𝔐.N) (h : C κ) : Pts (TD Set.univ) (TL (NLt 𝔐)) m κ := h.1
  have ty {κ : 𝔐.N} (h : Ptn Set.univ (NLt 𝔐) m κ) : Tyc Set.univ (NLt 𝔐) κ (τ κ) := ⟨_, τs κ h⟩
  have can {κ : 𝔐.N} (h : C κ) : Can (fst (τ κ)) (η κ) := by
    obtain ⟨-, -, ⟨-, c⟩, -⟩ := τs κ h.1
    exact ⟨c, c.1.len ▸ h.2.1⟩
  obtain ⟨b, hb⟩ := basis lt hC sub G
  obtain ⟨bd, hM⟩ := min_sig lt hC sub hb
  obtain ⟨N, -, hN⟩ := sort_ex ln hM (fun _ _ => Set.mem_univ _) (b + 1)
  have hf : Fn fun v : Fin 1 → 𝔐.N => τ (ent N (v 0)) := by rdd [hτ.app1]
  obtain ⟨-, T1, T2⟩ := mkS_spec (g := fun a => τ (ent N a)) hf (len N)
  generalize mkS (len N) (fun a => τ (ent N a)) = T at T1 T2
  have ofT {a : 𝔐.N} (ha : a < len T) : ∃ c, MinC (TL (NLt 𝔐)) m C c ∧ ent T a = τ c := ⟨_, ((hN _).mp ⟨a, T1 ▸ ha, rfl⟩).2, T2 a (T1 ▸ ha)⟩
  have toT {c : 𝔐.N} (h : MinC (TL (NLt 𝔐)) m C c) : ∃ a, a < len T ∧ ent T a = τ c := by
    obtain ⟨a, ha, e⟩ := (hN c).mpr ⟨bd c h, h⟩
    exact ⟨a, T1 ▸ ha, by rw [T2 a ha, e]⟩
  have inT {a : 𝔐.N} (ha : a < len T) : ent T a ∈ Θ := by obtain ⟨c, h, e⟩ := ofT ha; rw [e]; exact h.1.2.2
  refine ⟨T, fun a ha => inT ha, fun D L w => ?_⟩
  have l := w.toLin
  -- places
  have pl {κ i : 𝔐.N} (h : C κ) (hi : i < m) : ent (snd (τ κ)) i < fst (fst (τ κ)) ∧ ent (η κ) (ent (snd (τ κ)) i) = ent κ i := by
    obtain ⟨-, -, ⟨-, c⟩, g⟩ := τs κ h.1
    obtain ⟨g1, g2⟩ := g.2.2 i (h.1.2.1.symm ▸ hi)
    exact ⟨c.1.len ▸ g1, g2⟩
  have ax {κ : 𝔐.N} (h : C κ) : AxD (fst (τ κ)) := (τs κ h.1).2.2.1.1
  -- the image of κ in the least copy
  let Pic (κ ρ : 𝔐.N) : Prop := ∃ d, LeaD D L (fst (τ κ)) d ∧ (Ptn D L m ρ ∧ ∀ i, i < m → ent ρ i = ent d (ent (snd (τ κ)) i))
  have pic {κ z : 𝔐.N} (h : C κ) (hz : CopD D L (fst (τ κ)) z) : ∃ ρ, Pic κ ρ := by
    obtain ⟨d, hd⟩ := leaD_ex w (ax h) hz
    obtain ⟨ρ, r1, r2⟩ := at_ex ln l hd.1 fun i hi => (pl h hi).1
    exact ⟨ρ, d, hd, r1, r2⟩
  have picL {κ ρ : 𝔐.N} (h : C κ) (p : Pic κ ρ) : LeaT D L m (τ κ) ρ := by
    obtain ⟨d, hd, r1, r2⟩ := p
    exact lea_at l m0 r1 (tyc_copy ln l m0 h.1 (ty h.1) hd.1 r1 r2) hd r1 r2
  have cmp {κ κ' ρ ρ' : 𝔐.N} (h : C κ) (h' : C κ') (p : Pic κ ρ) (p' : Pic κ' ρ') : Abv (TL (NLt 𝔐)) m κ' κ ↔ Abv (TL L) m ρ' ρ := by
    obtain ⟨d, hd, r1, r2⟩ := p; obtain ⟨d', hd', r1', r2'⟩ := p'
    refine forall_congr' fun i => imp_congr_right fun hi => not_congr ?_
    rw [r2 i hi, r2' i hi, ← (pl h hi).2, ← (pl h' hi).2]
    exact lexL.symm.trans ((agree_names ln l (ax h') (ax h) (can_least (ax h') (can h')) (can_least (ax h) (can h)) hd' hd (pl h' hi).1 (pl h hi).1).trans lexL)
  -- a minimal canonical tuple below, and its image
  have low {s : 𝔐.N} (hs : Ptn D L m s) (ts : TycIn D L Θ s) : ∃ c ρ, MinC (TL (NLt 𝔐)) m C c ∧ Pic c ρ ∧ Abv (TL L) m ρ s := by
    obtain ⟨t, t1, t2⟩ := ts
    obtain ⟨y, a, e, ⟨A, c⟩, g⟩ := id t2
    obtain ⟨c0, hc0⟩ := can_ex A
    have g0 {i : 𝔐.N} (hi : i < m) : ent (snd t) i < fst (fst t) := c.1.len ▸ (g.2.2 i (hs.2.1.symm ▸ hi)).1
    obtain ⟨κ, k1, k2⟩ := at_ex l ln hc0.1 fun i hi => g0 hi
    obtain ⟨q1, q2⟩ := copy_hl l ln m0 hs a A c g hc0.1 k1 k2
    have eτ : τ κ = t := tyc_uniq ln (ty k1) ⟨c0, q1, e, ⟨A, hc0.1⟩, q2⟩
    have eη : η κ = c0 := by
      obtain ⟨w1, -, ⟨w2, w3⟩, -⟩ := τs κ k1
      have n1 := w3.1.len; have n2 := hc0.1.1.len
      refine (uniq_names ln w2.1 A.1 w3 hc0.1 fun z => ?_).2
      rw [← n1, ← n2]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact w1.2 _ q1.1.1 q1.1.2 i hi
      · rintro ⟨i, hi, rfl⟩; exact q1.2 _ w1.1.1 w1.1.2 i hi
    have hκ : C κ := ⟨k1, by rw [eη, hc0.1.1.len]; exact hc0.2, eτ ▸ t1⟩
    obtain ⟨κ', c1, c2⟩ := min_below lt hC sub hb hκ
    obtain ⟨ρ, d, hd, r1, r2⟩ := pic hκ (eτ ▸ c)
    obtain ⟨m', e', he, sm⟩ := lea_first l A hc0 (eτ ▸ hd)
    -- the seeds of κ' are below m'
    have b1 : ∀ q, q < m → ∀ i, i < len (ent κ q) → fst (ent (ent κ q) i) ≤ m' := by
      intro q hq i hi
      rcases zero_or_succ (fst (ent (ent κ q) i)) with z | ⟨s', z⟩
      · rw [z]; exact _root_.zero_le
      · obtain ⟨p, hp, k⟩ := seed_in ln q1.1.1 q1.1.2 (k1.2.1.symm ▸ hq) hi z
        rw [z]; exact (succ_le _ _).mpr (sm p s' (hc0.1.1.len ▸ hp) k)
    have b2 := seed_le c1.1.1 c2 b1
    obtain ⟨w1, -, ⟨-, w3⟩, -⟩ := τs κ' c1.1.1
    have w4 := ((hl_iff ln m0 c1.1.1).mp w1).2
    have sm' (p s' : 𝔐.N) (hp : p < len (η κ')) (k : SeedAt s' (ent (η κ') p)) : s' < m' := by
      obtain ⟨q, hq, i, hi, z⟩ := seed_own (w4 p hp) k
      exact (succ_le _ _).mp (z ▸ b2 q (c1.1.1.2.1 ▸ hq) i hi)
    obtain ⟨z, h1, -⟩ := ren_copy ln l w1.1.1 (S := EnR e' m') (M := fun i j => i = j) (by unfold EnR; bdd [Fn0.ent]) (by bdd) (enR_PI l he.1) eq_PI eq_MC
      (fun p s hp hs => ⟨_, sm' p s hp hs, rfl⟩) (fun s x h => h.2 ▸ he.1.dom s h.1) fun p j _ _ => ⟨j, rfl⟩
    obtain ⟨ρ', p'⟩ := pic c1.1 ((copD_iff w3).mpr h1)
    have p : Pic κ ρ := ⟨d, hd, r1, r2⟩
    have L1 := picL hκ p
    exact ⟨κ', ρ', c1, p', abv_tr (td_lin l) (picL c1.1 p').1.1 r1 hs ((cmp hκ c1.1 p p').mp c2) (L1.2 s hs (eτ ▸ t2))⟩
  have P3 (s : 𝔐.N) (hs : Ptn D L m s) (ts : TycIn D L Θ s) : ∃ a, a < len T ∧ ∃ ρ, LeaT D L m (ent T a) ρ ∧ Abv (TL L) m ρ s := by
    obtain ⟨c, ρ, h1, h2, h3⟩ := low hs ts
    obtain ⟨a, ha, e⟩ := toT h1
    exact ⟨a, ha, ρ, e ▸ picL h1.1 h2, h3⟩
  refine ⟨fun ρ => ⟨fun h => ?_, fun ⟨a, ha, h⟩ => ?_⟩, P3⟩
  · obtain ⟨a, ha, ρ', h1, h2⟩ := P3 ρ h.1.1 h.1.2
    exact ⟨a, ha, h.2 ρ' h1.1.1 ⟨_, inT ha, h1.1.2⟩ h2 ▸ h1⟩
  · refine ⟨⟨h.1.1, _, inT ha, h.1.2⟩, fun s hs ts le => ?_⟩
    obtain ⟨κ, c1, c2⟩ := ofT ha
    rw [c2] at h
    obtain ⟨y, -, -, ⟨-, c⟩, -⟩ := id h.1.2
    obtain ⟨ρ0, p⟩ := pic c1.1 c
    obtain rfl := leaT_uniq l h (picL c1.1 p)
    obtain ⟨κ', ρ', k1, k2, k3⟩ := low hs ts
    have L' := picL k1.1 k2
    have le' := abv_tr (td_lin l) L'.1.1 hs h.1.1 k3 le
    obtain rfl := c1.2 κ' k1.1 ((cmp c1.1 k1.1 p k2).mpr le')
    obtain rfl := leaT_uniq l L' h
    exact abv_anti (td_lin l) hs h.1.1 le k3

end LogicUnity.CrossRepo.WeakBase.Ret
