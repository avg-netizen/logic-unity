import LogicUnity.CrossRepo.RoadWeakBaseClosRen

/-!
# WEAK BASE: least copies of closed patterns in every model of RCA₀

* `least_seeds`, `least_marks`: among the copies of y one has the least seeds, one the least marks. Only one value is made minimal, the last seed or the last mark; the rest is an exchange.
* `least_copy`: **along a well-order every pattern with a copy has a least copy.** This holds in every model of RCA₀.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- A nonempty bounded set below n has a greatest element. -/
theorem exists_max {P : 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => P (v 0)) (n : 𝔐.N) : (∃ p, p < n ∧ P p) → ∃ p, p < n ∧ (P p ∧ ∀ q, q < n → p < q → ¬ P q) := by
  refine indF (P := fun n => (∃ p, p < n ∧ P p) → ∃ p, p < n ∧ (P p ∧ ∀ q, q < n → p < q → ¬ P q)) (by bdd [h.app1]) (fun ⟨p, k, _⟩ => absurd k (not_lt_zero p)) (fun n ih => ?_) n
  rintro ⟨p, hp, k⟩
  by_cases c : P n
  · exact ⟨n, lt_succ_self n, c, fun q hq l => absurd ((lt_succ_le _ _).mp hq) (not_le.mpr l)⟩
  · have hp : p < n := ((lt_succ _ _).mp hp).resolve_right fun e => c (e ▸ k)
    obtain ⟨r, h1, h2, h3⟩ := ih ⟨p, hp, k⟩
    refine ⟨r, h1.trans (lt_succ_self n), h2, fun q hq l => ?_⟩
    rcases (lt_succ _ _).mp hq with z | rfl
    exacts [h3 q z l, c]

open Classical in
/-- The predecessor. -/
noncomputable def prd (x : 𝔐.N) : 𝔐.N := if h : ∃ z, x = z + 1 then h.choose else 0
theorem prd_succ (x : 𝔐.N) : prd (x + 1) = x := by
  have h : ∃ z, x + 1 = z + 1 := ⟨x, rfl⟩
  rw [prd, dif_pos h]; exact (succ_inj _ _ h.choose_spec).symm
theorem prd_zero : prd (0 : 𝔐.N) = 0 := dif_neg fun ⟨z, h⟩ => succ_ne_zero z h.symm
theorem Fn0.prd {a : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 a) : Fn0 fun v => prd (a v) := by
  refine Fn0.app1 (F := WeakBase.prd) ⟨_, .var 0, fun v => ?_, ?_⟩ h
  · change WeakBase.prd (v 0) ≤ v 0
    rcases zero_or_succ (v 0) with e | ⟨z, e⟩ <;> rw [e]
    · rw [prd_zero]
    · rw [prd_succ]; exact (lt_succ_self z).le
  · have : Sig0 𝔐 fun w : Fin 2 → 𝔐.N => w 1 = w 0 + 1 ∨ (w 1 = 0 ∧ w 0 = 0) := by bdd
    refine this.of_iff fun w => ?_
    change w 0 = WeakBase.prd (w 1) ↔ _
    rcases zero_or_succ (w 1) with e | ⟨z, e⟩ <;> rw [e]
    · rw [prd_zero]; exact ⟨fun h => .inr ⟨rfl, h⟩, fun h => h.elim (fun h => absurd h.symm (succ_ne_zero _)) And.right⟩
    · rw [prd_succ]; exact ⟨fun h => .inl (by rw [h]), fun h => h.elim (fun h => (succ_inj _ _ h).symm) fun h => absurd h.1 (succ_ne_zero _)⟩

/-- The seed of a name of a seed. -/
noncomputable def sv (x : 𝔐.N) : 𝔐.N := prd (fst (ent x 0))
/-- The number of a mark. -/
noncomputable def mrkVal (x : 𝔐.N) : 𝔐.N := ent (snd (ent x 0)) 0
theorem SeedAt.sv {s x : 𝔐.N} (h : SeedAt s x) : sv x = s := by rw [WeakBase.sv, h.2.1, prd_succ]
theorem Mrk.mv {s x : 𝔐.N} (h : Mrk s x) : mrkVal x = s := h.2.2.2
theorem Fn0.sv {a : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 a) : Fn0 fun v => sv (a v) := (h.ent (.const 0)).fst.prd
theorem Fn0.mv {a : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 a) : Fn0 fun v => mrkVal (a v) := (h.ent (.const 0)).snd.ent (.const 0)

/-- The name of a seed. -/
def IsSd (x : 𝔐.N) : Prop := ∃ s, s < x + 1 ∧ SeedAt s x
theorem Fn0.isSd {a : (Fin n → 𝔐.N) → 𝔐.N} (h : Fn0 a) : Sig0 𝔐 fun v => IsSd (a v) := by refine Sig0.app1 (P := IsSd) ?_ h; unfold IsSd; bdd [Fn0.seedAt]

section
variable {D₀ L₀ D L : Set 𝔐.N} (l₀ : Lin D₀ L₀) (w : WO D L) {y c₀ : 𝔐.N} (hy : Pat D₀ L₀ y) (h₀ : Cop L₀ D L y c₀)
include l₀ hy h₀

include w in
/-- **A copy with the least seeds.** -/
theorem least_seeds : ∃ c, Cop L₀ D L y c ∧ ∀ c', Cop L₀ D L y c' → ∀ s u v, SR y c s u → SR y c' s v → ¬ Less L v u := by
  have l := w.toLin
  have hT := (td_lin l₀).graph
  have hL := l.graph
  by_cases no : ∃ p, p < len y ∧ IsSd (ent y p)
  swap
  · exact ⟨c₀, h₀, fun _ _ s _ _ ⟨p, hp, a, _⟩ => absurd ⟨p, hp, s, a.lt, a⟩ no⟩
  obtain ⟨m, hm, ⟨t, -, ht⟩, mm⟩ := exists_max (P := fun p => IsSd (ent y p)) (by bdd [Fn0.isSd, Fn0.ent]) (len y) no
  obtain ⟨c, hc, mc⟩ := w.min_val (S := Cop L₀ D L y) (sig_cop hT l (.const _) (.var 0)) (g := fun c => sv (ent c m)) (by bdd [Fn0.sv, Fn0.ent])
    (fun c hc => by obtain ⟨x, hx, k⟩ := hc.seed l₀ l hy.1 hm ht; rw [k.sv]; exact hx) h₀
  refine ⟨c, hc, fun c' hc' s u v ⟨p, hp, a, a'⟩ ⟨p', hp', b, b'⟩ lt => ?_⟩
  -- the same place
  obtain rfl : p = p' := by
    rcases lt_trichotomy p p' with h | h | h
    · exact absurd ((seedAt_lt a b).mp (hy.1.inc p' hp' p h)) (fun k => (names_lin l₀).irr _ (hy.1.dom p hp) ((seedAt_lt a a).mpr k))
    · exact h
    · exact absurd ((seedAt_lt b a).mp (hy.1.inc p hp p' h)) (fun k => (names_lin l₀).irr _ (hy.1.dom p hp) ((seedAt_lt a a).mpr k))
  have pm : p ≤ m := not_lt.mp fun h => mm p hp h ⟨s, a.lt, a⟩
  -- the exchange
  let W (q x : 𝔐.N) : Prop := (q ≤ p ∧ SeedAt x (ent c' q)) ∨ (p < q ∧ ∃ r, r < q ∧ (IsSd (ent y r) ∧ (∀ r', r' < q → r < r' → ¬ IsSd (ent y r')) ∧ SeedAt x (ent c r)))
  have hW : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => W (v 0) (v 1) := by simp only [W]; bdd [Fn0.seedAt, Fn0.isSd, Fn0.ent]
  have dW {q x : 𝔐.N} (hq : q < len y) (k : W q x) : x ∈ D := by
    rcases k with ⟨-, k⟩ | ⟨-, r, hr, -, -, k⟩
    exacts [hc'.seed_dom l₀ l hy.1 hq k, hc.seed_dom l₀ l hy.1 (hr.trans hq) k]
  have inc : ∀ q r s t x z, q < r → r < len y → SeedAt s (ent y q) → SeedAt t (ent y r) → W q x → W r z → Less L x z := by
    intro q r s' t' x z h hr sq _ k k'
    rcases k with ⟨k1, k2⟩ | ⟨k1, i, hi, k2, k3, k4⟩ <;> rcases k' with ⟨j1, j2⟩ | ⟨j1, i', hi', j2, j3, j4⟩
    · exact (seedAt_lt k2 j2).mp (hc'.1.inc r hr q h)
    · -- x ≤ c' p < c p ≤ z
      have x1 : x = v ∨ Less L x v := by
        rcases k1.eq_or_lt with rfl | g
        exacts [.inl (k2.uniq b'), .inr ((seedAt_lt k2 b').mp (hc'.1.inc p hp q g))]
      have pi : p ≤ i' := not_lt.mp fun g => j3 p j1 g ⟨s, a.lt, a⟩
      have x2 : u = z ∨ Less L u z := by
        rcases pi.eq_or_lt with rfl | g
        exacts [.inl (a'.uniq j4), .inr ((seedAt_lt a' j4).mp (hc.1.inc i' (hi'.trans hr) p g))]
      have dx := hc'.seed_dom l₀ l hy.1 (h.trans hr) k2
      have dv := hc'.seed_dom l₀ l hy.1 hp b'
      have du := hc.seed_dom l₀ l hy.1 hp a'
      have dz := hc.seed_dom l₀ l hy.1 (hi'.trans hr) j4
      have x3 : Less L x u := x1.elim (fun e => e ▸ lt) fun g => l.tr _ _ _ dx dv du g lt
      exact x2.elim (fun e => e ▸ x3) fun g => l.tr _ _ _ dx du dz x3 g
    · exact absurd (h.trans_le j1) (not_lt.mpr k1.le)
    · have : i < i' := hi.trans_le (not_lt.mp fun g => j3 q h g ⟨s', sq.lt, sq⟩)
      exact (seedAt_lt k4 j4).mp (hc.1.inc i' (hi'.trans hr) i this)
  have uni : ∀ q s x z, q < len y → SeedAt s (ent y q) → W q x → W q z → x = z := by
    intro q _ x z hq _ k k'
    rcases k with ⟨k1, k2⟩ | ⟨k1, i, hi, k2, k3, k4⟩ <;> rcases k' with ⟨j1, j2⟩ | ⟨j1, i', hi', j2, j3, j4⟩
    · exact k2.uniq j2
    · exact absurd j1 (not_lt.mpr k1)
    · exact absurd k1 (not_lt.mpr j1)
    · rcases lt_trichotomy i i' with g | rfl | g
      exacts [absurd j2 (k3 _ hi' g), k4.uniq j4, absurd k2 (j3 _ hi g)]
  have kS := seed_ok (L := L) l₀ hy.1 (W := W) (fun q _ x hq _ k => l.irr x (dW hq k)) (fun q r s t x z h hr h1 h2 k k' => l.asymm (dW (h.trans hr) k) (dW hr k') (inc q r s t x z h hr h1 h2 k k')) uni inc
  obtain ⟨kM, cM⟩ := hc.mark_ok l₀ l hy.1 hy.2.one
  obtain ⟨z, hz, R⟩ := ren_copy l₀ l hy (S := fun s x => ∃ q, q < len y ∧ (SeedAt s (ent y q) ∧ W q x)) (by bdd [hW.app2, Fn0.seedAt, Fn0.ent]) (sig_MR y c) kS kM cM
    (fun q s hq k => by
      rcases le_or_gt q p with g | g
      · obtain ⟨x, -, hx⟩ := hc'.seed l₀ l hy.1 hq k; exact ⟨x, q, hq, k, .inl ⟨g, hx⟩⟩
      · obtain ⟨r, hr, ⟨s', k1, k2⟩, k3⟩ := exists_max (P := fun p => IsSd (ent y p)) (by bdd [Fn0.isSd, Fn0.ent]) q ⟨p, g, _, a.lt, a⟩
        obtain ⟨x, -, hx⟩ := hc.seed l₀ l hy.1 (hr.trans hq) k2
        exact ⟨x, q, hq, k, .inr ⟨g, r, hr, ⟨s', k1, k2⟩, k3, hx⟩⟩)
    (fun s x ⟨q, hq, _, k⟩ => dW hq k) (fun q j hq k => by obtain ⟨j', h⟩ := hc.mark l₀ l hy.1 hq k; exact ⟨j', q, hq, k, h⟩)
  obtain ⟨x, hx, q, hq, k, k'⟩ := (R m hm).seed ht
  obtain rfl : m = q := by
    rcases lt_trichotomy m q with h | h | h
    · exact absurd ⟨t, k.lt, k⟩ (mm q hq h)
    · exact h
    · exact absurd ((seedAt_lt k ht).mp (hy.1.inc m hm q h)) (fun k => (names_lin l₀).irr _ (hy.1.dom m hm) ((seedAt_lt ht ht).mpr k))
  obtain ⟨x₀, -, h0⟩ := hc.seed l₀ l hy.1 hm ht
  refine mc z hz ?_
  rw [hx.sv, h0.sv]
  rcases k' with ⟨k1, k2⟩ | ⟨-, r, hr, -, -, k⟩
  · obtain rfl := le_antisymm pm k1
    rw [k2.uniq b', h0.uniq a']; exact lt
  · exact (seedAt_lt k h0).mp (hc.1.inc m hm r hr)

omit w in
/-- **A copy with the least marks.** -/
theorem least_marks (l : Lin D L) : ∃ c, Cop L₀ D L y c ∧ ∀ c', Cop L₀ D L y c' → ∀ j u v, MR y c j u → MR y c' j v → ¬ v < u := by
  have hT := (td_lin l₀).graph
  have one := hy.2.one
  by_cases no : ∃ p, p < len y ∧ IsM (ent y p)
  swap
  · exact ⟨c₀, h₀, fun _ _ s _ _ ⟨p, hp, a, _⟩ => absurd ⟨p, hp, s, a.lt, a⟩ no⟩
  obtain ⟨m, hm, ⟨t, -, ht⟩, mm⟩ := exists_max (P := fun p => IsM (ent y p)) (by bdd [Fn0.isM, Fn0.ent]) (len y) no
  obtain ⟨x₀, ⟨c, hc, h0⟩, mc⟩ := sig_least (P := fun x => ∃ c, Cop L₀ D L y c ∧ Mrk x (ent c m)) (Sig1.mk (R := fun v c => Cop L₀ D L y c ∧ Mrk (v 0) (ent c m)) (by
    refine .and (sig_cop hT l (.const _) (.var _)) ?_
    bdd [Fn0.mrk, Fn0.ent])) ⟨c₀, h₀, (h₀.mark l₀ l hy.1 hm ht).choose_spec⟩
  refine ⟨c, hc, fun c' hc' => ?_⟩
  by_contra bad
  -- the first mark that is smaller in c'
  obtain ⟨p, ⟨hp, ⟨j, -, a⟩, lt⟩, mp⟩ : ∃ p, (p < len y ∧ IsM (ent y p) ∧ mrkVal (ent c' p) < mrkVal (ent c p)) ∧ ∀ q, q < p → ¬ (q < len y ∧ IsM (ent y q) ∧ mrkVal (ent c' q) < mrkVal (ent c q)) := by
    push Not at bad
    obtain ⟨j, u, v, ⟨p, hp, a, a'⟩, ⟨p', hp', b, b'⟩, lt⟩ := bad
    obtain rfl : p = p' := by
      rcases lt_trichotomy p p' with h | h | h
      exacts [absurd ((mrk_lt a b).mp (hy.1.inc p' hp' p h)) (RCA0.irrefl _), h, absurd ((mrk_lt b a).mp (hy.1.inc p hp p' h)) (RCA0.irrefl _)]
    exact sig_least (P := fun p => p < len y ∧ IsM (ent y p) ∧ mrkVal (ent c' p) < mrkVal (ent c p)) (Sig0.sig1 (by bdd [Fn0.isM, Fn0.mv, Fn0.ent])) ⟨hp, ⟨j, a.lt, a⟩, by rw [a'.mv, b'.mv]; exact lt⟩
  have pm : p ≤ m := not_lt.mp fun h => mm p hp h ⟨j, a.lt, a⟩
  obtain ⟨f1, f2⟩ := hc.mark_facts l₀ l hy.1
  obtain ⟨g1, g2⟩ := hc'.mark_facts l₀ l hy.1
  have f2 := f2 one
  have g2 := g2 one
  obtain ⟨u, hu⟩ := hc.mark l₀ l hy.1 hp a
  obtain ⟨v, hv⟩ := hc'.mark l₀ l hy.1 hp a
  rw [hu.mv, hv.mv] at lt
  have le2 {a b : 𝔐.N} (h : a < b) (k : b ≠ a + 1) : a + 1 + 1 ≤ b := (succ_le _ _).mpr (lt_of_le_of_ne ((succ_le _ _).mpr h) k.symm)
  -- from p on every mark is one less
  let W (q b : 𝔐.N) : Prop := (q < p ∧ Mrk b (ent c q)) ∨ (p ≤ q ∧ Mrk (b + 1) (ent c q))
  have hW : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => W (v 0) (v 1) := by simp only [W]; bdd [Fn0.mrk, Fn0.ent]
  have ge {q b : 𝔐.N} (hq : q < len y) (h : p ≤ q) (i : 𝔐.N) (ha : Mrk i (ent y q)) (k : Mrk b (ent c q)) : u ≤ b ∧ j ≤ i := by
    rcases h.eq_or_lt with rfl | h
    · exact ⟨(hu.uniq k).le, (a.uniq ha).le⟩
    · exact ⟨(f1 p q _ _ _ _ h hq a ha hu k).1.le, ((mrk_lt a ha).mp (hy.1.inc q hq p h)).le⟩
  obtain ⟨kM, cM⟩ := mark_ok l₀ hy.1 (W := W) (fun q i b b' _ _ k k' => by
      rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases k' with ⟨j1, j2⟩ | ⟨j1, j2⟩
      exacts [k2.uniq j2, absurd k1 (not_lt.mpr j1), absurd j1 (not_lt.mpr k1), succ_inj _ _ (k2.uniq j2)])
    (fun q r i i' b b' h hr ha ha' k k' => by
      rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases k' with ⟨j1, j2⟩ | ⟨j1, j2⟩
      · exact f1 q r _ _ _ _ h hr ha ha' k2 j2
      · -- q < p ≤ r: a gap
        obtain ⟨v', hv'⟩ := hc'.mark l₀ l hy.1 (h.trans hr) ha
        have nl : ¬ v' < b := fun g => mp q k1 ⟨h.trans hr, ⟨i, ha.lt, ha⟩, by rw [hv'.mv, k2.mv]; exact g⟩
        have F := f1 q p _ _ _ _ k1 hp ha a k2 hu
        have G := g1 q p _ _ _ _ k1 hp ha a hv' hv
        have ns : j ≠ i + 1 := fun e => by
          have x1 := F.2.mp e; have x2 := G.2.mp e
          rw [x1, x2] at lt; exact nl (lt_of_add_lt_add_right lt)
        have x1 : b + 1 + 1 ≤ v := (add_le_add_left (add_le_add_left (not_lt.mp nl) 1) 1).trans (le2 G.1 fun e => ns (G.2.mpr e))
        have x2 : b + 1 + 1 + 1 ≤ b' + 1 := (add_le_add_left x1 1).trans (((succ_le _ _).mpr lt).trans (ge hr j1 i' ha' j2).1)
        have x3 : b + 1 < b' := (succ_le _ _).mp (le_of_add_le_add_right x2)
        have x4 : i + 1 < i' := (succ_le _ _).mp ((le2 ((mrk_lt ha a).mp (hy.1.inc p hp q k1)) ns).trans (ge hr j1 i' ha' j2).2)
        exact ⟨(lt_succ_self b).trans x3, iff_of_false x4.ne' x3.ne'⟩
      · exact absurd (h.trans j1) (not_lt.mpr k1)
      · obtain ⟨x1, x2⟩ := f1 q r _ _ _ _ h hr ha ha' k2 j2
        exact ⟨lt_of_add_lt_add_right x1, x2.trans ⟨succ_inj _ _, fun e => by rw [e]⟩⟩)
    (fun q i b hq ha k => by
      rcases k with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact f2 q i b hq ha k2
      · obtain ⟨x1, x2⟩ := ge hq k1 i ha k2
        have j0 : j ≠ 0 := fun e => not_lt_zero v ((f2 p j u hp a hu).mp e ▸ lt)
        have v0 : v ≠ 0 := fun e => j0 ((g2 p j v hp a hv).mpr e)
        refine iff_of_false (fun e => j0 (le_antisymm (e ▸ x2) zero_le)) fun e => ?_
        rw [e] at x1
        exact v0 (lt_one (by rw [zero_add] at x1; exact lt.trans_le x1)))
  have kS := hc.seed_PI l₀ l hy.1
  obtain ⟨z, hz, R⟩ := ren_copy l₀ l hy (sig_SR y c) (M := fun j b => ∃ q, q < len y ∧ (Mrk j (ent y q) ∧ W q b)) (by bdd [hW.app2, Fn0.mrk, Fn0.ent]) kS kM cM
    (fun q s hq k => by obtain ⟨x, -, hx⟩ := hc.seed l₀ l hy.1 hq k; exact ⟨x, q, hq, k, hx⟩) (fun s x ⟨q, hq, _, k⟩ => hc.seed_dom l₀ l hy.1 hq k)
    (fun q i hq k => by
      obtain ⟨b, hb⟩ := hc.mark l₀ l hy.1 hq k
      rcases lt_or_ge q p with g | g
      · exact ⟨b, q, hq, k, .inl ⟨g, hb⟩⟩
      · rcases zero_or_succ b with rfl | ⟨b', rfl⟩
        · exact absurd (lt.trans_le (ge hq g i k hb).1) (not_lt_zero v)
        · exact ⟨b', q, hq, k, .inr ⟨g, hb⟩⟩)
  obtain ⟨b, hb, q, hq, k, k'⟩ := (R m hm).mrk ht
  obtain rfl : m = q := by
    rcases lt_trichotomy m q with h | h | h
    exacts [absurd ⟨t, k.lt, k⟩ (mm q hq h), h, absurd ((mrk_lt k ht).mp (hy.1.inc m hm q h)) (RCA0.irrefl _)]
  rcases k' with ⟨k1, -⟩ | ⟨-, k2⟩
  · exact absurd k1 (not_lt.mpr pm)
  · exact mc b (h0.uniq k2 ▸ lt_succ_self b) ⟨z, hz, hb⟩
end

/-- c is pointwise the least copy of y. -/
def LeastCop (L₀ D L : Set 𝔐.N) (y c : 𝔐.N) : Prop := Cop L₀ D L y c ∧ ∀ c', Cop L₀ D L y c' → ∀ p, p < len y → ¬ Less (NmL L) (ent c' p) (ent c p)

/-- **Least copies exist in every model of RCA₀**: along a well-order every pattern with a copy has a least one. -/
theorem least_copy {D₀ L₀ D L : Set 𝔐.N} (l₀ : Lin D₀ L₀) (w : WO D L) {y c₀ : 𝔐.N} (hy : Pat D₀ L₀ y) (h₀ : Cop L₀ D L y c₀) : ∃ c, LeastCop L₀ D L y c := by
  have l := w.toLin
  obtain ⟨c, hc, mc⟩ := least_seeds l₀ w hy h₀
  obtain ⟨d, hd, md⟩ := least_marks l₀ hy h₀ l
  obtain ⟨kM, cM⟩ := hd.mark_ok l₀ l hy.1 hy.2.one
  obtain ⟨z, hz, R⟩ := ren_copy l₀ l hy (sig_SR y c) (sig_MR y d) (hc.seed_PI l₀ l hy.1) kM cM
    (fun q s hq k => by obtain ⟨x, -, hx⟩ := hc.seed l₀ l hy.1 hq k; exact ⟨x, q, hq, k, hx⟩) (fun s x ⟨q, hq, _, k⟩ => hc.seed_dom l₀ l hy.1 hq k)
    (fun q j hq k => by obtain ⟨j', h⟩ := hd.mark l₀ l hy.1 hq k; exact ⟨j', q, hq, k, h⟩)
  exact ⟨z, hz, fun c' hc' p hp => ren_le (mc c' hc') (md c' hc') (R p hp) (copy_ren l₀ l hy hc' p hp)⟩

theorem LeastCop.unique {L₀ D L : Set 𝔐.N} (l : Lin D L) {y c c' : 𝔐.N} (h : LeastCop L₀ D L y c) (k : LeastCop L₀ D L y c') : c = c' := by
  refine seq_ext h.1.1.seq k.1.1.seq (h.1.1.len.trans k.1.1.len.symm) fun p hp => ?_
  have hp := h.1.1.len ▸ hp
  rcases (names_lin l).tot _ _ (h.1.1.dom p hp) (k.1.1.dom p hp) with q | q | q
  exacts [absurd q (k.2 c h.1 p hp), q, absurd q (h.2 c' k.1 p hp)]

end LogicUnity.CrossRepo.WeakBase
