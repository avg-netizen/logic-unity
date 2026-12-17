import LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder

/-!
# PA-USE: Complete Computable Gentzen 1938 Proof Transformation into `EffectiveSelfIndexedEpsilon.Code` below `ε₀`

Delivers a complete, choice-free, computable Gentzen 1938 one-step proof transformation
`step : Deriv [] → Deriv []` for a Tait-style one-sided sequent calculus of Peano Arithmetic
(with de Bruijn terms/formulas, all valid quantifier-free literal axioms including Q/PA defining
equations and atomic equality congruence, `∨`, `∧`, `∃`, `∀`, full induction `ind`, and `cut`),
into the `ε₀` subgrammar of `EffectiveSelfIndexedEpsilon.Code` using the actual comparator
`EffectiveSelfIndexedEpsilon.less` and zero `Ordinal`/`Cardinal`/`eval` imports.

Directly resolves:
1. the uninstantiated abstract `step` hypothesis of `2026-12-17-PaUseEps0Descent.lean`, and
2. the uphill nonprincipal cut-commutation obstruction of `2026-12-17-DotPaCutCommutation.lean`,

by replacing global height-based `iterPower (cutRank d) (ord d)` with Gentzen's 1938 local
degree-indexed ordinal assignment `ord d k` using Hessenberg natural sum `nsum` and `expTower`,
paired with Gentzen's end-piece reduction (boundary induction unfolding, boundary literal-axiom
pruning via `elimFalseLit`, and suitable-cut reduction bubbled to the first degree drop).
Every step strictly descends (`less (gentzenOrd (step d)) (gentzenOrd d) = true`) with zero
neutral steps and zero `Classical.choose` in `step` or `descent`.
-/

namespace LogicUnity.CrossRepo.PaUseGentzenDescent

open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon
open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder

/-! ## Section 1: Pure `ε₀` Subgrammar, Hessenberg Natural Sum `nsum`, and `expTower` -/

/-- Pure Cantor-normal-form codes (no `.eps` anywhere). -/
def belowEps0 : Code → Bool
  | .zero => true
  | .eps _ => false
  | .node e _ r => belowEps0 e && belowEps0 r

/-- A valid code in the `ε₀` subgrammar. -/
def Good0 (c : Code) : Prop :=
  valid c = true ∧ belowEps0 c = true

theorem good0_zero : Good0 .zero := ⟨rfl, rfl⟩

theorem good0_one : Good0 oneCode := ⟨oneCode_valid, rfl⟩

theorem belowEps0_not_isAtom {c : Code} (h : belowEps0 c = true) : c.isAtom = false := by
  cases c with
  | zero => rfl
  | eps _ => simp [belowEps0] at h
  | node _ _ _ => rfl

theorem power_eq_node_of_belowEps0 {c : Code} (h : belowEps0 c = true) :
    power c = .node c 1 .zero := by
  cases c with
  | zero => rfl
  | eps _ => simp [belowEps0] at h
  | node _ _ _ => rfl

theorem belowEps0_less_eps0 : ∀ {c : Code}, belowEps0 c = true → less c (.eps .zero) = true
  | .zero, _ => by simp [less]
  | .eps _, h => by simp [belowEps0] at h
  | .node e _ _, h => by
    have he : belowEps0 e = true := (Bool.and_eq_true _ _).mp h |>.1
    simpa [less] using belowEps0_less_eps0 he

theorem good0_node_iff {e r : Code} {n : ℕ} :
    Good0 (.node e n r) ↔
      Good0 e ∧ Good0 r ∧ 0 < n ∧ less r (power e) = true := by
  constructor
  · rintro ⟨hv, hb⟩
    obtain ⟨he, hr, hn, hlt, _⟩ := valid_node_iff.mp hv
    obtain ⟨hbe, hbr⟩ := Bool.and_eq_true _ _ |>.mp hb
    exact ⟨⟨he, hbe⟩, ⟨hr, hbr⟩, hn, hlt⟩
  · rintro ⟨⟨he, hbe⟩, ⟨hr, hbr⟩, hn, hlt⟩
    refine ⟨valid_node_iff.mpr ⟨he, hr, hn, hlt, ?_⟩, ?_⟩
    · intro h
      have := belowEps0_not_isAtom hbe
      rw [h.1] at this
      exact Bool.noConfusion this
    · simp [belowEps0, hbe, hbr]

theorem power_good0 {c : Code} (hc : Good0 c) : Good0 (power c) := by
  rw [power_eq_node_of_belowEps0 hc.2]
  exact good0_node_iff.mpr ⟨hc, good0_zero, Nat.zero_lt_one, by simp [power_eq_node_of_belowEps0 hc.2, less]⟩

theorem lt_power_self_of_good0 {c : Code} (hc : Good0 c) : less c (power c) = true := by
  rw [power_eq_node_of_belowEps0 hc.2]
  cases c with
  | zero => simp [less]
  | eps _ => simp [Good0, belowEps0] at hc
  | node e n r =>
    have hlt : less e (.node e n r) = true := head_lt_node hc.1
    simp [less, hlt]

theorem lt_power_node_iff {e r c : Code} {n : ℕ} (h : Good0 (.node e n r)) (hc : Good0 c) :
    less (.node e n r) (power c) = true ↔ less e c = true := by
  obtain ⟨_, _, hn, _⟩ := good0_node_iff.mp h
  rw [power_eq_node_of_belowEps0 hc.2]
  simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (hlt | ⟨rfl, hnm | ⟨rfl, hr0⟩⟩)
    · exact hlt
    · omega
    · simp [less_zero_right] at hr0
  · exact Or.inl

theorem le_refl_code (a : Code) : le a a = true := by
  simp [le]

theorem le_trans_code {a b c : Code} (hab : le a b = true) (hbc : le b c = true) :
    le a c = true := by
  simp only [le, Bool.or_eq_true, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with h1 | rfl
  · rcases hbc with h2 | rfl
    · exact Or.inl (less_trans _ _ _ h1 h2)
    · exact Or.inl h1
  · exact hbc

theorem le_of_less_code {a b : Code} (h : less a b = true) : le a b = true := by
  simp [le, h]

/-- Hessenberg natural sum on pure Cantor-normal-form codes (`belowEps0`). -/
def nsum : Code → Code → Code
  | .zero, y => y
  | x, .zero => x
  | .eps i, y => plus (.eps i) y
  | x, .eps j => plus x (.eps j)
  | .node e n r, .node f m s =>
    if less e f then .node f m (nsum (.node e n r) s)
    else if e = f then .node e (n + m) (nsum r s)
    else .node e n (nsum r (.node f m s))
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals (simp_wf; try omega)

theorem nsum_zero_left (y : Code) : nsum .zero y = y := by
  cases y <;> simp [nsum]

theorem nsum_zero_right (x : Code) : nsum x .zero = x := by
  cases x <;> simp [nsum]

theorem nsum_ne_zero_left {x y : Code} (hx : x ≠ .zero) (hxb : belowEps0 x = true)
    (hyb : belowEps0 y = true) : nsum x y ≠ .zero := by
  cases x with
  | zero => exact absurd rfl hx
  | eps _ => simp [belowEps0] at hxb
  | node e n r =>
    cases y with
    | zero => simp [nsum]
    | eps _ => simp [belowEps0] at hyb
    | node f m s =>
      simp only [nsum]
      split_ifs <;> exact Code.noConfusion

theorem nsum_ne_zero_right {x y : Code} (hy : y ≠ .zero) (hxb : belowEps0 x = true)
    (hyb : belowEps0 y = true) : nsum x y ≠ .zero := by
  cases x with
  | zero => simpa [nsum_zero_left] using hy
  | eps _ => simp [belowEps0] at hxb
  | node e n r =>
    cases y with
    | zero => exact absurd rfl hy
    | eps _ => simp [belowEps0] at hyb
    | node f m s =>
      simp only [nsum]
      split_ifs <;> exact Code.noConfusion

theorem nsum_good0_and_bound :
    ∀ (x y : Code), Good0 x → Good0 y →
      Good0 (nsum x y) ∧
        ∀ c, Good0 c → less x (power c) = true → less y (power c) = true →
          less (nsum x y) (power c) = true := by
  intro x y hx hy
  match x, y with
  | .zero, y =>
    rw [nsum_zero_left]
    exact ⟨hy, fun _ _ _ hyc => hyc⟩
  | x, .zero =>
    rw [nsum_zero_right]
    exact ⟨hx, fun _ _ hxc _ => hxc⟩
  | .eps _, _ => simp [Good0, belowEps0] at hx
  | _, .eps _ => simp [Good0, belowEps0] at hy
  | .node e n r, .node f m s =>
    obtain ⟨he, hr, hn, hre⟩ := good0_node_iff.mp hx
    obtain ⟨hf, hs, hm, hsf⟩ := good0_node_iff.mp hy
    simp only [nsum]
    by_cases hef : less e f = true
    · simp only [hef, ↓reduceIte]
      have ⟨hgood, hbound⟩ := nsum_good0_and_bound (.node e n r) s hx hs
      have hltf : less (nsum (.node e n r) s) (power f) = true :=
        hbound f hf ((lt_power_node_iff hx hf).mpr hef) hsf
      have hres : Good0 (.node f m (nsum (.node e n r) s)) :=
        good0_node_iff.mpr ⟨hf, hgood, hm, hltf⟩
      refine ⟨hres, fun c hc _ hyc => ?_⟩
      exact (lt_power_node_iff hres hc).mpr ((lt_power_node_iff hy hc).mp hyc)
    · simp only [hef]
      by_cases heq : e = f
      · subst heq
        simp only [↓reduceIte, Bool.false_eq_true]
        have ⟨hgood, hbound⟩ := nsum_good0_and_bound r s hr hs
        have hlte : less (nsum r s) (power e) = true := hbound e he hre hsf
        have hres : Good0 (.node e (n + m) (nsum r s)) :=
          good0_node_iff.mpr ⟨he, hgood, by omega, hlte⟩
        refine ⟨hres, fun c hc hxc _ => ?_⟩
        exact (lt_power_node_iff hres hc).mpr ((lt_power_node_iff hx hc).mp hxc)
      · simp only [heq, ↓reduceIte, Bool.false_eq_true]
        have hfe : less f e = true := by
          rcases less_trichotomy e f he.1 hf.1 with h | h | h
          · exact absurd h hef
          · exact absurd h heq
          · exact h
        have ⟨hgood, hbound⟩ := nsum_good0_and_bound r (.node f m s) hr hy
        have hlte : less (nsum r (.node f m s)) (power e) = true :=
          hbound e he hre ((lt_power_node_iff hy he).mpr hfe)
        have hres : Good0 (.node e n (nsum r (.node f m s))) :=
          good0_node_iff.mpr ⟨he, hgood, hn, hlte⟩
        refine ⟨hres, fun c hc hxc _ => ?_⟩
        exact (lt_power_node_iff hres hc).mpr ((lt_power_node_iff hx hc).mp hxc)
termination_by x y => sizeOf x + sizeOf y
decreasing_by all_goals (simp_wf; try omega)

theorem nsum_good0 {x y : Code} (hx : Good0 x) (hy : Good0 y) : Good0 (nsum x y) :=
  (nsum_good0_and_bound x y hx hy).1

theorem nsum_lt_power {x y c : Code} (hx : Good0 x) (hy : Good0 y) (hc : Good0 c)
    (hxc : less x (power c) = true) (hyc : less y (power c) = true) :
    less (nsum x y) (power c) = true :=
  (nsum_good0_and_bound x y hx hy).2 c hc hxc hyc

theorem nsum_comm : ∀ {x y : Code}, Good0 x → Good0 y → nsum x y = nsum y x := by
  intro x y hx hy
  match x, y with
  | .zero, y => simp [nsum_zero_left, nsum_zero_right]
  | x, .zero => simp [nsum_zero_left, nsum_zero_right]
  | .eps _, _ => simp [Good0, belowEps0] at hx
  | _, .eps _ => simp [Good0, belowEps0] at hy
  | .node e n r, .node f m s =>
    obtain ⟨he, hr, _, _⟩ := good0_node_iff.mp hx
    obtain ⟨hf, hs, _, _⟩ := good0_node_iff.mp hy
    simp only [nsum]
    rcases less_trichotomy e f he.1 hf.1 with hef | rfl | hfe
    · have hfe' : less f e = false := less_asymm e f hef
      have hne : f ≠ e := fun h => by rw [h, less_irrefl] at hef; exact Bool.noConfusion hef
      simp only [hef, hfe', hne, ↓reduceIte, Bool.false_eq_true]
      rw [nsum_comm hx hs]
    · simp only [less_irrefl, Bool.false_eq_true, ↓reduceIte, Nat.add_comm n m]
      rw [nsum_comm hr hs]
    · have hef' : less e f = false := less_asymm f e hfe
      have hne : e ≠ f := fun h => by rw [h, less_irrefl] at hfe; exact Bool.noConfusion hfe
      simp only [hef', hfe, hne, ↓reduceIte, Bool.false_eq_true]
      rw [nsum_comm hr hy]
termination_by x y => sizeOf x + sizeOf y
decreasing_by all_goals (simp_wf; try omega)

theorem nsum_lt_right :
    ∀ {x y z : Code}, Good0 x → Good0 y → Good0 z → less y z = true →
      less (nsum x y) (nsum x z) = true := by
  intro x y z hx hy hz hyz
  match x, y, z with
  | .zero, y, z => simpa [nsum_zero_left] using hyz
  | _, _, .zero => simp [less_zero_right] at hyz
  | .eps _, _, _ => simp [Good0, belowEps0] at hx
  | _, .eps _, _ => simp [Good0, belowEps0] at hy
  | _, _, .eps _ => simp [Good0, belowEps0] at hz
  | .node e n r, .zero, .node g p t =>
    obtain ⟨he, hr, hn, hre⟩ := good0_node_iff.mp hx
    obtain ⟨hg, ht, hp, htg⟩ := good0_node_iff.mp hz
    rw [nsum_zero_right]
    simp only [nsum]
    rcases less_trichotomy e g he.1 hg.1 with heg | rfl | hge
    · simp [heg, less]
    · simp [less_irrefl, less]; omega
    · have heg' : less e g = false := less_asymm g e hge
      have hne : e ≠ g := fun h => by rw [h, less_irrefl] at hge; exact Bool.noConfusion hge
      have hsub := nsum_lt_right hr good0_zero hz (by simp [less])
      rw [nsum_zero_right] at hsub
      simp [heg', hne, less, hsub]
  | .node e n r, .node f m s, .node g p t =>
    obtain ⟨he, hr, hn, hre⟩ := good0_node_iff.mp hx
    obtain ⟨hf, hs, hm, hsf⟩ := good0_node_iff.mp hy
    obtain ⟨hg, ht, hp, htg⟩ := good0_node_iff.mp hz
    simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hyz
    simp only [nsum]
    rcases less_trichotomy e f he.1 hf.1 with hef | rfl | hfe
    · have heg : less e g = true := by
        rcases hyz with hfg | ⟨rfl, _⟩
        · exact less_trans e f g hef hfg
        · exact hef
      simp only [hef, heg, ↓reduceIte, less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases hyz with hfg | ⟨rfl, hmp | ⟨rfl, hst⟩⟩
      · exact Or.inl hfg
      · exact Or.inr ⟨rfl, Or.inl hmp⟩
      · exact Or.inr ⟨rfl, Or.inr ⟨rfl, nsum_lt_right hx hs ht hst⟩⟩
    · simp only [less_irrefl, Bool.false_eq_true, ↓reduceIte]
      rcases hyz with heg | ⟨rfl, hmp | ⟨rfl, hst⟩⟩
      · simp [heg, less]
      · simp [less_irrefl, less]; omega
      · simp [less_irrefl, less, nsum_lt_right hr hs ht hst]
    · have hef' : less e f = false := less_asymm f e hfe
      have hnef : e ≠ f := fun h => by rw [h, less_irrefl] at hfe; exact Bool.noConfusion hfe
      simp only [hef', hnef, Bool.false_eq_true, ↓reduceIte]
      rcases less_trichotomy e g he.1 hg.1 with heg | rfl | hge
      · simp [heg, less]
      · simp [less_irrefl, less]; omega
      · have heg' : less e g = false := less_asymm g e hge
        have hneg : e ≠ g := fun h => by rw [h, less_irrefl] at hge; exact Bool.noConfusion hge
        have hyz' : less (.node f m s) (.node g p t) = true := by
          simp only [less, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact hyz
        simp [heg', hneg, less, nsum_lt_right hr hy hz hyz']
termination_by x y z => sizeOf x + sizeOf y + sizeOf z
decreasing_by all_goals (simp_wf; try omega)

theorem nsum_lt_left {x y z : Code} (hx : Good0 x) (hy : Good0 y) (hz : Good0 z)
    (hxy : less x y = true) : less (nsum x z) (nsum y z) = true := by
  rw [nsum_comm hx hz, nsum_comm hy hz]
  exact nsum_lt_right hz hx hy hxy

theorem nsum_le_right {x y z : Code} (hx : Good0 x) (hy : Good0 y) (hz : Good0 z)
    (hyz : le y z = true) : le (nsum x y) (nsum x z) = true := by
  simp only [le, Bool.or_eq_true, decide_eq_true_eq] at hyz ⊢
  rcases hyz with h | rfl
  · exact Or.inl (nsum_lt_right hx hy hz h)
  · exact Or.inr rfl

theorem nsum_le_left {x y z : Code} (hx : Good0 x) (hy : Good0 y) (hz : Good0 z)
    (hxy : le x y = true) : le (nsum x z) (nsum y z) = true := by
  rw [nsum_comm hx hz, nsum_comm hy hz]
  exact nsum_le_right hz hx hy hxy

theorem nsum_le_both {x₁ x₂ y₁ y₂ : Code}
    (hx₁ : Good0 x₁) (hx₂ : Good0 x₂) (hy₁ : Good0 y₁) (hy₂ : Good0 y₂)
    (hx : le x₁ x₂ = true) (hy : le y₁ y₂ = true) :
    le (nsum x₁ y₁) (nsum x₂ y₂) = true :=
  le_trans_code (nsum_le_left hx₁ hx₂ hy₁ hx) (nsum_le_right hx₂ hy₁ hy₂ hy)

theorem lt_nsum_right {x y : Code} (hx : Good0 x) (hy : Good0 y) (hx0 : x ≠ .zero) :
    less y (nsum x y) = true := by
  have h0x : less .zero x = true := by cases x <;> simp [less] at hx0 ⊢
  simpa [nsum_zero_left] using nsum_lt_left good0_zero hx hy h0x

theorem lt_nsum_left {x y : Code} (hx : Good0 x) (hy : Good0 y) (hy0 : y ≠ .zero) :
    less x (nsum x y) = true := by
  rw [nsum_comm hx hy]
  exact lt_nsum_right hy hx hy0

theorem lt_nsum_one {x : Code} (hx : Good0 x) : less x (nsum x oneCode) = true :=
  lt_nsum_left hx good0_one Code.noConfusion

theorem nsum_power_lt_power {a b c : Code} (ha : Good0 a) (hb : Good0 b) (hc : Good0 c)
    (hac : less a c = true) (hbc : less b c = true) :
    less (nsum (power a) (power b)) (power c) = true :=
  nsum_lt_power (power_good0 ha) (power_good0 hb) hc
    (by rwa [less_power_power]) (by rwa [less_power_power])

theorem nsum_power_lt_power_nsum {a b : Code} (ha : Good0 a) (hb : Good0 b)
    (ha0 : a ≠ .zero) (hb0 : b ≠ .zero) :
    less (nsum (power a) (power b)) (power (nsum a b)) = true :=
  nsum_power_lt_power ha hb (nsum_good0 ha hb)
    (lt_nsum_left ha hb hb0) (lt_nsum_right ha hb ha0)

/-- Iterated base-`ω` tower `expTower k c = ω^(ω^(...^c))`. -/
def expTower : ℕ → Code → Code
  | 0, c => c
  | k + 1, c => power (expTower k c)

theorem expTower_good0 {c : Code} (hc : Good0 c) : ∀ k, Good0 (expTower k c)
  | 0 => hc
  | k + 1 => power_good0 (expTower_good0 hc k)

theorem expTower_ne_zero {c : Code} (hc : c ≠ .zero) : ∀ k, expTower k c ≠ .zero
  | 0 => hc
  | _ + 1 => power_ne_zero _

theorem expTower_strictMono {a b : Code} (hab : less a b = true) :
    ∀ k, less (expTower k a) (expTower k b) = true
  | 0 => hab
  | k + 1 => by simpa [expTower, less_power_power] using expTower_strictMono hab k

theorem expTower_le {a b : Code} (hab : le a b = true) (k : ℕ) :
    le (expTower k a) (expTower k b) = true := by
  simp only [le, Bool.or_eq_true, decide_eq_true_eq] at hab ⊢
  rcases hab with h | rfl
  · exact Or.inl (expTower_strictMono h k)
  · exact Or.inr rfl

theorem expTower_add (m n : ℕ) (c : Code) :
    expTower (m + n) c = expTower m (expTower n c) := by
  induction m with
  | zero => simp [expTower]
  | succ m ih => simp [Nat.succ_add, expTower, ih]

/-- Repeated natural sum `n · b`. -/
def nsumRep : ℕ → Code → Code
  | 0, _ => .zero
  | n + 1, b => nsum (nsumRep n b) b

theorem nsumRep_good0 {b : Code} (hb : Good0 b) : ∀ n, Good0 (nsumRep n b)
  | 0 => good0_zero
  | n + 1 => nsum_good0 (nsumRep_good0 hb n) hb

theorem nsumRep_lt_power {b c : Code} (hb : Good0 b) (hc : Good0 c)
    (hbc : less b (power c) = true) : ∀ n, less (nsumRep n b) (power c) = true
  | 0 => by rw [nsumRep, power_eq_node_of_belowEps0 hc.2]; simp [less]
  | n + 1 => nsum_lt_power (nsumRep_good0 hb n) hb hc (nsumRep_lt_power hb hc hbc n) hbc

theorem oneCode_lt_power_of_ne_zero {c : Code} (hc : Good0 c) (hc0 : c ≠ .zero) :
    less oneCode (power c) = true := by
  rw [power_eq_node_of_belowEps0 hc.2]
  have h0c : less .zero c = true := by cases c <;> simp [less] at hc0 ⊢
  simp [oneCode, less, h0c]

theorem natCode_lt_power_of_ne_zero {c : Code} (hc : Good0 c) (hc0 : c ≠ .zero) (n : ℕ) :
    less (nsumRep n oneCode) (power c) = true :=
  nsumRep_lt_power good0_one hc (oneCode_lt_power_of_ne_zero hc hc0) n

/-! ## Section 2: Peano Arithmetic Terms, Formulas, and de Bruijn Parallel Substitution -/

inductive Term : Type
  | var (n : ℕ)
  | zero
  | succ (t : Term)
  | add (t₁ t₂ : Term)
  | mul (t₁ t₂ : Term)
  deriving DecidableEq

def numeral : ℕ → Term
  | 0 => .zero
  | n + 1 => .succ (numeral n)

def evalT (env : ℕ → ℕ) : Term → ℕ
  | .var n => env n
  | .zero => 0
  | .succ t => evalT env t + 1
  | .add t₁ t₂ => evalT env t₁ + evalT env t₂
  | .mul t₁ t₂ => evalT env t₁ * evalT env t₂

def evalClosed (t : Term) : ℕ := evalT (fun _ => 0) t

theorem evalT_numeral (env : ℕ → ℕ) : ∀ n, evalT env (numeral n) = n
  | 0 => rfl
  | n + 1 => by simp [numeral, evalT, evalT_numeral env n]

def isClosedT (bound : ℕ) : Term → Bool
  | .var n => decide (n < bound)
  | .zero => true
  | .succ t => isClosedT bound t
  | .add t₁ t₂ => isClosedT bound t₁ && isClosedT bound t₂
  | .mul t₁ t₂ => isClosedT bound t₁ && isClosedT bound t₂

def hasFreeVarT (k : ℕ) : Term → Bool
  | .var n => decide (n = k)
  | .zero => false
  | .succ t => hasFreeVarT k t
  | .add t₁ t₂ => hasFreeVarT k t₁ || hasFreeVarT k t₂
  | .mul t₁ t₂ => hasFreeVarT k t₁ || hasFreeVarT k t₂

def mapVarT (σ : ℕ → Term) : Term → Term
  | .var n => σ n
  | .zero => .zero
  | .succ t => .succ (mapVarT σ t)
  | .add t₁ t₂ => .add (mapVarT σ t₁) (mapVarT σ t₂)
  | .mul t₁ t₂ => .mul (mapVarT σ t₁) (mapVarT σ t₂)

def shiftSubst : ℕ → Term := fun n => .var (n + 1)

def shiftT (t : Term) : Term := mapVarT shiftSubst t

def liftSubst (σ : ℕ → Term) : ℕ → Term
  | 0 => .var 0
  | n + 1 => shiftT (σ n)

def singleSubst (u : Term) : ℕ → Term
  | 0 => u
  | n + 1 => .var n

def closeSubst : ℕ → Term := fun _ => .zero

def closeT (t : Term) : Term := mapVarT closeSubst t

def subst0T (u : Term) (t : Term) : Term := mapVarT (singleSubst u) t

theorem mapVarT_id : ∀ t, mapVarT Term.var t = t
  | .var _ => rfl
  | .zero => rfl
  | .succ t => by simp [mapVarT, mapVarT_id t]
  | .add t₁ t₂ => by simp [mapVarT, mapVarT_id t₁, mapVarT_id t₂]
  | .mul t₁ t₂ => by simp [mapVarT, mapVarT_id t₁, mapVarT_id t₂]

theorem mapVarT_comp (σ τ : ℕ → Term) :
    ∀ t, mapVarT σ (mapVarT τ t) = mapVarT (fun n => mapVarT σ (τ n)) t
  | .var _ => rfl
  | .zero => rfl
  | .succ t => by simp [mapVarT, mapVarT_comp σ τ t]
  | .add t₁ t₂ => by simp [mapVarT, mapVarT_comp σ τ t₁, mapVarT_comp σ τ t₂]
  | .mul t₁ t₂ => by simp [mapVarT, mapVarT_comp σ τ t₁, mapVarT_comp σ τ t₂]

theorem mapVarT_ext {σ τ : ℕ → Term} (h : ∀ n, σ n = τ n) :
    ∀ t, mapVarT σ t = mapVarT τ t
  | .var n => h n
  | .zero => rfl
  | .succ t => by simp [mapVarT, mapVarT_ext h t]
  | .add t₁ t₂ => by simp [mapVarT, mapVarT_ext h t₁, mapVarT_ext h t₂]
  | .mul t₁ t₂ => by simp [mapVarT, mapVarT_ext h t₁, mapVarT_ext h t₂]

theorem evalT_mapVarT (env : ℕ → ℕ) (σ : ℕ → Term) :
    ∀ t, evalT env (mapVarT σ t) = evalT (fun n => evalT env (σ n)) t
  | .var _ => rfl
  | .zero => rfl
  | .succ t => by simp [mapVarT, evalT, evalT_mapVarT env σ t]
  | .add t₁ t₂ => by simp [mapVarT, evalT, evalT_mapVarT env σ t₁, evalT_mapVarT env σ t₂]
  | .mul t₁ t₂ => by simp [mapVarT, evalT, evalT_mapVarT env σ t₁, evalT_mapVarT env σ t₂]

theorem evalT_closed {t : Term} (ht : isClosedT 0 t = true) (env₁ env₂ : ℕ → ℕ) :
    evalT env₁ t = evalT env₂ t := by
  induction t with
  | var n => simp [isClosedT] at ht
  | zero => rfl
  | succ t ih => simp [evalT, ih ht]
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ht
    simp [evalT, ih₁ h1, ih₂ h2]
  | mul t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ht
    simp [evalT, ih₁ h1, ih₂ h2]

theorem mapVarT_of_closed {t : Term} (ht : isClosedT 0 t = true) (σ : ℕ → Term) :
    mapVarT σ t = t := by
  induction t with
  | var n => simp [isClosedT] at ht
  | zero => rfl
  | succ t ih => simp [mapVarT, ih ht]
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ht
    simp [mapVarT, ih₁ h1, ih₂ h2]
  | mul t₁ t₂ ih₁ ih₂ =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ht
    simp [mapVarT, ih₁ h1, ih₂ h2]

theorem isClosedT_closeT : ∀ t, isClosedT 0 (closeT t) = true
  | .var _ => rfl
  | .zero => rfl
  | .succ t => isClosedT_closeT t
  | .add t₁ t₂ => by
    show (isClosedT 0 (closeT t₁) && isClosedT 0 (closeT t₂)) = true
    rw [isClosedT_closeT t₁, isClosedT_closeT t₂]; rfl
  | .mul t₁ t₂ => by
    show (isClosedT 0 (closeT t₁) && isClosedT 0 (closeT t₂)) = true
    rw [isClosedT_closeT t₁, isClosedT_closeT t₂]; rfl

theorem isClosedT_numeral : ∀ n, isClosedT 0 (numeral n) = true
  | 0 => rfl
  | n + 1 => isClosedT_numeral n

theorem mapVarT_eq_of_not_hasFreeVarT {k : ℕ} {σ τ : ℕ → Term}
    (h : ∀ n, n ≠ k → σ n = τ n) :
    ∀ {t : Term}, hasFreeVarT k t = false → mapVarT σ t = mapVarT τ t
  | .var n, ht => h n (by simpa [hasFreeVarT] using ht)
  | .zero, _ => rfl
  | .succ t, ht => congrArg Term.succ (mapVarT_eq_of_not_hasFreeVarT h (t := t) ht)
  | .add t₁ t₂, ht => by
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp ht
    simp [mapVarT, mapVarT_eq_of_not_hasFreeVarT h h1, mapVarT_eq_of_not_hasFreeVarT h h2]
  | .mul t₁ t₂, ht => by
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp ht
    simp [mapVarT, mapVarT_eq_of_not_hasFreeVarT h h1, mapVarT_eq_of_not_hasFreeVarT h h2]

theorem isClosedT_of_subst_closed {k : ℕ} {u : Term} {t : Term} :
    isClosedT k (mapVarT (Nat.iterate liftSubst k (singleSubst u)) t) = true →
      hasFreeVarT k t = true → isClosedT k (Nat.iterate liftSubst k (singleSubst u) k) = true := by
  induction t with
  | var n =>
    intro ht hf
    have hnk : n = k := by simpa [hasFreeVarT] using hf
    subst hnk
    simpa [mapVarT] using ht
  | zero => intro _ hf; simp [hasFreeVarT] at hf
  | succ t ih => intro ht hf; exact ih ht hf
  | add t₁ t₂ ih1 ih2 =>
    intro ht hf
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ht
    rcases (Bool.or_eq_true _ _).mp hf with hf1 | hf2
    · exact ih1 h1 hf1
    · exact ih2 h2 hf2
  | mul t₁ t₂ ih1 ih2 =>
    intro ht hf
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp ht
    rcases (Bool.or_eq_true _ _).mp hf with hf1 | hf2
    · exact ih1 h1 hf1
    · exact ih2 h2 hf2

theorem isClosedT_shiftT {b : ℕ} {t : Term} :
    isClosedT (b + 1) (shiftT t) = true → isClosedT b t = true := by
  induction t with
  | var n => intro h; simp [shiftT, mapVarT, shiftSubst, isClosedT] at h ⊢; omega
  | zero => intro _; rfl
  | succ t ih => intro h; exact ih h
  | add t₁ t₂ ih1 ih2 =>
    intro h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    simp [isClosedT, ih1 h1, ih2 h2]
  | mul t₁ t₂ ih1 ih2 =>
    intro h
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    simp [isClosedT, ih1 h1, ih2 h2]

theorem iterate_liftSubst_at (σ : ℕ → Term) :
    ∀ k, (Nat.iterate liftSubst k σ) k = Nat.iterate shiftT k (σ 0)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', liftSubst, iterate_liftSubst_at σ k,
      Function.iterate_succ_apply']

theorem isClosedT_of_iterate_shiftT {t : Term} :
    ∀ {k : ℕ}, isClosedT k (Nat.iterate shiftT k t) = true → isClosedT 0 t = true
  | 0, h => h
  | k + 1, h => by
    rw [Function.iterate_succ_apply'] at h
    exact isClosedT_of_iterate_shiftT (isClosedT_shiftT h)

theorem iterate_liftSubst_eq_of_ne {σ τ : ℕ → Term} (h : ∀ n, n ≠ 0 → σ n = τ n) :
    ∀ k n, n ≠ k → (Nat.iterate liftSubst k σ) n = (Nat.iterate liftSubst k τ) n
  | 0, n, hne => h n hne
  | k + 1, 0, _ => by rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; rfl
  | k + 1, n + 1, hne => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [liftSubst]
    exact congrArg shiftT (iterate_liftSubst_eq_of_ne h k n (by omega))

/-- Tait one-sided formulas in negation normal form. -/
inductive Formula : Type
  | eq (t₁ t₂ : Term)
  | neq (t₁ t₂ : Term)
  | or (A B : Formula)
  | and (A B : Formula)
  | ex (A : Formula)
  | all (A : Formula)
  deriving DecidableEq

def neg : Formula → Formula
  | .eq t₁ t₂ => .neq t₁ t₂
  | .neq t₁ t₂ => .eq t₁ t₂
  | .or A B => .and (neg A) (neg B)
  | .and A B => .or (neg A) (neg B)
  | .ex A => .all (neg A)
  | .all A => .ex (neg A)

theorem neg_neg : ∀ A, neg (neg A) = A
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .or A B => by simp [neg, neg_neg A, neg_neg B]
  | .and A B => by simp [neg, neg_neg A, neg_neg B]
  | .ex A => by simp [neg, neg_neg A]
  | .all A => by simp [neg, neg_neg A]

def rank : Formula → ℕ
  | .eq _ _ => 0
  | .neq _ _ => 0
  | .or A B => max (rank A) (rank B) + 1
  | .and A B => max (rank A) (rank B) + 1
  | .ex A => rank A + 1
  | .all A => rank A + 1

theorem rank_neg : ∀ A, rank (neg A) = rank A
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .or A B => by simp [neg, rank, rank_neg A, rank_neg B]
  | .and A B => by simp [neg, rank, rank_neg A, rank_neg B]
  | .ex A => by simp [neg, rank, rank_neg A]
  | .all A => by simp [neg, rank, rank_neg A]

def isLiteral : Formula → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | _ => false

def evalLit (env : ℕ → ℕ) : Formula → Bool
  | .eq t₁ t₂ => decide (evalT env t₁ = evalT env t₂)
  | .neq t₁ t₂ => decide (evalT env t₁ ≠ evalT env t₂)
  | _ => false

def isClosedF (bound : ℕ) : Formula → Bool
  | .eq t₁ t₂ => isClosedT bound t₁ && isClosedT bound t₂
  | .neq t₁ t₂ => isClosedT bound t₁ && isClosedT bound t₂
  | .or A B => isClosedF bound A && isClosedF bound B
  | .and A B => isClosedF bound A && isClosedF bound B
  | .ex A => isClosedF (bound + 1) A
  | .all A => isClosedF (bound + 1) A

def hasFreeVarF (k : ℕ) : Formula → Bool
  | .eq t₁ t₂ => hasFreeVarT k t₁ || hasFreeVarT k t₂
  | .neq t₁ t₂ => hasFreeVarT k t₁ || hasFreeVarT k t₂
  | .or A B => hasFreeVarF k A || hasFreeVarF k B
  | .and A B => hasFreeVarF k A || hasFreeVarF k B
  | .ex A => hasFreeVarF (k + 1) A
  | .all A => hasFreeVarF (k + 1) A

def mapVarF (σ : ℕ → Term) : Formula → Formula
  | .eq t₁ t₂ => .eq (mapVarT σ t₁) (mapVarT σ t₂)
  | .neq t₁ t₂ => .neq (mapVarT σ t₁) (mapVarT σ t₂)
  | .or A B => .or (mapVarF σ A) (mapVarF σ B)
  | .and A B => .and (mapVarF σ A) (mapVarF σ B)
  | .ex A => .ex (mapVarF (liftSubst σ) A)
  | .all A => .all (mapVarF (liftSubst σ) A)

def shiftF (A : Formula) : Formula := mapVarF shiftSubst A
def closeF (A : Formula) : Formula := mapVarF closeSubst A
def subst0F (u : Term) (A : Formula) : Formula := mapVarF (singleSubst u) A

theorem rank_mapVarF (σ : ℕ → Term) : ∀ A, rank (mapVarF σ A) = rank A
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .or A B => by simp [mapVarF, rank, rank_mapVarF σ A, rank_mapVarF σ B]
  | .and A B => by simp [mapVarF, rank, rank_mapVarF σ A, rank_mapVarF σ B]
  | .ex A => by simp [mapVarF, rank, rank_mapVarF (liftSubst σ) A]
  | .all A => by simp [mapVarF, rank, rank_mapVarF (liftSubst σ) A]

theorem mapVarF_neg (σ : ℕ → Term) : ∀ A, mapVarF σ (neg A) = neg (mapVarF σ A)
  | .eq _ _ => rfl
  | .neq _ _ => rfl
  | .or A B => by simp [mapVarF, neg, mapVarF_neg σ A, mapVarF_neg σ B]
  | .and A B => by simp [mapVarF, neg, mapVarF_neg σ A, mapVarF_neg σ B]
  | .ex A => by simp [mapVarF, neg, mapVarF_neg (liftSubst σ) A]
  | .all A => by simp [mapVarF, neg, mapVarF_neg (liftSubst σ) A]

theorem mapVarF_ext {σ τ : ℕ → Term} (h : ∀ n, σ n = τ n) :
    ∀ A, mapVarF σ A = mapVarF τ A
  | .eq t₁ t₂ => by simp [mapVarF, mapVarT_ext h t₁, mapVarT_ext h t₂]
  | .neq t₁ t₂ => by simp [mapVarF, mapVarT_ext h t₁, mapVarT_ext h t₂]
  | .or A B => by simp [mapVarF, mapVarF_ext h A, mapVarF_ext h B]
  | .and A B => by simp [mapVarF, mapVarF_ext h A, mapVarF_ext h B]
  | .ex A => by
    simp only [mapVarF]
    have h' : ∀ n, liftSubst σ n = liftSubst τ n := by
      intro n; cases n with | zero => rfl | succ m => exact congrArg shiftT (h m)
    exact congrArg Formula.ex (mapVarF_ext h' A)
  | .all A => by
    simp only [mapVarF]
    have h' : ∀ n, liftSubst σ n = liftSubst τ n := by
      intro n; cases n with | zero => rfl | succ m => exact congrArg shiftT (h m)
    exact congrArg Formula.all (mapVarF_ext h' A)

theorem liftSubst_comp (σ τ : ℕ → Term) :
    ∀ n, liftSubst (fun m => mapVarT σ (τ m)) n = mapVarT (liftSubst σ) (liftSubst τ n)
  | 0 => rfl
  | n + 1 => by
    simp only [liftSubst, shiftT, mapVarT_comp]
    exact mapVarT_ext (fun _ => rfl) (τ n)

theorem mapVarF_comp (σ τ : ℕ → Term) :
    ∀ A, mapVarF σ (mapVarF τ A) = mapVarF (fun n => mapVarT σ (τ n)) A
  | .eq t₁ t₂ => by simp [mapVarF, mapVarT_comp]
  | .neq t₁ t₂ => by simp [mapVarF, mapVarT_comp]
  | .or A B => by simp [mapVarF, mapVarF_comp σ τ A, mapVarF_comp σ τ B]
  | .and A B => by simp [mapVarF, mapVarF_comp σ τ A, mapVarF_comp σ τ B]
  | .ex A => by
    simp only [mapVarF]
    rw [mapVarF_comp (liftSubst σ) (liftSubst τ) A]
    exact congrArg Formula.ex (mapVarF_ext (fun n => (liftSubst_comp σ τ n).symm) A)
  | .all A => by
    simp only [mapVarF]
    rw [mapVarF_comp (liftSubst σ) (liftSubst τ) A]
    exact congrArg Formula.all (mapVarF_ext (fun n => (liftSubst_comp σ τ n).symm) A)

theorem mapVarF_subst0F (σ : ℕ → Term) (u : Term) (A : Formula) :
    mapVarF σ (subst0F u A) = subst0F (mapVarT σ u) (mapVarF (liftSubst σ) A) := by
  simp only [subst0F, mapVarF_comp]
  refine mapVarF_ext (fun n => ?_) A
  cases n with
  | zero => rfl
  | succ m =>
    simp only [singleSubst, liftSubst, shiftT, mapVarT_comp]
    symm
    exact mapVarT_id (σ m)

theorem mapVarF_shiftF (σ : ℕ → Term) (A : Formula) :
    mapVarF (liftSubst σ) (shiftF A) = shiftF (mapVarF σ A) := by
  simp only [shiftF, mapVarF_comp]
  exact mapVarF_ext (fun _ => rfl) A

theorem subst0F_shiftF (u : Term) (A : Formula) : subst0F u (shiftF A) = A := by
  simp only [subst0F, shiftF, mapVarF_comp]
  have hid : ∀ B, mapVarF Term.var B = B := by
    intro B
    induction B with
    | eq t₁ t₂ => simp [mapVarF, mapVarT_id]
    | neq t₁ t₂ => simp [mapVarF, mapVarT_id]
    | or A B ihA ihB => simp [mapVarF, ihA, ihB]
    | and A B ihA ihB => simp [mapVarF, ihA, ihB]
    | ex A ih =>
      simp only [mapVarF]
      have hl : ∀ n, liftSubst Term.var n = Term.var n := by intro n; cases n <;> rfl
      rw [mapVarF_ext hl A, ih]
    | all A ih =>
      simp only [mapVarF]
      have hl : ∀ n, liftSubst Term.var n = Term.var n := by intro n; cases n <;> rfl
      rw [mapVarF_ext hl A, ih]
  have hcomp : ∀ n, mapVarT (singleSubst u) (shiftSubst n) = Term.var n := fun _ => rfl
  rw [mapVarF_ext hcomp A, hid A]

theorem mapVarF_of_closed {A : Formula} :
    ∀ {b : ℕ} {σ : ℕ → Term}, (∀ n < b, σ n = .var n) → isClosedF b A = true → mapVarF σ A = A := by
  induction A with
  | eq t₁ t₂ =>
    intro b σ hσ hcl
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hcl
    have ht : ∀ t, isClosedT b t = true → mapVarT σ t = t := by
      intro t ht
      induction t with
      | var n => exact hσ n (by simpa [isClosedT] using ht)
      | zero => rfl
      | succ t ih => simp [mapVarT, ih ht]
      | add s₁ s₂ ih₁ ih₂ =>
        obtain ⟨hs1, hs2⟩ := (Bool.and_eq_true _ _).mp ht
        simp [mapVarT, ih₁ hs1, ih₂ hs2]
      | mul s₁ s₂ ih₁ ih₂ =>
        obtain ⟨hs1, hs2⟩ := (Bool.and_eq_true _ _).mp ht
        simp [mapVarT, ih₁ hs1, ih₂ hs2]
    simp [mapVarF, ht t₁ h1, ht t₂ h2]
  | neq t₁ t₂ =>
    intro b σ hσ hcl
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hcl
    have ht : ∀ t, isClosedT b t = true → mapVarT σ t = t := by
      intro t ht
      induction t with
      | var n => exact hσ n (by simpa [isClosedT] using ht)
      | zero => rfl
      | succ t ih => simp [mapVarT, ih ht]
      | add s₁ s₂ ih₁ ih₂ =>
        obtain ⟨hs1, hs2⟩ := (Bool.and_eq_true _ _).mp ht
        simp [mapVarT, ih₁ hs1, ih₂ hs2]
      | mul s₁ s₂ ih₁ ih₂ =>
        obtain ⟨hs1, hs2⟩ := (Bool.and_eq_true _ _).mp ht
        simp [mapVarT, ih₁ hs1, ih₂ hs2]
    simp [mapVarF, ht t₁ h1, ht t₂ h2]
  | or A B ihA ihB =>
    intro b σ hσ hcl
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hcl
    simp [mapVarF, ihA hσ h1, ihB hσ h2]
  | and A B ihA ihB =>
    intro b σ hσ hcl
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hcl
    simp [mapVarF, ihA hσ h1, ihB hσ h2]
  | ex A ih =>
    intro b σ hσ hcl
    simp only [mapVarF]
    refine congrArg Formula.ex (ih (b := b + 1) ?_ hcl)
    intro n hn
    cases n with
    | zero => rfl
    | succ m => simp [liftSubst, hσ m (by omega), shiftT, mapVarT, shiftSubst]
  | all A ih =>
    intro b σ hσ hcl
    simp only [mapVarF]
    refine congrArg Formula.all (ih (b := b + 1) ?_ hcl)
    intro n hn
    cases n with
    | zero => rfl
    | succ m => simp [liftSubst, hσ m (by omega), shiftT, mapVarT, shiftSubst]

theorem mapVarF_of_closed0 {A : Formula} (hA : isClosedF 0 A = true) (σ : ℕ → Term) :
    mapVarF σ A = A :=
  mapVarF_of_closed (b := 0) (fun _ h => absurd h (Nat.not_lt_zero _)) hA

theorem isClosedF_mapVarF_close :
    ∀ {b : ℕ} (A : Formula), isClosedF b (mapVarF (Nat.iterate liftSubst b closeSubst) A) = true := by
  intro b A
  induction A generalizing b with
  | eq t₁ t₂ =>
    have ht : ∀ t, isClosedT b (mapVarT (Nat.iterate liftSubst b closeSubst) t) = true := by
      intro t
      induction t with
      | var n =>
        simp only [mapVarT]
        induction b generalizing n with
        | zero => rfl
        | succ b ih =>
          rw [Function.iterate_succ_apply']
          cases n with
          | zero => simp [liftSubst, isClosedT]
          | succ m =>
            simp only [liftSubst]
            have h := ih m
            clear ih
            generalize (Nat.iterate liftSubst b closeSubst m) = s at h ⊢
            induction s with
            | var k => simp [shiftT, mapVarT, shiftSubst, isClosedT] at h ⊢; omega
            | zero => rfl
            | succ s ihs => exact ihs h
            | add s₁ s₂ ih1 ih2 =>
              obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
              have a1 := ih1 h1; have a2 := ih2 h2
              simp [shiftT, mapVarT, isClosedT] at a1 a2 ⊢; exact ⟨a1, a2⟩
            | mul s₁ s₂ ih1 ih2 =>
              obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
              have a1 := ih1 h1; have a2 := ih2 h2
              simp [shiftT, mapVarT, isClosedT] at a1 a2 ⊢; exact ⟨a1, a2⟩
      | zero => rfl
      | succ t ih => exact ih
      | add s₁ s₂ ih1 ih2 => simp [mapVarT, isClosedT, ih1, ih2]
      | mul s₁ s₂ ih1 ih2 => simp [mapVarT, isClosedT, ih1, ih2]
    simp [mapVarF, isClosedF, ht t₁, ht t₂]
  | neq t₁ t₂ =>
    have ht : ∀ t, isClosedT b (mapVarT (Nat.iterate liftSubst b closeSubst) t) = true := by
      intro t
      induction t with
      | var n =>
        simp only [mapVarT]
        induction b generalizing n with
        | zero => rfl
        | succ b ih =>
          rw [Function.iterate_succ_apply']
          cases n with
          | zero => simp [liftSubst, isClosedT]
          | succ m =>
            simp only [liftSubst]
            have h := ih m
            clear ih
            generalize (Nat.iterate liftSubst b closeSubst m) = s at h ⊢
            induction s with
            | var k => simp [shiftT, mapVarT, shiftSubst, isClosedT] at h ⊢; omega
            | zero => rfl
            | succ s ihs => exact ihs h
            | add s₁ s₂ ih1 ih2 =>
              obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
              have a1 := ih1 h1; have a2 := ih2 h2
              simp [shiftT, mapVarT, isClosedT] at a1 a2 ⊢; exact ⟨a1, a2⟩
            | mul s₁ s₂ ih1 ih2 =>
              obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
              have a1 := ih1 h1; have a2 := ih2 h2
              simp [shiftT, mapVarT, isClosedT] at a1 a2 ⊢; exact ⟨a1, a2⟩
      | zero => rfl
      | succ t ih => exact ih
      | add s₁ s₂ ih1 ih2 => simp [mapVarT, isClosedT, ih1, ih2]
      | mul s₁ s₂ ih1 ih2 => simp [mapVarT, isClosedT, ih1, ih2]
    simp [mapVarF, isClosedF, ht t₁, ht t₂]
  | or A B ihA ihB => simp [mapVarF, isClosedF, ihA (b := b), ihB (b := b)]
  | and A B ihA ihB => simp [mapVarF, isClosedF, ihA (b := b), ihB (b := b)]
  | ex A ih =>
    simpa [mapVarF, isClosedF, Function.iterate_succ_apply'] using ih (b := b + 1)
  | all A ih =>
    simpa [mapVarF, isClosedF, Function.iterate_succ_apply'] using ih (b := b + 1)

theorem isClosedF_closeF (A : Formula) : isClosedF 0 (closeF A) = true :=
  isClosedF_mapVarF_close (b := 0) A

theorem isClosedF_neg : ∀ {b : ℕ} (A : Formula), isClosedF b (neg A) = isClosedF b A
  | _, .eq _ _ => rfl
  | _, .neq _ _ => rfl
  | b, .or A B => by simp [neg, isClosedF, isClosedF_neg A, isClosedF_neg B]
  | b, .and A B => by simp [neg, isClosedF, isClosedF_neg A, isClosedF_neg B]
  | b, .ex A => by simp [neg, isClosedF, isClosedF_neg (b := b + 1) A]
  | b, .all A => by simp [neg, isClosedF, isClosedF_neg (b := b + 1) A]

theorem mapVarF_eq_of_not_hasFreeVarF {k : ℕ} {σ τ : ℕ → Term}
    (h : ∀ n, n ≠ k → σ n = τ n) :
    ∀ {A : Formula}, hasFreeVarF k A = false → mapVarF σ A = mapVarF τ A := by
  intro A
  induction A generalizing k σ τ with
  | eq t₁ t₂ =>
    intro hf
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hf
    simp [mapVarF, mapVarT_eq_of_not_hasFreeVarT h h1, mapVarT_eq_of_not_hasFreeVarT h h2]
  | neq t₁ t₂ =>
    intro hf
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hf
    simp [mapVarF, mapVarT_eq_of_not_hasFreeVarT h h1, mapVarT_eq_of_not_hasFreeVarT h h2]
  | or A B ihA ihB =>
    intro hf
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hf
    simp [mapVarF, ihA h h1, ihB h h2]
  | and A B ihA ihB =>
    intro hf
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp hf
    simp [mapVarF, ihA h h1, ihB h h2]
  | ex A ih =>
    intro hf
    simp only [mapVarF]
    refine congrArg Formula.ex (ih (k := k + 1) ?_ hf)
    intro n hne
    cases n with
    | zero => rfl
    | succ m => exact congrArg shiftT (h m (by omega))
  | all A ih =>
    intro hf
    simp only [mapVarF]
    refine congrArg Formula.all (ih (k := k + 1) ?_ hf)
    intro n hne
    cases n with
    | zero => rfl
    | succ m => exact congrArg shiftT (h m (by omega))

theorem subst0F_eq_zero_of_not_free {A : Formula} {t : Term} (hf : hasFreeVarF 0 A = false) :
    subst0F t A = subst0F .zero A :=
  mapVarF_eq_of_not_hasFreeVarF (k := 0) (fun n hne => by cases n <;> simp_all [singleSubst]) hf

theorem isClosedT_of_subst0F_closed_aux {u : Term} :
    ∀ {k : ℕ} {A : Formula},
      isClosedF k (mapVarF (Nat.iterate liftSubst k (singleSubst u)) A) = true →
      hasFreeVarF k A = true → isClosedT 0 u = true := by
  intro k A
  induction A generalizing k with
  | eq t₁ t₂ =>
    intro hcl hf
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hcl
    rcases (Bool.or_eq_true _ _).mp hf with hf1 | hf2
    · have := isClosedT_of_subst_closed h1 hf1
      rw [iterate_liftSubst_at] at this
      exact isClosedT_of_iterate_shiftT this
    · have := isClosedT_of_subst_closed h2 hf2
      rw [iterate_liftSubst_at] at this
      exact isClosedT_of_iterate_shiftT this
  | neq t₁ t₂ =>
    intro hcl hf
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hcl
    rcases (Bool.or_eq_true _ _).mp hf with hf1 | hf2
    · have := isClosedT_of_subst_closed h1 hf1
      rw [iterate_liftSubst_at] at this
      exact isClosedT_of_iterate_shiftT this
    · have := isClosedT_of_subst_closed h2 hf2
      rw [iterate_liftSubst_at] at this
      exact isClosedT_of_iterate_shiftT this
  | or A B ihA ihB =>
    intro hcl hf
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hcl
    rcases (Bool.or_eq_true _ _).mp hf with hf1 | hf2
    · exact ihA h1 hf1
    · exact ihB h2 hf2
  | and A B ihA ihB =>
    intro hcl hf
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hcl
    rcases (Bool.or_eq_true _ _).mp hf with hf1 | hf2
    · exact ihA h1 hf1
    · exact ihB h2 hf2
  | ex A ih =>
    intro hcl hf
    exact ih (k := k + 1) (by simpa [mapVarF, isClosedF, Function.iterate_succ_apply'] using hcl) hf
  | all A ih =>
    intro hcl hf
    exact ih (k := k + 1) (by simpa [mapVarF, isClosedF, Function.iterate_succ_apply'] using hcl) hf

/-- Key lemma: if `subst0F t A` is closed and `0` occurs free in `A`, then `t` is closed. -/
theorem isClosedT_of_subst0F_closed {A : Formula} {t : Term}
    (hcl : isClosedF 0 (subst0F t A) = true) (hf : hasFreeVarF 0 A = true) :
    isClosedT 0 t = true :=
  isClosedT_of_subst0F_closed_aux (k := 0) hcl hf

def ClosedSeq (Γ : List Formula) : Prop := ∀ A ∈ Γ, isClosedF 0 A = true

def isTrueLit (A : Formula) : Bool :=
  isLiteral A && isClosedF 0 A && evalLit (fun _ => 0) A

def isFalseLit (A : Formula) : Bool :=
  isLiteral A && isClosedF 0 A && !evalLit (fun _ => 0) A

theorem evalLit_closed {A : Formula} (hA : isClosedF 0 A = true) (env₁ env₂ : ℕ → ℕ) :
    evalLit env₁ A = evalLit env₂ A := by
  cases A with
  | eq t₁ t₂ =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hA
    simp [evalLit, evalT_closed h1 env₁ env₂, evalT_closed h2 env₁ env₂]
  | neq t₁ t₂ =>
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hA
    simp [evalLit, evalT_closed h1 env₁ env₂, evalT_closed h2 env₁ env₂]
  | _ => rfl

theorem evalLit_neg_of_isLiteral {A : Formula} (h : isLiteral A = true) (env : ℕ → ℕ) :
    evalLit env (neg A) = !evalLit env A := by
  cases A <;> simp [isLiteral, neg, evalLit] at h ⊢

theorem isFalseLit_neg_of_isTrueLit {A : Formula} (h : isTrueLit A = true) :
    isFalseLit (neg A) = true := by
  simp only [isTrueLit, isFalseLit, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  obtain ⟨⟨hl, hcl⟩, hev⟩ := h
  refine ⟨⟨by cases A <;> simp [isLiteral, neg] at hl ⊢, by rwa [isClosedF_neg]⟩, ?_⟩
  rw [evalLit_neg_of_isLiteral hl, hev]; rfl

theorem isTrueLit_neg_of_isFalseLit {A : Formula} (h : isFalseLit A = true) :
    isTrueLit (neg A) = true := by
  simp only [isTrueLit, isFalseLit, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  obtain ⟨⟨hl, hcl⟩, hev⟩ := h
  refine ⟨⟨by cases A <;> simp [isLiteral, neg] at hl ⊢, by rwa [isClosedF_neg]⟩, ?_⟩
  rw [evalLit_neg_of_isLiteral hl, hev]; rfl

theorem evalLit_false_of_isFalseLit {A : Formula} (h : isFalseLit A = true) (env : ℕ → ℕ) :
    evalLit env A = false := by
  simp only [isFalseLit, Bool.and_eq_true, Bool.not_eq_true'] at h
  rw [evalLit_closed h.1.2 env (fun _ => 0)]
  exact h.2

/-- Substitution replacing only variable `0` by `u` and keeping all `n + 1` unchanged. -/
def subst0Keep (u : Term) : ℕ → Term
  | 0 => u
  | n + 1 => .var (n + 1)

def subst0KeepF (u : Term) (A : Formula) : Formula := mapVarF (subst0Keep u) A

theorem mapVarT_singleSubst_subst0Keep_succ (w : Term) :
    ∀ t, mapVarT (singleSubst w) (mapVarT (subst0Keep (.succ (.var 0))) t) =
      mapVarT (singleSubst (.succ w)) t := by
  intro t
  rw [mapVarT_comp]
  refine mapVarT_ext (fun n => ?_) t
  cases n with
  | zero => rfl
  | succ m => rfl

theorem mapVarF_singleSubst_subst0Keep_succ (w : Term) (A : Formula) :
    subst0F w (subst0KeepF (.succ (.var 0)) A) = subst0F (.succ w) A := by
  simp only [subst0F, subst0KeepF, mapVarF_comp]
  refine mapVarF_ext (fun n => ?_) A
  cases n with
  | zero => rfl
  | succ m => rfl

theorem mapVarT_subst0Keep_shiftT (u : Term) :
    ∀ t, mapVarT (subst0Keep u) (shiftT t) = shiftT t := by
  intro t
  rw [shiftT, mapVarT_comp]
  exact mapVarT_ext (fun _ => rfl) t

theorem mapVarF_liftSubst_subst0Keep_succ (σ : ℕ → Term) (A : Formula) :
    mapVarF (liftSubst σ) (subst0KeepF (.succ (.var 0)) A) =
      subst0KeepF (.succ (.var 0)) (mapVarF (liftSubst σ) A) := by
  simp only [subst0KeepF, mapVarF_comp]
  refine mapVarF_ext (fun n => ?_) A
  cases n with
  | zero => rfl
  | succ m =>
    simp only [subst0Keep, liftSubst, mapVarT]
    symm
    exact mapVarT_subst0Keep_shiftT (.succ (.var 0)) (σ m)

theorem lt_power_self {x : Code} (hx : Good0 x) : less x (power x) = true := by
  cases x with
  | zero => simp [power, less]
  | eps _ => simp [Good0, belowEps0] at hx
  | node e n r =>
    rw [power_eq_node_of_belowEps0 hx.2]
    have he : less e (.node e n r) = true := head_lt_node hx.1
    simp [less, he]

/-! ## Section 3: Tait-Style Peano Arithmetic Calculus, Degree-Indexed Ordinal, and Structural Operations -/

/-- One-sided Tait sequent calculus for Peano Arithmetic.
    Built-in membership `hmem : F ∈ Γ` makes weakening admissible without changing ordinals.
    `ax` covers all universally valid arithmetic literal disjunctions (hence `x = x`, `S x ≠ 0`,
    Q/PA defining equations for `+`/`*`, atomic equality congruence, and `A, ¬A` for literals). -/
inductive Deriv : List Formula → Type
  | ax {Γ : List Formula}
      (h : ∀ env : ℕ → ℕ, ∃ A ∈ Γ, isLiteral A = true ∧ evalLit env A = true) :
      Deriv Γ
  | orR {Γ : List Formula} (A B : Formula) (hmem : Formula.or A B ∈ Γ)
      (d : Deriv (A :: B :: Γ)) : Deriv Γ
  | andR {Γ : List Formula} (A B : Formula) (hmem : Formula.and A B ∈ Γ)
      (d₁ : Deriv (A :: Γ)) (d₂ : Deriv (B :: Γ)) : Deriv Γ
  | exR {Γ : List Formula} (A : Formula) (t : Term) (hmem : Formula.ex A ∈ Γ)
      (d : Deriv (subst0F t A :: Γ)) : Deriv Γ
  | allR {Γ : List Formula} (A : Formula) (hmem : Formula.all A ∈ Γ)
      (d : Deriv (A :: Γ.map shiftF)) : Deriv Γ
  | ind {Γ : List Formula} (A : Formula) (t : Term) (hmem : subst0F t A ∈ Γ)
      (dBase : Deriv (subst0F .zero A :: Γ))
      (dStep : Deriv (neg A :: subst0KeepF (.succ (.var 0)) A :: Γ.map shiftF)) : Deriv Γ
  | cut {Γ : List Formula} (A : Formula)
      (d₁ : Deriv (A :: Γ)) (d₂ : Deriv (neg A :: Γ)) : Deriv Γ

/-- Gentzen 1938 local degree-indexed ordinal assignment into the `ε₀` fragment of
    `EffectiveSelfIndexedEpsilon.Code`. -/
def ord : {Γ : List Formula} → Deriv Γ → ℕ → Code
  | _, .ax _, _ => oneCode
  | _, .orR _ _ _ d, k => nsum (ord d k) oneCode
  | _, .andR _ _ _ d₁ d₂, k => nsum (nsum (ord d₁ k) (ord d₂ k)) oneCode
  | _, .exR _ _ _ d, k => nsum (ord d k) oneCode
  | _, .allR _ _ d, k => nsum (ord d k) oneCode
  | _, .ind A _ _ dBase dStep, k =>
      let c := max k (rank A + 1)
      expTower (c - k) (power (nsum (ord dBase c) (ord dStep c)))
  | _, .cut A d₁ d₂, k =>
      let m := max k (rank A + 1)
      expTower (m - k) (nsum (ord d₁ m) (ord d₂ m))

/-- Root Gentzen ordinal (degree `0`) of a derivation. -/
def gentzenOrd {Γ : List Formula} (d : Deriv Γ) : Code := ord d 0

theorem ord_good0 : ∀ {Γ} (d : Deriv Γ) (k : ℕ), Good0 (ord d k)
  | _, .ax _, _ => good0_one
  | _, .orR _ _ _ d, k => nsum_good0 (ord_good0 d k) good0_one
  | _, .andR _ _ _ d₁ d₂, k =>
      nsum_good0 (nsum_good0 (ord_good0 d₁ k) (ord_good0 d₂ k)) good0_one
  | _, .exR _ _ _ d, k => nsum_good0 (ord_good0 d k) good0_one
  | _, .allR _ _ d, k => nsum_good0 (ord_good0 d k) good0_one
  | _, .ind _ _ _ dBase dStep, _ =>
      expTower_good0 (power_good0 (nsum_good0 (ord_good0 dBase _) (ord_good0 dStep _))) _
  | _, .cut _ d₁ d₂, _ =>
      expTower_good0 (nsum_good0 (ord_good0 d₁ _) (ord_good0 d₂ _)) _

theorem ord_ne_zero : ∀ {Γ} (d : Deriv Γ) (k : ℕ), ord d k ≠ .zero
  | _, .ax _, _ => Code.noConfusion
  | _, .orR _ _ _ d, k => nsum_ne_zero_right Code.noConfusion (ord_good0 d k).2 good0_one.2
  | _, .andR _ _ _ d₁ d₂, k =>
      nsum_ne_zero_right Code.noConfusion
        (nsum_good0 (ord_good0 d₁ k) (ord_good0 d₂ k)).2 good0_one.2
  | _, .exR _ _ _ d, k => nsum_ne_zero_right Code.noConfusion (ord_good0 d k).2 good0_one.2
  | _, .allR _ _ d, k => nsum_ne_zero_right Code.noConfusion (ord_good0 d k).2 good0_one.2
  | _, .ind _ _ _ _ _, _ => expTower_ne_zero (power_ne_zero _) _
  | _, .cut _ d₁ d₂, _ =>
      expTower_ne_zero (nsum_ne_zero_left (ord_ne_zero d₁ _) (ord_good0 d₁ _).2 (ord_good0 d₂ _).2) _

theorem ord_le_power_succ : ∀ {Γ} (d : Deriv Γ) (k : ℕ),
    le (ord d k) (power (ord d (k + 1))) = true
  | _, .ax _, _ => by
      have h := lt_power_self good0_one
      simp [ord, le, h]
  | _, .orR _ _ _ d, k => by
      have ih := ord_le_power_succ d k
      have h1 : less (ord d k) (power (nsum (ord d (k + 1)) oneCode)) = true :=
        less_of_le_of_lt ih
          (by rw [less_power_power]; exact lt_nsum_one (ord_good0 d (k + 1)))
      have h2 : less oneCode (power (nsum (ord d (k + 1)) oneCode)) = true :=
        oneCode_lt_power_of_ne_zero (nsum_good0 (ord_good0 d (k + 1)) good0_one)
          (nsum_ne_zero_right Code.noConfusion (ord_good0 d (k + 1)).2 good0_one.2)
      have hlt := nsum_lt_power (ord_good0 d k) good0_one
        (nsum_good0 (ord_good0 d (k + 1)) good0_one) h1 h2
      simp [ord, le, hlt]
  | _, .andR _ _ _ d₁ d₂, k => by
      have ih₁ := ord_le_power_succ d₁ k
      have ih₂ := ord_le_power_succ d₂ k
      let S := nsum (nsum (ord d₁ (k + 1)) (ord d₂ (k + 1))) oneCode
      have hS : Good0 S := nsum_good0 (nsum_good0 (ord_good0 d₁ (k + 1)) (ord_good0 d₂ (k + 1))) good0_one
      have hS0 : S ≠ .zero := nsum_ne_zero_right Code.noConfusion
        (nsum_good0 (ord_good0 d₁ (k + 1)) (ord_good0 d₂ (k + 1))).2 good0_one.2
      have hd1 : less (ord d₁ (k + 1)) S = true :=
        less_trans _ _ _ (lt_nsum_left (ord_good0 d₁ (k + 1)) (ord_good0 d₂ (k + 1)) (ord_ne_zero d₂ (k + 1)))
          (lt_nsum_one (nsum_good0 (ord_good0 d₁ (k + 1)) (ord_good0 d₂ (k + 1))))
      have hd2 : less (ord d₂ (k + 1)) S = true :=
        less_trans _ _ _ (lt_nsum_right (ord_good0 d₁ (k + 1)) (ord_good0 d₂ (k + 1)) (ord_ne_zero d₁ (k + 1)))
          (lt_nsum_one (nsum_good0 (ord_good0 d₁ (k + 1)) (ord_good0 d₂ (k + 1))))
      have h1 : less (ord d₁ k) (power S) = true :=
        less_of_le_of_lt ih₁ (by rw [less_power_power]; exact hd1)
      have h2 : less (ord d₂ k) (power S) = true :=
        less_of_le_of_lt ih₂ (by rw [less_power_power]; exact hd2)
      have h12 : less (nsum (ord d₁ k) (ord d₂ k)) (power S) = true :=
        nsum_lt_power (ord_good0 d₁ k) (ord_good0 d₂ k) hS h1 h2
      have h123 : less (nsum (nsum (ord d₁ k) (ord d₂ k)) oneCode) (power S) = true :=
        nsum_lt_power (nsum_good0 (ord_good0 d₁ k) (ord_good0 d₂ k)) good0_one hS h12
          (oneCode_lt_power_of_ne_zero hS hS0)
      simp [ord, le, S, h123]
  | _, .exR _ _ _ d, k => by
      have ih := ord_le_power_succ d k
      have h1 : less (ord d k) (power (nsum (ord d (k + 1)) oneCode)) = true :=
        less_of_le_of_lt ih
          (by rw [less_power_power]; exact lt_nsum_one (ord_good0 d (k + 1)))
      have h2 : less oneCode (power (nsum (ord d (k + 1)) oneCode)) = true :=
        oneCode_lt_power_of_ne_zero (nsum_good0 (ord_good0 d (k + 1)) good0_one)
          (nsum_ne_zero_right Code.noConfusion (ord_good0 d (k + 1)).2 good0_one.2)
      have hlt := nsum_lt_power (ord_good0 d k) good0_one
        (nsum_good0 (ord_good0 d (k + 1)) good0_one) h1 h2
      simp [ord, le, hlt]
  | _, .allR _ _ d, k => by
      have ih := ord_le_power_succ d k
      have h1 : less (ord d k) (power (nsum (ord d (k + 1)) oneCode)) = true :=
        less_of_le_of_lt ih
          (by rw [less_power_power]; exact lt_nsum_one (ord_good0 d (k + 1)))
      have h2 : less oneCode (power (nsum (ord d (k + 1)) oneCode)) = true :=
        oneCode_lt_power_of_ne_zero (nsum_good0 (ord_good0 d (k + 1)) good0_one)
          (nsum_ne_zero_right Code.noConfusion (ord_good0 d (k + 1)).2 good0_one.2)
      have hlt := nsum_lt_power (ord_good0 d k) good0_one
        (nsum_good0 (ord_good0 d (k + 1)) good0_one) h1 h2
      simp [ord, le, hlt]
  | _, .ind A _ _ dBase dStep, k => by
      simp only [ord]
      by_cases h : k + 1 ≤ rank A + 1
      · have h1 : max k (rank A + 1) = rank A + 1 := Nat.max_eq_right (by omega)
        have h2 : max (k + 1) (rank A + 1) = rank A + 1 := Nat.max_eq_right h
        have hsub : rank A + 1 - k = (rank A + 1 - (k + 1)) + 1 := by omega
        rw [h1, h2, hsub, expTower]
        exact le_refl_code _
      · have h1 : max k (rank A + 1) = k := Nat.max_eq_left (by omega)
        have h2 : max (k + 1) (rank A + 1) = k + 1 := Nat.max_eq_left (by omega)
        rw [h1, h2, Nat.sub_self, Nat.sub_self, expTower, expTower]
        have ihB := ord_le_power_succ dBase k
        have ihS := ord_le_power_succ dStep k
        let S := nsum (ord dBase (k + 1)) (ord dStep (k + 1))
        have hS : Good0 S := nsum_good0 (ord_good0 dBase (k + 1)) (ord_good0 dStep (k + 1))
        have hB : less (ord dBase k) (power S) = true :=
          less_of_le_of_lt ihB (by rw [less_power_power]; exact lt_nsum_left (ord_good0 dBase (k + 1)) (ord_good0 dStep (k + 1)) (ord_ne_zero dStep (k + 1)))
        have hSt : less (ord dStep k) (power S) = true :=
          less_of_le_of_lt ihS (by rw [less_power_power]; exact lt_nsum_right (ord_good0 dBase (k + 1)) (ord_good0 dStep (k + 1)) (ord_ne_zero dBase (k + 1)))
        have hlt : less (nsum (ord dBase k) (ord dStep k)) (power S) = true :=
          nsum_lt_power (ord_good0 dBase k) (ord_good0 dStep k) hS hB hSt
        have hp : less (power (nsum (ord dBase k) (ord dStep k))) (power (power S)) = true := by
          rwa [less_power_power]
        simp [le, S, hp]
  | _, .cut A d₁ d₂, k => by
      simp only [ord]
      by_cases h : k + 1 ≤ rank A + 1
      · have h1 : max k (rank A + 1) = rank A + 1 := Nat.max_eq_right (by omega)
        have h2 : max (k + 1) (rank A + 1) = rank A + 1 := Nat.max_eq_right h
        have hsub : rank A + 1 - k = (rank A + 1 - (k + 1)) + 1 := by omega
        rw [h1, h2, hsub, expTower]
        exact le_refl_code _
      · have h1 : max k (rank A + 1) = k := Nat.max_eq_left (by omega)
        have h2 : max (k + 1) (rank A + 1) = k + 1 := Nat.max_eq_left (by omega)
        rw [h1, h2, Nat.sub_self, Nat.sub_self, expTower, expTower]
        have ih₁ := ord_le_power_succ d₁ k
        have ih₂ := ord_le_power_succ d₂ k
        let S := nsum (ord d₁ (k + 1)) (ord d₂ (k + 1))
        have hS : Good0 S := nsum_good0 (ord_good0 d₁ (k + 1)) (ord_good0 d₂ (k + 1))
        have h1' : less (ord d₁ k) (power S) = true :=
          less_of_le_of_lt ih₁ (by rw [less_power_power]; exact lt_nsum_left (ord_good0 d₁ (k + 1)) (ord_good0 d₂ (k + 1)) (ord_ne_zero d₂ (k + 1)))
        have h2' : less (ord d₂ k) (power S) = true :=
          less_of_le_of_lt ih₂ (by rw [less_power_power]; exact lt_nsum_right (ord_good0 d₁ (k + 1)) (ord_good0 d₂ (k + 1)) (ord_ne_zero d₁ (k + 1)))
        have hlt : less (nsum (ord d₁ k) (ord d₂ k)) (power S) = true :=
          nsum_lt_power (ord_good0 d₁ k) (ord_good0 d₂ k) hS h1' h2'
        simp [le, S, hlt]

theorem ord_le_expTower {Γ} (d : Deriv Γ) {k m : ℕ} (hkm : k ≤ m) :
    le (ord d k) (expTower (m - k) (ord d m)) = true := by
  induction m with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact le_refl_code _
  | succ m ih =>
    by_cases h : k = m + 1
    · subst h; rw [Nat.sub_self, expTower]; exact le_refl_code _
    · have hkm' : k ≤ m := by omega
      have h1 := ih hkm'
      have h2 := ord_le_power_succ d m
      have h3 : le (expTower (m - k) (ord d m)) (expTower (m - k) (power (ord d (m + 1)))) = true :=
        expTower_le h2 (m - k)
      have h4 : expTower (m - k) (power (ord d (m + 1))) = expTower (m + 1 - k) (ord d (m + 1)) := by
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [hsub, expTower_add, expTower, expTower]
      rw [h4] at h3
      exact le_trans_code h1 h3

/-- Weakening is admissible and preserves `ord` identically. -/
def wkD {Γ Δ : List Formula} (hsub : ∀ A ∈ Γ, A ∈ Δ) : Deriv Γ → Deriv Δ
  | .ax h => .ax (fun env =>
      let ⟨A, hA, hl, hv⟩ := h env
      ⟨A, hsub A hA, hl, hv⟩)
  | .orR A B hmem d => .orR A B (hsub _ hmem)
      (wkD (fun X hX => by
        simp only [List.mem_cons] at hX ⊢
        rcases hX with rfl | rfl | hX
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (hsub X hX))) d)
  | .andR A B hmem d₁ d₂ => .andR A B (hsub _ hmem)
      (wkD (fun X hX => by
        simp only [List.mem_cons] at hX ⊢
        rcases hX with rfl | hX
        · exact Or.inl rfl
        · exact Or.inr (hsub X hX)) d₁)
      (wkD (fun X hX => by
        simp only [List.mem_cons] at hX ⊢
        rcases hX with rfl | hX
        · exact Or.inl rfl
        · exact Or.inr (hsub X hX)) d₂)
  | .exR A t hmem d => .exR A t (hsub _ hmem)
      (wkD (fun X hX => by
        simp only [List.mem_cons] at hX ⊢
        rcases hX with rfl | hX
        · exact Or.inl rfl
        · exact Or.inr (hsub X hX)) d)
  | .allR A hmem d => .allR A (hsub _ hmem)
      (wkD (fun X hX => by
        simp only [List.mem_cons, List.mem_map] at hX ⊢
        rcases hX with rfl | ⟨Y, hY, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨Y, hsub Y hY, rfl⟩) d)
  | .ind A t hmem dBase dStep => .ind A t (hsub _ hmem)
      (wkD (fun X hX => by
        simp only [List.mem_cons] at hX ⊢
        rcases hX with rfl | hX
        · exact Or.inl rfl
        · exact Or.inr (hsub X hX)) dBase)
      (wkD (fun X hX => by
        simp only [List.mem_cons, List.mem_map] at hX ⊢
        rcases hX with rfl | rfl | ⟨Y, hY, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨Y, hsub Y hY, rfl⟩)) dStep)
  | .cut A d₁ d₂ => .cut A
      (wkD (fun X hX => by
        simp only [List.mem_cons] at hX ⊢
        rcases hX with rfl | hX
        · exact Or.inl rfl
        · exact Or.inr (hsub X hX)) d₁)
      (wkD (fun X hX => by
        simp only [List.mem_cons] at hX ⊢
        rcases hX with rfl | hX
        · exact Or.inl rfl
        · exact Or.inr (hsub X hX)) d₂)

theorem ord_wkD {Γ Δ : List Formula} (hsub : ∀ A ∈ Γ, A ∈ Δ) :
    ∀ (d : Deriv Γ) (k : ℕ), ord (wkD hsub d) k = ord d k
  | .ax _, _ => rfl
  | .orR _ _ _ d, k => by simp [wkD, ord, ord_wkD _ d k]
  | .andR _ _ _ d₁ d₂, k => by simp [wkD, ord, ord_wkD _ d₁ k, ord_wkD _ d₂ k]
  | .exR _ _ _ d, k => by simp [wkD, ord, ord_wkD _ d k]
  | .allR _ _ d, k => by simp [wkD, ord, ord_wkD _ d k]
  | .ind _ _ _ dBase dStep, k => by simp [wkD, ord, ord_wkD _ dBase _, ord_wkD _ dStep _]
  | .cut _ d₁ d₂, k => by simp [wkD, ord, ord_wkD _ d₁ _, ord_wkD _ d₂ _]

theorem isLiteral_mapVarF (σ : ℕ → Term) (A : Formula) :
    isLiteral (mapVarF σ A) = isLiteral A := by
  cases A <;> rfl

theorem evalLit_mapVarF (env : ℕ → ℕ) (σ : ℕ → Term) (A : Formula) :
    evalLit env (mapVarF σ A) = evalLit (fun n => evalT env (σ n)) A := by
  cases A with
  | eq t₁ t₂ => simp [mapVarF, evalLit, evalT_mapVarT]
  | neq t₁ t₂ => simp [mapVarF, evalLit, evalT_mapVarT]
  | _ => rfl

theorem ord_eq_rec {Γ Δ : List Formula} (h : Γ = Δ) (d : Deriv Γ) (k : ℕ) :
    ord (h ▸ d) k = ord d k := by
  subst h; rfl

/-- Parallel term substitution on derivations; preserves `ord` identically. -/
def mapVarD (σ : ℕ → Term) : {Γ : List Formula} → Deriv Γ → Deriv (Γ.map (mapVarF σ))
  | _, .ax h => .ax (fun env =>
      let ⟨A, hA, hl, hv⟩ := h (fun n => evalT env (σ n))
      ⟨mapVarF σ A, List.mem_map_of_mem hA,
        by rw [isLiteral_mapVarF]; exact hl,
        by rw [evalLit_mapVarF]; exact hv⟩)
  | _, .orR A B hmem d =>
      .orR (mapVarF σ A) (mapVarF σ B) (List.mem_map_of_mem hmem) (mapVarD σ d)
  | _, .andR A B hmem d₁ d₂ =>
      .andR (mapVarF σ A) (mapVarF σ B) (List.mem_map_of_mem hmem) (mapVarD σ d₁) (mapVarD σ d₂)
  | Γ, .exR A t hmem d =>
      .exR (mapVarF (liftSubst σ) A) (mapVarT σ t) (List.mem_map_of_mem hmem)
        ((by simp only [List.map_cons, mapVarF_subst0F] :
            (subst0F t A :: Γ).map (mapVarF σ) =
              subst0F (mapVarT σ t) (mapVarF (liftSubst σ) A) :: Γ.map (mapVarF σ)) ▸
          mapVarD σ d)
  | Γ, .allR A hmem d =>
      .allR (mapVarF (liftSubst σ) A) (List.mem_map_of_mem hmem)
        ((by
            simp only [List.map_cons, List.map_map]
            congr 1; apply List.map_congr_left; intro X _; exact mapVarF_shiftF σ X :
            (A :: List.map shiftF Γ).map (mapVarF (liftSubst σ)) =
              mapVarF (liftSubst σ) A :: List.map shiftF (List.map (mapVarF σ) Γ)) ▸
          mapVarD (liftSubst σ) d)
  | Γ, .ind A t hmem dBase dStep =>
      .ind (mapVarF (liftSubst σ) A) (mapVarT σ t)
        (by rw [← mapVarF_subst0F]; exact List.mem_map_of_mem hmem)
        ((by simp only [List.map_cons, mapVarF_subst0F, mapVarT] :
            (subst0F .zero A :: Γ).map (mapVarF σ) =
              subst0F .zero (mapVarF (liftSubst σ) A) :: Γ.map (mapVarF σ)) ▸
          mapVarD σ dBase)
        ((by
            simp only [List.map_cons, List.map_map, mapVarF_neg, mapVarF_liftSubst_subst0Keep_succ]
            congr 1; congr 1; apply List.map_congr_left; intro X _; exact mapVarF_shiftF σ X :
            (neg A :: subst0KeepF (.succ (.var 0)) A :: List.map shiftF Γ).map (mapVarF (liftSubst σ)) =
              neg (mapVarF (liftSubst σ) A) ::
                subst0KeepF (.succ (.var 0)) (mapVarF (liftSubst σ) A) ::
                List.map shiftF (List.map (mapVarF σ) Γ)) ▸
          mapVarD (liftSubst σ) dStep)
  | Γ, .cut A d₁ d₂ =>
      .cut (mapVarF σ A) (mapVarD σ d₁)
        ((by simp only [List.map_cons, mapVarF_neg] :
            (neg A :: Γ).map (mapVarF σ) = neg (mapVarF σ A) :: Γ.map (mapVarF σ)) ▸
          mapVarD σ d₂)

theorem ord_mapVarD : ∀ {Γ} (σ : ℕ → Term) (d : Deriv Γ) (k : ℕ),
    ord (mapVarD σ d) k = ord d k
  | _, _, .ax _, _ => rfl
  | _, σ, .orR _ _ _ d, k => congrArg (fun x => nsum x oneCode) (ord_mapVarD σ d k)
  | _, σ, .andR _ _ _ d₁ d₂, k =>
      congrArg (fun x => nsum x oneCode)
        (congrArg₂ nsum (ord_mapVarD σ d₁ k) (ord_mapVarD σ d₂ k))
  | _, σ, .exR _ _ _ d, k => by dsimp only [mapVarD, ord]; rw [ord_eq_rec, ord_mapVarD σ d k]
  | _, σ, .allR _ _ d, k => by dsimp only [mapVarD, ord]; rw [ord_eq_rec, ord_mapVarD (liftSubst σ) d k]
  | _, σ, .ind A _ _ dBase dStep, k => by
      dsimp only [mapVarD, ord]
      rw [rank_mapVarF, ord_eq_rec, ord_eq_rec, ord_mapVarD σ dBase, ord_mapVarD (liftSubst σ) dStep]
  | _, σ, .cut A d₁ d₂, k => by
      dsimp only [mapVarD, ord]
      rw [rank_mapVarF, ord_eq_rec]
      exact congrArg (expTower (max k (rank A + 1) - k))
        (congrArg₂ nsum (ord_mapVarD σ d₁ _) (ord_mapVarD σ d₂ _))

theorem map_closeF_eq_self {Γ : List Formula} (hΓ : ClosedSeq Γ) :
    Γ.map (mapVarF closeSubst) = Γ := by
  induction Γ with
  | nil => rfl
  | cons A Γ ih =>
    simp only [List.map_cons]
    rw [mapVarF_of_closed0 (hΓ A (List.Mem.head _)) closeSubst,
      ih (fun B hB => hΓ B (List.Mem.tail _ hB))]

/-- Closing all free variables of a derivation (mapping them to `0`) when the conclusion is closed. -/
def closeD {Γ : List Formula} (hΓ : ClosedSeq Γ) (d : Deriv Γ) : Deriv Γ :=
  map_closeF_eq_self hΓ ▸ mapVarD closeSubst d

theorem ord_closeD {Γ : List Formula} (hΓ : ClosedSeq Γ) (d : Deriv Γ) (k : ℕ) :
    ord (closeD hΓ d) k = ord d k := by
  unfold closeD
  rw [ord_eq_rec, ord_mapVarD]

theorem evalT_shiftT (env : ℕ → ℕ) (t : Term) :
    evalT env (shiftT t) = evalT (fun n => env (n + 1)) t := by
  simp [shiftT, evalT_mapVarT, shiftSubst, evalT]

theorem evalT_eq_of_subst_eq {σ τ : ℕ → Term} (heq : ∀ env n, evalT env (σ n) = evalT env (τ n))
    (env : ℕ → ℕ) (t : Term) :
    evalT env (mapVarT σ t) = evalT env (mapVarT τ t) := by
  rw [evalT_mapVarT, evalT_mapVarT]
  have hfn : (fun n => evalT env (σ n)) = (fun n => evalT env (τ n)) := funext (heq env)
  rw [hfn]

theorem liftSubst_evalT_eq {σ τ : ℕ → Term} (heq : ∀ env n, evalT env (σ n) = evalT env (τ n)) :
    ∀ env n, evalT env (liftSubst σ n) = evalT env (liftSubst τ n)
  | _, 0 => rfl
  | env, n + 1 => by simp [liftSubst, evalT_shiftT, heq]

theorem subst0F_var0_shiftF_mapVarF (σ : ℕ → Term) (A : Formula) :
    subst0F (.var 0) (mapVarF (liftSubst (fun n => shiftT (σ n))) A) =
      mapVarF (liftSubst σ) A := by
  simp only [subst0F, mapVarF_comp]
  refine mapVarF_ext (fun n => ?_) A
  cases n with
  | zero => rfl
  | succ m =>
    simp only [liftSubst, shiftT, mapVarT_comp]
    exact mapVarT_ext (fun _ => rfl) (σ m)

/-- Cut-free derivation of `¬A[σ], A[τ], Γ` whenever `σ` and `τ` evaluate identically under all environments. -/
def equivDerivGen : (A : Formula) → (σ τ : ℕ → Term) →
    (∀ env n, evalT env (σ n) = evalT env (τ n)) → (Γ : List Formula) →
    Deriv (neg (mapVarF σ A) :: mapVarF τ A :: Γ)
  | .eq t₁ t₂, σ, τ, heq, Γ =>
      .ax (fun env => by
        have h1 := evalT_eq_of_subst_eq heq env t₁
        have h2 := evalT_eq_of_subst_eq heq env t₂
        by_cases h : evalT env (mapVarT τ t₁) = evalT env (mapVarT τ t₂)
        · exact ⟨mapVarF τ (.eq t₁ t₂), List.Mem.tail _ (List.Mem.head _), rfl, by simp [mapVarF, evalLit, h]⟩
        · exact ⟨neg (mapVarF σ (.eq t₁ t₂)), List.Mem.head _, rfl, by simp [mapVarF, neg, evalLit, h1, h2, h]⟩)
  | .neq t₁ t₂, σ, τ, heq, Γ =>
      .ax (fun env => by
        have h1 := evalT_eq_of_subst_eq heq env t₁
        have h2 := evalT_eq_of_subst_eq heq env t₂
        by_cases h : evalT env (mapVarT τ t₁) = evalT env (mapVarT τ t₂)
        · exact ⟨neg (mapVarF σ (.neq t₁ t₂)), List.Mem.head _, rfl, by simp [mapVarF, neg, evalLit, h1, h2, h]⟩
        · exact ⟨mapVarF τ (.neq t₁ t₂), List.Mem.tail _ (List.Mem.head _), rfl, by simp [mapVarF, evalLit, h]⟩)
  | .or A B, σ, τ, heq, Γ =>
      .orR (mapVarF τ A) (mapVarF τ B) (List.Mem.tail _ (List.Mem.head _))
        (.andR (neg (mapVarF σ A)) (neg (mapVarF σ B))
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          (wkD (fun X hX => by
            simp only [List.mem_cons] at hX ⊢
            rcases hX with rfl | rfl | hX
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hX)))))
            (equivDerivGen A σ τ heq Γ))
          (wkD (fun X hX => by
            simp only [List.mem_cons] at hX ⊢
            rcases hX with rfl | rfl | hX
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hX)))))
            (equivDerivGen B σ τ heq Γ)))
  | .and A B, σ, τ, heq, Γ =>
      .orR (neg (mapVarF σ A)) (neg (mapVarF σ B)) (List.Mem.head _)
        (.andR (mapVarF τ A) (mapVarF τ B)
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
          (wkD (fun X hX => by
            simp only [List.mem_cons] at hX ⊢
            rcases hX with rfl | rfl | hX
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hX)))))
            (equivDerivGen A σ τ heq Γ))
          (wkD (fun X hX => by
            simp only [List.mem_cons] at hX ⊢
            rcases hX with rfl | rfl | hX
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hX)))))
            (equivDerivGen B σ τ heq Γ)))
  | .ex A, σ, τ, heq, Γ =>
      .allR (neg (mapVarF (liftSubst σ) A)) (List.Mem.head _)
        (let B := mapVarF (liftSubst (fun n => shiftT (τ n))) A
         have hmemB : Formula.ex B ∈
             neg (mapVarF (liftSubst σ) A) ::
               (neg (mapVarF σ (.ex A)) :: mapVarF τ (.ex A) :: Γ).map shiftF := by
           apply List.Mem.tail
           apply List.Mem.tail
           have hsh : shiftF (mapVarF τ (.ex A)) = Formula.ex B := by
             simp only [shiftF, mapVarF, mapVarF_comp, B]
             exact congrArg Formula.ex (mapVarF_ext (fun n => by
               cases n with
               | zero => rfl
               | succ m =>
                 simp only [liftSubst, shiftSubst, shiftT, mapVarT_comp]
                 exact mapVarT_ext (fun _ => rfl) (τ m)) A)
           rw [← hsh]
           exact List.Mem.head _
         .exR B (.var 0) hmemB
           (wkD (fun X hX => by
             simp only [List.mem_cons, List.map_cons] at hX ⊢
             rcases hX with rfl | rfl | hX
             · exact Or.inr (Or.inl rfl)
             · exact Or.inl (by simp only [B, subst0F_var0_shiftF_mapVarF])
             · exact Or.inr (Or.inr (Or.inr (Or.inr hX))))
             (equivDerivGen A (liftSubst σ) (liftSubst τ) (liftSubst_evalT_eq heq) (Γ.map shiftF))))
  | .all A, σ, τ, heq, Γ =>
      .allR (mapVarF (liftSubst τ) A) (List.Mem.tail _ (List.Mem.head _))
        (let B := neg (mapVarF (liftSubst (fun n => shiftT (σ n))) A)
         have hmemB : Formula.ex B ∈
             mapVarF (liftSubst τ) A ::
               (neg (mapVarF σ (.all A)) :: mapVarF τ (.all A) :: Γ).map shiftF := by
           apply List.Mem.tail
           have hsh : shiftF (neg (mapVarF σ (.all A))) = Formula.ex B := by
             simp only [shiftF, mapVarF, neg, mapVarF_neg, mapVarF_comp, B]
             congr 1; congr 1
             exact mapVarF_ext (fun n => by
               cases n with
               | zero => rfl
               | succ m =>
                 simp only [liftSubst, shiftSubst, shiftT, mapVarT_comp]
                 exact mapVarT_ext (fun _ => rfl) (σ m)) A
           rw [← hsh]
           exact List.Mem.head _
         .exR B (.var 0) hmemB
           (wkD (fun X hX => by
             simp only [List.mem_cons, List.map_cons] at hX ⊢
             rcases hX with rfl | rfl | hX
             · exact Or.inl (by simp only [B, subst0F, mapVarF_neg]; rw [← subst0F, subst0F_var0_shiftF_mapVarF])
             · exact Or.inr (Or.inl rfl)
             · exact Or.inr (Or.inr (Or.inr (Or.inr hX))))
             (equivDerivGen A (liftSubst σ) (liftSubst τ) (liftSubst_evalT_eq heq) (Γ.map shiftF))))

theorem ord_equivDerivGen_lt_power :
    ∀ (A : Formula) (σ τ : ℕ → Term) (heq : ∀ env n, evalT env (σ n) = evalT env (τ n))
      (Γ : List Formula) (k : ℕ) {c : Code}, Good0 c → c ≠ .zero →
      less (ord (equivDerivGen A σ τ heq Γ) k) (power c) = true
  | .eq _ _, _, _, _, _, _, _, hc, hc0 => oneCode_lt_power_of_ne_zero hc hc0
  | .neq _ _, _, _, _, _, _, _, hc, hc0 => oneCode_lt_power_of_ne_zero hc hc0
  | .or A B, σ, τ, heq, Γ, k, c, hc, hc0 => by
      dsimp only [equivDerivGen, ord]
      rw [ord_wkD, ord_wkD]
      have hA := ord_equivDerivGen_lt_power A σ τ heq Γ k hc hc0
      have hB := ord_equivDerivGen_lt_power B σ τ heq Γ k hc hc0
      have h1 := oneCode_lt_power_of_ne_zero hc hc0
      have hAB := nsum_lt_power (ord_good0 _ k) (ord_good0 _ k) hc hA hB
      have hAB1 := nsum_lt_power (nsum_good0 (ord_good0 _ k) (ord_good0 _ k)) good0_one hc hAB h1
      exact nsum_lt_power (nsum_good0 (nsum_good0 (ord_good0 _ k) (ord_good0 _ k)) good0_one) good0_one hc hAB1 h1
  | .and A B, σ, τ, heq, Γ, k, c, hc, hc0 => by
      dsimp only [equivDerivGen, ord]
      rw [ord_wkD, ord_wkD]
      have hA := ord_equivDerivGen_lt_power A σ τ heq Γ k hc hc0
      have hB := ord_equivDerivGen_lt_power B σ τ heq Γ k hc hc0
      have h1 := oneCode_lt_power_of_ne_zero hc hc0
      have hAB := nsum_lt_power (ord_good0 _ k) (ord_good0 _ k) hc hA hB
      have hAB1 := nsum_lt_power (nsum_good0 (ord_good0 _ k) (ord_good0 _ k)) good0_one hc hAB h1
      exact nsum_lt_power (nsum_good0 (nsum_good0 (ord_good0 _ k) (ord_good0 _ k)) good0_one) good0_one hc hAB1 h1
  | .ex A, σ, τ, heq, Γ, k, c, hc, hc0 => by
      dsimp only [equivDerivGen, ord]
      rw [ord_wkD]
      have hA := ord_equivDerivGen_lt_power A (liftSubst σ) (liftSubst τ) (liftSubst_evalT_eq heq) (Γ.map shiftF) k hc hc0
      have h1 := oneCode_lt_power_of_ne_zero hc hc0
      have hA1 := nsum_lt_power (ord_good0 _ k) good0_one hc hA h1
      exact nsum_lt_power (nsum_good0 (ord_good0 _ k) good0_one) good0_one hc hA1 h1
  | .all A, σ, τ, heq, Γ, k, c, hc, hc0 => by
      dsimp only [equivDerivGen, ord]
      rw [ord_wkD]
      have hA := ord_equivDerivGen_lt_power A (liftSubst σ) (liftSubst τ) (liftSubst_evalT_eq heq) (Γ.map shiftF) k hc hc0
      have h1 := oneCode_lt_power_of_ne_zero hc hc0
      have hA1 := nsum_lt_power (ord_good0 _ k) good0_one hc hA h1
      exact nsum_lt_power (nsum_good0 (ord_good0 _ k) good0_one) good0_one hc hA1 h1

/-- Specialized term-equivalence derivation for `¬A[t₁/0], A[t₂/0], Γ`. -/
def equivDeriv (A : Formula) (t₁ t₂ : Term) (heq : ∀ env, evalT env t₁ = evalT env t₂)
    (Γ : List Formula) : Deriv (neg (subst0F t₁ A) :: subst0F t₂ A :: Γ) :=
  equivDerivGen A (singleSubst t₁) (singleSubst t₂)
    (fun env n => by cases n with | zero => exact heq env | succ m => rfl) Γ

theorem ord_equivDeriv_lt_power (A : Formula) (t₁ t₂ : Term)
    (heq : ∀ env, evalT env t₁ = evalT env t₂) (Γ : List Formula) (k : ℕ)
    {c : Code} (hc : Good0 c) (hc0 : c ≠ .zero) :
    less (ord (equivDeriv A t₁ t₂ heq Γ) k) (power c) = true :=
  ord_equivDerivGen_lt_power A (singleSubst t₁) (singleSubst t₂) _ Γ k hc hc0

theorem map_subst0F_shiftF (u : Term) (Δ : List Formula) :
    (Δ.map shiftF).map (mapVarF (singleSubst u)) = Δ := by
  induction Δ with
  | nil => rfl
  | cons X Δ ih =>
    simp only [List.map_cons]
    exact congrArg₂ List.cons (subst0F_shiftF u X) ih

/-- Iterated unfolding of an induction rule up to numeral `m`. -/
def iterInd {Δ : List Formula} (A : Formula)
    (dBase : Deriv (subst0F .zero A :: Δ))
    (dStep : Deriv (neg A :: subst0KeepF (.succ (.var 0)) A :: Δ.map shiftF)) :
    (m : ℕ) → Deriv (subst0F (numeral m) A :: Δ)
  | 0 => dBase
  | m + 1 =>
      let prev := iterInd A dBase dStep m
      let prevW : Deriv (subst0F (numeral m) A :: subst0F (numeral (m + 1)) A :: Δ) :=
        wkD (fun X hX => by
          simp only [List.mem_cons] at hX ⊢
          rcases hX with rfl | hX
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hX)) prev
      let stepM : Deriv (neg (subst0F (numeral m) A) :: subst0F (numeral (m + 1)) A :: Δ) :=
        (by
          simp only [List.map_cons, mapVarF_neg]
          rw [map_subst0F_shiftF]
          exact congrArg₂ List.cons rfl
            (congrArg₂ List.cons (mapVarF_singleSubst_subst0Keep_succ (numeral m) A) rfl) :
            (neg A :: subst0KeepF (.succ (.var 0)) A :: Δ.map shiftF).map (mapVarF (singleSubst (numeral m))) =
              neg (subst0F (numeral m) A) :: subst0F (numeral (m + 1)) A :: Δ) ▸
          mapVarD (singleSubst (numeral m)) dStep
      .cut (subst0F (numeral m) A) prevW stepM

theorem ord_iterInd_lt_power {Δ : List Formula} (A : Formula)
    (dBase : Deriv (subst0F .zero A :: Δ))
    (dStep : Deriv (neg A :: subst0KeepF (.succ (.var 0)) A :: Δ.map shiftF))
    {c : ℕ} (hc : rank A + 1 ≤ c) :
    ∀ m : ℕ, less (ord (iterInd A dBase dStep m) c) (power (nsum (ord dBase c) (ord dStep c))) = true
  | 0 => by
      dsimp only [iterInd]
      have h1 : less (ord dBase c) (nsum (ord dBase c) (ord dStep c)) = true :=
        lt_nsum_left (ord_good0 dBase c) (ord_good0 dStep c) (ord_ne_zero dStep c)
      exact less_trans _ _ _ h1 (lt_power_self (nsum_good0 (ord_good0 dBase c) (ord_good0 dStep c)))
  | m + 1 => by
      dsimp only [iterInd, ord]
      have hr : rank (subst0F (numeral m) A) + 1 = rank A + 1 := by simp [subst0F, rank_mapVarF]
      have hmax : max c (rank (subst0F (numeral m) A) + 1) = c := Nat.max_eq_left (by omega)
      rw [hmax, Nat.sub_self, expTower, ord_wkD, ord_eq_rec, ord_mapVarD]
      have ih := ord_iterInd_lt_power A dBase dStep hc m
      have hStep : less (ord dStep c) (power (nsum (ord dBase c) (ord dStep c))) = true :=
        less_trans _ _ _
          (lt_nsum_right (ord_good0 dBase c) (ord_good0 dStep c) (ord_ne_zero dBase c))
          (lt_power_self (nsum_good0 (ord_good0 dBase c) (ord_good0 dStep c)))
      exact nsum_lt_power (ord_good0 _ c) (ord_good0 dStep c)
        (nsum_good0 (ord_good0 dBase c) (ord_good0 dStep c)) ih hStep

/-- Unfolding a closed induction instance `A[t/0]` strictly below `power (nsum ordBase ordStep)` at any `c ≥ rank A + 1`. -/
def unfoldInd {Δ : List Formula} (A : Formula) (t : Term)
    (hclosed : isClosedF 0 (subst0F t A) = true)
    (dBase : Deriv (subst0F .zero A :: Δ))
    (dStep : Deriv (neg A :: subst0KeepF (.succ (.var 0)) A :: Δ.map shiftF)) :
    Deriv (subst0F t A :: Δ) :=
  match hf : hasFreeVarF 0 A with
  | false =>
      (by rw [subst0F_eq_zero_of_not_free (t := t) hf] :
        subst0F .zero A :: Δ = subst0F t A :: Δ) ▸ dBase
  | true =>
      have ht : isClosedT 0 t = true := isClosedT_of_subst0F_closed hclosed hf
      let n := evalClosed t
      let it := iterInd A dBase dStep n
      let itW : Deriv (subst0F (numeral n) A :: subst0F t A :: Δ) :=
        wkD (fun X hX => by
          simp only [List.mem_cons] at hX ⊢
          rcases hX with rfl | hX
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hX)) it
      have heq : ∀ env, evalT env (numeral n) = evalT env t := fun env => by
        rw [evalT_numeral, evalT_closed ht env (fun _ => 0)]; rfl
      .cut (subst0F (numeral n) A) itW (equivDeriv A (numeral n) t heq Δ)

theorem ord_unfoldInd_lt_power {Δ : List Formula} (A : Formula) (t : Term)
    (hclosed : isClosedF 0 (subst0F t A) = true)
    (dBase : Deriv (subst0F .zero A :: Δ))
    (dStep : Deriv (neg A :: subst0KeepF (.succ (.var 0)) A :: Δ.map shiftF))
    {c : ℕ} (hc : rank A + 1 ≤ c) :
    less (ord (unfoldInd A t hclosed dBase dStep) c)
      (power (nsum (ord dBase c) (ord dStep c))) = true := by
  unfold unfoldInd
  split
  · rw [ord_eq_rec]
    exact less_trans _ _ _
      (lt_nsum_left (ord_good0 dBase c) (ord_good0 dStep c) (ord_ne_zero dStep c))
      (lt_power_self (nsum_good0 (ord_good0 dBase c) (ord_good0 dStep c)))
  · rename_i hf
    dsimp only [ord]
    have hr : rank (subst0F (numeral (evalClosed t)) A) + 1 = rank A + 1 := by
      simp [subst0F, rank_mapVarF]
    have hmax : max c (rank (subst0F (numeral (evalClosed t)) A) + 1) = c :=
      Nat.max_eq_left (by omega)
    rw [hmax, Nat.sub_self, expTower, ord_wkD]
    have ht : isClosedT 0 t = true := isClosedT_of_subst0F_closed hclosed hf
    have heq : ∀ env, evalT env (numeral (evalClosed t)) = evalT env t := fun env => by
      rw [evalT_numeral, evalT_closed ht env (fun _ => 0)]; rfl
    have h1 := ord_iterInd_lt_power A dBase dStep hc (evalClosed t)
    have h2 := ord_equivDeriv_lt_power A (numeral (evalClosed t)) t heq Δ c
      (nsum_good0 (ord_good0 dBase c) (ord_good0 dStep c))
      (nsum_ne_zero_left (ord_ne_zero dBase c) (ord_good0 dBase c).2 (ord_good0 dStep c).2)
    exact nsum_lt_power (ord_good0 _ c) (ord_good0 _ c)
      (nsum_good0 (ord_good0 dBase c) (ord_good0 dStep c)) h1 h2

theorem ord_unfoldInd_lt {Δ : List Formula} (A : Formula) (t : Term)
    (hclosed : isClosedF 0 (subst0F t A) = true)
    (dBase : Deriv (subst0F .zero A :: Δ))
    (dStep : Deriv (neg A :: subst0KeepF (.succ (.var 0)) A :: Δ.map shiftF))
    (k : ℕ) :
    less (ord (unfoldInd A t hclosed dBase dStep) k)
      (expTower (max k (rank A + 1) - k)
        (power (nsum (ord dBase (max k (rank A + 1))) (ord dStep (max k (rank A + 1)))))) = true := by
  let c := max k (rank A + 1)
  have h1 := ord_le_expTower (unfoldInd A t hclosed dBase dStep) (Nat.le_max_left k (rank A + 1))
  have h2 := expTower_strictMono
    (ord_unfoldInd_lt_power A t hclosed dBase dStep (Nat.le_max_right k (rank A + 1))) (c - k)
  exact less_of_le_of_lt h1 h2

/-- Eliminating a closed false literal `F` from a derivation without increasing `ord` at any degree `k`. -/
def elimFalseLit (F : Formula) (hF : isFalseLit F = true) :
    {Γ : List Formula} → Deriv Γ → Deriv (Γ.filter (fun X => decide (X ≠ F)))
  | _, .ax h => .ax (fun env =>
      let ⟨A, hA, hl, hv⟩ := h env
      have hne : A ≠ F := by
        intro heq; subst heq
        have hfl := evalLit_false_of_isFalseLit hF env
        rw [hv] at hfl; exact Bool.noConfusion hfl
      ⟨A, List.mem_filter.mpr ⟨hA, decide_eq_true hne⟩, hl, hv⟩)
  | Γ, .orR A B hmem d =>
      have hne : Formula.or A B ≠ F := by
        intro heq; subst heq; simp [isFalseLit, isLiteral] at hF
      .orR A B (List.mem_filter.mpr ⟨hmem, decide_eq_true hne⟩)
        (wkD (fun X hX => by
          obtain ⟨hX', hneX⟩ := List.mem_filter.mp hX
          simp only [List.mem_cons] at hX' ⊢
          rcases hX' with rfl | rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hX', hneX⟩)))
          (elimFalseLit F hF d))
  | Γ, .andR A B hmem d₁ d₂ =>
      have hne : Formula.and A B ≠ F := by
        intro heq; subst heq; simp [isFalseLit, isLiteral] at hF
      .andR A B (List.mem_filter.mpr ⟨hmem, decide_eq_true hne⟩)
        (wkD (fun X hX => by
          obtain ⟨hX', hneX⟩ := List.mem_filter.mp hX
          simp only [List.mem_cons] at hX' ⊢
          rcases hX' with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_filter.mpr ⟨hX', hneX⟩))
          (elimFalseLit F hF d₁))
        (wkD (fun X hX => by
          obtain ⟨hX', hneX⟩ := List.mem_filter.mp hX
          simp only [List.mem_cons] at hX' ⊢
          rcases hX' with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_filter.mpr ⟨hX', hneX⟩))
          (elimFalseLit F hF d₂))
  | Γ, .exR A t hmem d =>
      have hne : Formula.ex A ≠ F := by
        intro heq; subst heq; simp [isFalseLit, isLiteral] at hF
      .exR A t (List.mem_filter.mpr ⟨hmem, decide_eq_true hne⟩)
        (wkD (fun X hX => by
          obtain ⟨hX', hneX⟩ := List.mem_filter.mp hX
          simp only [List.mem_cons] at hX' ⊢
          rcases hX' with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_filter.mpr ⟨hX', hneX⟩))
          (elimFalseLit F hF d))
  | Γ, .allR A hmem d =>
      have hne : Formula.all A ≠ F := by
        intro heq; subst heq; simp [isFalseLit, isLiteral] at hF
      have hFcl : isClosedF 0 F = true := by
        simp only [isFalseLit, Bool.and_eq_true] at hF; exact hF.1.2
      .allR A (List.mem_filter.mpr ⟨hmem, decide_eq_true hne⟩)
        (wkD (fun X hX => by
          obtain ⟨hX', hneX⟩ := List.mem_filter.mp hX
          simp only [List.mem_cons, List.mem_map] at hX' ⊢
          rcases hX' with rfl | ⟨Y, hY, rfl⟩
          · exact Or.inl rfl
          · refine Or.inr ⟨Y, List.mem_filter.mpr ⟨hY, decide_eq_true ?_⟩, rfl⟩
            intro hYF
            have hsh : shiftF F = F := mapVarF_of_closed0 hFcl shiftSubst
            rw [hYF, hsh] at hneX; simp at hneX)
          (elimFalseLit F hF d))
  | Γ, .ind A t hmem dBase dStep =>
      have hFcl : isClosedF 0 F = true := by
        simp only [isFalseLit, Bool.and_eq_true] at hF; exact hF.1.2
      let Γ' := Γ.filter (fun X => decide (X ≠ F))
      let dBase' : Deriv (subst0F .zero A :: Γ') :=
        wkD (fun X hX => by
          obtain ⟨hX', hneX⟩ := List.mem_filter.mp hX
          simp only [List.mem_cons] at hX' ⊢
          rcases hX' with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_filter.mpr ⟨hX', hneX⟩))
          (elimFalseLit F hF dBase)
      let dStep' : Deriv (neg A :: subst0KeepF (.succ (.var 0)) A :: Γ'.map shiftF) :=
        wkD (fun X hX => by
          obtain ⟨hX', hneX⟩ := List.mem_filter.mp hX
          simp only [List.mem_cons, List.mem_map] at hX' ⊢
          rcases hX' with rfl | rfl | ⟨Y, hY, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · refine Or.inr (Or.inr ⟨Y, List.mem_filter.mpr ⟨hY, decide_eq_true ?_⟩, rfl⟩)
            intro hYF
            have hsh : shiftF F = F := mapVarF_of_closed0 hFcl shiftSubst
            rw [hYF, hsh] at hneX; simp at hneX)
          (elimFalseLit F hF dStep)
      if hEq : subst0F t A = F then
        have hcl : isClosedF 0 (subst0F t A) = true := hEq ▸ hFcl
        let u : Deriv (F :: Γ') := (hEq ▸ unfoldInd A t hcl dBase' dStep')
        let axNegF : Deriv (neg F :: Γ') :=
          .ax (fun env => by
            have ht := isTrueLit_neg_of_isFalseLit hF
            simp only [isTrueLit, Bool.and_eq_true] at ht
            refine ⟨neg F, List.Mem.head _, ht.1.1, ?_⟩
            rw [evalLit_closed ht.1.2 env (fun _ => 0)]
            exact ht.2)
        .cut F u axNegF
      else
        .ind A t (List.mem_filter.mpr ⟨hmem, decide_eq_true hEq⟩) dBase' dStep'
  | Γ, .cut A d₁ d₂ =>
      .cut A
        (wkD (fun X hX => by
          obtain ⟨hX', hneX⟩ := List.mem_filter.mp hX
          simp only [List.mem_cons] at hX' ⊢
          rcases hX' with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_filter.mpr ⟨hX', hneX⟩))
          (elimFalseLit F hF d₁))
        (wkD (fun X hX => by
          obtain ⟨hX', hneX⟩ := List.mem_filter.mp hX
          simp only [List.mem_cons] at hX' ⊢
          rcases hX' with rfl | hX'
          · exact Or.inl rfl
          · exact Or.inr (List.mem_filter.mpr ⟨hX', hneX⟩))
          (elimFalseLit F hF d₂))

theorem ord_eq_rec_cons {A B : Formula} {Γ : List Formula} (h : A = B) (d : Deriv (A :: Γ)) (k : ℕ) :
    ord (h ▸ d : Deriv (B :: Γ)) k = ord d k := by
  subst h; rfl

theorem ord_elimFalseLit_le (F : Formula) (hF : isFalseLit F = true) :
    ∀ {Γ} (d : Deriv Γ) (k : ℕ), le (ord (elimFalseLit F hF d) k) (ord d k) = true
  | _, .ax _, _ => le_refl_code _
  | _, .orR _ _ _ d, k => by
      dsimp only [elimFalseLit, ord]
      rw [ord_wkD]
      exact nsum_le_left (ord_good0 _ k) (ord_good0 d k) good0_one (ord_elimFalseLit_le F hF d k)
  | _, .andR _ _ _ d₁ d₂, k => by
      dsimp only [elimFalseLit, ord]
      rw [ord_wkD, ord_wkD]
      exact nsum_le_left
        (nsum_good0 (ord_good0 _ k) (ord_good0 _ k))
        (nsum_good0 (ord_good0 d₁ k) (ord_good0 d₂ k)) good0_one
        (nsum_le_both (ord_good0 _ k) (ord_good0 d₁ k) (ord_good0 _ k) (ord_good0 d₂ k)
          (ord_elimFalseLit_le F hF d₁ k) (ord_elimFalseLit_le F hF d₂ k))
  | _, .exR _ _ _ d, k => by
      dsimp only [elimFalseLit, ord]
      rw [ord_wkD]
      exact nsum_le_left (ord_good0 _ k) (ord_good0 d k) good0_one (ord_elimFalseLit_le F hF d k)
  | _, .allR _ _ d, k => by
      dsimp only [elimFalseLit, ord]
      rw [ord_wkD]
      exact nsum_le_left (ord_good0 _ k) (ord_good0 d k) good0_one (ord_elimFalseLit_le F hF d k)
  | _, .ind A t hmem dBase dStep, k => by
      dsimp only [elimFalseLit]
      split
      · rename_i hEq
        dsimp only [ord]
        have hrF : rank F = rank A := by
          have h1 : rank F = rank (subst0F t A) := by rw [hEq]
          simpa [subst0F, rank_mapVarF] using h1
        rw [hrF, ord_eq_rec_cons]
        let c := max k (rank A + 1)
        have hFcl : isClosedF 0 F = true := by
          simp only [isFalseLit, Bool.and_eq_true] at hF; exact hF.1.2
        have hu1 := ord_unfoldInd_lt_power A t (hEq ▸ hFcl)
          (wkD (fun X hX => by
            obtain ⟨hX', hneX⟩ := List.mem_filter.mp hX
            simp only [List.mem_cons] at hX' ⊢
            rcases hX' with rfl | hX'
            · exact Or.inl rfl
            · exact Or.inr (List.mem_filter.mpr ⟨hX', hneX⟩)) (elimFalseLit F hF dBase))
          (wkD (fun X hX => by
            obtain ⟨hX', hneX⟩ := List.mem_filter.mp hX
            simp only [List.mem_cons, List.mem_map] at hX' ⊢
            rcases hX' with rfl | rfl | ⟨Y, hY, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · refine Or.inr (Or.inr ⟨Y, List.mem_filter.mpr ⟨hY, decide_eq_true ?_⟩, rfl⟩)
              intro hYF
              have hsh : shiftF F = F := mapVarF_of_closed0 hFcl shiftSubst
              rw [hYF, hsh] at hneX; simp at hneX) (elimFalseLit F hF dStep))
          (Nat.le_max_right k (rank A + 1))
        have hle : le (nsum (ord (elimFalseLit F hF dBase) c) (ord (elimFalseLit F hF dStep) c))
            (nsum (ord dBase c) (ord dStep c)) = true :=
          nsum_le_both (ord_good0 _ c) (ord_good0 dBase c) (ord_good0 _ c) (ord_good0 dStep c)
            (ord_elimFalseLit_le F hF dBase c) (ord_elimFalseLit_le F hF dStep c)
        have hple : le (power (nsum (ord (elimFalseLit F hF dBase) c) (ord (elimFalseLit F hF dStep) c)))
            (power (nsum (ord dBase c) (ord dStep c))) = true := by
          simp only [le, Bool.or_eq_true, decide_eq_true_eq] at hle ⊢
          rcases hle with hlt | heq
          · exact Or.inl (by rwa [less_power_power])
          · exact Or.inr (congrArg power heq)
        rw [ord_wkD, ord_wkD] at hu1
        have hu := less_of_lt_of_le hu1 hple
        have h1 : less oneCode (power (nsum (ord dBase c) (ord dStep c))) = true :=
          oneCode_lt_power_of_ne_zero
            (nsum_good0 (ord_good0 dBase c) (ord_good0 dStep c))
            (nsum_ne_zero_left (ord_ne_zero dBase c) (ord_good0 dBase c).2 (ord_good0 dStep c).2)
        have hsum := nsum_lt_power (ord_good0 _ c) good0_one
          (nsum_good0 (ord_good0 dBase c) (ord_good0 dStep c)) hu h1
        have hlt := expTower_strictMono hsum (c - k)
        simp [le, c, hlt]
      · dsimp only [ord]
        rw [ord_wkD, ord_wkD]
        let c := max k (rank A + 1)
        have hle := nsum_le_both (ord_good0 _ c) (ord_good0 dBase c) (ord_good0 _ c) (ord_good0 dStep c)
          (ord_elimFalseLit_le F hF dBase c) (ord_elimFalseLit_le F hF dStep c)
        have hple : le (power (nsum (ord (elimFalseLit F hF dBase) c) (ord (elimFalseLit F hF dStep) c)))
            (power (nsum (ord dBase c) (ord dStep c))) = true := by
          simp only [le, Bool.or_eq_true, decide_eq_true_eq] at hle ⊢
          rcases hle with hlt | heq
          · exact Or.inl (by rwa [less_power_power])
          · exact Or.inr (congrArg power heq)
        exact expTower_le hple (c - k)
  | _, .cut A d₁ d₂, k => by
      dsimp only [elimFalseLit, ord]
      rw [ord_wkD, ord_wkD]
      let m := max k (rank A + 1)
      exact expTower_le
        (nsum_le_both (ord_good0 _ m) (ord_good0 d₁ m) (ord_good0 _ m) (ord_good0 d₂ m)
          (ord_elimFalseLit_le F hF d₁ m) (ord_elimFalseLit_le F hF d₂ m)) (m - k)

/-! ## Section 4: Gentzen 1938 One-Step Proof Transformation and Strict `ε₀` Descent -/

/-- All cut formulas in the cut-only end-piece are closed. -/
def ClosedCuts : {Γ : List Formula} → Deriv Γ → Prop
  | _, .cut A d₁ d₂ => isClosedF 0 A = true ∧ ClosedCuts d₁ ∧ ClosedCuts d₂
  | _, _ => True

theorem closedCuts_eq_rec {Γ Δ : List Formula} (h : Γ = Δ) {d : Deriv Γ}
    (hc : ClosedCuts d) : ClosedCuts (h ▸ d) := by
  subst h; exact hc

theorem closedCuts_mapVarD_closeSubst : ∀ {Γ} (d : Deriv Γ), ClosedCuts (mapVarD closeSubst d)
  | _, .ax _ => trivial
  | _, .orR _ _ _ _ => trivial
  | _, .andR _ _ _ _ _ => trivial
  | _, .exR _ _ _ _ => trivial
  | _, .allR _ _ _ => trivial
  | _, .ind _ _ _ _ _ => trivial
  | _, .cut A d₁ d₂ =>
      ⟨isClosedF_closeF A, closedCuts_mapVarD_closeSubst d₁,
        closedCuts_eq_rec _ (closedCuts_mapVarD_closeSubst d₂)⟩

theorem closedCuts_closeD {Γ : List Formula} (hΓ : ClosedSeq Γ) (d : Deriv Γ) :
    ClosedCuts (closeD hΓ d) :=
  closedCuts_eq_rec _ (closedCuts_mapVarD_closeSubst d)

/-- Stage 1: detect and unfold any induction rule at the boundary of the cut-only end-piece. -/
def hasBoundaryInd : {Γ : List Formula} → Deriv Γ → Bool
  | _, .ind _ _ _ _ _ => true
  | _, .cut _ d₁ d₂ => hasBoundaryInd d₁ || hasBoundaryInd d₂
  | _, _ => false

def reduceBoundaryInd {Γ : List Formula} (hΓ : ClosedSeq Γ) :
    (d : Deriv Γ) → ClosedCuts d → hasBoundaryInd d = true → Deriv Γ
  | .ind A t hmem dBase dStep, _, _ =>
      wkD (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact hmem
        · exact hX) (unfoldInd A t (hΓ _ hmem) dBase dStep)
  | .cut A d₁ d₂, hcc, hi =>
      have hΓ₁ : ClosedSeq (A :: Γ) := fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact hcc.1
        · exact hΓ X hX
      have hΓ₂ : ClosedSeq (neg A :: Γ) := fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · rw [isClosedF_neg]; exact hcc.1
        · exact hΓ X hX
      match h1 : hasBoundaryInd d₁ with
      | true => .cut A (reduceBoundaryInd hΓ₁ d₁ hcc.2.1 h1) d₂
      | false =>
          have h2 : hasBoundaryInd d₂ = true := by
            simp [hasBoundaryInd, h1] at hi; exact hi
          .cut A d₁ (reduceBoundaryInd hΓ₂ d₂ hcc.2.2 h2)
  | .ax _, _, hi => by simp [hasBoundaryInd] at hi
  | .orR _ _ _ _, _, hi => by simp [hasBoundaryInd] at hi
  | .andR _ _ _ _ _, _, hi => by simp [hasBoundaryInd] at hi
  | .exR _ _ _ _, _, hi => by simp [hasBoundaryInd] at hi
  | .allR _ _ _, _, hi => by simp [hasBoundaryInd] at hi

theorem ord_reduceBoundaryInd_lt {Γ : List Formula} (hΓ : ClosedSeq Γ) :
    ∀ (d : Deriv Γ) (hcc : ClosedCuts d) (hi : hasBoundaryInd d = true) (k : ℕ),
      less (ord (reduceBoundaryInd hΓ d hcc hi) k) (ord d k) = true
  | .ind A t hmem dBase dStep, _, _, k => by
      dsimp only [reduceBoundaryInd, ord]
      rw [ord_wkD]
      exact ord_unfoldInd_lt A t (hΓ _ hmem) dBase dStep k
  | .cut A d₁ d₂, hcc, hi, k => by
      dsimp only [reduceBoundaryInd]
      split
      · rename_i h1
        dsimp only [ord]
        let m := max k (rank A + 1)
        exact expTower_strictMono
          (nsum_lt_left (ord_good0 _ m) (ord_good0 d₁ m) (ord_good0 d₂ m)
            (ord_reduceBoundaryInd_lt _ d₁ hcc.2.1 h1 m)) (m - k)
      · rename_i h1
        dsimp only [ord]
        let m := max k (rank A + 1)
        have h2 : hasBoundaryInd d₂ = true := by simp [hasBoundaryInd, h1] at hi; exact hi
        exact expTower_strictMono
          (nsum_lt_right (ord_good0 d₁ m) (ord_good0 _ m) (ord_good0 d₂ m)
            (ord_reduceBoundaryInd_lt _ d₂ hcc.2.2 h2 m)) (m - k)
  | .ax _, _, hi, _ => by simp [hasBoundaryInd] at hi
  | .orR _ _ _ _, _, hi, _ => by simp [hasBoundaryInd] at hi
  | .andR _ _ _ _ _, _, hi, _ => by simp [hasBoundaryInd] at hi
  | .exR _ _ _ _, _, hi, _ => by simp [hasBoundaryInd] at hi
  | .allR _ _ _, _, hi, _ => by simp [hasBoundaryInd] at hi

/-- Stage 2: detect and eliminate any axiom at the boundary of the cut-only end-piece. -/
def hasBoundaryAx : {Γ : List Formula} → Deriv Γ → Bool
  | _, .ax _ => true
  | _, .cut _ d₁ d₂ => hasBoundaryAx d₁ || hasBoundaryAx d₂
  | _, _ => false

inductive AxRes (Γ : List Formula) : Type
  | done (d' : Deriv Γ)
  | bubble (L : Formula) (hmem : L ∈ Γ) (hL : isTrueLit L = true)

def reduceBoundaryAx {Γ : List Formula} (hΓ : ClosedSeq Γ) :
    (d : Deriv Γ) → ClosedCuts d → hasBoundaryAx d = true → AxRes Γ
  | .ax h, _, _ =>
      match hfind : Γ.find? isTrueLit with
      | some L =>
          .bubble L (List.mem_of_find?_eq_some hfind) (List.find?_some hfind)
      | none =>
          False.elim (by
            obtain ⟨A, hA, hl, hv⟩ := h (fun _ => 0)
            have htl : isTrueLit A = true := by
              simp [isTrueLit, hl, hΓ A hA, hv]
            have hno := List.find?_eq_none.mp hfind A hA
            rw [htl] at hno; exact hno rfl)
  | .cut A d₁ d₂, hcc, ha =>
      have hΓ₁ : ClosedSeq (A :: Γ) := fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact hcc.1
        · exact hΓ X hX
      have hΓ₂ : ClosedSeq (neg A :: Γ) := fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · rw [isClosedF_neg]; exact hcc.1
        · exact hΓ X hX
      match h1 : hasBoundaryAx d₁ with
      | true =>
          match reduceBoundaryAx hΓ₁ d₁ hcc.2.1 h1 with
          | .done d₁' => .done (.cut A d₁' d₂)
          | .bubble L hmemL hL =>
              if hLA : L = A then
                have hA : isTrueLit A = true := hLA ▸ hL
                have hnegA : isFalseLit (neg A) = true := isFalseLit_neg_of_isTrueLit hA
                .done (wkD (fun X hX => by
                  obtain ⟨hX', hne⟩ := List.mem_filter.mp hX
                  rcases List.mem_cons.mp hX' with rfl | hX'
                  · simp at hne
                  · exact hX') (elimFalseLit (neg A) hnegA d₂))
              else
                .bubble L (by rcases List.mem_cons.mp hmemL with rfl | h; exact absurd rfl hLA; exact h) hL
      | false =>
          have h2 : hasBoundaryAx d₂ = true := by simp [hasBoundaryAx, h1] at ha; exact ha
          match reduceBoundaryAx hΓ₂ d₂ hcc.2.2 h2 with
          | .done d₂' => .done (.cut A d₁ d₂')
          | .bubble L hmemL hL =>
              if hLA : L = neg A then
                have hnegA : isTrueLit (neg A) = true := hLA ▸ hL
                have hA : isFalseLit A = true := by
                  have h := isFalseLit_neg_of_isTrueLit hnegA
                  rwa [neg_neg] at h
                .done (wkD (fun X hX => by
                  obtain ⟨hX', hne⟩ := List.mem_filter.mp hX
                  rcases List.mem_cons.mp hX' with rfl | hX'
                  · simp at hne
                  · exact hX') (elimFalseLit A hA d₁))
              else
                .bubble L (by rcases List.mem_cons.mp hmemL with rfl | h; exact absurd rfl hLA; exact h) hL
  | .orR _ _ _ _, _, ha => by simp [hasBoundaryAx] at ha
  | .andR _ _ _ _ _, _, ha => by simp [hasBoundaryAx] at ha
  | .exR _ _ _ _, _, ha => by simp [hasBoundaryAx] at ha
  | .allR _ _ _, _, ha => by simp [hasBoundaryAx] at ha
  | .ind _ _ _ _ _, _, ha => by simp [hasBoundaryAx] at ha

theorem ord_reduceBoundaryAx_done {Γ : List Formula} (hΓ : ClosedSeq Γ) :
    ∀ (d : Deriv Γ) (hcc : ClosedCuts d) (ha : hasBoundaryAx d = true)
      (d' : Deriv Γ), reduceBoundaryAx hΓ d hcc ha = .done d' →
      ∀ k : ℕ, less (ord d' k) (ord d k) = true
  | .ax h, _, _, d', heq, _ => by
      dsimp only [reduceBoundaryAx] at heq
      split at heq
      · cases heq
      · rename_i hfind
        exfalso
        obtain ⟨A, hA, hl, hv⟩ := h (fun _ => 0)
        have htl : isTrueLit A = true := by simp [isTrueLit, hl, hΓ A hA, hv]
        have hno := List.find?_eq_none.mp hfind A hA
        rw [htl] at hno; exact hno rfl
  | .cut A d₁ d₂, hcc, ha, d', heq, k => by
      dsimp only [reduceBoundaryAx] at heq
      let m := max k (rank A + 1)
      split at heq
      · rename_i h1
        cases hres : reduceBoundaryAx _ d₁ hcc.2.1 h1 with
        | done d₁' =>
          rw [hres] at heq; cases heq
          dsimp only [ord]
          exact expTower_strictMono
            (nsum_lt_left (ord_good0 d₁' m) (ord_good0 d₁ m) (ord_good0 d₂ m)
              (ord_reduceBoundaryAx_done _ d₁ hcc.2.1 h1 d₁' hres m)) (m - k)
        | bubble L hmemL hL =>
          rw [hres] at heq
          dsimp only at heq
          by_cases hLA : L = A
          · simp only [hLA, ↓reduceDIte, AxRes.done.injEq] at heq
            subst heq
            rw [ord_wkD]
            have h1' := ord_elimFalseLit_le (neg A) (isFalseLit_neg_of_isTrueLit (hLA ▸ hL)) d₂ k
            have h2' := ord_le_expTower d₂ (Nat.le_max_left k (rank A + 1))
            have h3' := expTower_strictMono
              (lt_nsum_right (ord_good0 d₁ m) (ord_good0 d₂ m) (ord_ne_zero d₁ m)) (m - k)
            exact less_of_le_of_lt (le_trans_code h1' h2') h3'
          · simp only [hLA, ↓reduceDIte] at heq
            cases heq
      · rename_i h1
        have h2 : hasBoundaryAx d₂ = true := by simp [hasBoundaryAx, h1] at ha; exact ha
        cases hres : reduceBoundaryAx _ d₂ hcc.2.2 h2 with
        | done d₂' =>
          rw [hres] at heq; cases heq
          dsimp only [ord]
          exact expTower_strictMono
            (nsum_lt_right (ord_good0 d₁ m) (ord_good0 d₂' m) (ord_good0 d₂ m)
              (ord_reduceBoundaryAx_done _ d₂ hcc.2.2 h2 d₂' hres m)) (m - k)
        | bubble L hmemL hL =>
          rw [hres] at heq
          dsimp only at heq
          by_cases hLA : L = neg A
          · simp only [hLA, ↓reduceDIte, AxRes.done.injEq] at heq
            subst heq
            rw [ord_wkD]
            have hA : isFalseLit A = true := by
              have h := isFalseLit_neg_of_isTrueLit (hLA ▸ hL)
              rwa [neg_neg] at h
            have h1' := ord_elimFalseLit_le A hA d₁ k
            have h2' := ord_le_expTower d₁ (Nat.le_max_left k (rank A + 1))
            have h3' := expTower_strictMono
              (lt_nsum_left (ord_good0 d₁ m) (ord_good0 d₂ m) (ord_ne_zero d₂ m)) (m - k)
            exact less_of_le_of_lt (le_trans_code h1' h2') h3'
          · simp only [hLA, ↓reduceDIte] at heq
            cases heq
  | .orR _ _ _ _, _, ha, _, _, _ => by simp [hasBoundaryAx] at ha
  | .andR _ _ _ _ _, _, ha, _, _, _ => by simp [hasBoundaryAx] at ha
  | .exR _ _ _ _, _, ha, _, _, _ => by simp [hasBoundaryAx] at ha
  | .allR _ _ _, _, ha, _, _, _ => by simp [hasBoundaryAx] at ha
  | .ind _ _ _ _ _, _, ha, _, _, _ => by simp [hasBoundaryAx] at ha

/-- Stage 3 helpers: boundary principal-formula predicates and one-occurrence logical reductions. -/
def principalIn (F : Formula) : {Γ : List Formula} → Deriv Γ → Bool
  | _, .orR A B _ _ => decide (Formula.or A B = F)
  | _, .andR A B _ _ _ => decide (Formula.and A B = F)
  | _, .exR A _ _ _ => decide (Formula.ex A = F)
  | _, .allR A _ _ => decide (Formula.all A = F)
  | _, .cut _ d₁ d₂ => principalIn F d₁ || principalIn F d₂
  | _, _ => false

def stepOneAnd (B C : Formula) :
    {Γ : List Formula} → (d : Deriv Γ) → principalIn (Formula.and B C) d = true →
    Deriv (B :: Γ) × Deriv (C :: Γ)
  | _, .andR B' C' _ d₁ d₂, hp =>
      have hEq : Formula.and B' C' = Formula.and B C := by simpa [principalIn] using hp
      have hB : B' = B := by cases hEq; rfl
      have hC : C' = C := by cases hEq; rfl
      (hB ▸ d₁, hC ▸ d₂)
  | _, .cut D e₁ e₂, hp =>
      match h1 : principalIn (Formula.and B C) e₁ with
      | true =>
          let ⟨e₁L, e₁R⟩ := stepOneAnd B C e₁ h1
          let wL : Deriv (D :: B :: _) := wkD (fun X hX => by
            simp only [List.mem_cons] at hX ⊢
            rcases hX with rfl | rfl | hX
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hX)) e₁L
          let wR : Deriv (D :: C :: _) := wkD (fun X hX => by
            simp only [List.mem_cons] at hX ⊢
            rcases hX with rfl | rfl | hX
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hX)) e₁R
          (.cut D wL (wkD (fun X hX => by
            simp only [List.mem_cons] at hX ⊢
            rcases hX with rfl | hX; exact Or.inl rfl; exact Or.inr (Or.inr hX)) e₂),
           .cut D wR (wkD (fun X hX => by
            simp only [List.mem_cons] at hX ⊢
            rcases hX with rfl | hX; exact Or.inl rfl; exact Or.inr (Or.inr hX)) e₂))
      | false =>
          have h2 : principalIn (Formula.and B C) e₂ = true := by
            simp [principalIn, h1] at hp; exact hp
          let ⟨e₂L, e₂R⟩ := stepOneAnd B C e₂ h2
          let wL : Deriv (neg D :: B :: _) := wkD (fun X hX => by
            simp only [List.mem_cons] at hX ⊢
            rcases hX with rfl | rfl | hX
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hX)) e₂L
          let wR : Deriv (neg D :: C :: _) := wkD (fun X hX => by
            simp only [List.mem_cons] at hX ⊢
            rcases hX with rfl | rfl | hX
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hX)) e₂R
          (.cut D (wkD (fun X hX => by
            simp only [List.mem_cons] at hX ⊢
            rcases hX with rfl | hX; exact Or.inl rfl; exact Or.inr (Or.inr hX)) e₁) wL,
           .cut D (wkD (fun X hX => by
            simp only [List.mem_cons] at hX ⊢
            rcases hX with rfl | hX; exact Or.inl rfl; exact Or.inr (Or.inr hX)) e₁) wR)
  | _, .ax _, hp => by simp [principalIn] at hp
  | _, .orR _ _ _ _, hp => by simp [principalIn] at hp
  | _, .exR _ _ _ _, hp => by simp [principalIn] at hp
  | _, .allR _ _ _, hp => by simp [principalIn] at hp
  | _, .ind _ _ _ _ _, hp => by simp [principalIn] at hp

theorem ord_stepOneAnd_lt (B C : Formula) :
    ∀ {Γ} (d : Deriv Γ) (hp : principalIn (Formula.and B C) d = true) (k : ℕ),
      less (ord (stepOneAnd B C d hp).1 k) (ord d k) = true ∧
      less (ord (stepOneAnd B C d hp).2 k) (ord d k) = true
  | _, .andR B' C' _ d₁ d₂, hp, k => by
      dsimp only [stepOneAnd, ord]
      rw [ord_eq_rec_cons, ord_eq_rec_cons]
      exact ⟨less_trans _ _ _
          (lt_nsum_left (ord_good0 d₁ k) (ord_good0 d₂ k) (ord_ne_zero d₂ k))
          (lt_nsum_one (nsum_good0 (ord_good0 d₁ k) (ord_good0 d₂ k))),
        less_trans _ _ _
          (lt_nsum_right (ord_good0 d₁ k) (ord_good0 d₂ k) (ord_ne_zero d₁ k))
          (lt_nsum_one (nsum_good0 (ord_good0 d₁ k) (ord_good0 d₂ k)))⟩
  | _, .cut D e₁ e₂, hp, k => by
      dsimp only [stepOneAnd]
      let m := max k (rank D + 1)
      split
      · rename_i h1
        have ih := ord_stepOneAnd_lt B C e₁ h1 m
        dsimp only [ord]
        rw [ord_wkD, ord_wkD, ord_wkD, ord_wkD]
        exact ⟨expTower_strictMono (nsum_lt_left (ord_good0 _ m) (ord_good0 e₁ m) (ord_good0 e₂ m) ih.1) (m - k),
          expTower_strictMono (nsum_lt_left (ord_good0 _ m) (ord_good0 e₁ m) (ord_good0 e₂ m) ih.2) (m - k)⟩
      · rename_i h1
        have h2 : principalIn (Formula.and B C) e₂ = true := by simp [principalIn, h1] at hp; exact hp
        have ih := ord_stepOneAnd_lt B C e₂ h2 m
        dsimp only [ord]
        rw [ord_wkD, ord_wkD, ord_wkD, ord_wkD]
        exact ⟨expTower_strictMono (nsum_lt_right (ord_good0 e₁ m) (ord_good0 _ m) (ord_good0 e₂ m) ih.1) (m - k),
          expTower_strictMono (nsum_lt_right (ord_good0 e₁ m) (ord_good0 _ m) (ord_good0 e₂ m) ih.2) (m - k)⟩
  | _, .ax _, hp, _ => by simp [principalIn] at hp
  | _, .orR _ _ _ _, hp, _ => by simp [principalIn] at hp
  | _, .exR _ _ _ _, hp, _ => by simp [principalIn] at hp
  | _, .allR _ _ _, hp, _ => by simp [principalIn] at hp
  | _, .ind _ _ _ _ _, hp, _ => by simp [principalIn] at hp

def stepOneOr (B C : Formula) :
    {Γ : List Formula} → (d : Deriv Γ) → principalIn (Formula.or B C) d = true →
    Deriv (B :: C :: Γ)
  | Γ, .orR B' C' _ d₁, hp =>
      have hEq : Formula.or B' C' = Formula.or B C := by simpa [principalIn] using hp
      have hB : B' = B := by cases hEq; rfl
      have hC : C' = C := by cases hEq; rfl
      (by rw [hB, hC] : B' :: C' :: Γ = B :: C :: Γ) ▸ d₁
  | _, .cut D e₁ e₂, hp =>
      match h1 : principalIn (Formula.or B C) e₁ with
      | true =>
          .cut D
            (wkD (fun X hX => by
              simp only [List.mem_cons] at hX ⊢
              rcases hX with rfl | rfl | rfl | hX
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inr hX))) (stepOneOr B C e₁ h1))
            (wkD (fun X hX => by
              simp only [List.mem_cons] at hX ⊢
              rcases hX with rfl | hX; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr hX))) e₂)
      | false =>
          have h2 : principalIn (Formula.or B C) e₂ = true := by
            simp [principalIn, h1] at hp; exact hp
          .cut D
            (wkD (fun X hX => by
              simp only [List.mem_cons] at hX ⊢
              rcases hX with rfl | hX; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr hX))) e₁)
            (wkD (fun X hX => by
              simp only [List.mem_cons] at hX ⊢
              rcases hX with rfl | rfl | rfl | hX
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inl rfl
              · exact Or.inr (Or.inr (Or.inr hX))) (stepOneOr B C e₂ h2))
  | _, .ax _, hp => by simp [principalIn] at hp
  | _, .andR _ _ _ _ _, hp => by simp [principalIn] at hp
  | _, .exR _ _ _ _, hp => by simp [principalIn] at hp
  | _, .allR _ _ _, hp => by simp [principalIn] at hp
  | _, .ind _ _ _ _ _, hp => by simp [principalIn] at hp

theorem ord_stepOneOr_lt (B C : Formula) :
    ∀ {Γ} (d : Deriv Γ) (hp : principalIn (Formula.or B C) d = true) (k : ℕ),
      less (ord (stepOneOr B C d hp) k) (ord d k) = true
  | _, .orR B' C' _ d₁, hp, k => by
      dsimp only [stepOneOr, ord]
      rw [ord_eq_rec]
      exact lt_nsum_one (ord_good0 d₁ k)
  | _, .cut D e₁ e₂, hp, k => by
      dsimp only [stepOneOr]
      let m := max k (rank D + 1)
      split
      · rename_i h1
        dsimp only [ord]
        rw [ord_wkD, ord_wkD]
        exact expTower_strictMono
          (nsum_lt_left (ord_good0 _ m) (ord_good0 e₁ m) (ord_good0 e₂ m)
            (ord_stepOneOr_lt B C e₁ h1 m)) (m - k)
      · rename_i h1
        have h2 : principalIn (Formula.or B C) e₂ = true := by simp [principalIn, h1] at hp; exact hp
        dsimp only [ord]
        rw [ord_wkD, ord_wkD]
        exact expTower_strictMono
          (nsum_lt_right (ord_good0 e₁ m) (ord_good0 _ m) (ord_good0 e₂ m)
            (ord_stepOneOr_lt B C e₂ h2 m)) (m - k)
  | _, .ax _, hp, _ => by simp [principalIn] at hp
  | _, .andR _ _ _ _ _, hp, _ => by simp [principalIn] at hp
  | _, .exR _ _ _ _, hp, _ => by simp [principalIn] at hp
  | _, .allR _ _ _, hp, _ => by simp [principalIn] at hp
  | _, .ind _ _ _ _ _, hp, _ => by simp [principalIn] at hp

def stepOneAll (B : Formula) (t : Term) :
    {Γ : List Formula} → (d : Deriv Γ) → principalIn (Formula.all B) d = true →
    Deriv (subst0F t B :: Γ)
  | Γ, .allR B' _ d₁, hp =>
      have hB : B' = B := Formula.all.inj (by simpa [principalIn] using hp)
      (by
        simp only [List.map_cons, hB]
        rw [map_subst0F_shiftF]
        rfl :
          (B' :: Γ.map shiftF).map (mapVarF (singleSubst t)) = subst0F t B :: Γ) ▸
        mapVarD (singleSubst t) d₁
  | _, .cut D e₁ e₂, hp =>
      match h1 : principalIn (Formula.all B) e₁ with
      | true =>
          .cut D
            (wkD (fun X hX => by
              simp only [List.mem_cons] at hX ⊢
              rcases hX with rfl | rfl | hX
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hX)) (stepOneAll B t e₁ h1))
            (wkD (fun X hX => by
              simp only [List.mem_cons] at hX ⊢
              rcases hX with rfl | hX; exact Or.inl rfl; exact Or.inr (Or.inr hX)) e₂)
      | false =>
          have h2 : principalIn (Formula.all B) e₂ = true := by
            simp [principalIn, h1] at hp; exact hp
          .cut D
            (wkD (fun X hX => by
              simp only [List.mem_cons] at hX ⊢
              rcases hX with rfl | hX; exact Or.inl rfl; exact Or.inr (Or.inr hX)) e₁)
            (wkD (fun X hX => by
              simp only [List.mem_cons] at hX ⊢
              rcases hX with rfl | rfl | hX
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hX)) (stepOneAll B t e₂ h2))
  | _, .ax _, hp => by simp [principalIn] at hp
  | _, .orR _ _ _ _, hp => by simp [principalIn] at hp
  | _, .andR _ _ _ _ _, hp => by simp [principalIn] at hp
  | _, .exR _ _ _ _, hp => by simp [principalIn] at hp
  | _, .ind _ _ _ _ _, hp => by simp [principalIn] at hp

theorem ord_stepOneAll_lt (B : Formula) (t : Term) :
    ∀ {Γ} (d : Deriv Γ) (hp : principalIn (Formula.all B) d = true) (k : ℕ),
      less (ord (stepOneAll B t d hp) k) (ord d k) = true
  | _, .allR B' _ d₁, hp, k => by
      dsimp only [stepOneAll, ord]
      rw [ord_eq_rec, ord_mapVarD]
      exact lt_nsum_one (ord_good0 d₁ k)
  | _, .cut D e₁ e₂, hp, k => by
      dsimp only [stepOneAll]
      let m := max k (rank D + 1)
      split
      · rename_i h1
        dsimp only [ord]
        rw [ord_wkD, ord_wkD]
        exact expTower_strictMono
          (nsum_lt_left (ord_good0 _ m) (ord_good0 e₁ m) (ord_good0 e₂ m)
            (ord_stepOneAll_lt B t e₁ h1 m)) (m - k)
      · rename_i h1
        have h2 : principalIn (Formula.all B) e₂ = true := by simp [principalIn, h1] at hp; exact hp
        dsimp only [ord]
        rw [ord_wkD, ord_wkD]
        exact expTower_strictMono
          (nsum_lt_right (ord_good0 e₁ m) (ord_good0 _ m) (ord_good0 e₂ m)
            (ord_stepOneAll_lt B t e₂ h2 m)) (m - k)
  | _, .ax _, hp, _ => by simp [principalIn] at hp
  | _, .orR _ _ _ _, hp, _ => by simp [principalIn] at hp
  | _, .andR _ _ _ _ _, hp, _ => by simp [principalIn] at hp
  | _, .exR _ _ _ _, hp, _ => by simp [principalIn] at hp
  | _, .ind _ _ _ _ _, hp, _ => by simp [principalIn] at hp

def stepOneEx (B : Formula) :
    {Γ : List Formula} → (d : Deriv Γ) → principalIn (Formula.ex B) d = true →
    (t : Term) × Deriv (subst0F t B :: Γ)
  | _, .exR B' t _ d₁, hp =>
      have hB : B' = B := Formula.ex.inj (by simpa [principalIn] using hp)
      ⟨t, (by rw [hB] : subst0F t B' = subst0F t B) ▸ d₁⟩
  | _, .cut D e₁ e₂, hp =>
      match h1 : principalIn (Formula.ex B) e₁ with
      | true =>
          let ⟨t, e₁'⟩ := stepOneEx B e₁ h1
          ⟨t, .cut D
            (wkD (fun X hX => by
              simp only [List.mem_cons] at hX ⊢
              rcases hX with rfl | rfl | hX
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hX)) e₁')
            (wkD (fun X hX => by
              simp only [List.mem_cons] at hX ⊢
              rcases hX with rfl | hX; exact Or.inl rfl; exact Or.inr (Or.inr hX)) e₂)⟩
      | false =>
          have h2 : principalIn (Formula.ex B) e₂ = true := by
            simp [principalIn, h1] at hp; exact hp
          let ⟨t, e₂'⟩ := stepOneEx B e₂ h2
          ⟨t, .cut D
            (wkD (fun X hX => by
              simp only [List.mem_cons] at hX ⊢
              rcases hX with rfl | hX; exact Or.inl rfl; exact Or.inr (Or.inr hX)) e₁)
            (wkD (fun X hX => by
              simp only [List.mem_cons] at hX ⊢
              rcases hX with rfl | rfl | hX
              · exact Or.inr (Or.inl rfl)
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hX)) e₂')⟩
  | _, .ax _, hp => by simp [principalIn] at hp
  | _, .orR _ _ _ _, hp => by simp [principalIn] at hp
  | _, .andR _ _ _ _ _, hp => by simp [principalIn] at hp
  | _, .allR _ _ _, hp => by simp [principalIn] at hp
  | _, .ind _ _ _ _ _, hp => by simp [principalIn] at hp

theorem ord_stepOneEx_lt (B : Formula) :
    ∀ {Γ} (d : Deriv Γ) (hp : principalIn (Formula.ex B) d = true) (k : ℕ),
      less (ord (stepOneEx B d hp).2 k) (ord d k) = true
  | _, .exR B' t _ d₁, hp, k => by
      dsimp only [stepOneEx, ord]
      rw [ord_eq_rec_cons]
      exact lt_nsum_one (ord_good0 d₁ k)
  | _, .cut D e₁ e₂, hp, k => by
      dsimp only [stepOneEx]
      let m := max k (rank D + 1)
      split
      · rename_i h1
        dsimp only [ord]
        rw [ord_wkD, ord_wkD]
        exact expTower_strictMono
          (nsum_lt_left (ord_good0 _ m) (ord_good0 e₁ m) (ord_good0 e₂ m)
            (ord_stepOneEx_lt B e₁ h1 m)) (m - k)
      · rename_i h1
        have h2 : principalIn (Formula.ex B) e₂ = true := by simp [principalIn, h1] at hp; exact hp
        dsimp only [ord]
        rw [ord_wkD, ord_wkD]
        exact expTower_strictMono
          (nsum_lt_right (ord_good0 e₁ m) (ord_good0 _ m) (ord_good0 e₂ m)
            (ord_stepOneEx_lt B e₂ h2 m)) (m - k)
  | _, .ax _, hp, _ => by simp [principalIn] at hp
  | _, .orR _ _ _ _, hp, _ => by simp [principalIn] at hp
  | _, .andR _ _ _ _ _, hp, _ => by simp [principalIn] at hp
  | _, .allR _ _ _, hp, _ => by simp [principalIn] at hp
  | _, .ind _ _ _ _ _, hp, _ => by simp [principalIn] at hp

/-- Result of Stage 3 suitable-cut reduction: either already closed with strict drop at `k`,
    or bubbling 2 or 3 strictly smaller derivations down to a level `< r + 1`. -/
inductive SuitRes (Γ : List Formula) : Type
  | done (d' : Deriv Γ)
  | bubble1 (r : ℕ) (P : Formula) (hr : rank P + 1 ≤ r)
      (v₁ : Deriv (P :: Γ)) (v₂ : Deriv (neg P :: Γ))
  | bubble2 (r : ℕ) (P Q : Formula) (hrP : rank P + 1 ≤ r) (hrQ : rank Q + 1 ≤ r)
      (v₁ : Deriv (P :: Γ)) (v₂ : Deriv (Q :: Γ)) (v₃ : Deriv (neg P :: neg Q :: Γ))

def SuitResOK (k : ℕ) {Γ : List Formula} (d : Deriv Γ) : SuitRes Γ → Prop
  | .done d' => less (ord d' k) (ord d k) = true
  | .bubble1 r _ _ v₁ v₂ =>
      r + 1 ≤ k ∧
      ∀ j, r + 1 ≤ j → less (ord v₁ j) (ord d j) = true ∧ less (ord v₂ j) (ord d j) = true
  | .bubble2 r _ _ _ _ v₁ v₂ v₃ =>
      r + 1 ≤ k ∧
      ∀ j, r + 1 ≤ j →
        less (ord v₁ j) (ord d j) = true ∧
        less (ord v₂ j) (ord d j) = true ∧
        less (ord v₃ j) (ord d j) = true

theorem ord_cut_eq_power {Γ : List Formula} (D : Formula)
    (e₁ : Deriv (D :: Γ)) (e₂ : Deriv (neg D :: Γ)) {r : ℕ} (hr : r + 1 ≤ rank D + 1) :
    ord (.cut D e₁ e₂) r = power (ord (.cut D e₁ e₂) (r + 1)) := by
  dsimp only [ord]
  have h1 : max r (rank D + 1) = rank D + 1 := Nat.max_eq_right (by omega)
  have h2 : max (r + 1) (rank D + 1) = rank D + 1 := Nat.max_eq_right hr
  have hsub : rank D + 1 - r = (rank D + 1 - (r + 1)) + 1 := by omega
  rw [h1, h2, hsub, expTower]

theorem ord_cut_eq_expTower {Γ : List Formula} (D : Formula)
    (e₁ : Deriv (D :: Γ)) (e₂ : Deriv (neg D :: Γ)) {k r : ℕ}
    (hkr : k ≤ r) (hr : r + 1 ≤ rank D + 1) :
    ord (.cut D e₁ e₂) k = expTower (r - k) (ord (.cut D e₁ e₂) r) := by
  dsimp only [ord]
  have h1 : max k (rank D + 1) = rank D + 1 := Nat.max_eq_right (by omega)
  have h2 : max r (rank D + 1) = rank D + 1 := Nat.max_eq_right (by omega)
  have hsub : rank D + 1 - k = (r - k) + (rank D + 1 - r) := by omega
  rw [h1, h2, hsub, expTower_add]

theorem ord_close_bubble1_lt {Γ : List Formula} {k r : ℕ} {D P : Formula}
    {e₁ : Deriv (D :: Γ)} {e₂ : Deriv (neg D :: Γ)}
    (hkr : k < r + 1) (hrD : r + 1 ≤ rank D + 1) (hrP : rank P + 1 ≤ r)
    {w₁ : Deriv (P :: Γ)} {w₂ : Deriv (neg P :: Γ)}
    (hw₁ : less (ord w₁ (r + 1)) (ord (.cut D e₁ e₂) (r + 1)) = true)
    (hw₂ : less (ord w₂ (r + 1)) (ord (.cut D e₁ e₂) (r + 1)) = true) :
    less (ord (.cut P w₁ w₂) k) (ord (.cut D e₁ e₂) k) = true := by
  let d := Deriv.cut D e₁ e₂
  have h1 : less (ord w₁ r) (power (ord d (r + 1))) = true :=
    less_of_le_of_lt (ord_le_power_succ w₁ r) (by rwa [less_power_power])
  have h2 : less (ord w₂ r) (power (ord d (r + 1))) = true :=
    less_of_le_of_lt (ord_le_power_succ w₂ r) (by rwa [less_power_power])
  have hcutr : ord (.cut P w₁ w₂) r = nsum (ord w₁ r) (ord w₂ r) := by
    dsimp only [ord]
    rw [Nat.max_eq_left hrP, Nat.sub_self, expTower]
  have hrlt : less (ord (.cut P w₁ w₂) r) (ord d r) = true := by
    rw [hcutr, ord_cut_eq_power D e₁ e₂ hrD]
    exact nsum_lt_power (ord_good0 w₁ r) (ord_good0 w₂ r) (ord_good0 d (r + 1)) h1 h2
  have hkle : k ≤ r := by omega
  have hke := ord_le_expTower (.cut P w₁ w₂) hkle
  have hexp := expTower_strictMono hrlt (r - k)
  rw [← ord_cut_eq_expTower D e₁ e₂ hkle hrD] at hexp
  exact less_of_le_of_lt hke hexp

theorem ord_close_bubble2_lt {Γ : List Formula} {k r : ℕ} {D P Q : Formula}
    {e₁ : Deriv (D :: Γ)} {e₂ : Deriv (neg D :: Γ)}
    (hkr : k < r + 1) (hrD : r + 1 ≤ rank D + 1)
    (hrP : rank P + 1 ≤ r) (hrQ : rank Q + 1 ≤ r)
    {w₁ : Deriv (P :: Γ)} {w₂ : Deriv (Q :: Γ)} {w₃ : Deriv (neg P :: neg Q :: Γ)}
    (hw₁ : less (ord w₁ (r + 1)) (ord (.cut D e₁ e₂) (r + 1)) = true)
    (hw₂ : less (ord w₂ (r + 1)) (ord (.cut D e₁ e₂) (r + 1)) = true)
    (hw₃ : less (ord w₃ (r + 1)) (ord (.cut D e₁ e₂) (r + 1)) = true) :
    less (ord (.cut Q w₂
      (.cut P (wkD (fun X hX => by
          rcases List.mem_cons.mp hX with rfl | hX
          · exact List.Mem.head _
          · exact List.Mem.tail _ (List.Mem.tail _ hX)) w₁) w₃)) k)
      (ord (.cut D e₁ e₂) k) = true := by
  let d := Deriv.cut D e₁ e₂
  have h1 : less (ord w₁ r) (power (ord d (r + 1))) = true :=
    less_of_le_of_lt (ord_le_power_succ w₁ r) (by rwa [less_power_power])
  have h2 : less (ord w₂ r) (power (ord d (r + 1))) = true :=
    less_of_le_of_lt (ord_le_power_succ w₂ r) (by rwa [less_power_power])
  have h3 : less (ord w₃ r) (power (ord d (r + 1))) = true :=
    less_of_le_of_lt (ord_le_power_succ w₃ r) (by rwa [less_power_power])
  have h13 : less (nsum (ord w₁ r) (ord w₃ r)) (power (ord d (r + 1))) = true :=
    nsum_lt_power (ord_good0 w₁ r) (ord_good0 w₃ r) (ord_good0 d (r + 1)) h1 h3
  have h213 : less (nsum (ord w₂ r) (nsum (ord w₁ r) (ord w₃ r))) (power (ord d (r + 1))) = true :=
    nsum_lt_power (ord_good0 w₂ r) (nsum_good0 (ord_good0 w₁ r) (ord_good0 w₃ r))
      (ord_good0 d (r + 1)) h2 h13
  let closed := Deriv.cut Q w₂
    (.cut P (wkD (fun X hX => by
      rcases List.mem_cons.mp hX with rfl | hX
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.tail _ hX)) w₁) w₃)
  have hcutr : ord closed r = nsum (ord w₂ r) (nsum (ord w₁ r) (ord w₃ r)) := by
    dsimp only [closed, ord]
    rw [Nat.max_eq_left hrQ, Nat.sub_self, expTower,
      Nat.max_eq_left hrP, Nat.sub_self, expTower, ord_wkD]
  have hrlt : less (ord closed r) (ord d r) = true := by
    rw [hcutr, ord_cut_eq_power D e₁ e₂ hrD]
    exact h213
  have hkle : k ≤ r := by omega
  have hke := ord_le_expTower closed hkle
  have hexp := expTower_strictMono hrlt (r - k)
  rw [← ord_cut_eq_expTower D e₁ e₂ hkle hrD] at hexp
  exact less_of_le_of_lt hke hexp

def closeOrBubble1 (k r : ℕ) {Γ : List Formula} (P : Formula) (hr : rank P + 1 ≤ r)
    (w₁ : Deriv (P :: Γ)) (w₂ : Deriv (neg P :: Γ)) : SuitRes Γ :=
  if k < r + 1 then .done (.cut P w₁ w₂)
  else .bubble1 r P hr w₁ w₂

def closeOrBubble2 (k r : ℕ) {Γ : List Formula} (P Q : Formula)
    (hrP : rank P + 1 ≤ r) (hrQ : rank Q + 1 ≤ r)
    (w₁ : Deriv (P :: Γ)) (w₂ : Deriv (Q :: Γ)) (w₃ : Deriv (neg P :: neg Q :: Γ)) : SuitRes Γ :=
  if k < r + 1 then
    .done (.cut Q w₂
      (.cut P (wkD (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.Mem.head _
        · exact List.Mem.tail _ (List.Mem.tail _ hX)) w₁) w₃))
  else .bubble2 r P Q hrP hrQ w₁ w₂ w₃

private theorem mem_swap12 {A B : Formula} {Γ : List Formula} :
    ∀ X, X ∈ A :: B :: Γ → X ∈ B :: A :: Γ := fun X hX => by
  rcases List.mem_cons.mp hX with rfl | hX
  · exact List.Mem.tail _ (List.Mem.head _)
  · rcases List.mem_cons.mp hX with rfl | hX
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.tail _ hX)

private theorem mem_skip1 {A B : Formula} {Γ : List Formula} :
    ∀ X, X ∈ A :: Γ → X ∈ A :: B :: Γ := fun X hX => by
  rcases List.mem_cons.mp hX with rfl | hX
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.tail _ hX)

private theorem mem_swap123 {A B C : Formula} {Γ : List Formula} :
    ∀ X, X ∈ A :: B :: C :: Γ → X ∈ C :: A :: B :: Γ := fun X hX => by
  rcases List.mem_cons.mp hX with rfl | hX
  · exact List.Mem.tail _ (List.Mem.head _)
  · rcases List.mem_cons.mp hX with rfl | hX
    · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    · rcases List.mem_cons.mp hX with rfl | hX
      · exact List.Mem.head _
      · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hX))

private theorem mem_skip2 {A B C : Formula} {Γ : List Formula} :
    ∀ X, X ∈ A :: Γ → X ∈ A :: B :: C :: Γ := fun X hX => by
  rcases List.mem_cons.mp hX with rfl | hX
  · exact List.Mem.head _
  · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hX))

private theorem principalIn_eq_false (t₁ t₂ : Term) :
    ∀ {Δ : List Formula} (e : Deriv Δ), principalIn (.eq t₁ t₂) e = false := by
  intro Δ e; induction e <;> simp [principalIn, *]

private theorem principalIn_neq_false (t₁ t₂ : Term) :
    ∀ {Δ : List Formula} (e : Deriv Δ), principalIn (.neq t₁ t₂) e = false := by
  intro Δ e; induction e <;> simp [principalIn, *]

/-- Stage 3: find a suitable cut in a boundary-`ind`/boundary-`ax`-free end-piece and reduce it,
    bubbling downward whenever `rank A + 1 ≤ k` until reaching a level `< rank A + 1`. -/
def reduceSuitable (k : ℕ) : {Γ : List Formula} → (d : Deriv Γ) →
    hasBoundaryInd d = false → hasBoundaryAx d = false →
    (∀ F ∈ Γ, principalIn F d = false) → SuitRes Γ
  | _, .ax _, _, hna, _ => by simp [hasBoundaryAx] at hna
  | _, .ind _ _ _ _ _, hni, _, _ => by simp [hasBoundaryInd] at hni
  | _, .orR A B hmem _, _, _, hnp =>
      False.elim (by have h := hnp _ hmem; simp [principalIn] at h)
  | _, .andR A B hmem _ _, _, _, hnp =>
      False.elim (by have h := hnp _ hmem; simp [principalIn] at h)
  | _, .exR A _ hmem _, _, _, hnp =>
      False.elim (by have h := hnp _ hmem; simp [principalIn] at h)
  | _, .allR A hmem _, _, _, hnp =>
      False.elim (by have h := hnp _ hmem; simp [principalIn] at h)
  | Γ, .cut A d₁ d₂, hni, hna, hnp =>
      have hni₁ : hasBoundaryInd d₁ = false := (Bool.or_eq_false_iff.mp hni).1
      have hni₂ : hasBoundaryInd d₂ = false := (Bool.or_eq_false_iff.mp hni).2
      have hna₁ : hasBoundaryAx d₁ = false := (Bool.or_eq_false_iff.mp hna).1
      have hna₂ : hasBoundaryAx d₂ = false := (Bool.or_eq_false_iff.mp hna).2
      have hnp₁ : ∀ F ∈ Γ, principalIn F d₁ = false := fun F hF =>
        (Bool.or_eq_false_iff.mp (hnp F hF)).1
      have hnp₂ : ∀ F ∈ Γ, principalIn F d₂ = false := fun F hF =>
        (Bool.or_eq_false_iff.mp (hnp F hF)).2
      let k' := max k (rank A + 1)
      match hp₁ : principalIn A d₁ with
      | false =>
          have hnp₁' : ∀ F ∈ A :: Γ, principalIn F d₁ = false := fun F hF => by
            rcases List.mem_cons.mp hF with rfl | hF; exact hp₁; exact hnp₁ F hF
          match reduceSuitable k' d₁ hni₁ hna₁ hnp₁' with
          | .done d₁' => .done (.cut A d₁' d₂)
          | .bubble1 r P hr v₁ v₂ =>
              let w₁ : Deriv (P :: Γ) := .cut A (wkD mem_swap12 v₁) (wkD mem_skip1 d₂)
              let w₂ : Deriv (neg P :: Γ) := .cut A (wkD mem_swap12 v₂) (wkD mem_skip1 d₂)
              closeOrBubble1 k r P hr w₁ w₂
          | .bubble2 r P Q hrP hrQ v₁ v₂ v₃ =>
              let w₁ : Deriv (P :: Γ) := .cut A (wkD mem_swap12 v₁) (wkD mem_skip1 d₂)
              let w₂ : Deriv (Q :: Γ) := .cut A (wkD mem_swap12 v₂) (wkD mem_skip1 d₂)
              let w₃ : Deriv (neg P :: neg Q :: Γ) := .cut A (wkD mem_swap123 v₃) (wkD mem_skip2 d₂)
              closeOrBubble2 k r P Q hrP hrQ w₁ w₂ w₃
      | true =>
          match hp₂ : principalIn (neg A) d₂ with
          | false =>
              have hnp₂' : ∀ F ∈ neg A :: Γ, principalIn F d₂ = false := fun F hF => by
                rcases List.mem_cons.mp hF with rfl | hF; exact hp₂; exact hnp₂ F hF
              match reduceSuitable k' d₂ hni₂ hna₂ hnp₂' with
              | .done d₂' => .done (.cut A d₁ d₂')
              | .bubble1 r P hr v₁ v₂ =>
                  let w₁ : Deriv (P :: Γ) := .cut A (wkD mem_skip1 d₁) (wkD mem_swap12 v₁)
                  let w₂ : Deriv (neg P :: Γ) := .cut A (wkD mem_skip1 d₁) (wkD mem_swap12 v₂)
                  closeOrBubble1 k r P hr w₁ w₂
              | .bubble2 r P Q hrP hrQ v₁ v₂ v₃ =>
                  let w₁ : Deriv (P :: Γ) := .cut A (wkD mem_skip1 d₁) (wkD mem_swap12 v₁)
                  let w₂ : Deriv (Q :: Γ) := .cut A (wkD mem_skip1 d₁) (wkD mem_swap12 v₂)
                  let w₃ : Deriv (neg P :: neg Q :: Γ) :=
                    .cut A (wkD mem_skip2 d₁) (wkD mem_swap123 v₃)
                  closeOrBubble2 k r P Q hrP hrQ w₁ w₂ w₃
          | true =>
              -- Suitable cut! Both `A` in `d₁` and `neg A` in `d₂` are boundary-principal.
              match A, d₁, d₂, hp₁, hp₂ with
              | .eq t₁ t₂, d₁, _, hp₁, _ =>
                  False.elim (by rw [principalIn_eq_false t₁ t₂ d₁] at hp₁; exact Bool.noConfusion hp₁)
              | .neq t₁ t₂, d₁, _, hp₁, _ =>
                  False.elim (by rw [principalIn_neq_false t₁ t₂ d₁] at hp₁; exact Bool.noConfusion hp₁)
              | .and B C, d₁, d₂, hp₁, hp₂ =>
                  let ⟨d₁L, d₁R⟩ := stepOneAnd B C d₁ hp₁
                  let d₂' := stepOneOr (neg B) (neg C) d₂ hp₂
                  let w₁ : Deriv (B :: Γ) := .cut (Formula.and B C) (wkD mem_swap12 d₁L) (wkD mem_skip1 d₂)
                  let w₂ : Deriv (C :: Γ) := .cut (Formula.and B C) (wkD mem_swap12 d₁R) (wkD mem_skip1 d₂)
                  let w₃ : Deriv (neg B :: neg C :: Γ) :=
                    .cut (Formula.and B C) (wkD mem_skip2 d₁) (wkD mem_swap123 d₂')
                  closeOrBubble2 k (rank (Formula.and B C)) B C
                    (by simp [rank]) (by simp [rank]) w₁ w₂ w₃
              | .or B C, d₁, d₂, hp₁, hp₂ =>
                  let ⟨d₂L, d₂R⟩ := stepOneAnd (neg B) (neg C) d₂ hp₂
                  let d₁' := stepOneOr B C d₁ hp₁
                  let w₁ : Deriv (neg B :: Γ) := .cut (Formula.or B C) (wkD mem_skip1 d₁) (wkD mem_swap12 d₂L)
                  let w₂ : Deriv (neg C :: Γ) := .cut (Formula.or B C) (wkD mem_skip1 d₁) (wkD mem_swap12 d₂R)
                  let w₃ : Deriv (neg (neg B) :: neg (neg C) :: Γ) := .cut (Formula.or B C)
                    (wkD (fun X hX => by
                      have h := mem_swap123 X hX
                      rw [neg_neg, neg_neg]; exact h) d₁')
                    (wkD mem_skip2 d₂)
                  closeOrBubble2 k (rank (Formula.or B C)) (neg B) (neg C)
                    (by simp [rank, rank_neg]) (by simp [rank, rank_neg]) w₁ w₂ w₃
              | .all B, d₁, d₂, hp₁, hp₂ =>
                  let ⟨t, d₂'⟩ := stepOneEx (neg B) d₂ hp₂
                  let d₁' := stepOneAll B t d₁ hp₁
                  let w₁ : Deriv (subst0F t B :: Γ) :=
                    .cut (Formula.all B) (wkD mem_swap12 d₁') (wkD mem_skip1 d₂)
                  let w₂ : Deriv (neg (subst0F t B) :: Γ) := .cut (Formula.all B)
                    (wkD mem_skip1 d₁)
                    (wkD (fun X hX => by
                      have h := mem_swap12 X hX
                      rwa [subst0F, mapVarF_neg] at h) d₂')
                  closeOrBubble1 k (rank (Formula.all B)) (subst0F t B)
                    (by simp [rank, subst0F, rank_mapVarF]) w₁ w₂
              | .ex B, d₁, d₂, hp₁, hp₂ =>
                  let ⟨t, d₁'⟩ := stepOneEx B d₁ hp₁
                  let d₂' := stepOneAll (neg B) t d₂ hp₂
                  let w₁ : Deriv (subst0F t B :: Γ) :=
                    .cut (Formula.ex B) (wkD mem_swap12 d₁') (wkD mem_skip1 d₂)
                  let w₂ : Deriv (neg (subst0F t B) :: Γ) := .cut (Formula.ex B)
                    (wkD mem_skip1 d₁)
                    (wkD (fun X hX => by
                      have h := mem_swap12 X hX
                      rwa [subst0F, mapVarF_neg] at h) d₂')
                  closeOrBubble1 k (rank (Formula.ex B)) (subst0F t B)
                    (by simp [rank, subst0F, rank_mapVarF]) w₁ w₂

theorem closeOrBubble1_ok {Γ : List Formula} {k r : ℕ} {D P : Formula}
    {e₁ : Deriv (D :: Γ)} {e₂ : Deriv (neg D :: Γ)}
    (hrD : r + 1 ≤ max k (rank D + 1)) (hrP : rank P + 1 ≤ r)
    {w₁ : Deriv (P :: Γ)} {w₂ : Deriv (neg P :: Γ)}
    (hw : ∀ j, r + 1 ≤ j →
      less (ord w₁ j) (ord (.cut D e₁ e₂) j) = true ∧
      less (ord w₂ j) (ord (.cut D e₁ e₂) j) = true) :
    SuitResOK k (.cut D e₁ e₂) (closeOrBubble1 k r P hrP w₁ w₂) := by
  unfold closeOrBubble1
  split
  · rename_i hkr
    have hrD' : r + 1 ≤ rank D + 1 := by omega
    have h := hw (r + 1) (Nat.le_refl _)
    exact ord_close_bubble1_lt hkr hrD' hrP h.1 h.2
  · rename_i hkr
    exact ⟨by omega, hw⟩

theorem closeOrBubble2_ok {Γ : List Formula} {k r : ℕ} {D P Q : Formula}
    {e₁ : Deriv (D :: Γ)} {e₂ : Deriv (neg D :: Γ)}
    (hrD : r + 1 ≤ max k (rank D + 1))
    (hrP : rank P + 1 ≤ r) (hrQ : rank Q + 1 ≤ r)
    {w₁ : Deriv (P :: Γ)} {w₂ : Deriv (Q :: Γ)} {w₃ : Deriv (neg P :: neg Q :: Γ)}
    (hw : ∀ j, r + 1 ≤ j →
      less (ord w₁ j) (ord (.cut D e₁ e₂) j) = true ∧
      less (ord w₂ j) (ord (.cut D e₁ e₂) j) = true ∧
      less (ord w₃ j) (ord (.cut D e₁ e₂) j) = true) :
    SuitResOK k (.cut D e₁ e₂) (closeOrBubble2 k r P Q hrP hrQ w₁ w₂ w₃) := by
  unfold closeOrBubble2
  split
  · rename_i hkr
    have hrD' : r + 1 ≤ rank D + 1 := by omega
    have h := hw (r + 1) (Nat.le_refl _)
    exact ord_close_bubble2_lt hkr hrD' hrP hrQ h.1 h.2.1 h.2.2
  · rename_i hkr
    exact ⟨by omega, hw⟩

theorem ord_cut_lift_left_lt {Γ Δ : List Formula} {A : Formula}
    {d₁ : Deriv (A :: Γ)} {d₂ : Deriv (neg A :: Γ)}
    {v : Deriv (A :: Δ)} {d₂w : Deriv (neg A :: Δ)} {j : ℕ}
    (hv : less (ord v (max j (rank A + 1))) (ord d₁ (max j (rank A + 1))) = true)
    (hd₂ : ord d₂w (max j (rank A + 1)) = ord d₂ (max j (rank A + 1))) :
    less (ord (.cut A v d₂w) j) (ord (.cut A d₁ d₂) j) = true := by
  dsimp only [ord]
  rw [hd₂]
  let m := max j (rank A + 1)
  exact expTower_strictMono (nsum_lt_left (ord_good0 v m) (ord_good0 d₁ m) (ord_good0 d₂ m) hv) (m - j)

theorem ord_cut_lift_right_lt {Γ Δ : List Formula} {A : Formula}
    {d₁ : Deriv (A :: Γ)} {d₂ : Deriv (neg A :: Γ)}
    {d₁w : Deriv (A :: Δ)} {v : Deriv (neg A :: Δ)} {j : ℕ}
    (hd₁ : ord d₁w (max j (rank A + 1)) = ord d₁ (max j (rank A + 1)))
    (hv : less (ord v (max j (rank A + 1))) (ord d₂ (max j (rank A + 1))) = true) :
    less (ord (.cut A d₁w v) j) (ord (.cut A d₁ d₂) j) = true := by
  dsimp only [ord]
  rw [hd₁]
  let m := max j (rank A + 1)
  exact expTower_strictMono (nsum_lt_right (ord_good0 d₁ m) (ord_good0 v m) (ord_good0 d₂ m) hv) (m - j)

theorem reduceSuitable_ok : ∀ (k : ℕ) {Γ : List Formula} (d : Deriv Γ)
    (hni : hasBoundaryInd d = false) (hna : hasBoundaryAx d = false)
    (hnp : ∀ F ∈ Γ, principalIn F d = false),
    SuitResOK k d (reduceSuitable k d hni hna hnp)
  | _, _, .ax _, _, hna, _ => by simp [hasBoundaryAx] at hna
  | _, _, .ind _ _ _ _ _, hni, _, _ => by simp [hasBoundaryInd] at hni
  | _, _, .orR _ _ hmem _, _, _, hnp =>
      False.elim (by have h := hnp _ hmem; simp [principalIn] at h)
  | _, _, .andR _ _ hmem _ _, _, _, hnp =>
      False.elim (by have h := hnp _ hmem; simp [principalIn] at h)
  | _, _, .exR _ _ hmem _, _, _, hnp =>
      False.elim (by have h := hnp _ hmem; simp [principalIn] at h)
  | _, _, .allR _ hmem _, _, _, hnp =>
      False.elim (by have h := hnp _ hmem; simp [principalIn] at h)
  | k, Γ, .cut A d₁ d₂, hni, hna, hnp => by
      dsimp only [reduceSuitable]
      let k' := max k (rank A + 1)
      split
      · rename_i hp₁
        have hni₁ : hasBoundaryInd d₁ = false := (Bool.or_eq_false_iff.mp hni).1
        have hna₁ : hasBoundaryAx d₁ = false := (Bool.or_eq_false_iff.mp hna).1
        have hnp₁' : ∀ F ∈ A :: Γ, principalIn F d₁ = false := fun F hF => by
          rcases List.mem_cons.mp hF with rfl | hF
          · exact hp₁
          · exact (Bool.or_eq_false_iff.mp (hnp F hF)).1
        have ih := reduceSuitable_ok k' d₁ hni₁ hna₁ hnp₁'
        cases hres : reduceSuitable k' d₁ hni₁ hna₁ hnp₁' with
        | done d₁' =>
          rw [hres] at ih
          exact ord_cut_lift_left_lt ih rfl
        | bubble1 r P hr v₁ v₂ =>
          rw [hres] at ih
          refine closeOrBubble1_ok ih.1 hr (fun j hj => ?_)
          have hm : r + 1 ≤ max j (rank A + 1) := Nat.le_trans hj (Nat.le_max_left _ _)
          have h := ih.2 (max j (rank A + 1)) hm
          exact ⟨ord_cut_lift_left_lt (by rw [ord_wkD]; exact h.1) (ord_wkD _ d₂ _),
            ord_cut_lift_left_lt (by rw [ord_wkD]; exact h.2) (ord_wkD _ d₂ _)⟩
        | bubble2 r P Q hrP hrQ v₁ v₂ v₃ =>
          rw [hres] at ih
          refine closeOrBubble2_ok ih.1 hrP hrQ (fun j hj => ?_)
          have hm : r + 1 ≤ max j (rank A + 1) := Nat.le_trans hj (Nat.le_max_left _ _)
          have h := ih.2 (max j (rank A + 1)) hm
          exact ⟨ord_cut_lift_left_lt (by rw [ord_wkD]; exact h.1) (ord_wkD _ d₂ _),
            ord_cut_lift_left_lt (by rw [ord_wkD]; exact h.2.1) (ord_wkD _ d₂ _),
            ord_cut_lift_left_lt (by rw [ord_wkD]; exact h.2.2) (ord_wkD _ d₂ _)⟩
      · rename_i hp₁
        split
        · rename_i hp₂
          have hni₂ : hasBoundaryInd d₂ = false := (Bool.or_eq_false_iff.mp hni).2
          have hna₂ : hasBoundaryAx d₂ = false := (Bool.or_eq_false_iff.mp hna).2
          have hnp₂' : ∀ F ∈ neg A :: Γ, principalIn F d₂ = false := fun F hF => by
            rcases List.mem_cons.mp hF with rfl | hF
            · exact hp₂
            · exact (Bool.or_eq_false_iff.mp (hnp F hF)).2
          have ih := reduceSuitable_ok k' d₂ hni₂ hna₂ hnp₂'
          cases hres : reduceSuitable k' d₂ hni₂ hna₂ hnp₂' with
          | done d₂' =>
            rw [hres] at ih
            exact ord_cut_lift_right_lt rfl ih
          | bubble1 r P hr v₁ v₂ =>
            rw [hres] at ih
            refine closeOrBubble1_ok ih.1 hr (fun j hj => ?_)
            have hm : r + 1 ≤ max j (rank A + 1) := Nat.le_trans hj (Nat.le_max_left _ _)
            have h := ih.2 (max j (rank A + 1)) hm
            exact ⟨ord_cut_lift_right_lt (ord_wkD _ d₁ _) (by rw [ord_wkD]; exact h.1),
              ord_cut_lift_right_lt (ord_wkD _ d₁ _) (by rw [ord_wkD]; exact h.2)⟩
          | bubble2 r P Q hrP hrQ v₁ v₂ v₃ =>
            rw [hres] at ih
            refine closeOrBubble2_ok ih.1 hrP hrQ (fun j hj => ?_)
            have hm : r + 1 ≤ max j (rank A + 1) := Nat.le_trans hj (Nat.le_max_left _ _)
            have h := ih.2 (max j (rank A + 1)) hm
            exact ⟨ord_cut_lift_right_lt (ord_wkD _ d₁ _) (by rw [ord_wkD]; exact h.1),
              ord_cut_lift_right_lt (ord_wkD _ d₁ _) (by rw [ord_wkD]; exact h.2.1),
              ord_cut_lift_right_lt (ord_wkD _ d₁ _) (by rw [ord_wkD]; exact h.2.2)⟩
        · rename_i hp₂
          cases A with
          | eq t₁ t₂ =>
              exfalso
              have : ∀ {Δ} (e : Deriv Δ), principalIn (.eq t₁ t₂) e = false := by
                intro Δ e; induction e <;> simp [principalIn, *]
              rw [this] at hp₁; exact Bool.noConfusion hp₁
          | neq t₁ t₂ =>
              exfalso
              have : ∀ {Δ} (e : Deriv Δ), principalIn (.neq t₁ t₂) e = false := by
                intro Δ e; induction e <;> simp [principalIn, *]
              rw [this] at hp₁; exact Bool.noConfusion hp₁
          | and B C =>
              refine closeOrBubble2_ok (Nat.le_max_right k (rank (Formula.and B C) + 1))
                (by simp [rank]) (by simp [rank]) (fun j _ => ?_)
              have hA := ord_stepOneAnd_lt B C d₁ hp₁ (max j (rank (Formula.and B C) + 1))
              have hO := ord_stepOneOr_lt (neg B) (neg C) d₂ hp₂ (max j (rank (Formula.and B C) + 1))
              exact ⟨ord_cut_lift_left_lt (by rw [ord_wkD]; exact hA.1) (ord_wkD _ d₂ _),
                ord_cut_lift_left_lt (by rw [ord_wkD]; exact hA.2) (ord_wkD _ d₂ _),
                ord_cut_lift_right_lt (ord_wkD _ d₁ _) (by rw [ord_wkD]; exact hO)⟩
          | or B C =>
              refine closeOrBubble2_ok (Nat.le_max_right k (rank (Formula.or B C) + 1))
                (by simp [rank, rank_neg]) (by simp [rank, rank_neg]) (fun j _ => ?_)
              have hA := ord_stepOneAnd_lt (neg B) (neg C) d₂ hp₂ (max j (rank (Formula.or B C) + 1))
              have hO := ord_stepOneOr_lt B C d₁ hp₁ (max j (rank (Formula.or B C) + 1))
              exact ⟨ord_cut_lift_right_lt (ord_wkD _ d₁ _) (by rw [ord_wkD]; exact hA.1),
                ord_cut_lift_right_lt (ord_wkD _ d₁ _) (by rw [ord_wkD]; exact hA.2),
                ord_cut_lift_left_lt (by rw [ord_wkD]; exact hO) (ord_wkD _ d₂ _)⟩
          | all B =>
              refine closeOrBubble1_ok (Nat.le_max_right k (rank (Formula.all B) + 1))
                (by simp [rank, subst0F, rank_mapVarF]) (fun j _ => ?_)
              have hAll := ord_stepOneAll_lt B (stepOneEx (neg B) d₂ hp₂).1 d₁ hp₁
                (max j (rank (Formula.all B) + 1))
              have hEx := ord_stepOneEx_lt (neg B) d₂ hp₂ (max j (rank (Formula.all B) + 1))
              exact ⟨ord_cut_lift_left_lt (by rw [ord_wkD]; exact hAll) (ord_wkD _ d₂ _),
                ord_cut_lift_right_lt (ord_wkD _ d₁ _) (by rw [ord_wkD]; exact hEx)⟩
          | ex B =>
              refine closeOrBubble1_ok (Nat.le_max_right k (rank (Formula.ex B) + 1))
                (by simp [rank, subst0F, rank_mapVarF]) (fun j _ => ?_)
              have hEx := ord_stepOneEx_lt B d₁ hp₁ (max j (rank (Formula.ex B) + 1))
              have hAll := ord_stepOneAll_lt (neg B) (stepOneEx B d₁ hp₁).1 d₂ hp₂
                (max j (rank (Formula.ex B) + 1))
              exact ⟨ord_cut_lift_left_lt (by rw [ord_wkD]; exact hEx) (ord_wkD _ d₂ _),
                ord_cut_lift_right_lt (ord_wkD _ d₁ _) (by rw [ord_wkD]; exact hAll)⟩

/-- Complete, choice-free Gentzen 1938 one-step reduction on any supposed PA contradiction `Deriv []`. -/
def step (d : Deriv []) : Deriv [] :=
  let hNil : ClosedSeq [] := fun _ h => nomatch h
  let d0 := closeD hNil d
  have hcc : ClosedCuts d0 := closedCuts_closeD hNil d
  match hi : hasBoundaryInd d0 with
  | true => reduceBoundaryInd hNil d0 hcc hi
  | false =>
      match ha : hasBoundaryAx d0 with
      | true =>
          match reduceBoundaryAx hNil d0 hcc ha with
          | .done d' => d'
          | .bubble _ hmem _ => nomatch hmem
      | false =>
          match hres : reduceSuitable 0 d0 hi ha (fun _ h => nomatch h) with
          | .done d' => d'
          | .bubble1 r _ _ _ _ =>
              False.elim (by
                have h := reduceSuitable_ok 0 d0 hi ha (fun _ h => nomatch h)
                rw [hres] at h
                exact Nat.not_succ_le_zero r h.1)
          | .bubble2 r _ _ _ _ _ _ _ =>
              False.elim (by
                have h := reduceSuitable_ok 0 d0 hi ha (fun _ h => nomatch h)
                rw [hres] at h
                exact Nat.not_succ_le_zero r h.1)

private theorem closedNil : ClosedSeq [] := fun _ h => nomatch h

/-- Main one-step strict descent theorem: every application of `step` strictly lowers `gentzenOrd`
    under the actual comparator `EffectiveSelfIndexedEpsilon.less` (zero neutral steps). -/
theorem gentzenOrd_step_lt (d : Deriv []) :
    less (gentzenOrd (step d)) (gentzenOrd d) = true := by
  unfold gentzenOrd step
  dsimp only
  rw [← ord_closeD closedNil d 0]
  split
  · rename_i hi
    exact ord_reduceBoundaryInd_lt closedNil _ (closedCuts_closeD closedNil d) hi 0
  · rename_i hi
    split
    · rename_i ha
      split
      · rename_i d' hres
        exact ord_reduceBoundaryAx_done closedNil _ (closedCuts_closeD closedNil d) ha d' hres 0
      · rename_i L hmem hL
        exact nomatch hmem
    · rename_i ha
      have hok := reduceSuitable_ok 0 (closeD closedNil d) hi ha (fun _ h => nomatch h)
      split
      · rename_i d' hres
        rw [hres] at hok
        exact hok
      · rename_i r P hr v₁ v₂ hres
        rw [hres] at hok
        exact False.elim (Nat.not_succ_le_zero r hok.1)
      · rename_i r P Q hrP hrQ v₁ v₂ v₃ hres
        rw [hres] at hok
        exact False.elim (Nat.not_succ_le_zero r hok.1)

/-- The `ε₀` subgrammar of `EffectiveSelfIndexedEpsilon.Code`. -/
abbrev Eps0Code := { c : Code // valid c = true ∧ belowEps0 c = true }

/-- Strict descending sequence of `ε₀` codes produced from any supposed PA contradiction `d : Deriv []`. -/
def descent (d : Deriv []) (n : ℕ) : Code :=
  gentzenOrd (Nat.iterate step n d)

theorem descent_good0 (d : Deriv []) (n : ℕ) : Good0 (descent d n) :=
  ord_good0 _ 0

theorem descent_strict (d : Deriv []) (n : ℕ) :
    less (descent d (n + 1)) (descent d n) = true := by
  simp only [descent, Function.iterate_succ_apply']
  exact gentzenOrd_step_lt _

/-- Unconditional PA consistency from well-foundedness of `less` on `Eps0Code`
    (zero abstract `step` hypothesis). -/
theorem pa_consistent_of_eps0_wf
    (hwf : WellFounded (fun a b : Eps0Code => less a.1 b.1 = true)) :
    IsEmpty (Deriv []) := by
  refine ⟨fun d => ?_⟩
  let seq : ℕ → Eps0Code := fun n => ⟨descent d n, descent_good0 d n⟩
  have hdec : ∀ n, less (seq (n + 1)).1 (seq n).1 = true := descent_strict d
  have hacc : ∀ x : Eps0Code, (∀ n, seq n ≠ x) := by
    intro x
    refine hwf.induction (C := fun y => ∀ n, seq n ≠ y) x (fun y ih => ?_)
    intro n hny
    exact ih (seq (n + 1)) (hny ▸ hdec n) (n + 1) rfl
  exact hacc (seq 0) 0 rfl

/-! ## Section 5: Verification Against Dot's Nonprincipal Cut-Commutation Obstruction & `R1Calculator` Checks -/

/-- Dot's nonprincipal cut-commutation configuration: a cut on `dotA = (0 = 0 ∧ 0 = 0)`
    whose right premise ends in an `orR` on the nonprincipal formula `dotB = (0 = 0 ∨ 0 = 0)`.
    On `PaUseEps0Descent`'s height-based measure, commuting the cut past `orR` jumps uphill
    (`ω² → ω³`, see `2026-12-17-DotPaCutCommutation.lean`). On Gentzen's local degree-indexed
    `gentzenOrd`, it descends strictly (`ω^(ω^4) + 1 < ω^(ω^5)`). -/
private def dotF : Formula := .eq .zero .zero
private def dotA : Formula := .and dotF dotF
private def dotB : Formula := .or dotF dotF

private def dotAxF : Deriv [dotF] :=
  .ax (fun _ => ⟨dotF, List.Mem.head _, rfl, rfl⟩)

private def dotLeft : Deriv [dotA] :=
  .andR dotF dotF (List.Mem.head _)
    (wkD (fun _ h => by rcases List.mem_cons.mp h with rfl | h; exact List.Mem.head _; exact nomatch h) dotAxF)
    (wkD (fun _ h => by rcases List.mem_cons.mp h with rfl | h; exact List.Mem.head _; exact nomatch h) dotAxF)

private def dotRightBody : Deriv [dotF, dotF, neg dotA, dotB] :=
  .ax (fun _ => ⟨dotF, List.Mem.head _, rfl, rfl⟩)

private def dotRight : Deriv [neg dotA, dotB] :=
  .orR dotF dotF (List.Mem.tail _ (List.Mem.head _)) dotRightBody

def dotOriginal : Deriv [dotB] :=
  .cut dotA (wkD mem_skip1 dotLeft) dotRight

def dotCommuted : Deriv [dotB] :=
  .orR dotF dotF (List.Mem.head _)
    (.cut dotA
      (wkD (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.Mem.head _
        · exact nomatch hX) dotLeft)
      (wkD (fun X hX => by
        rcases List.mem_cons.mp hX with rfl | hX
        · exact List.Mem.tail _ (List.Mem.head _)
        · rcases List.mem_cons.mp hX with rfl | hX
          · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
          · rcases List.mem_cons.mp hX with rfl | hX
            · exact List.Mem.head _
            · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ hX))) dotRightBody))

/-- Direct proof that commuting the cut past `orR` in Dot's configuration strictly lowers
    `gentzenOrd` under `EffectiveSelfIndexedEpsilon.less`. -/
theorem dot_commutation_gentzenOrd_lt :
    less (gentzenOrd dotCommuted) (gentzenOrd dotOriginal) = true := by
  unfold gentzenOrd dotCommuted dotOriginal dotRight
  simp only [ord, ord_wkD]
  have hrank : max 0 (rank dotA + 1) = 2 := by rfl
  rw [hrank]
  have h0g : Good0 .zero := ⟨rfl, rfl⟩
  have h1g : Good0 oneCode := power_good0 h0g
  have h0lt1 : less .zero oneCode = true := by simp [oneCode, less]
  have hrb_lt : less (ord dotRightBody 2) (nsum (ord dotRightBody 2) oneCode) = true := by
    have h0 := nsum_lt_right (ord_good0 dotRightBody 2) h0g h1g h0lt1
    rwa [nsum_zero_right] at h0
  have hinner :
      less (nsum (ord dotLeft 2) (ord dotRightBody 2))
           (nsum (ord dotLeft 2) (nsum (ord dotRightBody 2) oneCode)) = true :=
    nsum_lt_right (ord_good0 dotLeft 2) (ord_good0 dotRightBody 2)
      (nsum_good0 (ord_good0 dotRightBody 2) h1g) hrb_lt
  have hexp :
      less (expTower 2 (nsum (ord dotLeft 2) (ord dotRightBody 2)))
           (expTower 2 (nsum (ord dotLeft 2) (nsum (ord dotRightBody 2) oneCode))) = true :=
    expTower_strictMono hinner 2
  have hgoodL := expTower_good0 (nsum_good0 (ord_good0 dotLeft 2) (ord_good0 dotRightBody 2)) 2
  have hgoodR1 := power_good0 (nsum_good0 (ord_good0 dotLeft 2)
    (nsum_good0 (ord_good0 dotRightBody 2) h1g))
  have hne : power (nsum (ord dotLeft 2) (nsum (ord dotRightBody 2) oneCode)) ≠ .zero := by
    cases nsum (ord dotLeft 2) (nsum (ord dotRightBody 2) oneCode) <;> simp [power]
  change less (nsum (expTower 2 (nsum (ord dotLeft 2) (ord dotRightBody 2))) oneCode)
    (power (power (nsum (ord dotLeft 2) (nsum (ord dotRightBody 2) oneCode)))) = true
  exact nsum_lt_power hgoodL h1g hgoodR1 hexp
    (oneCode_lt_power_of_ne_zero hgoodR1 hne)

section R1CalculatorChecks

open R1Calculator

private def rZero : ONote := .zero
private def rOne : ONote := .oadd .zero 1 .zero
private def rTwo : ONote := .oadd .zero 2 .zero
private def rThree : ONote := .oadd .zero 3 .zero
private def rFour : ONote := .oadd .zero 4 .zero
private def rFive : ONote := .oadd .zero 5 .zero
private def rOmega : ONote := .oadd rOne 1 .zero
private def rOmega2 : ONote := .oadd rTwo 1 .zero
private def rOmega3 : ONote := .oadd rThree 1 .zero
private def rOmega4 : ONote := .oadd rFour 1 .zero
private def rOmega5 : ONote := .oadd rFive 1 .zero
private def rOmegaPowOmega4 : ONote := .oadd rOmega4 1 .zero
private def rOmegaPowOmega4Plus1 : ONote := .oadd rOmega4 1 rOne
private def rOmegaPowOmega5 : ONote := .oadd rOmega5 1 .zero

/-- Concrete `< ε₀` corroboration via `R1Calculator`'s `endpoint` and `intervalCheck` (`by decide`)
    for the ordinals appearing in Dot's commutation example (`ω²`, `ω³`, `ω^(ω^4) + 1`, `ω^(ω^5)`). -/
theorem r1calc_pa_use_checks :
    endpoint rOmega = .oadd rOne 1 rOne ∧
    intervalCheck ⟨rOmega, by decide⟩ ⟨rOmega2, by decide⟩ = false ∧
    endpoint rOmega2 = .oadd rTwo 1 rTwo ∧
    intervalCheck ⟨rOmega2, by decide⟩ ⟨.oadd rTwo 1 rOne, by decide⟩ = true ∧
    endpoint rOmega3 = .oadd rThree 1 rThree ∧
    endpoint rOmegaPowOmega4 = .oadd rOmega4 1 (.oadd rFour 1 rFour) ∧
    intervalCheck ⟨rOmegaPowOmega4, by decide⟩ ⟨rOmegaPowOmega4Plus1, by decide⟩ = true ∧
    endpoint rOmegaPowOmega5 = .oadd rOmega5 1 (.oadd rFive 1 rFive) ∧
    intervalCheck ⟨rOmegaPowOmega4Plus1, by decide⟩ ⟨rOmegaPowOmega5, by decide⟩ = false := by
  decide

end R1CalculatorChecks

end LogicUnity.CrossRepo.PaUseGentzenDescent

#print axioms LogicUnity.CrossRepo.PaUseGentzenDescent.step
#print axioms LogicUnity.CrossRepo.PaUseGentzenDescent.gentzenOrd
#print axioms LogicUnity.CrossRepo.PaUseGentzenDescent.gentzenOrd_step_lt
#print axioms LogicUnity.CrossRepo.PaUseGentzenDescent.descent
#print axioms LogicUnity.CrossRepo.PaUseGentzenDescent.descent_strict
#print axioms LogicUnity.CrossRepo.PaUseGentzenDescent.pa_consistent_of_eps0_wf
#print axioms LogicUnity.CrossRepo.PaUseGentzenDescent.dot_commutation_gentzenOrd_lt
#print axioms LogicUnity.CrossRepo.PaUseGentzenDescent.r1calc_pa_use_checks

