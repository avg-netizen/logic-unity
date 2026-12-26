import LogicUnity.CrossRepo.GeminiRecoverCompCoinc
import LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel

/-!
# RECOVER (Row 12 / Row 24): First-Divergence-Upward Law on Pure-Application Trees & Unconditional All-`n` `Fin 2` Invariance for `{w, u}`

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`) of
`BLOCKED-OPUS56.md` by proving general, stage-independent (`∀ n`) laws for arbitrary
pure-application trees (`IsPureApp w u`, built from `w : Code` using `.app` alone,
including arbitrarily deeply nested words with `crit u = crit w` where `w` is not an
immediate child of `u`):

1. **Universal Eventual `κ`-Shift & Critical Bounds** (in any `EmbeddingAlgebra α`):
   - `pureApp_act_kappa`: for every `p : PureApp` and `k ≥ p.depth`,
     `E.act (p.evalAlg E g) (kappa E g k) = kappa E g (k + 1)`.
   - `pureApp_crit_ge_kappa_zero`, `pureApp_crit_le_kappa`:
     `kappa E g 0 ≤ E.crit (p.evalAlg E g) ≤ kappa E g p.depth`.
2. **Universal First-Divergence-Upward Law** (in any `EmbeddingAlgebra α` where
   elements move everything at or above their critical point):
   - `pureApp_first_diverge`: every `p : PureApp` satisfies either `p = .gen`, or
     `kappa E g 0 < E.crit (p.evalAlg E g)`, or there exists `t : ℕ` such that
     `(∀ j < t, E.act (p.evalAlg E g) (kappa E g j) = kappa E g (j + 1)) ∧
      kappa E g (t + 1) < E.act (p.evalAlg E g) (kappa E g t)`.
   - Corollary `pureApp_ne_gen_of_ne`: no non-trivial pure-application tree `p ≠ .gen`
     evaluates to `g`.
3. **Unconditional All-`n` `Fin 2` Invariance (Zero `Leveled`, Zero Stage Bounds, Zero `PairSep`)**:
   - `two_invariant_pair_pureApp`: for arbitrary limit ranks `o, o'`, arbitrary strong
     movers `z : Self ho`, `z' : Self ho'`, any `w : Code`, and any `u : Code` with
     `IsPureApp w u`, `Observes Cmp z {w, u} P ↔ Observes Cmp' z' {w, u} P`.
   - `two_invariant_pair_appPrefix_pureApp`: the same after any finite list of left
     applications `a₁ · (a₂ · ... · ·)`.
   - `two_invariant_pair_pureApp_both`: for any two `u₁, u₂` with `IsPureApp w u₁` and
     `IsPureApp w u₂` satisfying `PairSep z u₁ u₂`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverPureAppPair

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open GeminiRecoverCompCoinc GeminiRecoverAppPrefixCancel
open scoped Classical

universe u v

/-! ## Section 1. Pure-Application Trees & General `EmbeddingAlgebra` Laws -/

/-- Binary trees of pure left-distributive applications over a single base generator. -/
inductive PureApp : Type
  | gen : PureApp
  | app : PureApp → PureApp → PureApp
  deriving DecidableEq, Repr

namespace PureApp

/-- Application depth of a pure-application tree. -/
def depth : PureApp → ℕ
  | .gen => 0
  | .app a b => max a.depth b.depth + 1

/-- Evaluation of a `PureApp` tree over a generator `g` in an `EmbeddingAlgebra α`. -/
def evalAlg {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (E : EmbeddingAlgebra α) (g : E.A) : PureApp → E.A
  | .gen => g
  | .app a b => E.app (a.evalAlg E g) (b.evalAlg E g)

/-- Substitution of a `Code` `w` into a `PureApp` tree. -/
def toCode (w : Code) : PureApp → Code
  | .gen => w
  | .app a b => .app (a.toCode w) (b.toCode w)

end PureApp

/-- Predicate: `u : Code` is built from `w : Code` using `.app` alone. -/
inductive IsPureApp (w : Code) : Code → Prop
  | base : IsPureApp w w
  | app {a b : Code} : IsPureApp w a → IsPureApp w b → IsPureApp w (.app a b)

theorem isPureApp_iff_exists_pureApp (w u : Code) :
    IsPureApp w u ↔ ∃ p : PureApp, p.toCode w = u := by
  constructor
  · intro h
    induction h with
    | base => exact ⟨.gen, rfl⟩
    | app _ _ iha ihb =>
      obtain ⟨pa, rfl⟩ := iha
      obtain ⟨pb, rfl⟩ := ihb
      exact ⟨.app pa pb, rfl⟩
  · rintro ⟨p, rfl⟩
    induction p with
    | gen => exact .base
    | app a b iha ihb => exact .app iha ihb

/-- Right-nested self-application tower `w, w · w, w · (w · w), ...`. -/
def rightSelfIter (w : Code) : ℕ → Code
  | 0 => w
  | k + 1 => .app w (rightSelfIter w k)

/-- Left-nested powers `w, w · w, (w · w) · w, ...`. -/
def leftPow (w : Code) : ℕ → Code
  | 0 => w
  | m + 1 => .app (leftPow w m) w

theorem isPureApp_leftPow (w : Code) (m : ℕ) : IsPureApp w (leftPow w m) := by
  induction m with
  | zero => exact .base
  | succ k ih => exact .app ih .base

theorem isPureApp_rightSelfIter (w : Code) (k : ℕ) : IsPureApp w (rightSelfIter w k) := by
  induction k with
  | zero => exact .base
  | succ k ih => exact .app .base ih

section AlgebraLaws

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] (E : EmbeddingAlgebra α)

theorem kappa_strictMono_alg (g : E.A) : StrictMono (kappa E g) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => exact E.crit_lt g
  | succ k ih => exact E.act_strictMono g ih

theorem kappa_le_of_le (g : E.A) {m n : ℕ} (h : m ≤ n) : kappa E g m ≤ kappa E g n :=
  (kappa_strictMono_alg E g).monotone h

/-- **Universal Eventual `κ`-Shift Law**: for every pure-application tree `p` over `g`
    and every `k ≥ p.depth`, `(p.evalAlg E g)(κ_k) = κ_{k+1}`. -/
theorem pureApp_act_kappa (g : E.A) (p : PureApp) :
    ∀ k : ℕ, p.depth ≤ k → E.act (p.evalAlg E g) (kappa E g k) = kappa E g (k + 1) := by
  induction p with
  | gen =>
    intro k _
    rfl
  | app a b iha ihb =>
    intro k hk
    have hpos : 0 < k := by
      simp only [PureApp.depth] at hk
      omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hja : a.depth ≤ j := by
      simp only [PureApp.depth] at hk
      omega
    have hjb : b.depth ≤ j := by
      simp only [PureApp.depth] at hk
      omega
    have hka : a.depth ≤ j + 1 := Nat.le_succ_of_le hja
    have ha_j : E.act (a.evalAlg E g) (kappa E g j) = kappa E g (j + 1) := iha j hja
    have hb_j : E.act (b.evalAlg E g) (kappa E g j) = kappa E g (j + 1) := ihb j hjb
    have ha_k : E.act (a.evalAlg E g) (kappa E g (j + 1)) = kappa E g (j + 2) := iha (j + 1) hka
    change E.act (E.app (a.evalAlg E g) (b.evalAlg E g)) (kappa E g (j + 1)) = kappa E g (j + 2)
    rw [← ha_j, E.act_app, hb_j, ha_k]

/-- Lower bound on the critical point of any pure-application tree over `g`. -/
theorem pureApp_crit_ge_kappa_zero (g : E.A) (p : PureApp) :
    kappa E g 0 ≤ E.crit (p.evalAlg E g) := by
  induction p with
  | gen => exact le_rfl
  | app a b _ ihb =>
    change kappa E g 0 ≤ E.crit (E.app (a.evalAlg E g) (b.evalAlg E g))
    rw [E.crit_app]
    exact ihb.trans ((E.act_strictMono (a.evalAlg E g)).le_apply)

/-- Upper bound on the critical point of any pure-application tree over `g`. -/
theorem pureApp_crit_le_kappa (g : E.A) (p : PureApp) :
    E.crit (p.evalAlg E g) ≤ kappa E g p.depth := by
  by_contra hlt
  push Not at hlt
  have hfix : E.act (p.evalAlg E g) (kappa E g p.depth) = kappa E g p.depth :=
    E.crit_fix (p.evalAlg E g) (kappa E g p.depth) hlt
  rw [pureApp_act_kappa E g p p.depth le_rfl] at hfix
  exact (kappa_strictMono_alg E g (Nat.lt_succ_self p.depth)).ne' hfix

/-- **Universal First-Divergence-Upward Law**: in any `EmbeddingAlgebra` where every
    element moves every point at or above its critical point, every pure-application tree
    `p` over `g` either is `.gen`, or has `crit(p) > κ_0`, or first diverges from `g` on
    the `κ`-orbit strictly upward: `∀ j < t, p(κ_j) = κ_{j+1}` and `κ_{t+1} < p(κ_t)`. -/
theorem pureApp_first_diverge
    (hmove : ∀ (a : E.A) (x : α), E.crit a ≤ x → x < E.act a x)
    (g : E.A) (p : PureApp) :
    p = .gen ∨
    kappa E g 0 < E.crit (p.evalAlg E g) ∨
    ∃ t : ℕ,
      (∀ j < t, E.act (p.evalAlg E g) (kappa E g j) = kappa E g (j + 1)) ∧
      kappa E g (t + 1) < E.act (p.evalAlg E g) (kappa E g t) := by
  induction p with
  | gen => exact Or.inl rfl
  | app a b _ ihb =>
    by_cases hcrit_gt : kappa E g 0 < E.crit (E.app (a.evalAlg E g) (b.evalAlg E g))
    · exact Or.inr (Or.inl hcrit_gt)
    · have hcrit_eq : E.crit (E.app (a.evalAlg E g) (b.evalAlg E g)) = kappa E g 0 :=
        le_antisymm (not_lt.mp hcrit_gt) (pureApp_crit_ge_kappa_zero E g (.app a b))
      have hb_crit_ge : kappa E g 0 ≤ E.crit (b.evalAlg E g) :=
        pureApp_crit_ge_kappa_zero E g b
      have hb_crit_le : E.crit (b.evalAlg E g) ≤ kappa E g 0 := by
        have h1 : E.crit (b.evalAlg E g) ≤ E.act (a.evalAlg E g) (E.crit (b.evalAlg E g)) :=
          (E.act_strictMono (a.evalAlg E g)).le_apply
        rw [← E.crit_app] at h1
        exact h1.trans hcrit_eq.le
      have hb_crit_eq : E.crit (b.evalAlg E g) = kappa E g 0 :=
        le_antisymm hb_crit_le hb_crit_ge
      have ha_crit_gt : kappa E g 0 < E.crit (a.evalAlg E g) := by
        by_contra hle
        push Not at hle
        have hlt := hmove (a.evalAlg E g) (kappa E g 0) hle
        have hlt' : kappa E g 0 < E.act (a.evalAlg E g) (E.crit (b.evalAlg E g)) := by
          rwa [hb_crit_eq]
        rw [← E.crit_app, hcrit_eq] at hlt'
        exact lt_irrefl _ hlt'
      -- Find unique `r` with `κ_r < crit(a) ≤ κ_{r+1}` using `pureApp_crit_le_kappa`.
      have hex_a : ∃ k : ℕ, E.crit (a.evalAlg E g) ≤ kappa E g k :=
        ⟨a.depth, pureApp_crit_le_kappa E g a⟩
      let k := Nat.find hex_a
      have hk_spec : E.crit (a.evalAlg E g) ≤ kappa E g k := Nat.find_spec hex_a
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        rw [hk_eq] at hk_spec
        exact ha_crit_gt.not_ge hk_spec
      let r := k - 1
      have hr_succ : r + 1 = k := by omega
      have hr_lt : kappa E g r < E.crit (a.evalAlg E g) :=
        not_le.mp (Nat.find_min hex_a (show r < k by omega))
      have hr_le : E.crit (a.evalAlg E g) ≤ kappa E g (r + 1) := by
        rw [hr_succ]; exact hk_spec
      -- Helper: for `j ≤ r`, `a` fixes `κ_j`, so `(a · b)(κ_j) = a(b(κ_j))`.
      have hab_eq : ∀ j ≤ r,
          E.act ((PureApp.app a b).evalAlg E g) (kappa E g j) =
            E.act (a.evalAlg E g) (E.act (b.evalAlg E g) (kappa E g j)) := by
        intro j hj
        change E.act (E.app (a.evalAlg E g) (b.evalAlg E g)) (kappa E g j) = _
        have hfix : E.act (a.evalAlg E g) (kappa E g j) = kappa E g j :=
          E.crit_fix (a.evalAlg E g) (kappa E g j) ((kappa_le_of_le E g hj).trans_lt hr_lt)
        conv_lhs => rw [← hfix]
        exact E.act_app (a.evalAlg E g) (b.evalAlg E g) (kappa E g j)
      rcases ihb with rfl | hb_gt | ⟨tb, htb_eq, htb_gt⟩
      · -- `b = .gen`: first divergence is at `t = r`.
        right; right
        refine ⟨r, ?_, ?_⟩
        · intro j hj
          rw [hab_eq j hj.le]
          have hbj : E.act (PureApp.gen.evalAlg E g) (kappa E g j) = kappa E g (j + 1) := rfl
          rw [hbj]
          exact E.crit_fix (a.evalAlg E g) (kappa E g (j + 1))
            ((kappa_le_of_le E g hj).trans_lt hr_lt)
        · rw [hab_eq r le_rfl]
          have hbr : E.act (PureApp.gen.evalAlg E g) (kappa E g r) = kappa E g (r + 1) := rfl
          rw [hbr]
          exact hmove (a.evalAlg E g) (kappa E g (r + 1)) hr_le
      · exact absurd hb_gt (hb_crit_eq ▸ lt_irrefl _)
      · -- `b` first diverges upward at `tb`: `a · b` first diverges upward at `min r tb`.
        right; right
        refine ⟨min r tb, ?_, ?_⟩
        · intro j hj
          have hjr : j < r := lt_of_lt_of_le hj (min_le_left r tb)
          have hjt : j < tb := lt_of_lt_of_le hj (min_le_right r tb)
          rw [hab_eq j hjr.le, htb_eq j hjt]
          exact E.crit_fix (a.evalAlg E g) (kappa E g (j + 1))
            ((kappa_le_of_le E g hjr).trans_lt hr_lt)
        · rw [hab_eq (min r tb) (min_le_left r tb)]
          by_cases hle_rt : r < tb
          · rw [min_eq_left hle_rt.le, htb_eq r hle_rt]
            exact hmove (a.evalAlg E g) (kappa E g (r + 1)) hr_le
          · have htb_le : tb ≤ r := not_lt.mp hle_rt
            rw [min_eq_right htb_le]
            exact htb_gt.trans_le ((E.act_strictMono (a.evalAlg E g)).le_apply)

/-- Corollary: in any `EmbeddingAlgebra` with `hmove`, no non-trivial pure-application
    tree `p ≠ .gen` evaluates to the generator `g`. -/
theorem pureApp_ne_gen_of_ne
    (hmove : ∀ (a : E.A) (x : α), E.crit a ≤ x → x < E.act a x)
    (g : E.A) {p : PureApp} (hp : p ≠ .gen) :
    p.evalAlg E g ≠ g := by
  intro heq
  rcases pureApp_first_diverge E hmove g p with rfl | hgt | ⟨t, _, hgt⟩
  · exact hp rfl
  · rw [heq] at hgt
    exact lt_irrefl _ hgt
  · rw [heq] at hgt
    exact lt_irrefl _ hgt

end AlgebraLaws

/-! ## Section 2. Bridge to Strong Movers & Unconditional All-`n` `Fin 2` Invariance -/

section MoverInvariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

theorem eval_toCode (z : Self ho) (w : Code) (p : PureApp) :
    RealizeQiSource.eval Cmp z (p.toCode w) =
      p.evalAlg Alg (RealizeQiSource.eval Cmp z w) := by
  induction p with
  | gen => rfl
  | app a b iha ihb =>
    simp only [PureApp.toCode, PureApp.evalAlg, RealizeQiSource.eval, iha, ihb]

theorem crit_rightSelfIter (z : Self ho) (w : Code) (k : ℕ) :
    (Alg).crit (RealizeQiSource.eval Cmp z (rightSelfIter w k)) =
      kappa Alg (RealizeQiSource.eval Cmp z w) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rightSelfIter, RealizeQiSource.eval, (Alg).crit_app, ih]
    rfl

/-- Every `κ_k(eval z w)` is a critical-orbit point `γ z c` of `z`. -/
theorem kappa_eval_eq_gamma (z : Self ho) (w : Code) (k : ℕ) :
    ∃ c : ℕ, kappa Alg (RealizeQiSource.eval Cmp z w) k = γ z c := by
  refine ⟨RealizeQiComparison.index (levelled z) (rightSelfIter w k), ?_⟩
  rw [← crit_rightSelfIter z w k]
  exact RealizeQiUniversality.critical (levelled z) z (universeLaws ho) (rightSelfIter w k)

/-- **Universal Separation (`PairSep`) for `{w, u}` with `IsPureApp w u`**:
    every pure-application tree `u` over `w` is either equal to `w`, has strictly larger
    critical point, or disagrees with `w` at a critical-orbit point `γ z c` (witnessed by
    the first upward divergence on `κ_k(eval z w)`). -/
theorem pairSep_pureApp (z : Self ho) (w u : Code) (hu : IsPureApp w u) :
    (Alg).crit (RealizeQiSource.eval Cmp z w) ≠ (Alg).crit (RealizeQiSource.eval Cmp z u) ∨
    RealizeQiSource.eval Cmp z w = RealizeQiSource.eval Cmp z u ∨
    ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w) (γ z k) ≠
      (Alg).act (RealizeQiSource.eval Cmp z u) (γ z k) := by
  obtain ⟨p, rfl⟩ := (isPureApp_iff_exists_pureApp w u).mp hu
  have hmove : ∀ (a : Self ho) (x : Set.Iio o), (Alg).crit a ≤ x → x < (Alg).act a x :=
    fun a _ hx => act_gt_self_of_crit_le a hx
  rcases pureApp_first_diverge Alg hmove (RealizeQiSource.eval Cmp z w) p with
      rfl | hcrit_gt | ⟨t, _, hgt⟩
  · exact Or.inr (Or.inl rfl)
  · rw [← eval_toCode z w p] at hcrit_gt
    exact Or.inl hcrit_gt.ne
  · right; right
    obtain ⟨c, hc⟩ := kappa_eval_eq_gamma z w t
    refine ⟨c, ?_⟩
    rw [← hc, eval_toCode z w p]
    exact hgt.ne

/-- **Unconditional All-`n` `Fin 2` Invariance for `{w, u}` with `IsPureApp w u`**:
    zero `Leveled`, zero stage bounds, zero critical-point hypotheses, and zero `PairSep`
    hypotheses. Covers arbitrary deeply nested `.app`-trees `u` over `w` (including those
    with `crit u = crit w` where `w` is not an immediate child of `u`, as well as
    `{w, (w · w) · w}` and all `{w, leftPow w m}`). -/
theorem two_invariant_pair_pureApp (z : Self ho) (z' : Self ho') (w u : Code)
    (hu : IsPureApp w u) (P : Pattern (Fin 2)) :
    Observes Cmp z ({w, u} : Set Code) P ↔
    Observes Cmp' z' ({w, u} : Set Code) P := by
  obtain ⟨p, rfl⟩ := (isPureApp_iff_exists_pureApp w u).mp hu
  have hsep := pairSep_pureApp z w (p.toCode w) ((isPureApp_iff_exists_pureApp w _).mpr ⟨p, rfl⟩)
  obtain ⟨c, hc⟩ := kappa_eval_eq_gamma z w p.depth
  have hge : max ((Alg).crit (RealizeQiSource.eval Cmp z w))
      ((Alg).crit (RealizeQiSource.eval Cmp z (p.toCode w))) ≤ γ z c := by
    rw [← hc, max_le_iff]
    refine ⟨kappa_le_of_le Alg (RealizeQiSource.eval Cmp z w) (Nat.zero_le p.depth), ?_⟩
    rw [eval_toCode z w p]
    exact pureApp_crit_le_kappa Alg (RealizeQiSource.eval Cmp z w) p
  have heq : (Alg).act (RealizeQiSource.eval Cmp z w) (γ z c) =
      (Alg).act (RealizeQiSource.eval Cmp z (p.toCode w)) (γ z c) := by
    rw [← hc, eval_toCode z w p, pureApp_act_kappa Alg (RealizeQiSource.eval Cmp z w) p p.depth le_rfl]
    rfl
  exact two_invariant_of_named_coinc z z' w (p.toCode w) hsep c hge heq P

/-- **Unconditional All-`n` `Fin 2` Invariance for Left-App Prefixed Pure-Application Pairs**
    `{appPrefixList l w, appPrefixList l u}` for any `l : List Code`, `w : Code`, and
    `IsPureApp w u`. -/
theorem two_invariant_pair_appPrefix_pureApp (z : Self ho) (z' : Self ho')
    (l : List Code) (w u : Code) (hu : IsPureApp w u) (P : Pattern (Fin 2)) :
    Observes Cmp z ({appPrefixList l w, appPrefixList l u} : Set Code) P ↔
    Observes Cmp' z' ({appPrefixList l w, appPrefixList l u} : Set Code) P :=
  (recover_appPrefixList_pair_iff z z' l w u).mpr
    (fun Q => two_invariant_pair_pureApp z z' w u hu Q) P

/-- **All-`n` `Fin 2` Invariance for Any Two Pure-Application Trees `{u₁, u₂}` over `w`**
    satisfying `PairSep z u₁ u₂` (in particular whenever `crit u₁ ≠ crit u₂`, `eval u₁ = eval u₂`,
    or `u₁` and `u₂` differ at some `γ z k`). -/
theorem two_invariant_pair_pureApp_both (z : Self ho) (z' : Self ho') (w u₁ u₂ : Code)
    (hu₁ : IsPureApp w u₁) (hu₂ : IsPureApp w u₂)
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z u₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z u₂) ∨
      RealizeQiSource.eval Cmp z u₁ = RealizeQiSource.eval Cmp z u₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z u₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z u₂) (γ z k))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({u₁, u₂} : Set Code) P ↔
    Observes Cmp' z' ({u₁, u₂} : Set Code) P := by
  obtain ⟨p₁, rfl⟩ := (isPureApp_iff_exists_pureApp w u₁).mp hu₁
  obtain ⟨p₂, rfl⟩ := (isPureApp_iff_exists_pureApp w u₂).mp hu₂
  let K := max p₁.depth p₂.depth
  obtain ⟨c, hc⟩ := kappa_eval_eq_gamma z w K
  have hge : max ((Alg).crit (RealizeQiSource.eval Cmp z (p₁.toCode w)))
      ((Alg).crit (RealizeQiSource.eval Cmp z (p₂.toCode w))) ≤ γ z c := by
    rw [← hc, max_le_iff, eval_toCode z w p₁, eval_toCode z w p₂]
    exact ⟨(pureApp_crit_le_kappa Alg _ p₁).trans
             (kappa_le_of_le Alg _ (le_max_left _ _)),
           (pureApp_crit_le_kappa Alg _ p₂).trans
             (kappa_le_of_le Alg _ (le_max_right _ _))⟩
  have heq : (Alg).act (RealizeQiSource.eval Cmp z (p₁.toCode w)) (γ z c) =
      (Alg).act (RealizeQiSource.eval Cmp z (p₂.toCode w)) (γ z c) := by
    rw [← hc, eval_toCode z w p₁, eval_toCode z w p₂,
        pureApp_act_kappa Alg _ p₁ K (le_max_left _ _),
        pureApp_act_kappa Alg _ p₂ K (le_max_right _ _)]
  exact two_invariant_of_named_coinc z z' (p₁.toCode w) (p₂.toCode w) hsep c hge heq P

end MoverInvariance

#print axioms pureApp_act_kappa
#print axioms pureApp_crit_ge_kappa_zero
#print axioms pureApp_crit_le_kappa
#print axioms pureApp_first_diverge
#print axioms pureApp_ne_gen_of_ne
#print axioms pairSep_pureApp
#print axioms two_invariant_pair_pureApp
#print axioms two_invariant_pair_appPrefix_pureApp
#print axioms two_invariant_pair_pureApp_both

end LogicUnity.CrossRepo.GeminiRecoverPureAppPair
