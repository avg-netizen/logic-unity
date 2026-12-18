import LogicUnity.CrossRepo.JointPinsCoreLocation
import LogicUnity.TrackA.RawRank3
import R1Calculator.Correctness

/-! # Unconditional ZFC `ε₀` Calibration of `S_top` and `C_E` via Positive `Reach`-Trees

Advances active `ROADMAP.md` target `JOINTPINS` unconditionally in ZFC (with no `NormalMeasure`
or large-cardinal hypothesis), strictly strengthening the ZFC `ω^ω ≤ C_E` bound of
`2026-12-17-1855-jointpins-clean-rank-calibration.md` to full `ε₀` closure and divisibility for
`C_E` and for stage 1 (`S_top`) — in fact already for width-0 unparameterized demands (`S_top_0`).

1. **Positive `Reach`-tree calculus (`PTree`, `valT`/`valF`, `expand`):**
   A finite rooted tree with single-point leaves (`.pt`) and `Reach`-edges (`.reach cs`) carries
   an ordinal value `valF cs < ε₀` (cofinal in `ε₀` via `towerTree`) and a syntactic fundamental
   sequence `expand` satisfying `valF (expand (.reach ds :: ts) k) < valF (.reach ds :: ts)` and
   `⨆ k, valF (expand (.reach ds :: ts) k) = valF (.reach ds :: ts)`.

2. **Exact ZFC ordinal lower bound (`realF_bound`):**
   Every realization `Reach a b ∧ RealF cs a b` in `Ordinal.{0}` satisfies
   `∀ x < a, x + ω ^ (1 + valF cs) ≤ a`, proved by transfinite induction on `valF cs` using only
   positive `Reach` (`E 0`) reflection and `Reach.lower` (bypassing `PureR1.R1`'s two-way
   reflection requirement).

3. **ZFC `Core`-realizability and width-0 unparameterized demands:**
   Using `stepCore` above any countable ordinal to produce countable `Core` points in ZFC, every
   `PTree` forest `cs` is realized starting at any countable `Core` point `a` and compiles to an
   unparameterized width-0 `PosDemand` (`width0Demand cs`) realizable in `Ordinal.{0}` in ZFC.

4. **Main ZFC theorems:**
   - `core_countable_add_eps0_le`, `core_countable_mod_eps0`: every countable `Core a` in
     `Ordinal.{0}` satisfies `∀ x < a, x + ε₀ ≤ a` and `a % ε₀ = 0`.
   - `least_core_add_eps0_le`, `eps0_le_least_core`, `least_core_mod_eps0`, `core_eps0_le`:
     for the least core point `C_E = coreLimit ordinal_omegaRegular`, `∀ x < C_E, x + ε₀ ≤ C_E`,
     `ε₀ ≤ C_E`, `C_E % ε₀ = 0`, and `∀ a, Core a → ε₀ ≤ a`, all unconditionally in ZFC.
   - `eps0_le_width0LeastTopSup`, `eps0_le_stage_one_le_core`:
     `ε₀ ≤ width0LeastTopSup ≤ (iterCore ordinal_omegaRegular 1).1 ≤ C_E` unconditionally in ZFC.
   - `r1check_tower_below_eps0`: `R1Calculator` `by decide` checks at `ω`, `ω^2`, `ω^ω`,
     `ω^(ω^2)`, and `ω^(ω^ω)`.
-/

namespace LogicUnity.CrossRepo.JointPinsEps0ZFC

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation

set_option linter.unusedSectionVars false

private abbrev O := Ordinal.{0}

/-! ### 1. Positive `Reach`-trees, ordinal values, and fundamental sequences -/

/-- Finite positive width-0 `Reach`-trees: `.pt` is a single intermediate point and `.reach cs`
is a `Reach`-pair enclosing a right-to-left forest `cs`. -/
inductive PTree : Type
  | pt : PTree
  | reach (cs : List PTree) : PTree

mutual
  /-- Ordinal value of a single `PTree`. -/
  noncomputable def valT : PTree → O
    | .pt => 1
    | .reach cs => (ω : O) ^ (1 + valF cs)

  /-- Ordinal value of a right-to-left forest (`t :: ts` places `t` to the right of `ts`). -/
  noncomputable def valF : List PTree → O
    | [] => 0
    | t :: ts => valF ts + valT t
end

@[simp] theorem valT_pt : valT .pt = 1 := rfl
@[simp] theorem valT_reach (cs : List PTree) : valT (.reach cs) = (ω : O) ^ (1 + valF cs) := rfl
@[simp] theorem valF_nil : valF [] = 0 := rfl
@[simp] theorem valF_cons (t : PTree) (ts : List PTree) : valF (t :: ts) = valF ts + valT t := rfl

theorem valF_append (l₁ l₂ : List PTree) : valF (l₁ ++ l₂) = valF l₂ + valF l₁ := by
  induction l₁ with
  | nil => simp
  | cons t ts ih => simp [ih, add_assoc]

theorem valF_replicate (k : ℕ) (t : PTree) : valF (List.replicate k t) = valT t * (k : O) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, valF_cons, ih, Nat.cast_succ, mul_add, mul_one]

theorem one_le_one_add (α : O) : (1 : O) ≤ 1 + α :=
  le_self_add

theorem omega_le_valT_reach (cs : List PTree) : (ω : O) ≤ valT (.reach cs) := by
  rw [valT_reach]
  calc (ω : O) = (ω : O) ^ (1 : O) := (Ordinal.opow_one ω).symm
    _ ≤ (ω : O) ^ (1 + valF cs) := Ordinal.opow_le_opow_right Ordinal.omega0_pos (one_le_one_add _)

theorem one_add_valF_reach_eq (ds ts : List PTree) :
    1 + valF (.reach ds :: ts) = valF (.reach ds :: ts) := by
  have hω : (ω : O) ≤ valF (.reach ds :: ts) :=
    (omega_le_valT_reach ds).trans le_add_self
  exact Ordinal.one_add_of_omega0_le hω

/-- Fundamental-sequence expansion of a right-to-left `PTree` forest. -/
def expand : List PTree → ℕ → List PTree
  | [], _ => []
  | .pt :: ts, _ => ts
  | .reach [] :: ts, k => List.replicate k .pt ++ ts
  | .reach (.pt :: ds) :: ts, k => List.replicate k (.reach ds) ++ ts
  | .reach (.reach es :: ds) :: ts, k => .reach (expand (.reach es :: ds) k) :: ts

theorem expand_valF_lt (ds ts : List PTree) (k : ℕ) :
    valF (expand (.reach ds :: ts) k) < valF (.reach ds :: ts) := by
  match ds with
  | [] =>
    simp only [expand, valF_append, valF_replicate, valT_pt, one_mul, valF_cons, valT_reach,
      valF_nil, add_zero, Ordinal.opow_one]
    exact (Ordinal.isNormal_add_right (valF ts)).strictMono (Ordinal.natCast_lt_omega0 k)
  | .pt :: ds' =>
    simp only [expand, valF_append, valF_replicate, valF_cons, valT_reach, valT_pt]
    have hmul : (ω : O) ^ (1 + valF ds') * (k : O) < (ω : O) ^ (1 + valF ds') * ω :=
      mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 k)
        (Ordinal.opow_pos _ Ordinal.omega0_pos)
    have hpow : (ω : O) ^ (1 + valF ds') * ω = (ω : O) ^ (1 + (valF ds' + 1)) := by
      rw [← Ordinal.opow_succ, Order.succ_eq_add_one, add_assoc]
    rw [hpow] at hmul
    exact (Ordinal.isNormal_add_right (valF ts)).strictMono hmul
  | .reach es :: ds' =>
    simp only [expand, valF_cons, valT_reach]
    have ih := expand_valF_lt es ds' k
    exact (Ordinal.isNormal_add_right (valF ts)).strictMono
      ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono
        ((Ordinal.isNormal_add_right (1 : O)).strictMono ih))

theorem expand_valF_iSup (ds ts : List PTree) :
    (⨆ k : ℕ, valF (expand (.reach ds :: ts) k)) = valF (.reach ds :: ts) := by
  match ds with
  | [] =>
    simp only [expand, valF_append, valF_replicate, valT_pt, one_mul, valF_cons, valT_reach,
      valF_nil, add_zero, Ordinal.opow_one]
    rw [← (Ordinal.isNormal_add_right (valF ts)).map_iSup Ordinal.bddAbove_of_small,
      Ordinal.iSup_natCast]
  | .pt :: ds' =>
    simp only [expand, valF_append, valF_replicate, valF_cons, valT_reach, valT_pt]
    have hpow : (ω : O) ^ (1 + valF ds') * ω = (ω : O) ^ (1 + (valF ds' + 1)) := by
      rw [← Ordinal.opow_succ, Order.succ_eq_add_one, add_assoc]
    have hmul : (⨆ k : ℕ, (ω : O) ^ (1 + valF ds') * (k : O)) = (ω : O) ^ (1 + valF ds') * ω := by
      rw [← (Ordinal.isNormal_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)).map_iSup
        Ordinal.bddAbove_of_small, Ordinal.iSup_natCast]
    rw [← (Ordinal.isNormal_add_right (valF ts)).map_iSup Ordinal.bddAbove_of_small, hmul, hpow]
  | .reach es :: ds' =>
    simp only [expand, valF_cons, valT_reach]
    have ih := expand_valF_iSup es ds'
    have h1 : (⨆ k : ℕ, (1 + valF (expand (.reach es :: ds') k))) =
        1 + valF (.reach es :: ds') := by
      rw [← ih, (Ordinal.isNormal_add_right (1 : O)).map_iSup Ordinal.bddAbove_of_small]
    have h2 : (⨆ k : ℕ, (ω : O) ^ (1 + valF (expand (.reach es :: ds') k))) =
        (ω : O) ^ (1 + valF (.reach es :: ds')) := by
      rw [← h1, (Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    rw [← (Ordinal.isNormal_add_right (valF ts)).map_iSup Ordinal.bddAbove_of_small, h2]
    rfl

/-- The `n`-th tower tree, whose forest value is `tower n`. -/
def towerTree : ℕ → List PTree
  | 0 => []
  | n + 1 => [.reach (towerTree n)]

/-- Standard `ω`-power tower: `tower 0 = 1`, `tower (n + 1) = ω ^ (tower n)`. -/
noncomputable def tower : ℕ → O
  | 0 => 1
  | n + 1 => (ω : O) ^ (tower n)

theorem one_add_valF_towerTree (n : ℕ) : 1 + valF (towerTree n) = tower n := by
  induction n with
  | zero => simp [towerTree, tower]
  | succ n ih =>
    simp only [towerTree, valF_cons, valF_nil, zero_add, valT_reach, tower, ih]
    have hω : (ω : O) ≤ (ω : O) ^ (tower n) := by
      cases n with
      | zero => simp [tower]
      | succ m =>
        calc (ω : O) = (ω : O) ^ (1 : O) := (Ordinal.opow_one ω).symm
          _ ≤ (ω : O) ^ (tower (m + 1)) := Ordinal.opow_le_opow_right Ordinal.omega0_pos
              (by
                simp only [tower]
                simpa [zero_add] using Order.add_one_le_of_lt
                  (Ordinal.opow_pos (tower m) Ordinal.omega0_pos))
    exact Ordinal.one_add_of_omega0_le hω

theorem tower_mono : Monotone tower := by
  refine monotone_nat_of_le_succ fun n => ?_
  induction n with
  | zero => simpa [tower] using Ordinal.one_lt_omega0.le
  | succ n ih => exact Ordinal.opow_le_opow_right Ordinal.omega0_pos ih

theorem opow_veblen_one_zero : (ω : O) ^ (veblen 1 0) = veblen 1 0 := by
  have h := (mem_range_veblen (one_ne_zero : (1 : O) ≠ 0)).1 ⟨0, rfl⟩ 0 zero_lt_one
  rwa [veblen_zero_apply] at h

theorem one_le_veblen_one_zero : (1 : O) ≤ veblen 1 0 := by
  calc (1 : O) = (ω : O) ^ (0 : O) := by simp
    _ ≤ (ω : O) ^ (veblen 1 0) := Ordinal.opow_le_opow_right Ordinal.omega0_pos zero_le
    _ = veblen 1 0 := opow_veblen_one_zero

theorem eps0_eq_iSup_tower : veblen 1 0 = ⨆ n : ℕ, tower n := by
  have hsup_eq : (ω : O) ^ (⨆ n : ℕ, tower n) = ⨆ n : ℕ, tower n := by
    rw [(Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    apply le_antisymm
    · refine Ordinal.iSup_le fun n => ?_
      exact Ordinal.le_iSup tower (n + 1)
    · refine Ordinal.iSup_le fun n => ?_
      cases n with
      | zero =>
        calc tower 0 = 1 := rfl
          _ ≤ (ω : O) ^ (tower 0) := by simpa [tower] using Ordinal.one_lt_omega0.le
          _ ≤ ⨆ m : ℕ, (ω : O) ^ (tower m) := Ordinal.le_iSup _ 0
      | succ m => exact Ordinal.le_iSup (fun k => (ω : O) ^ (tower k)) m
  have hle : veblen 1 0 ≤ ⨆ n : ℕ, tower n := by
    have hmem : (⨆ n : ℕ, tower n) ∈ Set.range (veblen 1) :=
      (mem_range_veblen (one_ne_zero : (1 : O) ≠ 0)).2 fun b hb => by
        have hb0 : b = 0 := by
          by_contra hne
          have h1 : (1 : O) ≤ b := by
            simpa [zero_add] using Order.add_one_le_of_lt (pos_iff_ne_zero.mpr hne)
          exact not_lt_of_ge h1 hb
        subst hb0
        rw [veblen_zero_apply]
        exact hsup_eq
    obtain ⟨ξ, hξ⟩ := hmem
    rw [← hξ]
    exact veblen_le_veblen_iff_right.2 zero_le
  have hge : (⨆ n : ℕ, tower n) ≤ veblen 1 0 := by
    refine Ordinal.iSup_le fun n => ?_
    induction n with
    | zero => exact one_le_veblen_one_zero
    | succ n ih =>
      calc (ω : O) ^ (tower n) ≤ (ω : O) ^ (veblen 1 0) :=
            Ordinal.opow_le_opow_right Ordinal.omega0_pos ih
        _ = veblen 1 0 := opow_veblen_one_zero
  exact le_antisymm hle hge

/-! ### 2. Realization of `PTree` forests in `(Ordinal.{0}, <, Reach)` -/

/-- Realization of a right-to-left `PTree` forest `cs` inside the interval `(a, b)`. -/
def RealF : List PTree → O → O → Prop
  | [], a, b => a < b
  | .pt :: ts, a, b => ∃ c, a < c ∧ c < b ∧ RealF ts a c
  | .reach ds :: ts, a, b =>
      ∃ c d, a < c ∧ c < d ∧ d < b ∧ RealF ts a c ∧ Reach c d ∧ RealF ds c d

theorem realF_lt {cs : List PTree} {a b : O} (h : RealF cs a b) : a < b := by
  cases cs with
  | nil => simp only [RealF] at h; exact h
  | cons t ts =>
    cases t with
    | pt => simp only [RealF] at h; obtain ⟨c, ac, cb, _⟩ := h; exact ac.trans cb
    | reach ds => simp only [RealF] at h; obtain ⟨c, d, ac, cd, db, _, _, _⟩ := h; exact ac.trans (cd.trans db)

theorem realF_mono_right {cs : List PTree} {a b b' : O} (h : RealF cs a b) (bb' : b ≤ b') :
    RealF cs a b' := by
  cases cs with
  | nil => simp only [RealF] at h ⊢; exact h.trans_le bb'
  | cons t ts =>
    cases t with
    | pt =>
      simp only [RealF] at h ⊢
      obtain ⟨c, ac, cb, hts⟩ := h
      exact ⟨c, ac, cb.trans_le bb', hts⟩
    | reach ds =>
      simp only [RealF] at h ⊢
      obtain ⟨c, d, ac, cd, db, hts, hR, hds⟩ := h
      exact ⟨c, d, ac, cd, db.trans_le bb', hts, hR, hds⟩

/-- Every realization `RealF cs a c` is witnessed by a finite set `F ⊆ [a, c]` such that any
strictly increasing `Reach`-preserving map on `F` transports `RealF cs`. -/
theorem exists_finset_realF (cs : List PTree) {a c : O} (h : RealF cs a c) :
    ∃ F : Finset O, (∀ p ∈ F, p ≤ c) ∧ a ∈ F ∧ c ∈ F ∧
      ∀ f : O → O,
        (∀ p ∈ F, ∀ q ∈ F, p < q → f p < f q) →
        (∀ u ∈ F, ∀ v ∈ F, Reach u v → Reach (f u) (f v)) →
        RealF cs (f a) (f c) := by
  classical
  match cs with
  | [] =>
    simp only [RealF] at h ⊢
    refine ⟨{a, c}, ?_, by simp, by simp, fun f hmono _ => ?_⟩
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact h.le
      · exact le_rfl
    · exact hmono a (by simp) c (by simp) h
  | .pt :: ts =>
    simp only [RealF] at h ⊢
    obtain ⟨u, au, uc, hts⟩ := h
    obtain ⟨F, hFle, haF, huF, hF⟩ := exists_finset_realF ts hts
    refine ⟨insert c F, ?_, Finset.mem_insert_of_mem haF, Finset.mem_insert_self _ _,
      fun f hmono hkeep => ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpF
      · exact le_rfl
      · exact (hFle p hpF).trans uc.le
    · refine ⟨f u, hmono a (Finset.mem_insert_of_mem haF) u (Finset.mem_insert_of_mem huF) au,
        hmono u (Finset.mem_insert_of_mem huF) c (Finset.mem_insert_self _ _) uc,
        hF f (fun p hp q hq => hmono p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq))
          (fun p hp q hq => hkeep p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq))⟩
  | .reach ds :: ts =>
    simp only [RealF] at h ⊢
    obtain ⟨u, v, au, uv, vc, hts, hR, hds⟩ := h
    obtain ⟨F₁, hF₁le, haF₁, huF₁, hF₁⟩ := exists_finset_realF ts hts
    obtain ⟨F₂, hF₂le, huF₂, hvF₂, hF₂⟩ := exists_finset_realF ds hds
    let F : Finset O := insert c (F₁ ∪ F₂)
    have sub₁ : ∀ p ∈ F₁, p ∈ F := fun p hp =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ hp)
    have sub₂ : ∀ p ∈ F₂, p ∈ F := fun p hp =>
      Finset.mem_insert_of_mem (Finset.mem_union_right _ hp)
    refine ⟨F, ?_, sub₁ a haF₁, Finset.mem_insert_self _ _, fun f hmono hkeep => ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hpU
      · exact le_rfl
      · rcases Finset.mem_union.mp hpU with hp₁ | hp₂
        · exact (hF₁le p hp₁).trans (uv.trans vc).le
        · exact (hF₂le p hp₂).trans vc.le
    · refine ⟨f u, f v, hmono a (sub₁ a haF₁) u (sub₁ u huF₁) au,
        hmono u (sub₂ u huF₂) v (sub₂ v hvF₂) uv,
        hmono v (sub₂ v hvF₂) c (Finset.mem_insert_self _ _) vc,
        hF₁ f (fun p hp q hq => hmono p (sub₁ p hp) q (sub₁ q hq))
          (fun p hp q hq => hkeep p (sub₁ p hp) q (sub₁ q hq)),
        hkeep u (sub₂ u huF₂) v (sub₂ v hvF₂) hR,
        hF₂ f (fun p hp q hq => hmono p (sub₂ p hp) q (sub₂ q hq))
          (fun p hp q hq => hkeep p (sub₂ p hp) q (sub₂ q hq))⟩

/-- A `Reach`-source with a strictly larger target is closed under `+ 1`. -/
theorem reach_succ_lt {a b : O} (ab : a < b) (hR : Reach a b) : ∀ y < a, y + 1 < a := by
  intro y hy
  let F : Finset O := {y, a}
  have low : ∀ p ∈ F, p < b := by
    intro p hp
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hy.trans ab
    · exact ab
  obtain ⟨f, r⟩ := hR.respond F low
  have hfy : f y = y := r.fix y (by simp [F]) hy
  have hlt : y < f a := hfy ▸ r.mono y (by simp [F]) a (by simp [F]) hy
  have hfa : f a < a := r.bound a (by simp [F])
  exact (Order.add_one_le_of_lt hlt).trans_lt hfa

/-- A `Reach`-source with a strictly larger target is closed under `+ ω`. -/
theorem reach_add_omega_le {a b : O} (ab : a < b) (hR : Reach a b) : ∀ x < a, x + ω ≤ a := by
  intro x hx
  have hnat : ∀ n : ℕ, x + (n : O) < a := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact reach_succ_lt ab hR _ ih
  rw [← Ordinal.iSup_natCast, (Ordinal.isNormal_add_right x).map_iSup Ordinal.bddAbove_of_small]
  exact Ordinal.iSup_le fun n => (hnat n).le

theorem realF_shrink_of_succ_closed (ts : List PTree) {a c : O}
    (hlim : ∀ y < c, y + 1 < c) (h : RealF ts a c) :
    ∃ y, a < y ∧ y < c ∧ RealF ts a y := by
  cases ts with
  | nil =>
    simp only [RealF] at h ⊢
    exact ⟨a + 1, lt_add_one a, hlim a h, lt_add_one a⟩
  | cons t ts' =>
    cases t with
    | pt =>
      simp only [RealF] at h ⊢
      obtain ⟨u, au, uc, hts'⟩ := h
      exact ⟨u + 1, au.trans (lt_add_one u), hlim u uc, ⟨u, au, lt_add_one u, hts'⟩⟩
    | reach ds =>
      simp only [RealF] at h ⊢
      obtain ⟨u, v, au, uv, vc, hts', hR, hds⟩ := h
      exact ⟨v + 1, (au.trans uv).trans (lt_add_one v), hlim v vc,
        ⟨u, v, au, uv, lt_add_one v, hts', hR, hds⟩⟩

/-- Fundamental-sequence expansion preserves `RealF` for every `k : ℕ`. -/
theorem expand_realF (ds ts : List PTree) {a b : O}
    (h : RealF (.reach ds :: ts) a b) (k : ℕ) :
    RealF (expand (.reach ds :: ts) k) a b := by
  classical
  match ds with
  | [] =>
    simp only [RealF] at h
    obtain ⟨c, d, ac, cd, db, hts, hRcd, _⟩ := h
    have hlim : ∀ y < c, y + 1 < c := reach_succ_lt cd hRcd
    obtain ⟨y₀, ay₀, y₀c, htsy₀⟩ := realF_shrink_of_succ_closed ts hlim hts
    have hrec : ∀ m : ℕ, ∃ z < c, RealF (List.replicate m .pt ++ ts) a z := by
      intro m
      induction m with
      | zero => exact ⟨y₀, y₀c, htsy₀⟩
      | succ m ih =>
        obtain ⟨z, zc, hz⟩ := ih
        refine ⟨z + 1, hlim z zc, ?_⟩
        simp only [List.replicate_succ, List.cons_append, RealF]
        exact ⟨z, realF_lt hz, lt_add_one z, hz⟩
    obtain ⟨z, zc, hz⟩ := hrec k
    simp only [expand]
    exact realF_mono_right hz (zc.trans (cd.trans db)).le
  | .pt :: ds' =>
    simp only [RealF] at h
    obtain ⟨c, d, ac, cd, db, hts, hRcd, hds⟩ := h
    obtain ⟨u, cu, ud, hds'⟩ := hds
    have hRcu : Reach c u := hRcd.lower cu.le ud.le
    have hlim : ∀ y < c, y + 1 < c := reach_succ_lt cd hRcd
    obtain ⟨y₀, ay₀, y₀c, htsy₀⟩ := realF_shrink_of_succ_closed ts hlim hts
    obtain ⟨F, hFle, hcF, huF, hF⟩ := exists_finset_realF ds' hds'
    have hrec : ∀ m : ℕ, ∃ z < c, RealF (List.replicate m (.reach ds') ++ ts) a z := by
      intro m
      induction m with
      | zero => exact ⟨y₀, y₀c, htsy₀⟩
      | succ m ih =>
        obtain ⟨z, zc, hz⟩ := ih
        let G : Finset O := insert z F
        have lowG : ∀ p ∈ G, p < d := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hpF
          · exact zc.trans cd
          · exact (hFle p hpF).trans_lt ud
        obtain ⟨f, r⟩ := hRcd.respond G lowG
        have hfz : f z = z := r.fix z (Finset.mem_insert_self _ _) zc
        have hsub : ∀ p ∈ F, p ∈ G := fun p hp => Finset.mem_insert_of_mem hp
        have hzfc : z < f c := hfz ▸ r.mono z (Finset.mem_insert_self _ _) c (hsub c hcF) zc
        have hfcfu : f c < f u := r.mono c (hsub c hcF) u (hsub u huF) cu
        have hfuc : f u < c := r.bound u (hsub u huF)
        have hkeepF : ∀ p ∈ F, ∀ q ∈ F, Reach p q → Reach (f p) (f q) := by
          intro p hp q hq hRpq
          have h0 := r.keep 0 (fun _ => p) (fun _ => q) hRpq (fun _ _ => ⟨hsub p hp, hsub q hq⟩)
          exact h0.congr (fun _ _ => rfl) (fun _ _ => rfl)
        have hRfc : Reach (f c) (f u) := hkeepF c hcF u huF hRcu
        have hds'f : RealF ds' (f c) (f u) :=
          hF f (fun p hp q hq => r.mono p (hsub p hp) q (hsub q hq)) hkeepF
        have hts' : RealF (List.replicate m (.reach ds') ++ ts) a (f c) :=
          realF_mono_right hz hzfc.le
        refine ⟨f u + 1, hlim (f u) hfuc, ?_⟩
        simp only [List.replicate_succ, List.cons_append, RealF]
        exact ⟨f c, f u, (realF_lt hz).trans hzfc, hfcfu, lt_add_one (f u), hts', hRfc, hds'f⟩
    obtain ⟨z, zc, hz⟩ := hrec k
    simp only [expand]
    exact realF_mono_right hz (zc.trans (cd.trans db)).le
  | .reach es :: ds' =>
    simp only [expand]
    unfold RealF at h ⊢
    obtain ⟨c, d, ac, cd, db, hts, hRcd, hds⟩ := h
    exact ⟨c, d, ac, cd, db, hts, hRcd, expand_realF es ds' hds k⟩

/-! ### 3. Main transfinite lower-bound theorem (`realF_bound`) -/

/-- **Unconditional ZFC `PTree` lower bound:** every positive `Reach`-tree realization
`Reach a b ∧ RealF cs a b` in `Ordinal.{0}` forces `∀ x < a, x + ω ^ (1 + valF cs) ≤ a`. -/
theorem realF_bound : ∀ (α : O) (cs : List PTree), valF cs = α →
    ∀ {a b : O}, Reach a b → RealF cs a b → ∀ x < a, x + (ω : O) ^ (1 + α) ≤ a := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro cs hval a b hR hF x hx
  match cs with
  | [] =>
    simp only [RealF] at hF
    rw [valF_nil] at hval
    subst hval
    rw [add_zero, Ordinal.opow_one]
    exact reach_add_omega_le hF hR x hx
  | .pt :: ts =>
    simp only [RealF] at hF
    rw [valF_cons, valT_pt] at hval
    have hlt : valF ts < α := by
      rw [← hval]
      exact lt_add_one (valF ts)
    obtain ⟨c, ac, cb, hts⟩ := hF
    have hRac : Reach a c := hR.lower ac.le cb.le
    obtain ⟨F, hFle, haF, hcF, hFwit⟩ := exists_finset_realF ts hts
    have hstep : ∀ y < a, y + (ω : O) ^ (1 + valF ts) < a := by
      intro y hy
      let G : Finset O := insert y F
      have lowG : ∀ p ∈ G, p < b := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hpF
        · exact hy.trans (ac.trans cb)
        · exact (hFle p hpF).trans_lt cb
      obtain ⟨f, r⟩ := hR.respond G lowG
      have hfy : f y = y := r.fix y (Finset.mem_insert_self _ _) hy
      have hsub : ∀ p ∈ F, p ∈ G := fun p hp => Finset.mem_insert_of_mem hp
      have hyfa : y < f a := hfy ▸ r.mono y (Finset.mem_insert_self _ _) a (hsub a haF) hy
      have hfaa : f a < a := r.bound a (hsub a haF)
      have hkeepF : ∀ p ∈ F, ∀ q ∈ F, Reach p q → Reach (f p) (f q) := by
        intro p hp q hq hRpq
        have h0 := r.keep 0 (fun _ => p) (fun _ => q) hRpq (fun _ _ => ⟨hsub p hp, hsub q hq⟩)
        exact h0.congr (fun _ _ => rfl) (fun _ _ => rfl)
      have hRfa : Reach (f a) (f c) := hkeepF a haF c hcF hRac
      have htsf : RealF ts (f a) (f c) :=
        hFwit f (fun p hp q hq => r.mono p (hsub p hp) q (hsub q hq)) hkeepF
      exact (ih (valF ts) hlt ts rfl hRfa htsf y hyfa).trans_lt hfaa
    have hnat : ∀ k : ℕ, x + (ω : O) ^ (1 + valF ts) * (k : O) < a := by
      intro k
      induction k with
      | zero => simpa using hx
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
        exact hstep _ ihk
    have hpow : (ω : O) ^ (1 + α) = (ω : O) ^ (1 + valF ts) * ω := by
      rw [← hval, ← add_assoc, ← Order.succ_eq_add_one, Ordinal.opow_succ]
    have hmul : (⨆ k : ℕ, (ω : O) ^ (1 + valF ts) * (k : O)) = (ω : O) ^ (1 + valF ts) * ω := by
      rw [← (Ordinal.isNormal_mul_right (Ordinal.opow_pos _ Ordinal.omega0_pos)).map_iSup
        Ordinal.bddAbove_of_small, Ordinal.iSup_natCast]
    rw [hpow, ← hmul, (Ordinal.isNormal_add_right x).map_iSup Ordinal.bddAbove_of_small]
    exact Ordinal.iSup_le fun k => (hnat k).le
  | .reach ds :: ts =>
    have hle_k : ∀ k : ℕ, x + (ω : O) ^ (1 + valF (expand (.reach ds :: ts) k)) ≤ a := by
      intro k
      have hlt : valF (expand (.reach ds :: ts) k) < α := hval ▸ expand_valF_lt ds ts k
      have hFk : RealF (expand (.reach ds :: ts) k) a b := expand_realF ds ts hF k
      exact ih _ hlt _ rfl hR hFk x hx
    have hsup1 : (⨆ k : ℕ, (1 + valF (expand (.reach ds :: ts) k))) = 1 + α := by
      rw [← hval, ← expand_valF_iSup ds ts,
        (Ordinal.isNormal_add_right (1 : O)).map_iSup Ordinal.bddAbove_of_small]
    have hsup2 : (⨆ k : ℕ, (ω : O) ^ (1 + valF (expand (.reach ds :: ts) k))) = (ω : O) ^ (1 + α) := by
      rw [← hsup1, (Ordinal.isNormal_opow Ordinal.one_lt_omega0).map_iSup Ordinal.bddAbove_of_small]
    have hsup3 : (⨆ k : ℕ, (x + (ω : O) ^ (1 + valF (expand (.reach ds :: ts) k)))) =
        x + (ω : O) ^ (1 + α) := by
      rw [← hsup2, (Ordinal.isNormal_add_right x).map_iSup Ordinal.bddAbove_of_small]
    rw [← hsup3]
    exact Ordinal.iSup_le hle_k

/-! ### 4. ZFC `Core`-realizability and unconditional `ε₀` closure / divisibility of `C_E` -/

/-- Iterate `stepCore` starting from a countable initial ordinal `a₀`. -/
noncomputable def iterCoreFrom (a₀ : O) (ha₀ : (Set.Iio a₀).Countable) :
    ℕ → {b : O // (Set.Iio b).Countable}
  | 0 => ⟨a₀, ha₀⟩
  | n + 1 => stepCore ordinal_omegaRegular (iterCoreFrom a₀ ha₀ n).1 (iterCoreFrom a₀ ha₀ n).2

theorem iterCoreFrom_mono (a₀ : O) (ha₀ : (Set.Iio a₀).Countable) :
    Monotone (fun n => (iterCoreFrom a₀ ha₀ n).1) :=
  monotone_nat_of_le_succ fun n =>
    le_stepCore ordinal_omegaRegular (iterCoreFrom a₀ ha₀ n).1 (iterCoreFrom a₀ ha₀ n).2

/-- **Unconditional ZFC existence of a countable `Core` point strictly above any countable `a`.** -/
theorem exists_core_gt_countable (a : O) (ha : (Set.Iio a).Countable) :
    ∃ b : O, a < b ∧ Core b ∧ (Set.Iio b).Countable := by
  have ha1 : (Set.Iio (a + 1)).Countable := by
    have hsub : Set.Iio (a + 1) ⊆ insert a (Set.Iio a) := by
      intro x hx
      have hx' : x < a + 1 := Set.mem_Iio.mp hx
      rcases (Order.lt_add_one_iff.mp hx').eq_or_lt with rfl | hlt
      · exact Set.mem_insert x _
      · exact Set.mem_insert_of_mem a hlt
    exact (ha.insert a).mono hsub
  let seq := iterCoreFrom (a + 1) ha1
  let hS : (⋃ n : ℕ, Set.Iio (seq n).1).Countable := Set.countable_iUnion fun n => (seq n).2
  let b : O := leastStrictBound ordinal_omegaRegular hS
  have hIio : Set.Iio b = ⋃ n : ℕ, Set.Iio (seq n).1 := by
    refine Iio_leastStrictBound_eq ordinal_omegaRegular hS ?_
    intro x y hx yx
    obtain ⟨_, ⟨n, rfl⟩, hxn⟩ := hx
    exact Set.mem_iUnion.mpr ⟨n, yx.trans_lt hxn⟩
  have hbcnt : (Set.Iio b).Countable := hIio ▸ hS
  have hab : a < b := by
    change a ∈ Set.Iio b
    rw [hIio]
    exact Set.mem_iUnion.mpr ⟨0, lt_add_one a⟩
  have hcore : Core b := by
    haveI : NoMaxOrder O := ordinal_omegaRegular.noMaxOrder
    haveI : Uncountable O := ordinal_omegaRegular.uncountable
    rw [core_iff_param_demands]
    intro k q t ht
    have fin_stage : ∃ N : ℕ, ∀ i : Fin (k + 1), ∀ p, q.1 i = some p → p.1 < (seq N).1 := by
      have each (i : Fin (k + 1)) : ∃ n : ℕ, ∀ p, q.1 i = some p → p.1 < (seq n).1 := by
        cases hq : q.1 i with
        | none => exact ⟨0, by simp⟩
        | some p =>
          have hmem : p.1 ∈ ⋃ n : ℕ, Set.Iio (seq n).1 := hIio ▸ p.2
          obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
          exact ⟨n, fun p' hp' => by cases Option.some.inj hp'; exact hn⟩
      choose f hf using each
      refine ⟨Finset.univ.sup f, fun i p hp => ?_⟩
      exact (hf i p hp).trans_le (iterCoreFrom_mono (a + 1) ha1 (Finset.le_sup (Finset.mem_univ i)))
    obtain ⟨N, hN⟩ := fin_stage
    let qN : ParamDemand (seq N).1 (k + 1) :=
      (fun i => match h : q.1 i with
        | none => none
        | some p => some ⟨p.1, hN i p h⟩, q.2)
    have hreal : ∀ v, RealizesParam q v ↔ RealizesParam qN v := by
      intro v
      constructor
      · rintro ⟨hv, hp⟩
        refine ⟨hv, fun i p' hp' => ?_⟩
        simp only [qN] at hp'
        split at hp'
        · cases hp'
        · rename_i p hq
          rw [← Option.some.inj hp']
          exact hp i p hq
      · rintro ⟨hv, hp⟩
        refine ⟨hv, fun i p hq => ?_⟩
        have hp' : qN.1 i = some ⟨p.1, hN i p hq⟩ := by
          dsimp only [qN]
          split
          · simp_all
          · rename_i p' heq'
            have hpeq : p' = p := Option.some.inj (heq'.symm.trans hq)
            subst hpeq
            rfl
        exact hp i ⟨p.1, hN i p hq⟩ hp'
    have htN : LeastTopParam qN t :=
      ⟨let ⟨v, hv, hvt⟩ := ht.1; ⟨v, (hreal v).mp hv, hvt⟩,
       fun v hv => ht.2 v ((hreal v).mpr hv)⟩
    have t_lt_next : t < (seq (N + 1)).1 :=
      leastStrictBound_gt ordinal_omegaRegular (stepCoreSet_countable (seq N).2) t
        (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, qN⟩, t, htN, le_rfl⟩))
    have next_le : (seq (N + 1)).1 ≤ b := by
      by_contra! lt
      exact lt_irrefl _ (leastStrictBound_gt ordinal_omegaRegular hS b
        (Set.mem_iUnion.mpr ⟨N + 1, lt⟩))
    exact t_lt_next.trans_le next_le
  exact ⟨b, hab, hcore, hbcnt⟩

/-- Every `PTree` forest `cs` is realized starting at any countable `Core` point `a` in ZFC. -/
theorem exists_realF_of_core_countable (cs : List PTree) {a : O}
    (ha : Core a) (hcnt : (Set.Iio a).Countable) :
    ∃ b : O, a < b ∧ Core b ∧ (Set.Iio b).Countable ∧ RealF cs a b := by
  match cs with
  | [] =>
    obtain ⟨b, ab, hb, hbcnt⟩ := exists_core_gt_countable a hcnt
    exact ⟨b, ab, hb, hbcnt, by simp only [RealF]; exact ab⟩
  | .pt :: ts =>
    obtain ⟨c, ac, hc, hccnt, hts⟩ := exists_realF_of_core_countable ts ha hcnt
    obtain ⟨b, cb, hb, hbcnt⟩ := exists_core_gt_countable c hccnt
    exact ⟨b, ac.trans cb, hb, hbcnt, by simp only [RealF]; exact ⟨c, ac, cb, hts⟩⟩
  | .reach ds :: ts =>
    obtain ⟨c, ac, hc, hccnt, hts⟩ := exists_realF_of_core_countable ts ha hcnt
    obtain ⟨d, cd, hd, hdcnt, hds⟩ := exists_realF_of_core_countable ds hc hccnt
    obtain ⟨b, db, hb, hbcnt⟩ := exists_core_gt_countable d hdcnt
    exact ⟨b, ac.trans (cd.trans db), hb, hbcnt,
      by simp only [RealF]; exact ⟨c, d, ac, cd, db, hts, hc d cd, hds⟩⟩

/-- **Unconditional ZFC `ε₀`-addition closure of every countable `Core` point in `Ordinal.{0}`.** -/
theorem core_countable_add_eps0_le {a : O} (ha : Core a) (hcnt : (Set.Iio a).Countable) :
    ∀ x < a, x + veblen 1 0 ≤ a := by
  intro x hx
  rw [eps0_eq_iSup_tower, (Ordinal.isNormal_add_right x).map_iSup Ordinal.bddAbove_of_small]
  refine Ordinal.iSup_le fun n => ?_
  cases n with
  | zero =>
    obtain ⟨b, ab, _, _, hF⟩ := exists_realF_of_core_countable [] ha hcnt
    have h1 : x + (1 : O) ≤ x + ω :=
      (Ordinal.isNormal_add_right x).monotone Ordinal.one_lt_omega0.le
    exact h1.trans (reach_add_omega_le ab (ha b ab) x hx)
  | succ n =>
    obtain ⟨b, ab, _, _, hF⟩ := exists_realF_of_core_countable (towerTree n) ha hcnt
    have hbd := realF_bound (valF (towerTree n)) (towerTree n) rfl (ha b ab) hF x hx
    rwa [one_add_valF_towerTree n] at hbd

/-- **Unconditional ZFC `ε₀` divisibility of every countable `Core` point in `Ordinal.{0}`.** -/
theorem core_countable_mod_eps0 {a : O} (ha : Core a) (hcnt : (Set.Iio a).Countable) :
    a % veblen 1 0 = 0 := by
  have hpos : (0 : O) < veblen 1 0 :=
    zero_lt_one.trans_le one_le_veblen_one_zero
  by_contra hne
  have hrem_pos : (0 : O) < a % veblen 1 0 := pos_iff_ne_zero.mpr hne
  have hdiv : veblen 1 0 * (a / veblen 1 0) + a % veblen 1 0 = a :=
    Ordinal.div_add_mod a (veblen 1 0)
  have hlt : veblen 1 0 * (a / veblen 1 0) < a := by
    conv_rhs => rw [← hdiv]
    exact lt_add_of_pos_right _ hrem_pos
  have hle := core_countable_add_eps0_le ha hcnt _ hlt
  have hmod_lt : a % veblen 1 0 < veblen 1 0 := Ordinal.mod_lt a hpos.ne'
  have hlt2 : a < veblen 1 0 * (a / veblen 1 0) + veblen 1 0 := by
    conv_lhs => rw [← hdiv]
    exact (Ordinal.isNormal_add_right _).strictMono hmod_lt
  exact not_lt_of_ge hle hlt2

/-- **Unconditional ZFC `ε₀` closure of the least core point `C_E`.** -/
theorem least_core_add_eps0_le :
    ∀ x < coreLimit ordinal_omegaRegular, x + veblen 1 0 ≤ coreLimit ordinal_omegaRegular :=
  core_countable_add_eps0_le (coreLimit_isCore ordinal_omegaRegular)
    (coreLimit_countable ordinal_omegaRegular)

/-- **Unconditional ZFC lower bound `ε₀ ≤ C_E`.** -/
theorem eps0_le_least_core : veblen 1 0 ≤ coreLimit ordinal_omegaRegular := by
  have hpos : (0 : O) < coreLimit ordinal_omegaRegular := by
    have hbot : botElem ordinal_omegaRegular = 0 :=
      le_antisymm (botElem_le ordinal_omegaRegular 0) zero_le
    rw [← hbot]
    exact core_ne_bot ordinal_omegaRegular (coreLimit_isCore ordinal_omegaRegular)
  simpa using least_core_add_eps0_le 0 hpos

/-- **Unconditional ZFC `ε₀` divisibility of `C_E`.** -/
theorem least_core_mod_eps0 : coreLimit ordinal_omegaRegular % veblen 1 0 = 0 :=
  core_countable_mod_eps0 (coreLimit_isCore ordinal_omegaRegular)
    (coreLimit_countable ordinal_omegaRegular)

/-- **Every `Core` point in `Ordinal.{0}` satisfies `ε₀ ≤ a` unconditionally in ZFC.** -/
theorem core_eps0_le {a : O} (ha : Core a) : veblen 1 0 ≤ a :=
  eps0_le_least_core.trans (coreLimit_least ordinal_omegaRegular ha)

/-! ### 5. Unconditional ZFC `ε₀ ≤ S_top_0 ≤ S_top ≤ C_E` via width-0 unparameterized demands -/

/-- A finite positive `E`-demand is width-0 if every row constraint has width `0` (`Reach`). -/
def IsWidth0 {k : ℕ} (D : PosDemand k) : Prop :=
  ∀ r ∈ D, r.1.1 = 0

theorem leastTop_unique {k : ℕ} {D : PosDemand (k + 1)} {t₁ t₂ : O}
    (h₁ : LeastTop D t₁) (h₂ : LeastTop D t₂) : t₁ = t₂ := by
  obtain ⟨v₁, hv₁, rfl⟩ := h₁.1
  obtain ⟨v₂, hv₂, rfl⟩ := h₂.1
  exact le_antisymm (h₁.2 v₂ hv₂) (h₂.2 v₁ hv₁)

/-- Supremum of least tops of all realizable width-0 unparameterized finite positive demands in
`Ordinal.{0}`. -/
noncomputable def width0LeastTopSup : O :=
  ⨆ p : { p : Σ k : ℕ, PosDemand (k + 1) // IsWidth0 p.2 ∧ ∃ t : O, LeastTop p.2 t },
    p.2.2.choose

/-- Every realizable `PTree` forest `cs` gives a realizable width-0 unparameterized `PosDemand`
whose least top is at least `ω ^ (1 + valF cs)`. -/
theorem ptree_exists_width0_demand (cs : List PTree) :
    ∃ (k : ℕ) (D : PosDemand (k + 1)) (t : O),
      IsWidth0 D ∧ LeastTop D t ∧ (ω : O) ^ (1 + valF cs) ≤ t := by
  classical
  let a₀ : O := coreLimit ordinal_omegaRegular
  have ha₀ : Core a₀ := coreLimit_isCore ordinal_omegaRegular
  have hcnt₀ : (Set.Iio a₀).Countable := coreLimit_countable ordinal_omegaRegular
  obtain ⟨b₀, ab₀, _, _, hF₀⟩ := exists_realF_of_core_countable cs ha₀ hcnt₀
  have hR₀ : Reach a₀ b₀ := ha₀ b₀ ab₀
  obtain ⟨F, hFle, haF, hbF, hFwit⟩ := exists_finset_realF cs hF₀
  have hne : F.Nonempty := ⟨a₀, haF⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hne)
  let e : Fin (k + 1) ↪o O := F.orderEmbOfFin hk
  have memF (i : Fin (k + 1)) : e i ∈ F := Finset.orderEmbOfFin_mem F hk i
  have surjF : ∀ p ∈ F, ∃ i : Fin (k + 1), e i = p := by
    intro p hp
    have hmem : p ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hp
    exact hmem
  let D : PosDemand (k + 1) :=
    Finset.univ.filter (fun r : RowReq (k + 1) =>
      r.1.1 = 0 ∧
        E r.1.1 (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.1)
          (padIdx e (e ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) r.1.isLt⟩) r.2.2))
  have hW0 : IsWidth0 D := fun r hr => (Finset.mem_filter.mp hr).2.1
  have realE : Realizes D e := ⟨e.strictMono, fun r hr => (Finset.mem_filter.mp hr).2.2⟩
  obtain ⟨t, ht⟩ := exists_leastTop ⟨e, realE⟩
  refine ⟨k, D, t, hW0, ht, ?_⟩
  obtain ⟨v, hv, hvt⟩ := ht.1
  let f : O → O := fun p => if hp : p ∈ F then v (surjF p hp).choose else p
  have he (i : Fin (k + 1)) : f (e i) = v i := by
    have hp : e i ∈ F := memF i
    simp only [f, dif_pos hp]
    rw [e.injective (surjF (e i) hp).choose_spec]
  have hmono : ∀ p ∈ F, ∀ q ∈ F, p < q → f p < f q := by
    intro p hp q hq pq
    obtain ⟨i, rfl⟩ := surjF p hp
    obtain ⟨j, rfl⟩ := surjF q hq
    rw [he i, he j]
    exact hv.1 (e.strictMono.lt_iff_lt.mp pq)
  have hkeep : ∀ p ∈ F, ∀ q ∈ F, Reach p q → Reach (f p) (f q) := by
    intro p hp q hq hRpq
    obtain ⟨i, rfl⟩ := surjF p hp
    obtain ⟨j, rfl⟩ := surjF q hq
    let r : RowReq (k + 1) := ⟨⟨0, Nat.succ_pos k⟩, (fun _ => i, fun _ => j)⟩
    have hr : r ∈ D := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, rfl, ?_⟩
      exact hRpq.congr (fun m hm => by
        obtain rfl : m = 0 := by omega
        simp [r, padIdx]) (fun m hm => by
        obtain rfl : m = 0 := by omega
        simp [r, padIdx])
    have hvR := hv.2 r hr
    rw [he i, he j]
    exact hvR.congr (fun m hm => by
      dsimp only [r] at hm
      obtain rfl : m = 0 := by omega
      simp [r, padIdx]) (fun m hm => by
      dsimp only [r] at hm
      obtain rfl : m = 0 := by omega
      simp [r, padIdx])
  have hRfab : Reach (f a₀) (f b₀) := hkeep a₀ haF b₀ hbF hR₀
  have hFfab : RealF cs (f a₀) (f b₀) := hFwit f hmono hkeep
  have hfa_pos : (0 : O) < f a₀ := by
    have hlt := realF_lt hFfab
    by_contra! hle
    have hzero : f a₀ = 0 := le_antisymm hle zero_le
    -- `f a₀ < f b₀` and `Reach (f a₀) (f b₀)` cannot hold at `f a₀ = 0`
    -- because reflecting `{0}` via `Reach 0 (f b₀)` gives `g 0 < 0`.
    obtain ⟨g, rg⟩ := hRfab.respond {0} (by simp [hzero ▸ hlt])
    have h0lt : g 0 < 0 := hzero ▸ rg.bound 0 (Finset.mem_singleton_self 0)
    exact not_lt_of_ge zero_le h0lt
  have hbd : (ω : O) ^ (1 + valF cs) ≤ f a₀ := by
    simpa using realF_bound (valF cs) cs rfl hRfab hFfab 0 hfa_pos
  obtain ⟨ib, hib⟩ := surjF b₀ hbF
  have hfb_le : f b₀ ≤ t := by
    rw [← hib, he ib, ← hvt]
    exact hv.1.monotone (Fin.le_last ib)
  exact hbd.trans ((realF_lt hFfab).le.trans hfb_le)

/-- **Unconditional ZFC lower bound `ε₀ ≤ width0LeastTopSup`.** -/
theorem eps0_le_width0LeastTopSup : veblen 1 0 ≤ width0LeastTopSup := by
  rw [eps0_eq_iSup_tower]
  refine Ordinal.iSup_le fun n => ?_
  cases n with
  | zero =>
    obtain ⟨k, D, t, hW0, ht, hbd⟩ := ptree_exists_width0_demand []
    have h1 : (1 : O) ≤ (ω : O) ^ (1 + valF []) := by simpa using Ordinal.one_lt_omega0.le
    let idx : { p : Σ k : ℕ, PosDemand (k + 1) // IsWidth0 p.2 ∧ ∃ t : O, LeastTop p.2 t } :=
      ⟨⟨k, D⟩, hW0, t, ht⟩
    have heq : idx.2.2.choose = t := leastTop_unique idx.2.2.choose_spec ht
    exact (h1.trans hbd).trans (heq ▸ Ordinal.le_iSup (fun p => p.2.2.choose) idx)
  | succ n =>
    obtain ⟨k, D, t, hW0, ht, hbd⟩ := ptree_exists_width0_demand (towerTree n)
    rw [one_add_valF_towerTree n] at hbd
    let idx : { p : Σ k : ℕ, PosDemand (k + 1) // IsWidth0 p.2 ∧ ∃ t : O, LeastTop p.2 t } :=
      ⟨⟨k, D⟩, hW0, t, ht⟩
    have heq : idx.2.2.choose = t := leastTop_unique idx.2.2.choose_spec ht
    exact hbd.trans (heq ▸ Ordinal.le_iSup (fun p => p.2.2.choose) idx)

/-- `width0LeastTopSup ≤ S_top` (stage 1 of `iterCore`). -/
theorem width0LeastTopSup_le_stage_one :
    width0LeastTopSup ≤ (iterCore ordinal_omegaRegular 1).1 := by
  refine Ordinal.iSup_le fun p => ?_
  have hmem : p.2.2.choose ∈ Set.Iio (iterCore ordinal_omegaRegular 1).1 := by
    rw [Iio_iterCore_one_eq_leastTops ordinal_omegaRegular]
    exact Set.mem_iUnion.mpr ⟨p.1, p.2.2.choose, p.2.2.choose_spec, le_rfl⟩
  exact le_of_lt hmem

/-- **Unconditional ZFC chain `ε₀ ≤ S_top_0 ≤ S_top ≤ C_E`.** -/
theorem eps0_le_stage_one_le_core :
    veblen 1 0 ≤ width0LeastTopSup ∧
      width0LeastTopSup ≤ (iterCore ordinal_omegaRegular 1).1 ∧
      (iterCore ordinal_omegaRegular 1).1 ≤ coreLimit ordinal_omegaRegular :=
  ⟨eps0_le_width0LeastTopSup, width0LeastTopSup_le_stage_one,
    iterCore_le_core ordinal_omegaRegular (coreLimit_isCore ordinal_omegaRegular) 1⟩

/-! ### 6. `R1Calculator` corroboration below `ε₀` (`by decide`) -/

open R1Calculator in
/-- Kernel-verified `R1Calculator` checks for the `PTree` tower landmarks `ω`, `ω^2`, `ω^ω`,
`ω^(ω^2)`, and `ω^(ω^ω)` below `ε₀`. -/
theorem r1check_tower_below_eps0 :
    let oOne := ONote.oadd 0 1 0
    let oTwo := ONote.oadd 0 2 0
    let oOmega := ONote.oadd oOne 1 0
    let oOmegaSq := ONote.oadd oTwo 1 0
    let oOmegaOmega := ONote.oadd oOmega 1 0
    let oOmegaOmegaSq := ONote.oadd oOmegaSq 1 0
    let oTower3 := ONote.oadd oOmegaOmega 1 0
    endpoint oOmega = .oadd oOne 1 oOne ∧
    endpoint oOmegaSq = .oadd oTwo 1 oTwo ∧
    endpoint oOmegaOmega = .oadd oOmega 1 (.oadd oOne 1 oOne) ∧
    endpoint oOmegaOmegaSq = .oadd oOmegaSq 1 (.oadd oTwo 1 oTwo) ∧
    endpoint oTower3 = .oadd oOmegaOmega 1 (.oadd oOmega 1 (.oadd oOne 1 oOne)) ∧
    intervalCheck ⟨oOmegaOmegaSq, by decide⟩
      ⟨.oadd oOmegaSq 1 (.oadd oTwo 1 oTwo), by decide⟩ = true ∧
    intervalCheck ⟨oOmegaOmegaSq, by decide⟩
      ⟨.oadd oOmegaSq 1 (.oadd oTwo 1 (.oadd 0 3 0)), by decide⟩ = false ∧
    intervalCheck ⟨oTower3, by decide⟩
      ⟨.oadd oOmegaOmega 1 (.oadd oOmega 1 (.oadd oOne 1 oOne)), by decide⟩ = true ∧
    intervalCheck ⟨oTower3, by decide⟩
      ⟨.oadd oOmegaOmega 1 (.oadd oOmega 1 (.oadd oOne 1 oTwo)), by decide⟩ = false := by
  decide

end LogicUnity.CrossRepo.JointPinsEps0ZFC

#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.expand_valF_lt
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.expand_valF_iSup
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.eps0_eq_iSup_tower
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.expand_realF
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.realF_bound
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.exists_core_gt_countable
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.exists_realF_of_core_countable
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.core_countable_add_eps0_le
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.core_countable_mod_eps0
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.least_core_add_eps0_le
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.eps0_le_least_core
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.least_core_mod_eps0
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.core_eps0_le
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.ptree_exists_width0_demand
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.eps0_le_width0LeastTopSup
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.width0LeastTopSup_le_stage_one
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.eps0_le_stage_one_le_core
#print axioms LogicUnity.CrossRepo.JointPinsEps0ZFC.r1check_tower_below_eps0
