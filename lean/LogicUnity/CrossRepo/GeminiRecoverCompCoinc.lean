import LogicUnity.CrossRepo.GeminiRecoverMultiPoints

/-!
# RECOVER: Exact All-`n` General Two-Code `Fin 2` Coincidence Criterion & Unconditional Composition-Pair Invariance

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) and Row 24 (two-point `RECOVER`) of
`BLOCKED-OPUS56.md` with **general, stage-independent (`∀ n`) laws** covering arbitrary
two-code sets `W = {w₁, w₂}` (including **same-critical-point** pairs `crit w₁ = crit w₂`
and **coincident transfer edges** `P.move w₁ 0 1 ∧ P.move w₂ 0 1`), for arbitrary limit
ranks `o, o'` and arbitrary strong movers `z : Self ho`, `z' : Self ho'`:

1. **Universal Composition-Coincidence & Separation Laws** (for arbitrary `a, b, g, h : Self ho`):
   - `coincident_comp_right_iff`:
     `(∃ x ≥ max (crit a) (crit (a ∘ b)), a(x) = (a ∘ b)(x)) ↔ crit a < crit b`.
   - `coincident_comp_left_iff`:
     `(∃ x ≥ max (crit a) (crit (b ∘ a)), a(x) = (b ∘ a)(x)) ↔ a(crit a) < crit b`.
   - `comp_right_ne_at_crit`, `comp_left_ne_at_crit`: `a` and `a ∘ b` (resp. `a` and `b ∘ a`)
     always disagree at either `crit a` or `crit b`.
   - `coincident_comp_left_cancel`: when `crit g, crit h ≤ crit a`, coincidence of `a ∘ g`
     and `a ∘ h` on `[max (crit (a ∘ g)) (crit (a ∘ h)), o)` is equivalent to coincidence of
     `g` and `h` on `[max (crit g) (crit h), o)`.
2. **Exact All-`n` General Two-Code `Fin 2` Coincidence Equivalence**:
   - `two_invariant_pair_iff_coinc`: for any two codes `w₁, w₂ : Code` satisfying `hsep`
     (`crit w₁ ≠ crit w₂ ∨ eval w₁ = eval w₂ ∨ ∃ k, w₁(γ k) ≠ w₂(γ k)`), full `Fin 2`
     pattern invariance on `{w₁, w₂}` (including coincident edges) holds **if and only if**
     `z` and `z'` agree on `∃ x ≥ max (crit w₁) (crit w₂), eval w₁ x = eval w₂ x`.
3. **Unconditional All-`n` `Fin 2` Invariance Families (Zero Critical-Point Hypotheses)**:
   - `two_invariant_pair_comp_right`: `{w₁, .comp w₁ u}` for **every** `w₁, u : Code`.
   - `two_invariant_pair_comp_left`: `{w₁, .comp u w₁}` for **every** `w₁, u : Code`.
   - `two_invariant_of_named_coinc`: any `{w₁, w₂}` satisfying `hsep` that coincide at some
     critical point `γ z k ≥ max (crit w₁) (crit w₂)`.
   - `two_invariant_comp_left_cancel_iff`: exact `Fin 2` invariance equivalence between
     `{.comp a w₁, .comp a w₂}` and `{w₁, w₂}` when `crit w₁, crit w₂ ≤ crit a`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverCompCoinc

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open scoped Classical

universe u v

/-! ## Section 1. Universal Composition-Coincidence & Mover Separation Laws -/

section MoverLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho

theorem act_gt_self_of_crit_le (g : Self ho) {x : Set.Iio o} (hx : (Alg).crit g ≤ x) :
    x < (Alg).act g x :=
  lt_of_le_of_ne ((Alg).act_strictMono g).le_apply
    (fun heq => hx.not_gt ((RoadRecover.fixed_iff g x).mp heq.symm))

theorem act_isCrit (h g : Self ho) :
    ∃ u : Self ho, (Alg).crit u = (Alg).act h ((Alg).crit g) :=
  ⟨(Alg).app h g, (Alg).crit_app h g⟩

theorem add_lt_of_isCrit {c : Set.Iio o} (hc : ∃ u : Self ho, (Alg).crit u = c)
    {α β : Set.Iio o} (hα : α < c) (hβ : β < c) : α.val + β.val < c.val := by
  obtain ⟨u, rfl⟩ := hc
  exact GeminiRecoverUnrelatedMovers2.add_lt_crit u hα hβ

theorem kappa_strictMono (g : Self ho) : StrictMono (kappa Alg g) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => exact (Alg).crit_lt g
  | succ k ih => exact (Alg).act_strictMono g ih

theorem kappa_ge_crit (g : Self ho) (r : ℕ) : (Alg).crit g ≤ kappa Alg g r :=
  (kappa_strictMono g).monotone (Nat.zero_le r)

theorem exists_kappa_lt_crit_le_act (g h : Self ho) (hgh : (Alg).crit g < (Alg).crit h) :
    ∃ r : ℕ, (Alg).crit g ≤ kappa Alg g r ∧
      kappa Alg g r < (Alg).crit h ∧
      (Alg).crit h ≤ (Alg).act g (kappa Alg g r) := by
  have hex : ∃ n : ℕ, (Alg).crit h < kappa Alg g n := by
    obtain ⟨n, hn⟩ := orbit_cofinal g ((Alg).crit h)
    exact ⟨n, hn⟩
  let k := Nat.find hex
  have hk_spec : (Alg).crit h < kappa Alg g k := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hk_spec
    exact hgh.asymm hk_spec
  let m := k - 1
  have hm_succ : m + 1 = k := by omega
  have hm_le : kappa Alg g m ≤ (Alg).crit h :=
    not_lt.mp (Nat.find_min hex (show m < k by omega))
  rcases hm_le.eq_or_lt with hmeq | hmlt
  · have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq] at hmeq
      exact hgh.ne hmeq
    let r := m - 1
    have hr_succ : r + 1 = m := by omega
    refine ⟨r, kappa_ge_crit g r, ?_, ?_⟩
    · rw [← hmeq, ← hr_succ]
      exact kappa_strictMono g (Nat.lt_succ_self r)
    · change (Alg).crit h ≤ kappa Alg g (r + 1)
      rw [hr_succ, hmeq]
  · refine ⟨m, kappa_ge_crit g m, hmlt, ?_⟩
    change (Alg).crit h ≤ kappa Alg g (m + 1)
    rw [hm_succ]
    exact hk_spec.le

theorem exists_ge_max_crit_act_ne (g h : Self ho) (hne : (Alg).crit g ≠ (Alg).crit h) :
    ∃ x : Set.Iio o, max ((Alg).crit g) ((Alg).crit h) ≤ x ∧
      (Alg).act g x ≠ (Alg).act h x := by
  have aux : ∀ a b : Self ho, (Alg).crit a < (Alg).crit b →
      ∃ x : Set.Iio o, (Alg).crit b ≤ x ∧ (Alg).act a x ≠ (Alg).act b x := by
    intro a b hab
    by_cases h0 : (Alg).act a ((Alg).crit b) ≠ (Alg).act b ((Alg).crit b)
    · exact ⟨(Alg).crit b, le_rfl, h0⟩
    · push Not at h0
      have hsum_lt_b1 : ((Alg).crit b).val + ((Alg).crit a).val <
          ((Alg).act b ((Alg).crit b)).val :=
        add_lt_of_isCrit (act_isCrit b b) ((Alg).crit_lt b) (hab.trans ((Alg).crit_lt b))
      have hsum_lt_o : ((Alg).crit b).val + ((Alg).crit a).val < o :=
        hsum_lt_b1.trans ((Alg).act b ((Alg).crit b)).prop
      let x : Set.Iio o := ⟨((Alg).crit b).val + ((Alg).crit a).val, hsum_lt_o⟩
      refine ⟨x, Subtype.coe_le_coe.mp le_self_add, ?_⟩
      intro heq
      have hval := congrArg Subtype.val heq
      rw [GeminiRecoverUnrelatedMovers2.act_add a ((Alg).crit b) ((Alg).crit a) hsum_lt_o,
          GeminiRecoverUnrelatedMovers2.act_add b ((Alg).crit b) ((Alg).crit a) hsum_lt_o,
          h0, (Alg).crit_fix b ((Alg).crit a) hab] at hval
      have hlt : ((Alg).act b ((Alg).crit b)).val + ((Alg).crit a).val <
          ((Alg).act b ((Alg).crit b)).val + ((Alg).act a ((Alg).crit a)).val :=
        (add_lt_add_iff_left _).mpr (Subtype.coe_lt_coe.mpr ((Alg).crit_lt a))
      exact hlt.ne' hval
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨x, hx, hact⟩ := aux g h hlt
    exact ⟨x, max_le (hlt.le.trans hx) hx, hact⟩
  · obtain ⟨x, hx, hact⟩ := aux h g hgt
    exact ⟨x, max_le hx (hgt.le.trans hx), hact.symm⟩

/-- **Universal Right-Composition Coincidence Dichotomy**:
    `a` and `a ∘ b` agree at some ordinal `x ≥ max (crit a) (crit (a ∘ b))` if and only if
    `crit a < crit b`. -/
theorem coincident_comp_right_iff (a b : Self ho) :
    (∃ x : Set.Iio o, max ((Alg).crit a) ((Alg).crit ((Cmp).comp a b)) ≤ x ∧
        (Alg).act a x = (Alg).act ((Cmp).comp a b) x) ↔
      (Alg).crit a < (Alg).crit b := by
  constructor
  · rintro ⟨x, hx, heq⟩
    have hxa : (Alg).crit a ≤ x := (le_max_left _ _).trans hx
    rw [(Cmp).act_comp] at heq
    have hbx : (Alg).act b x = x := ((Alg).act_strictMono a).injective heq.symm
    exact hxa.trans_lt ((RoadRecover.fixed_iff b x).mp hbx)
  · intro hab
    refine ⟨(Alg).crit a, ?_, ?_⟩
    · rw [(Cmp).crit_comp, min_eq_left hab.le, max_self]
    · rw [(Cmp).act_comp, (Alg).crit_fix b ((Alg).crit a) hab]

/-- **Universal Left-Composition Coincidence Dichotomy**:
    `a` and `b ∘ a` agree at some ordinal `x ≥ max (crit a) (crit (b ∘ a))` if and only if
    `a(crit a) < crit b`. -/
theorem coincident_comp_left_iff (a b : Self ho) :
    (∃ x : Set.Iio o, max ((Alg).crit a) ((Alg).crit ((Cmp).comp b a)) ≤ x ∧
        (Alg).act a x = (Alg).act ((Cmp).comp b a) x) ↔
      (Alg).act a ((Alg).crit a) < (Alg).crit b := by
  constructor
  · rintro ⟨x, hx, heq⟩
    have hxa : (Alg).crit a ≤ x := (le_max_left _ _).trans hx
    rw [(Cmp).act_comp] at heq
    have hlt_b : (Alg).act a x < (Alg).crit b := (RoadRecover.fixed_iff b ((Alg).act a x)).mp heq.symm
    exact (((Alg).act_strictMono a).monotone hxa).trans_lt hlt_b
  · intro hab
    have hca_lt_cb : (Alg).crit a < (Alg).crit b := ((Alg).crit_lt a).trans hab
    refine ⟨(Alg).crit a, ?_, ?_⟩
    · rw [(Cmp).crit_comp, min_eq_right hca_lt_cb.le, max_self]
    · rw [(Cmp).act_comp, (Alg).crit_fix b ((Alg).act a ((Alg).crit a)) hab]

/-- **Universal Right-Composition Critical Separation**:
    `a` and `a ∘ b` always disagree at either `crit a` or `crit b`. -/
theorem comp_right_ne_at_crit (a b : Self ho) :
    (Alg).act a ((Alg).crit a) ≠ (Alg).act ((Cmp).comp a b) ((Alg).crit a) ∨
      (Alg).act a ((Alg).crit b) ≠ (Alg).act ((Cmp).comp a b) ((Alg).crit b) := by
  by_cases hba : (Alg).crit b ≤ (Alg).crit a
  · left
    rw [(Cmp).act_comp]
    exact ((Alg).act_strictMono a (act_gt_self_of_crit_le b hba)).ne
  · right
    rw [(Cmp).act_comp]
    exact ((Alg).act_strictMono a ((Alg).crit_lt b)).ne

/-- **Universal Left-Composition Critical Separation**:
    `a` and `b ∘ a` always disagree at either `crit a` or `crit b`. -/
theorem comp_left_ne_at_crit (a b : Self ho) :
    (Alg).act a ((Alg).crit a) ≠ (Alg).act ((Cmp).comp b a) ((Alg).crit a) ∨
      (Alg).act a ((Alg).crit b) ≠ (Alg).act ((Cmp).comp b a) ((Alg).crit b) := by
  by_cases hba : (Alg).crit b ≤ (Alg).act a ((Alg).crit a)
  · left
    rw [(Cmp).act_comp]
    exact (act_gt_self_of_crit_le b hba).ne
  · right
    rw [(Cmp).act_comp]
    have hca_lt_cb : (Alg).crit a < (Alg).crit b := ((Alg).crit_lt a).trans (not_le.mp hba)
    have hcb_lt_acb : (Alg).crit b < (Alg).act a ((Alg).crit b) :=
      act_gt_self_of_crit_le a hca_lt_cb.le
    exact (act_gt_self_of_crit_le b hcb_lt_acb.le).ne

/-- **Universal Left-Composition Cancellation for Coincidence**:
    when `crit g ≤ crit a` and `crit h ≤ crit a`, `a ∘ g` and `a ∘ h` coincide above their
    max critical point if and only if `g` and `h` do. -/
theorem coincident_comp_left_cancel (a g h : Self ho)
    (hg : (Alg).crit g ≤ (Alg).crit a) (hh : (Alg).crit h ≤ (Alg).crit a) :
    (∃ x : Set.Iio o, max ((Alg).crit ((Cmp).comp a g)) ((Alg).crit ((Cmp).comp a h)) ≤ x ∧
        (Alg).act ((Cmp).comp a g) x = (Alg).act ((Cmp).comp a h) x) ↔
      (∃ x : Set.Iio o, max ((Alg).crit g) ((Alg).crit h) ≤ x ∧
        (Alg).act g x = (Alg).act h x) := by
  have hcg : (Alg).crit ((Cmp).comp a g) = (Alg).crit g := by
    rw [(Cmp).crit_comp, min_eq_right hg]
  have hch : (Alg).crit ((Cmp).comp a h) = (Alg).crit h := by
    rw [(Cmp).crit_comp, min_eq_right hh]
  rw [hcg, hch]
  constructor
  · rintro ⟨x, hx, heq⟩
    rw [(Cmp).act_comp, (Cmp).act_comp] at heq
    exact ⟨x, hx, ((Alg).act_strictMono a).injective heq⟩
  · rintro ⟨x, hx, heq⟩
    refine ⟨x, hx, ?_⟩
    rw [(Cmp).act_comp, (Cmp).act_comp, heq]

end MoverLaws

/-! ## Section 2. Exact All-`n` General Two-Code `Fin 2` Coincidence Equivalence -/

section TwoCodeCoinc

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma Alg
local notation "γ'" => RealizeAbstractTables.gamma Alg'

/-- Canonical two-point pattern with `0 < 1` and a coincident transfer edge `w₁(0) = 1 = w₂(0)`. -/
def coincPattern (w₁ w₂ : Code) : Pattern (Fin 2) where
  lt i j := i = 0 ∧ j = 1
  move w i j := (w = w₁ ∨ w = w₂) ∧ i = 0 ∧ j = 1

/-- Swap the two indices of a `Fin 2` pattern. -/
private def swapPattern (P : Pattern (Fin 2)) : Pattern (Fin 2) where
  lt i j := P.lt (Equiv.swap (0 : Fin 2) 1 i) (Equiv.swap (0 : Fin 2) 1 j)
  move w i j := P.move w (Equiv.swap (0 : Fin 2) 1 i) (Equiv.swap (0 : Fin 2) 1 j)

private theorem observes_swapPattern_iff (z : Self ho) (W : Set Code) (P : Pattern (Fin 2)) :
    Observes Cmp z W (swapPattern P) ↔ Observes Cmp z W P := by
  let σ := Equiv.swap (0 : Fin 2) 1
  constructor
  · rintro ⟨x, hlt, hmv⟩
    refine ⟨x ∘ σ, ?_, ?_⟩
    · intro i j
      simpa [swapPattern, σ] using hlt (σ i) (σ j)
    · intro w hw i j
      simpa [swapPattern, σ] using hmv w hw (σ i) (σ j)
  · rintro ⟨x, hlt, hmv⟩
    refine ⟨x ∘ σ, ?_, ?_⟩
    · intro i j
      exact hlt (σ i) (σ j)
    · intro w hw i j
      exact hmv w hw (σ i) (σ j)

/-- Exact condition for a two-point ordered pattern `0 < 1` on `{w₁, w₂}` with a coincident
    transfer edge `w₁(0) = 1` and `w₂(0) = 1`. -/
private theorem two_codes_coinc_iff_ordered (z : Self ho) (w₁ w₂ : Code)
    (P : Pattern (Fin 2)) (h01 : P.lt 0 1) (he1 : P.move w₁ 0 1) (he2 : P.move w₂ 0 1) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      ¬ P.lt 0 0 ∧ ¬ P.lt 1 1 ∧ ¬ P.lt 1 0 ∧
      ¬ P.move w₁ 0 0 ∧ ¬ P.move w₁ 1 0 ∧ ¬ P.move w₁ 1 1 ∧
      ¬ P.move w₂ 0 0 ∧ ¬ P.move w₂ 1 0 ∧ ¬ P.move w₂ 1 1 ∧
      ∃ x₀ : Set.Iio o,
        max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
            ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤ x₀ ∧
        (Alg).act (RealizeQiSource.eval Cmp z w₁) x₀ =
          (Alg).act (RealizeQiSource.eval Cmp z w₂) x₀ := by
  let g := RealizeQiSource.eval Cmp z w₁
  let h := RealizeQiSource.eval Cmp z w₂
  have hw₁ : w₁ ∈ ({w₁, w₂} : Set Code) := Set.mem_insert w₁ {w₂}
  have hw₂ : w₂ ∈ ({w₁, w₂} : Set Code) := Set.mem_insert_of_mem w₁ (Set.mem_singleton w₂)
  constructor
  · rintro ⟨x, hlt, hmv⟩
    have hx01 : x 0 < x 1 := (hlt 0 1).mpr h01
    have hgx0 : (Alg).act g (x 0) = x 1 := (hmv w₁ hw₁ 0 1).mpr he1
    have hhx0 : (Alg).act h (x 0) = x 1 := (hmv w₂ hw₂ 0 1).mpr he2
    have hge_g : (Alg).crit g ≤ x 0 := by
      by_contra hlt_g
      exact hx01.ne (((Alg).crit_fix g (x 0) (not_le.mp hlt_g)).symm.trans hgx0)
    have hge_h : (Alg).crit h ≤ x 0 := by
      by_contra hlt_h
      exact hx01.ne (((Alg).crit_fix h (x 0) (not_le.mp hlt_h)).symm.trans hhx0)
    have hgx1 : x 1 < (Alg).act g (x 1) := act_gt_self_of_crit_le g (hge_g.trans hx01.le)
    have hhx1 : x 1 < (Alg).act h (x 1) := act_gt_self_of_crit_le h (hge_h.trans hx01.le)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, x 0, max_le hge_g hge_h, hgx0.trans hhx0.symm⟩
    · exact fun h0 => lt_irrefl (x 0) ((hlt 0 0).mpr h0)
    · exact fun h1 => lt_irrefl (x 1) ((hlt 1 1).mpr h1)
    · exact fun h10 => hx01.asymm ((hlt 1 0).mpr h10)
    · exact fun h00 => hx01.ne (((hmv w₁ hw₁ 0 0).mpr h00).symm.trans hgx0)
    · exact fun h10 => (hx01.trans hgx1).ne' ((hmv w₁ hw₁ 1 0).mpr h10)
    · exact fun h11 => hgx1.ne' ((hmv w₁ hw₁ 1 1).mpr h11)
    · exact fun h00 => hx01.ne (((hmv w₂ hw₂ 0 0).mpr h00).symm.trans hhx0)
    · exact fun h10 => (hx01.trans hhx1).ne' ((hmv w₂ hw₂ 1 0).mpr h10)
    · exact fun h11 => hhx1.ne' ((hmv w₂ hw₂ 1 1).mpr h11)
  · rintro ⟨hn00, hn11, hn10, hnw100, hnw110, hnw111, hnw200, hnw210, hnw211, x₀, hx₀, heq⟩
    have hge_g : (Alg).crit g ≤ x₀ := (le_max_left _ _).trans hx₀
    have hge_h : (Alg).crit h ≤ x₀ := (le_max_right _ _).trans hx₀
    have hx01 : x₀ < (Alg).act g x₀ := act_gt_self_of_crit_le g hge_g
    have hgx1 : (Alg).act g x₀ < (Alg).act g ((Alg).act g x₀) :=
      act_gt_self_of_crit_le g (hge_g.trans hx01.le)
    have hhx1 : (Alg).act g x₀ < (Alg).act h ((Alg).act g x₀) :=
      act_gt_self_of_crit_le h (hge_h.trans hx01.le)
    let x : Fin 2 → Set.Iio o := ![x₀, (Alg).act g x₀]
    refine ⟨x, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · exact iff_of_false (lt_irrefl _) hn00
      · exact iff_of_true hx01 h01
      · exact iff_of_false hx01.asymm hn10
      · exact iff_of_false (lt_irrefl _) hn11
    · intro w hw i j
      rcases Set.mem_insert_iff.mp hw with rfl | hw'
      · fin_cases i <;> fin_cases j
        · exact iff_of_false hx01.ne' hnw100
        · exact iff_of_true rfl he1
        · exact iff_of_false (hx01.trans hgx1).ne' hnw110
        · exact iff_of_false hgx1.ne' hnw111
      · have hw_eq : w = w₂ := Set.mem_singleton_iff.mp hw'
        subst hw_eq
        fin_cases i <;> fin_cases j
        · exact iff_of_false (heq.symm ▸ hx01).ne' hnw200
        · exact iff_of_true heq.symm he2
        · exact iff_of_false (hx01.trans hhx1).ne' hnw210
        · exact iff_of_false hhx1.ne' hnw211

/-- Exact condition for a two-point ordered pattern `0 < 1` on `{w₁, w₂}` where
    `w₁` sends `0 ↦ 1` and `w₂` does not send `0 ↦ 1`. -/
private theorem two_codes_one_edge_iff_ordered (z : Self ho) (w₁ w₂ : Code)
    (P : Pattern (Fin 2)) (h01 : P.lt 0 1) (he1 : P.move w₁ 0 1) (hne2 : ¬ P.move w₂ 0 1)
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      ¬ P.lt 0 0 ∧ ¬ P.lt 1 1 ∧ ¬ P.lt 1 0 ∧
      ¬ P.move w₁ 0 0 ∧ ¬ P.move w₁ 1 0 ∧ ¬ P.move w₁ 1 1 ∧
      ¬ P.move w₂ 1 0 ∧
      ((P.move w₂ 0 0 ∧ P.move w₂ 1 1 ∧
          (Alg).act (RealizeQiSource.eval Cmp z w₁) ((Alg).crit (RealizeQiSource.eval Cmp z w₁)) <
            (Alg).crit (RealizeQiSource.eval Cmp z w₂)) ∨
       (P.move w₂ 0 0 ∧ ¬ P.move w₂ 1 1 ∧
          (Alg).crit (RealizeQiSource.eval Cmp z w₁) < (Alg).crit (RealizeQiSource.eval Cmp z w₂)) ∨
       (¬ P.move w₂ 0 0 ∧ ¬ P.move w₂ 1 1 ∧
          RealizeQiSource.eval Cmp z w₁ ≠ RealizeQiSource.eval Cmp z w₂)) := by
  let g := RealizeQiSource.eval Cmp z w₁
  let h := RealizeQiSource.eval Cmp z w₂
  have hw₁ : w₁ ∈ ({w₁, w₂} : Set Code) := Set.mem_insert w₁ {w₂}
  have hw₂ : w₂ ∈ ({w₁, w₂} : Set Code) := Set.mem_insert_of_mem w₁ (Set.mem_singleton w₂)
  constructor
  · rintro ⟨x, hlt, hmv⟩
    have hx01 : x 0 < x 1 := (hlt 0 1).mpr h01
    have hgx0 : (Alg).act g (x 0) = x 1 := (hmv w₁ hw₁ 0 1).mpr he1
    have hge_g : (Alg).crit g ≤ x 0 := by
      by_contra hlt_g
      exact hx01.ne (((Alg).crit_fix g (x 0) (not_le.mp hlt_g)).symm.trans hgx0)
    have hgx1_gt : x 1 < (Alg).act g (x 1) := act_gt_self_of_crit_le g (hge_g.trans hx01.le)
    have hne_gh : (Alg).act h (x 0) ≠ (Alg).act g (x 0) := by
      rw [hgx0]
      exact fun heq => hne2 ((hmv w₂ hw₂ 0 1).mp heq)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h0 => lt_irrefl (x 0) ((hlt 0 0).mpr h0)
    · exact fun h1 => lt_irrefl (x 1) ((hlt 1 1).mpr h1)
    · exact fun h10 => hx01.asymm ((hlt 1 0).mpr h10)
    · exact fun h00 => hx01.ne (((hmv w₁ hw₁ 0 0).mpr h00).symm.trans hgx0)
    · exact fun h10 => (hx01.trans hgx1_gt).ne' ((hmv w₁ hw₁ 1 0).mpr h10)
    · exact fun h11 => hgx1_gt.ne' ((hmv w₁ hw₁ 1 1).mpr h11)
    · intro h10
      have h1 := (hmv w₂ hw₂ 1 0).mpr h10
      have hle : x 1 ≤ (Alg).act h (x 1) := ((Alg).act_strictMono h).le_apply
      rw [h1] at hle
      exact hx01.not_ge hle
    · by_cases hx0h : x 0 < (Alg).crit h
      · have hm200 : P.move w₂ 0 0 := (hmv w₂ hw₂ 0 0).mp ((RoadRecover.fixed_iff h (x 0)).mpr hx0h)
        by_cases hx1h : x 1 < (Alg).crit h
        · left
          have hm211 : P.move w₂ 1 1 := (hmv w₂ hw₂ 1 1).mp ((RoadRecover.fixed_iff h (x 1)).mpr hx1h)
          have hgg : (Alg).act g ((Alg).crit g) ≤ x 1 := by
            rw [← hgx0]; exact ((Alg).act_strictMono g).monotone hge_g
          exact ⟨hm200, hm211, hgg.trans_lt hx1h⟩
        · right; left
          have hnm211 : ¬ P.move w₂ 1 1 := fun hm =>
            hx1h ((RoadRecover.fixed_iff h (x 1)).mp ((hmv w₂ hw₂ 1 1).mpr hm))
          exact ⟨hm200, hnm211, hge_g.trans_lt hx0h⟩
      · right; right
        have hnm200 : ¬ P.move w₂ 0 0 := fun hm =>
          hx0h ((RoadRecover.fixed_iff h (x 0)).mp ((hmv w₂ hw₂ 0 0).mpr hm))
        have hnm211 : ¬ P.move w₂ 1 1 := fun hm =>
          hx0h (hx01.trans ((RoadRecover.fixed_iff h (x 1)).mp ((hmv w₂ hw₂ 1 1).mpr hm)))
        exact ⟨hnm200, hnm211, fun heq => hne_gh (congrArg (fun f => (Alg).act f (x 0)) heq.symm)⟩
  · rintro ⟨hn00, hn11, hn10, hnw100, hnw110, hnw111, hnw210, hcases⟩
    have build : ∀ (x₀ : Set.Iio o),
        (Alg).crit g ≤ x₀ →
        (x₀ < (Alg).crit h ↔ P.move w₂ 0 0) →
        ((Alg).act g x₀ < (Alg).crit h ↔ P.move w₂ 1 1) →
        (Alg).act h x₀ ≠ (Alg).act g x₀ →
        Observes Cmp z ({w₁, w₂} : Set Code) P := by
      intro x₀ hge hx0h hgx0h hne
      let x : Fin 2 → Set.Iio o := ![x₀, (Alg).act g x₀]
      have hx01 : x₀ < (Alg).act g x₀ := act_gt_self_of_crit_le g hge
      have hgx1_gt : (Alg).act g x₀ < (Alg).act g ((Alg).act g x₀) :=
        (Alg).act_strictMono g hx01
      refine ⟨x, ?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j
        · exact iff_of_false (lt_irrefl _) hn00
        · exact iff_of_true hx01 h01
        · exact iff_of_false hx01.asymm hn10
        · exact iff_of_false (lt_irrefl _) hn11
      · intro w hw i j
        rcases Set.mem_insert_iff.mp hw with rfl | hw'
        · fin_cases i <;> fin_cases j
          · exact iff_of_false hx01.ne' hnw100
          · exact iff_of_true rfl he1
          · exact iff_of_false (hx01.trans hgx1_gt).ne' hnw110
          · exact iff_of_false hgx1_gt.ne' hnw111
        · have hw_eq : w = w₂ := Set.mem_singleton_iff.mp hw'
          subst hw_eq
          fin_cases i <;> fin_cases j
          · exact (RoadRecover.fixed_iff h x₀).trans hx0h
          · exact iff_of_false hne hne2
          · refine iff_of_false (fun heq => ?_) hnw210
            have hle : (Alg).act g x₀ ≤ (Alg).act h ((Alg).act g x₀) :=
              ((Alg).act_strictMono h).le_apply
            dsimp [x] at heq
            rw [heq] at hle
            exact hx01.not_ge hle
          · exact (RoadRecover.fixed_iff h ((Alg).act g x₀)).trans hgx0h
    rcases hcases with ⟨hm200, hm211, hgg⟩ | ⟨hm200, hnm211, hgh⟩ | ⟨hnm200, hnm211, hgh_ne⟩
    · apply build ((Alg).crit g) le_rfl
      · exact iff_of_true (((Alg).crit_lt g).trans hgg) hm200
      · exact iff_of_true hgg hm211
      · rw [(Alg).crit_fix h ((Alg).crit g) (((Alg).crit_lt g).trans hgg)]
        exact ((Alg).crit_lt g).ne
    · obtain ⟨r, hge_r, hlt_r, hact_r⟩ := exists_kappa_lt_crit_le_act g h hgh
      apply build (kappa Alg g r) hge_r
      · exact iff_of_true hlt_r hm200
      · exact iff_of_false hact_r.not_gt hnm211
      · rw [(Alg).crit_fix h (kappa Alg g r) hlt_r]
        exact (hlt_r.trans_le hact_r).ne
    · have hex : ∃ x₀ : Set.Iio o, max ((Alg).crit g) ((Alg).crit h) ≤ x₀ ∧
          (Alg).act g x₀ ≠ (Alg).act h x₀ := by
        rcases hsep with hcrit_ne | heq | ⟨k, hk⟩
        · exact exists_ge_max_crit_act_ne g h hcrit_ne
        · exact absurd heq hgh_ne
        · by_cases hcrit_ne : (Alg).crit g ≠ (Alg).crit h
          · exact exists_ge_max_crit_act_ne g h hcrit_ne
          · push Not at hcrit_ne
            refine ⟨γ z k, ?_, hk⟩
            rw [hcrit_ne, max_self]
            by_contra hlt_k
            have h1 := (Alg).crit_fix g (γ z k) (hcrit_ne.symm ▸ not_le.mp hlt_k)
            have h2 := (Alg).crit_fix h (γ z k) (not_le.mp hlt_k)
            exact hk (h1.trans h2.symm)
      obtain ⟨x₀, hx₀_ge, hx₀_ne⟩ := hex
      have hge_g : (Alg).crit g ≤ x₀ := (le_max_left _ _).trans hx₀_ge
      have hge_h : (Alg).crit h ≤ x₀ := (le_max_right _ _).trans hx₀_ge
      have hgx₀_gt : x₀ < (Alg).act g x₀ := act_gt_self_of_crit_le g hge_g
      apply build x₀ hge_g
      · exact iff_of_false hge_h.not_gt hnm200
      · exact iff_of_false (hge_h.trans hgx₀_gt.le).not_gt hnm211
      · exact hx₀_ne.symm

/-- **Exact All-`n` General Two-Code `Fin 2` Coincidence Equivalence**:
    for any two limit ranks `o, o'`, any two strong movers `z : Self ho`, `z' : Self ho'`,
    and any two codes `w₁, w₂ : Code` satisfying `hsep` (including same-critical-point pairs
    that differ on some `γ k` or agree everywhere), full `Fin 2` pattern invariance on
    `{w₁, w₂}` (including coincident transfer edges) holds **if and only if** `z` and `z'`
    agree on whether `eval w₁` and `eval w₂` meet at some ordinal `x ≥ max (crit w₁) (crit w₂)`. -/
theorem two_invariant_pair_iff_coinc (z : Self ho) (z' : Self ho') (w₁ w₂ : Code)
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, w₂} : Set Code) P) ↔
    ((∃ x : Set.Iio o,
        max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
            ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤ x ∧
        (Alg).act (RealizeQiSource.eval Cmp z w₁) x =
          (Alg).act (RealizeQiSource.eval Cmp z w₂) x) ↔
     (∃ x' : Set.Iio o',
        max ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁))
            ((Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) ≤ x' ∧
        (Alg').act (RealizeQiSource.eval Cmp' z' w₁) x' =
          (Alg').act (RealizeQiSource.eval Cmp' z' w₂) x')) := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  have hpi := RoadRecover.programs_invariant H z L z' L' w₁ w₂
  have hpi' := RoadRecover.programs_invariant H z L z' L' w₂ w₁
  have hcrit_eq : ((Alg).crit (RealizeQiSource.eval Cmp z w₁) =
      (Alg).crit (RealizeQiSource.eval Cmp z w₂)) ↔
      ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁) =
        (Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) := by
    rw [RealizeQiUniversality.critical H z L w₁, RealizeQiUniversality.critical H z L w₂,
        RealizeQiUniversality.critical H z' L' w₁, RealizeQiUniversality.critical H z' L' w₂,
        (RealizeAbstractTables.strict Alg z).injective.eq_iff,
        (RealizeAbstractTables.strict Alg' z').injective.eq_iff]
  have hgg_lt : ∀ a b : Code,
      ((Alg).act (RealizeQiSource.eval Cmp z a) ((Alg).crit (RealizeQiSource.eval Cmp z a)) <
        (Alg).crit (RealizeQiSource.eval Cmp z b)) ↔
      ((Alg').act (RealizeQiSource.eval Cmp' z' a) ((Alg').crit (RealizeQiSource.eval Cmp' z' a)) <
        (Alg').crit (RealizeQiSource.eval Cmp' z' b)) := by
    intro a b
    have h1 : (Alg).act (RealizeQiSource.eval Cmp z a) ((Alg).crit (RealizeQiSource.eval Cmp z a)) =
        (Alg).crit (RealizeQiSource.eval Cmp z (.app a a)) := by
      rw [RealizeQiSource.eval, (Alg).crit_app]
    have h1' : (Alg').act (RealizeQiSource.eval Cmp' z' a) ((Alg').crit (RealizeQiSource.eval Cmp' z' a)) =
        (Alg').crit (RealizeQiSource.eval Cmp' z' (.app a a)) := by
      rw [RealizeQiSource.eval, (Alg').crit_app]
    rw [h1, h1',
        RealizeQiUniversality.critical H z L (.app a a),
        RealizeQiUniversality.critical H z L b,
        RealizeQiUniversality.critical H z' L' (.app a a),
        RealizeQiUniversality.critical H z' L' b,
        (RealizeAbstractTables.strict Alg z).lt_iff_lt,
        (RealizeAbstractTables.strict Alg' z').lt_iff_lt]
  have hsep' : (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ≠
      (Alg').crit (RealizeQiSource.eval Cmp' z' w₂) ∨
      RealizeQiSource.eval Cmp' z' w₁ = RealizeQiSource.eval Cmp' z' w₂ ∨
      ∃ k : ℕ, (Alg').act (RealizeQiSource.eval Cmp' z' w₁) (γ' z' k) ≠
        (Alg').act (RealizeQiSource.eval Cmp' z' w₂) (γ' z' k) := by
    rcases hsep with hne | heq | ⟨k, hk⟩
    · exact Or.inl (mt hcrit_eq.mpr hne)
    · exact Or.inr (Or.inl (hpi.1.mp heq))
    · right; right
      refine ⟨k, fun heq' => hk ?_⟩
      have ha1 := RealizeQiUniversality.action (C := Cmp) H z L w₁ k
      have ha2 := RealizeQiUniversality.action (C := Cmp) H z L w₂ k
      have ha1' := RealizeQiUniversality.action (C := Cmp') H z' L' w₁ k
      have ha2' := RealizeQiUniversality.action (C := Cmp') H z' L' w₂ k
      rw [ha1, ha2]
      rw [ha1', ha2'] at heq'
      exact congrArg (γ z) ((RealizeAbstractTables.strict Alg' z').injective heq')
  have hsep_symm : (Alg).crit (RealizeQiSource.eval Cmp z w₂) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z w₁) ∨
      RealizeQiSource.eval Cmp z w₂ = RealizeQiSource.eval Cmp z w₁ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) := by
    rcases hsep with hne | heq | ⟨k, hk⟩
    · exact Or.inl hne.symm
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr ⟨k, hk.symm⟩)
  have hsep'_symm : (Alg').crit (RealizeQiSource.eval Cmp' z' w₂) ≠
      (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ∨
      RealizeQiSource.eval Cmp' z' w₂ = RealizeQiSource.eval Cmp' z' w₁ ∨
      ∃ k : ℕ, (Alg').act (RealizeQiSource.eval Cmp' z' w₂) (γ' z' k) ≠
        (Alg').act (RealizeQiSource.eval Cmp' z' w₁) (γ' z' k) := by
    rcases hsep' with hne | heq | ⟨k, hk⟩
    · exact Or.inl hne.symm
    · exact Or.inr (Or.inl heq.symm)
    · exact Or.inr (Or.inr ⟨k, hk.symm⟩)
  constructor
  · intro hall
    have hP := hall (coincPattern w₁ w₂)
    have hL := two_codes_coinc_iff_ordered z w₁ w₂ (coincPattern w₁ w₂)
      ⟨rfl, rfl⟩ ⟨Or.inl rfl, rfl, rfl⟩ ⟨Or.inr rfl, rfl, rfl⟩
    have hR := two_codes_coinc_iff_ordered z' w₁ w₂ (coincPattern w₁ w₂)
      ⟨rfl, rfl⟩ ⟨Or.inl rfl, rfl, rfl⟩ ⟨Or.inr rfl, rfl, rfl⟩
    have hside : ¬ (coincPattern w₁ w₂).lt 0 0 ∧ ¬ (coincPattern w₁ w₂).lt 1 1 ∧
        ¬ (coincPattern w₁ w₂).lt 1 0 ∧
        ¬ (coincPattern w₁ w₂).move w₁ 0 0 ∧ ¬ (coincPattern w₁ w₂).move w₁ 1 0 ∧
        ¬ (coincPattern w₁ w₂).move w₁ 1 1 ∧
        ¬ (coincPattern w₁ w₂).move w₂ 0 0 ∧ ¬ (coincPattern w₁ w₂).move w₂ 1 0 ∧
        ¬ (coincPattern w₁ w₂).move w₂ 1 1 := by
      simp [coincPattern]
    rw [hL, hR] at hP
    constructor
    · intro hx
      have hres := hP.mp ⟨hside.1, hside.2.1, hside.2.2.1, hside.2.2.2.1, hside.2.2.2.2.1,
        hside.2.2.2.2.2.1, hside.2.2.2.2.2.2.1, hside.2.2.2.2.2.2.2.1, hside.2.2.2.2.2.2.2.2, hx⟩
      exact hres.2.2.2.2.2.2.2.2.2
    · intro hx'
      have hres := hP.mpr ⟨hside.1, hside.2.1, hside.2.2.1, hside.2.2.2.1, hside.2.2.2.2.1,
        hside.2.2.2.2.2.1, hside.2.2.2.2.2.2.1, hside.2.2.2.2.2.2.2.1, hside.2.2.2.2.2.2.2.2, hx'⟩
      exact hres.2.2.2.2.2.2.2.2.2
  · intro hcoinc P
    have handle_ordered : ∀ Q : Pattern (Fin 2), Q.lt 0 1 →
        (Observes Cmp z ({w₁, w₂} : Set Code) Q ↔ Observes Cmp' z' ({w₁, w₂} : Set Code) Q) := by
      intro Q h01
      by_cases he1 : Q.move w₁ 0 1
      · by_cases he2 : Q.move w₂ 0 1
        · rw [two_codes_coinc_iff_ordered z w₁ w₂ Q h01 he1 he2,
              two_codes_coinc_iff_ordered z' w₁ w₂ Q h01 he1 he2]
          simp only [hcoinc]
        · rw [two_codes_one_edge_iff_ordered z w₁ w₂ Q h01 he1 he2 hsep,
              two_codes_one_edge_iff_ordered z' w₁ w₂ Q h01 he1 he2 hsep']
          simp only [hgg_lt w₁ w₂, hpi.2, ne_eq, hpi.1]
      · by_cases he2 : Q.move w₂ 0 1
        · have hpair : ({w₁, w₂} : Set Code) = ({w₂, w₁} : Set Code) := Set.pair_comm w₁ w₂
          rw [hpair,
              two_codes_one_edge_iff_ordered z w₂ w₁ Q h01 he2 he1 hsep_symm,
              two_codes_one_edge_iff_ordered z' w₂ w₁ Q h01 he2 he1 hsep'_symm]
          simp only [hgg_lt w₂ w₁, hpi'.2, ne_eq, hpi'.1]
        · by_cases hrev : ∃ w ∈ ({w₁, w₂} : Set Code), Q.move w 1 0
          · refine iff_of_false ?_ ?_
            · rintro ⟨x, hlt, hmv⟩
              obtain ⟨w, hw, h10⟩ := hrev
              have hx01 : x 0 < x 1 := (hlt 0 1).mpr h01
              have hle : x 1 ≤ (Alg).act (RealizeQiSource.eval Cmp z w) (x 1) :=
                ((Alg).act_strictMono _).le_apply
              rw [(hmv w hw 1 0).mpr h10] at hle
              exact hx01.not_ge hle
            · rintro ⟨x, hlt, hmv⟩
              obtain ⟨w, hw, h10⟩ := hrev
              have hx01 : x 0 < x 1 := (hlt 0 1).mpr h01
              have hle : x 1 ≤ (Alg').act (RealizeQiSource.eval Cmp' z' w) (x 1) :=
                ((Alg').act_strictMono _).le_apply
              rw [(hmv w hw 1 0).mpr h10] at hle
              exact hx01.not_ge hle
          · push Not at hrev
            apply two_invariant_of_no_edge z z' (Set.toFinite ({w₁, w₂} : Set Code)) Q
            · intro w hw
              rcases Set.mem_insert_iff.mp hw with rfl | hw'
              · exact he1
              · rw [Set.mem_singleton_iff.mp hw']; exact he2
            · exact hrev
    by_cases h01 : P.lt 0 1
    · exact handle_ordered P h01
    · by_cases h10 : P.lt 1 0
      · rw [← observes_swapPattern_iff z ({w₁, w₂} : Set Code) P,
            ← observes_swapPattern_iff z' ({w₁, w₂} : Set Code) P]
        exact handle_ordered (swapPattern P) (by simpa [swapPattern] using h10)
      · exact two_invariant_of_eq z z' ({w₁, w₂} : Set Code) P h01 h10

end TwoCodeCoinc


/-! ## Section 3: Unconditional Composition-Pair Invariance, Named Coincidences, and Left Cancellation -/

section CompositionCorollaries

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ'" => RealizeAbstractTables.gamma (universeAlgebra ho')

/-- **Unconditional All-`n` `Fin 2` Invariance for Right-Composition Pairs `{w₁, .comp w₁ u}`**:
    zero critical-point hypotheses (covers `crit w₁ < crit u`, `crit w₁ = crit u`, and
    `crit u < crit w₁`, including coincident transfer edges when `crit w₁ < crit u`). -/
theorem two_invariant_pair_comp_right (z : Self ho) (z' : Self ho') (w₁ u : Code)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, .comp w₁ u} : Set Code) P ↔
    Observes Cmp' z' ({w₁, .comp w₁ u} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  have hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.comp w₁ u)) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z (.comp w₁ u) ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp w₁ u)) (γ z k) := by
    right; right
    rcases comp_right_ne_at_crit (RealizeQiSource.eval Cmp z w₁)
        (RealizeQiSource.eval Cmp z u) with h1 | h2
    · rw [RealizeQiUniversality.critical H z L w₁] at h1
      exact ⟨_, by simpa [RealizeQiSource.eval] using h1⟩
    · rw [RealizeQiUniversality.critical H z L u] at h2
      exact ⟨_, by simpa [RealizeQiSource.eval] using h2⟩
  refine (two_invariant_pair_iff_coinc z z' w₁ (.comp w₁ u) hsep).mpr ?_ P
  have hL := coincident_comp_right_iff
    (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z u)
  have hR := coincident_comp_right_iff
    (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' u)
  change (∃ x, max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
      ((Alg).crit ((Cmp).comp (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z u))) ≤ x ∧
      (Alg).act (RealizeQiSource.eval Cmp z w₁) x =
      (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z u)) x) ↔
    (∃ x', max ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁))
      ((Alg').crit ((Cmp').comp (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' u))) ≤ x' ∧
      (Alg').act (RealizeQiSource.eval Cmp' z' w₁) x' =
      (Alg').act ((Cmp').comp (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' u)) x')
  rw [hL, hR]
  exact (RoadRecover.programs_invariant H z L z' L' w₁ u).2

/-- **Unconditional All-`n` `Fin 2` Invariance for Left-Composition Pairs `{w₁, .comp u w₁}`**:
    zero critical-point hypotheses (covers all relative positions of `crit w₁`, `w₁(crit w₁)`,
    and `crit u`, including coincident transfer edges when `w₁(crit w₁) < crit u`). -/
theorem two_invariant_pair_comp_left (z : Self ho) (z' : Self ho') (w₁ u : Code)
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, .comp u w₁} : Set Code) P ↔
    Observes Cmp' z' ({w₁, .comp u w₁} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  have hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.comp u w₁)) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z (.comp u w₁) ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp u w₁)) (γ z k) := by
    right; right
    rcases comp_left_ne_at_crit (RealizeQiSource.eval Cmp z w₁)
        (RealizeQiSource.eval Cmp z u) with h1 | h2
    · rw [RealizeQiUniversality.critical H z L w₁] at h1
      exact ⟨_, by simpa [RealizeQiSource.eval] using h1⟩
    · rw [RealizeQiUniversality.critical H z L u] at h2
      exact ⟨_, by simpa [RealizeQiSource.eval] using h2⟩
  refine (two_invariant_pair_iff_coinc z z' w₁ (.comp u w₁) hsep).mpr ?_ P
  have hL := coincident_comp_left_iff
    (RealizeQiSource.eval Cmp z w₁) (RealizeQiSource.eval Cmp z u)
  have hR := coincident_comp_left_iff
    (RealizeQiSource.eval Cmp' z' w₁) (RealizeQiSource.eval Cmp' z' u)
  change (∃ x, max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
      ((Alg).crit ((Cmp).comp (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z w₁))) ≤ x ∧
      (Alg).act (RealizeQiSource.eval Cmp z w₁) x =
      (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z u) (RealizeQiSource.eval Cmp z w₁)) x) ↔
    (∃ x', max ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁))
      ((Alg').crit ((Cmp').comp (RealizeQiSource.eval Cmp' z' u) (RealizeQiSource.eval Cmp' z' w₁))) ≤ x' ∧
      (Alg').act (RealizeQiSource.eval Cmp' z' w₁) x' =
      (Alg').act ((Cmp').comp (RealizeQiSource.eval Cmp' z' u) (RealizeQiSource.eval Cmp' z' w₁)) x')
  rw [hL, hR]
  have h1 : (Alg).act (RealizeQiSource.eval Cmp z w₁) ((Alg).crit (RealizeQiSource.eval Cmp z w₁)) =
      (Alg).crit (RealizeQiSource.eval Cmp z (.app w₁ w₁)) := by
    rw [RealizeQiSource.eval, (Alg).crit_app]
  have h1' : (Alg').act (RealizeQiSource.eval Cmp' z' w₁) ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁)) =
      (Alg').crit (RealizeQiSource.eval Cmp' z' (.app w₁ w₁)) := by
    rw [RealizeQiSource.eval, (Alg').crit_app]
  rw [h1, h1',
      RealizeQiUniversality.critical H z L (.app w₁ w₁),
      RealizeQiUniversality.critical H z L u,
      RealizeQiUniversality.critical H z' L' (.app w₁ w₁),
      RealizeQiUniversality.critical H z' L' u,
      (RealizeAbstractTables.strict Alg z).lt_iff_lt,
      (RealizeAbstractTables.strict Alg' z').lt_iff_lt]

/-- **Named-Coincidence `Fin 2` Invariance**: if `w₁, w₂ : Code` satisfy `hsep` and already
    agree at some critical-orbit point `γ z k ≥ max (crit w₁) (crit w₂)`, then full `Fin 2`
    pattern invariance holds unconditionally on `{w₁, w₂}`. -/
theorem two_invariant_of_named_coinc (z : Self ho) (z' : Self ho') (w₁ w₂ : Code)
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k))
    (k : ℕ)
    (hge : max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
               ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤ γ z k)
    (heq : (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) =
           (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k))
    (P : Pattern (Fin 2)) :
    Observes Cmp z ({w₁, w₂} : Set Code) P ↔
    Observes Cmp' z' ({w₁, w₂} : Set Code) P := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  have hge' : max ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁))
                  ((Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) ≤ γ' z' k := by
    rw [max_le_iff] at hge ⊢
    rcases hge with ⟨h1, h2⟩
    rw [RealizeQiUniversality.critical H z L w₁,
        (RealizeAbstractTables.strict Alg z).le_iff_le] at h1
    rw [RealizeQiUniversality.critical H z L w₂,
        (RealizeAbstractTables.strict Alg z).le_iff_le] at h2
    exact ⟨by rw [RealizeQiUniversality.critical H z' L' w₁,
                  (RealizeAbstractTables.strict Alg' z').le_iff_le]; exact h1,
           by rw [RealizeQiUniversality.critical H z' L' w₂,
                  (RealizeAbstractTables.strict Alg' z').le_iff_le]; exact h2⟩
  have heq' : (Alg').act (RealizeQiSource.eval Cmp' z' w₁) (γ' z' k) =
              (Alg').act (RealizeQiSource.eval Cmp' z' w₂) (γ' z' k) := by
    rw [RealizeQiUniversality.action (C := Cmp) H z L w₁ k,
        RealizeQiUniversality.action (C := Cmp) H z L w₂ k,
        (RealizeAbstractTables.strict Alg z).injective.eq_iff] at heq
    rw [RealizeQiUniversality.action (C := Cmp') H z' L' w₁ k,
        RealizeQiUniversality.action (C := Cmp') H z' L' w₂ k, heq]
  exact (two_invariant_pair_iff_coinc z z' w₁ w₂ hsep).mpr
    (iff_of_true ⟨γ z k, hge, heq⟩ ⟨γ' z' k, hge', heq'⟩) P

/-- **Exact Left-Composition Cancellation for `Fin 2` Invariance**:
    if `crit w₁ ≤ crit a` and `crit w₂ ≤ crit a` (on `z`, hence also on `z'`) and `{w₁, w₂}`
    satisfies `hsep`, then full `Fin 2` invariance on `{.comp a w₁, .comp a w₂}` holds
    **if and only if** full `Fin 2` invariance holds on `{w₁, w₂}`. -/
theorem two_invariant_comp_left_cancel_iff (z : Self ho) (z' : Self ho') (a w₁ w₂ : Code)
    (hle1 : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≤ (Alg).crit (RealizeQiSource.eval Cmp z a))
    (hle2 : (Alg).crit (RealizeQiSource.eval Cmp z w₂) ≤ (Alg).crit (RealizeQiSource.eval Cmp z a))
    (hsep : (Alg).crit (RealizeQiSource.eval Cmp z w₁) ≠ (Alg).crit (RealizeQiSource.eval Cmp z w₂) ∨
      RealizeQiSource.eval Cmp z w₁ = RealizeQiSource.eval Cmp z w₂ ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z w₁) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z w₂) (γ z k)) :
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({.comp a w₁, .comp a w₂} : Set Code) P ↔
      Observes Cmp' z' ({.comp a w₁, .comp a w₂} : Set Code) P) ↔
    (∀ P : Pattern (Fin 2),
      Observes Cmp z ({w₁, w₂} : Set Code) P ↔
      Observes Cmp' z' ({w₁, w₂} : Set Code) P) := by
  have H := levelled z
  have L := universeLaws ho
  have L' := universeLaws ho'
  have hle1' : (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) ≤
      (Alg').crit (RealizeQiSource.eval Cmp' z' a) := by
    rw [RealizeQiUniversality.critical H z L w₁, RealizeQiUniversality.critical H z L a,
        (RealizeAbstractTables.strict Alg z).le_iff_le] at hle1
    rw [RealizeQiUniversality.critical H z' L' w₁, RealizeQiUniversality.critical H z' L' a,
        (RealizeAbstractTables.strict Alg' z').le_iff_le]
    exact hle1
  have hle2' : (Alg').crit (RealizeQiSource.eval Cmp' z' w₂) ≤
      (Alg').crit (RealizeQiSource.eval Cmp' z' a) := by
    rw [RealizeQiUniversality.critical H z L w₂, RealizeQiUniversality.critical H z L a,
        (RealizeAbstractTables.strict Alg z).le_iff_le] at hle2
    rw [RealizeQiUniversality.critical H z' L' w₂, RealizeQiUniversality.critical H z' L' a,
        (RealizeAbstractTables.strict Alg' z').le_iff_le]
    exact hle2
  have hcrit1 : (Alg).crit (RealizeQiSource.eval Cmp z (.comp a w₁)) =
      (Alg).crit (RealizeQiSource.eval Cmp z w₁) := by
    rw [RealizeQiSource.eval, (Cmp).crit_comp, min_eq_right hle1]
  have hcrit2 : (Alg).crit (RealizeQiSource.eval Cmp z (.comp a w₂)) =
      (Alg).crit (RealizeQiSource.eval Cmp z w₂) := by
    rw [RealizeQiSource.eval, (Cmp).crit_comp, min_eq_right hle2]
  have hcrit1' : (Alg').crit (RealizeQiSource.eval Cmp' z' (.comp a w₁)) =
      (Alg').crit (RealizeQiSource.eval Cmp' z' w₁) := by
    rw [RealizeQiSource.eval, (Cmp').crit_comp, min_eq_right hle1']
  have hcrit2' : (Alg').crit (RealizeQiSource.eval Cmp' z' (.comp a w₂)) =
      (Alg').crit (RealizeQiSource.eval Cmp' z' w₂) := by
    rw [RealizeQiSource.eval, (Cmp').crit_comp, min_eq_right hle2']
  have hsep_comp : (Alg).crit (RealizeQiSource.eval Cmp z (.comp a w₁)) ≠
      (Alg).crit (RealizeQiSource.eval Cmp z (.comp a w₂)) ∨
      RealizeQiSource.eval Cmp z (.comp a w₁) = RealizeQiSource.eval Cmp z (.comp a w₂) ∨
      ∃ k : ℕ, (Alg).act (RealizeQiSource.eval Cmp z (.comp a w₁)) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp a w₂)) (γ z k) := by
    rcases hsep with hne | heq | ⟨k, hk⟩
    · exact Or.inl (by rw [hcrit1, hcrit2]; exact hne)
    · exact Or.inr (Or.inl (by simp [RealizeQiSource.eval, heq]))
    · right; right
      refine ⟨k, fun hact => hk ?_⟩
      simp only [RealizeQiSource.eval, (Cmp).act_comp] at hact
      exact ((Alg).act_strictMono (RealizeQiSource.eval Cmp z a)).injective hact
  rw [two_invariant_pair_iff_coinc z z' (.comp a w₁) (.comp a w₂) hsep_comp,
      two_invariant_pair_iff_coinc z z' w₁ w₂ hsep]
  have hcoinc_z :
      (∃ x : Set.Iio o,
        max ((Alg).crit (RealizeQiSource.eval Cmp z (.comp a w₁)))
            ((Alg).crit (RealizeQiSource.eval Cmp z (.comp a w₂))) ≤ x ∧
        (Alg).act (RealizeQiSource.eval Cmp z (.comp a w₁)) x =
          (Alg).act (RealizeQiSource.eval Cmp z (.comp a w₂)) x) ↔
      (∃ x : Set.Iio o,
        max ((Alg).crit (RealizeQiSource.eval Cmp z w₁))
            ((Alg).crit (RealizeQiSource.eval Cmp z w₂)) ≤ x ∧
        (Alg).act (RealizeQiSource.eval Cmp z w₁) x =
          (Alg).act (RealizeQiSource.eval Cmp z w₂) x) := by
    rw [hcrit1, hcrit2]
    refine exists_congr (fun x => and_congr_right (fun _ => ?_))
    simp only [RealizeQiSource.eval, (Cmp).act_comp]
    exact ((Alg).act_strictMono (RealizeQiSource.eval Cmp z a)).injective.eq_iff
  have hcoinc_z' :
      (∃ x' : Set.Iio o',
        max ((Alg').crit (RealizeQiSource.eval Cmp' z' (.comp a w₁)))
            ((Alg').crit (RealizeQiSource.eval Cmp' z' (.comp a w₂))) ≤ x' ∧
        (Alg').act (RealizeQiSource.eval Cmp' z' (.comp a w₁)) x' =
          (Alg').act (RealizeQiSource.eval Cmp' z' (.comp a w₂)) x') ↔
      (∃ x' : Set.Iio o',
        max ((Alg').crit (RealizeQiSource.eval Cmp' z' w₁))
            ((Alg').crit (RealizeQiSource.eval Cmp' z' w₂)) ≤ x' ∧
        (Alg').act (RealizeQiSource.eval Cmp' z' w₁) x' =
          (Alg').act (RealizeQiSource.eval Cmp' z' w₂) x') := by
    rw [hcrit1', hcrit2']
    refine exists_congr (fun x' => and_congr_right (fun _ => ?_))
    simp only [RealizeQiSource.eval, (Cmp').act_comp]
    exact ((Alg').act_strictMono (RealizeQiSource.eval Cmp' z' a)).injective.eq_iff
  rw [hcoinc_z, hcoinc_z']

end CompositionCorollaries

#print axioms coincident_comp_right_iff
#print axioms coincident_comp_left_iff
#print axioms two_invariant_pair_iff_coinc
#print axioms two_invariant_pair_comp_right
#print axioms two_invariant_pair_comp_left
#print axioms two_invariant_of_named_coinc
#print axioms two_invariant_comp_left_cancel_iff

end LogicUnity.CrossRepo.GeminiRecoverCompCoinc
