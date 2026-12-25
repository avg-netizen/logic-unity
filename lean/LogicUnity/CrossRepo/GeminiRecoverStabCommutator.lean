import LogicUnity.CrossRepo.GeminiRecoverSubThresholdDominance
import LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc
import LogicUnity.CrossRepo.GeminiRecoverAppPrefixCancel

/-!
# RECOVER: `κ`-Orbit Stabilization Index Separation for Same-Critical-Point Commutators
# and Unconditional All-`n` `Fin 2` Pattern Invariance

Advances Row 12 / Row 24 (`RECOVER`, `OPEN-TARGETS.md` §7, `BLOCKED-OPUS56.md`,
`ROW-12-RECOVER.md`, `N:integrate-gemini-10` §2) by resolving a broad general class of
**same-critical-point** composition commutators `{u ∘ v, v ∘ u}` (Open Item #1 of
`2026-12-25-1700-gemini-recover-commutator-sep.md`) with pure algebra (zero Laver tables,
zero `Leveled` hypotheses, zero stage bounds) across arbitrary limit ranks `o, o'` and
arbitrary strong movers `z : Self ho`, `z' : Self ho'`:

1. **Universal Orbit-Transition & `κ`-Stabilization Index Commutator Separation**:
   - `comm_ne_on_orbit_of_agree_and_disagree`: if `a` and `b` both agree at some point and
     disagree at some point of the `a`-orbit `k ↦ a^[k](x)`, then `a ∘ b` and `b ∘ a`
     disagree on that `a`-orbit.
   - `stabIndex E a g s`: the least `M : ℕ` such that `∀ k ≥ M, a(κ_k(g)) = κ_{k+s}(g)`.
   - `comp_comm_ne_at_kappa_of_stabIndex_ne`: in any `EmbeddingAlgebra` with `ComposeLaws`,
     if `a, b` stabilize on `kappa E g` with positive shifts `s₁, s₂` and
     `stabIndex E a g s₁ ≠ stabIndex E b g s₂`, then `a ∘ b` and `b ∘ a` disagree at
     `kappa E g (max N₁ N₂ - 1)`. In particular, commuting movers that stabilize on `kappa g`
     must share the same stabilization index (`stabIndex_eq_of_comp_comm`).
2. **Pure-Algebra `stabIndex` Laws (Zero Laver Tables)**:
   - `stabIndex_compPow_eq_zero`: `stabIndex (compPow g r) g (r + 1) = 0`.
   - `act_app_kappa_gt_of_crit_gt`: for any `h, g : Self ho` with `crit g < crit h`,
     `∃ k, (h · g)(κ_k(g)) > κ_{k+1}(g)`.
   - `stabIndex_leftPow_pos`: `1 ≤ stabIndex (leftPow g m) g 1` for every `m ≥ 1`.
   - `stabIndex_rightIter_eq`: `stabIndex (rightIter g m) g 1 = m` for every `m : ℕ`.
   - `stabIndex_rightIter_app_gen_bounds`: `m ≤ stabIndex ((rightIter g m) · g) g 1 ≤ m + 1`
     for every `m ≥ 1`.
3. **Unconditional All-`n` `Fin 2` Pattern Invariance**:
   - `two_invariant_comp_comm_of_stabIndex_ne` (plus left-composition `c ∘ ·` and
     left-application prefix `appPrefixList l` closures).
   - Zero-hypothesis same-critical-point families:
     * `two_invariant_comp_comm_compPow_leftPow`:
       `{compPow w r ∘ leftPow w m, leftPow w m ∘ compPow w r}` for all `w : Code`, `r, m : ℕ`
       (including all even `m ≥ 2`, where `crit (compPow w r) = crit w = crit (leftPow w m)`).
     * `two_invariant_comp_comm_compPow_app_right`:
       `{compPow w r ∘ (substCode w c · w), (substCode w c · w) ∘ compPow w r}` whenever
       `crit w < crit (substCode w c)`.
     * `two_invariant_comp_comm_rightIter_app_self`:
       `{(rightIter w m₁ · w) ∘ (rightIter w m₂ · w), (rightIter w m₂ · w) ∘ (rightIter w m₁ · w)}`
       for all `1 ≤ m₁`, `m₁ + 2 ≤ m₂` (same critical point `crit w`, same shift `codeShift w`).
-/

namespace LogicUnity.CrossRepo.GeminiRecoverStabCommutator

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open GeminiRecoverCompCoinc GeminiRecoverAppPrefixCancel
open GeminiRecoverSubThresholdDominance
open scoped Classical

universe u v

/-! ## Section 1. Universal Orbit-Transition and `κ`-Stabilization Index Laws -/

section AlgebraStabLaws

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}
variable (C : ComposeLaws E)

/-- If `a` and `b` agree at `x` and disagree at `a(x)`, then `a ∘ b` and `b ∘ a` disagree at `x`. -/
theorem comm_ne_of_agree_and_disagree_at_image (a b : E.A) (x : α)
    (heq : E.act a x = E.act b x)
    (hne : E.act a (E.act a x) ≠ E.act b (E.act a x)) :
    E.act (C.comp a b) x ≠ E.act (C.comp b a) x := by
  rw [C.act_comp, C.act_comp, ← heq]
  exact hne

/-- If `a` and `b` disagree at `x` and agree at `a(x)`, then `a ∘ b` and `b ∘ a` disagree at `x`. -/
theorem comm_ne_of_disagree_and_agree_at_image (a b : E.A) (x : α)
    (hne : E.act a x ≠ E.act b x)
    (heq : E.act a (E.act a x) = E.act b (E.act a x)) :
    E.act (C.comp a b) x ≠ E.act (C.comp b a) x := by
  rw [C.act_comp, C.act_comp, ← heq]
  exact fun h => hne ((E.act_strictMono a).injective h).symm

/-- **Universal Orbit-Transition Commutator Separation Law**:
    if `a` and `b` both agree at some point and disagree at some point along the `a`-orbit
    `k ↦ (E.act a)^[k] x`, then `a ∘ b` and `b ∘ a` disagree at some point of that orbit. -/
theorem comm_ne_on_orbit_of_agree_and_disagree (a b : E.A) (x : α)
    (hagree : ∃ p : ℕ, E.act a ((E.act a)^[p] x) = E.act b ((E.act a)^[p] x))
    (hdis : ∃ q : ℕ, E.act a ((E.act a)^[q] x) ≠ E.act b ((E.act a)^[q] x)) :
    ∃ k : ℕ, E.act (C.comp a b) ((E.act a)^[k] x) ≠ E.act (C.comp b a) ((E.act a)^[k] x) := by
  obtain ⟨p, hp⟩ := hagree
  obtain ⟨q, hq⟩ := hdis
  rcases lt_or_gt_of_ne (show p ≠ q from fun h => hq (h ▸ hp)) with hpq | hqp
  · have hex : ∃ d : ℕ, E.act a ((E.act a)^[p + d] x) ≠ E.act b ((E.act a)^[p + d] x) :=
      ⟨q - p, by rwa [Nat.add_sub_of_le hpq.le]⟩
    let d := Nat.find hex
    have hd : E.act a ((E.act a)^[p + d] x) ≠ E.act b ((E.act a)^[p + d] x) := Nat.find_spec hex
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0, Nat.add_zero] at hd
      exact hd hp
    have hprev : E.act a ((E.act a)^[p + (d - 1)] x) = E.act b ((E.act a)^[p + (d - 1)] x) :=
      not_ne_iff.mp (Nat.find_min hex (show d - 1 < d by omega))
    refine ⟨p + (d - 1), comm_ne_of_agree_and_disagree_at_image C a b _ hprev ?_⟩
    have hstep : E.act a ((E.act a)^[p + (d - 1)] x) = (E.act a)^[p + d] x := by
      rw [← Function.iterate_succ_apply' (E.act a)]
      congr 1
      omega
    rwa [hstep]
  · have hex : ∃ d : ℕ, E.act a ((E.act a)^[q + d] x) = E.act b ((E.act a)^[q + d] x) :=
      ⟨p - q, by rwa [Nat.add_sub_of_le hqp.le]⟩
    let d := Nat.find hex
    have hd : E.act a ((E.act a)^[q + d] x) = E.act b ((E.act a)^[q + d] x) := Nat.find_spec hex
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0, Nat.add_zero] at hd
      exact hq hd
    have hprev : E.act a ((E.act a)^[q + (d - 1)] x) ≠ E.act b ((E.act a)^[q + (d - 1)] x) :=
      Nat.find_min hex (show d - 1 < d by omega)
    refine ⟨q + (d - 1), comm_ne_of_disagree_and_agree_at_image C a b _ hprev ?_⟩
    have hstep : E.act a ((E.act a)^[q + (d - 1)] x) = (E.act a)^[q + d] x := by
      rw [← Function.iterate_succ_apply' (E.act a)]
      congr 1
      omega
    rwa [hstep]

/-- `a` eventually acts as a pure `+ s` shift on `kappa E g`. -/
def StabilizesOnKappa (E : EmbeddingAlgebra α) (a g : E.A) (s : ℕ) : Prop :=
  ∃ M : ℕ, ∀ k : ℕ, M ≤ k → E.act a (kappa E g k) = kappa E g (k + s)

/-- Exact `κ`-orbit stabilization index: the least `M : ℕ` from which `a` shifts `kappa E g`
    by `+ s`. -/
noncomputable def stabIndex (E : EmbeddingAlgebra α) (a g : E.A) (s : ℕ) : ℕ :=
  sInf {M : ℕ | ∀ k : ℕ, M ≤ k → E.act a (kappa E g k) = kappa E g (k + s)}

theorem stabIndex_spec {a g : E.A} {s : ℕ} (h : StabilizesOnKappa E a g s) :
    ∀ k : ℕ, stabIndex E a g s ≤ k → E.act a (kappa E g k) = kappa E g (k + s) :=
  Nat.sInf_mem (s := {M : ℕ | ∀ k : ℕ, M ≤ k → E.act a (kappa E g k) = kappa E g (k + s)}) h

theorem stabIndex_le {a g : E.A} {s M : ℕ}
    (hM : ∀ k : ℕ, M ≤ k → E.act a (kappa E g k) = kappa E g (k + s)) :
    stabIndex E a g s ≤ M :=
  Nat.sInf_le hM

theorem lt_stabIndex_of_ne {a g : E.A} {s k : ℕ} (h : StabilizesOnKappa E a g s)
    (hne : E.act a (kappa E g k) ≠ kappa E g (k + s)) :
    k < stabIndex E a g s := by
  by_contra hle
  exact hne (stabIndex_spec h k (not_lt.mp hle))

theorem act_kappa_pred_stabIndex_ne {a g : E.A} {s : ℕ} (h : StabilizesOnKappa E a g s)
    (hpos : 0 < stabIndex E a g s) :
    E.act a (kappa E g (stabIndex E a g s - 1)) ≠ kappa E g (stabIndex E a g s - 1 + s) := by
  intro heq
  have hle : stabIndex E a g s ≤ stabIndex E a g s - 1 := by
    apply stabIndex_le
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact heq
    · exact stabIndex_spec h k (by omega)
  omega

/-- Asymmetric helper: if `stabIndex a < stabIndex b`, then `a ∘ b` and `b ∘ a` disagree at
    `kappa E g (stabIndex b - 1)`. -/
theorem comp_comm_ne_at_kappa_of_stabIndex_lt {a b g : E.A} {s₁ s₂ : ℕ}
    (ha : StabilizesOnKappa E a g s₁) (hb : StabilizesOnKappa E b g s₂)
    (hs₁ : 1 ≤ s₁)
    (hlt : stabIndex E a g s₁ < stabIndex E b g s₂) :
    E.act (C.comp a b) (kappa E g (stabIndex E b g s₂ - 1)) ≠
      E.act (C.comp b a) (kappa E g (stabIndex E b g s₂ - 1)) := by
  let K := stabIndex E b g s₂ - 1
  have hb_pos : 0 < stabIndex E b g s₂ := by omega
  have hKa : stabIndex E a g s₁ ≤ K := by omega
  have haK : E.act a (kappa E g K) = kappa E g (K + s₁) := stabIndex_spec ha K hKa
  have hbKs₁ : E.act b (kappa E g (K + s₁)) = kappa E g (K + s₁ + s₂) :=
    stabIndex_spec hb (K + s₁) (by omega)
  have haKs₂ : E.act a (kappa E g (K + s₂)) = kappa E g (K + s₂ + s₁) :=
    stabIndex_spec ha (K + s₂) (by omega)
  have hbK_ne : E.act b (kappa E g K) ≠ kappa E g (K + s₂) :=
    act_kappa_pred_stabIndex_ne hb hb_pos
  rw [C.act_comp, C.act_comp, haK, hbKs₁]
  intro heq
  have hcomm_add : K + s₁ + s₂ = K + s₂ + s₁ := by omega
  rw [hcomm_add, ← haKs₂] at heq
  exact hbK_ne ((E.act_strictMono a).injective heq)

/-- **Master Theorem 1 (`κ`-Stabilization Index Commutator Separation Law)**:
    if `a, b` stabilize on `kappa E g` with positive shifts `s₁, s₂` and
    `stabIndex E a g s₁ ≠ stabIndex E b g s₂`, then `a ∘ b` and `b ∘ a` disagree at
    `kappa E g (max (stabIndex E a g s₁) (stabIndex E b g s₂) - 1)`. -/
theorem comp_comm_ne_at_kappa_of_stabIndex_ne {a b g : E.A} {s₁ s₂ : ℕ}
    (ha : StabilizesOnKappa E a g s₁) (hb : StabilizesOnKappa E b g s₂)
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hne : stabIndex E a g s₁ ≠ stabIndex E b g s₂) :
    let K := max (stabIndex E a g s₁) (stabIndex E b g s₂) - 1
    E.act (C.comp a b) (kappa E g K) ≠ E.act (C.comp b a) (kappa E g K) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa [max_eq_right hlt.le] using
      comp_comm_ne_at_kappa_of_stabIndex_lt C ha hb hs₁ hlt
  · simpa [max_eq_left hgt.le] using
      (comp_comm_ne_at_kappa_of_stabIndex_lt C hb ha hs₂ hgt).symm

/-- **Universal Non-Commutativity of Distinct-Stabilization-Index Elements**. -/
theorem comp_comm_ne_of_stabIndex_ne {a b g : E.A} {s₁ s₂ : ℕ}
    (ha : StabilizesOnKappa E a g s₁) (hb : StabilizesOnKappa E b g s₂)
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hne : stabIndex E a g s₁ ≠ stabIndex E b g s₂) :
    C.comp a b ≠ C.comp b a := by
  intro hcomm
  have h := comp_comm_ne_at_kappa_of_stabIndex_ne C ha hb hs₁ hs₂ hne
  exact h (congrArg (fun f => E.act f _) hcomm)

/-- **Commuting Elements Share Their `κ`-Stabilization Index**. -/
theorem stabIndex_eq_of_comp_comm {a b g : E.A} {s₁ s₂ : ℕ}
    (ha : StabilizesOnKappa E a g s₁) (hb : StabilizesOnKappa E b g s₂)
    (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    (hcomm : C.comp a b = C.comp b a) :
    stabIndex E a g s₁ = stabIndex E b g s₂ :=
  by_contra fun hne => comp_comm_ne_of_stabIndex_ne C ha hb hs₁ hs₂ hne hcomm

/-! ### Algebraic `stabIndex` Bounds for `Code` Words -/

theorem stabilizesOnKappa_eval (g : E.A) (c : Code) :
    StabilizesOnKappa E (RealizeQiSource.eval C g c) g (codeShift c) :=
  ⟨codeThreshold c, eval_kappa_eventually_algebra C g c⟩

theorem stabIndex_eval_le_codeThreshold (g : E.A) (c : Code) :
    stabIndex E (RealizeQiSource.eval C g c) g (codeShift c) ≤ codeThreshold c :=
  stabIndex_le (eval_kappa_eventually_algebra C g c)

theorem stabIndex_compPow_eq_zero (g : E.A) (r : ℕ) :
    stabIndex E (RealizeQiSource.eval C g (compPow .gen r)) g (r + 1) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply stabIndex_le
  intro k _
  have h := act_eval_compPow_kappa C g .gen r k
  simpa [RealizeQiSource.eval] using h

theorem act_rightIter_kappa_of_ge (g : E.A) :
    ∀ m k : ℕ, m ≤ k →
      E.act (RealizeQiSource.eval C g (rightIter .gen m)) (kappa E g k) = kappa E g (k + 1)
  | 0, k, _ => rfl
  | m + 1, k, hk => by
    have hk' : m ≤ k - 1 := by omega
    have hprev : E.act g (kappa E g (k - 1)) = kappa E g k := by
      change kappa E g ((k - 1) + 1) = kappa E g k
      congr 1; omega
    simp only [rightIter, RealizeQiSource.eval]
    rw [← hprev, E.act_app, act_rightIter_kappa_of_ge g m (k - 1) hk']
    have hadd : (k - 1) + 1 = k := by omega
    rw [hadd]
    rfl

theorem codeShift_rightIter_gen : ∀ m : ℕ, codeShift (rightIter .gen m) = 1
  | 0 => rfl
  | m + 1 => codeShift_rightIter_gen m

theorem codeThreshold_rightIter_gen : ∀ m : ℕ, codeThreshold (rightIter .gen m) = m
  | 0 => rfl
  | m + 1 => by
    simp only [rightIter, codeThreshold, codeShift, codeThreshold_rightIter_gen m]
    omega

theorem stabIndex_rightIter_eq (g : E.A) (m : ℕ) :
    stabIndex E (RealizeQiSource.eval C g (rightIter .gen m)) g 1 = m := by
  apply le_antisymm
  · exact stabIndex_le (act_rightIter_kappa_of_ge C g m)
  · cases m with
    | zero => exact Nat.zero_le _
    | succ n =>
      have hcrit : E.crit (RealizeQiSource.eval C g (rightIter .gen (n + 1))) =
          kappa E g (n + 1) := by
        simpa [RealizeQiSource.eval] using crit_eval_rightIter C g .gen (n + 1)
      have hlt : kappa E g n < E.crit (RealizeQiSource.eval C g (rightIter .gen (n + 1))) := by
        rw [hcrit]
        clear hcrit
        induction n with
        | zero => exact E.crit_lt g
        | succ j ih => exact (E.act_strictMono g) ih
      have hfix : E.act (RealizeQiSource.eval C g (rightIter .gen (n + 1))) (kappa E g n) =
          kappa E g n := E.crit_fix _ _ hlt
      have hne : E.act (RealizeQiSource.eval C g (rightIter .gen (n + 1))) (kappa E g n) ≠
          kappa E g (n + 1) := by
        rw [hfix, ← hcrit]
        exact hlt.ne
      have hstab : StabilizesOnKappa E (RealizeQiSource.eval C g (rightIter .gen (n + 1))) g 1 :=
        ⟨n + 1, act_rightIter_kappa_of_ge C g (n + 1)⟩
      exact lt_stabIndex_of_ne hstab hne

end AlgebraStabLaws

/-! ## Section 2. Pure-Algebra `stabIndex` Lower Bounds in `Self ho` (Zero Laver Tables) -/

section MoverStabLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

/-- **Pure-Algebra Right-Application `κ`-Bump**:
    whenever `crit g < crit h`, there exists `k : ℕ` with `κ_k(g) < crit h ≤ κ_{k+1}(g)`
    such that `(h · g)(κ_k(g)) = h(κ_{k+1}(g)) > κ_{k+1}(g)`. -/
theorem act_app_kappa_gt_of_crit_gt (h g : Self ho) (hlt : (Alg).crit g < (Alg).crit h) :
    ∃ k : ℕ, kappa Alg g k < (Alg).crit h ∧ (Alg).crit h ≤ kappa Alg g (k + 1) ∧
      kappa Alg g (k + 1) < (Alg).act ((Alg).app h g) (kappa Alg g k) := by
  obtain ⟨k, _, hk_lt, hk_ge⟩ := exists_kappa_lt_crit_le_act g h hlt
  have hfix : (Alg).act h (kappa Alg g k) = kappa Alg g k := (Alg).crit_fix h _ hk_lt
  have happ : (Alg).act ((Alg).app h g) (kappa Alg g k) = (Alg).act h (kappa Alg g (k + 1)) := by
    conv_lhs => rw [← hfix]
    exact (Alg).act_app h g (kappa Alg g k)
  refine ⟨k, hk_lt, hk_ge, ?_⟩
  rw [happ]
  exact act_gt_self_of_crit_le h hk_ge

/-- Any right-application `c · g` with `crit g < crit (eval g c)` has `stabIndex ≥ 1`. -/
theorem stabIndex_app_right_pos_of_crit_gt (g : Self ho) (c : Code)
    (hlt : (Alg).crit g < (Alg).crit (RealizeQiSource.eval Cmp g c)) :
    1 ≤ stabIndex Alg (RealizeQiSource.eval Cmp g (.app c .gen)) g 1 := by
  obtain ⟨k, _, _, hgt⟩ := act_app_kappa_gt_of_crit_gt (RealizeQiSource.eval Cmp g c) g hlt
  have hstab : StabilizesOnKappa Alg (RealizeQiSource.eval Cmp g (.app c .gen)) g 1 := by
    simpa [codeShift] using stabilizesOnKappa_eval Cmp g (.app c .gen)
  have hlt_idx : k < stabIndex Alg (RealizeQiSource.eval Cmp g (.app c .gen)) g 1 :=
    lt_stabIndex_of_ne hstab hgt.ne'
  omega

/-- **Pure-Algebra `stabIndex` Positivity for Every Left Power `leftPow g m` (`m ≥ 1`)**:
    for every `m ≥ 1` and every strong mover `g : Self ho`, `leftPow g m` does not fix the
    entire `+1` `κ`-orbit of `g` (`1 ≤ stabIndex (leftPow g m) g 1`), using zero Laver tables. -/
theorem stabIndex_leftPow_pos (g : Self ho) {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ stabIndex Alg (RealizeQiSource.eval Cmp g (leftPow .gen m)) g 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hstab : StabilizesOnKappa Alg (RealizeQiSource.eval Cmp g (leftPow .gen (n + 1))) g 1 := by
    simpa [codeShift_leftPow, codeShift] using stabilizesOnKappa_eval Cmp g (leftPow .gen (n + 1))
  let h := RealizeQiSource.eval Cmp g (leftPow .gen n)
  rcases le_or_gt ((Alg).crit h) ((Alg).crit g) with hle | hgt
  · have hcrit_gt : (Alg).crit g < (Alg).crit ((Alg).app h g) := by
      rw [(Alg).crit_app]
      exact act_gt_self_of_crit_le h hle
    have hfix : (Alg).act ((Alg).app h g) (kappa Alg g 0) = kappa Alg g 0 :=
      (Alg).crit_fix ((Alg).app h g) (kappa Alg g 0) hcrit_gt
    have hne : (Alg).act (RealizeQiSource.eval Cmp g (leftPow .gen (n + 1))) (kappa Alg g 0) ≠
        kappa Alg g (0 + 1) := by
      change (Alg).act ((Alg).app h g) (kappa Alg g 0) ≠ (Alg).act g (kappa Alg g 0)
      rw [hfix]
      exact ((Alg).crit_lt g).ne
    exact lt_stabIndex_of_ne hstab hne
  · exact stabIndex_app_right_pos_of_crit_gt g (leftPow .gen n) hgt

/-- Exact `stabIndex` bounds for `(rightIter g m) · g` (`m ≥ 1`):
    `m ≤ stabIndex ((rightIter g m) · g) g 1 ≤ m + 1`. -/
theorem stabIndex_rightIter_app_gen_bounds (g : Self ho) {m : ℕ} (hm : 1 ≤ m) :
    m ≤ stabIndex Alg (RealizeQiSource.eval Cmp g (.app (rightIter .gen m) .gen)) g 1 ∧
    stabIndex Alg (RealizeQiSource.eval Cmp g (.app (rightIter .gen m) .gen)) g 1 ≤ m + 1 := by
  have hstab : StabilizesOnKappa Alg
      (RealizeQiSource.eval Cmp g (.app (rightIter .gen m) .gen)) g 1 := by
    simpa [codeShift] using stabilizesOnKappa_eval Cmp g (.app (rightIter .gen m) .gen)
  constructor
  · have hcrit : (Alg).crit (RealizeQiSource.eval Cmp g (rightIter .gen m)) = kappa Alg g m := by
      simpa [RealizeQiSource.eval] using crit_eval_rightIter Cmp g .gen m
    have hlt : kappa Alg g (m - 1) < (Alg).crit (RealizeQiSource.eval Cmp g (rightIter .gen m)) := by
      rw [hcrit]
      exact kappa_strictMono g (by omega)
    have hfix : (Alg).act (RealizeQiSource.eval Cmp g (rightIter .gen m)) (kappa Alg g (m - 1)) =
        kappa Alg g (m - 1) := (Alg).crit_fix _ _ hlt
    have hstep : (Alg).act g (kappa Alg g (m - 1)) = kappa Alg g m := by
      change kappa Alg g ((m - 1) + 1) = kappa Alg g m
      congr 1; omega
    have happ : (Alg).act (RealizeQiSource.eval Cmp g (.app (rightIter .gen m) .gen))
        (kappa Alg g (m - 1)) = kappa Alg g (m + 1) := by
      change (Alg).act ((Alg).app (RealizeQiSource.eval Cmp g (rightIter .gen m)) g)
        (kappa Alg g (m - 1)) = kappa Alg g (m + 1)
      conv_lhs => rw [← hfix]
      rw [(Alg).act_app, hstep]
      exact act_rightIter_kappa_of_ge Cmp g m m le_rfl
    have hne : (Alg).act (RealizeQiSource.eval Cmp g (.app (rightIter .gen m) .gen))
        (kappa Alg g (m - 1)) ≠ kappa Alg g (m - 1 + 1) := by
      rw [happ]
      exact (kappa_strictMono g (by omega)).ne'
    have hidx := lt_stabIndex_of_ne hstab hne
    omega
  · have hle := stabIndex_eval_le_codeThreshold Cmp g (.app (rightIter .gen m) .gen)
    simpa [codeThreshold, codeShift, codeThreshold_rightIter_gen, codeShift_rightIter_gen] using hle

/-- Helper: `codeShift` in `GeminiRecoverSubThresholdDominance` agrees with
    `GeminiRecoverKappaShiftCoinc.codeShift`. -/
private theorem codeShift_eq_ksc :
    ∀ c : Code, codeShift c = GeminiRecoverKappaShiftCoinc.codeShift c
  | .gen => rfl
  | .app _ b => codeShift_eq_ksc b
  | .comp a b => by
    simp only [codeShift, GeminiRecoverKappaShiftCoinc.codeShift,
      codeShift_eq_ksc a, codeShift_eq_ksc b]

/-- **Named `γ`-Separation for Composition Commutators with Distinct `stabIndex`**:
    for any `z : Self ho` and `w, u, v : Code`, if `eval (eval z w) u` and `eval (eval z w) v`
    have distinct `κ`-stabilization indices over `eval z w`, then
    `(substCode w u) ∘ (substCode w v)` and `(substCode w v) ∘ (substCode w u)` disagree at
    a named critical point `γ z k`. -/
theorem pairSep_comp_comm_of_stabIndex_ne (z : Self ho) (w u v : Code)
    (hne : stabIndex Alg (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) u)
        (RealizeQiSource.eval Cmp z w) (codeShift u) ≠
      stabIndex Alg (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) v)
        (RealizeQiSource.eval Cmp z w) (codeShift v)) :
    ∃ k : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z (.comp (substCode w u) (substCode w v))) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z (.comp (substCode w v) (substCode w u))) (γ z k) := by
  let g := RealizeQiSource.eval Cmp z w
  have ha := stabilizesOnKappa_eval Cmp g u
  have hb := stabilizesOnKappa_eval Cmp g v
  have hact := comp_comm_ne_at_kappa_of_stabIndex_ne Cmp ha hb
    (codeShift_pos u) (codeShift_pos v) hne
  let K := max (stabIndex Alg (RealizeQiSource.eval Cmp g u) g (codeShift u))
               (stabIndex Alg (RealizeQiSource.eval Cmp g v) g (codeShift v)) - 1
  have H := levelled z
  have L := universeLaws ho
  have hcrit_K : (Alg).crit (RealizeQiSource.eval Cmp z (rightIter w K)) = kappa Alg g K :=
    crit_eval_rightIter Cmp z w K
  have hgamma := RealizeQiUniversality.critical H z L (rightIter w K)
  refine ⟨RealizeQiComparison.index H (rightIter w K), ?_⟩
  rw [← hgamma, hcrit_K]
  change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z (substCode w u))
      (RealizeQiSource.eval Cmp z (substCode w v))) (kappa Alg g K) ≠
    (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z (substCode w v))
      (RealizeQiSource.eval Cmp z (substCode w u))) (kappa Alg g K)
  rw [eval_substCode Cmp z w u, eval_substCode Cmp z w v]
  exact hact

/-- Left-composition by any `c : Code` preserves named `γ`-separation. -/
theorem pairSep_left_ctx_comp_comm_of_stabIndex_ne (z : Self ho) (c w u v : Code)
    (hne : stabIndex Alg (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) u)
        (RealizeQiSource.eval Cmp z w) (codeShift u) ≠
      stabIndex Alg (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) v)
        (RealizeQiSource.eval Cmp z w) (codeShift v)) :
    ∃ k : ℕ,
      (Alg).act (RealizeQiSource.eval Cmp z
          (.comp c (.comp (substCode w u) (substCode w v)))) (γ z k) ≠
        (Alg).act (RealizeQiSource.eval Cmp z
          (.comp c (.comp (substCode w v) (substCode w u)))) (γ z k) := by
  obtain ⟨k, hk⟩ := pairSep_comp_comm_of_stabIndex_ne z w u v hne
  refine ⟨k, fun heq => hk ?_⟩
  change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z c)
      (RealizeQiSource.eval Cmp z (.comp (substCode w u) (substCode w v)))) (γ z k) =
    (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z c)
      (RealizeQiSource.eval Cmp z (.comp (substCode w v) (substCode w u)))) (γ z k) at heq
  rw [(Cmp).act_comp, (Cmp).act_comp] at heq
  exact ((Alg).act_strictMono (RealizeQiSource.eval Cmp z c)).injective heq

end MoverStabLaws

/-! ## Section 3. Unconditional All-`n` `Fin 2` Pattern Invariance Theorems -/

section Fin2Invariance

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)

/-- **Main Theorem 2 (All-`n` `Fin 2` Invariance for Distinct-`stabIndex` Commutators)**:
    whenever `eval (eval z w) u` and `eval (eval z w) v` have distinct `κ`-stabilization
    indices over `eval z w`, the commutator pair `{substCode w u ∘ substCode w v,
    substCode w v ∘ substCode w u}` is unconditionally `Fin 2`-invariant across all limit
    ranks and strong movers (even when `crit u = crit v`). -/
theorem two_invariant_comp_comm_of_stabIndex_ne (z : Self ho) (z' : Self ho')
    (w u v : Code)
    (hne : stabIndex Alg (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) u)
        (RealizeQiSource.eval Cmp z w) (codeShift u) ≠
      stabIndex Alg (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) v)
        (RealizeQiSource.eval Cmp z w) (codeShift v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z
      ({.comp (substCode w u) (substCode w v), .comp (substCode w v) (substCode w u)} : Set Code) P ↔
    Observes Cmp' z'
      ({.comp (substCode w u) (substCode w v), .comp (substCode w v) (substCode w u)} : Set Code) P := by
  have hshift : GeminiRecoverKappaShiftCoinc.codeShift (.comp (substCode w u) (substCode w v)) =
      GeminiRecoverKappaShiftCoinc.codeShift (.comp (substCode w v) (substCode w u)) := by
    simp only [GeminiRecoverKappaShiftCoinc.codeShift]
    omega
  exact GeminiRecoverKappaShiftCoinc.two_invariant_of_codeShift_eq z z' hshift
    (Or.inr (Or.inr (pairSep_comp_comm_of_stabIndex_ne z w u v hne))) P

/-- **Left-Composition Context Closure**: `{c ∘ (u ∘ v), c ∘ (v ∘ u)}` under `stabIndex ≠ stabIndex`. -/
theorem two_invariant_left_ctx_comp_comm_of_stabIndex_ne (z : Self ho) (z' : Self ho')
    (c w u v : Code)
    (hne : stabIndex Alg (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) u)
        (RealizeQiSource.eval Cmp z w) (codeShift u) ≠
      stabIndex Alg (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) v)
        (RealizeQiSource.eval Cmp z w) (codeShift v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z
      ({.comp c (.comp (substCode w u) (substCode w v)),
        .comp c (.comp (substCode w v) (substCode w u))} : Set Code) P ↔
    Observes Cmp' z'
      ({.comp c (.comp (substCode w u) (substCode w v)),
        .comp c (.comp (substCode w v) (substCode w u))} : Set Code) P := by
  have hshift : GeminiRecoverKappaShiftCoinc.codeShift
      (.comp c (.comp (substCode w u) (substCode w v))) =
      GeminiRecoverKappaShiftCoinc.codeShift
      (.comp c (.comp (substCode w v) (substCode w u))) := by
    simp only [GeminiRecoverKappaShiftCoinc.codeShift]
    omega
  exact GeminiRecoverKappaShiftCoinc.two_invariant_of_codeShift_eq z z' hshift
    (Or.inr (Or.inr (pairSep_left_ctx_comp_comm_of_stabIndex_ne z c w u v hne))) P

/-- **Left-Application Prefix-List Closure** via `GeminiRecoverAppPrefixCancel`. -/
theorem two_invariant_appPrefix_comp_comm_of_stabIndex_ne (z : Self ho) (z' : Self ho')
    (l : List Code) (w u v : Code)
    (hne : stabIndex Alg (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) u)
        (RealizeQiSource.eval Cmp z w) (codeShift u) ≠
      stabIndex Alg (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) v)
        (RealizeQiSource.eval Cmp z w) (codeShift v))
    (P : Pattern (Fin 2)) :
    Observes Cmp z
      (appPrefixList l ''
        ({.comp (substCode w u) (substCode w v),
          .comp (substCode w v) (substCode w u)} : Set Code)) P ↔
    Observes Cmp' z'
      (appPrefixList l ''
        ({.comp (substCode w u) (substCode w v),
          .comp (substCode w v) (substCode w u)} : Set Code)) P := by
  exact (recover_image_appPrefixList_iff z z' l
    (Set.toFinite ({.comp (substCode w u) (substCode w v),
      .comp (substCode w v) (substCode w u)} : Set Code))).mpr
    (two_invariant_comp_comm_of_stabIndex_ne z z' w u v hne) P

/-- **Main Theorem 3 (Zero-Hypothesis Same-Critical-Point Family: `compPow` vs. `leftPow`)**:
    for **all** `w : Code`, **all** `r, m : ℕ`, and **all** strong movers `z, z'`,
    `{compPow w r ∘ leftPow w m, leftPow w m ∘ compPow w r}` is unconditionally `Fin 2`-invariant.
    For every even `m ≥ 2`, both factors share the exact same critical point `crit w`. -/
theorem two_invariant_comp_comm_compPow_leftPow (z : Self ho) (z' : Self ho')
    (w : Code) (r m : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z
      ({.comp (compPow w r) (leftPow w m), .comp (leftPow w m) (compPow w r)} : Set Code) P ↔
    Observes Cmp' z'
      ({.comp (compPow w r) (leftPow w m), .comp (leftPow w m) (compPow w r)} : Set Code) P := by
  cases m with
  | zero =>
    have hshift : GeminiRecoverKappaShiftCoinc.codeShift (.comp (compPow w r) (leftPow w 0)) =
        GeminiRecoverKappaShiftCoinc.codeShift (.comp (leftPow w 0) (compPow w r)) := by
      simp only [GeminiRecoverKappaShiftCoinc.codeShift]
      omega
    have heq : RealizeQiSource.eval Cmp z (.comp (compPow w r) (leftPow w 0)) =
        RealizeQiSource.eval Cmp z (.comp (leftPow w 0) (compPow w r)) := by
      change (Cmp).comp (RealizeQiSource.eval Cmp z (compPow w r)) (RealizeQiSource.eval Cmp z w) =
        (Cmp).comp (RealizeQiSource.eval Cmp z w) (RealizeQiSource.eval Cmp z (compPow w r))
      clear hshift
      induction r with
      | zero => rfl
      | succ k ih =>
        simp only [compPow, RealizeQiSource.eval]
        rw [(universeLaws ho).assoc, ih]
    exact GeminiRecoverKappaShiftCoinc.two_invariant_of_codeShift_eq z z' hshift
      (Or.inr (Or.inl heq)) P
  | succ n =>
    have hsub_cp : substCode w (compPow .gen r) = compPow w r := by
      rw [substCode_compPow]; rfl
    have hsub_lp : substCode w (leftPow .gen (n + 1)) = leftPow w (n + 1) :=
      substCode_leftPow w (n + 1)
    rw [← hsub_cp, ← hsub_lp]
    apply two_invariant_comp_comm_of_stabIndex_ne z z' w (compPow .gen r) (leftPow .gen (n + 1))
    have h0 : stabIndex Alg
        (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) (compPow .gen r))
        (RealizeQiSource.eval Cmp z w) (codeShift (compPow .gen r)) = 0 := by
      simpa [codeShift_compPow, codeShift] using
        stabIndex_compPow_eq_zero Cmp (RealizeQiSource.eval Cmp z w) r
    have h1 : 1 ≤ stabIndex Alg
        (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) (leftPow .gen (n + 1)))
        (RealizeQiSource.eval Cmp z w) (codeShift (leftPow .gen (n + 1))) := by
      simpa [codeShift_leftPow, codeShift] using
        stabIndex_leftPow_pos (RealizeQiSource.eval Cmp z w) (Nat.succ_pos n)
    omega

/-- **Main Theorem 4 (Same-Critical-Point Family: `compPow w r` vs. `substCode w c · w`)**:
    for all `w, c : Code` and `r : ℕ`, whenever `crit (eval z w) < crit (eval z (substCode w c))`,
    `{compPow w r ∘ (substCode w c · w), (substCode w c · w) ∘ compPow w r}` is unconditionally
    `Fin 2`-invariant (both factors have critical point `crit w`). -/
theorem two_invariant_comp_comm_compPow_app_right (z : Self ho) (z' : Self ho')
    (w c : Code) (r : ℕ)
    (hlt : (Alg).crit (RealizeQiSource.eval Cmp z w) <
      (Alg).crit (RealizeQiSource.eval Cmp z (substCode w c)))
    (P : Pattern (Fin 2)) :
    Observes Cmp z
      ({.comp (compPow w r) (.app (substCode w c) w),
        .comp (.app (substCode w c) w) (compPow w r)} : Set Code) P ↔
    Observes Cmp' z'
      ({.comp (compPow w r) (.app (substCode w c) w),
        .comp (.app (substCode w c) w) (compPow w r)} : Set Code) P := by
  have hsub_cp : substCode w (compPow .gen r) = compPow w r := by
    rw [substCode_compPow]; rfl
  have hsub_app : substCode w (.app c .gen) = .app (substCode w c) w := rfl
  rw [← hsub_cp, ← hsub_app]
  apply two_invariant_comp_comm_of_stabIndex_ne z z' w (compPow .gen r) (.app c .gen)
  have h0 : stabIndex Alg
      (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) (compPow .gen r))
      (RealizeQiSource.eval Cmp z w) (codeShift (compPow .gen r)) = 0 := by
    simpa [codeShift_compPow, codeShift] using
      stabIndex_compPow_eq_zero Cmp (RealizeQiSource.eval Cmp z w) r
  have hlt' : (Alg).crit (RealizeQiSource.eval Cmp z w) <
      (Alg).crit (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) c) := by
    rwa [← eval_substCode Cmp z w c]
  have h1 : 1 ≤ stabIndex Alg
      (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) (.app c .gen))
      (RealizeQiSource.eval Cmp z w) (codeShift (.app c .gen)) := by
    simpa [codeShift] using stabIndex_app_right_pos_of_crit_gt (RealizeQiSource.eval Cmp z w) c hlt'
  omega

/-- **Main Theorem 5 (Zero-Hypothesis Same-Critical-Point, Equal-Shift Family)**:
    for all `w : Code` and `m₁, m₂ : ℕ` with `1 ≤ m₁` and `m₁ + 2 ≤ m₂`,
    `(rightIter w m₁) · w` and `(rightIter w m₂) · w` share both the same critical point
    `crit w` and the same shift `codeShift w`, yet their commutator pair is unconditionally
    `Fin 2`-invariant across all limit ranks and strong movers. -/
theorem two_invariant_comp_comm_rightIter_app_self (z : Self ho) (z' : Self ho')
    (w : Code) {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hgap : m₁ + 2 ≤ m₂)
    (P : Pattern (Fin 2)) :
    Observes Cmp z
      ({.comp (.app (rightIter w m₁) w) (.app (rightIter w m₂) w),
        .comp (.app (rightIter w m₂) w) (.app (rightIter w m₁) w)} : Set Code) P ↔
    Observes Cmp' z'
      ({.comp (.app (rightIter w m₁) w) (.app (rightIter w m₂) w),
        .comp (.app (rightIter w m₂) w) (.app (rightIter w m₁) w)} : Set Code) P := by
  have hsub_ri : ∀ m : ℕ, substCode w (rightIter .gen m) = rightIter w m := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => simp only [rightIter, substCode, ih]
  have hsub₁ : substCode w (.app (rightIter .gen m₁) .gen) = .app (rightIter w m₁) w := by
    simp only [substCode, hsub_ri]
  have hsub₂ : substCode w (.app (rightIter .gen m₂) .gen) = .app (rightIter w m₂) w := by
    simp only [substCode, hsub_ri]
  rw [← hsub₁, ← hsub₂]
  apply two_invariant_comp_comm_of_stabIndex_ne z z' w
    (.app (rightIter .gen m₁) .gen) (.app (rightIter .gen m₂) .gen)
  have hb₁ := stabIndex_rightIter_app_gen_bounds (RealizeQiSource.eval Cmp z w) hm₁
  have hb₂ := stabIndex_rightIter_app_gen_bounds (RealizeQiSource.eval Cmp z w) (by omega : 1 ≤ m₂)
  simp only [codeShift]
  omega

/-- Left-context (`c ∘ ·`) closure for `two_invariant_comp_comm_compPow_leftPow`. -/
theorem two_invariant_left_ctx_comp_comm_compPow_leftPow (z : Self ho) (z' : Self ho')
    (c w : Code) (r m : ℕ) (P : Pattern (Fin 2)) :
    Observes Cmp z
      ({.comp c (.comp (compPow w r) (leftPow w m)),
        .comp c (.comp (leftPow w m) (compPow w r))} : Set Code) P ↔
    Observes Cmp' z'
      ({.comp c (.comp (compPow w r) (leftPow w m)),
        .comp c (.comp (leftPow w m) (compPow w r))} : Set Code) P := by
  cases m with
  | zero =>
    have hshift : GeminiRecoverKappaShiftCoinc.codeShift
        (.comp c (.comp (compPow w r) (leftPow w 0))) =
        GeminiRecoverKappaShiftCoinc.codeShift
        (.comp c (.comp (leftPow w 0) (compPow w r))) := by
      simp only [GeminiRecoverKappaShiftCoinc.codeShift]
      omega
    have heq : RealizeQiSource.eval Cmp z (.comp c (.comp (compPow w r) (leftPow w 0))) =
        RealizeQiSource.eval Cmp z (.comp c (.comp (leftPow w 0) (compPow w r))) := by
      have hcomm : RealizeQiSource.eval Cmp z (.comp (compPow w r) (leftPow w 0)) =
          RealizeQiSource.eval Cmp z (.comp (leftPow w 0) (compPow w r)) := by
        change (Cmp).comp (RealizeQiSource.eval Cmp z (compPow w r)) (RealizeQiSource.eval Cmp z w) =
          (Cmp).comp (RealizeQiSource.eval Cmp z w) (RealizeQiSource.eval Cmp z (compPow w r))
        clear hshift
        induction r with
        | zero => rfl
        | succ k ih =>
          simp only [compPow, RealizeQiSource.eval]
          rw [(universeLaws ho).assoc, ih]
      exact congrArg ((Cmp).comp (RealizeQiSource.eval Cmp z c)) hcomm
    exact GeminiRecoverKappaShiftCoinc.two_invariant_of_codeShift_eq z z' hshift
      (Or.inr (Or.inl heq)) P
  | succ n =>
    have hsub_cp : substCode w (compPow .gen r) = compPow w r := by
      rw [substCode_compPow]; rfl
    have hsub_lp : substCode w (leftPow .gen (n + 1)) = leftPow w (n + 1) :=
      substCode_leftPow w (n + 1)
    rw [← hsub_cp, ← hsub_lp]
    apply two_invariant_left_ctx_comp_comm_of_stabIndex_ne z z' c w
      (compPow .gen r) (leftPow .gen (n + 1))
    have h0 : stabIndex Alg
        (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) (compPow .gen r))
        (RealizeQiSource.eval Cmp z w) (codeShift (compPow .gen r)) = 0 := by
      simpa [codeShift_compPow, codeShift] using
        stabIndex_compPow_eq_zero Cmp (RealizeQiSource.eval Cmp z w) r
    have h1 : 1 ≤ stabIndex Alg
        (RealizeQiSource.eval Cmp (RealizeQiSource.eval Cmp z w) (leftPow .gen (n + 1)))
        (RealizeQiSource.eval Cmp z w) (codeShift (leftPow .gen (n + 1))) := by
      simpa [codeShift_leftPow, codeShift] using
        stabIndex_leftPow_pos (RealizeQiSource.eval Cmp z w) (Nat.succ_pos n)
    omega

end Fin2Invariance

#print axioms comm_ne_of_agree_and_disagree_at_image
#print axioms comm_ne_of_disagree_and_agree_at_image
#print axioms comm_ne_on_orbit_of_agree_and_disagree
#print axioms comp_comm_ne_at_kappa_of_stabIndex_ne
#print axioms comp_comm_ne_of_stabIndex_ne
#print axioms stabIndex_eq_of_comp_comm
#print axioms stabIndex_compPow_eq_zero
#print axioms stabIndex_rightIter_eq
#print axioms act_app_kappa_gt_of_crit_gt
#print axioms stabIndex_app_right_pos_of_crit_gt
#print axioms stabIndex_leftPow_pos
#print axioms stabIndex_rightIter_app_gen_bounds
#print axioms pairSep_comp_comm_of_stabIndex_ne
#print axioms pairSep_left_ctx_comp_comm_of_stabIndex_ne
#print axioms two_invariant_comp_comm_of_stabIndex_ne
#print axioms two_invariant_left_ctx_comp_comm_of_stabIndex_ne
#print axioms two_invariant_appPrefix_comp_comm_of_stabIndex_ne
#print axioms two_invariant_comp_comm_compPow_leftPow
#print axioms two_invariant_comp_comm_compPow_app_right
#print axioms two_invariant_comp_comm_rightIter_app_self
#print axioms two_invariant_left_ctx_comp_comm_compPow_leftPow

end LogicUnity.CrossRepo.GeminiRecoverStabCommutator
