import LogicUnity.CrossRepo.DotDoubleTreeLiveParentFixture
import LogicUnity.CrossRepo.DoubleTreeLiveParentWqo
import R1Calculator

/-!
# DOUBLETREE: Synchronized Live-Parent Covers Restricted to Actual `Logged` Runs

Advances `ROADMAP.md` Queue target `DOUBLETREE` (components 5, 8, 10) — the remaining open
branch after `ReqTermCover` rank monotonicity was refuted.

## Main results (all Lean-checked, zero `sorry`, zero `native_decide`, standard axioms only)

1. **Exact run invariants of `Logged` histories & exclusion of the `A-R1533` antichain:**
   - `logged_steps_anchor`: every `CopyStep` in a `Logged a m P₀ h R` history shares the
     exact same anchor `a`.
   - `logged_hist_eq`: for `2 ≤ P₀.length`, `1 ≤ a ≤ P₀.length`, and `w = P₀.length + 1 - a`,
     `h = loggedHist a w hw m` (the canonical doubling copy history of width `w` and depth `m`)
     and `R.length + 1 = a + 2 ^ m * w`.
   - `logged_ne_antiHist`: no member `antiHist n` of the `A-R1533` (`DoubleTreeLiveParentWqo`)
     antichain is realized by any `Logged` run (since `antiHist n` uses distinct anchors `2` and `3`).

2. **Binomial-tree geometry & canonical DFS-sublist embedding of `loggedHist`:**
   - `histParent_loggedHist_iff`: exact parent formula for `loggedHist a w hw m`; pins `≤ a`
     are isolated singleton roots, and pins `a + 1 .. a + w` root `w` isomorphic binomial trees `B_m`.
   - `loggedHist_coord_copyAnc_iff`: `CopyAnc` on `loggedHist a w hw m` is uniform in `(a, w, r)`
     and governed by the standard binomial-tree ancestry `BinAnc`.
   - `loggedHist_dfs_sublist`: for `m₁ ≤ m₂` and any strictly increasing `φ : {1..w₁} → {1..w₂}`,
     the canonical raw-pin map `a₁ + r + t * w₁ ↦ a₂ + φ(r) + t * w₂` preserves DFS preorder
     (`derivedPins`) strictly, preserves `CopyAnc`, and preserves raw pin order simultaneously.

3. **Exact `TapeParents` / `LiveAnc` transport for `Logged` runs on ordinary forests:**
   - `logged_anchor_ge_three`: any `Logged a m P₀ h (pat live)` with `m ≥ 1` satisfies `3 ≤ a`.
   - `prefix_of_pat_is_pat`: every prefix `P₀` of `pat live` with `2 ≤ P₀.length` has the form
     `P₀ = pat F₀` for an ordinary forest `F₀ : F`.
   - `logged_tapeParents_eq`: exact formula for `TapeParents R` in terms of `TapeParents P₀`
     and the doubling shift `sh a (t * w)`.
   - `logged_rawPositive_lift`: any region-preserving `RawPositive (pat F₁) (pat F₂) g₀` lifts
     to a `RawPositive R₁ R₂ g` synchronized with the canonical binomial-tree `AffineWitness`.

4. **Positive WQO + Rank Monotonicity on Actual `Logged` Runs:**
   - `loggedFull_synchronized_wqo_copyInv`: for EVERY `k : ℕ`, `DotDoubleTreeLiveParent.Synchronized`
     is a **well-quasi-order** on all `LoggedFull k` runs with copy-invariant level tags
     (`CopyInvariantLvl`, which includes constant-level runs and all `k = 1` runs).
   - `loggedFull_synchronized_wqo_one`: unconditional WQO of `DotDoubleTreeLiveParent.Synchronized`
     on all `LoggedFull 1` runs (matching `DotDoubleTreeLiveParentFixture.checkedDiagram`).
   - `fixtureLoggedFull`: concrete `LoggedFull 1` witness for `checkedHistory` / `child (star 2) 2`,
     plus `< ε₀` `R1Calculator` checks (`by decide`).
-/

namespace LogicUnity.CrossRepo.DoubleTreeLoggedSync

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw Proofs.N61
open DoubleTreeQiDiagrams DoubleTreeQiDerivedWQO RankLowerBounds
open DotDoubleTreeHistoryRank DotDoubleTreeLiveParent
open RnRespectingForestWQO
open scoped Ordinal

/-! ### 1. Exact Run Invariants of `Logged` Histories & Exclusion of `A-R1533` -/

/-- Canonical doubling copy history of anchor `a`, initial width `w > 0`, and `m` steps
(newest step at the head, matching `DotDoubleTreeHistoryRank.Logged`). -/
def loggedHist (a w : ℕ) (hw : 0 < w) : ℕ → CopyHistory
  | 0 => []
  | m + 1 => ⟨a, a + 2 ^ m * w, by have : 0 < 2 ^ m := Nat.two_pow_pos m; nlinarith⟩ ::
      loggedHist a w hw m

theorem loggedHist_append_base (a w : ℕ) (hw : 0 < w) (m : ℕ) :
    loggedHist a (2 * w) (by omega) m ++ [⟨a, a + w, by omega⟩] =
      loggedHist a w hw (m + 1) := by
  induction m with
  | zero =>
    simp [loggedHist]
  | succ m ih =>
    simp only [loggedHist, List.cons_append]
    congr 1
    · congr 1
      have : 2 ^ m * (2 * w) = 2 ^ (m + 1) * w := by rw [pow_succ]; ring
      rw [this]

/-- Every `CopyStep` in a `Logged a m P₀ h R` history has anchor equal to `a`. -/
theorem logged_steps_anchor {a m : ℕ} {P₀ R : Pat} {h : CopyHistory}
    (t : Logged a m P₀ h R) : ∀ s ∈ h, s.a = a := by
  induction t with
  | zero => intro s hs; simp at hs
  | cons _ _ _ ih =>
    intro s hs
    simp only [List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact ih s hs
    · rfl

/-- Exact characterization of the history and final length of any `Logged` run. -/
theorem logged_hist_eq {a m : ℕ} {P₀ R : Pat} {h : CopyHistory}
    (t : Logged a m P₀ h R) (hp2 : 2 ≤ P₀.length) (ha1 : 1 ≤ a) (ha2 : a ≤ P₀.length) :
    h = loggedHist a (P₀.length + 1 - a) (by omega) m ∧
    R.length + 1 = a + 2 ^ m * (P₀.length + 1 - a) := by
  induction t with
  | zero P =>
    simp [loggedHist]; omega
  | @cons m P Q R h' lt hstep tail ih =>
    have hlenQ := estep_length hp2 ha1 ha2 hstep
    have hq2 : 2 ≤ Q.length := by omega
    have haQ : a ≤ Q.length := by omega
    obtain ⟨hh', hlenR⟩ := ih hq2 haQ
    have hwQ : Q.length + 1 - a = 2 * (P.length + 1 - a) := by omega
    refine ⟨?_, ?_⟩
    · rw [hh']
      have hsub : loggedHist a (Q.length + 1 - a) (by omega) m =
          loggedHist a (2 * (P.length + 1 - a)) (by omega) m := by
        congr 1
      rw [hsub]
      have hstep_eq : (⟨a, P.length + 1, lt⟩ : CopyStep) =
          ⟨a, a + (P.length + 1 - a), by omega⟩ := by
        congr 1; omega
      rw [hstep_eq]
      exact loggedHist_append_base a (P.length + 1 - a) (by omega) m
    · rw [hlenR, hwQ, pow_succ]
      ring

/-- **Exclusion of `A-R1533`:** No member `antiHist n` of `DoubleTreeLiveParentWqo`'s antichain
can arise from any `Logged` run, because `antiHist n` uses distinct anchors `2` and `3`. -/
theorem logged_ne_antiHist (n a m : ℕ) (P₀ R : Pat) :
    ¬ Logged a m P₀ (DoubleTreeLiveParentWqo.antiHist n) R := by
  intro hlog
  have h1 := logged_steps_anchor hlog (DoubleTreeLiveParentWqo.unitStep 3 (by decide))
    (by simp [DoubleTreeLiveParentWqo.antiHist])
  have h2 := logged_steps_anchor hlog (DoubleTreeLiveParentWqo.unitStep 4 (by decide))
    (by simp [DoubleTreeLiveParentWqo.antiHist])
  simp [DoubleTreeLiveParentWqo.unitStep] at h1 h2
  omega

/-- Every `Logged` run preserves `P₀` as a prefix of `R`. -/
theorem logged_prefix {a m : ℕ} {P₀ R : Pat} {h : CopyHistory}
    (t : Logged a m P₀ h R) (hp2 : 2 ≤ P₀.length) (ha1 : 1 ≤ a) (ha2 : a ≤ P₀.length) :
    P₀ <+: R := by
  induction t with
  | zero P => exact List.prefix_refl P
  | @cons m P Q R h' lt hstep tail ih =>
    have hlenQ := estep_length hp2 ha1 ha2 hstep
    have hPQ : P <+: Q := by
      unfold Estep copied copiedWith at hstep
      have hlen_ne : (P ++ [([a, P.length + 1, P.length + 2], 1)]).length ≠ 2 := by
        simp; omega
      have hlast : (P ++ [([a, P.length + 1, P.length + 2], 1)]).getLast? =
          some ([a, P.length + 1, P.length + 2], 1) := by simp
      rw [if_neg hlen_ne, hlast] at hstep
      dsimp only at hstep
      have hfe3 : fromEnd [a, P.length + 1, P.length + 2] (1 + 2) = a := by simp [fromEnd]
      have hcond : ¬ (([a, P.length + 1, P.length + 2] : Row).length < 1 + 2 ∨
          fromEnd [a, P.length + 1, P.length + 2] (1 + 2) < 1) := by
        rw [hfe3]; simp; omega
      rw [if_neg hcond] at hstep
      cases hopt : optMap (fun r : Row × ℕ =>
          (ap r.1 [a, P.length + 1, P.length + 2] 1).map (fun s => (s, r.2)))
          (((P ++ [([a, P.length + 1, P.length + 2], 1)]).drop (fromEnd [a, P.length + 1, P.length + 2] (1 + 2) - 1)).take
            (fromEnd [a, P.length + 1, P.length + 2] (1 + 1) - fromEnd [a, P.length + 1, P.length + 2] (1 + 2))) with
      | none => rw [hopt] at hstep; simp at hstep
      | some ys =>
        rw [hopt] at hstep
        simp only [Option.map_some, Option.some.injEq] at hstep
        subst hstep
        have hdrop : (P ++ [([a, P.length + 1, P.length + 2], 1)]).dropLast = P := by
          simp [List.dropLast_append_of_ne_nil]
        rw [hdrop]
        exact ⟨ys, rfl⟩
    exact hPQ.trans (ih (by omega) (by omega))

/-! ### 2. Binomial-Tree Geometry & Canonical DFS Preorder of `loggedHist` -/

/-- Exact parent characterization for `loggedHist a w hw m`. -/
theorem histParent_loggedHist_none_of_le (a w : ℕ) (hw : 0 < w) (m j : ℕ)
    (hj : j ≤ a + w) : histParent (loggedHist a w hw m) j = none := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [loggedHist, histParent, CopyStep.parent]
    have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hmul : w ≤ 2 ^ m * w := Nat.le_mul_of_pos_left w hpow
    have hnot : ¬ (a + 2 ^ m * w < j ∧ j ≤ 2 * (a + 2 ^ m * w) - a) := by omega
    rw [if_neg hnot]
    exact ih

theorem histParent_loggedHist_none_of_gt (a w : ℕ) (hw : 0 < w) (m j : ℕ)
    (hj : a + 2 ^ m * w < j) : histParent (loggedHist a w hw m) j = none := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [loggedHist, histParent, CopyStep.parent]
    have hpow : 2 ^ (m + 1) * w = 2 * (2 ^ m * w) := by rw [pow_succ]; ring
    have hnot : ¬ (a + 2 ^ m * w < j ∧ j ≤ 2 * (a + 2 ^ m * w) - a) := by omega
    rw [if_neg hnot]
    exact ih (by omega)

theorem histParent_loggedHist_prefix (a w : ℕ) (hw : 0 < w) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {j : ℕ} (hj : j ≤ a + 2 ^ m₁ * w) :
    histParent (loggedHist a w hw m₂) j = histParent (loggedHist a w hw m₁) j := by
  induction hm with
  | refl => rfl
  | @step k hmk ih =>
    simp only [loggedHist, histParent, CopyStep.parent]
    have hpow : 2 ^ m₁ * w ≤ 2 ^ k * w :=
      Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide) hmk)
    have hnot : ¬ (a + 2 ^ k * w < j ∧ j ≤ 2 * (a + 2 ^ k * w) - a) := by omega
    rw [if_neg hnot]
    exact ih

/-- Exact parent of `a + r + t * w` (`1 ≤ r ≤ w`, `t < 2 ^ m`) in `loggedHist a w hw m`. -/
theorem histParent_loggedHist_coord (a w : ℕ) (hw : 0 < w) (m r t : ℕ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ w) (ht : t < 2 ^ m) :
    histParent (loggedHist a w hw m) (a + r + t * w) =
      if t = 0 then none else some (a + r + (t - 2 ^ Nat.log 2 t) * w) := by
  induction m with
  | zero =>
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    simp [loggedHist, histParent]
  | succ m ih =>
    by_cases hlt : t < 2 ^ m
    · rw [histParent_loggedHist_prefix a w hw (Nat.le_succ m) (by nlinarith)]
      exact ih hlt
    · have hge : 2 ^ m ≤ t := Nat.le_of_not_lt hlt
      have ht_pos : t ≠ 0 := by have := Nat.two_pow_pos m; omega
      have hlog : Nat.log 2 t = m := by
        apply Nat.log_eq_iff (Or.inr ⟨by decide, ht_pos⟩) |>.mpr
        exact ⟨hge, by simpa [pow_succ, mul_comm] using ht⟩
      simp only [loggedHist, histParent, CopyStep.parent]
      have hcond : a + 2 ^ m * w < a + r + t * w ∧
          a + r + t * w ≤ 2 * (a + 2 ^ m * w) - a := by
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        have h2 : 2 * (a + 2 ^ m * w) - a = a + 2 * (2 ^ m * w) := by omega
        rw [h2]
        constructor <;> nlinarith
      rw [if_pos hcond, if_neg ht_pos, hlog]
      have hsub : a + 2 ^ m * w - a = 2 ^ m * w := by omega
      have hmul : (t - 2 ^ m) * w = t * w - 2 ^ m * w := Nat.sub_mul t (2 ^ m) w
      have hle : 2 ^ m * w ≤ t * w := Nat.mul_le_mul_right w hge
      rw [hsub, hmul, Nat.add_sub_assoc hle]

/-- Standard binomial-tree parent function on `ℕ`. -/
def binParent (t : ℕ) : Option ℕ :=
  if t = 0 then none else some (t - 2 ^ Nat.log 2 t)

/-- Standard binomial-tree ancestry relation on `ℕ`. -/
def BinAnc : ℕ → ℕ → Prop :=
  Relation.ReflTransGen (fun p t => binParent t = some p)

theorem binParent_lt {t p : ℕ} (h : binParent t = some p) : p < t := by
  unfold binParent at h
  split_ifs at h with ht
  · injection h with hp
    have hpos : 0 < 2 ^ Nat.log 2 t := Nat.two_pow_pos _
    have hle : 2 ^ Nat.log 2 t ≤ t := Nat.pow_log_le_self 2 ht
    omega

theorem histParent_loggedHist_eq_some_iff (a w : ℕ) (hw : 0 < w) (m j p : ℕ)
    (hj : j ≤ a + 2 ^ m * w) :
    histParent (loggedHist a w hw m) j = some p ↔
      ∃ r t t', 1 ≤ r ∧ r ≤ w ∧ t < 2 ^ m ∧ j = a + r + t * w ∧
        binParent t = some t' ∧ p = a + r + t' * w := by
  constructor
  · intro hpar
    by_cases hle : j ≤ a + w
    · rw [histParent_loggedHist_none_of_le a w hw m j hle] at hpar; cases hpar
    · have hgt : a < j := by omega
      let q := (j - a - 1) / w
      let r := (j - a - 1) % w + 1
      have hr1 : 1 ≤ r := by omega
      have hr2 : r ≤ w := by have := Nat.mod_lt (j - a - 1) hw; omega
      have hdecomp : j = a + r + q * w := by
        have hdm : w * q + (j - a - 1) % w = j - a - 1 := Nat.div_add_mod (j - a - 1) w
        have hmul : w * q = q * w := Nat.mul_comm w q
        omega
      have hqlt : q < 2 ^ m := by nlinarith
      rw [hdecomp, histParent_loggedHist_coord a w hw m r q hr1 hr2 hqlt] at hpar
      split_ifs at hpar with hq0
      · injection hpar with hp
        exact ⟨r, q, q - 2 ^ Nat.log 2 q, hr1, hr2, hqlt, hdecomp,
          by simp [binParent, hq0], hp.symm⟩
  · rintro ⟨r, t, t', hr1, hr2, ht, rfl, hbp, rfl⟩
    rw [histParent_loggedHist_coord a w hw m r t hr1 hr2 ht]
    unfold binParent at hbp
    split_ifs at hbp with ht0
    · injection hbp with ht'
      rw [if_neg ht0, ht']

/-- `CopyAnc` on `loggedHist a w hw m` is completely uniform in `(a, w, r)` and equals `BinAnc`
within each of the `w` binomial trees. -/
theorem copyAnc_loggedHist_coord_iff (a w : ℕ) (hw : 0 < w) (m r₁ r₂ t₁ t₂ : ℕ)
    (hr₁ : 1 ≤ r₁ ∧ r₁ ≤ w) (hr₂ : 1 ≤ r₂ ∧ r₂ ≤ w) (_ht₁ : t₁ < 2 ^ m) (ht₂ : t₂ < 2 ^ m) :
    CopyAnc (loggedHist a w hw m) (a + r₁ + t₁ * w) (a + r₂ + t₂ * w) ↔
      r₁ = r₂ ∧ BinAnc t₁ t₂ := by
  constructor
  · intro hanc
    have haux : ∀ y, CopyAnc (loggedHist a w hw m) (a + r₁ + t₁ * w) y →
        ∀ r t, 1 ≤ r → r ≤ w → t < 2 ^ m → y = a + r + t * w →
          r₁ = r ∧ BinAnc t₁ t := by
      intro y hy
      induction hy with
      | refl =>
        intro r t hr1 hr2 ht heq
        have hr_eq : r₁ = r := by
          have : (a + r₁ + t₁ * w - a - 1) % w = (a + r + t * w - a - 1) % w := by rw [heq]
          have h1 : a + r₁ + t₁ * w - a - 1 = (r₁ - 1) + t₁ * w := by omega
          have h2 : a + r + t * w - a - 1 = (r - 1) + t * w := by omega
          rw [h1, h2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
          omega
        subst hr_eq
        have ht_eq : t₁ = t := by nlinarith
        subst ht_eq
        exact ⟨rfl, Relation.ReflTransGen.refl⟩
      | @tail b c hab hbc ih =>
        intro r t hr1 hr2 ht hc_eq
        subst hc_eq
        have hpar := (histParent_loggedHist_eq_some_iff a w hw m (a + r + t * w) b (by nlinarith)).mp hbc
        obtain ⟨r', t', t'', hr'1, hr'2, ht', heq', hbp, rfl⟩ := hpar
        have hr_eq : r = r' := by
          have : (a + r + t * w - a - 1) % w = (a + r' + t' * w - a - 1) % w := by rw [heq']
          have h1 : a + r + t * w - a - 1 = (r - 1) + t * w := by omega
          have h2 : a + r' + t' * w - a - 1 = (r' - 1) + t' * w := by omega
          rw [h1, h2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
          omega
        subst hr_eq
        have ht_eq : t = t' := by nlinarith
        subst ht_eq
        have ht''_lt : t'' < 2 ^ m := lt_trans (binParent_lt hbp) ht
        obtain ⟨hr1r, hba⟩ := ih r t'' hr1 hr2 ht''_lt rfl
        exact ⟨hr1r, Relation.ReflTransGen.tail hba hbp⟩
    exact haux _ hanc r₂ t₂ hr₂.1 hr₂.2 ht₂ rfl
  · rintro ⟨rfl, hba⟩
    induction hba with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih =>
      have hu_lt : u < 2 ^ m := lt_trans (binParent_lt huv) ht₂
      refine Relation.ReflTransGen.tail (ih hu_lt) ?_
      exact (histParent_loggedHist_eq_some_iff a w hw m _ _ (by nlinarith)).mpr
        ⟨r₁, v, u, hr₁.1, hr₁.2, ht₂, rfl, huv, rfl⟩

/-- Roots of `loggedHist a w hw m` on `{0, ..., a + 2^m * w}` are exactly `0, 1, ..., a + w`. -/
theorem rootsOf_loggedHist (a w : ℕ) (hw : 0 < w) (m : ℕ) :
    rootsOf (loggedHist a w hw m) (a + 2 ^ m * w) = List.range (a + w + 1) := by
  have hpw1 : (rootsOf (loggedHist a w hw m) (a + 2 ^ m * w)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hperm : (rootsOf (loggedHist a w hw m) (a + 2 ^ m * w)).Perm (List.range (a + w + 1)) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) List.nodup_range).mpr ?_
    intro j
    change j ∈ rootsOf (loggedHist a w hw m) (a + 2 ^ m * w) ↔ j ∈ List.range (a + w + 1)
    rw [mem_rootsOf_iff, List.mem_range, Nat.lt_succ_iff]
    constructor
    · rintro ⟨hjM, hnone⟩
      by_contra hgt
      have hgt' : a + w < j := Nat.lt_of_not_le hgt
      let q := (j - a - 1) / w
      let r := (j - a - 1) % w + 1
      have hr1 : 1 ≤ r := by omega
      have hr2 : r ≤ w := by have := Nat.mod_lt (j - a - 1) hw; omega
      have hdecomp : j = a + r + q * w := by
        have hdm : w * q + (j - a - 1) % w = j - a - 1 := Nat.div_add_mod (j - a - 1) w
        have hmul : w * q = q * w := Nat.mul_comm w q
        omega
      have hqlt : q < 2 ^ m := by nlinarith
      have hqpos : q ≠ 0 := by nlinarith
      rw [hdecomp, histParent_loggedHist_coord a w hw m r q hr1 hr2 hqlt, if_neg hqpos] at hnone
      cases hnone
    · intro hj
      have hpow : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      exact ⟨by nlinarith, histParent_loggedHist_none_of_le a w hw m j hj⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _))
    hpw1 List.pairwise_lt_range

/-- Every pin `j ≤ a` has no children in `loggedHist a w hw m`. -/
theorem childrenOf_loggedHist_of_le (a w : ℕ) (hw : 0 < w) (m r : ℕ) (hr : r ≤ a) :
    childrenOf (loggedHist a w hw m) (a + 2 ^ m * w) r = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro j hj
  obtain ⟨hjM, hpar⟩ := mem_childrenOf_iff.mp hj
  obtain ⟨r', t, t', hr'1, _, _, _, _, heq⟩ :=
    (histParent_loggedHist_eq_some_iff a w hw m j r hjM).mp hpar
  omega

/-- Exact children of `a + r + t * w` in `loggedHist a w hw m`:
they are `(childrenOfBin m t).map (fun c => a + r + c * w)`. -/
def binChildren (m t : ℕ) : List ℕ :=
  (List.range (2 ^ m)).filter (fun c => binParent c == some t)

theorem mem_binChildren_iff {m t c : ℕ} :
    c ∈ binChildren m t ↔ c < 2 ^ m ∧ binParent c = some t := by
  simp [binChildren]

theorem binChildren_sublist {m₁ m₂ t : ℕ} (hm : m₁ ≤ m₂) :
    (binChildren m₁ t).Sublist (binChildren m₂ t) := by
  unfold binChildren
  have hpow : 2 ^ m₁ ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by decide) hm
  have hrange : (List.range (2 ^ m₁)).Sublist (List.range (2 ^ m₂)) := by
    have hsplit : List.range (2 ^ m₂) =
        List.range (2 ^ m₁) ++ (List.range (2 ^ m₂ - 2 ^ m₁)).map (2 ^ m₁ + ·) := by
      rw [← List.range_add, Nat.add_sub_of_le hpow]
    rw [hsplit]
    exact List.sublist_append_left _ _
  exact hrange.filter _

theorem childrenOf_loggedHist_coord (a w : ℕ) (hw : 0 < w) (m r t : ℕ)
    (hr1 : 1 ≤ r) (hr2 : r ≤ w) (_ht : t < 2 ^ m) :
    childrenOf (loggedHist a w hw m) (a + 2 ^ m * w) (a + r + t * w) =
      (binChildren m t).map (fun c => a + r + c * w) := by
  have hpw1 : (childrenOf (loggedHist a w hw m) (a + 2 ^ m * w) (a + r + t * w)).Pairwise (· < ·) :=
    List.pairwise_lt_range.filter _
  have hpw2 : ((binChildren m t).map (fun c => a + r + c * w)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range.filter _).imp (fun {x y} hxy => by nlinarith)
  have hnd2 : ((binChildren m t).map (fun c => a + r + c * w)).Nodup :=
    hpw2.imp (fun {x y} hxy => Nat.ne_of_lt hxy)
  have hperm : (childrenOf (loggedHist a w hw m) (a + 2 ^ m * w) (a + r + t * w)).Perm
      ((binChildren m t).map (fun c => a + r + c * w)) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.filter _) hnd2).mpr ?_
    intro j
    change j ∈ childrenOf (loggedHist a w hw m) (a + 2 ^ m * w) (a + r + t * w) ↔
      j ∈ (binChildren m t).map (fun c => a + r + c * w)
    rw [mem_childrenOf_iff, List.mem_map]
    constructor
    · rintro ⟨hjM, hpar⟩
      obtain ⟨r', c, t', hr'1, hr'2, hc, rfl, hbp, heq⟩ :=
        (histParent_loggedHist_eq_some_iff a w hw m j _ hjM).mp hpar
      have hr_eq : r = r' := by
        have : (a + r + t * w - a - 1) % w = (a + r' + t' * w - a - 1) % w := by rw [heq]
        have h1 : a + r + t * w - a - 1 = (r - 1) + t * w := by omega
        have h2 : a + r' + t' * w - a - 1 = (r' - 1) + t' * w := by omega
        rw [h1, h2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        omega
      subst hr_eq
      have ht_eq : t = t' := by nlinarith
      subst ht_eq
      exact ⟨c, mem_binChildren_iff.mpr ⟨hc, hbp⟩, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨hc_lt, hbp⟩ := mem_binChildren_iff.mp hc
      refine ⟨by nlinarith, ?_⟩
      exact (histParent_loggedHist_eq_some_iff a w hw m _ _ (by nlinarith)).mpr
        ⟨r, c, t, hr1, hr2, hc_lt, rfl, hbp, rfl⟩
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _))
    hpw1 hpw2

/-- Canonical DFS preorder of a binomial tree `B_m` rooted at `t < 2 ^ m`. -/
def binTreePins (m t : ℕ) : List ℕ :=
  t :: ((binChildren m t).attach.map fun ⟨c, hc⟩ =>
    have : 2 ^ m - c < 2 ^ m - t := by
      obtain ⟨hc_lt, hbp⟩ := mem_binChildren_iff.mp hc
      have := binParent_lt hbp
      omega
    binTreePins m c).flatten
termination_by 2 ^ m - t

theorem binTreePins_eq (m t : ℕ) :
    binTreePins m t = t :: ((binChildren m t).map (binTreePins m)).flatten := by
  rw [binTreePins]
  congr 2
  rw [List.map_attach_eq_pmap]
  exact List.pmap_eq_map _

/-- Every `(buildTree (loggedHist a w hw m) M lvl (a + r + t * w)).pins` is literally
`(binTreePins m t).map (fun c => a + r + c * w)`. -/
theorem buildTree_loggedHist_pins (a w : ℕ) (hw : 0 < w) (m r : ℕ) {k : ℕ} (lvl : ℕ → Fin k)
    (hr1 : 1 ≤ r) (hr2 : r ≤ w) :
    ∀ t < 2 ^ m,
      (buildTree (loggedHist a w hw m) (a + 2 ^ m * w) lvl (a + r + t * w)).pins =
        (binTreePins m t).map (fun c => a + r + c * w) := by
  intro t
  induction hwf : 2 ^ m - t using Nat.strong_induction_on generalizing t with
  | h d ih =>
    intro ht
    rw [buildTree_pins, childrenOf_loggedHist_coord a w hw m r t hr1 hr2 ht, binTreePins_eq]
    simp only [List.map_cons, List.map_flatten, List.map_map]
    congr 2
    apply List.map_congr_left
    intro c hc
    obtain ⟨hc_lt, hbp⟩ := mem_binChildren_iff.mp hc
    have htc := binParent_lt hbp
    exact ih (2 ^ m - c) (by omega) c rfl hc_lt

/-- **Key DFS-order monotonicity:** for `m₁ ≤ m₂` and `t < 2 ^ m₁`,
`binTreePins m₁ t` is a sublist of `binTreePins m₂ t`! -/
theorem binTreePins_sublist {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    ∀ t < 2 ^ m₁, (binTreePins m₁ t).Sublist (binTreePins m₂ t) := by
  intro t
  induction hwf : 2 ^ m₁ - t using Nat.strong_induction_on generalizing t with
  | h d ih =>
    intro ht
    rw [binTreePins_eq m₁ t, binTreePins_eq m₂ t]
    apply List.Sublist.cons_cons
    have hch := binChildren_sublist (t := t) hm
    have haux : ∀ (xs ys : List ℕ), xs.Sublist ys →
        (∀ c ∈ xs, (binTreePins m₁ c).Sublist (binTreePins m₂ c)) →
        (xs.map (binTreePins m₁)).flatten.Sublist (ys.map (binTreePins m₂)).flatten := by
      intro xs ys hsub hpt
      induction hsub with
      | slnil => exact List.Sublist.slnil
      | cons a _ ih' =>
        simp only [List.map_cons, List.flatten_cons]
        exact (ih' hpt).trans (List.sublist_append_right _ _)
      | cons_cons a _ ih' =>
        simp only [List.map_cons, List.flatten_cons]
        exact List.Sublist.append (hpt a List.mem_cons_self)
          (ih' fun c hc => hpt c (List.mem_cons_of_mem _ hc))
    exact haux _ _ hch (fun c hc => by
      obtain ⟨hc_lt, hbp⟩ := mem_binChildren_iff.mp hc
      have htc := binParent_lt hbp
      exact ih (2 ^ m₁ - c) (by omega) c rfl hc_lt)

/-- Every `t < 2 ^ m` appears in `binTreePins m 0`, and `binTreePins m 0` is `Nodup` and has
length `2 ^ m`. -/
theorem binAnc_zero (t : ℕ) : BinAnc 0 t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t = 0
    · subst ht; exact Relation.ReflTransGen.refl
    · have hbp : binParent t = some (t - 2 ^ Nat.log 2 t) := by simp [binParent, ht]
      have hlt : t - 2 ^ Nat.log 2 t < t := binParent_lt hbp
      exact Relation.ReflTransGen.tail (ih _ hlt) hbp

theorem mem_binTreePins_zero {m t : ℕ} : t ∈ binTreePins m 0 ↔ t < 2 ^ m := by
  have h1 := buildTree_loggedHist_pins 0 1 (by decide) m 1 (k := 1) (fun _ => 0) le_rfl le_rfl 0
    (Nat.two_pow_pos m)
  have hmem := mem_buildTree_pins_iff (h := loggedHist 0 1 (by decide) m)
    (M := 0 + 2 ^ m * 1) (lvl := fun _ => (0 : Fin 1)) (r := 0 + 1 + 0 * 1)
    (by have := Nat.two_pow_pos m; omega) (j := 0 + 1 + t * 1)
  rw [h1, List.mem_map] at hmem
  constructor
  · intro ht
    have ⟨hxM, _⟩ := hmem.mp ⟨t, ht, rfl⟩
    omega
  · intro ht
    have hanc : CopyAnc (loggedHist 0 1 (by decide) m) (0 + 1 + 0 * 1) (0 + 1 + t * 1) :=
      (copyAnc_loggedHist_coord_iff 0 1 (by decide) m 1 1 0 t ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
        (Nat.two_pow_pos m) ht).mpr ⟨rfl, binAnc_zero t⟩
    obtain ⟨c, hc, hce⟩ := hmem.mpr ⟨by omega, hanc⟩
    have : c = t := by omega
    subst this
    exact hc

theorem binTreePins_zero_nodup (m : ℕ) : (binTreePins m 0).Nodup := by
  have h1 := buildTree_loggedHist_pins 0 1 (by decide) m 1 (k := 1) (fun _ => 0) le_rfl le_rfl 0
    (Nat.two_pow_pos m)
  have hnd := buildTree_pins_nodup (h := loggedHist 0 1 (by decide) m)
    (M := 0 + 2 ^ m * 1) (lvl := fun _ => (0 : Fin 1)) (r := 0 + 1 + 0 * 1)
    (by have := Nat.two_pow_pos m; omega)
  rw [h1] at hnd
  exact List.Nodup.of_map _ hnd

/-- Exact formula for `derivedPins` of `loggedHist a w hw m` on `M = a + 2 ^ m * w`:
singletons `[0], ..., [a]` followed by the `w` isomorphic binomial trees `r = 1, ..., w`. -/
theorem derivedPins_loggedHist (a w : ℕ) (hw : 0 < w) (m : ℕ) {k : ℕ} (lvl : ℕ → Fin k) :
    derivedPins (loggedHist a w hw m) (a + 2 ^ m * w) lvl =
      List.range (a + 1) ++
        ((List.range w).map (fun r => (binTreePins m 0).map (fun c => a + (r + 1) + c * w))).flatten := by
  unfold derivedPins qForestPins buildForest
  rw [rootsOf_loggedHist a w hw m, List.map_map]
  have hsplit : List.range (a + w + 1) =
      List.range (a + 1) ++ (List.range w).map (fun r => (a + 1) + r) := by
    rw [← List.range_add]; congr 1; omega
  rw [hsplit, List.map_append, List.flatten_append]
  congr 1
  · have hsing : ∀ x ∈ List.range (a + 1),
        (buildTree (loggedHist a w hw m) (a + 2 ^ m * w) lvl x).pins = [x] := by
      intro x hx
      rw [List.mem_range] at hx
      rw [buildTree_pins]
      have hch : childrenOf (loggedHist a w hw m) (a + 2 ^ m * w) x = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro j hj
        obtain ⟨hjM, hpar⟩ := mem_childrenOf_iff.mp hj
        obtain ⟨r, t, t', hr1, hr2, ht, _, _, heq⟩ :=
          (histParent_loggedHist_eq_some_iff a w hw m j x hjM).mp hpar
        omega
      rw [hch]; simp
    have hmap : (List.range (a + 1)).map (fun x =>
        (buildTree (loggedHist a w hw m) (a + 2 ^ m * w) lvl x).pins) =
        (List.range (a + 1)).map (fun x => [x]) :=
      List.map_congr_left hsing
    change ((List.range (a + 1)).map (fun x =>
        (buildTree (loggedHist a w hw m) (a + 2 ^ m * w) lvl x).pins)).flatten = List.range (a + 1)
    rw [hmap]
    induction List.range (a + 1) with
    | nil => rfl
    | cons x xs ih => simp [ih]
  · rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro r hr
    rw [List.mem_range] at hr
    have hEq : a + 1 + r = a + (r + 1) + 0 * w := by omega
    change (buildTree (loggedHist a w hw m) (a + 2 ^ m * w) lvl (a + 1 + r)).pins = _
    rw [hEq]
    exact buildTree_loggedHist_pins a w hw m (r + 1) lvl (by omega) (by omega) 0 (Nat.two_pow_pos m)

/-! ### 3. Synchronized `AffineWitness` Builder on `loggedHist` + `Logged` Tape Live-Parent Lifting -/

/-- Copy-invariance of level tags: copied pins inherit their ancestor's level tag.
Automatic for `k = 1` (e.g. `DotDoubleTreeLiveParentFixture.checkedDiagram`) and for
any constant level tagging. -/
def CopyInvariantLvl {k : ℕ} (D : DerivedQiDiagram k) : Prop :=
  ∀ x y : ℕ, CopyAnc D.hist x y → D.lvl x = D.lvl y

theorem copyInvariantLvl_of_k_one (D : DerivedQiDiagram 1) : CopyInvariantLvl D :=
  fun x y _ => Subsingleton.elim (D.lvl x) (D.lvl y)

/-- Under `CopyInvariantLvl`, `DerivedR2` collapses to equality on valid indices. -/
theorem derivedR2_eq_of_copyInvariant {k : ℕ} {D : DerivedQiDiagram k}
    (hinv : CopyInvariantLvl D) {i j : Fin (D.M + 1)}
    (h : DerivedR2 D.hist D.M D.lvl i.val j.val) : i = j := by
  rcases h with heq | ⟨hr1, hgap⟩
  · exact Fin.ext heq
  · by_contra hne
    have hval_ne : j.val ≠ i.val := fun h' => hne (Fin.ext h'.symm)
    have hlt := hgap j.val hr1 (Or.inl rfl) hval_ne
    rcases hr1 with heq | ⟨hi, hj, hanc⟩
    · exact hne (Fin.ext heq)
    · have hlvl : D.lvl (derivedPins D.hist D.M D.lvl)[i.val] =
          D.lvl (derivedPins D.hist D.M D.lvl)[j.val] := hinv _ _ hanc
      simp only [DerivedLvl, hi, hj, ↓reduceDIte] at hlt
      rw [hlvl] at hlt
      exact lt_irrefl _ hlt

/-- Helper: a `Sublist` of a `Nodup` list preserves index ordering. -/
private theorem sublist_idx_lt {α : Type*} {xs ys : List α} (hsub : xs.Sublist ys)
    (hnd : ys.Nodup) {i₁ i₂ j₁ j₂ : ℕ}
    (hi₁ : i₁ < xs.length) (hi₂ : i₂ < xs.length) (hj₁ : j₁ < ys.length) (hj₂ : j₂ < ys.length)
    (h1 : xs[i₁] = ys[j₁]) (h2 : xs[i₂] = ys[j₂]) (hlt : i₁ < i₂) : j₁ < j₂ := by
  induction hsub generalizing i₁ i₂ j₁ j₂ with
  | slnil => simp at hi₁
  | cons a hsub' ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have hna := (List.nodup_cons.mp hnd).1
    have hj1_ne : j₁ ≠ 0 := by
      intro h0; subst h0
      simp only [List.getElem_cons_zero] at h1
      exact hna (hsub'.subset (h1 ▸ List.getElem_mem hi₁))
    have hj2_ne : j₂ ≠ 0 := by
      intro h0; subst h0
      simp only [List.getElem_cons_zero] at h2
      exact hna (hsub'.subset (h2 ▸ List.getElem_mem hi₂))
    cases j₁ with
    | zero => exact absurd rfl hj1_ne
    | succ j₁' =>
      cases j₂ with
      | zero => exact absurd rfl hj2_ne
      | succ j₂' =>
        simp only [List.getElem_cons_succ] at h1 h2
        have := ih hnd' hi₁ hi₂ (by simp at hj₁; omega) (by simp at hj₂; omega) h1 h2 hlt
        omega
  | cons_cons a hsub' ih =>
    have hnd' := (List.nodup_cons.mp hnd).2
    have hna := (List.nodup_cons.mp hnd).1
    cases i₁ with
    | zero =>
      cases i₂ with
      | zero => omega
      | succ i₂' =>
        simp only [List.getElem_cons_zero] at h1
        simp only [List.getElem_cons_succ] at h2
        have hj1_0 : j₁ = 0 := by
          cases j₁ with
          | zero => rfl
          | succ j₁' =>
            simp only [List.getElem_cons_succ] at h1
            exact absurd (h1 ▸ List.getElem_mem (by simp at hj₁; omega)) hna
        have hj2_ne : j₂ ≠ 0 := by
          intro h0; subst h0
          simp only [List.getElem_cons_zero] at h2
          exact hna (hsub'.subset (h2 ▸ List.getElem_mem (by simp at hi₂; omega)))
        omega
    | succ i₁' =>
      cases i₂ with
      | zero => omega
      | succ i₂' =>
        simp only [List.getElem_cons_succ] at h1 h2
        have hj1_ne : j₁ ≠ 0 := by
          intro h0; subst h0
          simp only [List.getElem_cons_zero] at h1
          exact hna (hsub'.subset (h1 ▸ List.getElem_mem (by simp at hi₁; omega)))
        have hj2_ne : j₂ ≠ 0 := by
          intro h0; subst h0
          simp only [List.getElem_cons_zero] at h2
          exact hna (hsub'.subset (h2 ▸ List.getElem_mem (by simp at hi₂; omega)))
        cases j₁ with
        | zero => exact absurd rfl hj1_ne
        | succ j₁' =>
          cases j₂ with
          | zero => exact absurd rfl hj2_ne
          | succ j₂' =>
            simp only [List.getElem_cons_succ] at h1 h2
            have := ih hnd' (by simp at hi₁; omega) (by simp at hi₂; omega)
              (by simp at hj₁; omega) (by simp at hj₂; omega) h1 h2 (by omega)
            omega

/-- Canonical raw-pin map between two `loggedHist` diagrams `D₁` (`a₁, w₁, m₁`) and
`D₂` (`a₂, w₂, m₂`) given strictly increasing maps on the singleton roots `0..a₁` and
the `w₁` binomial trees `1..w₁`, with `m₁ ≤ m₂`. -/
def loggedRawMap (a₁ w₁ a₂ w₂ : ℕ) (ψ : ℕ → ℕ) (φ : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x ≤ a₁ then ψ x
  else
    let r := (x - a₁ - 1) % w₁ + 1
    let t := (x - a₁ - 1) / w₁
    a₂ + φ r + t * w₂

theorem loggedRawMap_le {a₁ w₁ a₂ w₂ : ℕ} {ψ φ : ℕ → ℕ} {x : ℕ} (hx : x ≤ a₁) :
    loggedRawMap a₁ w₁ a₂ w₂ ψ φ x = ψ x := by
  simp [loggedRawMap, hx]

theorem loggedRawMap_coord {a₁ w₁ a₂ w₂ : ℕ} (hw₁ : 0 < w₁) {ψ φ : ℕ → ℕ}
    {r t : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ w₁) :
    loggedRawMap a₁ w₁ a₂ w₂ ψ φ (a₁ + r + t * w₁) = a₂ + φ r + t * w₂ := by
  have hgt : ¬ (a₁ + r + t * w₁ ≤ a₁) := by omega
  simp only [loggedRawMap, hgt, ↓reduceIte]
  have hsub : a₁ + r + t * w₁ - a₁ - 1 = (r - 1) + t * w₁ := by omega
  rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_mul_div_right _ _ hw₁, Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hr : r - 1 + 1 = r := by omega
  rw [hr]

private theorem binTreePins_zero_length (m : ℕ) : (binTreePins m 0).length = 2 ^ m := by
  have hperm : (binTreePins m 0).Perm (List.range (2 ^ m)) := by
    refine (List.perm_ext_iff_of_nodup (binTreePins_zero_nodup m) List.nodup_range).mpr ?_
    intro t
    rw [mem_binTreePins_zero, List.mem_range]
  rw [hperm.length_eq, List.length_range]

private theorem flatten_uniform_getElem (xs : List (List ℕ)) (sz : ℕ)
    (hsz : ∀ l ∈ xs, l.length = sz) :
    ∀ b off (hb : b < xs.length) (ho : off < sz) (hidx : b * sz + off < xs.flatten.length),
      xs.flatten[b * sz + off]'hidx =
        xs[b][off]'(by rw [hsz _ (List.getElem_mem hb)]; exact ho) := by
  induction xs with
  | nil => intro b _ hb; simp at hb
  | cons l ls ih =>
    intro b off hb ho hidx
    have hl : l.length = sz := hsz l List.mem_cons_self
    cases b with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      exact List.getElem_append_left (by omega)
    | succ b' =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have hge : l.length ≤ (b' + 1) * sz + off := by rw [hl, Nat.succ_mul]; omega
      rw [List.getElem_append_right hge]
      have hsub : (b' + 1) * sz + off - l.length = b' * sz + off := by
        rw [hl, Nat.succ_mul]; omega
      simp only [hsub]
      exact ih (fun l' hl' => hsz l' (List.mem_cons_of_mem _ hl')) b' off
        (by simp at hb; omega) ho
        (by simp only [List.flatten_cons, List.length_append] at hidx; omega)

private theorem loggedHist_pinPerm_decomp {k : ℕ} (a w : ℕ) (hw : 0 < w) (m : ℕ)
    (lvl : ℕ → Fin k) (i : Fin (a + 2 ^ m * w + 1)) :
    let D : DerivedQiDiagram k := ⟨loggedHist a w hw m, a + 2 ^ m * w, lvl⟩
    (i.val ≤ a ∧ (pinPerm D i).val = i.val) ∨
    (∃ (r off : ℕ) (hoff : off < (binTreePins m 0).length),
      1 ≤ r ∧ r ≤ w ∧
      i.val = a + 1 + (r - 1) * 2 ^ m + off ∧
      (pinPerm D i).val = a + r + (binTreePins m 0)[off]'hoff * w) := by
  intro D
  have hdp := derivedPins_loggedHist a w hw m lvl
  have hget : (pinPerm D i).val =
      (derivedPins D.hist D.M D.lvl)[i.val]'(by simpa [derivedPins_length] using i.isLt) := rfl
  by_cases hia : i.val ≤ a
  · left
    refine ⟨hia, ?_⟩
    rw [hget]
    have hlt : i.val < (List.range (a + 1)).length := by simp; omega
    have h1 : (derivedPins D.hist D.M D.lvl)[i.val]'(by simpa [derivedPins_length] using i.isLt) =
        (List.range (a + 1) ++ ((List.range w).map (fun r => (binTreePins m 0).map (fun c => a + (r + 1) + c * w))).flatten)[i.val]'(by rw [← hdp]; simpa [derivedPins_length] using i.isLt) := by
      congr 1
    rw [h1, List.getElem_append_left hlt, List.getElem_range]
  · right
    have hi_gt : a + 1 ≤ i.val := by omega
    let idx := i.val - (a + 1)
    let r0 := idx / 2 ^ m
    let off := idx % 2 ^ m
    have hpow_pos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hr0_lt : r0 < w := Nat.div_lt_of_lt_mul (by omega : idx < 2 ^ m * w)
    have hoff_lt : off < 2 ^ m := Nat.mod_lt idx hpow_pos
    have hidx_eq : idx = r0 * 2 ^ m + off := by
      have hdm : 2 ^ m * r0 + off = idx := Nat.div_add_mod idx (2 ^ m)
      have hmul : 2 ^ m * r0 = r0 * 2 ^ m := Nat.mul_comm _ _
      omega
    have hoff_len : off < (binTreePins m 0).length := by rw [binTreePins_zero_length]; exact hoff_lt
    refine ⟨r0 + 1, off, hoff_len, Nat.succ_pos r0, by omega, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel]; omega
    · rw [hget]
      have h1 : (derivedPins D.hist D.M D.lvl)[i.val]'(by simpa [derivedPins_length] using i.isLt) =
          (List.range (a + 1) ++ ((List.range w).map (fun r => (binTreePins m 0).map (fun c => a + (r + 1) + c * w))).flatten)[i.val]'(by rw [← hdp]; simpa [derivedPins_length] using i.isLt) := by
        congr 1
      rw [h1, List.getElem_append_right (by simp; omega)]
      simp only [List.length_range]
      set L := (List.range w).map (fun r => (binTreePins m 0).map (fun c => a + (r + 1) + c * w))
      have hL_len : L.length = w := by simp [L]
      have hL_all : ∀ l ∈ L, l.length = 2 ^ m := by
        intro l hl; simp [L] at hl; obtain ⟨_, _, rfl⟩ := hl; simp [binTreePins_zero_length]
      have hfl_len : r0 * 2 ^ m + off < L.flatten.length := by
        rw [List.length_flatten]
        have hmap : L.map List.length = List.replicate w (2 ^ m) := by
          apply List.ext_getElem
          · simp [hL_len]
          · intro j hj1 hj2
            simp only [List.getElem_map, List.getElem_replicate]
            exact hL_all _ (List.getElem_mem _)
        rw [hmap, List.sum_replicate, _root_.smul_eq_mul]
        have : w * 2 ^ m = 2 ^ m * w := Nat.mul_comm _ _
        omega
      have h_eq := flatten_uniform_getElem L (2 ^ m) hL_all r0 off
        (by rw [hL_len]; exact hr0_lt) hoff_lt hfl_len
      have hcast : L.flatten[idx]'(by rw [hidx_eq]; exact hfl_len) = L.flatten[r0 * 2 ^ m + off]'hfl_len := by
        congr 1
      rw [hcast, h_eq]
      simp [L]

private theorem mod_coord_inj {a w r₁ c₁ r₂ c₂ : ℕ}
    (h1 : 1 ≤ r₁) (h2 : r₁ ≤ w) (h3 : 1 ≤ r₂) (h4 : r₂ ≤ w)
    (heq : a + r₁ + c₁ * w = a + r₂ + c₂ * w) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hw : 0 < w := by omega
  have hrem : (a + r₁ + c₁ * w - a - 1) % w = (a + r₂ + c₂ * w - a - 1) % w := by rw [heq]
  have s1 : a + r₁ + c₁ * w - a - 1 = (r₁ - 1) + c₁ * w := by omega
  have s2 : a + r₂ + c₂ * w - a - 1 = (r₂ - 1) + c₂ * w := by omega
  rw [s1, s2, Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hrem
  have hr_eq : r₁ = r₂ := by omega
  subst hr_eq
  exact ⟨rfl, by nlinarith⟩

/-- **Main Diagram Lifting Lemma:** Under `CopyInvariantLvl`, any strictly increasing map `ψ`
on `{0..a₁} → {0..a₂}` and `φ` on `{1..w₁} → {1..w₂}` with `m₁ ≤ m₂` and matching root levels
lifts to a full `AffineWitness` whose `rawImage` is literally `loggedRawMap`. -/
theorem loggedHist_affineWitness {k : ℕ}
    {a₁ w₁ m₁ a₂ w₂ m₂ : ℕ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hm : m₁ ≤ m₂)
    {lvl₁ lvl₂ : ℕ → Fin k}
    (hinv₁ : CopyInvariantLvl ⟨loggedHist a₁ w₁ hw₁ m₁, a₁ + 2 ^ m₁ * w₁, lvl₁⟩)
    (hinv₂ : CopyInvariantLvl ⟨loggedHist a₂ w₂ hw₂ m₂, a₂ + 2 ^ m₂ * w₂, lvl₂⟩)
    {ψ φ : ℕ → ℕ}
    (hψ_lt : ∀ x ≤ a₁, ψ x ≤ a₂)
    (hψ_sm : ∀ x y, x < y → y ≤ a₁ → ψ x < ψ y)
    (hψ_lvl : ∀ x ≤ a₁, lvl₁ x = lvl₂ (ψ x))
    (hφ_bd : ∀ r, 1 ≤ r → r ≤ w₁ → 1 ≤ φ r ∧ φ r ≤ w₂)
    (hφ_sm : ∀ r₁ r₂, 1 ≤ r₁ → r₁ < r₂ → r₂ ≤ w₁ → φ r₁ < φ r₂)
    (hφ_lvl : ∀ r, 1 ≤ r → r ≤ w₁ → lvl₁ (a₁ + r) = lvl₂ (a₂ + φ r)) :
    let D₁ : DerivedQiDiagram k := ⟨loggedHist a₁ w₁ hw₁ m₁, a₁ + 2 ^ m₁ * w₁, lvl₁⟩
    let D₂ : DerivedQiDiagram k := ⟨loggedHist a₂ w₂ hw₂ m₂, a₂ + 2 ^ m₂ * w₂, lvl₂⟩
    ∃ f : Fin (D₁.M + 1) → Fin (D₂.M + 1),
      AffineWitness D₁ D₂ f ∧
      ∀ i : Fin (D₁.M + 1), (rawImage f i).val = loggedRawMap a₁ w₁ a₂ w₂ ψ φ i.val := by
  intro D₁ D₂
  have hpow : 2 ^ m₁ ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by decide) hm
  have hbound : ∀ x ≤ D₁.M, loggedRawMap a₁ w₁ a₂ w₂ ψ φ x ≤ D₂.M := by
    intro x hx
    by_cases hxa : x ≤ a₁
    · rw [loggedRawMap_le hxa]
      have := hψ_lt x hxa
      have := Nat.two_pow_pos m₂
      dsimp [D₂]; nlinarith
    · let r := (x - a₁ - 1) % w₁ + 1
      let t := (x - a₁ - 1) / w₁
      have hr1 : 1 ≤ r := by omega
      have hr2 : r ≤ w₁ := by have := Nat.mod_lt (x - a₁ - 1) hw₁; omega
      have hdecomp : x = a₁ + r + t * w₁ := by
        have hdm : w₁ * t + (x - a₁ - 1) % w₁ = x - a₁ - 1 := Nat.div_add_mod (x - a₁ - 1) w₁
        have hmul : w₁ * t = t * w₁ := Nat.mul_comm w₁ t
        omega
      have ht : t < 2 ^ m₁ := by dsimp [D₁] at hx; nlinarith
      rw [hdecomp, loggedRawMap_coord hw₁ hr1 hr2]
      have hφ := hφ_bd r hr1 hr2
      dsimp [D₂]; nlinarith
  let F : Fin (D₁.M + 1) → Fin (D₂.M + 1) := fun i =>
    ⟨loggedRawMap a₁ w₁ a₂ w₂ ψ φ i.val, Nat.lt_succ_of_le (hbound i.val (Nat.lt_succ_iff.mp i.isLt))⟩
  let f : Fin (D₁.M + 1) → Fin (D₂.M + 1) := fun i => (pinPerm D₂).symm (F (pinPerm D₁ i))
  have hraw : ∀ i : Fin (D₁.M + 1), rawImage f i = F i := by
    intro i; unfold rawImage; dsimp [f]; simp
  have hpin_f : ∀ i : Fin (D₁.M + 1), (pinPerm D₂ (f i)).val = (F (pinPerm D₁ i)).val := by
    intro i; dsimp [f]; rw [Equiv.apply_symm_apply]
  -- Prove `StrictMono f`!
  have hf_sm : StrictMono f := by
    intro i₁ i₂ hij
    rcases loggedHist_pinPerm_decomp a₁ w₁ hw₁ m₁ lvl₁ i₁ with
      ⟨hi1_le, hx1⟩ | ⟨r₁, o₁, ho1, hr1a, hr1b, hi1_eq, hx1⟩
    · rcases loggedHist_pinPerm_decomp a₁ w₁ hw₁ m₁ lvl₁ i₂ with
        ⟨hi2_le, hx2⟩ | ⟨r₂, o₂, ho2, hr2a, hr2b, hi2_eq, hx2⟩
      · have hval1 : (pinPerm D₂ (f i₁)).val = ψ i₁.val := by
          rw [hpin_f]; dsimp [F]; rw [hx1, loggedRawMap_le hi1_le]
        have hval2 : (pinPerm D₂ (f i₂)).val = ψ i₂.val := by
          rw [hpin_f]; dsimp [F]; rw [hx2, loggedRawMap_le hi2_le]
        have hψ12 : ψ i₁.val < ψ i₂.val := hψ_sm i₁.val i₂.val hij hi2_le
        have hψ1_le : ψ i₁.val ≤ a₂ := hψ_lt i₁.val hi1_le
        have hψ2_le : ψ i₂.val ≤ a₂ := hψ_lt i₂.val hi2_le
        rcases loggedHist_pinPerm_decomp a₂ w₂ hw₂ m₂ lvl₂ (f i₁) with
          ⟨_, hf1⟩ | ⟨r', _, _, hr'1, _, _, hf1⟩
        · rcases loggedHist_pinPerm_decomp a₂ w₂ hw₂ m₂ lvl₂ (f i₂) with
            ⟨_, hf2⟩ | ⟨r'', _, _, hr''1, _, _, hf2⟩
          · rw [hf1] at hval1; rw [hf2] at hval2
            exact Fin.lt_def.mpr (by omega)
          · rw [hf2] at hval2; omega
        · rw [hf1] at hval1; omega
      · have hval1 : (pinPerm D₂ (f i₁)).val = ψ i₁.val := by
          rw [hpin_f]; dsimp [F]; rw [hx1, loggedRawMap_le hi1_le]
        have hval2 : (pinPerm D₂ (f i₂)).val = a₂ + φ r₂ + (binTreePins m₁ 0)[o₂]'ho2 * w₂ := by
          rw [hpin_f]; dsimp [F]; rw [hx2, loggedRawMap_coord hw₁ hr2a hr2b]
        have hψ1_le : ψ i₁.val ≤ a₂ := hψ_lt i₁.val hi1_le
        have hφ2 := hφ_bd r₂ hr2a hr2b
        rcases loggedHist_pinPerm_decomp a₂ w₂ hw₂ m₂ lvl₂ (f i₁) with
          ⟨hf1_le, _⟩ | ⟨r', _, _, hr'1, _, _, hf1⟩
        · rcases loggedHist_pinPerm_decomp a₂ w₂ hw₂ m₂ lvl₂ (f i₂) with
            ⟨hf2_le, hf2⟩ | ⟨_, _, _, _, _, hf2_eq, _⟩
          · rw [hf2] at hval2; omega
          · exact Fin.lt_def.mpr (by omega)
        · rw [hf1] at hval1; omega
    · rcases loggedHist_pinPerm_decomp a₁ w₁ hw₁ m₁ lvl₁ i₂ with
        ⟨hi2_le, _⟩ | ⟨r₂, o₂, ho2, hr2a, hr2b, hi2_eq, hx2⟩
      · omega
      · have hval1 : (pinPerm D₂ (f i₁)).val = a₂ + φ r₁ + (binTreePins m₁ 0)[o₁]'ho1 * w₂ := by
          rw [hpin_f]; dsimp [F]; rw [hx1, loggedRawMap_coord hw₁ hr1a hr1b]
        have hval2 : (pinPerm D₂ (f i₂)).val = a₂ + φ r₂ + (binTreePins m₁ 0)[o₂]'ho2 * w₂ := by
          rw [hpin_f]; dsimp [F]; rw [hx2, loggedRawMap_coord hw₁ hr2a hr2b]
        have hφ1 := hφ_bd r₁ hr1a hr1b
        have hφ2 := hφ_bd r₂ hr2a hr2b
        rcases loggedHist_pinPerm_decomp a₂ w₂ hw₂ m₂ lvl₂ (f i₁) with
          ⟨hf1_le, hf1⟩ | ⟨r₁', o₁', ho1', hr1'a, hr1'b, hf1_eq, hf1⟩
        · rw [hf1] at hval1; omega
        · rcases loggedHist_pinPerm_decomp a₂ w₂ hw₂ m₂ lvl₂ (f i₂) with
            ⟨hf2_le, hf2⟩ | ⟨r₂', o₂', ho2', hr2'a, hr2'b, hf2_eq, hf2⟩
          · rw [hf2] at hval2; omega
          · obtain ⟨hr1'_eq, hc1_eq⟩ := mod_coord_inj hr1'a hr1'b hφ1.1 hφ1.2 (hf1.symm.trans hval1)
            obtain ⟨hr2'_eq, hc2_eq⟩ := mod_coord_inj hr2'a hr2'b hφ2.1 hφ2.2 (hf2.symm.trans hval2)
            subst hr1'_eq; subst hr2'_eq
            have ho1_lt : o₁ < 2 ^ m₁ := by rwa [binTreePins_zero_length] at ho1
            have ho2_lt : o₂ < 2 ^ m₁ := by rwa [binTreePins_zero_length] at ho2
            have hr_le : r₁ ≤ r₂ := by
              by_contra hgt
              have hstep : r₂ * 2 ^ m₁ ≤ (r₁ - 1) * 2 ^ m₁ :=
                Nat.mul_le_mul_right (2 ^ m₁) (by omega)
              have hlt_i : i₂.val < i₁.val := by
                have h2 : (r₂ - 1) * 2 ^ m₁ + 2 ^ m₁ = r₂ * 2 ^ m₁ := by
                  rw [← Nat.succ_mul]; congr 1; omega
                omega
              exact absurd hij (not_lt.mpr (le_of_lt hlt_i))
            rcases eq_or_lt_of_le hr_le with rfl | hrl
            · have ho12 : o₁ < o₂ := by omega
              have ho12' : o₁' < o₂' :=
                sublist_idx_lt (binTreePins_sublist hm 0 (Nat.two_pow_pos m₁))
                  (binTreePins_zero_nodup m₂) ho1 ho2 ho1' ho2' hc1_eq.symm hc2_eq.symm ho12
              exact Fin.lt_def.mpr (by omega)
            · have hφ12 : φ r₁ < φ r₂ := hφ_sm r₁ r₂ hr1a hrl hr2b
              have ho1'_lt : o₁' < 2 ^ m₂ := by rwa [binTreePins_zero_length] at ho1'
              have hstep : (φ r₁) * 2 ^ m₂ ≤ (φ r₂ - 1) * 2 ^ m₂ :=
                Nat.mul_le_mul_right (2 ^ m₂) (by omega)
              have h2 : (φ r₁ - 1) * 2 ^ m₂ + 2 ^ m₂ = (φ r₁) * 2 ^ m₂ := by
                rw [← Nat.succ_mul]; congr 1; omega
              exact Fin.lt_def.mpr (by omega)
  -- Now prove `DerivedR1`, `DerivedR2`, `DerivedLvl` preservation!
  refine ⟨f, ⟨hf_sm, ?_, ?_, ?_⟩, fun i => congrArg Fin.val (hraw i)⟩
  · -- `DerivedR1`
    intro i j hij
    rcases hij with heq | ⟨hi, hj, hanc⟩
    · exact Or.inl (congrArg (fun x => (f x).val) (Fin.ext heq))
    · right
      refine ⟨by simpa [derivedPins_length] using (f i).isLt,
        by simpa [derivedPins_length] using (f j).isLt, ?_⟩
      change CopyAnc D₂.hist (pinPerm D₂ (f i)).val (pinPerm D₂ (f j)).val
      rw [hpin_f i, hpin_f j]
      dsimp [F]
      change CopyAnc D₁.hist (pinPerm D₁ i).val (pinPerm D₁ j).val at hanc
      set x := (pinPerm D₁ i).val
      set y := (pinPerm D₁ j).val
      by_cases hxa : x ≤ a₁
      · -- `x ≤ a₁` is an isolated root with no children, so `x = y`
        have hxy : x = y := by
          cases hanc.cases_head with
          | inl h => exact h
          | inr h =>
            obtain ⟨z, hxz, _⟩ := h
            have hzM : z ≤ a₁ + 2 ^ m₁ * w₁ :=
              le_trans (copyAnc_isIncreasing D₁.hist ‹_›) (Nat.lt_succ_iff.mp (pinPerm D₁ j).isLt)
            obtain ⟨r, t, t', hr1, _, _, _, _, heq⟩ :=
              (histParent_loggedHist_eq_some_iff a₁ w₁ hw₁ m₁ z x hzM).mp hxz
            omega
        rw [hxy]
        exact Relation.ReflTransGen.refl
      · have hya : ¬ (y ≤ a₁) := by
          have := copyAnc_isIncreasing D₁.hist hanc
          omega
        let r₁ := (x - a₁ - 1) % w₁ + 1; let t₁ := (x - a₁ - 1) / w₁
        let r₂ := (y - a₁ - 1) % w₁ + 1; let t₂ := (y - a₁ - 1) / w₁
        have hr1a : 1 ≤ r₁ := by omega
        have hr1b : r₁ ≤ w₁ := by have := Nat.mod_lt (x - a₁ - 1) hw₁; omega
        have hr2a : 1 ≤ r₂ := by omega
        have hr2b : r₂ ≤ w₁ := by have := Nat.mod_lt (y - a₁ - 1) hw₁; omega
        have hx_eq : x = a₁ + r₁ + t₁ * w₁ := by
          have hdm : w₁ * t₁ + (x - a₁ - 1) % w₁ = x - a₁ - 1 := Nat.div_add_mod (x - a₁ - 1) w₁
          have hmul : w₁ * t₁ = t₁ * w₁ := Nat.mul_comm w₁ t₁; omega
        have hy_eq : y = a₁ + r₂ + t₂ * w₁ := by
          have hdm : w₁ * t₂ + (y - a₁ - 1) % w₁ = y - a₁ - 1 := Nat.div_add_mod (y - a₁ - 1) w₁
          have hmul : w₁ * t₂ = t₂ * w₁ := Nat.mul_comm w₁ t₂; omega
        have ht1 : t₁ < 2 ^ m₁ := by
          have := Nat.lt_succ_iff.mp (pinPerm D₁ i).isLt; dsimp [D₁] at this; nlinarith
        have ht2 : t₂ < 2 ^ m₁ := by
          have := Nat.lt_succ_iff.mp (pinPerm D₁ j).isLt; dsimp [D₁] at this; nlinarith
        rw [hx_eq, hy_eq] at hanc ⊢
        rw [loggedRawMap_coord hw₁ hr1a hr1b, loggedRawMap_coord hw₁ hr2a hr2b]
        obtain ⟨hr_eq, hba⟩ := (copyAnc_loggedHist_coord_iff a₁ w₁ hw₁ m₁ r₁ r₂ t₁ t₂
          ⟨hr1a, hr1b⟩ ⟨hr2a, hr2b⟩ ht1 ht2).mp hanc
        rw [← hr_eq]
        exact (copyAnc_loggedHist_coord_iff a₂ w₂ hw₂ m₂ (φ r₁) (φ r₁) t₁ t₂
          (hφ_bd r₁ hr1a hr1b) (hφ_bd r₁ hr1a hr1b) (lt_of_lt_of_le ht1 hpow)
          (lt_of_lt_of_le ht2 hpow)).mpr ⟨rfl, hba⟩
  · -- `DerivedR2` (collapses to equality under `CopyInvariantLvl`)
    intro i j hij
    have heq := derivedR2_eq_of_copyInvariant hinv₁ hij
    subst heq
    exact Or.inl rfl
  · -- `DerivedLvl`
    intro i
    have hi1 : i.val < (derivedPins D₁.hist D₁.M D₁.lvl).length := by
      simpa [derivedPins_length] using i.isLt
    have hi2 : (f i).val < (derivedPins D₂.hist D₂.M D₂.lvl).length := by
      simpa [derivedPins_length] using (f i).isLt
    simp only [DerivedLvl, hi1, hi2, ↓reduceDIte]
    change (lvl₁ (pinPerm D₁ i).val).val = (lvl₂ (pinPerm D₂ (f i)).val).val
    rw [hpin_f i]
    dsimp [F]
    set x := (pinPerm D₁ i).val
    by_cases hxa : x ≤ a₁
    · rw [loggedRawMap_le hxa, hψ_lvl x hxa]
    · let r := (x - a₁ - 1) % w₁ + 1; let t := (x - a₁ - 1) / w₁
      have hr1 : 1 ≤ r := by omega
      have hr2 : r ≤ w₁ := by have := Nat.mod_lt (x - a₁ - 1) hw₁; omega
      have hx_eq : x = a₁ + r + t * w₁ := by
        have hdm : w₁ * t + (x - a₁ - 1) % w₁ = x - a₁ - 1 := Nat.div_add_mod (x - a₁ - 1) w₁
        have hmul : w₁ * t = t * w₁ := Nat.mul_comm w₁ t; omega
      have ht : t < 2 ^ m₁ := by
        have := Nat.lt_succ_iff.mp (pinPerm D₁ i).isLt; dsimp [D₁] at this; nlinarith
      rw [hx_eq, loggedRawMap_coord hw₁ hr1 hr2]
      have hanc1 : CopyAnc D₁.hist (a₁ + r + 0 * w₁) (a₁ + r + t * w₁) :=
        (copyAnc_loggedHist_coord_iff a₁ w₁ hw₁ m₁ r r 0 t ⟨hr1, hr2⟩ ⟨hr1, hr2⟩
          (Nat.two_pow_pos m₁) ht).mpr ⟨rfl, binAnc_zero t⟩
      have hanc2 : CopyAnc D₂.hist (a₂ + φ r + 0 * w₂) (a₂ + φ r + t * w₂) :=
        (copyAnc_loggedHist_coord_iff a₂ w₂ hw₂ m₂ (φ r) (φ r) 0 t (hφ_bd r hr1 hr2)
          (hφ_bd r hr1 hr2) (Nat.two_pow_pos m₂) (lt_of_lt_of_le ht hpow)).mpr ⟨rfl, binAnc_zero t⟩
      have hl1 := hinv₁ _ _ hanc1
      have hl2 := hinv₂ _ _ hanc2
      simp only [Nat.zero_mul, Nat.add_zero] at hl1 hl2
      rw [← hl1, ← hl2, hφ_lvl r hr1 hr2]

/-! ### 3b. `Logged` Tape Live-Parent Structure & Lifting -/

private theorem enc_len (x : F) (p j : ℕ) : (enc x p j).length = size x := by
  induction x generalizing p j with
  | nil => rfl
  | snoc a b iha ihb => simp [enc, size, iha, ihb]; omega

private theorem optMap_len {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : optMap f xs = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [optMap] at h; subst h; rfl
  | cons x xs ih =>
    simp only [optMap] at h
    cases hx : f x <;> cases hxs : optMap f xs <;> simp [hx, hxs] at h
    subst h
    simp [ih hxs]

/-- Truncation of an ordinary forest `F` to its first `n` DFS nodes. -/
def fTake (n : ℕ) : F → F
  | .nil => .nil
  | .snoc a b => if n ≤ size a then fTake n a else .snoc a (fTake (n - size a - 1) b)

theorem enc_take_eq_enc_fTake (x : F) :
    ∀ n ≤ size x, ∀ p j, (enc x p j).take n = enc (fTake n x) p j := by
  induction x with
  | nil => intro n hn p j; simp [size] at hn; subst hn; rfl
  | snoc a b iha ihb =>
    intro n hn p j
    simp only [size] at hn
    simp only [enc, fTake]
    split_ifs with hna
    · rw [List.take_append_of_le_length (by rw [enc_len]; exact hna)]
      exact iha n hna p j
    · rw [List.take_append, enc_len, List.take_of_length_le (by rw [enc_len]; omega)]
      have hpos : 0 < n - size a := by omega
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : n - size a ≠ 0) with ⟨m, hm⟩
      rw [hm, List.take_succ_cons]
      have hm_eq : m = n - size a - 1 := by omega
      rw [hm_eq, ihb (n - size a - 1) (by omega)]
      rfl

theorem size_fTake (x : F) : ∀ n ≤ size x, size (fTake n x) = n := by
  intro n hn
  have h1 := congrArg List.length (enc_take_eq_enc_fTake x n hn 0 3)
  rw [List.length_take, enc_len, enc_len, Nat.min_eq_left hn] at h1
  exact h1.symm

/-- Any prefix `P₀ <+: pat live` of length `≥ 2` is itself `pat F₀` for `F₀ = fTake (P₀.length - 2) live`. -/
theorem prefix_of_pat_is_pat {P₀ : Pat} {live : F} (hpref : P₀ <+: pat live) (hp2 : 2 ≤ P₀.length) :
    P₀ = pat (fTake (P₀.length - 2) live) := by
  obtain ⟨rest, hrest⟩ := hpref
  have hlen_le : P₀.length ≤ (pat live).length := by rw [← hrest, List.length_append]; omega
  have hpat_len : (pat live).length = 2 + size live := by simp [pat, base, enc_len]; omega
  calc P₀ = (pat live).take P₀.length := by rw [← hrest, List.take_left]
    _ = base ++ (enc live 0 3).take (P₀.length - 2) := by
      rw [pat, List.take_append, List.take_of_length_le (by simp [base]; omega)]
      rfl
    _ = pat (fTake (P₀.length - 2) live) := by
      rw [enc_take_eq_enc_fTake live (P₀.length - 2) (by omega) 0 3]
      rfl

/-- Every row in `enc x p j` has step `∈ {2, 3}` (in particular `≠ 1`) and length `≥ 5`. -/
theorem enc_row_props (x : F) (p j : ℕ) :
    ∀ r ∈ enc x p j, r.2 ≠ 1 ∧ 3 ≤ r.1.length := by
  induction x generalizing p j with
  | nil => intro r hr; simp [enc] at hr
  | snoc a b iha ihb =>
    intro r hr
    simp only [enc, List.mem_append, List.mem_cons] at hr
    rcases hr with ha | rfl | hb
    · exact iha p j r ha
    · unfold nodeRow; split_ifs <;> simp
    · exact ihb _ _ r hb

/-- Every row in `pat x` has length `≥ 3`. -/
theorem pat_row_len_ge_three (x : F) : ∀ r ∈ pat x, 3 ≤ r.1.length := by
  intro r hr
  simp only [pat, base, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with (rfl | rfl) | henc
  · decide
  · decide
  · exact (enc_row_props x 0 3 r henc).2

/-- Helper: `optMap` indexing. -/
private theorem optMap_getElem {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : optMap f xs = some ys) {i : ℕ} (hi : i < xs.length) :
    ∃ y, f xs[i] = some y ∧ ys[i]'(by rw [optMap_len h]; exact hi) = y := by
  induction xs generalizing ys i with
  | nil => simp at hi
  | cons x xs ih =>
    simp only [optMap] at h
    cases hx : f x <;> cases hxs : optMap f xs <;> simp [hx, hxs] at h
    subst h
    cases i with
    | zero => exact ⟨_, hx, rfl⟩
    | succ i' => exact ih hxs (by simp at hi; omega)

/-- Effect of `ap s [a, N, N + 1] 1 = some s'` on `fromEnd s' 3` and `s'.length`. -/
theorem ap_estep_props {a N : ℕ} (ha1 : 1 ≤ a) {s s' : Row}
    (hap : ap s [a, N, N + 1] 1 = some s') :
    s'.length = s.length ∧
    (3 ≤ s.length → fromEnd s' 3 =
      if fromEnd s 3 < a then fromEnd s 3 else fromEnd s 3 + (N - a)) := by
  unfold ap at hap
  have hcond : ¬ (([a, N, N + 1] : Row).length < 1 + 2 ∨ fromEnd [a, N, N + 1] (1 + 2) = 0) := by
    simp [fromEnd]; omega
  rw [if_neg hcond] at hap
  have hlen : s'.length = s.length := optMap_len hap
  refine ⟨hlen, fun hs3 => ?_⟩
  have hidx : s.length - 3 < s.length := by omega
  obtain ⟨y, hy, hget⟩ := optMap_getElem hap hidx
  have hfe1 : fromEnd s 3 = s[s.length - 3] := by
    unfold fromEnd; rw [List.getD_eq_getElem _ _ hidx]
  have hfe2 : fromEnd s' 3 = y := by
    unfold fromEnd
    have hidx' : s'.length - 3 < s'.length := by omega
    rw [List.getD_eq_getElem _ _ hidx']
    have hcast : s'[s'.length - 3]'hidx' = s'[s.length - 3]'(by rw [hlen]; exact hidx) := by
      congr 1; omega
    rw [hcast, hget]
  rw [hfe2, hfe1]
  unfold apEntry at hy
  have hfe_2 : fromEnd [a, N, N + 1] (1 + 1) = N := by simp [fromEnd]
  have hfe_3 : fromEnd [a, N, N + 1] (1 + 2) = a := by simp [fromEnd]
  have hhd : ([a, N, N + 1] : Row).headD 0 = a := rfl
  rw [hfe_2, hfe_3, hhd] at hy
  by_cases h1 : N < s[s.length - 3]
  · rw [if_pos h1] at hy; cases hy
  · rw [if_neg h1] at hy
    by_cases h2 : s[s.length - 3] < a
    · rw [if_pos h2] at hy; injection hy with hy'; rw [← hy', if_pos h2]
    · rw [if_neg h2, if_neg h2] at hy
      injection hy with hy'
      rw [if_neg h2, ← hy']
      omega

/-- Effect of `ap` on `liveParent` for a row with length `≥ 3`. -/
theorem liveParent_ap_estep {a N : ℕ} (ha1 : 1 ≤ a) {r : Row × ℕ} {s' : Row}
    (hr3 : 3 ≤ r.1.length) (hap : ap r.1 [a, N, N + 1] 1 = some s') :
    liveParent (s', r.2) =
      if liveParent r < a then liveParent r else liveParent r + (N - a) := by
  have ⟨_, hfe⟩ := ap_estep_props ha1 hap
  by_cases h2 : r.2 = 2
  · simp [liveParent, h2, show 0 < a by omega]
  · simp only [liveParent, h2, ↓reduceIte]
    exact hfe hr3

/-- **Anchor lower bound for `Logged` runs on ordinary-forest tapes:**
if `m ≥ 1` and `R = pat live`, then `3 ≤ a` (anchoring at `a ∈ {1, 2}` would copy a `base`
row with step `1` into `enc live 0 3`, where every row has step `2` or `3`). -/
theorem logged_anchor_ge_three {a m : ℕ} {P₀ : Pat} {h : CopyHistory} {live : F}
    (t : Logged a m P₀ h (pat live)) (hm : 1 ≤ m) (hp2 : 2 ≤ P₀.length)
    (ha1 : 1 ≤ a) (ha2 : a ≤ P₀.length) : 3 ≤ a := by
  cases t with
  | zero => omega
  | cons lt hstep tail =>
    rename_i m' Q h'
    by_contra hlt
    have ha_le : a ≤ 2 := by omega
    have hlenQ := estep_length hp2 ha1 ha2 hstep
    have hP_pref : P₀ <+: pat live := logged_prefix (.cons lt hstep tail) hp2 ha1 ha2
    have hQ_pref : Q <+: pat live := logged_prefix tail (by omega) ha1 (by omega)
    -- Extract the first copied row `Q[P₀.length]` from `hstep`
    unfold Estep copied copiedWith at hstep
    have hlen_ne : (P₀ ++ [([a, P₀.length + 1, P₀.length + 2], 1)]).length ≠ 2 := by simp; omega
    have hlast : (P₀ ++ [([a, P₀.length + 1, P₀.length + 2], 1)]).getLast? =
        some ([a, P₀.length + 1, P₀.length + 2], 1) := by simp
    rw [if_neg hlen_ne, hlast] at hstep
    dsimp only at hstep
    have hfe3 : fromEnd [a, P₀.length + 1, P₀.length + 2] (1 + 2) = a := by simp [fromEnd]
    have hfe2 : fromEnd [a, P₀.length + 1, P₀.length + 2] (1 + 1) = P₀.length + 1 := by simp [fromEnd]
    have hcond : ¬ (([a, P₀.length + 1, P₀.length + 2] : Row).length < 1 + 2 ∨
        fromEnd [a, P₀.length + 1, P₀.length + 2] (1 + 2) < 1) := by rw [hfe3]; simp; omega
    rw [if_neg hcond, hfe3, hfe2] at hstep
    cases hopt : optMap (fun r : Row × ℕ =>
        (ap r.1 [a, P₀.length + 1, P₀.length + 2] 1).map (fun s => (s, r.2)))
        (((P₀ ++ [([a, P₀.length + 1, P₀.length + 2], 1)]).drop (a - 1)).take (P₀.length + 1 - a)) with
    | none => rw [hopt] at hstep; simp at hstep
    | some ys =>
      rw [hopt] at hstep
      simp only [Option.map_some, Option.some.injEq] at hstep
      have hdrop : (P₀ ++ [([a, P₀.length + 1, P₀.length + 2], 1)]).dropLast = P₀ := by
        simp [List.dropLast_append_of_ne_nil]
      rw [hdrop] at hstep
      have hsrc_len : 0 < (((P₀ ++ [([a, P₀.length + 1, P₀.length + 2], 1)]).drop (a - 1)).take (P₀.length + 1 - a)).length := by
        simp; omega
      obtain ⟨y, hy, hy0⟩ := optMap_getElem hopt hsrc_len
      have hsrc0 : (((P₀ ++ [([a, P₀.length + 1, P₀.length + 2], 1)]).drop (a - 1)).take (P₀.length + 1 - a))[0]'hsrc_len =
          P₀[a - 1]'(by omega) := by
        simp only [List.getElem_take, List.getElem_drop, Nat.add_zero]
        exact List.getElem_append_left (by omega)
      rw [hsrc0] at hy
      have hPa : P₀[a - 1]'(by omega) = (pat live)[a - 1]'(by
          obtain ⟨rest, hr⟩ := hP_pref; rw [← hr, List.length_append]; omega) := by
        obtain ⟨rest, hr⟩ := hP_pref
        have : (P₀ ++ rest)[a - 1]'(by rw [List.length_append]; omega) = P₀[a - 1]'(by omega) :=
          List.getElem_append_left (by omega)
        simpa [hr] using this.symm
      have hstep1 : (P₀[a - 1]'(by omega)).2 = 1 := by
        rw [hPa]
        have ha_cases : a - 1 = 0 ∨ a - 1 = 1 := by omega
        rcases ha_cases with h0 | h1
        · simp [h0, pat, base]
        · simp [h1, pat, base]
      cases hap : ap (P₀[a - 1]'(by omega)).1 [a, P₀.length + 1, P₀.length + 2] 1 with
      | none => rw [hap] at hy; simp at hy
      | some s' =>
        rw [hap] at hy
        simp only [Option.map_some, Option.some.injEq] at hy
        have hy_step : y.2 = 1 := by rw [← hy, hstep1]
        have hQ_get : Q[P₀.length]'(by omega) = y := by
          subst hstep
          rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self]
          exact hy0
        have hR_get : (pat live)[P₀.length]'(by
            obtain ⟨rest, hr⟩ := hQ_pref; rw [← hr, List.length_append]; omega) = y := by
          obtain ⟨rest, hr⟩ := hQ_pref
          have : (Q ++ rest)[P₀.length]'(by rw [List.length_append]; omega) = Q[P₀.length]'(by omega) :=
            List.getElem_append_left (by omega)
          rw [← hQ_get]; simpa [hr] using this
        have hmem_enc : y ∈ enc live 0 3 := by
          rw [← hR_get]
          have hidx_enc : P₀.length - 2 < (enc live 0 3).length := by
            have : P₀.length < (pat live).length := by
              obtain ⟨rest, hr⟩ := hQ_pref; rw [← hr, List.length_append]; omega
            simp [pat, base] at this; omega
          have : (pat live)[P₀.length]'(by
              obtain ⟨rest, hr⟩ := hQ_pref; rw [← hr, List.length_append]; omega) =
              (enc live 0 3)[P₀.length - 2]'hidx_enc := by
            simp only [pat]
            rw [List.getElem_append_right (by simp [base]; omega)]
            rfl
          rw [this]
          exact List.getElem_mem hidx_enc
        exact (enc_row_props live 0 3 y hmem_enc).1 hy_step

/-- One-step `Estep` live-parent shift law on `TapeParents`. -/
theorem estep_tapeParents {a : ℕ} {P Q : Pat}
    (hp2 : 2 ≤ P.length) (ha3 : 3 ≤ a) (ha2 : a ≤ P.length)
    (hrow3 : ∀ r ∈ P, 3 ≤ r.1.length) (hstep : Estep a P = some Q) :
    (∀ r ∈ Q, 3 ≤ r.1.length) ∧
    (∀ j < P.length + 1 - a,
      (TapeParents Q).getD ((a - 3) + (P.length + 1 - a) + j) 0 =
        let p := (TapeParents P).getD ((a - 3) + j) 0
        if p < a then p else p + (P.length + 1 - a)) := by
  unfold Estep copied copiedWith at hstep
  have hlen_ne : (P ++ [([a, P.length + 1, P.length + 2], 1)]).length ≠ 2 := by simp; omega
  have hlast : (P ++ [([a, P.length + 1, P.length + 2], 1)]).getLast? =
      some ([a, P.length + 1, P.length + 2], 1) := by simp
  rw [if_neg hlen_ne, hlast] at hstep
  dsimp only at hstep
  have hfe3 : fromEnd [a, P.length + 1, P.length + 2] (1 + 2) = a := by simp [fromEnd]
  have hfe2 : fromEnd [a, P.length + 1, P.length + 2] (1 + 1) = P.length + 1 := by simp [fromEnd]
  have hcond : ¬ (([a, P.length + 1, P.length + 2] : Row).length < 1 + 2 ∨
      fromEnd [a, P.length + 1, P.length + 2] (1 + 2) < 1) := by rw [hfe3]; simp; omega
  rw [if_neg hcond, hfe3, hfe2] at hstep
  set src := ((P ++ [([a, P.length + 1, P.length + 2], 1)]).drop (a - 1)).take (P.length + 1 - a)
  cases hopt : optMap (fun r : Row × ℕ =>
      (ap r.1 [a, P.length + 1, P.length + 2] 1).map (fun s => (s, r.2))) src with
  | none => rw [hopt] at hstep; simp at hstep
  | some ys =>
    rw [hopt] at hstep
    simp only [Option.map_some, Option.some.injEq] at hstep
    have hdrop : (P ++ [([a, P.length + 1, P.length + 2], 1)]).dropLast = P := by
      simp [List.dropLast_append_of_ne_nil]
    rw [hdrop] at hstep
    subst hstep
    have hsrc_len : src.length = P.length + 1 - a := by simp [src]; omega
    have hsrc_get : ∀ j (hj : j < src.length), src[j]'hj = P[a - 1 + j]'(by omega) := by
      intro j hj
      simp only [src, List.getElem_take, List.getElem_drop]
      exact List.getElem_append_left (by omega)
    constructor
    · intro r hr
      rcases List.mem_append.mp hr with hp | hys
      · exact hrow3 r hp
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hys
        have hj' : j < src.length := by rw [← optMap_len hopt]; exact hj
        obtain ⟨y, hy, hyj⟩ := optMap_getElem hopt hj'
        rw [hsrc_get j hj'] at hy
        cases hap : ap (P[a - 1 + j]'(by omega)).1 [a, P.length + 1, P.length + 2] 1 with
        | none => rw [hap] at hy; simp at hy
        | some s' =>
          rw [hap] at hy; simp only [Option.map_some, Option.some.injEq] at hy
          rw [hyj, ← hy]
          have h3 := hrow3 _ (List.getElem_mem (by omega : a - 1 + j < P.length))
          rw [(ap_estep_props (by omega) hap).1]
          exact h3
    · intro j hj
      have hj' : j < src.length := by omega
      obtain ⟨y, hy, hyj⟩ := optMap_getElem hopt hj'
      rw [hsrc_get j hj'] at hy
      cases hap : ap (P[a - 1 + j]'(by omega)).1 [a, P.length + 1, P.length + 2] 1 with
      | none => rw [hap] at hy; simp at hy
      | some s' =>
        rw [hap] at hy; simp only [Option.map_some, Option.some.injEq] at hy
        have h3 := hrow3 _ (List.getElem_mem (by omega : a - 1 + j < P.length))
        have hlp := liveParent_ap_estep (by omega) h3 hap
        have hys_len : ys.length = P.length + 1 - a := by rw [optMap_len hopt, hsrc_len]
        have hQ_idx : (a - 3) + (P.length + 1 - a) + j < (TapeParents (P ++ ys)).length := by
          simp [TapeParents, hys_len]; omega
        have hP_idx : (a - 3) + j < (TapeParents P).length := by
          simp [TapeParents]; omega
        have hgetQ : (TapeParents (P ++ ys)).getD ((a - 3) + (P.length + 1 - a) + j) 0 =
            liveParent (s', (P[a - 1 + j]'(by omega)).2) := by
          rw [List.getD_eq_getElem _ _ hQ_idx]
          simp only [TapeParents, List.getElem_map, List.getElem_drop]
          have hpos : 2 + ((a - 3) + (P.length + 1 - a) + j) = P.length + j := by omega
          have hcast : (P ++ ys)[2 + ((a - 3) + (P.length + 1 - a) + j)]'(by simp [hys_len]; omega) =
              (P ++ ys)[P.length + j]'(by simp [hys_len]; omega) := by congr 1
          rw [hcast, List.getElem_append_right (by omega)]
          simp only [Nat.add_sub_cancel_left]
          rw [hyj, ← hy]
        have hgetP : (TapeParents P).getD ((a - 3) + j) 0 = liveParent (P[a - 1 + j]'(by omega)) := by
          rw [List.getD_eq_getElem _ _ hP_idx]
          simp only [TapeParents, List.getElem_map, List.getElem_drop]
          congr 2; omega
        rw [hgetQ, hgetP, hlp]

/-- **Exact multi-step `Logged` tape live-parent law:** for any `Logged a m P₀ h R` with
`3 ≤ a ≤ P₀.length` and every row of `P₀` having length `≥ 3`, writing `w = P₀.length + 1 - a`:
for every block `0 ≤ t < 2 ^ m` and offset `0 ≤ j < w`,
`(TapeParents R).getD ((a - 3) + j + t * w) 0 = if p₀ < a then p₀ else p₀ + t * w`,
where `p₀ = (TapeParents P₀).getD ((a - 3) + j) 0`. -/
theorem logged_tapeParents_eq {a m : ℕ} {P₀ R : Pat} {h : CopyHistory}
    (t_run : Logged a m P₀ h R) (hp2 : 2 ≤ P₀.length) (ha3 : 3 ≤ a) (ha2 : a ≤ P₀.length)
    (hrow3 : ∀ r ∈ P₀, 3 ≤ r.1.length) :
    let w := P₀.length + 1 - a
    ∀ t < 2 ^ m, ∀ j < w,
      (TapeParents R).getD ((a - 3) + j + t * w) 0 =
        let p₀ := (TapeParents P₀).getD ((a - 3) + j) 0
        if p₀ < a then p₀ else p₀ + t * w := by
  induction t_run with
  | zero P =>
    intro w t ht j hj
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    simp
  | @cons m' P Q R h' lt hstep tail ih =>
    intro w t ht j hj
    have hlenQ := estep_length hp2 (by omega) ha2 hstep
    obtain ⟨hrowQ, htpQ⟩ := estep_tapeParents hp2 ha3 ha2 hrow3 hstep
    have hwQ : Q.length + 1 - a = 2 * w := by dsimp [w]; omega
    let q := t / 2
    let rem := t % 2
    have hq_lt : q < 2 ^ m' := by
      have : t < 2 * 2 ^ m' := by rwa [pow_succ, mul_comm] at ht
      exact Nat.div_lt_of_lt_mul (by omega)
    have hrem : rem = 0 ∨ rem = 1 := by omega
    have ht_eq : t = 2 * q + rem := by omega
    have hidx_eq : (a - 3) + j + t * w = (a - 3) + (rem * w + j) + q * (Q.length + 1 - a) := by
      rw [hwQ, ht_eq]; ring
    rw [hidx_eq]
    have hih := ih (by omega) (by omega) hrowQ q hq_lt (rem * w + j) (by rw [hwQ]; rcases hrem with hr | hr <;> simp [hr] <;> omega)
    rw [hih, hwQ]
    have hP_pref : P <+: Q := logged_prefix (.cons lt hstep (.zero Q)) hp2 (by omega) ha2
    rcases hrem with hr | hr
    · -- `rem = 0`: `TapeParents Q` agrees with `TapeParents P` at `(a - 3) + j`
      rw [hr, Nat.zero_mul, Nat.zero_add]
      have hPQ_tp : (TapeParents Q).getD ((a - 3) + j) 0 = (TapeParents P).getD ((a - 3) + j) 0 := by
        obtain ⟨rest, hrest⟩ := hP_pref
        have hltP : (a - 3) + j < (TapeParents P).length := by simp [TapeParents]; dsimp [w] at hj; omega
        have hltQ : (a - 3) + j < (TapeParents Q).length := by simp [TapeParents]; dsimp [w] at hj; omega
        rw [List.getD_eq_getElem _ _ hltQ, List.getD_eq_getElem _ _ hltP]
        simp only [TapeParents, List.getElem_map, List.getElem_drop]
        have : (P ++ rest)[2 + ((a - 3) + j)]'(by rw [List.length_append]; dsimp [w] at hj; omega) =
            P[2 + ((a - 3) + j)]'(by dsimp [w] at hj; omega) :=
          List.getElem_append_left (by dsimp [w] at hj; omega)
        simpa [hrest] using congrArg liveParent this
      rw [hPQ_tp]
      dsimp only
      split_ifs with hpa
      · rfl
      · rw [ht_eq, hr, Nat.add_zero]; ring
    · -- `rem = 1`: use `htpQ` at offset `j`
      rw [hr, Nat.one_mul]
      have hidx_q : (a - 3) + (w + j) = (a - 3) + (P.length + 1 - a) + j := by dsimp [w]; omega
      rw [hidx_q, htpQ j hj]
      dsimp only
      by_cases hpa : (TapeParents P).getD ((a - 3) + j) 0 < a
      · simp only [hpa, ↓reduceIte]
      · have hge : ¬ ((TapeParents P).getD ((a - 3) + j) 0 + (P.length + 1 - a) < a) := by omega
        simp only [hpa, hge, ↓reduceIte]
        have hw_eq : P.length + 1 - a = w := rfl
        rw [hw_eq, ht_eq, hr]; ring

/-! ### 4. Color-Preserving `GTree` Embeddings, `LoggedFull`, and WQO + Rank Monotonicity -/

/-- Forget labels of a `GTree c Empty` to an ordinary forest `F`. -/
def ofGTreeCol {c : ℕ} : GTree c Empty → F
  | .leaf q => Empty.elim q
  | .node _ cs => unit (ofGForestCol cs)
where
  ofGForestCol {c : ℕ} : List (GTree c Empty) → F
    | [] => .nil
    | t :: ts => append (ofGTreeCol t) (ofGForestCol ts)

abbrev ofGForestCol {c : ℕ} (L : List (GTree c Empty)) : F := ofGTreeCol.ofGForestCol L

@[simp] theorem ofGTreeCol_node {c : ℕ} (l : Fin c) (cs : List (GTree c Empty)) :
    ofGTreeCol (.node l cs) = unit (ofGForestCol cs) := rfl
@[simp] theorem ofGForestCol_nil {c : ℕ} : ofGForestCol (c := c) [] = .nil := rfl
@[simp] theorem ofGForestCol_cons {c : ℕ} (t : GTree c Empty) (ts : List (GTree c Empty)) :
    ofGForestCol (t :: ts) = append (ofGTreeCol t) (ofGForestCol ts) := rfl

/-- Preorder list of `Fin c` colors of a `GTree c Empty` / forest. -/
def treeColors {c : ℕ} : GTree c Empty → List (Fin c)
  | .leaf q => Empty.elim q
  | .node l cs => l :: forestColors cs
where
  forestColors {c : ℕ} : List (GTree c Empty) → List (Fin c)
    | [] => []
    | t :: ts => treeColors t ++ forestColors ts

abbrev forestColors {c : ℕ} (L : List (GTree c Empty)) : List (Fin c) := treeColors.forestColors L

@[simp] theorem treeColors_node {c : ℕ} (l : Fin c) (cs : List (GTree c Empty)) :
    treeColors (.node l cs) = l :: forestColors cs := rfl
@[simp] theorem forestColors_nil {c : ℕ} : forestColors (c := c) [] = [] := rfl
@[simp] theorem forestColors_cons {c : ℕ} (t : GTree c Empty) (ts : List (GTree c Empty)) :
    forestColors (t :: ts) = treeColors t ++ forestColors ts := rfl

theorem treeColors_length {c : ℕ} : ∀ t : GTree c Empty, (treeColors t).length = size (ofGTreeCol t)
  | .leaf q => Empty.elim q
  | .node _ cs => by simp [size, forestColors_length cs]
where
  forestColors_length {c : ℕ} : ∀ L : List (GTree c Empty),
      (forestColors L).length = size (ofGForestCol L)
    | [] => rfl
    | t :: ts => by simp [DoubleTreeLiveParentWqo.size_append, treeColors_length t, forestColors_length ts]

/-- Convert an ordinary forest `x : F` into a `Fin c`-colored `GTree c Empty` forest,
labeling node `i` (0-based DFS) by `col (off + i)`. -/
def forestToGForestCol {c : ℕ} (col : ℕ → Fin c) (off : ℕ) : F → List (GTree c Empty)
  | .nil => []
  | .snoc i k =>
      forestToGForestCol col off i ++
        [.node (col (off + size i)) (forestToGForestCol col (off + size i + 1) k)]

theorem ofGForestCol_append {c : ℕ} (L₁ L₂ : List (GTree c Empty)) :
    ofGForestCol (L₁ ++ L₂) = append (ofGForestCol L₁) (ofGForestCol L₂) := by
  induction L₁ with
  | nil => simp [append, DoubleTreeLiveParentWqo.fapp_nil_left]
  | cons t ts ih => simp [append, ih, DoubleTreeLiveParentWqo.fapp_assoc]

theorem forestColors_append {c : ℕ} (L₁ L₂ : List (GTree c Empty)) :
    forestColors (L₁ ++ L₂) = forestColors L₁ ++ forestColors L₂ := by
  induction L₁ with
  | nil => rfl
  | cons t ts ih => simp [ih, List.append_assoc]

theorem ofGForestCol_forestToGForestCol {c : ℕ} (col : ℕ → Fin c) :
    ∀ (x : F) (off : ℕ), ofGForestCol (forestToGForestCol col off x) = x
  | .nil, _ => rfl
  | .snoc i k, off => by
      simp [forestToGForestCol, ofGForestCol_append, ofGForestCol_forestToGForestCol col i,
        ofGForestCol_forestToGForestCol col k, append, unit, fapp]

theorem forestColors_forestToGForestCol {c : ℕ} (col : ℕ → Fin c) (d : Fin c) :
    ∀ (x : F) (off i : ℕ), i < size x →
      (forestColors (forestToGForestCol col off x)).getD i d = col (off + i)
  | .nil, _, i, hi => by simp [size] at hi
  | .snoc a b, off, i, hi => by
      simp only [size] at hi
      simp only [forestToGForestCol, forestColors_append, forestColors_cons, treeColors_node,
        forestColors_nil, List.append_nil]
      have hlen_a : (forestColors (forestToGForestCol col off a)).length = size a := by
        rw [treeColors_length.forestColors_length, ofGForestCol_forestToGForestCol]
      rcases lt_trichotomy i (size a) with hlt | rfl | hgt
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact forestColors_forestToGForestCol col d a off i hlt
      · rw [List.getD_append_right _ _ _ _ (by omega), hlen_a, Nat.sub_self]
        rfl
      · rw [List.getD_append_right _ _ _ _ (by omega), hlen_a]
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : i - size a ≠ 0) with ⟨m, hm⟩
        rw [hm, List.getD_cons_succ]
        have hm_eq : m = i - size a - 1 := by omega
        rw [hm_eq, forestColors_forestToGForestCol col d b (off + size a + 1) _ (by omega)]
        congr 1; omega

private theorem liveAnc_lt' {P : List ℕ} {s i j : ℕ}
    (h : DoubleTreeLiveParentWqo.LiveAnc P s i j) : i < j := by
  induction h with
  | single e => exact e.1
  | tail _ e ih => exact lt_trans ih e.1

/-- Color-preserving `TagPos`: a strictly increasing live-parent embedding preserving `Fin c` colors. -/
def ColorTagPos {c : ℕ} (x y : F) (col₁ col₂ : ℕ → Fin c) : Prop :=
  ∀ p₁ j₁ p₂ j₂ : ℕ, p₁ < j₁ → p₂ < j₂ →
    ∃ g : ℕ → ℕ,
      (∀ i < size x, g i < size y) ∧
      (∀ i j, i < j → j < size x → g i < g j) ∧
      (∀ i j, i < size x → j < size x →
        DoubleTreeLiveParentWqo.LiveAnc (DoubleTreeLiveParentWqo.tags x p₁ j₁) j₁ i j →
          DoubleTreeLiveParentWqo.LiveAnc (DoubleTreeLiveParentWqo.tags y p₂ j₂) j₂ (g i) (g j)) ∧
      (∀ i < size x, col₁ i = col₂ (g i))

theorem colorTagPos_append_left {c : ℕ} {x y z : F} {col₁ col₂ : ℕ → Fin c}
    (h : ColorTagPos x y col₁ (fun i => col₂ (size z + i))) :
    ColorTagPos x (append z y) col₁ col₂ := by
  intro p₁ j₁ p₂ j₂ h1 h2
  obtain ⟨g, hlt, hsm, hanc, hcol⟩ := h p₁ j₁ p₂ (j₂ + size z) h1 (by omega)
  refine ⟨fun i => size z + g i,
    fun i hi => by dsimp only; rw [DoubleTreeLiveParentWqo.size_append]; have := hlt i hi; omega,
    fun i j hij hj => by dsimp only; have := hsm i j hij hj; omega,
    fun i j hi hj ha => DoubleTreeLiveParentWqo.liveAnc_append_right (hanc i j hi hj ha),
    fun i hi => hcol i hi⟩

theorem colorTagPos_append_right {c : ℕ} {x y z : F} {col₁ col₂ : ℕ → Fin c}
    (h : ColorTagPos x y col₁ col₂) :
    ColorTagPos x (append y z) col₁ col₂ := by
  intro p₁ j₁ p₂ j₂ h1 h2
  obtain ⟨g, hlt, hsm, hanc, hcol⟩ := h p₁ j₁ p₂ j₂ h1 h2
  refine ⟨g,
    fun i hi => by rw [DoubleTreeLiveParentWqo.size_append]; have := hlt i hi; omega,
    hsm,
    fun i j hi hj ha => DoubleTreeLiveParentWqo.liveAnc_append_left (hanc i j hi hj ha),
    hcol⟩

theorem colorTagPos_hide {c : ℕ} {x k : F} {col₁ col₂ : ℕ → Fin c}
    (h : ColorTagPos x k col₁ (fun i => col₂ (i + 1))) :
    ColorTagPos x (unit k) col₁ col₂ := by
  intro p₁ j₁ p₂ j₂ h1 h2
  obtain ⟨g, hlt, hsm, hanc, hcol⟩ := h p₁ j₁ j₂ (j₂ + 1) h1 (by omega)
  refine ⟨fun i => g i + 1,
    fun i hi => by dsimp only; simp [size]; exact hlt i hi,
    fun i j hij hj => by dsimp only; have := hsm i j hij hj; omega,
    fun i j hi hj ha => DoubleTreeLiveParentWqo.liveAnc_unit_succ (hanc i j hi hj ha),
    fun i hi => hcol i hi⟩

theorem colorTagPos_join {c : ℕ} {x₁ x₂ y₁ y₂ : F} {col₁ col₂ : ℕ → Fin c}
    (h1 : ColorTagPos x₁ y₁ col₁ col₂)
    (h2 : ColorTagPos x₂ y₂ (fun i => col₁ (size x₁ + i)) (fun i => col₂ (size y₁ + i))) :
    ColorTagPos (append x₁ x₂) (append y₁ y₂) col₁ col₂ := by
  intro p₁ j₁ p₂ j₂ hp1 hp2
  obtain ⟨g₁, hlt₁, hsm₁, hanc₁, hcol₁⟩ := h1 p₁ j₁ p₂ j₂ hp1 hp2
  obtain ⟨g₂, hlt₂, hsm₂, hanc₂, hcol₂⟩ :=
    h2 p₁ (j₁ + size x₁) p₂ (j₂ + size y₁) (by omega) (by omega)
  let g : ℕ → ℕ := fun i => if i < size x₁ then g₁ i else size y₁ + g₂ (i - size x₁)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [DoubleTreeLiveParentWqo.size_append] at hi ⊢
    dsimp [g]
    split_ifs with hix
    · have := hlt₁ i hix; omega
    · have := hlt₂ (i - size x₁) (by omega); omega
  · intro i j hij hj
    rw [DoubleTreeLiveParentWqo.size_append] at hj
    dsimp [g]
    split_ifs with hi1 hj1 hj1
    · exact hsm₁ i j hij hj1
    · have := hlt₁ i hi1; omega
    · omega
    · have := hsm₂ (i - size x₁) (j - size x₁) (by omega) (by omega); omega
  · intro i j hi hj ha
    rw [DoubleTreeLiveParentWqo.size_append] at hi hj
    rcases DoubleTreeLiveParentWqo.liveAnc_append_split hp1 ha with ⟨hi1, hj1, h1'⟩ | ⟨hi2, hj2, h2'⟩
    · dsimp [g]; rw [if_pos hi1, if_pos hj1]
      exact DoubleTreeLiveParentWqo.liveAnc_append_left (hanc₁ i j hi1 hj1 h1')
    · dsimp [g]; rw [if_neg (by omega), if_neg (by omega)]
      exact DoubleTreeLiveParentWqo.liveAnc_append_right (hanc₂ (i - size x₁) (j - size x₁) (by omega) (by omega) h2')
  · intro i hi
    rw [DoubleTreeLiveParentWqo.size_append] at hi
    dsimp [g]
    split_ifs with hix
    · exact hcol₁ i hix
    · have h := hcol₂ (i - size x₁) (by omega)
      have heq : size x₁ + (i - size x₁) = i := by omega
      simpa only [heq] using h

theorem colorTagPos_match {c : ℕ} {c₁ c₂ : F} {col₁ col₂ : ℕ → Fin c}
    (hroot : col₁ 0 = col₂ 0)
    (h : ColorTagPos c₁ c₂ (fun i => col₁ (i + 1)) (fun i => col₂ (i + 1))) :
    ColorTagPos (unit c₁) (unit c₂) col₁ col₂ := by
  intro p₁ j₁ p₂ j₂ hp1 hp2
  obtain ⟨g₀, hlt, hsm, hanc, hcol⟩ := h j₁ (j₁ + 1) j₂ (j₂ + 1) (by omega) (by omega)
  let g : ℕ → ℕ := fun i => match i with | 0 => 0 | n + 1 => g₀ n + 1
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => simp [g, size]
    | succ n => simp [size] at hi ⊢; exact hlt n hi
  · intro i j hij hj
    cases i with
    | zero => cases j with | zero => omega | succ m => simp [g]
    | succ n => cases j with | zero => omega | succ m =>
      simp [size] at hj; simp [g]; exact hsm n m (by omega) hj
  · intro i j hi hj ha
    cases i with
    | zero => cases j with
      | zero => exact absurd (liveAnc_lt' ha) (by omega)
      | succ m =>
        simp [size] at hj
        simp [g]
        exact DoubleTreeLiveParentWqo.liveAnc_unit_root c₂ p₂ j₂ (g₀ m) (hlt m hj)
    | succ n => cases j with
      | zero => exact absurd (liveAnc_lt' ha) (by omega)
      | succ m =>
        simp [size] at hi hj
        simp [g]
        exact DoubleTreeLiveParentWqo.liveAnc_unit_succ (hanc n m hi hj (DoubleTreeLiveParentWqo.liveAnc_unit_tail ha))
  · intro i hi
    cases i with
    | zero => exact hroot
    | succ n => simp [size] at hi; exact hcol n hi

theorem colorTagPos_congr {c : ℕ} {x y : F} {col₁ col₁' col₂ col₂' : ℕ → Fin c}
    (h1 : ∀ i < size x, col₁ i = col₁' i) (h2 : ∀ i < size y, col₂ i = col₂' i)
    (h : ColorTagPos x y col₁ col₂) : ColorTagPos x y col₁' col₂' := by
  intro p₁ j₁ p₂ j₂ hp1 hp2
  obtain ⟨g, hlt, hsm, hanc, hcol⟩ := h p₁ j₁ p₂ j₂ hp1 hp2
  exact ⟨g, hlt, hsm, hanc, fun i hi => by rw [← h1 i hi, hcol i hi, h2 (g i) (hlt i hi)]⟩

theorem gEmb_implies_colorTagPos {c : ℕ} (d : Fin c) {t₁ t₂ : GTree c Empty}
    (h : GEmb Empty.elim t₁ t₂) :
    ColorTagPos (ofGTreeCol t₁) (ofGTreeCol t₂)
      (fun i => (treeColors t₁).getD i d) (fun i => (treeColors t₂).getD i d) := by
  have aux : ∀ n (t₁ t₂ : GTree c Empty), t₂.size ≤ n → GEmb Empty.elim t₁ t₂ →
      ColorTagPos (ofGTreeCol t₁) (ofGTreeCol t₂)
        (fun i => (treeColors t₁).getD i d) (fun i => (treeColors t₂).getD i d) := by
    intro n
    induction n with
    | zero => intro _ t₂ ht _; exact absurd t₂.size_pos (by omega)
    | succ n ih =>
      intro t₁ t₂ ht₂ hemb
      cases hemb with
      | @leaf q₁ _ _ => exact Empty.elim q₁
      | @diveLeaf q _ _ _ _ _ => exact Empty.elim q
      | @diveNode l₁ l₂ cs₁ cs₂ child _ hmem hsub =>
        have hcsz := GTree.size_lt_node_of_mem (l := l₂) hmem
        have hrec := ih _ child (by omega) hsub
        rw [ofGTreeCol_node, treeColors_node]
        apply colorTagPos_hide
        -- Embed `ofGTreeCol child` into `ofGForestCol cs₂` preserving colors
        have hmem_emb : ∀ (L : List (GTree c Empty)), child ∈ L →
            ColorTagPos (ofGTreeCol (.node l₁ cs₁)) (ofGForestCol L)
              (fun i => (treeColors (.node l₁ cs₁)).getD i d)
              (fun i => (forestColors L).getD i d) := by
          intro L hL
          induction L with
          | nil => cases hL
          | cons a as ihL =>
            rw [ofGForestCol_cons, forestColors_cons]
            rcases List.mem_cons.mp hL with rfl | htl
            · refine colorTagPos_append_right (colorTagPos_congr (fun _ _ => rfl) (fun i hi => ?_) hrec)
              rw [List.getD_append _ _ _ _ (by rw [treeColors_length]; exact hi)]
            · refine colorTagPos_append_left (colorTagPos_congr (fun _ _ => rfl) (fun i hi => ?_) (ihL htl))
              rw [List.getD_append_right _ _ _ _ (by rw [treeColors_length]; omega),
                treeColors_length, Nat.add_sub_cancel_left]
        exact colorTagPos_congr (fun _ _ => rfl) (fun _ _ => rfl) (hmem_emb cs₂ hmem)
      | @matchNode l cs₁ cs₂ hsub =>
        have hlist : ∀ (xs ys : List (GTree c Empty)),
            (∀ y ∈ ys, y.size ≤ n) →
            List.SublistForall₂ (GEmb Empty.elim) xs ys →
            ColorTagPos (ofGForestCol xs) (ofGForestCol ys)
              (fun i => (forestColors xs).getD i d) (fun i => (forestColors ys).getD i d) := by
          intro xs ys hysz hsf
          induction hsf with
          | nil =>
            intro _ _ _ _ _ _
            exact ⟨id, fun _ hi => by simp [size] at hi, fun _ _ _ hj => by simp [size] at hj,
              fun _ _ hi => by simp [size] at hi, fun _ hi => by simp [size] at hi⟩
          | cons hab _ ihsf =>
            rw [ofGForestCol_cons, ofGForestCol_cons, forestColors_cons, forestColors_cons]
            have h1 := ih _ _ (hysz _ List.mem_cons_self) hab
            have h2 := ihsf (fun y hy => hysz y (List.mem_cons_of_mem _ hy))
            refine colorTagPos_join
              (colorTagPos_congr
                (fun i hi => (List.getD_append _ _ _ _ (by rw [treeColors_length]; exact hi)).symm)
                (fun i hi => (List.getD_append _ _ _ _ (by rw [treeColors_length]; exact hi)).symm) h1)
              (colorTagPos_congr
                (fun i hi => by
                  rw [List.getD_append_right _ _ _ _ (by rw [treeColors_length]; omega),
                    treeColors_length, Nat.add_sub_cancel_left])
                (fun i hi => by
                  rw [List.getD_append_right _ _ _ _ (by rw [treeColors_length]; omega),
                    treeColors_length, Nat.add_sub_cancel_left]) h2)
          | cons_right _ ihsf =>
            rename_i b bs
            rw [ofGForestCol_cons, forestColors_cons]
            have h2 := ihsf (fun y hy => hysz y (List.mem_cons_of_mem _ hy))
            exact colorTagPos_append_left (colorTagPos_congr (fun _ _ => rfl)
              (fun i hi => by
                rw [List.getD_append_right _ _ _ _ (by rw [treeColors_length]; omega),
                  treeColors_length, Nat.add_sub_cancel_left]) h2)
        have hcs := hlist cs₁ cs₂ (fun y hy => by
          have := GTree.size_lt_node_of_mem (l := l) hy; omega) hsub
        rw [ofGTreeCol_node, ofGTreeCol_node, treeColors_node, treeColors_node]
        exact colorTagPos_match rfl hcs
  exact aux t₂.size t₁ t₂ le_rfl h

theorem gForest_emb_implies_colorTagPos {c : ℕ} (d : Fin c) {L₁ L₂ : List (GTree c Empty)}
    (h : List.SublistForall₂ (GEmb Empty.elim) L₁ L₂) :
    ColorTagPos (ofGForestCol L₁) (ofGForestCol L₂)
      (fun i => (forestColors L₁).getD i d) (fun i => (forestColors L₂).getD i d) := by
  induction h with
  | nil =>
    intro _ _ _ _ _ _
    exact ⟨id, fun _ hi => by simp [size] at hi, fun _ _ _ hj => by simp [size] at hj,
      fun _ _ hi => by simp [size] at hi, fun _ hi => by simp [size] at hi⟩
  | cons hab _ ih =>
    rw [ofGForestCol_cons, ofGForestCol_cons, forestColors_cons, forestColors_cons]
    refine colorTagPos_join
      (colorTagPos_congr
        (fun i hi => (List.getD_append _ _ _ _ (by rw [treeColors_length]; exact hi)).symm)
        (fun i hi => (List.getD_append _ _ _ _ (by rw [treeColors_length]; exact hi)).symm)
        (gEmb_implies_colorTagPos d hab))
      (colorTagPos_congr
        (fun i hi => by
          rw [List.getD_append_right _ _ _ _ (by rw [treeColors_length]; omega),
            treeColors_length, Nat.add_sub_cancel_left])
        (fun i hi => by
          rw [List.getD_append_right _ _ _ _ (by rw [treeColors_length]; omega),
            treeColors_length, Nat.add_sub_cancel_left]) ih)
  | cons_right _ ih =>
    rename_i b bs
    rw [ofGForestCol_cons, forestColors_cons]
    exact colorTagPos_append_left (colorTagPos_congr (fun _ _ => rfl)
      (fun i hi => by
        rw [List.getD_append_right _ _ _ _ (by rw [treeColors_length]; omega),
          treeColors_length, Nat.add_sub_cancel_left]) ih)

/-! ### 4b. Lifting `RawPositive` Across `Logged` Copy Blocks -/

/-- Lifted raw-row map `g` from `R₁` to `R₂` induced by a base embedding `g₀` on `P₀₁ → P₀₂`. -/
def liftTapeMap (a₁ w₁ w₂ : ℕ) (g₀ : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < a₁ - 3 then g₀ i
  else
    let j := (i - (a₁ - 3)) % w₁
    let t := (i - (a₁ - 3)) / w₁
    g₀ ((a₁ - 3) + j) + t * w₂

theorem liftTapeMap_lt {a₁ w₁ w₂ : ℕ} {g₀ : ℕ → ℕ} {i : ℕ} (hi : i < a₁ - 3) :
    liftTapeMap a₁ w₁ w₂ g₀ i = g₀ i := by
  simp [liftTapeMap, hi]

theorem liftTapeMap_block {a₁ w₁ w₂ : ℕ} (hw₁ : 0 < w₁) {g₀ : ℕ → ℕ} {j t : ℕ} (hj : j < w₁) :
    liftTapeMap a₁ w₁ w₂ g₀ ((a₁ - 3) + j + t * w₁) = g₀ ((a₁ - 3) + j) + t * w₂ := by
  have hge : ¬ ((a₁ - 3) + j + t * w₁ < a₁ - 3) := by omega
  simp only [liftTapeMap, hge, ↓reduceIte]
  have hsub : (a₁ - 3) + j + t * w₁ - (a₁ - 3) = j + t * w₁ := by omega
  rw [hsub, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj,
    Nat.add_mul_div_right _ _ hw₁, Nat.div_eq_of_lt hj, Nat.zero_add]

private theorem tapeParents_prefix_getD {P R : Pat} (hpref : P <+: R) {i : ℕ}
    (hi : i < (TapeParents P).length) :
    (TapeParents R).getD i 0 = (TapeParents P).getD i 0 := by
  obtain ⟨rest, rfl⟩ := hpref
  have hiR : i < (TapeParents (P ++ rest)).length := by simp [TapeParents] at hi ⊢; omega
  rw [List.getD_eq_getElem _ _ hiR, List.getD_eq_getElem _ _ hi]
  simp only [TapeParents, List.getElem_map, List.getElem_drop]
  have hltP : 2 + i < P.length := by simp [TapeParents] at hi; omega
  rw [List.getElem_append_left hltP]

private theorem liveAnc_lt {ps : List ℕ} {base u v : ℕ}
    (h : LiveAnc ps base u v) : u < v := by
  induction h with
  | single e => exact e.1
  | tail _ e ih => exact lt_trans ih e.1

private theorem liveAnc_prefix {P R : Pat} (hpref : P <+: R) {u v : ℕ}
    (h : LiveAnc (TapeParents P) 3 u v) : LiveAnc (TapeParents R) 3 u v := by
  obtain ⟨rest, hrest⟩ := hpref
  have hlen : (TapeParents P).length ≤ (TapeParents R).length := by
    rw [← hrest]; simp [TapeParents]; omega
  refine h.lift id (fun a b e => ?_)
  refine ⟨e.1, lt_of_lt_of_le e.2.1 hlen, ?_⟩
  dsimp only [id]
  rw [tapeParents_prefix_getD ⟨rest, hrest⟩ e.2.1]
  exact e.2.2

/-- **Main Live-Parent Lifting Lemma:** Given two `Logged` runs `R₁, R₂` (`3 ≤ aᵢ ≤ P₀ᵢ.length`,
`m₁ ≤ m₂`, rows length `≥ 3`) and a `RawPositive P₀₁ P₀₂ g₀` fixing the anchor
`g₀ (a₁ - 3) = a₂ - 3`, `liftTapeMap a₁ w₁ w₂ g₀` is `RawPositive R₁ R₂` and matches
`loggedRawMap` on every row `i < (TapeParents R₁).length`. -/
theorem logged_rawPositive_lift
    {a₁ m₁ a₂ m₂ : ℕ} {P₀₁ R₁ P₀₂ R₂ : Pat} {h₁ h₂ : CopyHistory}
    (t₁ : Logged a₁ m₁ P₀₁ h₁ R₁) (t₂ : Logged a₂ m₂ P₀₂ h₂ R₂)
    (hm : m₁ ≤ m₂)
    (hp₁ : 2 ≤ P₀₁.length) (ha₁3 : 3 ≤ a₁) (ha₁2 : a₁ ≤ P₀₁.length)
    (hp₂ : 2 ≤ P₀₂.length) (ha₂3 : 3 ≤ a₂) (ha₂2 : a₂ ≤ P₀₂.length)
    (hrow₁ : ∀ r ∈ P₀₁, 3 ≤ r.1.length) (hrow₂ : ∀ r ∈ P₀₂, 3 ≤ r.1.length)
    {g₀ : ℕ → ℕ}
    (hg₀ : RawPositive P₀₁ P₀₂ g₀)
    (hanchor : g₀ (a₁ - 3) = a₂ - 3) :
    let w₁ := P₀₁.length + 1 - a₁
    let w₂ := P₀₂.length + 1 - a₂
    let g := liftTapeMap a₁ w₁ w₂ g₀
    let ψ : ℕ → ℕ := fun x => if x < 3 then x else g₀ (x - 3) + 3
    let φ : ℕ → ℕ := fun r => if r < w₁ then g₀ (a₁ + r - 3) + 3 - a₂ else w₂
    RawPositive R₁ R₂ g ∧
    (∀ i < (TapeParents R₁).length, g i + 3 = loggedRawMap a₁ w₁ a₂ w₂ ψ φ (i + 3)) := by
  intro w₁ w₂ g ψ φ
  have hw₁ : 0 < w₁ := by dsimp [w₁]; omega
  have hw₂ : 0 < w₂ := by dsimp [w₂]; omega
  have hpow : 2 ^ m₁ ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by decide) hm
  have hlenR₁ := (logged_hist_eq t₁ hp₁ (by omega) ha₁2).2
  have hlenR₂ := (logged_hist_eq t₂ hp₂ (by omega) ha₂2).2
  have htp₁ : (TapeParents R₁).length = (a₁ - 3) + 2 ^ m₁ * w₁ := by
    simp only [TapeParents, List.length_map, List.length_drop]; dsimp [w₁]; omega
  have htp₂ : (TapeParents R₂).length = (a₂ - 3) + 2 ^ m₂ * w₂ := by
    simp only [TapeParents, List.length_map, List.length_drop]; dsimp [w₂]; omega
  have htpP₁ : (TapeParents P₀₁).length = (a₁ - 3) + w₁ := by
    simp only [TapeParents, List.length_map, List.length_drop]; dsimp [w₁]; omega
  have htpP₂ : (TapeParents P₀₂).length = (a₂ - 3) + w₂ := by
    simp only [TapeParents, List.length_map, List.length_drop]; dsimp [w₂]; omega
  have hpref₁ : P₀₁ <+: R₁ := logged_prefix t₁ hp₁ (by omega) ha₁2
  have hpref₂ : P₀₂ <+: R₂ := logged_prefix t₂ hp₂ (by omega) ha₂2
  have hshift₁ := logged_tapeParents_eq t₁ hp₁ ha₁3 ha₁2 hrow₁
  have hshift₂ := logged_tapeParents_eq t₂ hp₂ ha₂3 ha₂2 hrow₂
  -- Helper: `g₀` preserves `< a - 3` and `≥ a - 3`
  have hg₀_lt_a : ∀ i < a₁ - 3, g₀ i < a₂ - 3 := by
    intro i hi
    have := hg₀.2.1 i (a₁ - 3) hi (by omega)
    omega
  have hg₀_ge_a : ∀ i, a₁ - 3 ≤ i → i < (TapeParents P₀₁).length →
      a₂ - 3 ≤ g₀ i ∧ g₀ i < (a₂ - 3) + w₂ := by
    intro i hi1 hi2
    have hlt := hg₀.1 i hi2
    rcases eq_or_lt_of_le hi1 with rfl | hgt
    · rw [hanchor]; omega
    · have := hg₀.2.1 (a₁ - 3) i hgt hi2
      omega
  -- Helper: shift a `LiveAnc` path in `P₀₂` to a `LiveAnc` path in `R₂` at block `t < 2 ^ m₂`
  have hlift_path : ∀ (t : ℕ) (ht : t < 2 ^ m₂) (u v : ℕ),
      LiveAnc (TapeParents P₀₂) 3 u v →
      (a₂ - 3 ≤ v ∧ v < (a₂ - 3) + w₂) →
      (u < a₂ - 3 → LiveAnc (TapeParents R₂) 3 u (v + t * w₂)) ∧
      (a₂ - 3 ≤ u → LiveAnc (TapeParents R₂) 3 (u + t * w₂) (v + t * w₂)) := by
    intro t ht u v huv
    have htw_le : t * w₂ + w₂ ≤ 2 ^ m₂ * w₂ := by
      have := Nat.mul_le_mul_right w₂ (Nat.succ_le_of_lt ht)
      simpa [Nat.succ_mul] using this
    induction huv with
    | @single w e =>
      intro hv
      obtain ⟨huw, hwl, hget⟩ := e
      have hge_edge : a₂ - 3 ≤ w := hv.1
      have hlt_edge : w < (a₂ - 3) + w₂ := hv.2
      have hw_j : w - (a₂ - 3) < w₂ := by omega
      have hsh : (TapeParents R₂).getD ((a₂ - 3) + (w - (a₂ - 3)) + t * w₂) 0 =
          (let p₀ := (TapeParents P₀₂).getD ((a₂ - 3) + (w - (a₂ - 3))) 0
           if p₀ < a₂ then p₀ else p₀ + t * w₂) := hshift₂ t ht (w - (a₂ - 3)) hw_j
      have hidx1 : (a₂ - 3) + (w - (a₂ - 3)) = w := by omega
      rw [hidx1] at hsh
      have hidx2 : w + t * w₂ < (TapeParents R₂).length := by rw [htp₂]; omega
      constructor
      · intro hu_lt
        apply Relation.TransGen.single
        refine ⟨by omega, hidx2, ?_⟩
        rw [hsh, hget, if_pos (by omega)]
      · intro hu_ge
        apply Relation.TransGen.single
        refine ⟨by omega, hidx2, ?_⟩
        rw [hsh, hget, if_neg (by omega)]
        omega
    | @tail b c hub hbc ih =>
      intro hc
      obtain ⟨hbc_lt, hcl, hget⟩ := hbc
      have hc_j : c - (a₂ - 3) < w₂ := by omega
      have hsh : (TapeParents R₂).getD ((a₂ - 3) + (c - (a₂ - 3)) + t * w₂) 0 =
          (let p₀ := (TapeParents P₀₂).getD ((a₂ - 3) + (c - (a₂ - 3))) 0
           if p₀ < a₂ then p₀ else p₀ + t * w₂) := hshift₂ t ht (c - (a₂ - 3)) hc_j
      have hidx1 : (a₂ - 3) + (c - (a₂ - 3)) = c := by omega
      rw [hidx1] at hsh
      have hidx2 : c + t * w₂ < (TapeParents R₂).length := by rw [htp₂]; omega
      by_cases hb : b < a₂ - 3
      · -- `b < a₂ - 3`: the last edge crosses from `< a₂ - 3` to `c + t * w₂`!
        have hedge : parentEdge (TapeParents R₂) 3 b (c + t * w₂) := by
          refine ⟨by omega, hidx2, ?_⟩
          rw [hsh, hget, if_pos (by omega)]
        constructor
        · intro _
          exact Relation.TransGen.tail (liveAnc_prefix hpref₂ hub) hedge
        · intro hu_ge
          -- Impossible since `u < b < a₂ - 3`
          have hub_lt : u < b := liveAnc_lt hub
          omega
      · -- `a₂ - 3 ≤ b`: both `b` and `c` are in `[a₂ - 3, a₂ - 3 + w₂)`!
        have hb_ge : a₂ - 3 ≤ b := by omega
        have hb_lt : b < (a₂ - 3) + w₂ := by omega
        have hedge : parentEdge (TapeParents R₂) 3 (b + t * w₂) (c + t * w₂) := by
          refine ⟨by omega, hidx2, ?_⟩
          rw [hsh, hget, if_neg (by omega)]
          omega
        obtain ⟨ih1, ih2⟩ := ih ⟨hb_ge, hb_lt⟩
        exact ⟨fun hu_lt => Relation.TransGen.tail (ih1 hu_lt) hedge,
               fun hu_ge => Relation.TransGen.tail (ih2 hu_ge) hedge⟩
  constructor
  · -- Prove `RawPositive R₁ R₂ g`
    refine ⟨?_, ?_, ?_⟩
    · -- Bound: `i < (TapeParents R₁).length → g i < (TapeParents R₂).length`
      intro i hi
      rw [htp₁] at hi; rw [htp₂]
      dsimp only [g]
      by_cases hia : i < a₁ - 3
      · rw [liftTapeMap_lt hia]
        have := hg₀_lt_a i hia
        omega
      · let j := (i - (a₁ - 3)) % w₁
        let t := (i - (a₁ - 3)) / w₁
        have hj : j < w₁ := Nat.mod_lt _ hw₁
        have hdecomp : i = (a₁ - 3) + j + t * w₁ := by
          have hdm : w₁ * t + j = i - (a₁ - 3) := Nat.div_add_mod _ w₁
          have hmul : w₁ * t = t * w₁ := Nat.mul_comm w₁ t
          omega
        have ht : t < 2 ^ m₁ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        rw [hdecomp, liftTapeMap_block hw₁ hj]
        have hbd := hg₀_ge_a ((a₁ - 3) + j) (by omega) (by rw [htpP₁]; omega)
        have ht2 : t < 2 ^ m₂ := lt_of_lt_of_le ht hpow
        have htw : t * w₂ + w₂ ≤ 2 ^ m₂ * w₂ := by
          have := Nat.mul_le_mul_right w₂ (Nat.succ_le_of_lt ht2)
          simpa [Nat.succ_mul] using this
        omega
    · -- Strict monotonicity: `i₁ < i₂ < (TapeParents R₁).length → g i₁ < g i₂`
      intro i₁ i₂ h12 hi₂
      rw [htp₁] at hi₂
      dsimp only [g]
      by_cases h1 : i₁ < a₁ - 3
      · by_cases h2 : i₂ < a₁ - 3
        · rw [liftTapeMap_lt h1, liftTapeMap_lt h2]
          exact hg₀.2.1 i₁ i₂ h12 (by rw [htpP₁]; omega)
        · rw [liftTapeMap_lt h1]
          let j₂ := (i₂ - (a₁ - 3)) % w₁; let t₂ := (i₂ - (a₁ - 3)) / w₁
          have hj₂ : j₂ < w₁ := Nat.mod_lt _ hw₁
          have hdec₂ : i₂ = (a₁ - 3) + j₂ + t₂ * w₁ := by
            have hdm : w₁ * t₂ + j₂ = i₂ - (a₁ - 3) := Nat.div_add_mod _ w₁
            have hmul : w₁ * t₂ = t₂ * w₁ := Nat.mul_comm w₁ t₂; omega
          rw [hdec₂, liftTapeMap_block hw₁ hj₂]
          have hlt1 := hg₀_lt_a i₁ h1
          have hge2 := (hg₀_ge_a ((a₁ - 3) + j₂) (by omega) (by rw [htpP₁]; omega)).1
          omega
      · have h2 : ¬ (i₂ < a₁ - 3) := by omega
        let j₁ := (i₁ - (a₁ - 3)) % w₁; let t₁ := (i₁ - (a₁ - 3)) / w₁
        let j₂ := (i₂ - (a₁ - 3)) % w₁; let t₂ := (i₂ - (a₁ - 3)) / w₁
        have hj₁ : j₁ < w₁ := Nat.mod_lt _ hw₁
        have hj₂ : j₂ < w₁ := Nat.mod_lt _ hw₁
        have hdec₁ : i₁ = (a₁ - 3) + j₁ + t₁ * w₁ := by
          have hdm : w₁ * t₁ + j₁ = i₁ - (a₁ - 3) := Nat.div_add_mod _ w₁
          have hmul : w₁ * t₁ = t₁ * w₁ := Nat.mul_comm w₁ t₁; omega
        have hdec₂ : i₂ = (a₁ - 3) + j₂ + t₂ * w₁ := by
          have hdm : w₁ * t₂ + j₂ = i₂ - (a₁ - 3) := Nat.div_add_mod _ w₁
          have hmul : w₁ * t₂ = t₂ * w₁ := Nat.mul_comm w₁ t₂; omega
        rw [hdec₁, hdec₂, liftTapeMap_block hw₁ hj₁, liftTapeMap_block hw₁ hj₂]
        have ht_le : t₁ ≤ t₂ := Nat.div_le_div_right (by omega)
        rcases eq_or_lt_of_le ht_le with hteq | htl
        · rw [hteq] at hdec₁ ⊢
          have hj12 : j₁ < j₂ := by omega
          have := hg₀.2.1 ((a₁ - 3) + j₁) ((a₁ - 3) + j₂) (by omega) (by rw [htpP₁]; omega)
          omega
        · have hbd1 := hg₀_ge_a ((a₁ - 3) + j₁) (by omega) (by rw [htpP₁]; omega)
          have hbd2 := hg₀_ge_a ((a₁ - 3) + j₂) (by omega) (by rw [htpP₁]; omega)
          have hstep_w : t₁ * w₂ + w₂ ≤ t₂ * w₂ := by
            have := Nat.mul_le_mul_right w₂ (Nat.succ_le_of_lt htl)
            simpa [Nat.succ_mul] using this
          omega
    · -- `LiveAnc` preservation: prove single-edge preservation once, then induct on `TransGen`
      have hstep_edge : ∀ u v, parentEdge (TapeParents R₁) 3 u v → LiveAnc (TapeParents R₂) 3 (g u) (g v) := by
        intro u v e
        obtain ⟨huv, hvl, hget⟩ := e
        rw [htp₁] at hvl
        dsimp only [g]
        by_cases hv : v < a₁ - 3
        · have hu : u < a₁ - 3 := by omega
          rw [liftTapeMap_lt hu, liftTapeMap_lt hv]
          have hpe : parentEdge (TapeParents P₀₁) 3 u v := by
            refine ⟨huv, by rw [htpP₁]; omega, ?_⟩
            rw [← tapeParents_prefix_getD hpref₁ (by rw [htpP₁]; omega)]
            exact hget
          exact liveAnc_prefix hpref₂
            (hg₀.2.2 u v (by rw [htpP₁]; omega) (by rw [htpP₁]; omega) (Relation.TransGen.single hpe))
        · let jv := (v - (a₁ - 3)) % w₁
          let t := (v - (a₁ - 3)) / w₁
          have hjv : jv < w₁ := Nat.mod_lt _ hw₁
          have hv_dec : v = (a₁ - 3) + jv + t * w₁ := by
            have hdm : w₁ * t + jv = v - (a₁ - 3) := Nat.div_add_mod _ w₁
            have hmul : w₁ * t = t * w₁ := Nat.mul_comm w₁ t; omega
          have ht1 : t < 2 ^ m₁ := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
          have ht2 : t < 2 ^ m₂ := lt_of_lt_of_le ht1 hpow
          have hsh : (TapeParents R₁).getD ((a₁ - 3) + jv + t * w₁) 0 =
              (let p₀ := (TapeParents P₀₁).getD ((a₁ - 3) + jv) 0
               if p₀ < a₁ then p₀ else p₀ + t * w₁) := hshift₁ t ht1 jv hjv
          rw [← hv_dec, hget] at hsh
          dsimp only at hsh
          by_cases hp0 : (TapeParents P₀₁).getD ((a₁ - 3) + jv) 0 < a₁
          · rw [if_pos hp0] at hsh
            have hu_lt : u < a₁ - 3 := by omega
            have hpe : parentEdge (TapeParents P₀₁) 3 u ((a₁ - 3) + jv) :=
              ⟨by omega, by rw [htpP₁]; omega, hsh.symm⟩
            have hbase := hg₀.2.2 u ((a₁ - 3) + jv) (by rw [htpP₁]; omega) (by rw [htpP₁]; omega)
              (Relation.TransGen.single hpe)
            have hv_bd := hg₀_ge_a ((a₁ - 3) + jv) (by omega) (by rw [htpP₁]; omega)
            rw [liftTapeMap_lt hu_lt, hv_dec, liftTapeMap_block hw₁ hjv]
            exact (hlift_path t ht2 _ _ hbase hv_bd).1 (hg₀_lt_a u hu_lt)
          · rw [if_neg hp0] at hsh
            let p₀ := (TapeParents P₀₁).getD ((a₁ - 3) + jv) 0
            let ju := p₀ - a₁
            have hju : ju < w₁ := by omega
            have hu_dec : u = (a₁ - 3) + ju + t * w₁ := by omega
            have hpe : parentEdge (TapeParents P₀₁) 3 ((a₁ - 3) + ju) ((a₁ - 3) + jv) :=
              ⟨by omega, by rw [htpP₁]; omega, by dsimp [ju, p₀]; omega⟩
            have hbase := hg₀.2.2 ((a₁ - 3) + ju) ((a₁ - 3) + jv)
              (by rw [htpP₁]; omega) (by rw [htpP₁]; omega) (Relation.TransGen.single hpe)
            have hu_bd := hg₀_ge_a ((a₁ - 3) + ju) (by omega) (by rw [htpP₁]; omega)
            have hv_bd := hg₀_ge_a ((a₁ - 3) + jv) (by omega) (by rw [htpP₁]; omega)
            rw [hu_dec, hv_dec, liftTapeMap_block hw₁ hju, liftTapeMap_block hw₁ hjv]
            exact (hlift_path t ht2 _ _ hbase hv_bd).2 hu_bd.1
      intro i j hi hj hanc
      clear hi hj
      induction hanc with
      | single e => exact hstep_edge _ _ e
      | tail _ hbc ih => exact Relation.TransGen.trans ih (hstep_edge _ _ hbc)
  · -- Prove exact synchronization: `g i + 3 = loggedRawMap a₁ w₁ a₂ w₂ ψ φ (i + 3)`
    intro i hi
    rw [htp₁] at hi
    dsimp only [g]
    by_cases hia : i < a₁ - 3
    · rw [liftTapeMap_lt hia, loggedRawMap_le (by omega)]
      dsimp [ψ]
      simp
    · let j := (i - (a₁ - 3)) % w₁
      let t := (i - (a₁ - 3)) / w₁
      have hj : j < w₁ := Nat.mod_lt _ hw₁
      have hdec : i = (a₁ - 3) + j + t * w₁ := by
        have hdm : w₁ * t + j = i - (a₁ - 3) := Nat.div_add_mod _ w₁
        have hmul : w₁ * t = t * w₁ := Nat.mul_comm w₁ t; omega
      rw [hdec, liftTapeMap_block hw₁ hj]
      by_cases hj0 : j = 0
      · rw [hj0]
        simp only [Nat.add_zero]
        by_cases ht0 : t = 0
        · rw [ht0]
          simp only [Nat.zero_mul, Nat.add_zero]
          rw [hanchor, loggedRawMap_le (by omega)]
          dsimp [ψ]
          have hsub : a₁ - 3 + 3 = a₁ := by omega
          rw [hsub, hanchor]
        · have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero ht0
          have heq_in : a₁ - 3 + t * w₁ + 3 = a₁ + w₁ + (t - 1) * w₁ := by
            have htw : (t - 1) * w₁ + w₁ = t * w₁ := by
              rw [← Nat.succ_mul]; congr 1; omega
            omega
          rw [heq_in, loggedRawMap_coord hw₁ hw₁ le_rfl]
          dsimp [φ]
          rw [if_neg (lt_irrefl w₁), hanchor]
          have htw2 : (t - 1) * w₂ + w₂ = t * w₂ := by
            rw [← Nat.succ_mul]; congr 1; omega
          omega
      · have hj1 : 1 ≤ j := by omega
        have heq_in : a₁ - 3 + j + t * w₁ + 3 = a₁ + j + t * w₁ := by omega
        rw [heq_in, loggedRawMap_coord hw₁ hj1 (le_of_lt hj)]
        dsimp [φ]
        rw [if_pos hj]
        have hbd := hg₀_ge_a ((a₁ - 3) + j) (by omega) (by rw [htpP₁]; omega)
        have hidx : a₁ + j - 3 = a₁ - 3 + j := by omega
        rw [hidx]
        omega

/-! ### 5. `LoggedFull k`, Main WQO & Rank Monotonicity Theorems, Fixture, and `< ε₀` Checks -/

/-- A `Full k` diagram–tape pair whose `CopyHistory` comes from an actual `Logged` `Eiter` run
with exact diagram bound `M = tape.length + 1` (matching `DotDoubleTreeLiveParentFixture`). -/
structure LoggedFull (k : ℕ) extends Full k where
  anchor : ℕ
  steps : ℕ
  initTape : Pat
  logged : Logged anchor steps initTape diagram.hist tape
  init_ge_two : 2 ≤ initTape.length
  anchor_pos : 1 ≤ anchor
  anchor_le : anchor ≤ initTape.length
  exact_M : diagram.M = tape.length + 1

/-- Every `LoggedFull k` excludes the `A-R1533` (`DoubleTreeLiveParentWqo.antiFull`) antichain. -/
theorem loggedFull_excludes_antiHist {k : ℕ} (P : LoggedFull k) (n : ℕ) :
    P.diagram.hist ≠ DoubleTreeLiveParentWqo.antiHist n := by
  intro heq
  exact logged_ne_antiHist n P.anchor P.steps P.initTape P.tape (heq ▸ P.logged)

/-- Rank monotonicity on `LoggedFull k` (direct corollary of `Synchronized.rank`). -/
theorem loggedFull_synchronized_rank {k : ℕ} {P Q : LoggedFull k}
    (h : Synchronized P.toFull Q.toFull) {α β : Ordinal.{0}}
    (hp : HasRankRaw P.tape α) (hq : HasRankRaw Q.tape β) : α ≤ β :=
  h.rank hp hq

/-- Helper: WQO on any `Finite` type under equality. -/
private theorem wqo_eq_of_finite {α : Type*} [Finite α] : WellQuasiOrdered (fun x y : α => x = y) := by
  intro seq
  by_contra h
  push Not at h
  have hinj : Function.Injective seq := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (h i j hlt)
    · rfl
    · exact absurd hij.symm (h j i hgt)
  exact not_injective_infinite_finite seq hinj

/-- Helper: WQO on `ℕ` under `≤`. -/
private theorem wqo_nat_le : WellQuasiOrdered (fun x y : ℕ => x ≤ y) := by
  intro seq
  by_contra h
  push Not at h
  have hdec : ∀ n, seq (n + 1) < seq n := fun n => h n (n + 1) (Nat.lt_succ_self n)
  have hbound : ∀ n, seq n + n ≤ seq 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := hdec n; omega
  have := hbound (seq 0 + 1)
  omega

/-- Helper: every sequence splits into an infinite subsequence satisfying `P` or `¬ P`. -/
private theorem exists_monotone_dichotomy (P : ℕ → Prop) :
    (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, P (f n)) ∨
    (∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n, ¬ P (f n)) := by
  by_cases h : ∀ N, ∃ n ≥ N, P n
  · left
    choose next hnext using h
    let f : ℕ → ℕ := fun n => Nat.rec (next 0) (fun _ prev => next (prev + 1)) n
    refine ⟨f, strictMono_nat_of_lt_succ (fun n => by
      have := (hnext (f n + 1)).1; exact Nat.lt_of_succ_le this), fun n => ?_⟩
    cases n with
    | zero => exact (hnext 0).2
    | succ n => exact (hnext (f n + 1)).2
  · right
    push Not at h
    obtain ⟨N, hN⟩ := h
    exact ⟨fun n => N + n, fun _ _ hlt => by dsimp only; omega, fun n => hN (N + n) (by omega)⟩

/-- Helper: `derivedPins [] M lvl = List.range (M + 1)`. -/
private theorem derivedPins_nil (M : ℕ) {k : ℕ} (lvl : ℕ → Fin k) :
    derivedPins [] M lvl = List.range (M + 1) := by
  have h := derivedPins_loggedHist M 1 (by decide) 0 lvl
  simp only [loggedHist, pow_zero, one_mul] at h
  -- Actually `rootsOf [] M = List.range (M + 1)` and each `buildTree [] M lvl r` is `[r]`
  unfold derivedPins qForestPins buildForest
  have hroots : rootsOf [] M = List.range (M + 1) := by
    simp [rootsOf, histParent]
  rw [hroots, List.map_map]
  have hsing : ∀ r ∈ List.range (M + 1), (buildTree [] M lvl r).pins = [r] := by
    intro r _
    rw [buildTree_pins]
    have hch : childrenOf [] M r = [] := by simp [childrenOf, histParent]
    rw [hch]; simp
  have hmap : (List.range (M + 1)).map (fun r => (buildTree [] M lvl r).pins) =
      (List.range (M + 1)).map (fun r => [r]) :=
    List.map_congr_left hsing
  change ((List.range (M + 1)).map (fun r => (buildTree [] M lvl r).pins)).flatten =
    List.range (M + 1)
  rw [hmap]
  induction List.range (M + 1) with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Helper: `DoubleTreeLiveParentWqo.tags` equals `DotDoubleTreeLiveParent.tags` (hence
`TapeParents (pat x) = DoubleTreeLiveParentWqo.tags x 0 3`). -/
private theorem tapeParents_pat_eq_wqo_tags (x : F) :
    TapeParents (pat x) = DoubleTreeLiveParentWqo.tags x 0 3 := by
  exact DoubleTreeLiveParentWqo.pat_tags_actual x

/-- **MAIN WQO THEOREM (copy-invariant levels, all `k : ℕ`):**
On `LoggedFull k` with `CopyInvariantLvl`, `Synchronized` is a **well-quasi-order**
(and rank-monotone by `loggedFull_synchronized_rank`). -/
theorem loggedFull_synchronized_wqo_copyInv (k : ℕ)
    (seq : ℕ → LoggedFull k) (hinv : ∀ n, CopyInvariantLvl (seq n).diagram) :
    ∃ i j, i < j ∧ Synchronized (seq i).toFull (seq j).toFull := by
  cases k with
  | zero => exact Fin.elim0 ((seq 0).diagram.lvl 0)
  | succ k' =>
    let dK : Fin (k' + 1) := ⟨0, Nat.succ_pos k'⟩
    rcases exists_monotone_dichotomy (fun n => (seq n).steps = 0) with
      ⟨sub, hsub_sm, hsub0⟩ | ⟨sub, hsub_sm, hsub_pos⟩
    · -- Case 1: infinitely many terms have `steps = 0` (`hist = []`)
      let toKey : ℕ → List (GTree (k' + 1) Empty) × (Fin (k' + 1) × Fin (k' + 1) × Fin (k' + 1) × Fin (k' + 1)) :=
        fun n =>
          let P := seq (sub n)
          (forestToGForestCol (fun i => P.diagram.lvl (i + 3)) 0 P.live,
           (P.diagram.lvl 0, P.diagram.lvl 1, P.diagram.lvl 2, P.diagram.lvl P.diagram.M))
      have htr1 : ∀ a b c : List (GTree (k' + 1) Empty),
          List.SublistForall₂ (GEmb Empty.elim) a b →
          List.SublistForall₂ (GEmb Empty.elim) b c →
          List.SublistForall₂ (GEmb Empty.elim) a c :=
        fun _ _ _ h1 h2 => DoubleTreeLiveParentWqo.sublistForall₂_trans
          (fun _ _ _ => GEmb.trans (fun e => e.elim)) h1 h2
      obtain ⟨i, j, hij, hemb, hbd_lvl⟩ :=
        DoubleTreeLiveParentWqo.wqo_prod (gForest_wqo (k' + 1)) wqo_eq_of_finite htr1 toKey
      refine ⟨sub i, sub j, hsub_sm hij, ?_⟩
      set P := seq (sub i)
      set Q := seq (sub j)
      have hstP : P.steps = 0 := hsub0 i
      have hstQ : Q.steps = 0 := hsub0 j
      have hhP : P.diagram.hist = [] := by
        have := (logged_hist_eq P.logged P.init_ge_two P.anchor_pos P.anchor_le).1
        simpa [hstP, loggedHist] using this
      have hhQ : Q.diagram.hist = [] := by
        have := (logged_hist_eq Q.logged Q.init_ge_two Q.anchor_pos Q.anchor_le).1
        simpa [hstQ, loggedHist] using this
      have hct := gForest_emb_implies_colorTagPos dK hemb
      rw [ofGForestCol_forestToGForestCol, ofGForestCol_forestToGForestCol] at hct
      obtain ⟨g, hlt, hsm, hanc, hcol⟩ := hct 0 3 0 3 (by decide) (by decide)
      change ∀ x < size P.live, g x < size Q.live at hlt
      change ∀ x y, x < y → y < size P.live → g x < g y at hsm
      have hcol' : ∀ x < size P.live, P.diagram.lvl (x + 3) = Q.diagram.lvl (g x + 3) := by
        intro x hx
        have hc := hcol x hx
        dsimp only [toKey] at hc
        rw [forestColors_forestToGForestCol _ dK P.live 0 x hx,
            forestColors_forestToGForestCol _ dK Q.live 0 (g x) (hlt x hx)] at hc
        simpa using hc
      have hlenP : P.tape.length = 2 + size P.live := by
        rw [← P.actual]; simp [pat, base, enc_len]; omega
      have hlenQ : Q.tape.length = 2 + size Q.live := by
        rw [← Q.actual]; simp [pat, base, enc_len]; omega
      have hMP : P.diagram.M = size P.live + 3 := by rw [P.exact_M, hlenP]; omega
      have hMQ : Q.diagram.M = size Q.live + 3 := by rw [Q.exact_M, hlenQ]; omega
      have hrawP : RawPositive P.tape Q.tape g := by
        rw [← P.actual, ← Q.actual]
        unfold RawPositive
        rw [tapeParents_pat_eq_wqo_tags, tapeParents_pat_eq_wqo_tags,
            DoubleTreeLiveParentWqo.tags_length, DoubleTreeLiveParentWqo.tags_length]
        exact ⟨hlt, hsm, hanc⟩
      -- Build `f : Fin (P.diagram.M + 1) → Fin (Q.diagram.M + 1)` directly (since `pinPerm = id`!)
      let fVal : ℕ → ℕ := fun x =>
        if x < 3 then x
        else if x < P.diagram.M then g (x - 3) + 3
        else Q.diagram.M
      have hf_bd : ∀ x < P.diagram.M + 1, fVal x < Q.diagram.M + 1 := by
        intro x hx
        dsimp [fVal]
        split_ifs with h1 h2
        · omega
        · have := hlt (x - 3) (by omega); omega
        · omega
      let f : Fin (P.diagram.M + 1) → Fin (Q.diagram.M + 1) :=
        fun x => ⟨fVal x.val, hf_bd x.val x.isLt⟩
      have hdpP : derivedPins P.diagram.hist P.diagram.M P.diagram.lvl = List.range (P.diagram.M + 1) := by
        rw [hhP]; exact derivedPins_nil P.diagram.M P.diagram.lvl
      have hdpQ : derivedPins Q.diagram.hist Q.diagram.M Q.diagram.lvl = List.range (Q.diagram.M + 1) := by
        rw [hhQ]; exact derivedPins_nil Q.diagram.M Q.diagram.lvl
      have hpinP : ∀ x : Fin (P.diagram.M + 1), pinPerm P.diagram x = x := by
        intro x
        apply Fin.ext
        change (derivedPins P.diagram.hist P.diagram.M P.diagram.lvl)[x.val]'_ = x.val
        have h1 : (derivedPins P.diagram.hist P.diagram.M P.diagram.lvl)[x.val]'(by simpa [derivedPins_length] using x.isLt) =
            (List.range (P.diagram.M + 1))[x.val]'(by rw [List.length_range]; exact x.isLt) := by congr 1
        rw [h1, List.getElem_range]
      have hpinQ : ∀ x : Fin (Q.diagram.M + 1), pinPerm Q.diagram x = x := by
        intro x
        apply Fin.ext
        change (derivedPins Q.diagram.hist Q.diagram.M Q.diagram.lvl)[x.val]'_ = x.val
        have h1 : (derivedPins Q.diagram.hist Q.diagram.M Q.diagram.lvl)[x.val]'(by simpa [derivedPins_length] using x.isLt) =
            (List.range (Q.diagram.M + 1))[x.val]'(by rw [List.length_range]; exact x.isLt) := by congr 1
        rw [h1, List.getElem_range]
      have hf_sm : StrictMono f := by
        intro x y hxy
        apply Fin.lt_def.mpr
        dsimp [f, fVal]
        split_ifs with hx1 hy1 hy2 hx2 hy3 hy4
        · exact hxy
        · omega
        · omega
        · omega
        · have := hsm (x.val - 3) (y.val - 3) (by omega) (by omega); omega
        · have := hlt (x.val - 3) (by omega); omega
        · omega
        · omega
        · have : x.val = P.diagram.M := by omega
          have : y.val = P.diagram.M := by omega
          omega
      have hbd0 : P.diagram.lvl 0 = Q.diagram.lvl 0 := (Prod.mk.inj hbd_lvl).1
      have hbd1 : P.diagram.lvl 1 = Q.diagram.lvl 1 := (Prod.mk.inj (Prod.mk.inj hbd_lvl).2).1
      have hbd2 : P.diagram.lvl 2 = Q.diagram.lvl 2 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hbd_lvl).2).2).1
      have hbdM : P.diagram.lvl P.diagram.M = Q.diagram.lvl Q.diagram.M :=
        (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hbd_lvl).2).2).2
      refine ⟨f, ⟨hf_sm, ?_, ?_, ?_⟩, g, hrawP, ?_⟩
      · -- `DerivedR1` on `hist = []` collapses to equality
        intro x y hxy
        rcases hxy with heq | ⟨hx, hy, hanc_c⟩
        · exact Or.inl (congrArg (fun z => (f z).val) (Fin.ext heq))
        · have hanc_nil : CopyAnc []
              ((derivedPins P.diagram.hist P.diagram.M P.diagram.lvl)[x.val]'hx)
              ((derivedPins P.diagram.hist P.diagram.M P.diagram.lvl)[y.val]'hy) := by
            have htrans : ∀ h₁ h₂ : CopyHistory, h₁ = h₂ → ∀ u v, CopyAnc h₁ u v → CopyAnc h₂ u v := by
              rintro _ _ rfl _ _ h; exact h
            exact htrans P.diagram.hist [] hhP _ _ hanc_c
          have heq_p : (derivedPins P.diagram.hist P.diagram.M P.diagram.lvl)[x.val]'hx =
              (derivedPins P.diagram.hist P.diagram.M P.diagram.lvl)[y.val]'hy := by
            cases hanc_nil.cases_tail with
            | inl h => exact h.symm
            | inr h => obtain ⟨_, _, hp⟩ := h; simp [histParent] at hp
          have hxe : x.val = y.val := (List.Nodup.getElem_inj_iff (derivedPins_nodup _ _ _)).mp heq_p
          exact Or.inl (congrArg (fun z => (f z).val) (Fin.ext hxe))
      · -- `DerivedR2` collapses to equality under `CopyInvariantLvl`
        intro x y hxy
        have heq := derivedR2_eq_of_copyInvariant (hinv (sub i)) hxy
        subst heq
        exact Or.inl rfl
      · -- `DerivedLvl`
        intro x
        have hx1 : x.val < (derivedPins P.diagram.hist P.diagram.M P.diagram.lvl).length := by
          simpa [derivedPins_length] using x.isLt
        have hx2 : (f x).val < (derivedPins Q.diagram.hist Q.diagram.M Q.diagram.lvl).length := by
          simpa [derivedPins_length] using (f x).isLt
        simp only [DerivedLvl, hx1, hx2, ↓reduceDIte]
        change (P.diagram.lvl (pinPerm P.diagram x).val).val =
          (Q.diagram.lvl (pinPerm Q.diagram (f x)).val).val
        rw [hpinP, hpinQ]
        dsimp [f, fVal]
        split_ifs with h1 h2
        · have : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 := by omega
          rcases this with h | h | h <;> simp [h, hbd0, hbd1, hbd2]
        · have hc := hcol' (x.val - 3) (by omega)
          have hsub : x.val - 3 + 3 = x.val := by omega
          rw [hsub] at hc
          exact congrArg Fin.val hc
        · have hxM : x.val = P.diagram.M := by omega
          rw [hxM, hbdM]
      · -- Synchronization: `(rawImage f ⟨x + 3, _⟩).val = g x + 3`
        intro x hx
        unfold rawImage
        have hsymm : (pinPerm P.diagram).symm ⟨x + 3, P.row_bound x hx⟩ = ⟨x + 3, P.row_bound x hx⟩ := by
          apply (pinPerm P.diagram).injective
          rw [Equiv.apply_symm_apply, hpinP]
        rw [hsymm, hpinQ]
        dsimp [f, fVal]
        have hltM : x + 3 < P.diagram.M := by
          rw [← P.actual, tapeParents_pat_eq_wqo_tags, DoubleTreeLiveParentWqo.tags_length] at hx
          omega
        simp [hltM]
    · -- Case 2: infinitely many terms have `1 ≤ steps`
      have hge3 : ∀ n, 3 ≤ (seq (sub n)).anchor := fun n => by
        have P := seq (sub n)
        have hpos : 1 ≤ (seq (sub n)).steps := Nat.pos_of_ne_zero (hsub_pos n)
        exact logged_anchor_ge_three ((seq (sub n)).actual.symm ▸ (seq (sub n)).logged)
          hpos (seq (sub n)).init_ge_two (seq (sub n)).anchor_pos (seq (sub n)).anchor_le
      let F0 : ℕ → F := fun n => fTake ((seq (sub n)).initTape.length - 2) (seq (sub n)).live
      have hP0_eq : ∀ n, (seq (sub n)).initTape = pat (F0 n) := fun n => by
        have hpref : (seq (sub n)).initTape <+: pat (seq (sub n)).live := by
          rw [(seq (sub n)).actual]
          exact logged_prefix (seq (sub n)).logged (seq (sub n)).init_ge_two
            (seq (sub n)).anchor_pos (seq (sub n)).anchor_le
        exact prefix_of_pat_is_pat hpref (seq (sub n)).init_ge_two
      have hF0_sz : ∀ n, size (F0 n) = (seq (sub n)).initTape.length - 2 := fun n => by
        have h1 := congrArg List.length (hP0_eq n)
        simp [pat, base, enc_len] at h1
        omega
      -- Color node `x < size (F0 n)` by `(region : Fin 3, lvl (x + 3) : Fin (k' + 1))` in `Fin (3 * (k' + 1))`
      let colFn : ℕ → ℕ → Fin (3 * (k' + 1)) := fun n x =>
        let P := seq (sub n)
        let reg : ℕ := if x < P.anchor - 3 then 0 else if x = P.anchor - 3 then 1 else 2
        let lv : ℕ := (P.diagram.lvl (x + 3)).val
        ⟨reg * (k' + 1) + lv, by
          have hreg : reg < 3 := by dsimp [reg]; split_ifs <;> omega
          have hlv : lv < k' + 1 := (P.diagram.lvl (x + 3)).isLt
          nlinarith⟩
      let d3K : Fin (3 * (k' + 1)) := ⟨0, by omega⟩
      let toKey : ℕ →
          (List (GTree (3 * (k' + 1)) Empty) × ℕ) ×
          (Fin (k' + 1) × Fin (k' + 1) × Fin (k' + 1) × Fin (k' + 1)) :=
        fun n =>
          let P := seq (sub n)
          ((forestToGForestCol (colFn n) 0 (F0 n), P.steps),
           (P.diagram.lvl 0, P.diagram.lvl 1, P.diagram.lvl 2, P.diagram.lvl (P.initTape.length + 1)))
      have htr_g : ∀ a b c : List (GTree (3 * (k' + 1)) Empty),
          List.SublistForall₂ (GEmb Empty.elim) a b →
          List.SublistForall₂ (GEmb Empty.elim) b c →
          List.SublistForall₂ (GEmb Empty.elim) a c :=
        fun _ _ _ h1 h2 => DoubleTreeLiveParentWqo.sublistForall₂_trans
          (fun _ _ _ => GEmb.trans (fun e => e.elim)) h1 h2
      have htr_gn : ∀ a b c : List (GTree (3 * (k' + 1)) Empty) × ℕ,
          (List.SublistForall₂ (GEmb Empty.elim) a.1 b.1 ∧ a.2 ≤ b.2) →
          (List.SublistForall₂ (GEmb Empty.elim) b.1 c.1 ∧ b.2 ≤ c.2) →
          (List.SublistForall₂ (GEmb Empty.elim) a.1 c.1 ∧ a.2 ≤ c.2) :=
        fun _ _ _ h1 h2 => ⟨htr_g _ _ _ h1.1 h2.1, le_trans h1.2 h2.2⟩
      have hwqo_gn := DoubleTreeLiveParentWqo.wqo_prod (gForest_wqo (3 * (k' + 1))) wqo_nat_le htr_g
      obtain ⟨i, j, hij, ⟨hemb, hsteps_le⟩, hbd_lvl⟩ :=
        DoubleTreeLiveParentWqo.wqo_prod hwqo_gn wqo_eq_of_finite htr_gn toKey
      refine ⟨sub i, sub j, hsub_sm hij, ?_⟩
      set P := seq (sub i)
      set Q := seq (sub j)
      have haP3 : 3 ≤ P.anchor := hge3 i
      have haQ3 : 3 ≤ Q.anchor := hge3 j
      have hct := gForest_emb_implies_colorTagPos d3K hemb
      rw [ofGForestCol_forestToGForestCol, ofGForestCol_forestToGForestCol] at hct
      obtain ⟨g₀, hlt₀, hsm₀, hanc₀, hcol₀⟩ := hct 0 3 0 3 (by decide) (by decide)
      have hszP : size (F0 i) = P.initTape.length - 2 := hF0_sz i
      have hszQ : size (F0 j) = Q.initTape.length - 2 := hF0_sz j
      have hcol_eq : ∀ x < size (F0 i), colFn i x = colFn j (g₀ x) := by
        intro x hx
        have hc := hcol₀ x hx
        dsimp only [toKey] at hc
        rw [forestColors_forestToGForestCol _ d3K (F0 i) 0 x hx,
            forestColors_forestToGForestCol _ d3K (F0 j) 0 (g₀ x) (hlt₀ x hx)] at hc
        simpa using hc
      -- Extract region and level equality from `colFn i x = colFn j (g₀ x)`
      have hcol_unpack : ∀ x < size (F0 i),
          (if x < P.anchor - 3 then (0 : ℕ) else if x = P.anchor - 3 then 1 else 2) =
          (if g₀ x < Q.anchor - 3 then 0 else if g₀ x = Q.anchor - 3 then 1 else 2) ∧
          P.diagram.lvl (x + 3) = Q.diagram.lvl (g₀ x + 3) := by
        intro x hx
        have hv := congrArg Fin.val (hcol_eq x hx)
        dsimp [colFn] at hv
        have h1 : (P.diagram.lvl (x + 3)).val < k' + 1 := (P.diagram.lvl (x + 3)).isLt
        have h2 : (Q.diagram.lvl (g₀ x + 3)).val < k' + 1 := (Q.diagram.lvl (g₀ x + 3)).isLt
        let r₁ := if x < P.anchor - 3 then (0 : ℕ) else if x = P.anchor - 3 then 1 else 2
        let r₂ := if g₀ x < Q.anchor - 3 then (0 : ℕ) else if g₀ x = Q.anchor - 3 then 1 else 2
        have hv' : (k' + 1) * r₁ + (P.diagram.lvl (x + 3)).val =
            (k' + 1) * r₂ + (Q.diagram.lvl (g₀ x + 3)).val := by
          simpa [r₁, r₂, Nat.mul_comm] using hv
        have hdiv : ((k' + 1) * r₁ + (P.diagram.lvl (x + 3)).val) / (k' + 1) =
            ((k' + 1) * r₂ + (Q.diagram.lvl (g₀ x + 3)).val) / (k' + 1) := by rw [hv']
        have hmod : ((k' + 1) * r₁ + (P.diagram.lvl (x + 3)).val) % (k' + 1) =
            ((k' + 1) * r₂ + (Q.diagram.lvl (g₀ x + 3)).val) % (k' + 1) := by rw [hv']
        rw [Nat.mul_add_div (Nat.succ_pos k'), Nat.mul_add_div (Nat.succ_pos k'),
            Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2, Nat.add_zero, Nat.add_zero] at hdiv
        rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
        exact ⟨hdiv, Fin.ext hmod⟩
      -- Crucially: `g₀ (P.anchor - 3) = Q.anchor - 3`!
      have haP_lt : P.anchor - 3 < size (F0 i) := by rw [hszP]; have := P.anchor_le; omega
      have hanchor_eq : g₀ (P.anchor - 3) = Q.anchor - 3 := by
        have hreg := (hcol_unpack (P.anchor - 3) haP_lt).1
        simp only [lt_irrefl, ↓reduceIte] at hreg
        by_cases h1 : g₀ (P.anchor - 3) < Q.anchor - 3
        · rw [if_pos h1] at hreg; omega
        · rw [if_neg h1] at hreg
          by_cases h2 : g₀ (P.anchor - 3) = Q.anchor - 3
          · exact h2
          · rw [if_neg h2] at hreg; omega
      -- Base `RawPositive P.initTape Q.initTape g₀`
      have hg₀_raw : RawPositive P.initTape Q.initTape g₀ := by
        rw [hP0_eq i, hP0_eq j]
        unfold RawPositive
        rw [tapeParents_pat_eq_wqo_tags, tapeParents_pat_eq_wqo_tags,
            DoubleTreeLiveParentWqo.tags_length, DoubleTreeLiveParentWqo.tags_length]
        exact ⟨hlt₀, hsm₀, hanc₀⟩
      -- Apply `logged_rawPositive_lift`!
      have hrowP : ∀ r ∈ P.initTape, 3 ≤ r.1.length := by
        rw [hP0_eq i]; exact pat_row_len_ge_three (F0 i)
      have hrowQ : ∀ r ∈ Q.initTape, 3 ≤ r.1.length := by
        rw [hP0_eq j]; exact pat_row_len_ge_three (F0 j)
      obtain ⟨hraw_lift, hsync_eq⟩ := logged_rawPositive_lift P.logged Q.logged hsteps_le
        P.init_ge_two haP3 P.anchor_le Q.init_ge_two haQ3 Q.anchor_le hrowP hrowQ hg₀_raw hanchor_eq
      -- Apply `loggedHist_affineWitness`!
      set w₁ := P.initTape.length + 1 - P.anchor
      set w₂ := Q.initTape.length + 1 - Q.anchor
      have hw₁ : 0 < w₁ := by dsimp [w₁]; have := P.anchor_le; omega
      have hw₂ : 0 < w₂ := by dsimp [w₂]; have := Q.anchor_le; omega
      obtain ⟨hhP, hlenP⟩ := logged_hist_eq P.logged P.init_ge_two P.anchor_pos P.anchor_le
      obtain ⟨hhQ, hlenQ⟩ := logged_hist_eq Q.logged Q.init_ge_two Q.anchor_pos Q.anchor_le
      have hMP_eq : P.diagram.M = P.anchor + 2 ^ P.steps * w₁ := by rw [P.exact_M, hlenP]
      have hMQ_eq : Q.diagram.M = Q.anchor + 2 ^ Q.steps * w₂ := by rw [Q.exact_M, hlenQ]
      have hbd0 : P.diagram.lvl 0 = Q.diagram.lvl 0 := (Prod.mk.inj hbd_lvl).1
      have hbd1 : P.diagram.lvl 1 = Q.diagram.lvl 1 := (Prod.mk.inj (Prod.mk.inj hbd_lvl).2).1
      have hbd2 : P.diagram.lvl 2 = Q.diagram.lvl 2 := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hbd_lvl).2).2).1
      have hbdW : P.diagram.lvl (P.initTape.length + 1) = Q.diagram.lvl (Q.initTape.length + 1) :=
        (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj hbd_lvl).2).2).2
      let ψ : ℕ → ℕ := fun x => if x < 3 then x else g₀ (x - 3) + 3
      let φ : ℕ → ℕ := fun r => if r < w₁ then g₀ (P.anchor + r - 3) + 3 - Q.anchor else w₂
      have hψ_lt : ∀ x ≤ P.anchor, ψ x ≤ Q.anchor := by
        intro x hx
        dsimp [ψ]
        split_ifs with h3
        · omega
        · rcases eq_or_lt_of_le hx with rfl | hlt
          · rw [hanchor_eq]; omega
          · have := hsm₀ (x - 3) (P.anchor - 3) (by omega) haP_lt
            omega
      have hψ_sm : ∀ x y, x < y → y ≤ P.anchor → ψ x < ψ y := by
        intro x y hxy hy
        dsimp [ψ]
        split_ifs with hx3 hy3
        · exact hxy
        · omega
        · omega
        · have := hsm₀ (x - 3) (y - 3) (by omega) (by rw [hszP]; have := P.anchor_le; omega)
          omega
      have hψ_lvl : ∀ x ≤ P.anchor, P.diagram.lvl x = Q.diagram.lvl (ψ x) := by
        intro x hx
        dsimp [ψ]
        split_ifs with h3
        · have : x = 0 ∨ x = 1 ∨ x = 2 := by omega
          rcases this with rfl | rfl | rfl <;> assumption
        · have hlt_sz : x - 3 < size (F0 i) := by rw [hszP]; have := P.anchor_le; omega
          have := (hcol_unpack (x - 3) hlt_sz).2
          have hsub : x - 3 + 3 = x := by omega
          rwa [hsub] at this
      have hφ_bd : ∀ r, 1 ≤ r → r ≤ w₁ → 1 ≤ φ r ∧ φ r ≤ w₂ := by
        intro r hr1 hr2
        dsimp [φ]
        split_ifs with hlt
        · have hidx_lt : P.anchor + r - 3 < size (F0 i) := by rw [hszP]; dsimp [w₁] at hlt; omega
          have hgt := hsm₀ (P.anchor - 3) (P.anchor + r - 3) (by omega) hidx_lt
          have hlt2 := hlt₀ (P.anchor + r - 3) hidx_lt
          rw [hszQ] at hlt2
          dsimp [w₂]; omega
        · exact ⟨hw₂, le_rfl⟩
      have hφ_sm : ∀ r₁ r₂, 1 ≤ r₁ → r₁ < r₂ → r₂ ≤ w₁ → φ r₁ < φ r₂ := by
        intro r₁ r₂ hr1 h12 hr2
        dsimp [φ]
        have hlt1 : r₁ < w₁ := by omega
        rw [if_pos hlt1]
        split_ifs with hlt2
        · have hidx2 : P.anchor + r₂ - 3 < size (F0 i) := by rw [hszP]; dsimp [w₁] at hlt2; omega
          have hgt1 := hsm₀ (P.anchor - 3) (P.anchor + r₁ - 3) (by omega) (by omega)
          have hgt12 := hsm₀ (P.anchor + r₁ - 3) (P.anchor + r₂ - 3) (by omega) hidx2
          omega
        · have hidx1 : P.anchor + r₁ - 3 < size (F0 i) := by rw [hszP]; dsimp [w₁] at hlt1; omega
          have hlt_sz := hlt₀ (P.anchor + r₁ - 3) hidx1
          rw [hszQ] at hlt_sz
          dsimp [w₂]; omega
      have hφ_lvl : ∀ r, 1 ≤ r → r ≤ w₁ → P.diagram.lvl (P.anchor + r) = Q.diagram.lvl (Q.anchor + φ r) := by
        intro r hr1 hr2
        dsimp [φ]
        split_ifs with hlt
        · have hidx : P.anchor + r - 3 < size (F0 i) := by rw [hszP]; dsimp [w₁] at hlt; omega
          have hgt := hsm₀ (P.anchor - 3) (P.anchor + r - 3) (by omega) hidx
          have hlv := (hcol_unpack (P.anchor + r - 3) hidx).2
          have hsub1 : P.anchor + r - 3 + 3 = P.anchor + r := by omega
          have hsub2 : Q.anchor + (g₀ (P.anchor + r - 3) + 3 - Q.anchor) = g₀ (P.anchor + r - 3) + 3 := by omega
          rw [hsub1] at hlv
          rw [hsub2]
          exact hlv
        · have hr_eq : r = w₁ := by omega
          subst hr_eq
          have h1 : P.anchor + w₁ = P.initTape.length + 1 := by dsimp [w₁]; have := P.anchor_le; omega
          have h2 : Q.anchor + w₂ = Q.initTape.length + 1 := by dsimp [w₂]; have := Q.anchor_le; omega
          rw [h1, h2]
          exact hbdW
      -- Cast `P.diagram` and `Q.diagram` to `⟨loggedHist ..., ...⟩`
      have hDP_eq : P.diagram = ⟨loggedHist P.anchor w₁ hw₁ P.steps, P.anchor + 2 ^ P.steps * w₁, P.diagram.lvl⟩ := by
        cases hD : P.diagram with
        | mk h M l =>
          simp only [hD] at hhP hMP_eq
          subst hhP; subst hMP_eq; rfl
      have hDQ_eq : Q.diagram = ⟨loggedHist Q.anchor w₂ hw₂ Q.steps, Q.anchor + 2 ^ Q.steps * w₂, Q.diagram.lvl⟩ := by
        cases hD : Q.diagram with
        | mk h M l =>
          simp only [hD] at hhQ hMQ_eq
          subst hhQ; subst hMQ_eq; rfl
      have hinvP' : CopyInvariantLvl ⟨loggedHist P.anchor w₁ hw₁ P.steps, P.anchor + 2 ^ P.steps * w₁, P.diagram.lvl⟩ :=
        hDP_eq ▸ hinv (sub i)
      have hinvQ' : CopyInvariantLvl ⟨loggedHist Q.anchor w₂ hw₂ Q.steps, Q.anchor + 2 ^ Q.steps * w₂, Q.diagram.lvl⟩ :=
        hDQ_eq ▸ hinv (sub j)
      obtain ⟨f', haff', hraw'⟩ := loggedHist_affineWitness hw₁ hw₂ hsteps_le hinvP' hinvQ'
        hψ_lt hψ_sm hψ_lvl hφ_bd hφ_sm hφ_lvl
      -- Transport `f'` across `hDP_eq` and `hDQ_eq`
      let eP : Fin (P.diagram.M + 1) ≃ Fin (P.anchor + 2 ^ P.steps * w₁ + 1) :=
        Fin.castOrderIso (by rw [hMP_eq]) |>.toEquiv
      let eQ : Fin (Q.anchor + 2 ^ Q.steps * w₂ + 1) ≃ Fin (Q.diagram.M + 1) :=
        Fin.castOrderIso (by rw [hMQ_eq]) |>.toEquiv
      refine ⟨fun x => eQ (f' (eP x)), ?_, liftTapeMap P.anchor w₁ w₂ g₀, hraw_lift, ?_⟩
      · -- `AffineWitness P.diagram Q.diagram`
        have hcast : ∀ (D₁ D₁' : DerivedQiDiagram (k' + 1)) (D₂ D₂' : DerivedQiDiagram (k' + 1))
            (h1 : D₁ = D₁') (h2 : D₂ = D₂') (f₀ : Fin (D₁'.M + 1) → Fin (D₂'.M + 1)),
            AffineWitness D₁' D₂' f₀ →
            AffineWitness D₁ D₂ (fun x => (Fin.castOrderIso (by rw [h2])).symm (f₀ (Fin.castOrderIso (by rw [h1]) x))) := by
          rintro _ _ _ _ rfl rfl f₀ hf₀
          exact hf₀
        exact hcast P.diagram _ Q.diagram _ hDP_eq hDQ_eq f' haff'
      · -- Synchronization: `(rawImage f ⟨x + 3, _⟩).val = g x + 3`
        intro x hx
        have hcast_raw : ∀ (D₁ D₁' : DerivedQiDiagram (k' + 1)) (D₂ D₂' : DerivedQiDiagram (k' + 1))
            (h1 : D₁ = D₁') (h2 : D₂ = D₂') (f₀ : Fin (D₁'.M + 1) → Fin (D₂'.M + 1))
            (idx : Fin (D₁.M + 1)),
            (rawImage (P := D₁) (Q := D₂)
              (fun z => (Fin.castOrderIso (by rw [h2])).symm (f₀ (Fin.castOrderIso (by rw [h1]) z))) idx).val =
            (rawImage (P := D₁') (Q := D₂') f₀ (Fin.castOrderIso (by rw [h1]) idx)).val := by
          rintro _ _ _ _ rfl rfl f₀ idx
          rfl
        have hcr := hcast_raw P.diagram _ Q.diagram _ hDP_eq hDQ_eq f' ⟨x + 3, P.row_bound x hx⟩
        change (rawImage (P := P.diagram) (Q := Q.diagram)
          (fun z => (Fin.castOrderIso (by rw [hDQ_eq])).symm (f' (Fin.castOrderIso (by rw [hDP_eq]) z)))
          ⟨x + 3, P.row_bound x hx⟩).val = _
        rw [hcr, hraw']
        exact (hsync_eq x hx).symm

/-- **UNCONDITIONAL WQO THEOREM FOR `LoggedFull 1`:**
For `k = 1` (e.g., `DotDoubleTreeLiveParentFixture`), `CopyInvariantLvl` holds automatically,
so `Synchronized` is unconditionally a well-quasi-order AND rank-monotone on `LoggedFull 1`. -/
theorem loggedFull_synchronized_wqo_one :
    WellQuasiOrdered (fun P Q : LoggedFull 1 => Synchronized P.toFull Q.toFull) :=
  fun seq => loggedFull_synchronized_wqo_copyInv 1 seq (fun n => copyInvariantLvl_of_k_one (seq n).diagram)

/-! ### 6. Concrete Fixture Instantiation & `< ε₀` `R1Calculator` Checks (`by decide`) -/

/-- The repo's actual two-copy `Logged` fixture (`DotDoubleTreeLiveParentFixture`) is a
member of `LoggedFull 1`! -/
def fixtureLoggedFull : LoggedFull 1 where
  diagram := DotDoubleTreeLiveParent.checkedDiagram
  tape := DotDoubleTreeHistoryRank.child (DotDoubleTreeHistoryRank.star 2) 2
  live := F.rep (2 ^ 2) (DotDoubleTreeHistoryRank.star 2) .nil
  actual := rfl
  row_bound := fun i hi => by
    have hlen : (TapeParents (DotDoubleTreeHistoryRank.child (DotDoubleTreeHistoryRank.star 2) 2)).length = 7 := by
      decide
    change i + 3 < 10 + 1
    omega
  anchor := 6
  steps := 2
  initTape := DotDoubleTreeHistoryRank.body (DotDoubleTreeHistoryRank.star 2)
  logged := DotDoubleTreeLiveParent.actual_two_copy_history
  init_ge_two := by decide
  anchor_pos := by decide
  anchor_le := by decide
  exact_M := by decide

/-- Exact rank of `fixtureLoggedFull`: `HasRankRaw (child (star 2) 2) (ω ^ 2 + 4)`. -/
theorem fixtureLoggedFull_rank :
    HasRankRaw fixtureLoggedFull.tape (ω ^ (2 : Ordinal.{0}) + 4) := by
  have h := DotDoubleTreeHistoryRank.rank_child (DotDoubleTreeHistoryRank.star 2) 2
  rw [DotDoubleTreeHistoryRank.star_o] at h
  change HasRankRaw (DotDoubleTreeHistoryRank.child (DotDoubleTreeHistoryRank.star 2) 2)
    (ω ^ (2 : Ordinal.{0}) + 4)
  simpa using h

private def nOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def nTwo : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def nFour : ONote := ONote.oadd ONote.zero 4 ONote.zero
private def nOmegaSq : ONote := ONote.oadd nTwo 1 ONote.zero
private def nOmegaSq1 : ONote := ONote.oadd nTwo 1 nOne
private def nOmegaSq2 : ONote := ONote.oadd nTwo 1 nTwo
private def nOmegaSq4 : ONote := ONote.oadd nTwo 1 nFour

/-- `< ε₀` `R1Calculator` corroboration (`by decide`) on the fixture's exact ordinal regime:
`star 2` has rank `ω ^ 2`, `body (star 2)` (`child (star 2) 0`) has rank `ω ^ 2 + 1`,
`child (star 2) 1` has rank `ω ^ 2 + 2`, and `fixtureLoggedFull` (`child (star 2) 2`) has
rank `ω ^ 2 + 4`. -/
theorem r1calc_logged_fixture_checks :
    R1Calculator.endpoint nOmegaSq1 = nOmegaSq1 ∧
    R1Calculator.endpoint nOmegaSq2 = nOmegaSq2 ∧
    R1Calculator.endpoint nOmegaSq4 = nOmegaSq4 ∧
    R1Calculator.intervalCheck ⟨nOmegaSq1, by decide⟩ ⟨nOmegaSq1, by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨nOmegaSq2, by decide⟩ ⟨nOmegaSq2, by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨nOmegaSq4, by decide⟩ ⟨nOmegaSq4, by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨nOmegaSq1, by decide⟩ ⟨nOmegaSq4, by decide⟩ = false := by
  decide

/-! ### 7. Axiom Audits -/

#print axioms logged_hist_eq
#print axioms logged_ne_antiHist
#print axioms logged_anchor_ge_three
#print axioms logged_tapeParents_eq
#print axioms derivedPins_loggedHist
#print axioms loggedHist_affineWitness
#print axioms logged_rawPositive_lift
#print axioms loggedFull_excludes_antiHist
#print axioms loggedFull_synchronized_rank
#print axioms loggedFull_synchronized_wqo_copyInv
#print axioms loggedFull_synchronized_wqo_one
#print axioms fixtureLoggedFull
#print axioms fixtureLoggedFull_rank
#print axioms r1calc_logged_fixture_checks

end LogicUnity.CrossRepo.DoubleTreeLoggedSync
