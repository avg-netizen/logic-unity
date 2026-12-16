import LogicUnity.CrossRepo.RnAllRowCore313
import LogicUnity.CrossRepo.RnRowKComponents
import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnEncoderRawBLP
import R1Calculator.Correctness

/-!
# General Pure-`R_n` (`1 ≤ m < n`) Core Hierarchy: Incoming `R_m` Chains, `m`-Row Core Agreement, `coreBoundN m`, and Strict `canonicalAnswer m < canonicalAnswer n` Tower

Advances Components 1, 3, 6 & 8 unconditionally in `OriginalProblems.Patterns.presents`:

1. **General Incoming `R_m` Chains (`strict_higher_incoming_rowM`, `exists_strictMono_rowM_below`):**
   By induction on `m ≥ 1` using exact `Π_m`-complexity formulas `matC m` (`m` quantifier blocks)
   together with `RnRowKComponents.rowK_closed_right_of_chain` and `rowK_preds_related`,
   every proper `R j a c` (`a < c`, `j ≥ m + 1`) in any presentation `presents A b R` (both pure
   `b = false` and additive `b = true`, with `A 1, ..., A m, A j`) admits cofinal incoming `R m`
   below `a` (`∀ p < a, ∃ w < a, p < w ∧ R m w a`) and a strictly increasing ω-chain `w : ℕ → O`
   below `a` with `∀ i ≤ k, R m (w i) (w k)`.
2. **General `m`-Row Agreement & Core Bound `coreBoundN m` (`m ≥ 1`):**
   - `agree_m_row_below`: below any ordinal `c` where all allowed rows `k > m` are trivial,
     `R` agrees with `canon (· ≤ m) false` on all rows `0 ≤ r ≤ m` through `c`.
   - `coreBoundN m := ⨆ c : {c : ℕ // pattern m c}, canonicalValue m c.1`, with strict upper
     bound `canonicalValue_lt_coreBoundN` (via `addIsolatedTop`).
   - `no_proper_higher_row_le_coreBoundN`: in any pure presentation `presents A false R` with
     `A 1, ..., A m`, every proper `R k a c` (`k > m`, `A k`, `a < c`) satisfies `coreBoundN m < c`
     (and the least target's source satisfies `coreBoundN m ≤ a₀ < c₀`).
   - `all_row_coreAgreement_N`: every pure presentation `presents A false R` with `A 1, ..., A m`
     agrees with `canon (· ≤ m) false` on all rows `0 ≤ r ≤ m` through `coreBoundN m`.
3. **Exact Base Coincidences (`m = 1` and `m = 2`) & `R1Calculator` Checks:**
   - `coreBoundN_one_eq_eps0 : coreBoundN 1 = ε_ 0` and `canonicalAnswer_one_eq_eps0 : canonicalAnswer 1 = ε_ 0`.
   - `coreBoundN_two_eq_coreBound : coreBoundN 2 = coreBound`.
   - `R1Calculator.endpoint` / `intervalCheck` (`by decide`) checks below `ε₀`.
4. **General `R_m ↪ R_n` (`1 ≤ m ≤ n`) Initial-Segment Hierarchy & Strict Tower (`1 ≤ m < n`):**
   - `canonicalValue_liftCodeMN`, `canonicalRange_subset_of_le`, and exact initial-segment equality
     `canonicalRange_eq_lt_coreBoundN : canonicalRange m = {v ∈ canonicalRange n | v < coreBoundN m}`.
   - `valueIndex_liftMN_eq`: Carlson's κ-enumeration `valueIndex` is preserved verbatim across all `1 ≤ m ≤ n`.
   - `coreBoundN_strictMono` and `canonicalAnswer_strictMono`: unconditional strict hierarchies
     `ε₀ = canonicalAnswer 1 < canonicalAnswer 2 < canonicalAnswer 3 < ...` and
     `ε₀ = coreBoundN 1 < coreBound = coreBoundN 2 < coreBoundN 3 < ...`.
   - `hasValueRaw_liftMN`: functorial transfer of `RnEncoderRawBLP.HasValueRaw` across all `1 ≤ m ≤ n`.
-/

namespace LogicUnity.CrossRepo.RnGeneralCoreHierarchy

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open Order (IsSuccLimit)
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.RnAllRowCore313 (strict_row_target_isLimit)
open LogicUnity.CrossRepo.RnRowKComponents (rowK_preds_related rowK_closed_right_of_chain)
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnEncoderRawBLP (HasValueRaw hasValueRaw_iff)
open LogicUnity.CrossRepo.RnKappaRecursion
  (pureR1_rows1_iff pureR1_eps0_reaches pureR1_wall_lt_eps0 iSup_lhVal_eq_coreBound)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Exact `Π_m`-Complexity Formulas `matC m` and General Incoming `R_m` Chains -/

section IncomingRowM

/-- Shift all free variable indices in a `Matrix` by `d`. -/
private def shiftMat (d : ℕ) : Matrix → Matrix
  | .eqn i j => .eqn (i + d) (j + d)
  | .le i j => .le (i + d) (j + d)
  | .add i j k => .add (i + d) (j + d) (k + d)
  | .row r i j => .row r (i + d) (j + d)
  | .neg p => .neg (shiftMat d p)
  | .conj p q => .conj (shiftMat d p) (shiftMat d q)

private lemma shiftMat_inScope (d : ℕ) :
    ∀ (p : Matrix) (n : ℕ), p.inScope n → (shiftMat d p).inScope (n + d)
  | .eqn _ _, _, ⟨h1, h2⟩ => ⟨by omega, by omega⟩
  | .le _ _, _, ⟨h1, h2⟩ => ⟨by omega, by omega⟩
  | .add _ _ _, _, ⟨h1, h2, h3⟩ => ⟨by omega, by omega, by omega⟩
  | .row _ _ _, _, ⟨h1, h2⟩ => ⟨by omega, by omega⟩
  | .neg p, n, h => shiftMat_inScope d p n h
  | .conj p q, n, ⟨h1, h2⟩ => ⟨shiftMat_inScope d p n h1, shiftMat_inScope d q n h2⟩

private lemma eval_shiftMat {R : Rows} {A : ℕ → Prop} {b : Bool} (d : ℕ) :
    ∀ (p : Matrix) (v : ℕ → O),
      (shiftMat d p).eval R A b v ↔ p.eval R A b (fun i => v (i + d))
  | .eqn _ _, _ => Iff.rfl
  | .le _ _, _ => Iff.rfl
  | .add _ _ _, _ => Iff.rfl
  | .row _ _ _, _ => Iff.rfl
  | .neg p, v => not_congr (eval_shiftMat d p v)
  | .conj p q, v => and_congr (eval_shiftMat d p v) (eval_shiftMat d q v)

/-- Disjunction in `Matrix`. -/
private def matOr (p q : Matrix) : Matrix := .neg (.conj (.neg p) (.neg q))

private lemma matOr_inScope {p q : Matrix} {n : ℕ} (hp : p.inScope n) (hq : q.inScope n) :
    (matOr p q).inScope n := ⟨hp, hq⟩

private lemma eval_matOr {R : Rows} {A : ℕ → Prop} {b : Bool} (p q : Matrix) (v : ℕ → O) :
    (matOr p q).eval R A b v ↔ p.eval R A b v ∨ q.eval R A b v := by
  simp only [matOr, Matrix.eval]
  tauto

mutual
  /-- Combine `p` with a quantifier-free side formula `q` so that under `List.replicate k 1`,
  `attachOr k p q` factors out `∨ q.eval`. -/
  def attachOr : ℕ → Matrix → Matrix → Matrix
    | 0, p, q => matOr p q
    | k + 1, p, q => attachAnd k p (.neg (shiftMat 1 q))

  /-- Combine `p` with a quantifier-free side formula `q` so that under `List.replicate k 1`,
  `attachAnd k p q` factors out `∧ q.eval`. -/
  def attachAnd : ℕ → Matrix → Matrix → Matrix
    | 0, p, q => .conj p q
    | k + 1, p, q => attachOr k p (.neg (shiftMat 1 q))
end

private lemma attachOr_and_inScope :
    ∀ (k n : ℕ) (p q : Matrix), p.inScope (k + n) → q.inScope n →
      (attachOr k p q).inScope (k + n) ∧ (attachAnd k p q).inScope (k + n)
  | 0, n, p, q, hp, hq => by
    simp only [Nat.zero_add] at hp ⊢
    exact ⟨matOr_inScope hp hq, ⟨hp, hq⟩⟩
  | k + 1, n, p, q, hp, hq => by
    have hq1 : (OriginalProblems.Patterns.Matrix.neg (shiftMat 1 q)).inScope (1 + n) := by
      simp only [Matrix.inScope]
      simpa [Nat.add_comm] using shiftMat_inScope 1 q n hq
    have hp' : p.inScope (k + (1 + n)) := by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp
    have ih := attachOr_and_inScope k (1 + n) p (.neg (shiftMat 1 q)) hp' hq1
    have heq : k + (1 + n) = k + 1 + n := by omega
    rw [heq] at ih
    exact ⟨ih.2, ih.1⟩

private lemma push1_shift (x : O) (v : ℕ → O) (i : ℕ) :
    push 1 (fun _ : Fin 1 => x) v (i + 1) = v i := by
  simp [push]

private lemma eval_shift1_push1 {R : Rows} {A : ℕ → Prop} {b : Bool}
    (q : Matrix) (x : O) (v : ℕ → O) :
    (shiftMat 1 q).eval R A b (push 1 (fun _ : Fin 1 => x) v) ↔ q.eval R A b v := by
  rw [eval_shiftMat]
  have hfun : (fun i => push 1 (fun _ : Fin 1 => x) v (i + 1)) = v :=
    funext (push1_shift x v)
  rw [hfun]

private lemma sigma_one_rep {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O}
    (p : Matrix) (bs : List ℕ) (v : ℕ → O) :
    sigma R A b L p (1 :: bs) v ↔
      ∃ x < L, ¬ sigma R A b L p bs (push 1 (fun _ : Fin 1 => x) v) := by
  simp only [sigma]
  constructor
  · rintro ⟨a, ha, h⟩
    refine ⟨a 0, ha 0, ?_⟩
    have ha' : (fun _ : Fin 1 => a 0) = a := funext fun i => by fin_cases i; rfl
    rwa [ha']
  · rintro ⟨x, hx, h⟩
    exact ⟨fun _ => x, fun _ => hx, h⟩

/-- Key polarity lemma: `attachOr k` and `attachAnd k` factor a quantifier-free side condition `q`
out of `sigma _ (List.replicate k 1)` whenever `0 < L`. -/
private lemma sigma_attachOr_and {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} (hL : 0 < L) :
    ∀ (k : ℕ) (p q : Matrix) (v : ℕ → O),
      (sigma R A b L (attachOr k p q) (List.replicate k 1) v ↔
        sigma R A b L p (List.replicate k 1) v ∨ q.eval R A b v) ∧
      (sigma R A b L (attachAnd k p q) (List.replicate k 1) v ↔
        sigma R A b L p (List.replicate k 1) v ∧ q.eval R A b v)
  | 0, p, q, v => by
    simp [attachOr, attachAnd, sigma, eval_matOr, Matrix.eval]
  | k + 1, p, q, v => by
    constructor
    · rw [List.replicate_succ, sigma_one_rep, sigma_one_rep]
      simp only [attachOr]
      constructor
      · rintro ⟨x, hx, h⟩
        rw [(sigma_attachOr_and hL k p (.neg (shiftMat 1 q)) _).2] at h
        simp only [Matrix.eval, eval_shift1_push1, not_and, not_not] at h
        by_cases hq : q.eval R A b v
        · exact Or.inr hq
        · exact Or.inl ⟨x, hx, fun hs => hq (h hs)⟩
      · rintro (⟨x, hx, h⟩ | hq)
        · refine ⟨x, hx, ?_⟩
          rw [(sigma_attachOr_and hL k p (.neg (shiftMat 1 q)) _).2]
          exact fun ⟨hs, _⟩ => h hs
        · refine ⟨0, hL, ?_⟩
          rw [(sigma_attachOr_and hL k p (.neg (shiftMat 1 q)) _).2]
          simp [Matrix.eval, eval_shift1_push1, hq]
    · rw [List.replicate_succ, sigma_one_rep, sigma_one_rep]
      simp only [attachAnd]
      constructor
      · rintro ⟨x, hx, h⟩
        rw [(sigma_attachOr_and hL k p (.neg (shiftMat 1 q)) _).1] at h
        simp only [Matrix.eval, eval_shift1_push1, not_or, not_not] at h
        exact ⟨⟨x, hx, h.1⟩, h.2⟩
      · rintro ⟨⟨x, hx, h⟩, hq⟩
        refine ⟨x, hx, ?_⟩
        rw [(sigma_attachOr_and hL k p (.neg (shiftMat 1 q)) _).1]
        simp [Matrix.eval, eval_shift1_push1, h, hq]

/-- `matC m` (`m ≥ 1`) is the exact `m`-block matrix such that `¬ sigma L (matC m) (replicate m 1) v`
expresses the `Π_m` property `C_m(v 0)` in a limit ordinal `L`:
- `C_1(w) ↔ ∀ z < L, w < z → R 1 w z`
- `C_{m+1}(w) ↔ ∀ z < L, w < z → C_m(z) → R (m + 1) w z`. -/
private def matC : ℕ → Matrix
  | 0 => .eqn 0 0 -- unused
  | 1 => .neg (.conj (.neg (.le 0 1)) (.neg (.row 1 1 0)))
  | m + 2 => attachOr (m + 1) (matC (m + 1)) (matOr (.le 0 1) (.row (m + 2) 1 0))

private lemma matC_inScope : ∀ m ≥ 1, ∀ n ≥ 1, (matC m).inScope (m + n)
  | 0, h, _, _ => absurd h (by decide)
  | 1, _, n, hn => by
    simp only [matC, Matrix.inScope]
    exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  | m + 2, _, n, hn => by
    have ih := matC_inScope (m + 1) (by omega) (n + 1) (by omega)
    have hq : (matOr (.le 0 1) (.row (m + 2) 1 0)).inScope (n + 1) := by
      simp only [matOr, Matrix.inScope]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have h1 := (attachOr_and_inScope (m + 1) (n + 1) (matC (m + 1)) _ ih hq).1
    have heq : m + 1 + (n + 1) = m + 2 + n := by omega
    rwa [heq] at h1

/-- `matExC m` (`m ≥ 1`) is the `(m + 1)`-block matrix such that
`sigma L (matExC m) (replicate (m + 1) 1) (fun _ => p)` expresses `∃ w < L, p < w ∧ C_m(w)`. -/
private def matExC (m : ℕ) : Matrix :=
  attachOr m (matC m) (.le 0 1)

private lemma matExC_inScope {m : ℕ} (hm : 1 ≤ m) {n : ℕ} (hn : 1 ≤ n) :
    (matExC m).inScope (m + 1 + n) := by
  have hc := matC_inScope m hm (1 + n) (by omega)
  have hq : (Matrix.le 0 1).inScope (1 + n) := ⟨by omega, by omega⟩
  have h1 := (attachOr_and_inScope m (1 + n) (matC m) (.le 0 1) hc hq).1
  have heq : m + (1 + n) = m + 1 + n := by omega
  rwa [heq] at h1

/-- Semantic evaluation of `¬ sigma L (matC m) (replicate m 1) v` as the inductive `Π_m`
predicate `CProp R L m (v 0)`. -/
private def CProp (R : Rows) (L : O) : ℕ → O → Prop
  | 0, _ => True
  | 1, w => ∀ z < L, w < z → R 1 w z
  | m + 2, w => ∀ z < L, w < z → CProp R L (m + 1) z → R (m + 2) w z

private lemma not_sigma_matC_iff {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} (hL : 0 < L) :
    ∀ (m : ℕ), 1 ≤ m → (∀ r, 1 ≤ r → r ≤ m → A r) → ∀ (v : ℕ → O),
      ¬ sigma R A b L (matC m) (List.replicate m 1) v ↔ CProp R L m (v 0)
  | 0, hm, _, _ => absurd hm (by decide)
  | 1, _, hA, v => by
    rw [List.replicate_one, sigma_one_rep]
    simp only [sigma, matC, Matrix.eval, push, hA 1 le_rfl le_rfl, not_exists, not_and,
      not_not, CProp, true_and]
    constructor
    · intro h z hz hwz
      have h1 := h z hz
      simp only [show (0 : ℕ) < 1 by decide, ↓reduceDIte, show ¬((1 : ℕ) < 1) by decide,
        Nat.sub_self] at h1
      exact h1 (not_le.2 hwz)
    · intro h z hz hnle
      simp only [show (0 : ℕ) < 1 by decide, ↓reduceDIte, show ¬((1 : ℕ) < 1) by decide,
        Nat.sub_self] at hnle ⊢
      exact h z hz (not_le.1 hnle)
  | m + 2, _, hA, v => by
    rw [List.replicate_succ, sigma_one_rep]
    simp only [not_exists, not_and, not_not, matC, CProp]
    constructor
    · intro h z hz hwz hcz
      have h1 := (sigma_attachOr_and hL (m + 1) (matC (m + 1))
        (matOr (.le 0 1) (.row (m + 2) 1 0)) (push 1 (fun _ : Fin 1 => z) v)).1.mp (h z hz)
      rcases h1 with hsig | hor
      · have hnot : ¬ sigma R A b L (matC (m + 1)) (List.replicate (m + 1) 1)
            (push 1 (fun _ : Fin 1 => z) v) :=
          (not_sigma_matC_iff hL (m + 1) (by omega)
            (fun r hr1 hr2 => hA r hr1 (by omega)) _).2 (by simpa [push] using hcz)
        exact absurd hsig hnot
      · rw [eval_matOr] at hor
        simp only [Matrix.eval, push, hA (m + 2) (by omega) le_rfl, true_and,
          show (0 : ℕ) < 1 by decide, ↓reduceDIte, show ¬((1 : ℕ) < 1) by decide,
          Nat.sub_self] at hor
        rcases hor with hle | hr
        · exact absurd hwz hle.not_gt
        · exact hr
    · intro h z hz
      rw [(sigma_attachOr_and hL (m + 1) (matC (m + 1))
        (matOr (.le 0 1) (.row (m + 2) 1 0)) (push 1 (fun _ : Fin 1 => z) v)).1]
      by_cases hcz : CProp R L (m + 1) z
      · right
        rw [eval_matOr]
        simp only [Matrix.eval, push, hA (m + 2) (by omega) le_rfl, true_and,
          show (0 : ℕ) < 1 by decide, ↓reduceDIte, show ¬((1 : ℕ) < 1) by decide,
          Nat.sub_self]
        by_cases hwz : v 0 < z
        · exact Or.inr (h z hz hwz hcz)
        · exact Or.inl (not_lt.1 hwz)
      · left
        by_contra hnsig
        exact hcz ((not_sigma_matC_iff hL (m + 1) (by omega)
          (fun r hr1 hr2 => hA r hr1 (by omega)) (push 1 (fun _ : Fin 1 => z) v)).1 hnsig)

private lemma sigma_matExC_iff {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} (hL : 0 < L)
    {m : ℕ} (hm : 1 ≤ m) (hA : ∀ r, 1 ≤ r → r ≤ m → A r) (v : ℕ → O) :
    sigma R A b L (matExC m) (List.replicate (m + 1) 1) v ↔
      ∃ w < L, v 0 < w ∧ CProp R L m w := by
  rw [List.replicate_succ, sigma_one_rep]
  refine exists_congr fun w => and_congr_right fun _ => ?_
  unfold matExC
  rw [(sigma_attachOr_and hL m (matC m) (.le 0 1) (push 1 (fun _ : Fin 1 => w) v)).1]
  rw [not_or, not_sigma_matC_iff hL m hm hA]
  simp only [Matrix.eval, push, not_le, show (0 : ℕ) < 1 by decide, ↓reduceDIte,
    show ¬((1 : ℕ) < 1) by decide, Nat.sub_self]
  exact and_comm

private lemma not_sigma_forall_matExC_iff {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} (hL : 0 < L)
    {m : ℕ} (hm : 1 ≤ m) (hA : ∀ r, 1 ≤ r → r ≤ m → A r) (v : ℕ → O) :
    ¬ sigma R A b L (matExC m) (List.replicate (m + 2) 1) v ↔
      ∀ p < L, ∃ w < L, p < w ∧ CProp R L m w := by
  rw [List.replicate_succ, sigma_one_rep]
  simp only [not_exists, not_and, not_not]
  refine forall_congr' fun p => imp_congr_right fun _ => ?_
  rw [sigma_matExC_iff hL hm hA]
  simp [push]

/-- Soundness and completeness of `CProp R L m w` relative to `R m w L` at a limit ordinal `L`. -/
private lemma CProp_iff_rowM {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {L : O} (hL : IsSuccLimit L) :
    ∀ (m : ℕ), 1 ≤ m → (∀ r, 1 ≤ r → r ≤ m → A r) →
      (∀ r, 1 ≤ r → r < m → ∀ p < L, ∃ w < L, p < w ∧ CProp R L r w) →
      ∀ w < L, CProp R L m w ↔ R m w L
  | 0, hm, _, _, _, _ => absurd hm (by decide)
  | 1, _, hA, _, w, hwL => by
    constructor
    · intro hc
      exact rowOne_right_at_limit hR (hA 1 le_rfl le_rfl) hwL
        (fun q hq => hL.isSuccPrelimit.lt_iff_exists_lt.mp hq) (fun z hwz hzL => by
          rcases lt_or_eq_of_le hwz with hlt | rfl
          · exact hc z hzL hlt
          · exact row_reflexive hR Nat.one_pos (hA 1 le_rfl le_rfl) w)
    · intro h1wL z hzL hwz
      exact rowOne_between hR (hA 1 le_rfl le_rfl) hwz.le hzL.le h1wL
  | m + 2, _, hA, hcof, w, hwL => by
    have hprev : ∀ z < L, CProp R L (m + 1) z ↔ R (m + 1) z L :=
      CProp_iff_rowM hR hL (m + 1) (by omega) (fun r hr1 hr2 => hA r hr1 (by omega))
        (fun r hr1 hr2 => hcof r hr1 (by omega))
    constructor
    · intro hc
      let S : Set O := {z | z < L ∧ w < z ∧ CProp R L (m + 1) z}
      have hSne : S.Nonempty := by
        obtain ⟨z, hzL, hwz, hcz⟩ := hcof (m + 1) (by omega) (by omega) w hwL
        exact ⟨z, hzL, hwz, hcz⟩
      have hSbdd : BddAbove S := ⟨L, fun z hz => hz.1.le⟩
      have hsSup : sSup S = L := by
        apply le_antisymm (csSup_le hSne fun z hz => hz.1.le)
        by_contra hlt
        have hlt' : sSup S < L := lt_of_not_ge hlt
        obtain ⟨z, hzL, hgz, hcz⟩ := hcof (m + 1) (by omega) (by omega) (max w (sSup S))
          (max_lt hwL hlt')
        have hzS : z ∈ S := ⟨hzL, (le_max_left _ _).trans_lt hgz, hcz⟩
        exact ((le_max_right _ _).trans_lt hgz).not_ge (le_csSup hSbdd hzS)
      rw [← hsSup]
      refine rowK_closed_right_of_chain hR (m + 2) (by omega) hA hSne hSbdd
        (fun z hz => hc z hz.1 hz.2.1 hz.2.2) ?_
      intro _ y hy z hz hyz
      have hyR : R (m + 1) y L := (hprev y hy.1).1 hy.2.2
      have hzR : R (m + 1) z L := (hprev z hz.1).1 hz.2.2
      exact rowK_preds_related hR (by omega) (fun r hr1 hr2 => hA r hr1 (by omega)) hyz hyR hzR
    · intro hmwL z hzL hwz hcz
      have hzR : R (m + 1) z L := (hprev z hzL).1 hcz
      exact R3FirstLaws.row_succ_respects hR (by omega)
        (hA (m + 1) (by omega) (by omega)) (hA (m + 2) (by omega) le_rfl)
        hwz.le hmwL hzR

/-- **General incoming `R m` reflection (for ALL `m ≥ 1`, both pure `b = false` and additive `b = true`).**
From any proper `R j a c` (`a < c`, `j ≥ m + 1`), incoming `R m` is cofinal in `a`. -/
theorem strict_higher_incoming_rowM {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) :
    ∀ (m : ℕ), 1 ≤ m → (∀ r, 1 ≤ r → r ≤ m → A r) →
      ∀ {j : ℕ}, m + 1 ≤ j → A j → ∀ {a c : O}, a < c → R j a c →
        ∀ p < a, ∃ w < a, p < w ∧ R m w a
  | 0, hm, _, _, _, _, _, _, _, _, _, _ => absurd hm (by decide)
  | 1, _, hA, j, hj, hJ, a, c, hac, h, p, hp =>
      strict_higher_incoming_rowOne hR (hA 1 le_rfl le_rfl) hj hJ hac h p hp
  | m + 2, _, hA, j, hj, hJ, a, c, hac, h, p, hp => by
    have hA_le : ∀ r, 1 ≤ r → r ≤ m + 1 → A r := fun r hr1 hr2 => hA r hr1 (by omega)
    have hAlim : IsSuccLimit a := strict_row_source_isLimit hR (by omega) hJ hac h
    have hClim : IsSuccLimit c :=
      strict_row_target_isLimit hR (hA 2 (by omega) (by omega)) (by omega) hJ hac h
    -- By IH, for every `1 ≤ r ≤ m + 1`, `R r · a` is cofinal in `a`.
    have hcof_a_R : ∀ r, 1 ≤ r → r ≤ m + 1 → ∀ q < a, ∃ w < a, q < w ∧ R r w a := by
      intro r hr1 hr2
      exact strict_higher_incoming_rowM hR r hr1 (fun s hs1 hs2 => hA s hs1 (by omega))
        (by omega) hJ hac h
    -- Convert to `CProp R a r` cofinality by strong induction on `r ≤ m + 1`.
    have hcof_a_C : ∀ r, 1 ≤ r → r ≤ m + 1 → ∀ q < a, ∃ w < a, q < w ∧ CProp R a r w := by
      intro r
      induction r using Nat.strong_induction_on with
      | h r ihr =>
        intro hr1 hr2 q hq
        obtain ⟨w, hwa, hqw, hrwa⟩ := hcof_a_R r hr1 hr2 q hq
        have hC := (CProp_iff_rowM hR hAlim r hr1 (fun s hs1 hs2 => hA s hs1 (by omega))
          (fun s hs1 hs2 => ihr s hs2 hs1 (by omega)) w hwa).2 hrwa
        exact ⟨w, hwa, hqw, hC⟩
    -- Transfer `CProp` cofinality from `a` to `c` via `R j a c` (`r + 2 ≤ m + 3 ≤ j`).
    have hcof_c_C : ∀ r, 1 ≤ r → r ≤ m + 1 → ∀ q < c, ∃ w < c, q < w ∧ CProp R c r w := by
      intro r hr1 hr2
      have hAr : ∀ s, 1 ≤ s → s ≤ r → A s := fun s hs1 hs2 => hA s hs1 (by omega)
      have hnsig_a : ¬ sigma R A b a (matExC r) (List.replicate (r + 2) 1) (fun _ => 0) :=
        (not_sigma_forall_matExC_iff hAlim.bot_lt hr1 hAr _).2 (hcof_a_C r hr1 hr2)
      have hlen : (List.replicate (r + 2) 1).length ≤ j := by simp; omega
      have hsc : (matExC r).inScope ((List.replicate (r + 2) 1).sum + 0) := by
        have hsum : (List.replicate (r + 2) 1).sum = r + 1 + 1 := by simp
        rw [hsum, Nat.add_zero]
        exact matExC_inScope hr1 le_rfl
      have hnsig_c : ¬ sigma R A b c (matExC r) (List.replicate (r + 2) 1) (fun _ => 0) := by
        rwa [← ((hR.2 j (by omega) hJ a c).mp h).2 _ hlen 0 _ hsc (fun _ => 0)
          (fun _ h0 => absurd h0 (Nat.not_lt_zero _))]
      exact (not_sigma_forall_matExC_iff hClim.bot_lt hr1 hAr _).1 hnsig_c
    -- Therefore `CProp R c (m + 1) z ↔ R (m + 1) z c` for all `z < c`.
    have hC_c_prev : ∀ z < c, CProp R c (m + 1) z ↔ R (m + 1) z c :=
      CProp_iff_rowM hR hClim (m + 1) (by omega) hA_le
        (fun r hr1 hr2 => hcof_c_C r hr1 (by omega))
    -- Witness `∃ w < c, p < w ∧ CProp R c (m + 2) w` at `w = a < c`!
    have hCa_in_c : CProp R c (m + 2) a := by
      intro z hzc haz hcz
      have hzR : R (m + 1) z c := (hC_c_prev z hzc).1 hcz
      have haR : R (m + 2) a c :=
        presented_row_down hR (hA (m + 2) (by omega) le_rfl) hJ (by omega) h
      exact R3FirstLaws.row_succ_respects hR (by omega)
        (hA (m + 1) (by omega) (by omega)) (hA (m + 2) (by omega) le_rfl)
        haz.le haR hzR
    have hsig_c : sigma R A b c (matExC (m + 2)) (List.replicate (m + 3) 1) (fun _ => p) :=
      (sigma_matExC_iff hClim.bot_lt (by omega) hA _).2 ⟨a, hac, hp, hCa_in_c⟩
    -- Reflect `Σ_{m+3}` formula down from `c` to `a` via `R j a c` (`m + 3 ≤ j`).
    have hlen : (List.replicate (m + 3) 1).length ≤ j := by simp; omega
    have hsc : (matExC (m + 2)).inScope ((List.replicate (m + 3) 1).sum + 1) := by
      have hsum : (List.replicate (m + 3) 1).sum = m + 2 + 1 := by simp
      rw [hsum]
      exact matExC_inScope (by omega) le_rfl
    have hsig_a : sigma R A b a (matExC (m + 2)) (List.replicate (m + 3) 1) (fun _ => p) :=
      (((hR.2 j (by omega) hJ a c).mp h).2 _ hlen 1 _ hsc (fun _ => p)
        (fun _ _ => hp)).mpr hsig_c
    obtain ⟨w, hwa, hpw, hCw⟩ := (sigma_matExC_iff hAlim.bot_lt (by omega) hA _).1 hsig_a
    have hRw : R (m + 2) w a :=
      (CProp_iff_rowM hR hAlim (m + 2) (by omega) hA
        (fun r hr1 hr2 => hcof_a_C r hr1 (by omega)) w hwa).1 hCw
    exact ⟨w, hwa, hpw, hRw⟩

/-- **General strictly increasing `ω`-chain of `R m`-related ordinals below `a` (ALL `m ≥ 1`).** -/
theorem exists_strictMono_rowM_below {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {m : ℕ} (hm : 1 ≤ m) (hA : ∀ r, 1 ≤ r → r ≤ m → A r)
    {j : ℕ} (hj : m + 1 ≤ j) (hJ : A j) {a c : O} (hac : a < c) (h : R j a c) :
    ∃ w : ℕ → O, StrictMono w ∧ (∀ n, w n < a) ∧ ∀ i k, i ≤ k → R m (w i) (w k) := by
  have hAlim := strict_row_source_isLimit hR (by omega) hJ hac h
  have hstep := strict_higher_incoming_rowM hR m hm hA hj hJ hac h
  let step : {x : O // x < a} → {x : O // x < a} := fun x =>
    ⟨Classical.choose (hstep x.1 x.2), (Classical.choose_spec (hstep x.1 x.2)).1⟩
  have hstep_gt : ∀ x : {x : O // x < a}, x.1 < (step x).1 := fun x =>
    (Classical.choose_spec (hstep x.1 x.2)).2.1
  have hstep_rm : ∀ x : {x : O // x < a}, R m (step x).1 a := fun x =>
    (Classical.choose_spec (hstep x.1 x.2)).2.2
  let w₀ : {x : O // x < a} := step ⟨0, hAlim.bot_lt⟩
  let seq : ℕ → {x : O // x < a} := fun n => step^[n] w₀
  have hmono : StrictMono (fun n => (seq n).1) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change (step^[n] w₀).1 < (step^[n + 1] w₀).1
    rw [Function.iterate_succ_apply']
    exact hstep_gt _
  have hrma : ∀ n, R m (seq n).1 a := by
    intro n
    cases n with
    | zero => exact hstep_rm ⟨0, hAlim.bot_lt⟩
    | succ k =>
      change R m (step^[k + 1] w₀).1 a
      rw [Function.iterate_succ_apply']
      exact hstep_rm _
  refine ⟨fun n => (seq n).1, hmono, fun n => (seq n).2, fun i k hik => ?_⟩
  exact rowK_preds_related hR hm hA (hmono.monotone hik) (hrma i) (hrma k)

end IncomingRowM


/-! ### 2. General `m`-Row Agreement Below Any Higher-Row-Trivial Cut (`m ≥ 1`) -/

section LowAgreementN

private noncomputable def elimHighN (m : ℕ) (A : ℕ → Prop) : Matrix → Matrix
  | .eqn i j => .eqn i j
  | .le i j => .le i j
  | .add i j l => .add i j l
  | .row r i j =>
      if r = 0 then (if A 0 then .le i j else .neg (.eqn i i))
      else if r ≤ m then .row r i j
      else if A r then .eqn i j
      else .neg (.eqn i i)
  | .neg p => .neg (elimHighN m A p)
  | .conj p q => .conj (elimHighN m A p) (elimHighN m A q)

private lemma elimHighN_inScope (m : ℕ) (A : ℕ → Prop) :
    ∀ (p : Matrix) (n : ℕ), p.inScope n → (elimHighN m A p).inScope n
  | .eqn _ _, _, h => h
  | .le _ _, _, h => h
  | .add _ _ _, _, h => h
  | .row r i j, _, h => by
      simp only [Matrix.inScope] at h
      simp only [elimHighN]
      split_ifs <;> simp [Matrix.inScope, h.1, h.2]
  | .neg p, n, h => elimHighN_inScope m A p n h
  | .conj p q, n, h => ⟨elimHighN_inScope m A p n h.1, elimHighN_inScope m A q n h.2⟩

private def elimZeroN (m : ℕ) : Matrix → Matrix
  | .eqn i j => .eqn i j
  | .le i j => .le i j
  | .add i j l => .add i j l
  | .row r i j =>
      if r = 0 then .le i j
      else if r ≤ m then .row r i j
      else .neg (.eqn i i)
  | .neg p => .neg (elimZeroN m p)
  | .conj p q => .conj (elimZeroN m p) (elimZeroN m q)

private lemma elimZeroN_inScope (m : ℕ) :
    ∀ (p : Matrix) (n : ℕ), p.inScope n → (elimZeroN m p).inScope n
  | .eqn _ _, _, h => h
  | .le _ _, _, h => h
  | .add _ _ _, _, h => h
  | .row r i j, _, h => by
      simp only [Matrix.inScope] at h
      simp only [elimZeroN]
      split_ifs <;> simp [Matrix.inScope, h.1, h.2]
  | .neg p, n, h => elimZeroN_inScope m p n h
  | .conj p q, n, h => ⟨elimZeroN_inScope m p n h.1, elimZeroN_inScope m q n h.2⟩

private lemma eval_elimHighN {R Rm : Rows} {A : ℕ → Prop} {m : ℕ}
    (hR : presents A false R) (hA : ∀ r, 1 ≤ r → r ≤ m → A r) {c y : O} (hyc : y ≤ c)
    (hTriv : ∀ k, m + 1 ≤ k → A k → ∀ x z, z < c → (R k x z ↔ x = z))
    (hIH : ∀ k ≤ m, ∀ x z, z < y → (R k x z ↔ Rm k x z)) :
    ∀ (p : Matrix) (n : ℕ) (v : ℕ → O), p.inScope n → (∀ i < n, v i < y) →
      (p.eval R A false v ↔ (elimHighN m A p).eval Rm (· ≤ m) false v)
  | .eqn _ _, _, _, _, _ => Iff.rfl
  | .le _ _, _, _, _, _ => Iff.rfl
  | .add _ _ _, _, _, _, _ => Iff.rfl
  | .row r i j, n, v, hs, hv => by
      simp only [Matrix.inScope] at hs
      simp only [elimHighN]
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hA0 : A 0
        · simp [Matrix.eval, hA0, hR.1]
        · simp [Matrix.eval, hA0]
      · by_cases hrm : r ≤ m
        · have hAr : A r := hA r (by omega) hrm
          simp [Matrix.eval, hr0, hrm, hAr, hIH r hrm _ _ (hv j hs.2)]
        · have hrm1 : m + 1 ≤ r := by omega
          by_cases hAr : A r
          · simp [Matrix.eval, hr0, hrm, hAr,
              hTriv r hrm1 hAr _ _ ((hv j hs.2).trans_le hyc)]
          · simp [Matrix.eval, hr0, hrm, hAr]
  | .neg p, n, v, hs, hv => not_congr (eval_elimHighN hR hA hyc hTriv hIH p n v hs hv)
  | .conj p q, n, v, hs, hv =>
      and_congr (eval_elimHighN hR hA hyc hTriv hIH p n v hs.1 hv)
        (eval_elimHighN hR hA hyc hTriv hIH q n v hs.2 hv)

private lemma eval_elimZeroN {R Rm : Rows} {A : ℕ → Prop} {m : ℕ}
    (hRm : presents (· ≤ m) false Rm) (hA : ∀ r, 1 ≤ r → r ≤ m → A r) {y : O}
    (hIH : ∀ k ≤ m, ∀ x z, z < y → (R k x z ↔ Rm k x z)) :
    ∀ (p : Matrix) (n : ℕ) (v : ℕ → O), p.inScope n → (∀ i < n, v i < y) →
      (p.eval Rm (· ≤ m) false v ↔ (elimZeroN m p).eval R A false v)
  | .eqn _ _, _, _, _, _ => Iff.rfl
  | .le _ _, _, _, _, _ => Iff.rfl
  | .add _ _ _, _, _, _, _ => Iff.rfl
  | .row r i j, n, v, hs, hv => by
      simp only [Matrix.inScope] at hs
      simp only [elimZeroN]
      by_cases hr0 : r = 0
      · subst hr0
        simp [Matrix.eval, hRm.1]
      · by_cases hrm : r ≤ m
        · have hAr : A r := hA r (by omega) hrm
          simp [Matrix.eval, hr0, hrm, hAr, hIH r hrm _ _ (hv j hs.2)]
        · simp [Matrix.eval, hr0, hrm]
  | .neg p, n, v, hs, hv => not_congr (eval_elimZeroN hRm hA hIH p n v hs hv)
  | .conj p q, n, v, hs, hv =>
      and_congr (eval_elimZeroN hRm hA hIH p n v hs.1 hv)
        (eval_elimZeroN hRm hA hIH q n v hs.2 hv)

private lemma sigma_elimHighN {R Rm : Rows} {A : ℕ → Prop} {m : ℕ}
    (hR : presents A false R) (hA : ∀ r, 1 ≤ r → r ≤ m → A r) {c y : O} (hyc : y ≤ c)
    (hTriv : ∀ k, m + 1 ≤ k → A k → ∀ x z, z < c → (R k x z ↔ x = z))
    (hIH : ∀ k ≤ m, ∀ x z, z < y → (R k x z ↔ Rm k x z))
    (p : Matrix) :
    ∀ (blocks : List ℕ) (bound : O) (n : ℕ) (v : ℕ → O), bound ≤ y →
      p.inScope (blocks.sum + n) → (∀ i < n, v i < y) →
      (sigma R A false bound p blocks v ↔
        sigma Rm (· ≤ m) false bound (elimHighN m A p) blocks v)
  | [], bound, n, v, _, hs, hv => by
      simp only [sigma]
      exact eval_elimHighN hR hA hyc hTriv hIH p n v (by simpa using hs) hv
  | k :: ks, bound, n, v, hb, hs, hv => by
      simp only [sigma]
      refine exists_congr fun a => and_congr_right fun ha => not_congr ?_
      have hsum : ks.sum + (k + n) = (k :: ks).sum + n := by
        simp only [List.sum_cons]; omega
      refine sigma_elimHighN hR hA hyc hTriv hIH p ks bound (k + n) _ hb (hsum ▸ hs) ?_
      intro i hi
      by_cases hik : i < k
      · simp only [hik, dite_true]; exact (ha _).trans_le hb
      · simp only [hik, dite_false]; exact hv _ (by omega)

private lemma sigma_elimZeroN {R Rm : Rows} {A : ℕ → Prop} {m : ℕ}
    (hRm : presents (· ≤ m) false Rm) (hA : ∀ r, 1 ≤ r → r ≤ m → A r) {y : O}
    (hIH : ∀ k ≤ m, ∀ x z, z < y → (R k x z ↔ Rm k x z))
    (p : Matrix) :
    ∀ (blocks : List ℕ) (bound : O) (n : ℕ) (v : ℕ → O), bound ≤ y →
      p.inScope (blocks.sum + n) → (∀ i < n, v i < y) →
      (sigma Rm (· ≤ m) false bound p blocks v ↔
        sigma R A false bound (elimZeroN m p) blocks v)
  | [], bound, n, v, _, hs, hv => by
      simp only [sigma]
      exact eval_elimZeroN hRm hA hIH p n v (by simpa using hs) hv
  | k :: ks, bound, n, v, hb, hs, hv => by
      simp only [sigma]
      refine exists_congr fun a => and_congr_right fun ha => not_congr ?_
      have hsum : ks.sum + (k + n) = (k :: ks).sum + n := by
        simp only [List.sum_cons]; omega
      refine sigma_elimZeroN hRm hA hIH p ks bound (k + n) _ hb (hsum ▸ hs) ?_
      intro i hi
      by_cases hik : i < k
      · simp only [hik, dite_true]; exact (ha _).trans_le hb
      · simp only [hik, dite_false]; exact hv _ (by omega)

/-- **General `m`-row agreement below any cut `c` where all allowed rows `k > m` are trivial.**
Works for every `m ≥ 1` and every pure presentation `presents A false R` with `A 1, ..., A m`. -/
theorem agree_m_row_below {R Rm : Rows} {A : ℕ → Prop} {m : ℕ}
    (hR : presents A false R) (hA : ∀ r, 1 ≤ r → r ≤ m → A r)
    (hRm : presents (· ≤ m) false Rm) {c : O}
    (hTriv : ∀ k, m + 1 ≤ k → A k → ∀ x z, z < c → (R k x z ↔ x = z)) :
    ∀ y ≤ c, ∀ k ≤ m, ∀ x, R k x y ↔ Rm k x y := by
  intro y
  refine WellFoundedLT.induction
    (motive := fun y => y ≤ c → ∀ k ≤ m, ∀ x, R k x y ↔ Rm k x y) y ?_
  intro y ih hyc k hk x
  have hIH : ∀ r ≤ m, ∀ u v, v < y → (R r u v ↔ Rm r u v) :=
    fun r hr u v hv => ih v hv (hv.le.trans hyc) r hr u
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [hR.1, hRm.1]
  · have hAk : A k := hA k hpos hk
    rw [hR.2 k hpos hAk, hRm.2 k hpos hk]
    refine and_congr_right fun hxy => ⟨fun h blocks hlen n p hs v hv => ?_,
      fun h blocks hlen n p hs v hv => ?_⟩
    · have h' := h blocks hlen n (elimZeroN m p) (elimZeroN_inScope m p _ hs) v hv
      rw [sigma_elimZeroN hRm hA hIH p blocks x n v hxy hs (fun i hi => (hv i hi).trans_le hxy),
        sigma_elimZeroN hRm hA hIH p blocks y n v le_rfl hs (fun i hi => (hv i hi).trans_le hxy)]
      exact h'
    · have h' := h blocks hlen n (elimHighN m A p) (elimHighN_inScope m A p _ hs) v hv
      rw [sigma_elimHighN hR hA hyc hTriv hIH p blocks x n v hxy hs
            (fun i hi => (hv i hi).trans_le hxy),
        sigma_elimHighN hR hA hyc hTriv hIH p blocks y n v le_rfl hs
            (fun i hi => (hv i hi).trans_le hxy)]
      exact h'

end LowAgreementN

/-! ### 3. General Order-`m` Core Bound `coreBoundN m` and All-Row Core Agreement (`m ≥ 1`) -/

section CoreBoundN

/-- The order-`m` pure core bound: the supremum of all canonical unmarked order-`m` pattern
values `canonicalValue m c`. -/
noncomputable def coreBoundN (m : ℕ) : O :=
  ⨆ c : {c : ℕ // pattern m c}, canonicalValue m c.1

/-- In any valid order-`m` pattern `c`, every row relation `r ≤ m` respects `≤`. -/
lemma pattern_rel_le {m c : ℕ} (hc : pattern m c) :
    ∀ r ≤ m, ∀ {i j : ℕ}, i < size c → j < size c → rel c r i j → i ≤ j
  | 0, _, _, _, _, _, h => by simpa [rel] using h
  | r + 1, hr, i, j, hi, hj, h =>
      pattern_rel_le hc r (by omega) hi hj ((hc.2 r (by omega) i hi j hj j hj).2.1 h)

/-- Append an isolated top point to an order-`m` pattern code `c`. -/
@[irreducible] noncomputable def addIsolatedTop (m c : ℕ) : ℕ :=
  encodeMatrix m (size c + 1) (fun k i j =>
    if i < size c ∧ j < size c then decide (rel c k i j) else decide (i = j))

lemma addIsolatedTop_size (m c : ℕ) : size (addIsolatedTop m c) = size c + 1 := by
  unfold addIsolatedTop; exact size_encodeMatrix _ _ _

lemma addIsolatedTop_rel_lt {m c k i j : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hi : i < size c) (hj : j < size c) :
    rel (addIsolatedTop m c) k i j ↔ rel c k i j := by
  unfold addIsolatedTop
  rw [rel_encodeMatrix _ _ _ hk1 hkm (by omega) (by omega)]
  simp [hi, hj]

lemma addIsolatedTop_rel_top {m c k i j : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hi : i < size c + 1) (hj : j < size c + 1) (htop : ¬(i < size c ∧ j < size c)) :
    rel (addIsolatedTop m c) k i j ↔ i = j := by
  unfold addIsolatedTop
  rw [rel_encodeMatrix _ _ _ hk1 hkm hi hj]
  simp [htop]

lemma addIsolatedTop_pattern {m c : ℕ} (hc : pattern m c) :
    pattern m (addIsolatedTop m c) := by
  refine ⟨by rw [addIsolatedTop_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [addIsolatedTop_size] at hx hy hz
  have h1r : 1 ≤ r + 1 := by omega
  have hrm : r + 1 ≤ m := by omega
  have h0 (a b : ℕ) : rel (addIsolatedTop m c) 0 a b ↔ a ≤ b := by simp [rel]
  have hrefl : rel (addIsolatedTop m c) (r + 1) x x := by
    by_cases hx' : x < size c
    · rw [addIsolatedTop_rel_lt h1r hrm hx' hx']
      exact (hc.2 r hr x hx' x hx' x hx').1
    · exact (addIsolatedTop_rel_top h1r hrm hx hx (by omega)).2 rfl
  have hsub : rel (addIsolatedTop m c) (r + 1) x y → rel (addIsolatedTop m c) r x y := by
    intro hxy
    by_cases hlt : x < size c ∧ y < size c
    · rw [addIsolatedTop_rel_lt h1r hrm hlt.1 hlt.2] at hxy
      have hrxy := (hc.2 r hr x hlt.1 y hlt.2 y hlt.2).2.1 hxy
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simpa [rel] using hrxy
      · exact (addIsolatedTop_rel_lt hrpos (by omega) hlt.1 hlt.2).2 hrxy
    · have heq : x = y := (addIsolatedTop_rel_top h1r hrm hx hy hlt).1 hxy
      subst heq
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp [rel]
      · exact (addIsolatedTop_rel_top hrpos (by omega) hx hx hlt).2 rfl
  have htrans : rel (addIsolatedTop m c) (r + 1) x y →
      rel (addIsolatedTop m c) (r + 1) y z → rel (addIsolatedTop m c) (r + 1) x z := by
    intro hxy hyz
    by_cases h1 : x < size c ∧ y < size c
    · by_cases h2 : y < size c ∧ z < size c
      · rw [addIsolatedTop_rel_lt h1r hrm h1.1 h1.2] at hxy
        rw [addIsolatedTop_rel_lt h1r hrm h2.1 h2.2] at hyz
        rw [addIsolatedTop_rel_lt h1r hrm h1.1 h2.2]
        exact (hc.2 r hr x h1.1 y h1.2 z h2.2).2.2.1 hxy hyz
      · have heq : y = z := (addIsolatedTop_rel_top h1r hrm hy hz h2).1 hyz
        omega
    · have heq : x = y := (addIsolatedTop_rel_top h1r hrm hx hy h1).1 hxy
      subst heq; exact hyz
  have hbet : rel (addIsolatedTop m c) r x y → rel (addIsolatedTop m c) r y z →
      rel (addIsolatedTop m c) (r + 1) x z → rel (addIsolatedTop m c) (r + 1) x y := by
    intro hxy hyz hxz
    by_cases h1 : x < size c ∧ z < size c
    · have hxy_le : x ≤ y := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · exact (h0 x y).1 hxy
        · by_cases hlt : x < size c ∧ y < size c
          · exact pattern_rel_le hc r (by omega) hlt.1 hlt.2
              ((addIsolatedTop_rel_lt hrpos (by omega) hlt.1 hlt.2).1 hxy)
          · exact ((addIsolatedTop_rel_top hrpos (by omega) hx hy hlt).1 hxy).le
      have hyz_le : y ≤ z := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · exact (h0 y z).1 hyz
        · by_cases hlt : y < size c ∧ z < size c
          · exact pattern_rel_le hc r (by omega) hlt.1 hlt.2
              ((addIsolatedTop_rel_lt hrpos (by omega) hlt.1 hlt.2).1 hyz)
          · exact ((addIsolatedTop_rel_top hrpos (by omega) hy hz hlt).1 hyz).le
      have hy' : y < size c := by omega
      rw [addIsolatedTop_rel_lt h1r hrm h1.1 h1.2] at hxz
      rw [addIsolatedTop_rel_lt h1r hrm h1.1 hy']
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact (hc.2 0 hr x h1.1 y hy' z h1.2).2.2.2
          (by simpa [rel] using hxy) (by simpa [rel] using hyz) hxz
      · exact (hc.2 r hr x h1.1 y hy' z h1.2).2.2.2
          ((addIsolatedTop_rel_lt hrpos (by omega) h1.1 hy').1 hxy)
          ((addIsolatedTop_rel_lt hrpos (by omega) hy' h1.2).1 hyz) hxz
    · have heq : x = z := (addIsolatedTop_rel_top h1r hrm hx hz h1).1 hxz
      subst heq
      have hxy_le : x ≤ y := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · exact (h0 x y).1 hxy
        · by_cases hlt : x < size c ∧ y < size c
          · exact pattern_rel_le hc r (by omega) hlt.1 hlt.2
              ((addIsolatedTop_rel_lt hrpos (by omega) hlt.1 hlt.2).1 hxy)
          · exact ((addIsolatedTop_rel_top hrpos (by omega) hx hy hlt).1 hxy).le
      have hyx_le : y ≤ x := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · exact (h0 y x).1 hyz
        · by_cases hlt : y < size c ∧ x < size c
          · exact pattern_rel_le hc r (by omega) hlt.1 hlt.2
              ((addIsolatedTop_rel_lt hrpos (by omega) hlt.1 hlt.2).1 hyz)
          · exact ((addIsolatedTop_rel_top hrpos (by omega) hy hx hlt).1 hyz).le
      have hxy_eq : x = y := le_antisymm hxy_le hyx_le
      subst hxy_eq; exact hrefl
  exact ⟨hrefl, hsub, htrans, hbet⟩

/-- Adding an isolated top point strictly increases the canonical value. -/
theorem canonicalValue_lt_addIsolatedTop {m c : ℕ} (hc : pattern m c) :
    canonicalValue m c < canonicalValue m (addIsolatedTop m c) := by
  have hc' := addIsolatedTop_pattern hc
  have hval := canonicalValue_spec hc
  have hval' := canonicalValue_spec hc'
  have hsz : size (addIsolatedTop m c) = size c + 1 := addIsolatedTop_size m c
  obtain ⟨f, hcov', hgr'⟩ := hval'.1
  let g : Fin (size c) → O := fun i => f ⟨i.val, by omega⟩
  have hcov : covers (canon (fun _ => True) false) m c g := by
    refine ⟨fun i j hij => hcov'.1 (Fin.mk_lt_mk.2 hij), ?_⟩
    intro k hk i j hij
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hcov'.2 0 (Nat.zero_le m) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        (by simpa [rel] using hij)
    · exact hcov'.2 k hk ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        ((addIsolatedTop_rel_lt hkpos hk i.isLt j.isLt).2 hij)
  have hne : 0 < size c := hc.1
  let last : Fin (size c) := ⟨size c - 1, by omega⟩
  have hgr_g : IsGreatest (Set.range g) (g last) := by
    refine ⟨⟨last, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hcov.1.monotone (show i ≤ last by exact Nat.le_sub_one_of_lt i.isLt)
  have hle : canonicalValue m c ≤ g last := hval.2 ⟨g, hcov, hgr_g⟩
  let top : Fin (size (addIsolatedTop m c)) := ⟨size c, by omega⟩
  have hlt : g last < f top := hcov'.1 (Fin.mk_lt_mk.2 (show size c - 1 < size c by omega))
  have htop_le : f top ≤ canonicalValue m (addIsolatedTop m c) := hgr'.2 ⟨top, rfl⟩
  exact (hle.trans_lt hlt).trans_le htop_le

/-- Every canonical order-`m` pattern value lies strictly below `coreBoundN m`. -/
theorem canonicalValue_lt_coreBoundN {m c : ℕ} (hc : pattern m c) :
    canonicalValue m c < coreBoundN m := by
  have hc' := addIsolatedTop_pattern hc
  exact (canonicalValue_lt_addIsolatedTop hc).trans_le
    (Ordinal.le_iSup (fun d : {d : ℕ // pattern m d} => canonicalValue m d.1) ⟨_, hc'⟩)

/-- Helper: any strictly increasing ω-chain of `R_all m`-related ordinals below `a` forces
`coreBoundN m ≤ a`. -/
private lemma coreBoundN_le_of_chain_all {m : ℕ} {a : O} {w : ℕ → O}
    (hw_mono : StrictMono w) (hw_lt : ∀ n, w n < a)
    (hw_rm : ∀ i k, i ≤ k → canon (fun _ => True) false m (w i) (w k)) :
    coreBoundN m ≤ a := by
  have hR_all := presents_canon (fun _ => True) false
  unfold coreBoundN
  apply Ordinal.iSup_le
  rintro ⟨d, hd⟩
  have hval := canonicalValue_spec hd
  let f : Fin (size d) → O := fun i => w i.val
  have hcov : covers (canon (fun _ => True) false) m d f := by
    refine ⟨fun i j hij => hw_mono hij, ?_⟩
    intro k hk i j hij
    have hle : i.val ≤ j.val := pattern_rel_le hd k hk i.isLt j.isLt hij
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [hR_all.1]; exact hw_mono.monotone hle
    · exact presented_row_down hR_all trivial trivial hk (hw_rm i.val j.val hle)
  have hne : 0 < size d := hd.1
  let last : Fin (size d) := ⟨size d - 1, by omega⟩
  have hgr : IsGreatest (Set.range f) (f last) := by
    refine ⟨⟨last, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hcov.1.monotone (Nat.le_sub_one_of_lt i.isLt)
  have hle : canonicalValue m d ≤ f last := hval.2 ⟨f, hcov, hgr⟩
  exact hle.trans (hw_lt last.val).le

/-- **No proper row `k > m` in `canon (fun _ => True) false` can have source `< coreBoundN m`.** -/
theorem no_proper_higher_row_source_lt_coreBoundN_all {m : ℕ} (hm : 1 ≤ m) :
    ∀ k, m + 1 ≤ k → ∀ a c, a < c → canon (fun _ => True) false k a c →
      coreBoundN m ≤ a := by
  intro k hk a c hac h
  have hR_all := presents_canon (fun _ => True) false
  obtain ⟨w, hw_mono, hw_lt, hw_rm⟩ :=
    exists_strictMono_rowM_below hR_all hm (fun _ _ _ => trivial) hk trivial hac h
  exact coreBoundN_le_of_chain_all hw_mono hw_lt hw_rm

/-- **`canon (fun _ => True) false` agrees with `canon (· ≤ m) false` on all rows `≤ m`
through `coreBoundN m` (`m ≥ 1`).** -/
theorem canon_all_agree_m_below_coreBoundN {m : ℕ} (hm : 1 ≤ m) :
    ∀ y ≤ coreBoundN m, ∀ k ≤ m, ∀ x,
      canon (fun _ => True) false k x y ↔ canon (· ≤ m) false k x y := by
  have hR_all := presents_canon (fun _ => True) false
  have hRm := presents_canon (· ≤ m) false
  apply agree_m_row_below hR_all (fun _ _ _ => trivial) hRm
  intro k hk _ x z hzc
  constructor
  · intro hxz
    have hle : x ≤ z := ((hR_all.2 k (by omega) trivial x z).mp hxz).1
    rcases hle.lt_or_eq with hlt | rfl
    · have hcb := no_proper_higher_row_source_lt_coreBoundN_all hm k hk x z hlt hxz
      exact absurd (hcb.trans_lt hlt) hzc.not_gt
    · rfl
  · rintro rfl
    exact row_reflexive hR_all (by omega) trivial x

/-- **General Theorem (ALL `m ≥ 1`):** In ANY pure presentation `presents A false R` with
`A 1, ..., A m`, no proper row `k > m` (`A k`) can have its target `c ≤ coreBoundN m`.
(In fact, the least target `c₀` satisfies `coreBoundN m ≤ a₀ < c₀`.) -/
theorem no_proper_higher_row_le_coreBoundN {R : Rows} {A : ℕ → Prop} {m : ℕ}
    (hR : presents A false R) (hm : 1 ≤ m) (hA : ∀ r, 1 ≤ r → r ≤ m → A r) :
    ∀ k, m + 1 ≤ k → A k → ∀ a c, a < c → R k a c → coreBoundN m < c := by
  let S : Set O := {c | ∃ k, m + 1 ≤ k ∧ A k ∧ ∃ a < c, R k a c}
  by_cases hne : S.Nonempty
  · let c₀ := WellFounded.min Ordinal.lt_wf S hne
    have hc₀_mem : c₀ ∈ S := WellFounded.min_mem Ordinal.lt_wf S hne
    have hc₀_min : ∀ z ∈ S, c₀ ≤ z := fun z hz =>
      le_of_not_gt (WellFounded.not_lt_min Ordinal.lt_wf S hz)
    suffices hcore_lt : coreBoundN m < c₀ by
      intro k hk hAk a c hac hRac
      exact hcore_lt.trans_le (hc₀_min c ⟨k, hk, hAk, a, hac, hRac⟩)
    obtain ⟨k₀, hk₀, hAk₀, a₀, ha₀c₀, hRk₀⟩ := hc₀_mem
    have hTriv : ∀ k, m + 1 ≤ k → A k → ∀ x z, z < c₀ → (R k x z ↔ x = z) := by
      intro k hk hAk x z hzc
      constructor
      · intro hxz
        have hle : x ≤ z := ((hR.2 k (by omega) hAk x z).mp hxz).1
        rcases hle.lt_or_eq with hlt | rfl
        · exact absurd (hc₀_min z ⟨k, hk, hAk, x, hlt, hxz⟩) hzc.not_ge
        · rfl
      · rintro rfl
        exact row_reflexive hR (by omega) hAk x
    have hRm := presents_canon (· ≤ m) false
    have hAgreeM := agree_m_row_below hR hA hRm hTriv
    suffices hcore_le : coreBoundN m ≤ a₀ from hcore_le.trans_lt ha₀c₀
    by_contra hlt
    have ha₀_lt : a₀ < coreBoundN m := lt_of_not_ge hlt
    obtain ⟨w, hw_mono, hw_lt, hw_rm⟩ :=
      exists_strictMono_rowM_below hR hm hA hk₀ hAk₀ ha₀c₀ hRk₀
    have hw_all : ∀ i j, i ≤ j → canon (fun _ => True) false m (w i) (w j) := by
      intro i j hij
      have hlt_c₀ : w j < c₀ := (hw_lt j).trans ha₀c₀
      have hlt_cb : w j < coreBoundN m := (hw_lt j).trans ha₀_lt
      have hM : canon (· ≤ m) false m (w i) (w j) :=
        (hAgreeM (w j) hlt_c₀.le m le_rfl (w i)).mp (hw_rm i j hij)
      exact (canon_all_agree_m_below_coreBoundN hm (w j) hlt_cb.le m le_rfl (w i)).mpr hM
    exact hlt (coreBoundN_le_of_chain_all hw_mono hw_lt hw_all)
  · intro k hk hAk a c hac hRac
    exact absurd ⟨c, k, hk, hAk, a, hac, hRac⟩ hne

/-- **General All-Row Core Agreement (ALL `m ≥ 1`):** Any pure presentation `presents A false R`
with `A 1, ..., A m` agrees with `canon (· ≤ m) false` and with `canon (fun _ => True) false`
on all rows `0 ≤ r ≤ m` through `coreBoundN m`. -/
theorem all_row_coreAgreement_N {R : Rows} {A : ℕ → Prop} {m : ℕ}
    (hR : presents A false R) (hm : 1 ≤ m) (hA : ∀ r, 1 ≤ r → r ≤ m → A r) :
    ∀ y ≤ coreBoundN m, ∀ k ≤ m, ∀ x,
      (R k x y ↔ canon (· ≤ m) false k x y) ∧
      (R k x y ↔ canon (fun _ => True) false k x y) := by
  have hTriv : ∀ k, m + 1 ≤ k → A k → ∀ x z, z < coreBoundN m → (R k x z ↔ x = z) := by
    intro k hk hAk x z hzc
    constructor
    · intro hxz
      have hle : x ≤ z := ((hR.2 k (by omega) hAk x z).mp hxz).1
      rcases hle.lt_or_eq with hlt | rfl
      · exact absurd (no_proper_higher_row_le_coreBoundN hR hm hA k hk hAk x z hlt hxz) hzc.not_gt
      · rfl
    · rintro rfl
      exact row_reflexive hR (by omega) hAk x
  have hRm := presents_canon (· ≤ m) false
  have hAgreeM := agree_m_row_below hR hA hRm hTriv
  intro y hy k hk x
  refine ⟨hAgreeM y hy k hk x, ?_⟩
  exact (hAgreeM y hy k hk x).trans (canon_all_agree_m_below_coreBoundN hm y hy k hk x).symm

end CoreBoundN

/-! ### 4. General `R_m ↪ R_n` (`1 ≤ m ≤ n`) Initial-Segment Hierarchy & Strict Tower (`1 ≤ m < n`) -/

section InitialSegmentHierarchy

/-- Lift an order-`m` pattern code `c` to order `n ≥ m` by making rows `m + 1 .. n` the identity. -/
@[irreducible] noncomputable def liftCodeMN (m n c : ℕ) : ℕ :=
  encodeMatrix n (size c) (fun k i j => if k ≤ m then decide (rel c k i j) else decide (i = j))

theorem liftCodeMN_size (m n c : ℕ) : size (liftCodeMN m n c) = size c := by
  unfold liftCodeMN; exact size_encodeMatrix _ _ _

theorem liftCodeMN_rel_le {m n c k i j : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hkn : k ≤ n)
    (hi : i < size c) (hj : j < size c) :
    rel (liftCodeMN m n c) k i j ↔ rel c k i j := by
  unfold liftCodeMN
  rw [rel_encodeMatrix _ _ _ hk1 hkn hi hj]
  simp [hkm]

theorem liftCodeMN_rel_gt {m n c k i j : ℕ} (hk : m + 1 ≤ k) (hkn : k ≤ n)
    (hi : i < size c) (hj : j < size c) :
    rel (liftCodeMN m n c) k i j ↔ i = j := by
  unfold liftCodeMN
  rw [rel_encodeMatrix _ _ _ (by omega) hkn hi hj]
  have hnot : ¬ k ≤ m := by omega
  simp [hnot]

theorem liftCodeMN_pattern {m n c : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hc : pattern m c) :
    pattern n (liftCodeMN m n c) := by
  refine ⟨by rw [liftCodeMN_size]; exact hc.1, ?_⟩
  intro r hr x hx y hy z hz
  rw [liftCodeMN_size] at hx hy hz
  have h0 (a b : ℕ) : rel (liftCodeMN m n c) 0 a b ↔ a ≤ b := by simp [rel]
  have h0c (a b : ℕ) : rel c 0 a b ↔ a ≤ b := by simp [rel]
  by_cases hrm : r + 1 ≤ m
  · obtain ⟨hrefl, hsub, htrans, hbet⟩ := hc.2 r (by omega) x hx y hy z hz
    have h1r : 1 ≤ r + 1 := by omega
    have hrn : r + 1 ≤ n := by omega
    refine ⟨(liftCodeMN_rel_le h1r hrm hrn hx hx).2 hrefl, ?_, ?_, ?_⟩
    · intro hxy
      have hxy' := hsub ((liftCodeMN_rel_le h1r hrm hrn hx hy).1 hxy)
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact (h0 x y).2 ((h0c x y).1 hxy')
      · exact (liftCodeMN_rel_le hrpos (by omega) (by omega) hx hy).2 hxy'
    · intro hxy hyz
      exact (liftCodeMN_rel_le h1r hrm hrn hx hz).2
        (htrans ((liftCodeMN_rel_le h1r hrm hrn hx hy).1 hxy)
          ((liftCodeMN_rel_le h1r hrm hrn hy hz).1 hyz))
    · intro hxy hyz hxz
      refine (liftCodeMN_rel_le h1r hrm hrn hx hy).2 (hbet ?_ ?_
        ((liftCodeMN_rel_le h1r hrm hrn hx hz).1 hxz))
      · rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · exact (h0c x y).2 ((h0 x y).1 hxy)
        · exact (liftCodeMN_rel_le hrpos (by omega) (by omega) hx hy).1 hxy
      · rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · exact (h0c y z).2 ((h0 y z).1 hyz)
        · exact (liftCodeMN_rel_le hrpos (by omega) (by omega) hy hz).1 hyz
  · have hr1gt : m + 1 ≤ r + 1 := by omega
    have hrn : r + 1 ≤ n := by omega
    refine ⟨(liftCodeMN_rel_gt hr1gt hrn hx hx).2 rfl, ?_, ?_, ?_⟩
    · rw [liftCodeMN_rel_gt hr1gt hrn hx hy]
      rintro rfl
      by_cases hreq : r = m
      · rw [hreq, liftCodeMN_rel_le hm le_rfl hmn hx hx]
        have hm1 : m - 1 + 1 = m := by omega
        simpa [hm1] using (hc.2 (m - 1) (by omega) x hx x hx x hx).1
      · exact (liftCodeMN_rel_gt (by omega) (by omega) hx hx).2 rfl
    · rw [liftCodeMN_rel_gt hr1gt hrn hx hy, liftCodeMN_rel_gt hr1gt hrn hy hz,
        liftCodeMN_rel_gt hr1gt hrn hx hz]
      rintro rfl rfl; rfl
    · rw [liftCodeMN_rel_gt hr1gt hrn hx hz, liftCodeMN_rel_gt hr1gt hrn hx hy]
      rintro hxy hyz rfl
      have hle_xy : x ≤ y := by
        by_cases hreq : r = m
        · rw [hreq] at hxy
          exact pattern_rel_le hc m le_rfl hx hy
            ((liftCodeMN_rel_le hm le_rfl hmn hx hy).1 hxy)
        · exact ((liftCodeMN_rel_gt (by omega) (by omega) hx hy).1 hxy).le
      have hle_yx : y ≤ x := by
        by_cases hreq : r = m
        · rw [hreq] at hyz
          exact pattern_rel_le hc m le_rfl hy hx
            ((liftCodeMN_rel_le hm le_rfl hmn hy hx).1 hyz)
        · exact ((liftCodeMN_rel_gt (by omega) (by omega) hy hx).1 hyz).le
      exact le_antisymm hle_xy hle_yx

/-- Truncate an order-`n` pattern code `d` (`m ≤ n`) to its order-`m` shadow. -/
@[irreducible] noncomputable def truncCodeMN (m d : ℕ) : ℕ :=
  encodeMatrix m (size d) (fun k i j => decide (rel d k i j))

theorem truncCodeMN_size (m d : ℕ) : size (truncCodeMN m d) = size d := by
  unfold truncCodeMN; exact size_encodeMatrix _ _ _

theorem truncCodeMN_rel {m d k i j : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (hi : i < size d) (hj : j < size d) :
    rel (truncCodeMN m d) k i j ↔ rel d k i j := by
  unfold truncCodeMN
  rw [rel_encodeMatrix _ _ _ hk1 hkm hi hj]
  simp

theorem truncCodeMN_pattern {m n d : ℕ} (hmn : m ≤ n) (hd : pattern n d) :
    pattern m (truncCodeMN m d) := by
  refine ⟨by rw [truncCodeMN_size]; exact hd.1, ?_⟩
  intro r hr x hx y hy z hz
  rw [truncCodeMN_size] at hx hy hz
  have h1r : 1 ≤ r + 1 := by omega
  have hrm : r + 1 ≤ m := by omega
  obtain ⟨hrefl, hsub, htrans, hbet⟩ := hd.2 r (by omega) x hx y hy z hz
  refine ⟨(truncCodeMN_rel h1r hrm hx hx).2 hrefl, ?_, ?_, ?_⟩
  · intro hxy
    have hxy' := hsub ((truncCodeMN_rel h1r hrm hx hy).1 hxy)
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simpa [rel] using hxy'
    · exact (truncCodeMN_rel hrpos (by omega) hx hy).2 hxy'
  · intro hxy hyz
    exact (truncCodeMN_rel h1r hrm hx hz).2
      (htrans ((truncCodeMN_rel h1r hrm hx hy).1 hxy)
        ((truncCodeMN_rel h1r hrm hy hz).1 hyz))
  · intro hxy hyz hxz
    refine (truncCodeMN_rel h1r hrm hx hy).2 (hbet ?_ ?_
      ((truncCodeMN_rel h1r hrm hx hz).1 hxz))
    · rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simpa [rel] using hxy
      · exact (truncCodeMN_rel hrpos (by omega) hx hy).1 hxy
    · rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simpa [rel] using hyz
      · exact (truncCodeMN_rel hrpos (by omega) hy hz).1 hyz

private theorem covers_liftCodeMN_iff {R : Rows} (hR : presents (fun _ => True) false R)
    {m n c : ℕ} (hmn : m ≤ n) (f : Fin (size c) → O) :
    covers R n (liftCodeMN m n c) (fun i => f ⟨i.val, by rw [← liftCodeMN_size m n c]; exact i.isLt⟩) ↔
      covers R m c f := by
  have hsz : size (liftCodeMN m n c) = size c := liftCodeMN_size m n c
  constructor
  · rintro ⟨hmono, hrel⟩
    refine ⟨fun i j hij => hmono (a := ⟨i.val, by omega⟩) (b := ⟨j.val, by omega⟩)
      (Fin.mk_lt_mk.2 hij), ?_⟩
    intro k hk i j hij
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hrel 0 (Nat.zero_le n) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        (by simpa [rel] using hij)
    · exact hrel k (hk.trans hmn) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
        ((liftCodeMN_rel_le hkpos hk (hk.trans hmn) i.isLt j.isLt).2 hij)
  · rintro ⟨hmono, hrel⟩
    refine ⟨fun i j hij => hmono (Fin.mk_lt_mk.2 hij), ?_⟩
    intro k hk i j hij
    have hi : i.val < size c := by omega
    have hj : j.val < size c := by omega
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact hrel 0 (Nat.zero_le m) ⟨i.val, hi⟩ ⟨j.val, hj⟩ (by simpa [rel] using hij)
    · by_cases hkm : k ≤ m
      · exact hrel k hkm ⟨i.val, hi⟩ ⟨j.val, hj⟩
          ((liftCodeMN_rel_le hkpos hkm hk hi hj).1 hij)
      · have heq : i.val = j.val := (liftCodeMN_rel_gt (by omega) hk hi hj).1 hij
        have hfin : (⟨i.val, hi⟩ : Fin (size c)) = ⟨j.val, hj⟩ := Fin.ext heq
        dsimp only
        rw [hfin]
        exact row_reflexive hR hkpos trivial (f ⟨j.val, hj⟩)

/-- **General Value Preservation (`1 ≤ m ≤ n`):** Lifting an order-`m` pattern code to order `n`
preserves its canonical unmarked value verbatim. -/
theorem canonicalValue_liftCodeMN {m n c : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (hc : pattern m c) :
    canonicalValue n (liftCodeMN m n c) = canonicalValue m c := by
  have hR := presents_canon (fun _ => True) false
  have hvalm := canonicalValue_spec hc
  have hvaln := canonicalValue_spec (liftCodeMN_pattern hm hmn hc)
  have hsz : size (liftCodeMN m n c) = size c := liftCodeMN_size m n c
  have hle1 : canonicalValue n (liftCodeMN m n c) ≤ canonicalValue m c := by
    obtain ⟨f, hcovm, hgr⟩ := hvalm.1
    refine hvaln.2 ⟨fun i => f ⟨i.val, by omega⟩,
      (covers_liftCodeMN_iff hR hmn f).2 hcovm, ?_⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := hgr.1
      exact ⟨⟨i.val, by omega⟩, hi⟩
    · rintro _ ⟨i, rfl⟩
      exact hgr.2 ⟨⟨i.val, by omega⟩, rfl⟩
  have hle2 : canonicalValue m c ≤ canonicalValue n (liftCodeMN m n c) := by
    obtain ⟨g, hcovn, hgr⟩ := hvaln.1
    let f : Fin (size c) → O := fun i => g ⟨i.val, by omega⟩
    have hcovm : covers (canon (fun _ => True) false) m c f := by
      refine (covers_liftCodeMN_iff hR hmn f).1 ?_
      convert hcovn using 1
    refine hvalm.2 ⟨f, hcovm, ?_⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := hgr.1
      exact ⟨⟨i.val, by omega⟩, hi⟩
    · rintro _ ⟨i, rfl⟩
      exact hgr.2 ⟨⟨i.val, by omega⟩, rfl⟩
  exact le_antisymm hle1 hle2

/-- For all `1 ≤ m ≤ n`, `canonicalRange m ⊆ canonicalRange n`. -/
theorem canonicalRange_subset_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    canonicalRange m ⊆ canonicalRange n := by
  rintro v ⟨c, hc, rfl⟩
  exact ⟨liftCodeMN m n c, liftCodeMN_pattern hm hmn hc, canonicalValue_liftCodeMN hm hmn hc⟩

/-- **Exact Initial-Segment Theorem (ALL `1 ≤ m ≤ n`):**
`canonicalRange m` is literally the initial segment of `canonicalRange n` strictly below
`coreBoundN m`. -/
theorem canonicalRange_eq_lt_coreBoundN {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    canonicalRange m = {v | v ∈ canonicalRange n ∧ v < coreBoundN m} := by
  ext v
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨canonicalRange_subset_of_le hm hmn ⟨c, hc, rfl⟩, canonicalValue_lt_coreBoundN hc⟩
  · rintro ⟨⟨d, hd, rfl⟩, hlt⟩
    have hR := presents_canon (fun _ => True) false
    have hcd : pattern m (truncCodeMN m d) := truncCodeMN_pattern hmn hd
    have hvaln := canonicalValue_spec hd
    have hvalm := canonicalValue_spec hcd
    have hsz : size (truncCodeMN m d) = size d := truncCodeMN_size m d
    -- First: `canonicalValue m (truncCodeMN m d) ≤ canonicalValue n d`.
    obtain ⟨f, hcovn, hgrn⟩ := hvaln.1
    have hle1 : canonicalValue m (truncCodeMN m d) ≤ canonicalValue n d := by
      let f' : Fin (size (truncCodeMN m d)) → O := fun i => f ⟨i.val, by omega⟩
      have hcovm : covers (canon (fun _ => True) false) m (truncCodeMN m d) f' := by
        refine ⟨fun i j hij => hcovn.1 (Fin.mk_lt_mk.2 hij), ?_⟩
        intro k hk i j hij
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact hcovn.2 0 (Nat.zero_le n) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
            (by simpa [rel] using hij)
        · exact hcovn.2 k (hk.trans hmn) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
            ((truncCodeMN_rel hkpos hk (by omega) (by omega)).1 hij)
      refine hvalm.2 ⟨f', hcovm, ?_⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨i, hi⟩ := hgrn.1
        exact ⟨⟨i.val, by omega⟩, hi⟩
      · rintro _ ⟨i, rfl⟩
        exact hgrn.2 ⟨⟨i.val, by omega⟩, rfl⟩
    -- Second: `canonicalValue n d ≤ canonicalValue m (truncCodeMN m d)` because no proper
    -- row `k > m` can hold below `coreBoundN m` in `f`.
    obtain ⟨g, hcovm, hgrm⟩ := hvalm.1
    have hle2 : canonicalValue n d ≤ canonicalValue m (truncCodeMN m d) := by
      let g' : Fin (size d) → O := fun i => g ⟨i.val, by omega⟩
      have hcovn' : covers (canon (fun _ => True) false) n d g' := by
        refine ⟨fun i j hij => hcovm.1 (Fin.mk_lt_mk.2 hij), ?_⟩
        intro k hk i j hij
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact hcovm.2 0 (Nat.zero_le m) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
            (by simpa [rel] using hij)
        · by_cases hkm : k ≤ m
          · exact hcovm.2 k hkm ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
              ((truncCodeMN_rel hkpos hkm i.isLt j.isLt).2 hij)
          · have hRij : canon (fun _ => True) false k (f i) (f j) := hcovn.2 k hk i j hij
            have hle_f : f i ≤ f j := ((hR.2 k hkpos trivial (f i) (f j)).mp hRij).1
            have hfj_lt : f j < coreBoundN m := (hgrn.2 ⟨j, rfl⟩).trans_lt hlt
            have heq_f : f i = f j := by
              rcases hle_f.lt_or_eq with hlt_f | heq
              · have hcb := no_proper_higher_row_source_lt_coreBoundN_all hm k (by omega)
                  (f i) (f j) hlt_f hRij
                exact absurd (hcb.trans_lt hlt_f) hfj_lt.not_gt
              · exact heq
            have hij_eq : i = j := hcovn.1.injective heq_f
            subst hij_eq
            exact row_reflexive hR hkpos trivial (g' i)
      refine hvaln.2 ⟨g', hcovn', ?_⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨i, hi⟩ := hgrm.1
        exact ⟨⟨i.val, by omega⟩, hi⟩
      · rintro _ ⟨i, rfl⟩
        exact hgrm.2 ⟨⟨i.val, by omega⟩, rfl⟩
    exact ⟨truncCodeMN m d, hcd, le_antisymm hle1 hle2⟩

/-- Lift a canonical order-`m` value into `canonicalRange n` (`1 ≤ m ≤ n`). -/
def liftCanonMN {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (v : canonicalRange m) : canonicalRange n :=
  ⟨v.1, canonicalRange_subset_of_le hm hmn v.2⟩

/-- **General Index Preservation (`1 ≤ m ≤ n`):** Carlson's κ-enumeration `valueIndex` is
preserved verbatim by `liftCanonMN`. -/
theorem valueIndex_liftMN_eq {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (v : canonicalRange m) :
    valueIndex (liftCanonMN hm hmn v) = valueIndex v := by
  have hv_lt : v.1 < coreBoundN m := by
    obtain ⟨c, hc, hvc⟩ := v.2
    rw [← hvc]
    exact canonicalValue_lt_coreBoundN hc
  have hmem : ∀ w : canonicalRange n, w < liftCanonMN hm hmn v → w.1 ∈ canonicalRange m := by
    intro w hw
    rw [canonicalRange_eq_lt_coreBoundN hm hmn]
    exact ⟨w.2, (show w.1 < v.1 from hw).trans hv_lt⟩
  let e : {u : canonicalRange m // u < v} ≃o
      {w : canonicalRange n // w < liftCanonMN hm hmn v} :=
    { toFun := fun u => ⟨liftCanonMN hm hmn u.1, u.2⟩
      invFun := fun w => ⟨⟨w.1.1, hmem w.1 w.2⟩, w.2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      map_rel_iff' := Iff.rfl }
  -- Use `valueIndex_spec` / `canonicalAnswer_iso` via `OrderIso` on initial segments.
  have hiso_m := canonicalAnswer_iso m
  have hiso_n := canonicalAnswer_iso n
  let em : {u : canonicalRange m // u < v} ≃o Set.Iio (valueIndex v) :=
    { toFun := fun u => ⟨valueIndex u.1, by
        change (canonicalAnswer_iso m u.1).1 < (canonicalAnswer_iso m v).1
        exact (canonicalAnswer_iso m).strictMono u.2⟩
      invFun := fun α => ⟨(canonicalAnswer_iso m).symm
        ⟨α.1, α.2.trans (valueIndex_lt_answer v)⟩, by
        have hlt : (⟨α.1, α.2.trans (valueIndex_lt_answer v)⟩ : Set.Iio (canonicalAnswer m)) <
            canonicalAnswer_iso m v := α.2
        simpa using (canonicalAnswer_iso m).symm.strictMono hlt⟩
      left_inv := fun u => Subtype.ext ((canonicalAnswer_iso m).symm_apply_apply u.1)
      right_inv := fun α => Subtype.ext (by
        change ((canonicalAnswer_iso m) ((canonicalAnswer_iso m).symm
          ⟨α.1, α.2.trans (valueIndex_lt_answer v)⟩)).1 = α.1
        rw [(canonicalAnswer_iso m).apply_symm_apply])
      map_rel_iff' := by
        intro a b
        exact (canonicalAnswer_iso m).le_iff_le }
  let en : {w : canonicalRange n // w < liftCanonMN hm hmn v} ≃o
      Set.Iio (valueIndex (liftCanonMN hm hmn v)) :=
    { toFun := fun w => ⟨valueIndex w.1, by
        change (canonicalAnswer_iso n w.1).1 < (canonicalAnswer_iso n (liftCanonMN hm hmn v)).1
        exact (canonicalAnswer_iso n).strictMono w.2⟩
      invFun := fun α => ⟨(canonicalAnswer_iso n).symm
        ⟨α.1, α.2.trans (valueIndex_lt_answer (liftCanonMN hm hmn v))⟩, by
        have hlt : (⟨α.1, α.2.trans (valueIndex_lt_answer (liftCanonMN hm hmn v))⟩ :
            Set.Iio (canonicalAnswer n)) < canonicalAnswer_iso n (liftCanonMN hm hmn v) := α.2
        simpa using (canonicalAnswer_iso n).symm.strictMono hlt⟩
      left_inv := fun w => Subtype.ext ((canonicalAnswer_iso n).symm_apply_apply w.1)
      right_inv := fun α => Subtype.ext (by
        change ((canonicalAnswer_iso n) ((canonicalAnswer_iso n).symm
          ⟨α.1, α.2.trans (valueIndex_lt_answer (liftCanonMN hm hmn v))⟩)).1 = α.1
        rw [(canonicalAnswer_iso n).apply_symm_apply])
      map_rel_iff' := by
        intro a b
        exact (canonicalAnswer_iso n).le_iff_le }
  have hord : OrderIso (Set.Iio (valueIndex (liftCanonMN hm hmn v))) (Set.Iio (valueIndex v)) :=
    en.symm.trans (e.symm.trans em)
  -- An order isomorphism `Set.Iio a ≃o Set.Iio b` on ordinals is the identity, hence `a = b`.
  have hfix : ∀ x : Set.Iio (valueIndex (liftCanonMN hm hmn v)), (hord x).1 = x.1 := by
    intro x
    obtain ⟨α, hα⟩ := x
    refine WellFoundedLT.induction
      (motive := fun α => ∀ hα : α < valueIndex (liftCanonMN hm hmn v),
        (hord ⟨α, hα⟩).1 = α) α ?_ hα
    intro α ih hα
    refine le_antisymm ?_ ?_
    · refine le_of_forall_lt fun γ hγ => ?_
      have hγb : γ < valueIndex v := hγ.trans (hord ⟨α, hα⟩).2
      let y := hord.symm ⟨γ, hγb⟩
      have hy_lt : y < ⟨α, hα⟩ := by
        have : hord y < hord ⟨α, hα⟩ := by
          change (hord (hord.symm ⟨γ, hγb⟩)).1 < (hord ⟨α, hα⟩).1
          rw [hord.apply_symm_apply]; exact hγ
        exact hord.lt_iff_lt.mp this
      have hy_eq : (hord y).1 = y.1 := ih y.1 hy_lt y.2
      have hγ_eq : (hord y).1 = γ := congrArg Subtype.val (hord.apply_symm_apply ⟨γ, hγb⟩)
      rw [← hγ_eq, hy_eq]; exact hy_lt
    · refine le_of_forall_lt fun γ hγ => ?_
      have hγa : γ < valueIndex (liftCanonMN hm hmn v) := hγ.trans hα
      have hγ_eq : (hord ⟨γ, hγa⟩).1 = γ := ih γ hγ hγa
      rw [← hγ_eq]
      exact hord.strictMono (show (⟨γ, hγa⟩ : Set.Iio _) < ⟨α, hα⟩ from hγ)
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt fun α hα => ?_
    have hαeq : (hord ⟨α, hα⟩).1 = α := hfix ⟨α, hα⟩
    rw [← hαeq]
    exact (hord ⟨α, hα⟩).2
  · refine le_of_forall_lt fun β hβ => ?_
    let x := hord.symm ⟨β, hβ⟩
    have h1 : (hord x).1 = β := congrArg Subtype.val (hord.apply_symm_apply ⟨β, hβ⟩)
    rw [← h1, hfix x]
    exact x.2

/-- **Functorial `HasValueRaw` Transfer (`1 ≤ m ≤ n`):** The raw BLP value relation transfers
verbatim across all `1 ≤ m ≤ n`. -/
theorem hasValueRaw_liftMN {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {p : TrackA.Raw.Pat} {v : canonicalRange m} :
    HasValueRaw n p (liftCanonMN hm hmn v) ↔ HasValueRaw m p v := by
  rw [hasValueRaw_iff, hasValueRaw_iff, valueIndex_liftMN_eq hm hmn v]

/-- Monotonicity of `canonicalAnswer`: `1 ≤ m ≤ n → canonicalAnswer m ≤ canonicalAnswer n`. -/
theorem canonicalAnswer_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    canonicalAnswer m ≤ canonicalAnswer n := by
  refine le_of_forall_lt fun α hα => ?_
  let u : canonicalRange m := (canonicalAnswer_iso m).symm ⟨α, hα⟩
  have hu : valueIndex u = α := by
    change ((canonicalAnswer_iso m) ((canonicalAnswer_iso m).symm ⟨α, hα⟩)).1 = α
    rw [(canonicalAnswer_iso m).apply_symm_apply]
  rw [← hu, ← valueIndex_liftMN_eq hm hmn u]
  exact valueIndex_lt_answer (liftCanonMN hm hmn u)

/-- Two-point order-`n` pattern asserting `0 <_k 1` (so rows `1 .. k` relate `0` to `1`, and
rows `k + 1 .. n` are the identity). -/
@[irreducible] noncomputable def rowPairCode (n k : ℕ) : ℕ :=
  encodeMatrix n 2 (fun r i j => decide (i = j ∨ (r ≤ k ∧ i < j)))

lemma rowPairCode_size (n k : ℕ) : size (rowPairCode n k) = 2 := by
  unfold rowPairCode; exact size_encodeMatrix _ _ _

lemma rowPairCode_rel {n k r i j : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n) (hi : i < 2) (hj : j < 2) :
    rel (rowPairCode n k) r i j ↔ i = j ∨ (r ≤ k ∧ i < j) := by
  unfold rowPairCode
  rw [rel_encodeMatrix _ _ _ hr1 hrn hi hj]
  simp

lemma rowPairCode_pattern {n k : ℕ} : pattern n (rowPairCode n k) := by
  refine ⟨by rw [rowPairCode_size]; decide, ?_⟩
  intro r hr x hx y hy z hz
  rw [rowPairCode_size] at hx hy hz
  have h1r : 1 ≤ r + 1 := by omega
  have hrn : r + 1 ≤ n := by omega
  refine ⟨(rowPairCode_rel h1r hrn hx hx).2 (Or.inl rfl), ?_, ?_, ?_⟩
  · intro hxy
    rcases (rowPairCode_rel h1r hrn hx hy).1 hxy with rfl | ⟨hle, hlt⟩
    · rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp [rel]
      · exact (rowPairCode_rel hrpos (by omega) hx hx).2 (Or.inl rfl)
    · rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simp [rel]; omega
      · exact (rowPairCode_rel hrpos (by omega) hx hy).2 (Or.inr ⟨by omega, hlt⟩)
  · intro hxy hyz
    rw [rowPairCode_rel h1r hrn hx hz]
    rcases (rowPairCode_rel h1r hrn hx hy).1 hxy with rfl | ⟨hle1, hlt1⟩
    · exact (rowPairCode_rel h1r hrn hx hz).1 hyz
    · rcases (rowPairCode_rel h1r hrn hy hz).1 hyz with rfl | ⟨_, hlt2⟩
      · exact Or.inr ⟨hle1, hlt1⟩
      · exact Or.inr ⟨hle1, hlt1.trans hlt2⟩
  · intro hxy hyz hxz
    rw [rowPairCode_rel h1r hrn hx hy]
    rcases (rowPairCode_rel h1r hrn hx hz).1 hxz with rfl | ⟨hle, hlt⟩
    · have hxy_le : x ≤ y := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simpa [rel] using hxy
        · rcases (rowPairCode_rel hrpos (by omega) hx hy).1 hxy with rfl | ⟨_, h⟩
          · exact le_rfl
          · exact h.le
      have hyx_le : y ≤ x := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simpa [rel] using hyz
        · rcases (rowPairCode_rel hrpos (by omega) hy hx).1 hyz with rfl | ⟨_, h⟩
          · exact le_rfl
          · exact h.le
      exact Or.inl (le_antisymm hxy_le hyx_le)
    · have hxy_le : x ≤ y := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simpa [rel] using hxy
        · rcases (rowPairCode_rel hrpos (by omega) hx hy).1 hxy with rfl | ⟨_, h⟩
          · exact le_rfl
          · exact h.le
      rcases hxy_le.lt_or_eq with hlt' | rfl
      · exact Or.inr ⟨hle, hlt'⟩
      · exact Or.inl rfl

/-- The 2-point `(m + 1)`-pair lies strictly above `coreBoundN m` (`1 ≤ m < n`). -/
theorem coreBoundN_lt_rowPairCode {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    coreBoundN m < canonicalValue n (rowPairCode n (m + 1)) := by
  have hpat : pattern n (rowPairCode n (m + 1)) := rowPairCode_pattern
  have hval := canonicalValue_spec hpat
  have hsz : size (rowPairCode n (m + 1)) = 2 := rowPairCode_size n (m + 1)
  obtain ⟨f, hcov, hgr⟩ := hval.1
  let i0 : Fin (size (rowPairCode n (m + 1))) := ⟨0, by omega⟩
  let i1 : Fin (size (rowPairCode n (m + 1))) := ⟨1, by omega⟩
  have hlt : f i0 < f i1 := hcov.1 (Fin.mk_lt_mk.2 (by decide))
  have hrel : canon (fun _ => True) false (m + 1) (f i0) (f i1) :=
    hcov.2 (m + 1) (by omega) i0 i1
      ((rowPairCode_rel (by omega) (by omega) (by simp [i0]) (by simp [i1])).2
        (Or.inr ⟨le_rfl, by simp [i0, i1]⟩))
  have hcb_le : coreBoundN m ≤ f i0 :=
    no_proper_higher_row_source_lt_coreBoundN_all hm (m + 1) le_rfl (f i0) (f i1) hlt hrel
  have hle_val : f i1 ≤ canonicalValue n (rowPairCode n (m + 1)) := hgr.2 ⟨i1, rfl⟩
  exact (hcb_le.trans_lt hlt).trans_le hle_val

/-- **Unconditional Strict Core-Bound Hierarchy (`1 ≤ m < n`):**
`coreBoundN 1 < coreBoundN 2 < coreBoundN 3 < ...` -/
theorem coreBoundN_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    coreBoundN m < coreBoundN n :=
  (coreBoundN_lt_rowPairCode hm hmn).trans (canonicalValue_lt_coreBoundN rowPairCode_pattern)

/-- **Unconditional Strict Canonical-Answer Hierarchy (`1 ≤ m < n`):**
`canonicalAnswer 1 < canonicalAnswer 2 < canonicalAnswer 3 < ...` -/
theorem canonicalAnswer_strictMono {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    canonicalAnswer m < canonicalAnswer n := by
  let vp : canonicalRange n := ⟨canonicalValue n (rowPairCode n (m + 1)),
    rowPairCode n (m + 1), rowPairCode_pattern, rfl⟩
  have hle_vp : canonicalAnswer m ≤ valueIndex vp := by
    refine le_of_forall_lt fun α hα => ?_
    let u : canonicalRange m := (canonicalAnswer_iso m).symm ⟨α, hα⟩
    have hu : valueIndex u = α := by
      change ((canonicalAnswer_iso m) ((canonicalAnswer_iso m).symm ⟨α, hα⟩)).1 = α
      rw [(canonicalAnswer_iso m).apply_symm_apply]
    have hu_lt_vp : liftCanonMN hm hmn.le u < vp := by
      change u.1 < canonicalValue n (rowPairCode n (m + 1))
      obtain ⟨c, hc, huc⟩ := u.2
      rw [← huc]
      exact (canonicalValue_lt_coreBoundN hc).trans (coreBoundN_lt_rowPairCode hm hmn)
    rw [← hu, ← valueIndex_liftMN_eq hm hmn.le u]
    exact (canonicalAnswer_iso n).strictMono hu_lt_vp
  exact hle_vp.trans_lt (valueIndex_lt_answer vp)

end InitialSegmentHierarchy

/-! ### 5. Exact Base Coincidences (`m = 1` and `m = 2`) & `R1Calculator` Checks -/

section BaseCoincidences

open LogicUnity.CrossRepo.RnKappaRecursion
  (lhVal lhVal_mem lhVal_lt_coreBound lhVal_valueIndex valueIndex_lhVal
   lt_canonicalAnswer_of_le_eps0 kappaVal kappaVal_eps0 kappaVal_le_lhVal
   kappaVal_strictMono)
open LogicUnity.CrossRepo.RnKappaIndex (Wall wall_of_isLh canonical_hardWall)

/-- **Base coincidence (`m = 2`):** `coreBoundN 2 = coreBound`. -/
theorem coreBoundN_two_eq_coreBound : coreBoundN 2 = coreBound := by
  refine le_antisymm ?_ ?_
  · unfold coreBoundN
    apply Ordinal.iSup_le
    rintro ⟨c, hc⟩
    let v : canonicalRange 2 := ⟨canonicalValue 2 c, c, hc, rfl⟩
    have hlt : v.1 < coreBound := by
      rw [← lhVal_valueIndex v]
      exact lhVal_lt_coreBound (valueIndex_lt_answer v)
    exact hlt.le
  · rw [← iSup_lhVal_eq_coreBound]
    apply ciSup_le'
    rintro ⟨ξ, hξ⟩
    obtain ⟨c, hc, hval⟩ := lhVal_mem hξ
    rw [← hval]
    exact Ordinal.le_iSup (fun d : {d : ℕ // pattern 2 d} => canonicalValue 2 d.1) ⟨c, hc⟩

/-- Helper: in `canon (fun _ => True) false`, every proper row-2 pair `x < y` with
`y ≤ coreBound` satisfies `ε_ 0 < y` (in fact `RnSerialCalibration.P ≤ y`). -/
private lemma proper_row2_target_gt_eps0 {x y : O} (hxy : x < y) (hy : y ≤ coreBound)
    (h : canon (fun _ => True) false 2 x y) :
    (ε_ 0 : O) < y := by
  have h2 := (all_row_coreAgreement_N RnWilken313.presents_rows (by decide : 1 ≤ 2)
    (fun r _ hr => hr) y (by rwa [coreBoundN_two_eq_coreBound]) 2 le_rfl x).2.mpr h
  have hBw0 : RnSerialCalibration.Bw 0 < y := by
    simpa [RnSerialCalibration.Bw] using bot_lt_of_lt hxy
  have hP := (RnSerialCalibration.pair_lower RnWilken313.presents_rows hxy h2 hBw0).1
  have hBw1 : RnSerialCalibration.Bw 1 = RnSerialCalibration.P := by
    simp [RnSerialCalibration.Bw]
  rw [hBw1] at hP
  exact RnIndexCalibration.eps_lt_P.trans_le hP

/-- Every canonical order-2 value strictly below `ε_ 0` already lies in `canonicalRange 1`. -/
private lemma mem_canonicalRange_one_of_lt_eps0 {v : O} (hv : v ∈ canonicalRange 2)
    (hve : v < ε_ 0) : v ∈ canonicalRange 1 := by
  obtain ⟨d, hd, rfl⟩ := hv
  have hR := presents_canon (fun _ => True) false
  have hcd : pattern 1 (truncCodeMN 1 d) := truncCodeMN_pattern (by decide) hd
  have hval2 := canonicalValue_spec hd
  have hval1 := canonicalValue_spec hcd
  have hsz : size (truncCodeMN 1 d) = size d := truncCodeMN_size 1 d
  have hv_lt_cb : canonicalValue 2 d < coreBound := by
    rw [← coreBoundN_two_eq_coreBound]
    exact canonicalValue_lt_coreBoundN hd
  obtain ⟨f, hcov2, hgr2⟩ := hval2.1
  have hle1 : canonicalValue 1 (truncCodeMN 1 d) ≤ canonicalValue 2 d := by
    let f' : Fin (size (truncCodeMN 1 d)) → O := fun i => f ⟨i.val, by omega⟩
    have hcov1 : covers (canon (fun _ => True) false) 1 (truncCodeMN 1 d) f' := by
      refine ⟨fun i j hij => hcov2.1 (Fin.mk_lt_mk.2 hij), ?_⟩
      intro k hk i j hij
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact hcov2.2 0 (Nat.zero_le 2) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
          (by simpa [rel] using hij)
      · exact hcov2.2 k (by omega) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
          ((truncCodeMN_rel hkpos hk (by omega) (by omega)).1 hij)
    refine hval1.2 ⟨f', hcov1, ?_⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := hgr2.1
      exact ⟨⟨i.val, by omega⟩, hi⟩
    · rintro _ ⟨i, rfl⟩
      exact hgr2.2 ⟨⟨i.val, by omega⟩, rfl⟩
  obtain ⟨g, hcov1, hgr1⟩ := hval1.1
  have hle2 : canonicalValue 2 d ≤ canonicalValue 1 (truncCodeMN 1 d) := by
    let g' : Fin (size d) → O := fun i => g ⟨i.val, by omega⟩
    have hcov2' : covers (canon (fun _ => True) false) 2 d g' := by
      refine ⟨fun i j hij => hcov1.1 (Fin.mk_lt_mk.2 hij), ?_⟩
      intro k hk i j hij
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact hcov1.2 0 (Nat.zero_le 1) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
          (by simpa [rel] using hij)
      · by_cases hk1 : k ≤ 1
        · exact hcov1.2 k hk1 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
            ((truncCodeMN_rel hkpos hk1 i.isLt j.isLt).2 hij)
        · have hk2 : k = 2 := by omega
          subst hk2
          have hRij : canon (fun _ => True) false 2 (f i) (f j) := hcov2.2 2 le_rfl i j hij
          have hle_f : f i ≤ f j := ((hR.2 2 (by decide) trivial (f i) (f j)).mp hRij).1
          have hfj_lt_e : f j < ε_ 0 := (hgr2.2 ⟨j, rfl⟩).trans_lt hve
          have hfj_lt_cb : f j ≤ coreBound := (hgr2.2 ⟨j, rfl⟩).trans hv_lt_cb.le
          have heq_f : f i = f j := by
            rcases hle_f.lt_or_eq with hlt_f | heq
            · exact absurd (proper_row2_target_gt_eps0 hlt_f hfj_lt_cb hRij) hfj_lt_e.not_gt
            · exact heq
          have hij_eq : i = j := hcov2.1.injective heq_f
          subst hij_eq
          exact row_reflexive hR (by decide) trivial (g' i)
    refine hval2.2 ⟨g', hcov2', ?_⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨i, hi⟩ := hgr1.1
      exact ⟨⟨i.val, by omega⟩, hi⟩
    · rintro _ ⟨i, rfl⟩
      exact hgr1.2 ⟨⟨i.val, by omega⟩, rfl⟩
  exact ⟨truncCodeMN 1 d, hcd, le_antisymm hle1 hle2⟩

/-- For every `ξ < ε_ 0`, `lhVal ξ < ε_ 0`. -/
private lemma lhVal_lt_eps0_of_lt {ξ : O} (hξ : ξ < ε_ 0) : lhVal ξ < ε_ 0 := by
  have hξ2 : ξ < canonicalAnswer 2 := lt_canonicalAnswer_of_le_eps0 hξ.le
  have he2 : (ε_ 0 : O) < canonicalAnswer 2 := lt_canonicalAnswer_of_le_eps0 le_rfl
  have hκ_lt : kappaVal RnWilken313.rows ξ < ε_ 0 := by
    rw [← kappaVal_eps0 RnWilken313.presents_rows]
    exact kappaVal_strictMono RnWilken313.presents_rows hξ he2
  -- `kappaVal ξ` has `IsLh` in pure `R₁` with endpoint `< ε_ 0`.
  obtain ⟨a, ha⟩ := RnEpsilonLowerBound.exists_note_of_lt_epsilon hκ_lt
  have hEnd_lt : (R1Calculator.endpointNF a).repr < ε_ 0 :=
    RnLowChains.note_repr_lt_epsilon (R1Calculator.endpointNF a).val
  have hEnd_lt_P : (R1Calculator.endpointNF a).repr + 1 ≤ RnSerialCalibration.P :=
    (Order.add_one_le_of_lt hEnd_lt).trans RnIndexCalibration.eps_lt_P.le
  -- `RnWilken313.rows 1` agrees with `PureR1.R1` through `P`:
  have hSpec := RnKappaRecursion.kappaVal_spec RnWilken313.presents_rows hξ2
  have hLh2 := hSpec.2.1
  have hle_end : lhVal ξ ≤ (R1Calculator.endpointNF a).repr := by
    by_contra hgt
    have hlt_lh : (R1Calculator.endpointNF a).repr + 1 ≤ lhVal ξ :=
      Order.add_one_le_of_lt (not_le.1 hgt)
    have hκ_le : a.repr ≤ (R1Calculator.endpointNF a).repr + 1 :=
      (R1Calculator.repr_le_endpoint a.property).trans le_self_add
    have hr1_w : RnWilken313.rows 1 a.repr ((R1Calculator.endpointNF a).repr + 1) := by
      rw [ha]
      exact rowOne_between RnWilken313.presents_rows (by decide) (by rwa [← ha]) hlt_lh hLh2.1
    have hpure : R1Calculator.PureR1.R1 a.repr ((R1Calculator.endpointNF a).repr + 1) :=
      (RnSerialCalibration.agree_P RnWilken313.presents_rows hEnd_lt_P).1 hr1_w
    have hle' := (R1Calculator.PureR1.endpoint_isGreatest a).2 hpure
    exact (lt_add_one _).not_ge hle'
  exact hle_end.trans_lt hEnd_lt

/-- **Base coincidence (`m = 1`):** `coreBoundN 1 = ε_ 0`. -/
theorem coreBoundN_one_eq_eps0 : coreBoundN 1 = ε_ 0 := by
  refine le_antisymm ?_ ?_
  · -- `coreBoundN 1 ≤ ε_ 0`: if `ε_ 0 < coreBoundN 1`, some `v = canonicalValue 1 c` has
    -- `ε_ 0 < v < v + 1 ≤ coreBoundN 1 ≤ coreBound`, giving a contradiction between
    -- `pureR1_eps0_reaches` (in `R₁`) and `v` being a hard wall (in `R₂`).
    by_contra hgt
    have he_lt : (ε_ 0 : O) < coreBoundN 1 := not_le.1 hgt
    have hex : ∃ c : {c : ℕ // pattern 1 c}, (ε_ 0 : O) < canonicalValue 1 c.1 := by
      by_contra hall
      push Not at hall
      exact he_lt.not_ge (Ordinal.iSup_le hall)
    obtain ⟨⟨c, hc⟩, hev⟩ := hex
    let v : O := canonicalValue 1 c
    have hv_lt_cb1 : v < coreBoundN 1 := canonicalValue_lt_coreBoundN hc
    have hv1_le_cb1 : v + 1 ≤ coreBoundN 1 := Order.add_one_le_of_lt hv_lt_cb1
    have hv1_le_cb2 : v + 1 ≤ coreBoundN 2 :=
      hv1_le_cb1.trans (coreBoundN_strictMono (by decide) (by decide)).le
    have hR1 := presents_canon (· ≤ 1) false
    have h1_reach : canon (· ≤ 1) false 1 (ε_ 0) (v + 1) :=
      pureR1_eps0_reaches hR1 (hev.le.trans le_self_add)
    have hall_reach : canon (fun _ => True) false 1 (ε_ 0) (v + 1) :=
      (canon_all_agree_m_below_coreBoundN (by decide) (v + 1) hv1_le_cb1 1 le_rfl (ε_ 0)).mpr h1_reach
    have h2_reach : RnWilken313.rows 1 (ε_ 0) (v + 1) :=
      (all_row_coreAgreement_N RnWilken313.presents_rows (by decide : 1 ≤ 2)
        (fun r _ hr => hr) (v + 1) hv1_le_cb2 1 (by decide) (ε_ 0)).2.mpr hall_reach
    have hv2 : v ∈ canonicalRange 2 :=
      canonicalRange_subset_of_le (by decide) (by decide) ⟨c, hc, rfl⟩
    have hW : Wall (RnWilken313.rows 1) v :=
      canonical_hardWall RnWilken313.presents_rows ⟨v, hv2⟩
    exact hW (ε_ 0) hev.le (v + 1) (lt_add_one v) h2_reach
  · -- `ε_ 0 ≤ coreBoundN 1`: for every `α < ε_ 0`, `lhVal α ∈ canonicalRange 1` and `α ≤ lhVal α`.
    refine le_of_forall_lt fun α hα => ?_
    have hα2 : α < canonicalAnswer 2 := lt_canonicalAnswer_of_le_eps0 hα.le
    have hmem2 : lhVal α ∈ canonicalRange 2 := lhVal_mem hα2
    have hlt_e : lhVal α < ε_ 0 := lhVal_lt_eps0_of_lt hα
    have hmem1 : lhVal α ∈ canonicalRange 1 := mem_canonicalRange_one_of_lt_eps0 hmem2 hlt_e
    have hα_le : α ≤ lhVal α := by
      have hmono : StrictMono (fun x : Set.Iio (canonicalAnswer 2) => lhVal x.1) := by
        intro a b hab
        exact RnKappaRecursion.lhVal_strictMono hab b.2
      -- Even simpler: `α ≤ kappaVal rows α ≤ lhVal α`.
      have hκ_le : α ≤ kappaVal RnWilken313.rows α := by
        have hstep : ∀ β < canonicalAnswer 2, β ≤ kappaVal RnWilken313.rows β := by
          intro β
          refine WellFoundedLT.induction
            (motive := fun β => β < canonicalAnswer 2 → β ≤ kappaVal RnWilken313.rows β) β ?_
          intro β ih hβ
          refine le_of_forall_lt fun γ hγ => ?_
          exact (ih γ hγ (hγ.trans hβ)).trans_lt
            (kappaVal_strictMono RnWilken313.presents_rows hγ hβ)
        exact hstep α hα2
      exact hκ_le.trans (kappaVal_le_lhVal RnWilken313.presents_rows hα2)
    obtain ⟨c, hc, hval⟩ := hmem1
    rw [← hval] at hα_le
    exact hα_le.trans_lt (canonicalValue_lt_coreBoundN hc)

/-- **Base coincidence (`m = 1`):** `canonicalAnswer 1 = ε_ 0`. -/
theorem canonicalAnswer_one_eq_eps0 : canonicalAnswer 1 = ε_ 0 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_lt fun α hα => ?_
    let u : canonicalRange 1 := (canonicalAnswer_iso 1).symm ⟨α, hα⟩
    have hu : valueIndex u = α := by
      change ((canonicalAnswer_iso 1) ((canonicalAnswer_iso 1).symm ⟨α, hα⟩)).1 = α
      rw [(canonicalAnswer_iso 1).apply_symm_apply]
    have hu_lt_e : u.1 < ε_ 0 := by
      obtain ⟨c, hc, huc⟩ := u.2
      rw [← huc, ← coreBoundN_one_eq_eps0]
      exact canonicalValue_lt_coreBoundN hc
    have hu_lt_P : liftCanonMN (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) u < RnIndexCalibration.Pv := by
      change u.1 < RnSerialCalibration.P
      exact hu_lt_e.trans RnIndexCalibration.eps_lt_P
    rw [← hu, ← valueIndex_liftMN_eq (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) u,
      ← RnIndexCalibration.valueIndex_P]
    exact (canonicalAnswer_iso 2).strictMono hu_lt_P
  · refine le_of_forall_lt fun α hα => ?_
    have hα2 : α < canonicalAnswer 2 := lt_canonicalAnswer_of_le_eps0 hα.le
    have hmem2 : lhVal α ∈ canonicalRange 2 := lhVal_mem hα2
    have hlt_e : lhVal α < ε_ 0 := lhVal_lt_eps0_of_lt hα
    let u : canonicalRange 1 := ⟨lhVal α, mem_canonicalRange_one_of_lt_eps0 hmem2 hlt_e⟩
    have hidx : valueIndex u = α := by
      rw [← valueIndex_liftMN_eq (by decide : 1 ≤ 1) (by decide : 1 ≤ 2) u]
      exact valueIndex_lhVal hα2
    rw [← hidx]
    exact valueIndex_lt_answer u

/-! #### `R1Calculator` decidable checks below `ε₀` (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nZero : NONote := ⟨ONote.zero, by decide⟩
private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩
private def nOmegaPlus2 : NONote := ⟨ONote.oadd nOne.val 1 (ONote.oadd ONote.zero 2 ONote.zero), by decide⟩
private def nOmegaPowOmega : NONote := ⟨ONote.oadd nOmega.val 1 ONote.zero, by decide⟩
private def nOmegaPowOmegaEnd : NONote := ⟨ONote.oadd nOmega.val 1 nOmegaPlus1.val, by decide⟩

theorem check_r1_endpoint_zero : endpoint nZero.val = nZero.val := by decide
theorem check_r1_endpoint_omega : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem check_r1_interval_omega_omegaPlus1 : intervalCheck nOmega nOmegaPlus1 = true := by decide
theorem check_r1_interval_omega_omegaPlus2 : intervalCheck nOmega nOmegaPlus2 = false := by decide
theorem check_r1_endpoint_omegaPowOmega : endpoint nOmegaPowOmega.val = nOmegaPowOmegaEnd.val := by decide
theorem check_r1_interval_omegaPowOmega : intervalCheck nOmegaPowOmega nOmegaPowOmegaEnd = true := by decide

end R1CalculatorChecks

end BaseCoincidences

/-! ### 6. Axiom Audit -/

#print axioms strict_higher_incoming_rowM
#print axioms exists_strictMono_rowM_below
#print axioms agree_m_row_below
#print axioms canonicalValue_lt_coreBoundN
#print axioms no_proper_higher_row_le_coreBoundN
#print axioms all_row_coreAgreement_N
#print axioms canonicalValue_liftCodeMN
#print axioms canonicalRange_eq_lt_coreBoundN
#print axioms valueIndex_liftMN_eq
#print axioms hasValueRaw_liftMN
#print axioms coreBoundN_strictMono
#print axioms canonicalAnswer_strictMono
#print axioms coreBoundN_two_eq_coreBound
#print axioms coreBoundN_one_eq_eps0
#print axioms canonicalAnswer_one_eq_eps0

end LogicUnity.CrossRepo.RnGeneralCoreHierarchy
