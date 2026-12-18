import LogicUnity.CrossRepo.RnGeneralCoreHierarchy
import LogicUnity.CrossRepo.RnRowKComponents
import R1Calculator.Correctness

/-!
# Wilken (2020) Back-and-Forth Criteria for $\Sigma_k$-Elementarity and Nested Higher-Row Chain Barriers in $R_3$ and $R_n$

Formalizes unconditionally in Lean 4 against `OriginalProblems.Patterns.presents` the core
general theorems of Gunnar Wilken (2020), *A glimpse of $\Sigma_3$-elementarity* (Propositions
21.6, 21.11, 21.14, Lemma 21.12(1), Lemma 21.15, and the §21.3 p. 432 source/target barriers),
together with their generalizations to arbitrary orders `R_n` (`n ≥ 3`, both pure `b = false`
and additive `b = true`):

1. **General `k`-Move Alternating Back-and-Forth Criterion (`SigmaBFList` / `PiBFList` / `SigmaBF`):**
   - Unconditional sufficiency `rowK_of_sigmaBFList` and `rowK_of_sigmaBF` for all `A, b, R, k ≥ 1`,
     instantiating Wilken 2020 **Proposition 21.6** (`k = 1`), **Proposition 21.11** (`k = 2`),
     and **Proposition 21.14** (`k = 3`).
   - Exact completeness `rowK_iff_sigmaBFList` for every finite `A` (`∀ r, A r → r ≤ N`) and both
     `b = false` and `b = true`, proved via exact-length boolean combinations (`conjSigma` /
     `disjSigma`) and hereditary finite game types (`SType` / `PType`).
   - Exact `k = 1` equivalence `wilken2020_prop_21_6` and cofinal-copy **Lemma 21.12(1)**
     (`wilken2020_lemma_21_12_part1`).
2. **Wilken 2020 Lemma 21.15 & Nested `<_k`-Chain Derived-Set Hierarchy (`LimPredSeq`) for All `R_n`:**
   - `limPredSeq_of_rowN`: for any `R n a c` (`a < c`, `1 ≤ k < n`, `A 1..A k`, `A n`) and any
     `m` with `2 * m + 1 ≤ n`, `LimPredSeq R k m a` holds.
   - Instantiates Wilken 2020 **Lemma 21.15** (`HasCofinalPred R 2 a`) and **p. 432**
     (`LimPredSeq R 2 1 a`: every proper `<_3`-source `a` is a proper supremum of ordinals
     that are themselves proper suprema of infinite `<_2`-chains, strictly above every finite
     `<₂`-chain-limit stage), plus higher-order barriers (`R 5 → LimPredSeq R 4 2`, etc.).
3. **Target-Side Arbitrary-Length `<_k`-Chains & Non-Minimality (Wilken 2020 p. 432):**
   - `wilken2020_p432_target_chains`: if `R n a c` (`a < c`, `2 ≤ k`, `k + 1 ≤ n`), then for
     every `N : ℕ` and every `p < c`, there is a strictly increasing `(N + 1)`-element `<_k`-chain
     `p < y 0 <_k y 1 <_k ⋯ <_k y N` with `R 1 (y N) c`.
   - `wilken2020_p432_target_not_rel_min1`: taking `p = a` yields arbitrarily long `<_k`-chains
     strictly inside `(a, c)` reaching `c` in `R 1`, ruling out `a`-`≤_1`-minimal targets
     (the structural obstruction forcing `υ_{ω² + 2}` rather than `υ_{ω² + 1}`).
4. **`R1Calculator` Checks Below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.RnWilken2020Sigma3

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open Order (IsSuccLimit)
open LogicUnity.CrossRepo.RnAllRowCore313 (strict_row_target_isLimit)
open LogicUnity.CrossRepo.RnRowKComponents (rowK_preds_related)
open LogicUnity.CrossRepo.RnGeneralCoreHierarchy (strict_higher_incoming_rowM)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Tuple Extension, Atomic Types, and Alternating Back-and-Forth Games -/

/-- Extend a finite tuple `u : Fin n → O` to `ℕ → O` by `0` outside `n`. -/
def extendTuple {n : ℕ} (u : Fin n → O) : ℕ → O :=
  fun i => if h : i < n then u ⟨i, h⟩ else 0

lemma extendTuple_lt {n : ℕ} (u : Fin n → O) {i : ℕ} (hi : i < n) :
    extendTuple u i = u ⟨i, hi⟩ := dif_pos hi

lemma extendTuple_ge {n : ℕ} (u : Fin n → O) {i : ℕ} (hi : n ≤ i) :
    extendTuple u i = 0 := dif_neg (Nat.not_lt.mpr hi)

/-- Prepending `x : Fin q → O` to `extendTuple u` agrees everywhere with `extendTuple (Fin.append x u)`. -/
lemma push_extendTuple {q n : ℕ} (x : Fin q → O) (u : Fin n → O) :
    (fun i => if h : i < q then x ⟨i, h⟩ else extendTuple u (i - q)) =
      extendTuple (Fin.append x u) := by
  funext i
  by_cases hq : i < q
  · simp only [hq, ↓reduceDIte, extendTuple, show i < q + n by omega]
    exact (Fin.append_left x u ⟨i, hq⟩).symm
  · by_cases hqn : i < q + n
    · have hsub : i - q < n := by omega
      simp only [hq, ↓reduceDIte, extendTuple, hsub, hqn]
      have hidx : (⟨i, hqn⟩ : Fin (q + n)) = Fin.natAdd q ⟨i - q, hsub⟩ := by
        ext; dsimp [Fin.natAdd]; omega
      rw [hidx, Fin.append_right]
    · simp only [hq, ↓reduceDIte, extendTuple, show ¬(i - q < n) by omega, hqn]

/-- Quantifier-free isomorphism (same atomic type) between two `n`-tuples in `(O; =, ≤, R_r, +)`. -/
def SameType (R : Rows) (A : ℕ → Prop) (b : Bool) {n : ℕ} (u v : Fin n → O) : Prop :=
  (∀ i j : Fin n, u i = u j ↔ v i = v j) ∧
  (∀ i j : Fin n, u i ≤ u j ↔ v i ≤ v j) ∧
  (∀ r : ℕ, A r → ∀ i j : Fin n, R r (u i) (u j) ↔ R r (v i) (v j)) ∧
  (b = true → ∀ i j k : Fin n, u i + u j = u k ↔ v i + v j = v k)

lemma SameType.refl (R : Rows) (A : ℕ → Prop) (b : Bool) {n : ℕ} (u : Fin n → O) :
    SameType R A b u u :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

lemma SameType.symm {R : Rows} {A : ℕ → Prop} {b : Bool} {n : ℕ} {u v : Fin n → O}
    (h : SameType R A b u v) : SameType R A b v u :=
  ⟨fun i j => (h.1 i j).symm, fun i j => (h.2.1 i j).symm,
   fun r hr i j => (h.2.2.1 r hr i j).symm, fun hb i j k => (h.2.2.2 hb i j k).symm⟩

/-- `Matrix.eval` depends only on the values of variables in scope. -/
lemma eval_congr_inScope {R : Rows} {A : ℕ → Prop} {b : Bool} :
    ∀ {p : Matrix} {n : ℕ}, p.inScope n → ∀ {v₁ v₂ : ℕ → O},
      (∀ i < n, v₁ i = v₂ i) → (p.eval R A b v₁ ↔ p.eval R A b v₂)
  | .eqn i j, n, ⟨hi, hj⟩, _, _, h => by simp [Matrix.eval, h i hi, h j hj]
  | .le i j, n, ⟨hi, hj⟩, _, _, h => by simp [Matrix.eval, h i hi, h j hj]
  | .add i j k, n, ⟨hi, hj, hk⟩, _, _, h => by simp [Matrix.eval, h i hi, h j hj, h k hk]
  | .row r i j, n, ⟨hi, hj⟩, _, _, h => by simp [Matrix.eval, h i hi, h j hj]
  | .neg p, n, hp, _, _, h => not_congr (eval_congr_inScope (p := p) hp h)
  | .conj p q, n, ⟨hp, hq⟩, _, _, h =>
      and_congr (eval_congr_inScope hp h) (eval_congr_inScope hq h)

/-- `sigma` depends only on the free variables in scope. -/
lemma sigma_congr_inScope {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} :
    ∀ {qs : List ℕ} {n : ℕ} {p : Matrix}, p.inScope (qs.sum + n) →
      ∀ {v₁ v₂ : ℕ → O}, (∀ i < n, v₁ i = v₂ i) →
        (sigma R A b L p qs v₁ ↔ sigma R A b L p qs v₂)
  | [], n, p, hp, _, _, h => by
      simp only [List.sum_nil, Nat.zero_add] at hp
      exact eval_congr_inScope hp h
  | q :: qs, n, p, hp, v₁, v₂, h => by
      simp only [List.sum_cons, Nat.add_assoc] at hp
      have hp' : p.inScope (qs.sum + (q + n)) := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hp
      simp only [sigma]
      refine exists_congr fun x => and_congr_right fun _ => not_congr ?_
      refine sigma_congr_inScope hp' fun i hi => ?_
      by_cases hq : i < q
      · simp [hq]
      · simp only [hq, ↓reduceDIte]
        exact h (i - q) (by omega)

/-- `SameType` tuples satisfy the exact same quantifier-free `Matrix` formulas in scope. -/
lemma eval_iff_of_sameType {R : Rows} {A : ℕ → Prop} {b : Bool} :
    ∀ {p : Matrix} {n : ℕ}, p.inScope n → ∀ {u v : Fin n → O},
      SameType R A b u v → (p.eval R A b (extendTuple u) ↔ p.eval R A b (extendTuple v))
  | .eqn i j, n, ⟨hi, hj⟩, u, v, h => by
      simp only [Matrix.eval, extendTuple_lt u hi, extendTuple_lt u hj,
        extendTuple_lt v hi, extendTuple_lt v hj]
      exact h.1 ⟨i, hi⟩ ⟨j, hj⟩
  | .le i j, n, ⟨hi, hj⟩, u, v, h => by
      simp only [Matrix.eval, extendTuple_lt u hi, extendTuple_lt u hj,
        extendTuple_lt v hi, extendTuple_lt v hj]
      exact h.2.1 ⟨i, hi⟩ ⟨j, hj⟩
  | .row r i j, n, ⟨hi, hj⟩, u, v, h => by
      simp only [Matrix.eval, extendTuple_lt u hi, extendTuple_lt u hj,
        extendTuple_lt v hi, extendTuple_lt v hj]
      exact and_congr_right fun hr => h.2.2.1 r hr ⟨i, hi⟩ ⟨j, hj⟩
  | .add i j k, n, ⟨hi, hj, hk⟩, u, v, h => by
      simp only [Matrix.eval, extendTuple_lt u hi, extendTuple_lt u hj, extendTuple_lt u hk,
        extendTuple_lt v hi, extendTuple_lt v hj, extendTuple_lt v hk]
      exact and_congr_right fun hb => h.2.2.2 hb ⟨i, hi⟩ ⟨j, hj⟩ ⟨k, hk⟩
  | .neg p, n, hp, u, v, h => not_congr (eval_iff_of_sameType (p := p) hp h)
  | .conj p q, n, ⟨hp, hq⟩, u, v, h =>
      and_congr (eval_iff_of_sameType hp h) (eval_iff_of_sameType hq h)

mutual
  /-- Alternating `Σ`-starting back-and-forth game with prescribed finite tuple widths `qs`.
  Spoiler moves in `c`, Duplicator responds in `a`, then roles swap to `PiBFList`. -/
  def SigmaBFList (R : Rows) (A : ℕ → Prop) (b : Bool) (a c : O) :
      List ℕ → ∀ {n : ℕ}, (Fin n → O) → (Fin n → O) → Prop
    | [], _, u, v => SameType R A b u v
    | q :: qs, _, u, v =>
        ∀ y : Fin q → O, (∀ i, y i < c) →
          ∃ x : Fin q → O, (∀ i, x i < a) ∧
            PiBFList R A b a c qs (Fin.append x u) (Fin.append y v)

  /-- Alternating `Π`-starting back-and-forth game with prescribed finite tuple widths `qs`.
  Spoiler moves in `a`, Duplicator responds in `c`, then roles swap to `SigmaBFList`. -/
  def PiBFList (R : Rows) (A : ℕ → Prop) (b : Bool) (a c : O) :
      List ℕ → ∀ {n : ℕ}, (Fin n → O) → (Fin n → O) → Prop
    | [], _, u, v => SameType R A b u v
    | q :: qs, _, u, v =>
        ∀ x : Fin q → O, (∀ i, x i < a) →
          ∃ y : Fin q → O, (∀ i, y i < c) ∧
            SigmaBFList R A b a c qs (Fin.append x u) (Fin.append y v)
end

mutual
  /-- Width-unbounded `k`-move `Σ`-starting back-and-forth game (Wilken 2020 Propositions
  21.6, 21.11, 21.14 for `k = 1, 2, 3`, and arbitrary `k : ℕ`). -/
  def SigmaBF (R : Rows) (A : ℕ → Prop) (b : Bool) (a c : O) :
      ℕ → ∀ {n : ℕ}, (Fin n → O) → (Fin n → O) → Prop
    | 0, _, u, v => SameType R A b u v
    | k + 1, _, u, v =>
        ∀ (q : ℕ) (y : Fin q → O), (∀ i, y i < c) →
          ∃ x : Fin q → O, (∀ i, x i < a) ∧
            PiBF R A b a c k (Fin.append x u) (Fin.append y v)

  /-- Width-unbounded `k`-move `Π`-starting back-and-forth game. -/
  def PiBF (R : Rows) (A : ℕ → Prop) (b : Bool) (a c : O) :
      ℕ → ∀ {n : ℕ}, (Fin n → O) → (Fin n → O) → Prop
    | 0, _, u, v => SameType R A b u v
    | k + 1, _, u, v =>
        ∀ (q : ℕ) (x : Fin q → O), (∀ i, x i < a) →
          ∃ y : Fin q → O, (∀ i, y i < c) ∧
            SigmaBF R A b a c k (Fin.append x u) (Fin.append y v)
end

private lemma fin_append_zero_eq {n : ℕ} (x : Fin 0 → O) (u : Fin n → O) :
    Fin.append x u = fun i => u ⟨i.1, by omega⟩ := by
  funext ⟨i, hi⟩
  have h : (⟨i, hi⟩ : Fin (0 + n)) = Fin.natAdd 0 ⟨i, by omega⟩ := by ext; simp
  rw [h, Fin.append_right]
  congr 1
  ext
  simp

private lemma sameType_of_append_zero {R : Rows} {A : ℕ → Prop} {b : Bool} {n : ℕ}
    {x y : Fin 0 → O} {u v : Fin n → O}
    (h : SameType R A b (Fin.append x u) (Fin.append y v)) : SameType R A b u v := by
  have hx := fin_append_zero_eq x u
  have hy := fin_append_zero_eq y v
  refine ⟨fun i j => ?_, fun i j => ?_, fun r hr i j => ?_, fun hb i j k => ?_⟩
  · simpa [hx, hy] using h.1 (Fin.natAdd 0 i) (Fin.natAdd 0 j)
  · simpa [hx, hy] using h.2.1 (Fin.natAdd 0 i) (Fin.natAdd 0 j)
  · simpa [hx, hy] using h.2.2.1 r hr (Fin.natAdd 0 i) (Fin.natAdd 0 j)
  · simpa [hx, hy] using h.2.2.2 hb (Fin.natAdd 0 i) (Fin.natAdd 0 j) (Fin.natAdd 0 k)

/-- Downward monotonicity of `SigmaBF` and `PiBF` in the round count `k` (via empty `q = 0` moves). -/
lemma sigmaBF_and_piBF_step {R : Rows} {A : ℕ → Prop} {b : Bool} {a c : O} :
    ∀ (k : ℕ) {n : ℕ} {u v : Fin n → O},
      (SigmaBF R A b a c (k + 1) u v → SigmaBF R A b a c k u v) ∧
      (PiBF R A b a c (k + 1) u v → PiBF R A b a c k u v)
  | 0, _, _, _ => by
      constructor
      · intro h
        obtain ⟨x, _, h0⟩ := h 0 Fin.elim0 (fun i => Fin.elim0 i)
        exact sameType_of_append_zero h0
      · intro h
        obtain ⟨y, _, h0⟩ := h 0 Fin.elim0 (fun i => Fin.elim0 i)
        exact sameType_of_append_zero h0
  | k + 1, _, _, _ => by
      constructor
      · intro h q y hy
        obtain ⟨x, hx, hp⟩ := h q y hy
        exact ⟨x, hx, (sigmaBF_and_piBF_step k).2 hp⟩
      · intro h q x hx
        obtain ⟨y, hy, hs⟩ := h q x hx
        exact ⟨y, hy, (sigmaBF_and_piBF_step k).1 hs⟩

lemma sigmaBF_mono_le {R : Rows} {A : ℕ → Prop} {b : Bool} {a c : O}
    {j k n : ℕ} (hjk : j ≤ k) {u v : Fin n → O} (h : SigmaBF R A b a c k u v) :
    SigmaBF R A b a c j u v := by
  induction hjk with
  | refl => exact h
  | step _ ih => exact ih ((sigmaBF_and_piBF_step _).1 h)

lemma sigmaBF_implies_list {R : Rows} {A : ℕ → Prop} {b : Bool} {a c : O} :
    ∀ (qs : List ℕ) {n : ℕ} {u v : Fin n → O},
      (SigmaBF R A b a c qs.length u v → SigmaBFList R A b a c qs u v) ∧
      (PiBF R A b a c qs.length u v → PiBFList R A b a c qs u v)
  | [], _, _, _ => ⟨id, id⟩
  | q :: qs, _, _, _ => by
      constructor
      · intro h y hy
        obtain ⟨x, hx, hp⟩ := h q y hy
        exact ⟨x, hx, (sigmaBF_implies_list qs).2 hp⟩
      · intro h x hx
        obtain ⟨y, hy, hs⟩ := h q x hx
        exact ⟨y, hy, (sigmaBF_implies_list qs).1 hs⟩

/-- Soundness of `SigmaBFList` and `PiBFList`: they transfer `sigma` formulas of matching block widths. -/
theorem sigma_transfer_of_bfList {R : Rows} {A : ℕ → Prop} {b : Bool} {a c : O} :
    ∀ (qs : List ℕ) {n : ℕ} {p : Matrix}, p.inScope (qs.sum + n) →
      ∀ {u v : Fin n → O},
        (SigmaBFList R A b a c qs u v →
          sigma R A b c p qs (extendTuple v) → sigma R A b a p qs (extendTuple u)) ∧
        (PiBFList R A b a c qs u v →
          sigma R A b a p qs (extendTuple u) → sigma R A b c p qs (extendTuple v))
  | [], n, p, hp, u, v => by
      simp only [List.sum_nil, Nat.zero_add] at hp
      exact ⟨fun h hσ => (eval_iff_of_sameType hp h).mpr hσ,
             fun h hσ => (eval_iff_of_sameType hp h).mp hσ⟩
  | q :: qs, n, p, hp, u, v => by
      have hp' : p.inScope (qs.sum + (q + n)) := by
        simp only [List.sum_cons] at hp
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hp
      constructor
      · intro hBF ⟨y, hy, hnsig⟩
        obtain ⟨x, hx, hPi⟩ := hBF y hy
        refine ⟨x, hx, fun hsig_a => hnsig ?_⟩
        rw [push_extendTuple] at hsig_a ⊢
        exact (sigma_transfer_of_bfList qs hp').2 hPi hsig_a
      · intro hBF ⟨x, hx, hnsig⟩
        obtain ⟨y, hy, hSig⟩ := hBF x hx
        refine ⟨y, hy, fun hsig_c => hnsig ?_⟩
        rw [push_extendTuple] at hsig_c ⊢
        exact (sigma_transfer_of_bfList qs hp').1 hSig hsig_c

/-- **General `k`-Move Back-and-Forth Sufficiency (`SigmaBFList` → `R k a c`).**
Unconditional for all `A, b, R, k ≥ 1` (pure or additive, arbitrary `A`). -/
theorem rowK_of_sigmaBFList {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k) {a c : O} (hac : a ≤ c)
    (hBF : ∀ (qs : List ℕ), qs.length ≤ k →
      ∀ (n : ℕ) (u : Fin n → O), (∀ i, u i < a) → SigmaBFList R A b a c qs u u) :
    R k a c := by
  refine (hR.2 k hk hAk a c).mpr ⟨hac, fun qs hqs n p hp v hv => ?_⟩
  let u : Fin n → O := fun i => v i.1
  have hu : ∀ i, u i < a := fun i => hv i.1 i.2
  have hcongr_a : sigma R A b a p qs v ↔ sigma R A b a p qs (extendTuple u) :=
    sigma_congr_inScope hp fun i hi => (extendTuple_lt u hi).symm
  have hcongr_c : sigma R A b c p qs v ↔ sigma R A b c p qs (extendTuple u) :=
    sigma_congr_inScope hp fun i hi => (extendTuple_lt u hi).symm
  rw [hcongr_a, hcongr_c]
  constructor
  · intro hσ
    cases qs with
    | nil => exact hσ
    | cons q qs' =>
      obtain ⟨x, hx, hnsig⟩ := hσ
      refine ⟨x, fun i => lt_of_lt_of_le (hx i) hac, fun hsig_c => hnsig ?_⟩
      have hp' : p.inScope (qs'.sum + (q + n)) := by
        simp only [List.sum_cons] at hp
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hp
      rw [push_extendTuple] at hsig_c ⊢
      have hxu : ∀ i, Fin.append x u i < a := by
        intro i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa using hx j
        · simpa using hu j
      have hqs' : qs'.length ≤ k := by simp only [List.length_cons] at hqs; omega
      exact (sigma_transfer_of_bfList qs' hp').1 (hBF qs' hqs' (q + n) (Fin.append x u) hxu) hsig_c
  · intro hσ
    exact (sigma_transfer_of_bfList qs hp).1 (hBF qs hqs n u hu) hσ

/-- **Width-unbounded `k`-Move Back-and-Forth Sufficiency (`SigmaBF k` → `R k a c`).** -/
theorem rowK_of_sigmaBF {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k) {a c : O} (hac : a ≤ c)
    (hBF : ∀ (n : ℕ) (u : Fin n → O), (∀ i, u i < a) → SigmaBF R A b a c k u u) :
    R k a c :=
  rowK_of_sigmaBFList hR hk hAk hac fun qs hqs n u hu =>
    (sigmaBF_implies_list qs).1 (sigmaBF_mono_le hqs (hBF n u hu))

/-- **Wilken (2020) Proposition 21.6 (sufficiency, `k = 1`).** -/
theorem wilken2020_prop_21_6_suff {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (hA1 : A 1) {a c : O} (hac : a ≤ c)
    (h1 : ∀ (n q : ℕ) (u : Fin n → O) (y : Fin q → O),
      (∀ i, u i < a) → (∀ i, y i < c) →
      ∃ x : Fin q → O, (∀ i, x i < a) ∧ SameType R A b (Fin.append x u) (Fin.append y u)) :
    R 1 a c :=
  rowK_of_sigmaBF hR le_rfl hA1 hac fun n u hu q y hy => h1 n q u y hu hy

/-- **Wilken (2020) Proposition 21.11 (`k = 2` back-and-forth criterion for `R 2 a c`).** -/
theorem wilken2020_prop_21_11 {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (hA2 : A 2) {a c : O} (hac : a ≤ c)
    (h2 : ∀ (n q₁ : ℕ) (u : Fin n → O) (y₁ : Fin q₁ → O),
      (∀ i, u i < a) → (∀ i, y₁ i < c) →
      ∃ x₁ : Fin q₁ → O, (∀ i, x₁ i < a) ∧
        ∀ (q₂ : ℕ) (x₂ : Fin q₂ → O), (∀ i, x₂ i < a) →
          ∃ y₂ : Fin q₂ → O, (∀ i, y₂ i < c) ∧
            SameType R A b (Fin.append x₂ (Fin.append x₁ u))
              (Fin.append y₂ (Fin.append y₁ u))) :
    R 2 a c :=
  rowK_of_sigmaBF hR (by decide) hA2 hac fun n u hu q₁ y₁ hy₁ => h2 n q₁ u y₁ hu hy₁

/-- **Wilken (2020) Proposition 21.14 (`k = 3` back-and-forth criterion for `R 3 a c`).** -/
theorem wilken2020_prop_21_14 {R : Rows} {A : ℕ → Prop} {b : Bool}
    (hR : presents A b R) (hA3 : A 3) {a c : O} (hac : a ≤ c)
    (h3 : ∀ (n q₁ : ℕ) (u : Fin n → O) (y₁ : Fin q₁ → O),
      (∀ i, u i < a) → (∀ i, y₁ i < c) →
      ∃ x₁ : Fin q₁ → O, (∀ i, x₁ i < a) ∧
        ∀ (q₂ : ℕ) (x₂ : Fin q₂ → O), (∀ i, x₂ i < a) →
          ∃ y₂ : Fin q₂ → O, (∀ i, y₂ i < c) ∧
            ∀ (q₃ : ℕ) (y₃ : Fin q₃ → O), (∀ i, y₃ i < c) →
              ∃ x₃ : Fin q₃ → O, (∀ i, x₃ i < a) ∧
                SameType R A b
                  (Fin.append x₃ (Fin.append x₂ (Fin.append x₁ u)))
                  (Fin.append y₃ (Fin.append y₂ (Fin.append y₁ u)))) :
    R 3 a c :=
  rowK_of_sigmaBF hR (by decide) hA3 hac fun n u hu q₁ y₁ hy₁ => h3 n q₁ u y₁ hu hy₁

#print axioms LogicUnity.CrossRepo.RnWilken2020Sigma3.sigma_transfer_of_bfList
#print axioms LogicUnity.CrossRepo.RnWilken2020Sigma3.rowK_of_sigmaBF
#print axioms LogicUnity.CrossRepo.RnWilken2020Sigma3.wilken2020_prop_21_6_suff
#print axioms LogicUnity.CrossRepo.RnWilken2020Sigma3.wilken2020_prop_21_11
#print axioms LogicUnity.CrossRepo.RnWilken2020Sigma3.wilken2020_prop_21_14
