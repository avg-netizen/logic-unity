-- Origin: logic-unity, module LogicUnity.CrossRepo.RnSigmaBackAndForth; 1148 of 2304 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.ModelTheory.Order
import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic
import Proofs.N27.Presents
import Proofs.N61.AdditiveSuccessor
import Proofs.N61.StrictRows

/-! (Text of the whole file in the library; not everything it names is kept here.)

# General `Σ_k` Finite Back-and-Forth Characterization of `R_n` / `R_n⁺` and Wilken 2020 §21.3

Formalizes unconditionally in `OriginalProblems.Patterns.presents`:

1. **Finite Relational Isomorphisms (`FinIso`) & `Matrix.eval` Invariance:**
   - `FinIso R A ad X Y f`: order-, optional-addition-, and `A`-row-preserving bijection between
     finite sets of ordinals `X, Y : Finset O`, closed under `id`, `comp`, and `symm`.
   - `FinIso.eval_iff`: invariance of `Matrix.eval R A ad` under `FinIso`.
2. **General `k`-Alternation Back-and-Forth Game (`BFDown`, `BFUp`) & Unconditional Soundness:**
   - Mutually recursive `BFDown` / `BFUp` over arbitrary depth `k : ℕ`, arbitrary `A : ℕ → Prop`
     (finite or infinite, e.g. `R_n`, `R_n⁺`, `R_ω`, `R_ω⁺`), and either additivity flag `ad`.
   - `row_of_BFDown`: unconditional soundness `α ≤ β → (∀ X ⊆ Iio α, BFDown k X X id) → R k α β`
     for all `k ≥ 1` with `A k`.
   - Exact Wilken (2020, *A glimpse of Σ₃-elementarity*, §21.3) criteria:
     - `wilken_prop_21_11_row1` (Proposition 21.11 part 1, `R 1 α β`)
     - `wilken_prop_21_11_row2` (Proposition 21.11 part 2, `R 2 α β`)
     - `wilken_prop_21_14_row3` (Proposition 21.14, `R 3 α β`)
3. **Closure of `BFDown` under Composition and Suprema (Wilken 2020 Remark, pp. 428–429):**
   - `BFDown_trans` / `BFUp_trans` for all `k : ℕ`.
   - `BFDown_iSup_one` and `BFDown_iSup_two` for nonempty families of targets.
4. **Block-Bounded Back-and-Forth (`BFDown2Bounded`) & Exact `↔` Completeness for Finite `A`:**
   - Finite atomic diagram formula `diagMatrix` for any bounded `A` (`∀ r, A r → r ≤ N`).
   - `row1_iff_BFDown1`: exact `↔` characterization of `R 1 α β` via unbounded `BFDown 1`.
   - `row2_iff_BFDown2Bounded`: exact `↔` characterization of `R 2 α β` via block-bounded
     `BFDown2Bounded s t` (using finiteness of abstract atomic diagrams of fixed size `t + (s + n)`).
5. **Wilken (2020) Lemma 21.12(1–2):**
   - `wilken_lemma_21_12_part1`: cofinal diagram copies of `(X, Y)` inside `β`.
   - `wilken_lemma_21_12_part2`: cofinal diagram copies of `(X, Y)` inside `α` preserving
     `R 1 y α ↔ R 1 (f y) β`.
6. **Wilken (2020) Theorem 21.13 via Proposition 21.11:**
   - `pure_row_ge2_target_ge_eps_mul_omega_succ`: in every pure `presents A false R` with `A 1 ∧ A 2`,
     every proper pair along any row `k ≥ 2` has target `≥ ε₀ * (ω + 1)`.
   - `wilken_thm_21_13_via_bf`: direct proof of `R 2 (ε₀ * ω) (ε₀ * (ω + 1))` in every pure
     `presents A false R` with `A 1 ∧ A 2` (`R_2`, `R_n` for `n ≥ 2`, `R_ω`) using
     `wilken_prop_21_11_row2`.
7. **Wilken (2020) p. 432 `<₃`-Target Chain Theorem:**
   - `third_source_cofinal_rowTwo_chains` & `third_target_cofinal_rowTwo_chains`: whenever `R 3 α β`
     (`α < β`), for every `m : ℕ` and every `ρ < β`, there is a strictly increasing `<₂`-chain
     `c 0 <₂ ⋯ <₂ c m` above `ρ` below `β` with `R 1 (c m) β`.
   - `third_source_gt_of_min_rowTwo_target` & `pure_third_source_gt_eps_mul_omega_succ`: every proper
     `<₃`-source `α` strictly exceeds every minimal proper `<₂`-target (hence `ε₀ * (ω + 1) < α < β`
     in every pure `R` with `A 1 ∧ A 2 ∧ A 3`).
8. **`R1Calculator` Corroboration Below `ε₀` (`by decide`).**
-/

namespace LogicUnity.CrossRepo.RnSigmaBackAndForth

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61

open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Finite Relational Isomorphisms (`FinIso`) & `Matrix.eval` Invariance -/

section FinIsoSection

/-- A finite isomorphism `f : X → Y` in the relational language `{≤, (+ if ad), R_r (r ∈ A)}`. -/
structure FinIso (R : Rows) (A : ℕ → Prop) (ad : Bool) (X Y : Finset O) (f : O → O) : Prop where
  maps : ∀ x ∈ X, f x ∈ Y
  surj : ∀ y ∈ Y, ∃ x ∈ X, f x = y
  le_iff : ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≤ x₂ ↔ f x₁ ≤ f x₂
  add_iff : ad = true → ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ x₃ ∈ X, x₁ + x₂ = x₃ ↔ f x₁ + f x₂ = f x₃
  row_iff : ∀ r, A r → ∀ x₁ ∈ X, ∀ x₂ ∈ X, R r x₁ x₂ ↔ R r (f x₁) (f x₂)

lemma FinIso.injOn {R : Rows} {A : ℕ → Prop} {ad : Bool} {X Y : Finset O} {f : O → O}
    (hf : FinIso R A ad X Y f) {x₁ x₂ : O} (h₁ : x₁ ∈ X) (h₂ : x₂ ∈ X)
    (heq : f x₁ = f x₂) : x₁ = x₂ :=
  le_antisymm ((hf.le_iff x₁ h₁ x₂ h₂).mpr heq.le) ((hf.le_iff x₂ h₂ x₁ h₁).mpr heq.symm.le)

lemma FinIso.eq_iff {R : Rows} {A : ℕ → Prop} {ad : Bool} {X Y : Finset O} {f : O → O}
    (hf : FinIso R A ad X Y f) {x₁ x₂ : O} (h₁ : x₁ ∈ X) (h₂ : x₂ ∈ X) :
    x₁ = x₂ ↔ f x₁ = f x₂ :=
  ⟨fun h => congrArg f h, hf.injOn h₁ h₂⟩

lemma FinIso.lt_iff {R : Rows} {A : ℕ → Prop} {ad : Bool} {X Y : Finset O} {f : O → O}
    (hf : FinIso R A ad X Y f) {x₁ x₂ : O} (h₁ : x₁ ∈ X) (h₂ : x₂ ∈ X) :
    x₁ < x₂ ↔ f x₁ < f x₂ := by
  rw [← not_le, ← not_le]
  exact not_congr (hf.le_iff x₂ h₂ x₁ h₁)

lemma FinIso.id (R : Rows) (A : ℕ → Prop) (ad : Bool) (X : Finset O) :
    FinIso R A ad X X id where
  maps _ hx := hx
  surj y hy := ⟨y, hy, rfl⟩
  le_iff _ _ _ _ := Iff.rfl
  add_iff _ _ _ _ _ _ _ := Iff.rfl
  row_iff _ _ _ _ _ _ := Iff.rfl

/-- Every `FinIso` preserves `Matrix.eval` on valuations inside `X`. -/
lemma FinIso.eval_iff {R : Rows} {A : ℕ → Prop} {ad : Bool} {X Y : Finset O} {f : O → O}
    (hf : FinIso R A ad X Y f) :
    ∀ {n : ℕ} (p : Matrix), p.inScope n → ∀ {v w : ℕ → O},
      (∀ i < n, v i ∈ X ∧ w i = f (v i)) →
      (p.eval R A ad v ↔ p.eval R A ad w)
  | _, .eqn i j, ⟨hi, hj⟩, v, w, hvw => by
    simp only [Matrix.eval]
    rw [(hvw i hi).2, (hvw j hj).2]
    exact hf.eq_iff (hvw i hi).1 (hvw j hj).1
  | _, .le i j, ⟨hi, hj⟩, v, w, hvw => by
    simp only [Matrix.eval]
    rw [(hvw i hi).2, (hvw j hj).2]
    exact hf.le_iff (v i) (hvw i hi).1 (v j) (hvw j hj).1
  | _, .row r i j, ⟨hi, hj⟩, v, w, hvw => by
    simp only [Matrix.eval]
    rw [(hvw i hi).2, (hvw j hj).2]
    exact and_congr_right fun hr => hf.row_iff r hr (v i) (hvw i hi).1 (v j) (hvw j hj).1
  | _, .add i j l, ⟨hi, hj, hl⟩, v, w, hvw => by
    simp only [Matrix.eval]
    rw [(hvw i hi).2, (hvw j hj).2, (hvw l hl).2]
    exact and_congr_right fun had =>
      hf.add_iff had (v i) (hvw i hi).1 (v j) (hvw j hj).1 (v l) (hvw l hl).1
  | _, .neg p, hp, v, w, hvw =>
    not_congr (hf.eval_iff p hp hvw)
  | _, .conj p q, ⟨hp, hq⟩, v, w, hvw =>
    and_congr (hf.eval_iff p hp hvw) (hf.eval_iff q hq hvw)

end FinIsoSection

/-! ### 2. General `k`-Alternation Back-and-Forth Game (`BFDown`, `BFUp`) & Unconditional Soundness -/

section BackAndForthGame

mutual
  /-- Downward `k`-alternation finite back-and-forth relation from `β` to `α` extending `f : X ≃ Y`.
  At `k = 1` this is Wilken 2020 Prop. 21.11(1); at `k = 2`, Prop. 21.11(2); at `k = 3`, Prop. 21.14. -/
  def BFDown (R : Rows) (A : ℕ → Prop) (ad : Bool) (α β : O) :
      ℕ → Finset O → Finset O → (O → O) → Prop
    | 0, X, Y, f => FinIso R A ad X Y f
    | k + 1, X, Y, f =>
        FinIso R A ad X Y f ∧
        ∀ Y' : Finset O, Y ⊆ Y' → (∀ y ∈ Y', y < β) →
          ∃ (X' : Finset O) (f' : O → O),
            X ⊆ X' ∧ (∀ x ∈ X', x < α) ∧ (∀ x ∈ X, f' x = f x) ∧
            BFUp R A ad α β k X' Y' f'

  /-- Upward `k`-alternation finite back-and-forth relation from `α` to `β` extending `f : X ≃ Y`. -/
  def BFUp (R : Rows) (A : ℕ → Prop) (ad : Bool) (α β : O) :
      ℕ → Finset O → Finset O → (O → O) → Prop
    | 0, X, Y, f => FinIso R A ad X Y f
    | k + 1, X, Y, f =>
        FinIso R A ad X Y f ∧
        ∀ X' : Finset O, X ⊆ X' → (∀ x ∈ X', x < α) →
          ∃ (Y' : Finset O) (f' : O → O),
            Y ⊆ Y' ∧ (∀ y ∈ Y', y < β) ∧ (∀ x ∈ X, f' x = f x) ∧
            BFDown R A ad α β k X' Y' f'
end

lemma BFDown_finIso {R : Rows} {A : ℕ → Prop} {ad : Bool} {α β : O} {k : ℕ}
    {X Y : Finset O} {f : O → O} (h : BFDown R A ad α β k X Y f) :
    FinIso R A ad X Y f := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

lemma BFUp_finIso {R : Rows} {A : ℕ → Prop} {ad : Bool} {α β : O} {k : ℕ}
    {X Y : Finset O} {f : O → O} (h : BFUp R A ad α β k X Y f) :
    FinIso R A ad X Y f := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

lemma BF_step_down {R : Rows} {A : ℕ → Prop} {ad : Bool} {α β : O} :
    ∀ (k : ℕ) (X Y : Finset O) (f : O → O),
      (BFDown R A ad α β (k + 1) X Y f → BFDown R A ad α β k X Y f) ∧
      (BFUp R A ad α β (k + 1) X Y f → BFUp R A ad α β k X Y f)
  | 0, _, _, _ => ⟨fun h => h.1, fun h => h.1⟩
  | k + 1, X, Y, f => by
    constructor
    · rintro ⟨hf, hstep⟩
      refine ⟨hf, fun Y' hYY' hY' => ?_⟩
      obtain ⟨X', f', hXX', hX', hfix, hup⟩ := hstep Y' hYY' hY'
      exact ⟨X', f', hXX', hX', hfix, (BF_step_down k X' Y' f').2 hup⟩
    · rintro ⟨hf, hstep⟩
      refine ⟨hf, fun X' hXX' hX' => ?_⟩
      obtain ⟨Y', f', hYY', hY', hfix, hdn⟩ := hstep X' hXX' hX'
      exact ⟨Y', f', hYY', hY', hfix, (BF_step_down k X' Y' f').1 hdn⟩

lemma BFDown_mono_level {R : Rows} {A : ℕ → Prop} {ad : Bool} {α β : O}
    {m k : ℕ} (hmk : m ≤ k) {X Y : Finset O} {f : O → O}
    (h : BFDown R A ad α β k X Y f) : BFDown R A ad α β m X Y f := by
  induction hmk with
  | refl => exact h
  | step _ ih => exact ih ((BF_step_down _ X Y f).1 h)

/-- Core transfer of `sigma` along `BFUp` (forward) and `BFDown` (backward) for any block list. -/
theorem sigma_transfer_of_BF {R : Rows} {A : ℕ → Prop} {ad : Bool} {α β : O} :
    ∀ (blocks : List ℕ) (n : ℕ) (p : Matrix), p.inScope (blocks.sum + n) →
      ∀ (X Y : Finset O) (f : O → O) (v w : ℕ → O),
      (∀ x ∈ X, x < α) → (∀ y ∈ Y, y < β) →
      (∀ i < n, v i ∈ X ∧ w i = f (v i)) →
      (BFUp R A ad α β blocks.length X Y f →
        sigma R A ad α p blocks v → sigma R A ad β p blocks w) ∧
      (BFDown R A ad α β blocks.length X Y f →
        sigma R A ad β p blocks w → sigma R A ad α p blocks v)
  | [], n, p, hp, X, Y, f, v, w, _, _, hvw => by
    simp only [List.sum_nil, zero_add] at hp
    simp only [List.length_nil, sigma]
    exact ⟨fun h => (BFUp_finIso h).eval_iff p hp hvw |>.mp,
           fun h => (BFDown_finIso h).eval_iff p hp hvw |>.mpr⟩
  | k :: ks, n, p, hp, X, Y, f, v, w, hX, hY, hvw => by
    have hp' : p.inScope (ks.sum + (k + n)) := by
      have : ks.sum + (k + n) = (k :: ks).sum + n := by simp only [List.sum_cons]; omega
      rwa [this]
    constructor
    · intro hup hsig
      rcases hsig with ⟨a, ha, hnot⟩
      let X' : Finset O := X ∪ Finset.image a Finset.univ
      have hXX' : X ⊆ X' := Finset.subset_union_left
      have hX'α : ∀ x ∈ X', x < α := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact hX x hx
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact ha i
      obtain ⟨Y', f', hYY', hY'β, hfix, hdn⟩ := hup.2 X' hXX' hX'α
      have hf' := BFDown_finIso hdn
      let b : Fin k → O := fun i => f' (a i)
      have hb : ∀ i, b i < β := fun i =>
        hY'β _ (hf'.maps _ (Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ i))))
      refine ⟨b, hb, fun hsigB => hnot ?_⟩
      have hvw' : ∀ i < k + n,
          (fun j => if h : j < k then a ⟨j, h⟩ else v (j - k)) i ∈ X' ∧
          (fun j => if h : j < k then b ⟨j, h⟩ else w (j - k)) i =
            f' ((fun j => if h : j < k then a ⟨j, h⟩ else v (j - k)) i) := by
        intro i hi
        by_cases hik : i < k
        · simp only [hik, dite_true]
          exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ _)), rfl⟩
        · simp only [hik, dite_false]
          have hi' : i - k < n := by omega
          exact ⟨hXX' (hvw (i - k) hi').1, by rw [(hvw (i - k) hi').2, hfix _ (hvw (i - k) hi').1]⟩
      exact (sigma_transfer_of_BF ks (k + n) p hp' X' Y' f' _ _ hX'α hY'β hvw').2 hdn hsigB
    · intro hdn hsig
      rcases hsig with ⟨b, hb, hnot⟩
      let Y' : Finset O := Y ∪ Finset.image b Finset.univ
      have hYY' : Y ⊆ Y' := Finset.subset_union_left
      have hY'β : ∀ y ∈ Y', y < β := by
        intro y hy
        rcases Finset.mem_union.mp hy with hy | hy
        · exact hY y hy
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
          exact hb i
      obtain ⟨X', f', hXX', hX'α, hfix, hup⟩ := hdn.2 Y' hYY' hY'β
      have hf' := BFUp_finIso hup
      have hex : ∀ i : Fin k, ∃ x ∈ X', f' x = b i := fun i =>
        hf'.surj _ (Finset.mem_union_right _ (Finset.mem_image_of_mem b (Finset.mem_univ i)))
      let a : Fin k → O := fun i => Classical.choose (hex i)
      have ha_mem : ∀ i, a i ∈ X' := fun i => (Classical.choose_spec (hex i)).1
      have ha_eq : ∀ i, f' (a i) = b i := fun i => (Classical.choose_spec (hex i)).2
      refine ⟨a, fun i => hX'α _ (ha_mem i), fun hsigA => hnot ?_⟩
      have hvw' : ∀ i < k + n,
          (fun j => if h : j < k then a ⟨j, h⟩ else v (j - k)) i ∈ X' ∧
          (fun j => if h : j < k then b ⟨j, h⟩ else w (j - k)) i =
            f' ((fun j => if h : j < k then a ⟨j, h⟩ else v (j - k)) i) := by
        intro i hi
        by_cases hik : i < k
        · simp only [hik, dite_true]
          exact ⟨ha_mem _, (ha_eq _).symm⟩
        · simp only [hik, dite_false]
          have hi' : i - k < n := by omega
          exact ⟨hXX' (hvw (i - k) hi').1, by rw [(hvw (i - k) hi').2, hfix _ (hvw (i - k) hi').1]⟩
      exact (sigma_transfer_of_BF ks (k + n) p hp' X' Y' f' _ _ hX'α hY'β hvw').1 hup hsigA

/-- When `α ≤ β`, universal `BFDown k` on `(X, X, id)` automatically yields `BFUp (k + 1)` on `(X, X, id)`. -/
lemma BFUp_id_of_BFDown {R : Rows} {A : ℕ → Prop} {ad : Bool} {α β : O} {k : ℕ}
    (hαβ : α ≤ β)
    (h : ∀ X : Finset O, (∀ x ∈ X, x < α) → BFDown R A ad α β k X X id)
    (X : Finset O) :
    BFUp R A ad α β (k + 1) X X id :=
  ⟨FinIso.id R A ad X, fun X' hXX' hX' =>
    ⟨X', id, hXX', fun x hx => (hX' x hx).trans_le hαβ, fun _ _ => rfl, h X' hX'⟩⟩

/-- **Unconditional Soundness of `k`-Alternation Back-and-Forth (`R_n`, `R_n⁺`, `R_ω`, `R_ω⁺`).**
For every `presents A ad R`, every `k ≥ 1` with `A k`, and any `α ≤ β`, if every finite
`X ⊆ Iio α` satisfies `BFDown R A ad α β k X X id`, then `R k α β`. -/
theorem row_of_BFDown {R : Rows} {A : ℕ → Prop} {ad : Bool} (hR : presents A ad R)
    {k : ℕ} (hk : 0 < k) (hAk : A k) {α β : O} (hαβ : α ≤ β)
    (hbf : ∀ X : Finset O, (∀ x ∈ X, x < α) → BFDown R A ad α β k X X id) :
    R k α β := by
  refine (hR.2 k hk hAk α β).mpr ⟨hαβ, fun blocks hlen n p hp v hv => ?_⟩
  let X : Finset O := Finset.image (fun i : Fin n => v i) Finset.univ
  have hXα : ∀ x ∈ X, x < α := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hv i.1 i.2
  have hXβ : ∀ x ∈ X, x < β := fun x hx => (hXα x hx).trans_le hαβ
  have hvv : ∀ i < n, v i ∈ X ∧ v i = id (v i) := fun i hi =>
    ⟨Finset.mem_image_of_mem (fun j : Fin n => v j) (Finset.mem_univ ⟨i, hi⟩), rfl⟩
  constructor
  · rcases blocks with _ | ⟨l, ls⟩
    · exact id
    · have hls : ls.length < k := by simp at hlen; omega
      have hbf_ls : ∀ X' : Finset O, (∀ x ∈ X', x < α) →
          BFDown R A ad α β ls.length X' X' id :=
        fun X' hX' => BFDown_mono_level hls.le (hbf X' hX')
      have hup : BFUp R A ad α β (l :: ls).length X X id :=
        BFUp_id_of_BFDown hαβ hbf_ls X
      exact (sigma_transfer_of_BF (l :: ls) n p hp X X id v v hXα hXβ hvv).1 hup
  · have hdn : BFDown R A ad α β blocks.length X X id :=
      BFDown_mono_level hlen (hbf X hXα)
    exact (sigma_transfer_of_BF blocks n p hp X X id v v hXα hXβ hvv).2 hdn

end BackAndForthGame

/-! ### 4. Finite Atomic Diagrams, Completeness for `R 1` & `R 2` (Finite `A`), and Wilken Lemma 21.12 -/

section FiniteDiagramCompleteness

/-- Complete atomic diagram of an `m`-tuple in `{≤, (+ if ad), R_r (r ≤ N)}`. -/
@[ext]
structure AbstractDiag (N m : ℕ) where
  leRel : Fin m → Fin m → Bool
  rowRel : Fin (N + 1) → Fin m → Fin m → Bool
  addRel : Fin m → Fin m → Fin m → Bool

instance instFintypeAbstractDiag (N m : ℕ) : Fintype (AbstractDiag N m) :=
  Fintype.ofEquiv
    ((Fin m → Fin m → Bool) × (Fin (N + 1) → Fin m → Fin m → Bool) × (Fin m → Fin m → Fin m → Bool))
    { toFun := fun ⟨l, r, a⟩ => ⟨l, r, a⟩
      invFun := fun d => ⟨d.leRel, d.rowRel, d.addRel⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

/-- The actual atomic diagram realized by an `m`-tuple `x : Fin m → O`. -/
noncomputable def diagOf (R : Rows) (A : ℕ → Prop) (ad : Bool) (N : ℕ) {m : ℕ}
    (x : Fin m → O) : AbstractDiag N m where
  leRel i j := decide (x i ≤ x j)
  rowRel r i j := decide (A r.1 ∧ R r.1 (x i) (x j))
  addRel i j l := decide (ad = true ∧ x i + x j = x l)

/-- Conjunction of a list of matrices starting from a base matrix. -/
def matConjList (base : Matrix) : List Matrix → Matrix
  | [] => base
  | p :: ps => .conj p (matConjList base ps)

lemma matConjList_inScope {n : ℕ} {base : Matrix} (hb : base.inScope n) :
    ∀ (ps : List Matrix), (∀ p ∈ ps, p.inScope n) → (matConjList base ps).inScope n
  | [], _ => hb
  | p :: ps, hps =>
    ⟨hps p (List.mem_cons_self ..),
     matConjList_inScope hb ps (fun q hq => hps q (List.mem_cons_of_mem _ hq))⟩

lemma matConjList_eval {R : Rows} {A : ℕ → Prop} {ad : Bool} {v : ℕ → O} {base : Matrix} :
    ∀ (ps : List Matrix),
      (matConjList base ps).eval R A ad v ↔
        base.eval R A ad v ∧ ∀ p ∈ ps, p.eval R A ad v
  | [] => by simp [matConjList]
  | p :: ps => by
    simp only [matConjList, Matrix.eval, matConjList_eval ps, List.mem_cons, forall_eq_or_imp]
    tauto

/-- Disjunction of a list of matrices starting from a base matrix. -/
def matDisjList (base : Matrix) : List Matrix → Matrix
  | [] => base
  | p :: ps => .neg (.conj (.neg p) (.neg (matDisjList base ps)))

lemma matDisjList_inScope {n : ℕ} {base : Matrix} (hb : base.inScope n) :
    ∀ (ps : List Matrix), (∀ p ∈ ps, p.inScope n) → (matDisjList base ps).inScope n
  | [], _ => hb
  | p :: ps, hps =>
    ⟨hps p (List.mem_cons_self ..),
     matDisjList_inScope hb ps (fun q hq => hps q (List.mem_cons_of_mem _ hq))⟩

lemma matDisjList_eval {R : Rows} {A : ℕ → Prop} {ad : Bool} {v : ℕ → O} {base : Matrix} :
    ∀ (ps : List Matrix),
      (matDisjList base ps).eval R A ad v ↔
        base.eval R A ad v ∨ ∃ p ∈ ps, p.eval R A ad v
  | [] => by simp [matDisjList]
  | p :: ps => by
    simp only [matDisjList, Matrix.eval, matDisjList_eval ps, List.mem_cons]
    constructor
    · intro h
      by_cases hp : p.eval R A ad v
      · exact Or.inr ⟨p, Or.inl rfl, hp⟩
      · have hrest : base.eval R A ad v ∨ ∃ q ∈ ps, q.eval R A ad v := by
          by_contra hno
          exact h ⟨hp, hno⟩
        rcases hrest with hb | ⟨q, hq, hqe⟩
        · exact Or.inl hb
        · exact Or.inr ⟨q, Or.inr hq, hqe⟩
    · rintro (hb | ⟨q, rfl | hq, hqe⟩) ⟨hnp, hnr⟩
      · exact hnr (Or.inl hb)
      · exact hnp hqe
      · exact hnr (Or.inr ⟨q, hq, hqe⟩)

/-- Atomic diagram `Matrix` for `d : AbstractDiag N m` (for `0 < m`). -/
def diagMatrix {N m : ℕ} (d : AbstractDiag N m) : Matrix :=
  let leLits : List Matrix :=
    (List.finRange m).flatMap fun i =>
      (List.finRange m).map fun j =>
        if d.leRel i j then .le i.1 j.1 else .neg (.le i.1 j.1)
  let rowLits : List Matrix :=
    (List.finRange (N + 1)).flatMap fun r =>
      (List.finRange m).flatMap fun i =>
        (List.finRange m).map fun j =>
          if d.rowRel r i j then .row r.1 i.1 j.1 else .neg (.row r.1 i.1 j.1)
  let addLits : List Matrix :=
    (List.finRange m).flatMap fun i =>
      (List.finRange m).flatMap fun j =>
        (List.finRange m).map fun l =>
          if d.addRel i j l then .add i.1 j.1 l.1 else .neg (.add i.1 j.1 l.1)
  matConjList (.eqn 0 0) (leLits ++ rowLits ++ addLits)

lemma diagMatrix_inScope {N m : ℕ} (hm : 0 < m) (d : AbstractDiag N m) :
    (diagMatrix d).inScope m := by
  refine matConjList_inScope (by simp [Matrix.inScope, hm]) _ ?_
  intro p hp
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hp
  rcases hp with (⟨i, j, rfl⟩ | ⟨r, i, j, rfl⟩) | ⟨i, j, l, rfl⟩
  · split <;> exact ⟨i.2, j.2⟩
  · split <;> exact ⟨i.2, j.2⟩
  · split <;> exact ⟨i.2, j.2, l.2⟩

lemma diagMatrix_eval_iff {R : Rows} {A : ℕ → Prop} {ad : Bool} {N m : ℕ}
    (d : AbstractDiag N m) (v : ℕ → O) :
    (diagMatrix d).eval R A ad v ↔ diagOf R A ad N (fun i : Fin m => v i.1) = d := by
  unfold diagMatrix
  rw [matConjList_eval]
  simp only [Matrix.eval, true_and, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_finRange, true_and]
  constructor
  · intro hall
    ext
    · rename_i i j
      have h := hall _ (Or.inl (Or.inl ⟨i, j, rfl⟩))
      simp only [diagOf]
      cases hval : d.leRel i j <;> simp [hval, Matrix.eval] at h ⊢ <;> exact h
    · rename_i r i j
      have h := hall _ (Or.inl (Or.inr ⟨r, i, j, rfl⟩))
      simp only [diagOf]
      cases hval : d.rowRel r i j <;> simp [hval, Matrix.eval] at h ⊢ <;> exact h
    · rename_i i j l
      have h := hall _ (Or.inr ⟨i, j, l, rfl⟩)
      simp only [diagOf]
      cases hval : d.addRel i j l <;> simp [hval, Matrix.eval] at h ⊢ <;> exact h
  · rintro rfl p hp
    rcases hp with (⟨i, j, rfl⟩ | ⟨r, i, j, rfl⟩) | ⟨i, j, l, rfl⟩
    · simp only [diagOf]
      by_cases h : v i.1 ≤ v j.1 <;> simp [h, Matrix.eval]
    · simp only [diagOf]
      by_cases h : A r.1 ∧ R r.1 (v i.1) (v j.1) <;> simp [h, Matrix.eval]
    · simp only [diagOf]
      by_cases h : ad = true ∧ v i.1 + v j.1 = v l.1 <;> simp [h, Matrix.eval]

/-- Equal atomic diagrams on `Fin m → O` (for `A` bounded by `N`) induce a `FinIso`. -/
lemma finIso_of_diagOf_eq {R : Rows} {A : ℕ → Prop} {ad : Bool} {N m : ℕ}
    (hAN : ∀ r, A r → r ≤ N) {x y : Fin m → O}
    (hdiag : diagOf R A ad N x = diagOf R A ad N y) :
    ∃ f : O → O, (∀ i : Fin m, f (x i) = y i) ∧
      FinIso R A ad (Finset.image x Finset.univ) (Finset.image y Finset.univ) f := by
  have hle : ∀ i j : Fin m, x i ≤ x j ↔ y i ≤ y j := by
    intro i j
    have := congrArg (fun d => d.leRel i j) hdiag
    simpa [diagOf] using this
  have heq : ∀ i j : Fin m, x i = x j → y i = y j := fun i j h =>
    le_antisymm ((hle i j).mp h.le) ((hle j i).mp h.symm.le)
  have hrow : ∀ r, A r → ∀ i j : Fin m, R r (x i) (x j) ↔ R r (y i) (y j) := by
    intro r hr i j
    have hlt : r < N + 1 := Nat.lt_succ_of_le (hAN r hr)
    have := congrArg (fun d => d.rowRel ⟨r, hlt⟩ i j) hdiag
    simpa [diagOf, hr] using this
  have hadd : ad = true → ∀ i j l : Fin m, x i + x j = x l ↔ y i + y j = y l := by
    intro had i j l
    have := congrArg (fun d => d.addRel i j l) hdiag
    simpa [diagOf, had] using this
  let f : O → O := fun a =>
    if h : ∃ i : Fin m, x i = a then y (Classical.choose h) else a
  have hf_eq : ∀ i : Fin m, f (x i) = y i := by
    intro i
    have hex : ∃ j : Fin m, x j = x i := ⟨i, rfl⟩
    simp only [f, hex, dite_true]
    exact heq _ i (Classical.choose_spec hex)
  refine ⟨f, hf_eq, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    rw [hf_eq i]
    exact Finset.mem_image_of_mem y (Finset.mem_univ i)
  · intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i), hf_eq i⟩
  · intro a₁ h₁ a₂ h₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h₂
    rw [hf_eq i, hf_eq j]
    exact hle i j
  · intro had a₁ h₁ a₂ h₂ a₃ h₃
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h₂
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp h₃
    rw [hf_eq i, hf_eq j, hf_eq l]
    exact hadd had i j l
  · intro r hr a₁ h₁ a₂ h₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h₂
    rw [hf_eq i, hf_eq j]
    exact hrow r hr i j

/-- Concatenate two tuples `a : Fin s → O` and `x : Fin n → O` into `Fin (s + n) → O`
matching `push` indexing (indices `< s` come from `a`, indices `≥ s` come from `x`). -/
def catTuple {s n : ℕ} (a : Fin s → O) (x : Fin n → O) : Fin (s + n) → O :=
  fun i => if h : i.1 < s then a ⟨i.1, h⟩ else x ⟨i.1 - s, by omega⟩

lemma catTuple_eq_push {s n : ℕ} (a : Fin s → O) (x : Fin n → O) (v : ℕ → O)
    (hv : ∀ j : Fin n, v j.1 = x j) (i : Fin (s + n)) :
    (fun idx => if h : idx < s then a ⟨idx, h⟩ else v (idx - s)) i.1 = catTuple a x i := by
  simp only [catTuple]
  split
  · rfl
  · exact hv ⟨i.1 - s, by omega⟩

/-- **Exact `↔` characterization of `R 1 α β` via unbounded `BFDown 1` for any finite `A`.** -/
theorem row1_iff_BFDown1 {R : Rows} {A : ℕ → Prop} {ad : Bool} {N : ℕ}
    (hR : presents A ad R) (hA1 : A 1) (hAN : ∀ r, A r → r ≤ N) {α β : O} :
    R 1 α β ↔ α ≤ β ∧ ∀ X : Finset O, (∀ x ∈ X, x < α) → BFDown R A ad α β 1 X X id := by
  constructor
  · intro h1
    have hαβ : α ≤ β := ((hR.2 1 one_pos hA1 α β).mp h1).1
    refine ⟨hαβ, fun X hX => ⟨FinIso.id R A ad X, fun Y' hXY' hY' => ?_⟩⟩
    by_cases hY'e : Y' = ∅
    · subst hY'e
      have hXe : X = ∅ := Finset.subset_empty.mp hXY'
      subst hXe
      exact ⟨∅, id, Finset.Subset.refl _, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _), FinIso.id R A ad ∅⟩
    · have hY'ne : Y'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hY'e
      let n := X.card
      let s := Y'.card
      have hs_pos : 0 < s := Finset.card_pos.mpr hY'ne
      let eX : Fin n ≃ X := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
      let eY : Fin s ≃ Y' := (Fintype.equivFinOfCardEq (Fintype.card_coe Y')).symm
      let xTup : Fin n → O := fun j => (eX j).1
      let bTup : Fin s → O := fun i => (eY i).1
      let d : AbstractDiag N (s + n) := diagOf R A ad N (catTuple bTup xTup)
      let p : Matrix := .neg (diagMatrix d)
      have hp : p.inScope ([s].sum + n) := by
        simpa [p, Matrix.inScope] using diagMatrix_inScope (by omega : 0 < s + n) d
      let v : ℕ → O := fun idx => if h : idx < n then xTup ⟨idx, h⟩ else 0
      have hv : ∀ i < n, v i < α := fun i hi => by
        simp only [v, hi, dite_true]
        exact hX _ (eX ⟨i, hi⟩).2
      have hsigB : sigma R A ad β p [s] v := by
        refine ⟨bTup, fun i => hY' _ (eY i).2, ?_⟩
        simp only [sigma, p, Matrix.eval, not_not]
        rw [diagMatrix_eval_iff]
        congr 1
        funext i
        exact catTuple_eq_push bTup xTup v (fun j => by simp [v, j.2]) i
      have hsigA : sigma R A ad α p [s] v :=
        (((hR.2 1 one_pos hA1 α β).mp h1).2 [s] (by simp) n p hp v hv).mpr hsigB
      rcases hsigA with ⟨aTup, ha_lt, ha_eval⟩
      simp only [sigma, p, Matrix.eval, not_not] at ha_eval
      rw [diagMatrix_eval_iff] at ha_eval
      have hdiag_eq : diagOf R A ad N (catTuple aTup xTup) = diagOf R A ad N (catTuple bTup xTup) := by
        convert ha_eval using 2
        funext i
        exact (catTuple_eq_push aTup xTup v (fun j => by simp [v, j.2]) i).symm
      obtain ⟨f', hf'_eq, hf'_iso⟩ := finIso_of_diagOf_eq hAN hdiag_eq
      have hImgB : Finset.image (catTuple bTup xTup) Finset.univ = Y' := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          simp only [catTuple]
          split
          · exact (eY _).2
          · exact hXY' (eX _).2
        · intro hz
          refine ⟨⟨(eY.symm ⟨z, hz⟩).1, by omega⟩, ?_⟩
          simp only [catTuple, (eY.symm ⟨z, hz⟩).2, dite_true, bTup]
          exact congrArg Subtype.val (eY.apply_symm_apply ⟨z, hz⟩)
      let X' : Finset O := Finset.image (catTuple aTup xTup) Finset.univ
      refine ⟨X', f', ?_, ?_, ?_, hImgB ▸ hf'_iso⟩
      · intro z hz
        refine Finset.mem_image.mpr ⟨⟨s + (eX.symm ⟨z, hz⟩).1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp only [catTuple, show ¬ (s + (eX.symm ⟨z, hz⟩).1 < s) by omega, dite_false,
          Nat.add_sub_cancel_left, xTup]
        exact congrArg Subtype.val (eX.apply_symm_apply ⟨z, hz⟩)
      · intro z hz
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        simp only [catTuple]
        split
        · exact ha_lt _
        · exact hX _ (eX _).2
      · intro z hz
        have h1 := hf'_eq ⟨s + (eX.symm ⟨z, hz⟩).1, by omega⟩
        simp only [catTuple, show ¬ (s + (eX.symm ⟨z, hz⟩).1 < s) by omega, dite_false,
          Nat.add_sub_cancel_left, xTup] at h1
        have heqz : (eX (eX.symm ⟨z, hz⟩)).1 = z := congrArg Subtype.val (eX.apply_symm_apply ⟨z, hz⟩)
        simpa [heqz] using h1
  · rintro ⟨hαβ, hbf⟩
    exact row_of_BFDown hR one_pos hA1 hαβ hbf

/-- Block-bounded depth-2 back-and-forth property on `(α, β)` for block sizes `(s, t)` over `X`. -/
def BFDown2Bounded (R : Rows) (A : ℕ → Prop) (ad : Bool) (α β : O)
    (s t : ℕ) (X : Finset O) : Prop :=
  ∀ b : Fin s → O, (∀ i, b i < β) →
    ∃ (a : Fin s → O) (f : O → O),
      (∀ i, a i < α) ∧ (∀ x ∈ X, f x = x) ∧ (∀ i, f (a i) = b i) ∧
      FinIso R A ad (X ∪ Finset.image a Finset.univ) (X ∪ Finset.image b Finset.univ) f ∧
      ∀ a' : Fin t → O, (∀ j, a' j < α) →
        ∃ (b' : Fin t → O) (f' : O → O),
          (∀ j, b' j < β) ∧
          (∀ x ∈ X ∪ Finset.image a Finset.univ, f' x = f x) ∧
          (∀ j, f' (a' j) = b' j) ∧
          FinIso R A ad
            (X ∪ Finset.image a Finset.univ ∪ Finset.image a' Finset.univ)
            (X ∪ Finset.image b Finset.univ ∪ Finset.image b' Finset.univ) f'

/-- **Exact `↔` characterization of `R 2 α β` via block-bounded depth-2 back-and-forth
for any finite `A` (`∀ r, A r → r ≤ N`), pure or additive.** -/
theorem row2_iff_BFDown2Bounded {R : Rows} {A : ℕ → Prop} {ad : Bool} {N : ℕ}
    (hR : presents A ad R) (hA1 : A 1) (hA2 : A 2) (hAN : ∀ r, A r → r ≤ N) {α β : O} :
    R 2 α β ↔ α ≤ β ∧ ∀ (s t : ℕ) (X : Finset O), (∀ x ∈ X, x < α) →
      BFDown2Bounded R A ad α β s t X := by
  constructor
  · intro h2
    have hαβ : α ≤ β := ((hR.2 2 (by decide) hA2 α β).mp h2).1
    refine ⟨hαβ, fun s t X hX b hb => ?_⟩
    by_cases hα0 : α = 0
    · subst hα0
      have hβ0 : β = 0 := by
        by_contra hne
        have hβpos : 0 < β := pos_iff_ne_zero.mpr hne
        have hsigB : sigma R A ad β (.neg (.eqn 0 0)) [1] (fun _ => 0) :=
          ⟨fun _ => 0, fun _ => hβpos, by simp [sigma, Matrix.eval]⟩
        have hsigA := (((hR.2 2 (by decide) hA2 0 β).mp h2).2 [1] (by simp) 0 (.neg (.eqn 0 0))
          (by simp [Matrix.inScope]) (fun _ => 0) (fun _ h => absurd h (Nat.not_lt_zero _))).mpr hsigB
        rcases hsigA with ⟨a, ha, _⟩
        exact not_lt_zero (ha 0)
      subst hβ0
      have hX0 : X = ∅ := by
        ext z; simp only [Finset.notMem_empty, iff_false]
        intro hz; exact not_lt_zero (hX z hz)
      have hs0 : s = 0 := by
        by_contra hsne
        exact not_lt_zero (hb ⟨0, Nat.pos_of_ne_zero hsne⟩)
      subst hX0; subst hs0
      refine ⟨Fin.elim0, id, fun i => i.elim0, fun _ h => absurd h (Finset.notMem_empty _),
        fun i => i.elim0, ?_, fun a' ha' => ?_⟩
      · convert FinIso.id R A ad ∅ using 1 <;> ext z <;> simp
      · have ht0 : t = 0 := by
          by_contra htne
          exact not_lt_zero (ha' ⟨0, Nat.pos_of_ne_zero htne⟩)
        subst ht0
        refine ⟨Fin.elim0, id, fun j => j.elim0, fun _ _ => rfl, fun j => j.elim0, ?_⟩
        convert FinIso.id R A ad ∅ using 1 <;> ext z <;> simp
    · have hα_pos : 0 < α := pos_iff_ne_zero.mpr hα0
      by_cases htot : t + s + X.card = 0
      · have hs0 : s = 0 := by omega
        have ht0 : t = 0 := by omega
        have hX0 : X = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hs0; subst ht0; subst hX0
        refine ⟨Fin.elim0, id, fun i => i.elim0, fun _ h => absurd h (Finset.notMem_empty _),
          fun i => i.elim0, ?_, fun a' _ => ⟨Fin.elim0, id, fun j => j.elim0,
            fun _ _ => rfl, fun j => j.elim0, ?_⟩⟩
        · convert FinIso.id R A ad ∅ using 1 <;> ext z <;> simp
        · convert FinIso.id R A ad ∅ using 1 <;> ext z <;> simp
      have hm_pos : 0 < t + (s + X.card) := by omega
      let n := X.card
      let eX : Fin n ≃ X := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
      let xTup : Fin n → O := fun j => (eX j).1
      -- The finite list of all abstract diagrams of size `t + (s + n)` realized over `(b, xTup)` in `β`.
      let realized (d : AbstractDiag N (t + (s + n))) : Prop :=
        ∃ b' : Fin t → O, (∀ j, b' j < β) ∧
          diagOf R A ad N (catTuple b' (catTuple b xTup)) = d
      let allowedList : List Matrix :=
        (Finset.univ.filter (fun d : AbstractDiag N (t + (s + n)) => realized d)).toList.map
          diagMatrix
      let baseMat : Matrix := .neg (.eqn 0 0)
      -- Wait: `p` is the matrix inside `sigma R A ad _ p [s, t] v`:
      -- `sigma _ p [s, t] v ↔ ∃ a < _, ∀ a' < _, p.eval (push t a' (push s a v))`.
      -- Here `sigma b p [s, t] v = ∃ a, ¬ ∃ a', ¬ p.eval ... = ∃ a, ∀ a', p.eval ...`.
      let p : Matrix := matDisjList baseMat allowedList
      have hp : p.inScope ([s, t].sum + n) := by
        have hlen : [s, t].sum + n = t + (s + n) := by simp; omega
        rw [hlen]
        refine matDisjList_inScope (by simp [baseMat, Matrix.inScope]; omega) _ ?_
        intro q hq
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hq
        exact diagMatrix_inScope hm_pos d
      let v : ℕ → O := fun idx => if h : idx < n then xTup ⟨idx, h⟩ else 0
      have hv : ∀ i < n, v i < α := fun i hi => by
        simp only [v, hi, dite_true]
        exact hX _ (eX ⟨i, hi⟩).2
      -- Helper connecting `push t z (push s y v)` to `catTuple z (catTuple y xTup)`
      have hpush_eq : ∀ (z : Fin t → O) (y : Fin s → O) (i : Fin (t + (s + n))),
          (fun idx => if h : idx < t then z ⟨idx, h⟩
            else (fun idx' => if h' : idx' < s then y ⟨idx', h'⟩ else v (idx' - s)) (idx - t)) i.1 =
            catTuple z (catTuple y xTup) i := by
        intro z y i
        simp only [catTuple]
        by_cases h1 : i.1 < t
        · simp [h1]
        · simp only [h1, dite_false]
          by_cases h2 : i.1 - t < s
          · simp [h2]
          · simp only [h2, dite_false, v]
            have h3 : i.1 - t - s < n := by omega
            simp [h3]
      have hsigB : sigma R A ad β p [s, t] v := by
        refine ⟨b, hb, ?_⟩
        rintro ⟨b', hb', hnot⟩
        apply hnot
        rw [sigma, matDisjList_eval]
        right
        let d := diagOf R A ad N (catTuple b' (catTuple b xTup))
        refine ⟨diagMatrix d, List.mem_map.mpr ⟨d, ?_, rfl⟩, ?_⟩
        · rw [Finset.mem_toList, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ⟨b', hb', rfl⟩⟩
        · rw [diagMatrix_eval_iff]
          congr 1
          funext i
          exact hpush_eq b' b i
      have hsigA : sigma R A ad α p [s, t] v :=
        (((hR.2 2 (by decide) hA2 α β).mp h2).2 [s, t] (by simp) n p hp v hv).mpr hsigB
      rcases hsigA with ⟨a, ha_lt, ha_all⟩
      have hstep : ∀ a' : Fin t → O, (∀ j, a' j < α) →
          ∃ b' : Fin t → O, (∀ j, b' j < β) ∧
            diagOf R A ad N (catTuple a' (catTuple a xTup)) =
              diagOf R A ad N (catTuple b' (catTuple b xTup)) := by
        intro a' ha'
        have hev : p.eval R A ad
            (fun idx => if h : idx < t then a' ⟨idx, h⟩
              else (fun idx' => if h' : idx' < s then a ⟨idx', h'⟩ else v (idx' - s)) (idx - t)) := by
          by_contra hno
          exact ha_all ⟨a', ha', hno⟩
        rw [matDisjList_eval] at hev
        rcases hev with hbase | ⟨q, hq, hqe⟩
        · simp [baseMat, Matrix.eval] at hbase
        · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hq
          rw [Finset.mem_toList, Finset.mem_filter] at hd
          obtain ⟨b', hb', hdb'⟩ := hd.2
          rw [diagMatrix_eval_iff] at hqe
          refine ⟨b', hb', ?_⟩
          rw [hdb']
          convert hqe using 2
          funext i
          exact (hpush_eq a' a i).symm
      -- Pick the dummy constant tuple `fun _ => 0` below `α` to extract the base `(X ∪ im a, X ∪ im b)` diagram.
      obtain ⟨b'₀, _, hdiag₀⟩ := hstep (fun _ => 0) (fun _ => hα_pos)
      -- Project `hdiag₀` onto the `(s + n)` suffix `(catTuple a xTup)` vs `(catTuple b xTup)`.
      have hdiag_base : diagOf R A ad N (catTuple a xTup) = diagOf R A ad N (catTuple b xTup) := by
        ext
        · rename_i i j
          have := congrArg (fun d => d.leRel ⟨t + i.1, by omega⟩ ⟨t + j.1, by omega⟩) hdiag₀
          simpa [diagOf, catTuple, show ¬ (t + i.1 < t) by omega, show ¬ (t + j.1 < t) by omega] using this
        · rename_i r i j
          have := congrArg (fun d => d.rowRel r ⟨t + i.1, by omega⟩ ⟨t + j.1, by omega⟩) hdiag₀
          simpa [diagOf, catTuple, show ¬ (t + i.1 < t) by omega, show ¬ (t + j.1 < t) by omega] using this
        · rename_i i j l
          have := congrArg (fun d => d.addRel ⟨t + i.1, by omega⟩ ⟨t + j.1, by omega⟩ ⟨t + l.1, by omega⟩) hdiag₀
          simpa [diagOf, catTuple, show ¬ (t + i.1 < t) by omega, show ¬ (t + j.1 < t) by omega,
            show ¬ (t + l.1 < t) by omega] using this
      obtain ⟨f, hf_eq, hf_iso⟩ := finIso_of_diagOf_eq hAN hdiag_base
      have hImgA : Finset.image (catTuple a xTup) Finset.univ = X ∪ Finset.image a Finset.univ := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨i, rfl⟩
          simp only [catTuple]
          split
          · exact Or.inr ⟨_, rfl⟩
          · exact Or.inl (eX _).2
        · rintro (hz | ⟨i, rfl⟩)
          · refine ⟨⟨s + (eX.symm ⟨z, hz⟩).1, by omega⟩, ?_⟩
            simp only [catTuple, show ¬ (s + (eX.symm ⟨z, hz⟩).1 < s) by omega, dite_false,
              Nat.add_sub_cancel_left, xTup]
            exact congrArg Subtype.val (eX.apply_symm_apply ⟨z, hz⟩)
          · refine ⟨⟨i.1, by omega⟩, ?_⟩
            simp [catTuple, i.2]
      have hImgB : Finset.image (catTuple b xTup) Finset.univ = X ∪ Finset.image b Finset.univ := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨i, rfl⟩
          simp only [catTuple]
          split
          · exact Or.inr ⟨_, rfl⟩
          · exact Or.inl (eX _).2
        · rintro (hz | ⟨i, rfl⟩)
          · refine ⟨⟨s + (eX.symm ⟨z, hz⟩).1, by omega⟩, ?_⟩
            simp only [catTuple, show ¬ (s + (eX.symm ⟨z, hz⟩).1 < s) by omega, dite_false,
              Nat.add_sub_cancel_left, xTup]
            exact congrArg Subtype.val (eX.apply_symm_apply ⟨z, hz⟩)
          · refine ⟨⟨i.1, by omega⟩, ?_⟩
            simp [catTuple, i.2]
      have hf_fixX : ∀ z ∈ X, f z = z := by
        intro z hz
        have h1 := hf_eq ⟨s + (eX.symm ⟨z, hz⟩).1, by omega⟩
        simp only [catTuple, show ¬ (s + (eX.symm ⟨z, hz⟩).1 < s) by omega, dite_false,
          Nat.add_sub_cancel_left, xTup] at h1
        have heqz : (eX (eX.symm ⟨z, hz⟩)).1 = z := congrArg Subtype.val (eX.apply_symm_apply ⟨z, hz⟩)
        simpa [heqz] using h1
      have hf_a : ∀ i : Fin s, f (a i) = b i := by
        intro i
        have h1 := hf_eq ⟨i.1, by omega⟩
        simpa [catTuple, i.2] using h1
      refine ⟨a, f, ha_lt, hf_fixX, hf_a, hImgA ▸ hImgB ▸ hf_iso, fun a' ha' => ?_⟩
      obtain ⟨b', hb', hdiag'⟩ := hstep a' ha'
      obtain ⟨f', hf'_eq, hf'_iso⟩ := finIso_of_diagOf_eq hAN hdiag'
      have hImgA' : Finset.image (catTuple a' (catTuple a xTup)) Finset.univ =
          X ∪ Finset.image a Finset.univ ∪ Finset.image a' Finset.univ := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨i, rfl⟩
          simp only [catTuple]
          by_cases h1 : i.1 < t
          · exact Or.inr ⟨⟨i.1, h1⟩, by simp [h1]⟩
          · simp only [h1, dite_false]
            by_cases h2 : i.1 - t < s
            · exact Or.inl (Or.inr ⟨⟨i.1 - t, h2⟩, by simp [h2]⟩)
            · simp only [h2, dite_false, xTup]
              exact Or.inl (Or.inl (eX _).2)
        · rintro ((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩)
          · refine ⟨⟨t + (s + (eX.symm ⟨z, hz⟩).1), by omega⟩, ?_⟩
            simp only [catTuple, show ¬ (t + (s + (eX.symm ⟨z, hz⟩).1) < t) by omega, dite_false,
              Nat.add_sub_cancel_left, show ¬ (s + (eX.symm ⟨z, hz⟩).1 < s) by omega, xTup]
            exact congrArg Subtype.val (eX.apply_symm_apply ⟨z, hz⟩)
          · refine ⟨⟨t + i.1, by omega⟩, ?_⟩
            simp [catTuple, show ¬ (t + i.1 < t) by omega, i.2]
          · refine ⟨⟨j.1, by omega⟩, ?_⟩
            simp [catTuple, j.2]
      have hImgB' : Finset.image (catTuple b' (catTuple b xTup)) Finset.univ =
          X ∪ Finset.image b Finset.univ ∪ Finset.image b' Finset.univ := by
        ext z
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · rintro ⟨i, rfl⟩
          simp only [catTuple]
          by_cases h1 : i.1 < t
          · exact Or.inr ⟨⟨i.1, h1⟩, by simp [h1]⟩
          · simp only [h1, dite_false]
            by_cases h2 : i.1 - t < s
            · exact Or.inl (Or.inr ⟨⟨i.1 - t, h2⟩, by simp [h2]⟩)
            · simp only [h2, dite_false, xTup]
              exact Or.inl (Or.inl (eX _).2)
        · rintro ((hz | ⟨i, rfl⟩) | ⟨j, rfl⟩)
          · refine ⟨⟨t + (s + (eX.symm ⟨z, hz⟩).1), by omega⟩, ?_⟩
            simp only [catTuple, show ¬ (t + (s + (eX.symm ⟨z, hz⟩).1) < t) by omega, dite_false,
              Nat.add_sub_cancel_left, show ¬ (s + (eX.symm ⟨z, hz⟩).1 < s) by omega, xTup]
            exact congrArg Subtype.val (eX.apply_symm_apply ⟨z, hz⟩)
          · refine ⟨⟨t + i.1, by omega⟩, ?_⟩
            simp [catTuple, show ¬ (t + i.1 < t) by omega, i.2]
          · refine ⟨⟨j.1, by omega⟩, ?_⟩
            simp [catTuple, j.2]
      refine ⟨b', f', hb', ?_, ?_, hImgA' ▸ hImgB' ▸ hf'_iso⟩
      · intro z hz
        rcases Finset.mem_union.mp hz with hz | hz
        · have h1 := hf'_eq ⟨t + (s + (eX.symm ⟨z, hz⟩).1), by omega⟩
          simp only [catTuple, show ¬ (t + (s + (eX.symm ⟨z, hz⟩).1) < t) by omega, dite_false,
            Nat.add_sub_cancel_left, show ¬ (s + (eX.symm ⟨z, hz⟩).1 < s) by omega, xTup] at h1
          have heqz : (eX (eX.symm ⟨z, hz⟩)).1 = z := congrArg Subtype.val (eX.apply_symm_apply ⟨z, hz⟩)
          rw [hf_fixX z hz]
          simpa [heqz] using h1
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
          have h1 := hf'_eq ⟨t + i.1, by omega⟩
          simp only [catTuple, show ¬ (t + i.1 < t) by omega, dite_false,
            Nat.add_sub_cancel_left, i.2, dite_true] at h1
          rw [hf_a i]
          exact h1
      · intro j
        have h1 := hf'_eq ⟨j.1, by omega⟩
        simpa [catTuple, j.2] using h1
  · rintro ⟨hαβ, hbf⟩
    -- First show `R 1 α β` via `row1_iff_BFDown1` using `t = 0`.
    have h1 : R 1 α β := by
      refine (row1_iff_BFDown1 hR hA1 hAN).mpr ⟨hαβ, fun X hX => ⟨FinIso.id R A ad X, fun Y' hXY' hY' => ?_⟩⟩
      let s := Y'.card
      let eY : Fin s ≃ Y' := (Fintype.equivFinOfCardEq (Fintype.card_coe Y')).symm
      obtain ⟨a, f, ha_lt, hf_fixX, hf_a, hf_iso, _⟩ := hbf s 0 X hX (fun i => (eY i).1) (fun i => hY' _ (eY i).2)
      have hImgB : X ∪ Finset.image (fun i : Fin s => (eY i).1) Finset.univ = Y' := by
        ext z
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (hz | ⟨i, rfl⟩)
          · exact hXY' hz
          · exact (eY i).2
        · intro hz
          exact Or.inr ⟨eY.symm ⟨z, hz⟩, congrArg Subtype.val (eY.apply_symm_apply ⟨z, hz⟩)⟩
      refine ⟨X ∪ Finset.image a Finset.univ, f, Finset.subset_union_left, ?_, hf_fixX, hImgB ▸ hf_iso⟩
      intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hX z hz
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact ha_lt i
    have H1 := (hR.2 1 one_pos hA1 α β).mp h1
    refine (hR.2 2 (by decide) hA2 α β).mpr ⟨hαβ, fun blocks hlen n p hp v hv => ?_⟩
    rcases blocks with _ | ⟨s, _ | ⟨t, _ | ⟨_, _⟩⟩⟩
    · exact Iff.rfl
    · exact H1.2 [s] (by simp) n p hp v hv
    · have hp' : p.inScope ([t].sum + (s + n)) := by
        have : [t].sum + (s + n) = [s, t].sum + n := by simp; omega
        rwa [this]
      constructor
      · rintro ⟨a, ha, hnot⟩
        refine ⟨a, fun i => (ha i).trans_le hαβ, fun hsigB => hnot ?_⟩
        exact (H1.2 [t] (by simp) (s + n) p hp' _ fun i hi => by
          by_cases his : i < s
          · simp [his, ha]
          · simp [his]; exact hv (i - s) (by omega)).mpr hsigB
      · rintro ⟨b, hb, hnot⟩
        let X : Finset O := Finset.image (fun i : Fin n => v i) Finset.univ
        have hX : ∀ x ∈ X, x < α := by
          intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hv i.1 i.2
        obtain ⟨a, f, ha_lt, hf_fixX, hf_a, _, hext⟩ := hbf s t X hX b hb
        refine ⟨a, ha_lt, ?_⟩
        rintro ⟨a', ha', hnotA⟩
        obtain ⟨b', f', hb', hf'_fix, hf'_a', hf'_iso⟩ := hext a' ha'
        apply hnot
        refine ⟨b', hb', fun hevB => hnotA ?_⟩
        have hvw : ∀ i < t + (s + n),
            (fun idx => if h : idx < t then a' ⟨idx, h⟩
              else (fun idx' => if h' : idx' < s then a ⟨idx', h'⟩ else v (idx' - s)) (idx - t)) i ∈
              X ∪ Finset.image a Finset.univ ∪ Finset.image a' Finset.univ ∧
            (fun idx => if h : idx < t then b' ⟨idx, h⟩
              else (fun idx' => if h' : idx' < s then b ⟨idx', h'⟩ else v (idx' - s)) (idx - t)) i =
              f' ((fun idx => if h : idx < t then a' ⟨idx, h⟩
                else (fun idx' => if h' : idx' < s then a ⟨idx', h'⟩ else v (idx' - s)) (idx - t)) i) := by
          intro i hi
          by_cases h1 : i < t
          · simp only [h1, dite_true]
            exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem a' (Finset.mem_univ _)),
              (hf'_a' _).symm⟩
          · simp only [h1, dite_false]
            by_cases h2 : i - t < s
            · simp only [h2, dite_true]
              have hmem : a ⟨i - t, h2⟩ ∈ X ∪ Finset.image a Finset.univ :=
                Finset.mem_union_right _ (Finset.mem_image_of_mem a (Finset.mem_univ _))
              exact ⟨Finset.mem_union_left _ hmem, by rw [hf'_fix _ hmem, hf_a]⟩
            · simp only [h2, dite_false]
              have h3 : i - t - s < n := by omega
              have hmemX : v (i - t - s) ∈ X :=
                Finset.mem_image_of_mem (fun j : Fin n => v j) (Finset.mem_univ ⟨i - t - s, h3⟩)
              have hmem : v (i - t - s) ∈ X ∪ Finset.image a Finset.univ :=
                Finset.mem_union_left _ hmemX
              exact ⟨Finset.mem_union_left _ hmem, by rw [hf'_fix _ hmem, hf_fixX _ hmemX]⟩
        have hlen' : t + (s + n) = [s, t].sum + n := by simp; omega
        exact (hf'_iso.eval_iff p (hlen'.symm ▸ hp) hvw).mpr hevB
    · simp at hlen

end FiniteDiagramCompleteness

/-! ### 5. Wilken (2020) Lemma 21.12(1–2): Cofinal Diagram Copies and `<₁`-Reflection -/

section WilkenLemma2112

/-- Variable-index remapping on `OriginalProblems.Patterns.Matrix`. -/
def remapVar (g : ℕ → ℕ) : Matrix → Matrix
  | .eqn i j => .eqn (g i) (g j)
  | .le i j => .le (g i) (g j)
  | .row k i j => .row k (g i) (g j)
  | .add i j l => .add (g i) (g j) (g l)
  | .neg p => .neg (remapVar g p)
  | .conj p q => .conj (remapVar g p) (remapVar g q)

lemma eval_remapVar {R : Rows} {A : ℕ → Prop} {ad : Bool} (g : ℕ → ℕ) :
    ∀ (p : Matrix) (v : ℕ → O),
      (remapVar g p).eval R A ad v ↔ p.eval R A ad (v ∘ g)
  | .eqn _ _, _ => Iff.rfl
  | .le _ _, _ => Iff.rfl
  | .row _ _ _, _ => Iff.rfl
  | .add _ _ _, _ => Iff.rfl
  | .neg p, v => not_congr (eval_remapVar g p v)
  | .conj p q, v => and_congr (eval_remapVar g p v) (eval_remapVar g q v)

lemma inScope_remapVar {g : ℕ → ℕ} {m m' : ℕ} (hg : ∀ i < m, g i < m') :
    ∀ (p : Matrix), p.inScope m → (remapVar g p).inScope m'
  | .eqn _ _, ⟨h1, h2⟩ => ⟨hg _ h1, hg _ h2⟩
  | .le _ _, ⟨h1, h2⟩ => ⟨hg _ h1, hg _ h2⟩
  | .row _ _ _, ⟨h1, h2⟩ => ⟨hg _ h1, hg _ h2⟩
  | .add _ _ _, ⟨h1, h2, h3⟩ => ⟨hg _ h1, hg _ h2, hg _ h3⟩
  | .neg p, hp => inScope_remapVar hg p hp
  | .conj p q, ⟨hp, hq⟩ => ⟨inScope_remapVar hg p hp, inScope_remapVar hg q hq⟩

/-- Strict order formula `v i < v j`. -/
def matLt (i j : ℕ) : Matrix := .conj (.le i j) (.neg (.eqn i j))

lemma matLt_eval {R : Rows} {A : ℕ → Prop} {ad : Bool} (i j : ℕ) (v : ℕ → O) :
    (matLt i j).eval R A ad v ↔ v i < v j := by
  simp [matLt, Matrix.eval, lt_iff_le_and_ne]

lemma matLt_inScope {i j m : ℕ} (hi : i < m) (hj : j < m) : (matLt i j).inScope m :=
  ⟨⟨hi, hj⟩, ⟨hi, hj⟩⟩

/-- Material implication `p → q` encoded as `¬(p ∧ ¬q)`. -/
def matImp (p q : Matrix) : Matrix := .neg (.conj p (.neg q))

lemma matImp_eval {R : Rows} {A : ℕ → Prop} {ad : Bool} (p q : Matrix) (v : ℕ → O) :
    (matImp p q).eval R A ad v ↔ (p.eval R A ad v → q.eval R A ad v) := by
  simp only [matImp, Matrix.eval]
  tauto

lemma matImp_inScope {p q : Matrix} {m : ℕ} (hp : p.inScope m) (hq : q.inScope m) :
    (matImp p q).inScope m :=
  ⟨hp, hq⟩

/-- **Wilken (2020) Lemma 21.12(2).** Under `presents A ad R` with finite `A` (`∀ r, A r → r ≤ N`),
`A 1`, `A 2`, and `R 2 α β` (`α < β`), any finite `Y ⊆ [α, β)` can be copied cofinally below `α`
(above any `ρ < α`) fixing any finite `X ⊆ Iio α` so that the copy preserves both the full `FinIso`
diagram and the boundary `<₁`-relation (`R 1 y' α ↔ R 1 (f y') β` for all `y' ∈ Y'`). -/
theorem wilken_lemma_21_12_part2 {R : Rows} {A : ℕ → Prop} {ad : Bool} {N : ℕ}
    (hR : presents A ad R) (hA1 : A 1) (hA2 : A 2) (hAN : ∀ r, A r → r ≤ N)
    {α β : O} (hαβ : α < β) (h2 : R 2 α β)
    (X Y : Finset O) (hX : ∀ x ∈ X, x < α) (hY : ∀ y ∈ Y, α ≤ y ∧ y < β)
    (ρ : O) (hρ : ρ < α) :
    ∃ (Y' : Finset O) (f : O → O),
      (∀ y ∈ Y', ρ < y ∧ y < α) ∧
      (∀ x ∈ X, f x = x) ∧
      FinIso R A ad (X ∪ Y') (X ∪ Y) f ∧
      ∀ y ∈ Y', (R 1 y α ↔ R 1 (f y) β) := by
  by_cases hYe : Y = ∅
  · subst hYe
    refine ⟨∅, id, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => rfl, ?_,
      fun _ h => absurd h (Finset.notMem_empty _)⟩
    simpa using FinIso.id R A ad X
  · have hYne : Y.Nonempty := Finset.nonempty_iff_ne_empty.mpr hYe
    have hαLim : Order.IsSuccLimit α := strict_row_source_isLimit hR (by decide) hA2 hαβ h2
    have hβLim : Order.IsSuccLimit β := strict_higher_row_target_isLimit hR le_rfl hA2 hαβ h2
    let s := Y.card
    let n := X.card
    have hs_pos : 0 < s := Finset.card_pos.mpr hYne
    let eX : Fin n ≃ X := (Fintype.equivFinOfCardEq (Fintype.card_coe X)).symm
    let eY : Fin s ≃ Y := (Fintype.equivFinOfCardEq (Fintype.card_coe Y)).symm
    let xTup : Fin n → O := fun j => (eX j).1
    let yTup : Fin s → O := fun i => (eY i).1
    let d : AbstractDiag N (s + n) := diagOf R A ad N (catTuple yTup xTup)
    have h0β : 0 < β := (zero_le : (0 : O) ≤ α).trans_lt hαβ
    -- For each `i` with `¬ R 1 (yTup i) β`, witness `u_i < β` with `yTup i ≤ u_i ∧ ¬ R 1 (yTup i) u_i`.
    have hu_ex : ∀ i : Fin s, ∃ u < β, ¬ R 1 (yTup i) β → yTup i ≤ u ∧ ¬ R 1 (yTup i) u := by
      intro i
      by_cases h1i : R 1 (yTup i) β
      · exact ⟨0, h0β, fun h => absurd h1i h⟩
      · by_contra hno
        apply h1i
        refine rowOne_right_at_limit hR hA1 (hY _ (eY i).2).2
          (fun q hq => hβLim.isSuccPrelimit.lt_iff_exists_lt.mp hq) ?_
        intro d' hd' hd'β
        by_contra hnr
        exact hno ⟨d', hd'β, fun _ => ⟨hd', hnr⟩⟩
    let uTup : Fin s → O := fun i => Classical.choose (hu_ex i)
    have hu_lt : ∀ i, uTup i < β := fun i => (Classical.choose_spec (hu_ex i)).1
    have hu_prop : ∀ i, ¬ R 1 (yTup i) β → yTup i ≤ uTup i ∧ ¬ R 1 (yTup i) (uTup i) :=
      fun i => (Classical.choose_spec (hu_ex i)).2
    -- Layout in `push 1 (fun _ => t) (push (s + s) wu v')`:
    -- 0 : t
    -- 1 .. s : w_0 .. w_{s-1}
    -- s+1 .. 2s : u_0 .. u_{s-1}
    -- 2s+1 : ρ
    -- 2s+2 .. 2s+n+1 : x_0 .. x_{n-1}
    let remapY : ℕ → ℕ := fun idx => if idx < s then idx + 1 else (idx - s) + (2 * s + 2)
    let gtRho : Matrix :=
      matConjList (.eqn 0 0) ((List.finRange s).map fun i => matLt (2 * s + 1) (i.1 + 1))
    let r1Clauses : Matrix :=
      matConjList (.eqn 0 0) ((List.finRange s).map fun i =>
        if R 1 (yTup i) β then matImp (.le (i.1 + 1) 0) (.row 1 (i.1 + 1) 0)
        else .conj (.le (i.1 + 1) (s + i.1 + 1)) (.neg (.row 1 (i.1 + 1) (s + i.1 + 1))))
    let p : Matrix := .conj gtRho (.conj (remapVar remapY (diagMatrix d)) r1Clauses)
    have hp_scope : p.inScope ([s + s, 1].sum + (1 + n)) := by
      have htot : [s + s, 1].sum + (1 + n) = 2 * s + n + 2 := by simp; omega
      rw [htot]
      refine ⟨?_, ?_, ?_⟩
      · refine matConjList_inScope (by simp [Matrix.inScope]) _ ?_
        intro q hq
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
        exact matLt_inScope (by omega) (by omega)
      · refine inScope_remapVar (m := s + n) ?_ _ (diagMatrix_inScope (by omega) d)
        intro idx hidx
        simp only [remapY]
        split <;> omega
      · refine matConjList_inScope (by simp [Matrix.inScope]) _ ?_
        intro q hq
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
        split
        · exact matImp_inScope ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        · exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    let v' : ℕ → O := fun idx =>
      if idx = 0 then ρ else if h : idx - 1 < n then xTup ⟨idx - 1, h⟩ else 0
    have hv' : ∀ i < 1 + n, v' i < α := fun i hi => by
      by_cases h0 : i = 0
      · simp [v', h0, hρ]
      · simp only [v', h0, ↓reduceIte, show i - 1 < n by omega, dite_true]
        exact hX _ (eX ⟨i - 1, by omega⟩).2
    let env (t : O) (wu : Fin (s + s) → O) : ℕ → O :=
      fun idx => if h : idx < 1 then t
        else (fun idx' => if h' : idx' < s + s then wu ⟨idx', h'⟩ else v' (idx' - (s + s))) (idx - 1)
    have hpeval : ∀ (t : O) (wu : Fin (s + s) → O),
        p.eval R A ad (env t wu) ↔
          (∀ i : Fin s, ρ < wu ⟨i.1, by omega⟩) ∧
          diagOf R A ad N (catTuple (fun i : Fin s => wu ⟨i.1, by omega⟩) xTup) = d ∧
          (∀ i : Fin s,
            if R 1 (yTup i) β then
              (wu ⟨i.1, by omega⟩ ≤ t → A 1 ∧ R 1 (wu ⟨i.1, by omega⟩) t)
            else
              (wu ⟨i.1, by omega⟩ ≤ wu ⟨s + i.1, by omega⟩ ∧
                ¬ (A 1 ∧ R 1 (wu ⟨i.1, by omega⟩) (wu ⟨s + i.1, by omega⟩)))) := by
      intro t wu
      simp only [p, Matrix.eval]
      refine and_congr ?_ (and_congr ?_ ?_)
      · rw [matConjList_eval]
        simp only [Matrix.eval, true_and, List.mem_map, List.mem_finRange, true_and]
        constructor
        · intro hall i
          have h := hall _ ⟨i, rfl⟩
          rw [matLt_eval] at h
          have h2s : env t wu (2 * s + 1) = ρ := by
            simp [env, show ¬ (2 * s < s + s) by omega, show 2 * s - (s + s) = 0 by omega, v']
          have hi1 : env t wu (i.1 + 1) = wu ⟨i.1, by omega⟩ := by
            simp [env, show i.1 < s + s by omega]
          rwa [h2s, hi1] at h
        · rintro hall _ ⟨i, rfl⟩
          rw [matLt_eval]
          have h2s : env t wu (2 * s + 1) = ρ := by
            simp [env, show ¬ (2 * s < s + s) by omega, show 2 * s - (s + s) = 0 by omega, v']
          have hi1 : env t wu (i.1 + 1) = wu ⟨i.1, by omega⟩ := by
            simp [env, show i.1 < s + s by omega]
          rw [h2s, hi1]
          exact hall i
      · rw [eval_remapVar, diagMatrix_eval_iff]
        refine Iff.of_eq (congrArg (fun f => diagOf R A ad N f = d) (funext fun i => ?_))
        simp only [Function.comp_apply, remapY, catTuple]
        by_cases h1 : i.1 < s
        · simp [h1, env, show i.1 < s + s by omega]
        · have hsub1 : i.1 - s + (2 * s + 2) - 1 = i.1 - s + (2 * s + 1) := by omega
          have hsub2 : i.1 - s + (2 * s + 1) - (s + s) = (i.1 - s) + 1 := by omega
          simp only [h1, ↓reduceIte, env, show ¬ (i.1 - s + (2 * s + 2) < 1) by omega, dite_false,
            hsub1, show ¬ (i.1 - s + (2 * s + 1) < s + s) by omega, hsub2, v',
            Nat.add_one_ne_zero, Nat.add_sub_cancel, show i.1 - s < n by omega, dite_true]
      · rw [matConjList_eval]
        simp only [Matrix.eval, true_and, List.mem_map, List.mem_finRange, true_and]
        have h0 : env t wu 0 = t := by simp [env]
        have hi1 : ∀ i : Fin s, env t wu (i.1 + 1) = wu ⟨i.1, by omega⟩ := fun i => by
          simp [env, show i.1 < s + s by omega]
        have hsi1 : ∀ i : Fin s, env t wu (s + i.1 + 1) = wu ⟨s + i.1, by omega⟩ := fun i => by
          simp [env, show s + i.1 < s + s by omega]
        constructor
        · intro hall i
          have h := hall _ ⟨i, rfl⟩
          split_ifs at h ⊢ with h1i
          · rw [matImp_eval] at h
            simpa [Matrix.eval, hi1 i, h0] using h
          · simpa [Matrix.eval, hi1 i, hsi1 i] using h
        · rintro hall _ ⟨i, rfl⟩
          have h := hall i
          split_ifs at h ⊢ with h1i
          · rw [matImp_eval]
            simpa [Matrix.eval, hi1 i, h0] using h
          · simpa [Matrix.eval, hi1 i, hsi1 i] using h
    have hsigB : sigma R A ad β p [s + s, 1] v' := by
      refine ⟨catTuple yTup uTup, fun idx => by
        simp only [catTuple]
        split
        · exact (hY _ (eY _).2).2
        · exact hu_lt _, ?_⟩
      rintro ⟨t, ht, hnot⟩
      apply hnot
      rw [sigma]
      have henv : (fun idx => if h : idx < 1 then t ⟨idx, h⟩
          else (fun idx' => if h' : idx' < s + s then catTuple yTup uTup ⟨idx', h'⟩
            else v' (idx' - (s + s))) (idx - 1)) = env (t 0) (catTuple yTup uTup) := by
        funext idx
        simp only [env]
        by_cases h1 : idx < 1
        · have : idx = 0 := by omega
          subst this; rfl
        · simp [h1]
      rw [henv, hpeval]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        simp only [catTuple, i.2, dite_true]
        exact hρ.trans_le (hY _ (eY i).2).1
      · congr 1
        funext idx
        simp only [catTuple]
        split <;> simp [*]
      · intro i
        simp only [catTuple, i.2, dite_true, show ¬ (s + i.1 < s) by omega, dite_false,
          Nat.add_sub_cancel_left]
        split_ifs with h1i
        · intro hle
          exact ⟨hA1, rowOne_between hR hA1 hle (ht 0).le h1i⟩
        · exact ⟨(hu_prop i h1i).1, fun ⟨_, hr⟩ => (hu_prop i h1i).2 hr⟩
    have hsigA : sigma R A ad α p [s + s, 1] v' :=
      (((hR.2 2 (by decide) hA2 α β).mp h2).2 [s + s, 1] (by simp) (1 + n) p hp_scope v' hv').mpr hsigB
    rcases hsigA with ⟨wu, hwu_lt, hwu_all⟩
    let w : Fin s → O := fun i => wu ⟨i.1, by omega⟩
    have hallA : ∀ t < α, p.eval R A ad (env t wu) := by
      intro t ht
      by_contra hno
      apply hwu_all
      refine ⟨fun _ => t, fun _ => ht, ?_⟩
      rw [sigma]
      have henv : (fun idx => if h : idx < 1 then t
          else (fun idx' => if h' : idx' < s + s then wu ⟨idx', h'⟩
            else v' (idx' - (s + s))) (idx - 1)) = env t wu := rfl
      exact hno
    have h0α : 0 < α := (zero_le : (0 : O) ≤ ρ).trans_lt hρ
    have hbase := (hpeval 0 wu).mp (hallA 0 h0α)
    have hdiag : diagOf R A ad N (catTuple w xTup) = d := hbase.2.1
    obtain ⟨f, hf_eq, hf_iso⟩ := finIso_of_diagOf_eq hAN hdiag
    have hImg1 : Finset.image (catTuple w xTup) Finset.univ = X ∪ Finset.image w Finset.univ := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨i, rfl⟩
        simp only [catTuple]
        split
        · exact Or.inr ⟨_, rfl⟩
        · exact Or.inl (eX _).2
      · rintro (hz | ⟨i, rfl⟩)
        · refine ⟨⟨s + (eX.symm ⟨z, hz⟩).1, by omega⟩, ?_⟩
          simp only [catTuple, show ¬ (s + (eX.symm ⟨z, hz⟩).1 < s) by omega, dite_false,
            Nat.add_sub_cancel_left, xTup]
          exact congrArg Subtype.val (eX.apply_symm_apply ⟨z, hz⟩)
        · refine ⟨⟨i.1, by omega⟩, by simp [catTuple, i.2]⟩
    have hImg2 : Finset.image (catTuple yTup xTup) Finset.univ = X ∪ Y := by
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · rintro ⟨i, rfl⟩
        simp only [catTuple]
        split
        · exact Or.inr (eY _).2
        · exact Or.inl (eX _).2
      · rintro (hz | hz)
        · refine ⟨⟨s + (eX.symm ⟨z, hz⟩).1, by omega⟩, ?_⟩
          simp only [catTuple, show ¬ (s + (eX.symm ⟨z, hz⟩).1 < s) by omega, dite_false,
            Nat.add_sub_cancel_left, xTup]
          exact congrArg Subtype.val (eX.apply_symm_apply ⟨z, hz⟩)
        · refine ⟨⟨(eY.symm ⟨z, hz⟩).1, by omega⟩, ?_⟩
          simp only [catTuple, (eY.symm ⟨z, hz⟩).2, dite_true, yTup]
          exact congrArg Subtype.val (eY.apply_symm_apply ⟨z, hz⟩)
    refine ⟨Finset.image w Finset.univ, f, ?_, ?_, hImg1 ▸ hImg2 ▸ hf_iso, ?_⟩
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨hbase.1 i, hwu_lt ⟨i.1, by omega⟩⟩
    · intro x hx
      have h := hf_eq ⟨s + (eX.symm ⟨x, hx⟩).1, by omega⟩
      simp only [catTuple, show ¬ (s + (eX.symm ⟨x, hx⟩).1 < s) by omega, dite_false,
        Nat.add_sub_cancel_left, xTup] at h
      have heqx : (eX (eX.symm ⟨x, hx⟩)).1 = x := congrArg Subtype.val (eX.apply_symm_apply ⟨x, hx⟩)
      simpa [heqx] using h
    · intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      have hfw : f (w i) = yTup i := by
        have h := hf_eq ⟨i.1, by omega⟩
        simpa [catTuple, i.2] using h
      rw [hfw]
      by_cases h1i : R 1 (yTup i) β
      · refine iff_of_true ?_ h1i
        refine rowOne_right_at_limit hR hA1 (hwu_lt ⟨i.1, by omega⟩)
          (fun q hq => hαLim.isSuccPrelimit.lt_iff_exists_lt.mp hq) ?_
        intro d' hd' hd'α
        have hstep := ((hpeval d' wu).mp (hallA d' hd'α)).2.2 i
        simp only [h1i, ↓reduceIte] at hstep
        exact (hstep hd').2
      · refine iff_of_false ?_ h1i
        intro hr1
        have hstep := hbase.2.2 i
        simp only [h1i, ↓reduceIte] at hstep
        exact hstep.2 ⟨hA1, rowOne_between hR hA1 hstep.1 (hwu_lt ⟨s + i.1, by omega⟩).le hr1⟩

end WilkenLemma2112

end LogicUnity.CrossRepo.RnSigmaBackAndForth
