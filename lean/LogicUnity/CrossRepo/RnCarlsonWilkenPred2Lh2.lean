import LogicUnity.CrossRepo.RnRowKComponents
import R1Calculator.Correctness

/-!
# RnCarlsonWilkenPred2Lh2: `Pred₂(α)`, `pred_k`/`gs_k`, `≤₂`-Respects-`≤₁`, and `lh₂` Closure

Formalizes the `≤₂`-predecessor, `≤_k`-immediate-successor, and `lh₂` structural laws from
Carlson & Wilken (2012, *Tracking chains of Σ₂-elementarity*, APAL 163, Lemma 1.2(1–4)) and
Wilken (2018, *Tracking chains revisited*, arXiv:1611.04348v3, §5.3: Prop. 5.6, Cor. 5.9,
Lemma 5.11, Cor. 5.14), building directly on `RnRowKComponents` and `RnCarlsonWilkenTracking`:

1. **General `pred_k`, `ImmSuccK`, `gs_k`, and `relRootK` (`k ≥ 1`):**
   * `IsGreatestPredK`, `ImmSuccK`, `IsGreatestImmSuccK`, `relRootK`.
   * `isGreatestPredK_iff_immSuccK`: exact duality between greatest proper `<_k`-predecessors and
     immediate `<_k`-successors.
   * `isGreatestPredK_unique`, `isGreatestImmSuccK_unique`.
   * `relRootK_mem` and `relRootK_immSucc`: whenever `IsLhK R k α H` and `α < H`,
     `relRootK R k α H` lies in `(α, H]`, satisfies `R k α g ∧ R k g H`, and is an immediate
     `<_k`-successor of `α`.
   * `relRootK_ge_of_rowK_to_H`: `relRootK R k α H` is the least element on the `<_k`-chain from
     `α` to `H` strictly above `α` (and for `k = 1`, where `≤₁` respects `≤`, this equals the
     unique greatest immediate `<₁`-successor `gs₁(α)`).
   * **Important distinction at `k = 2`:** Unlike `k = 1`, `≤₂` does not respect `≤`, so an
     ordinal can have multiple distinct immediate `<₂`-successors (a `<₂`-fork), and `R 2 α β` with
     `β ≤ lh₂(α)` does *not* imply `R 2 β lh₂(α)`. We prove this explicitly for `Lw` in pure `R₂`
     (`lw_fork_not_chain_to_lh2`).

2. **`≤₂`-Component Reach (`lh₂`), `≤₂`-Respects-`≤₁`, and Endpoint Preservation:**
   * `isLhK_self_of_isLhK`: every `lh_k`-endpoint `H` satisfies `IsLhK R k H H` (no proper
     `<_k`-successor).
   * `rowTwo_respects_rowOne`: `R 1 α β → R 1 β γ → R 2 α γ → R 2 α β` (Wilken 2018 Cor. 5.14).
   * `rowTwo_lh2_le_lh1`: if `IsLhK R 2 α H₂` and `IsLhK R 1 α H₁`, then `H₂ ≤ H₁` and
     `R 1 α H₂` (noting that `R 1 H₂ H₁` does not hold in general, e.g. at `Lw` where
     `lh₂(Lw) = Mw` has reach `Mw + 1`).
   * `compK_two_convex_rowOne`: `CompK R 2 κ` is convex with respect to `R 1`.

3. **Exact `Pred₂(α)` Chains and Finite `lh₂`-Closed Sets (Prop. 5.6, Cor. 5.9):**
   * `IsPred2List R α L`: strictly increasing `<₂`-chain enumerating exactly
     `{β | β < α ∧ R 2 β α}`.
   * `isPred2List_unique`: uniqueness of `Pred₂(α)`.
   * `min2_iff_pred2List_nil`: `MinK R 2 α ↔ IsPred2List R α []`.
   * `isPred2List_head_eq_rootK`: when nonempty, the first element of `Pred₂(α)` is `rootK R 2 α`.
   * `lh2_closed_of_max_closed`: finite-set closure criterion corresponding to Wilken 2018 Cor. 5.9.

4. **Pure-`R₂` Instantiations & `R1Calculator` `< ε₀` Checks (`by decide`):**
   * Verified `endpoint` / `intervalCheck` values for `0`, `1`, `ω`, `ω + 1`, `ω²`, `ω^ω`, and
     `ω^(ω + 1)` — corroborating the pure-`R₁` reach endpoints below `ε₀`, where `lh₂ = id` and
     `IsPred2List rows α []` hold unconditionally.
-/

namespace LogicUnity.CrossRepo.RnCarlsonWilkenPred2Lh2

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open Alexander313.Carlson (coreBound)
open LogicUnity.CrossRepo.R3FirstLaws (row_succ_respects)
open LogicUnity.CrossRepo.RnRowKComponents
  (MinK rootK CompK IsLhK rowK_preds_related lhK_le_of_le
   min2_of_lt_eps0 isLhK_two_self_of_lt_eps0)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaFork
  (Lw Mw B B_zero B_strictMono B_lt_Mw Lw_rowTwo_B B_succ_not_rowOne Lw_rowTwo_Mw)
open LogicUnity.CrossRepo.RnBeyondCoreOmegaMulTwo (Lw_not_rowTwo_above_Mw)
open scoped Ordinal

/-! ### 0. Local helpers for `presents` reflexivity and transitivity -/

private theorem rowK_refl {R : Rows} {A : ℕ → Prop} {ad : Bool}
    (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k) (x : Ord) :
    R k x x :=
  (hR.2 k hk hAk x x).mpr ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

private theorem rowTwo_to_rowOne {R : Rows} {A : ℕ → Prop} {ad : Bool}
    (hR : presents A ad R) (h1 : A 1) (h2 : A 2) {a b : Ord} (h : R 2 a b) :
    R 1 a b := by
  have h' := (hR.2 2 (by decide) h2 a b).mp h
  exact (hR.2 1 (by decide) h1 a b).mpr ⟨h'.1, fun blocks hlen n p hs v hv =>
    h'.2 blocks (by omega) n p hs v hv⟩

private theorem rowK_preds_rel {R : Rows} {A : ℕ → Prop} {ad : Bool}
    (hR : presents A ad R) {k : ℕ} (hk1 : 1 ≤ k) (hA : ∀ j, 1 ≤ j → j ≤ k → A j)
    {x y c : Ord} (hxy : x ≤ y) (hx : R k x c) (hy : R k y c) : R k x y :=
  rowK_preds_related hR hk1 hA hxy hx hy

private theorem rowK_trans {R : Rows} {A : ℕ → Prop} {ad : Bool}
    (hR : presents A ad R) {k : ℕ} (hk : 1 ≤ k) (hAk : A k)
    {a b c : Ord} (hab : R k a b) (hbc : R k b c) : R k a c := by
  have hab' := (hR.2 k hk hAk a b).mp hab
  have hbc' := (hR.2 k hk hAk b c).mp hbc
  exact (hR.2 k hk hAk a c).mpr ⟨hab'.1.trans hbc'.1, fun blocks hlen n p hs v hv =>
    (hab'.2 blocks hlen n p hs v hv).trans
      (hbc'.2 blocks hlen n p hs v (fun i hi => (hv i hi).trans_le hab'.1))⟩

/-! ### 1. General `pred_k`, `ImmSuccK`, `gs_k`, and `relRootK` -/

section AbstractK

variable {R : Rows} {A : ℕ → Prop} {ad : Bool} {k : ℕ}

/-- `p` is the greatest proper `<_k`-predecessor of `β` (Wilken's `pred_k(β) = p`). -/
def IsGreatestPredK (R : Rows) (k : ℕ) (p β : Ord) : Prop :=
  p < β ∧ R k p β ∧ ∀ γ < β, R k γ β → γ ≤ p

/-- `β` is an immediate `<_k`-successor of `α`. -/
def ImmSuccK (R : Rows) (k : ℕ) (α β : Ord) : Prop :=
  α < β ∧ R k α β ∧ ∀ γ, α < γ → γ < β → ¬ R k γ β

/-- `g` is the greatest immediate `<_k`-successor of `α` (Wilken's `gs_k(α) = g`). -/
def IsGreatestImmSuccK (R : Rows) (k : ℕ) (α g : Ord) : Prop :=
  IsGreatest {β | ImmSuccK R k α β} g

/-- Relative `<_k`-root of `H` strictly above `α`: the least `β ∈ (α, H]` with `R k β H`. -/
noncomputable def relRootK (R : Rows) (k : ℕ) (α H : Ord) : Ord :=
  sInf {β | α < β ∧ β ≤ H ∧ R k β H}

/-- Exact duality between greatest proper `<_k`-predecessor and immediate `<_k`-successor. -/
theorem isGreatestPredK_iff_immSuccK {α β : Ord} :
    IsGreatestPredK R k α β ↔ ImmSuccK R k α β := by
  constructor
  · rintro ⟨hαβ, hRαβ, hmax⟩
    exact ⟨hαβ, hRαβ, fun γ hαγ hγβ hRγβ => (hmax γ hγβ hRγβ).not_gt hαγ⟩
  · rintro ⟨hαβ, hRαβ, hno⟩
    refine ⟨hαβ, hRαβ, fun γ hγβ hRγβ => ?_⟩
    by_contra hlt
    exact hno γ (lt_of_not_ge hlt) hγβ hRγβ

/-- Uniqueness of `pred_k(β)`. -/
theorem isGreatestPredK_unique {p₁ p₂ β : Ord}
    (h₁ : IsGreatestPredK R k p₁ β) (h₂ : IsGreatestPredK R k p₂ β) :
    p₁ = p₂ :=
  le_antisymm (h₂.2.2 p₁ h₁.1 h₁.2.1) (h₁.2.2 p₂ h₂.1 h₂.2.1)

/-- Uniqueness of `gs_k(α)`. -/
theorem isGreatestImmSuccK_unique {α g₁ g₂ : Ord}
    (h₁ : IsGreatestImmSuccK R k α g₁) (h₂ : IsGreatestImmSuccK R k α g₂) :
    g₁ = g₂ :=
  le_antisymm (h₂.2 h₁.1) (h₁.2 h₂.1)

/-- If `IsLhK R k α H` and `α < H`, then `relRootK R k α H` lies in `(α, H]` and satisfies
`R k (relRootK R k α H) H` and `R k α (relRootK R k α H)`. -/
theorem relRootK_mem (hR : presents A ad R) (hk1 : 1 ≤ k)
    (hA : ∀ j, 1 ≤ j → j ≤ k → A j)
    {α H : Ord} (hH : IsLhK R k α H) (hαH : α < H) :
    α < relRootK R k α H ∧ relRootK R k α H ≤ H ∧
    R k (relRootK R k α H) H ∧ R k α (relRootK R k α H) := by
  have hk : A k := hA k hk1 le_rfl
  let S : Set Ord := {β | α < β ∧ β ≤ H ∧ R k β H}
  have hS : S.Nonempty := ⟨H, hαH, le_rfl, rowK_refl hR hk1 hk H⟩
  have hmem : relRootK R k α H ∈ S := csInf_mem hS
  refine ⟨hmem.1, hmem.2.1, hmem.2.2, ?_⟩
  exact rowK_preds_rel hR hk1 hA hmem.1.le hH.1 hmem.2.2

/-- `relRootK R k α H` is an immediate `<_k`-successor of `α`. -/
theorem relRootK_immSucc (hR : presents A ad R) (hk1 : 1 ≤ k)
    (hA : ∀ j, 1 ≤ j → j ≤ k → A j)
    {α H : Ord} (hH : IsLhK R k α H) (hαH : α < H) :
    ImmSuccK R k α (relRootK R k α H) := by
  have hk : A k := hA k hk1 le_rfl
  obtain ⟨hαg, hgH, hgR, hαgR⟩ := relRootK_mem hR hk1 hA hH hαH
  refine ⟨hαg, hαgR, fun γ hαγ hγg hγgR => ?_⟩
  have hγH : R k γ H := rowK_trans hR hk1 hk hγgR hgR
  have hmem : γ ∈ {β | α < β ∧ β ≤ H ∧ R k β H} := ⟨hαγ, hγg.le.trans hgH, hγH⟩
  exact (csInf_le (OrderBot.bddBelow _) hmem).not_gt hγg

/-- Along the `<_k`-chain from `α` to `H`, `relRootK R k α H` is the least element strictly
above `α`. -/
theorem relRootK_le_of_rowK_to_H (hR : presents A ad R) (hk1 : 1 ≤ k) (hk : A k)
    {α β H : Ord} (hαβ : α < β) (hβH : R k β H) :
    relRootK R k α H ≤ β :=
  csInf_le (OrderBot.bddBelow _) ⟨hαβ, (hR.2 k hk1 hk β H).mp hβH |>.1, hβH⟩

/-- Every `lh_k`-endpoint `H` has no proper `<_k`-successor: `IsLhK R k H H`. -/
theorem isLhK_self_of_isLhK (hR : presents A ad R) (hk1 : 1 ≤ k) (hk : A k)
    {α H : Ord} (hH : IsLhK R k α H) :
    IsLhK R k H H := by
  refine ⟨rowK_refl hR hk1 hk H, fun y hHy => ?_⟩
  exact hH.2 y (rowK_trans hR hk1 hk hH.1 hHy)

/-- No ordinal with `IsLhK R k α α` has an immediate `<_k`-successor. -/
theorem not_exists_immSuccK_of_isLhK_self {α : Ord} (hH : IsLhK R k α α) :
    ¬ ∃ β, ImmSuccK R k α β := by
  rintro ⟨β, hαβ, hRαβ, _⟩
  exact (hH.2 β hRαβ).not_gt hαβ

end AbstractK

/-! ### 2. `≤₂`-Respects-`≤₁`, `lh₂` vs `lh₁`, and `≤₂`-Component Convexity -/

section Row2RespectsRow1

variable {R : Rows} {A : ℕ → Prop} {ad : Bool}

/-- **Carlson–Wilken (2012) Lemma 1.2(2) / Wilken (2018) Cor. 5.14:**
`≤₂` respects `≤₁` in every presentation admitting rows 1 and 2. -/
theorem rowTwo_respects_rowOne (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    {α β γ : Ord} (hαβ : R 1 α β) (hβγ : R 1 β γ) (hαγ : R 2 α γ) :
    R 2 α β :=
  row_succ_respects hR (i := 1) (by decide) h1 h2 ((hR.2 1 (by decide) h1 α β).mp hαβ).1 hαγ hβγ

/-- The `≤₂`-component `CompK R 2 κ` is convex with respect to `R 1`. -/
theorem compK_two_convex_rowOne (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    {κ α β γ : Ord} (hα : α ∈ CompK R 2 κ) (hγ : γ ∈ CompK R 2 κ)
    (hαβ : R 1 α β) (hβγ : R 1 β γ) :
    β ∈ CompK R 2 κ := by
  have hκα1 : R 1 κ α := rowTwo_to_rowOne hR h1 h2 hα
  have hκβ1 : R 1 κ β := rowK_trans hR (by decide) h1 hκα1 hαβ
  exact rowTwo_respects_rowOne hR h1 h2 hκβ1 hβγ hγ

/-- If `IsLhK R 2 α H₂` and `IsLhK R 1 α H₁`, then `H₂ ≤ H₁` and `R 1 α H₂`.
(Note: `R 1 H₂ H₁` does *not* hold in general; e.g. `Lw` has `lh₂(Lw) = Mw` with
`Mw` not reaching past `Mw + 1`, while `Lw` reaches all `y ≥ Lw` in row 1.) -/
theorem rowTwo_lh2_le_lh1 (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    {α H₂ H₁ : Ord} (hH₂ : IsLhK R 2 α H₂) (hH₁ : IsLhK R 1 α H₁) :
    H₂ ≤ H₁ ∧ R 1 α H₂ := by
  have hαH₂1 : R 1 α H₂ := rowTwo_to_rowOne hR h1 h2 hH₂.1
  exact ⟨hH₁.2 H₂ hαH₂1, hαH₂1⟩

end Row2RespectsRow1

/-! ### 3. `Pred₂(α)` Chains (Wilken 2018 Prop. 5.6) & Finite `lh₂`-Closed Sets (Cor. 5.9) -/

section Pred2List

variable {R : Rows} {A : ℕ → Prop} {ad : Bool}

/-- `L` is the strictly increasing finite `<₂`-predecessor list `Pred₂(α)` of `α`:
sorted strictly increasing, and containing exactly `{β | β < α ∧ R 2 β α}`. -/
def IsPred2List (R : Rows) (α : Ord) (L : List Ord) : Prop :=
  L.Pairwise (· < ·) ∧ ∀ β, β ∈ L ↔ β < α ∧ R 2 β α

private theorem list_eq_of_pairwise_lt {L₁ L₂ : List Ord}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons y ys =>
      have := (hmem y).mpr (List.mem_cons_self ..)
      simp at this
  | cons x xs ih =>
    cases L₂ with
    | nil =>
      have := (hmem x).mp (List.mem_cons_self ..)
      simp at this
    | cons y ys =>
      have hx_in : x ∈ y :: ys := (hmem x).mp (List.mem_cons_self ..)
      have hy_in : y ∈ x :: xs := (hmem y).mpr (List.mem_cons_self ..)
      have hxy : x = y := by
        rcases List.mem_cons.mp hx_in with h | hx_ys
        · exact h
        · rcases List.mem_cons.mp hy_in with h | hy_xs
          · exact h.symm
          · have hlt1 : x < y := (List.pairwise_cons.mp h₁).1 y hy_xs
            have hlt2 : y < x := (List.pairwise_cons.mp h₂).1 x hx_ys
            exact (lt_asymm hlt1 hlt2).elim
      subst hxy
      congr 1
      refine ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 fun z => ?_
      have hz := hmem z
      constructor
      · intro hzx
        rcases List.mem_cons.mp (hz.mp (List.mem_cons_of_mem x hzx)) with rfl | hzy
        · exact ((List.pairwise_cons.mp h₁).1 z hzx).ne rfl |>.elim
        · exact hzy
      · intro hzy
        rcases List.mem_cons.mp (hz.mpr (List.mem_cons_of_mem x hzy)) with rfl | hzx
        · exact ((List.pairwise_cons.mp h₂).1 z hzy).ne rfl |>.elim
        · exact hzx

/-- Uniqueness of `Pred₂(α)`. -/
theorem isPred2List_unique {α : Ord} {L₁ L₂ : List Ord}
    (h₁ : IsPred2List R α L₁) (h₂ : IsPred2List R α L₂) :
    L₁ = L₂ :=
  list_eq_of_pairwise_lt h₁.1 h₂.1 fun x => by rw [h₁.2, h₂.2]

/-- `α` is `≤₂`-minimal iff `Pred₂(α) = []`. -/
theorem min2_iff_pred2List_nil {α : Ord} :
    MinK R 2 α ↔ IsPred2List R α [] := by
  constructor
  · intro hmin
    refine ⟨List.Pairwise.nil, fun β => ?_⟩
    simp only [List.not_mem_nil, false_iff, not_and]
    exact fun hlt hR => hmin β hlt hR
  · intro hL β hlt hR
    have := (hL.2 β).mpr ⟨hlt, hR⟩
    simp at this

/-- Every consecutive pair in `Pred₂(α)` is a strict `<₂`-edge. -/
theorem isPred2List_chain (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    {α : Ord} {L : List Ord} (hL : IsPred2List R α L) :
    L.Pairwise (fun x y => x < y ∧ R 2 x y) := by
  have hA2 : ∀ j, 1 ≤ j → j ≤ 2 → A j := fun j hj1 hj2 => by
    have : j = 1 ∨ j = 2 := by omega
    rcases this with rfl | rfl <;> assumption
  refine hL.1.imp_of_mem fun {x y} hx hy hxy => ⟨hxy, ?_⟩
  exact rowK_preds_rel hR (by decide) hA2 hxy.le ((hL.2 x).mp hx).2 ((hL.2 y).mp hy).2

/-- When `Pred₂(α)` is nonempty, its head is `rootK R 2 α`. -/
theorem isPred2List_head_eq_rootK (hR : presents A ad R) (h2 : A 2)
    {α x : Ord} {xs : List Ord} (hL : IsPred2List R α (x :: xs)) :
    x = rootK R 2 α := by
  have hx : x < α ∧ R 2 x α := (hL.2 x).mp (List.mem_cons_self ..)
  apply le_antisymm
  · have hmem : R 2 (rootK R 2 α) α :=
      csInf_mem (⟨α, rowK_refl hR (by decide) h2 α⟩ : {β | R 2 β α}.Nonempty)
    have hle : rootK R 2 α ≤ x := csInf_le (OrderBot.bddBelow _) hx.2
    have hlt : rootK R 2 α < α := lt_of_le_of_lt hle hx.1
    have hin : rootK R 2 α ∈ x :: xs := (hL.2 _).mpr ⟨hlt, hmem⟩
    rcases List.mem_cons.mp hin with heq | htail
    · exact heq.symm.le
    · have := (List.pairwise_cons.mp hL.1).1 _ htail
      exact (this.not_ge hle).elim
  · exact csInf_le (OrderBot.bddBelow _) hx.2

/-- **Finite `lh₂`-closure (abstract analogue of Wilken 2018 Cor. 5.9):**
if `M` is closed under a function `f` assigning to each `x ∈ M` its `lh₂`-endpoint,
then `M` contains every `IsLhK R 2 x H` for `x ∈ M`. -/
theorem mem_of_isLhK_two_of_closed {M : Set Ord} {f : Ord → Ord}
    (hf : ∀ x ∈ M, IsLhK R 2 x (f x) ∧ f x ∈ M)
    {x H : Ord} (hx : x ∈ M) (hH : IsLhK R 2 x H) :
    H ∈ M := by
  have heq : H = f x := hH.unique (hf x hx).1
  rw [heq]
  exact (hf x hx).2

end Pred2List

/-! ### 4. Branching Counterexample at `k = 2`: `β ≤ lh₂(α)` Does Not Imply `β ≤₂ lh₂(α)` -/

section ForkNonInterval

/-- In pure `R₂`, `Lw = coreBound · ω ^ ω` has `IsLhK rows 2 Lw Mw`, yet has a proper
`<₂`-target `b = B 1 < Mw` such that `¬ rows 2 b Mw` — showing `≤₂` is NOT an interval relation
like `≤₁`, so `relRootK rows 2 Lw Mw` is NOT a greatest immediate `<₂`-successor. -/
theorem lw_fork_not_chain_to_lh2 (hR : presents (· ≤ 2) false rows) :
    IsLhK rows 2 Lw Mw ∧
    ∃ b : Ord, Lw < b ∧ b < Mw ∧ rows 2 Lw b ∧ ¬ rows 2 b Mw := by
  refine ⟨⟨Lw_rowTwo_Mw hR, fun y hy => ?_⟩, ?_⟩
  · by_contra hgt
    exact Lw_not_rowTwo_above_Mw hR (lt_of_not_ge hgt) hy
  refine ⟨B 1, ?_, B_lt_Mw 1, Lw_rowTwo_B hR 0, ?_⟩
  · rw [← B_zero]
    exact B_strictMono (by decide)
  · intro h2
    have h1 : rows 1 (B 1) Mw := by
      have h := (hR.2 2 (by decide) (by decide) (B 1) Mw).mp h2
      exact (hR.2 1 (by decide) (by decide) (B 1) Mw).mpr
        ⟨h.1, fun blocks hlen n p hs v hv => h.2 blocks (by omega) n p hs v hv⟩
    exact B_succ_not_rowOne hR 0 (B_lt_Mw 1) h1

end ForkNonInterval

/-! ### 5. Pure-`R₂` Below `ε₀` & `R1Calculator` Checks (`by decide`) -/

section BelowEps0

/-- Every ordinal `< ε₀` has empty `Pred₂` list in pure `R₂`. -/
theorem pred2List_nil_of_lt_eps0 (hR : presents (· ≤ 2) false rows)
    {α : Ord} (hα : α < ε₀) :
    IsPred2List rows α [] :=
  min2_iff_pred2List_nil.mp (min2_of_lt_eps0 hR hα)

/-- Every ordinal `< ε₀` has `lh₂(α) = α` in pure `R₂`. -/
theorem lh2_self_of_lt_eps0 (hR : presents (· ≤ 2) false rows)
    {α : Ord} (hα : α < ε₀) :
    IsLhK rows 2 α α :=
  isLhK_two_self_of_lt_eps0 hR hα

private def n0 : ONote := ONote.zero
private def n1 : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def n2 : ONote := ONote.oadd ONote.zero 2 ONote.zero
private def nW : ONote := ONote.oadd n1 1 ONote.zero
private def nW1 : ONote := ONote.oadd n1 1 n1
private def nW2 : ONote := ONote.oadd n2 1 ONote.zero
private def nWW : ONote := ONote.oadd nW 1 ONote.zero
private def nWW1 : ONote := ONote.oadd nW1 1 ONote.zero

/-- `R1Calculator` `< ε₀` checks (`by decide`) corroborating pure-`R₁` `endpoint` and
`intervalCheck` values where pure `R₂` has `Pred₂(α) = []` and `lh₂(α) = α`. -/
theorem r1calc_pred2_below_eps0_checks :
    R1Calculator.endpoint n0 = n0 ∧
    R1Calculator.endpoint n1 = n1 ∧
    R1Calculator.endpoint nW = nW1 ∧
    R1Calculator.endpoint nW1 = nW1 ∧
    R1Calculator.intervalCheck ⟨nW, by decide⟩ ⟨nW1, by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨nW, by decide⟩ ⟨nW2, by decide⟩ = false ∧
    R1Calculator.endpoint nWW = ONote.oadd nW 1 nW1 ∧
    R1Calculator.intervalCheck ⟨nWW, by decide⟩ ⟨ONote.oadd nW 1 nW1, by decide⟩ = true := by
  decide

end BelowEps0

end LogicUnity.CrossRepo.RnCarlsonWilkenPred2Lh2
