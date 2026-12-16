import LogicUnity.CrossRepo.ReflectionForestHeight
import R1Calculator.Ordinal
import R1Calculator.Patterns
import R1Calculator.Correctness

/-!
# G32: Mostowski–Tarski Ordinal EF Games and Pure-Order First-Order Obstruction to `twoLeaf` Certification

Formalizes `tracks/A-reflection-algebra/notes/I1-G32-PURE-ORDER-OBSTRUCTION.md` (Component 9,
`I1-FRONTIER.md`) unconditionally in Lean against `ReflectionForestHeight`:

1. **Pure-order first-order logic** (`OrderFormula`, `OrderFormula.qRank`, `OrderFormula.eval`)
   and **`k`-round Ehrenfeucht–Fraïssé games** on linear orders (`EFEquiv`):
   - `ef_mono`, `ef_symm`, `ef_reindex`, `ef_of_orderIso`, `ef_map_orderIso`,
   - `ef_preserves_eval`: `EFEquiv φ.qRank f g → (φ.eval f ↔ φ.eval g)`,
   - `ef_ordSum`: ordered-sum composition of `k`-round EF strategies.
2. **Mostowski–Tarski ordinal EF-equivalence** (`OrdModEquiv`, `ef_ordinal_mod_omega_pow`):
   - For every `k : ℕ` and ordinals `α, β : Ordinal.{0}`, if `α = β < ω^k` or
     `ω^k ≤ α ∧ ω^k ≤ β ∧ α % ω^k = β % ω^k`, then `Set.Iio α` and `Set.Iio β` are
     `k`-EF-equivalent.
3. **Full G32 Pure-Order Obstruction Theorem** (`no_pureOrder_sys_certifies_twoLeaf`):
   - For any ordinal carrier `Points κ = Set.Iio κ` and any `S : CleanRows.Sys (Points κ)`,
     if the step-one triple predicate `S.Act [x, y, t] 1` is defined by a single pure-order
     first-order formula `φ : OrderFormula (p + 3)` with finitely many parameters
     `params : Fin p → Points κ`, then `¬ CleanRows.Cert S twoLeaf θ` for every `θ`.
4. **`R1Calculator` checks below `ε₀`** (`by decide`) for the `ω^n`, `ω^ω`, and `ω^(ω+1)`
   landmarks referenced in the gap calculation.
-/

namespace LogicUnity.CrossRepo.PureOrderTwoLeafObstruction

open Classical Ordinal
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.ReflectionCertificates
open LogicUnity.CrossRepo.ReflectionCertificates.Converse
open LogicUnity.CrossRepo.ReflectionCertificates.ForestHeight
open scoped Ordinal

/-! ### 1. Pure-order first-order formulas and `k`-round EF games -/

/-- First-order formulas in the language of pure strict linear order `{<, =}` with `m` free variables. -/
inductive OrderFormula : ℕ → Type
  | lt {m : ℕ} (i j : Fin m) : OrderFormula m
  | eq {m : ℕ} (i j : Fin m) : OrderFormula m
  | neg {m : ℕ} (φ : OrderFormula m) : OrderFormula m
  | conj {m : ℕ} (φ ψ : OrderFormula m) : OrderFormula m
  | ex {m : ℕ} (φ : OrderFormula (m + 1)) : OrderFormula m

/-- Quantifier rank of a pure-order first-order formula. -/
def OrderFormula.qRank : ∀ {m : ℕ}, OrderFormula m → ℕ
  | _, .lt _ _ => 0
  | _, .eq _ _ => 0
  | _, .neg φ => φ.qRank
  | _, .conj φ ψ => max φ.qRank ψ.qRank
  | _, .ex φ => φ.qRank + 1

/-- Satisfaction of a pure-order first-order formula in a linear order. -/
def OrderFormula.eval {α : Type*} [LinearOrder α] :
    ∀ {m : ℕ}, OrderFormula m → (Fin m → α) → Prop
  | _, .lt i j, env => env i < env j
  | _, .eq i j, env => env i = env j
  | _, .neg φ, env => ¬ φ.eval env
  | _, .conj φ ψ, env => φ.eval env ∧ ψ.eval env
  | _, .ex φ, env => ∃ a : α, φ.eval (Fin.snoc env a)

/-- `k`-round Ehrenfeucht–Fraïssé equivalence between `m`-tuples in linear orders `α` and `β`. -/
def EFEquiv : ℕ → ∀ {α β : Type*} [LinearOrder α] [LinearOrder β] {m : ℕ},
    (Fin m → α) → (Fin m → β) → Prop
  | 0, _, _, _, _, _, f, g =>
      ∀ i j, (f i < f j ↔ g i < g j) ∧ (f i = f j ↔ g i = g j)
  | k + 1, α, β, _, _, _, f, g =>
      (∀ a : α, ∃ b : β, EFEquiv k (Fin.snoc f a) (Fin.snoc g b)) ∧
      (∀ b : β, ∃ a : α, EFEquiv k (Fin.snoc f a) (Fin.snoc g b))

theorem ef_step_down {α β : Type*} [LinearOrder α] [LinearOrder β] {m : ℕ}
    {f : Fin m → α} {g : Fin m → β} :
    ∀ {k : ℕ}, EFEquiv (k + 1) f g → EFEquiv k f g
  | 0, h => by
    intro i j
    obtain ⟨b, hb⟩ := h.1 (f i)
    have h' := hb i.castSucc j.castSucc
    simpa only [Fin.snoc_castSucc] using h'
  | k + 1, h =>
    ⟨fun a => let ⟨b, hb⟩ := h.1 a; ⟨b, ef_step_down hb⟩,
     fun b => let ⟨a, ha⟩ := h.2 b; ⟨a, ef_step_down ha⟩⟩

theorem ef_mono {α β : Type*} [LinearOrder α] [LinearOrder β] {m : ℕ}
    {f : Fin m → α} {g : Fin m → β} {k l : ℕ} (hkl : k ≤ l) (h : EFEquiv l f g) :
    EFEquiv k f g := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact ih (ef_step_down h)

theorem ef_symm {α β : Type*} [LinearOrder α] [LinearOrder β] {m : ℕ}
    {f : Fin m → α} {g : Fin m → β} :
    ∀ {k : ℕ}, EFEquiv k f g → EFEquiv k g f
  | 0, h => fun i j => ⟨(h i j).1.symm, (h i j).2.symm⟩
  | _ + 1, h =>
    ⟨fun b => let ⟨a, ha⟩ := h.2 b; ⟨a, ef_symm ha⟩,
     fun a => let ⟨b, hb⟩ := h.1 a; ⟨b, ef_symm hb⟩⟩

/-- Soundness of `k`-round EF equivalence for pure-order formulas of quantifier rank `≤ k`. -/
theorem ef_preserves_eval {α β : Type*} [LinearOrder α] [LinearOrder β] {m : ℕ}
    (φ : OrderFormula m) {f : Fin m → α} {g : Fin m → β} (h : EFEquiv φ.qRank f g) :
    φ.eval f ↔ φ.eval g := by
  induction φ with
  | lt i j => exact (h i j).1
  | eq i j => exact (h i j).2
  | neg φ ih => exact not_congr (ih h)
  | conj φ ψ ihφ ihψ =>
    exact and_congr
      (ihφ (ef_mono (le_max_left _ _) h))
      (ihψ (ef_mono (le_max_right _ _) h))
  | ex φ ih =>
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨b, hb⟩ := h.1 a
      exact ⟨b, (ih hb).mp ha⟩
    · rintro ⟨b, hb⟩
      obtain ⟨a, ha⟩ := h.2 b
      exact ⟨a, (ih ha).mpr hb⟩

private theorem snoc_comp_reindex {γ : Type*} {n m : ℕ} (σ : Fin n → Fin m)
    (u : Fin m → γ) (c : γ) :
    Fin.snoc (u ∘ σ) c =
      (Fin.snoc u c) ∘ Fin.lastCases (Fin.last m) (fun i => (σ i).castSucc) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp
  · intro j; simp

theorem ef_reindex {α β : Type*} [LinearOrder α] [LinearOrder β]
    {k : ℕ} : ∀ {n m : ℕ} (σ : Fin n → Fin m) {f : Fin m → α} {g : Fin m → β},
    EFEquiv k f g → EFEquiv k (f ∘ σ) (g ∘ σ) := by
  induction k with
  | zero =>
    intro n m σ f g h i j
    exact h (σ i) (σ j)
  | succ k ih =>
    intro n m σ f g h
    let σ' : Fin (n + 1) → Fin (m + 1) :=
      Fin.lastCases (Fin.last m) (fun i => (σ i).castSucc)
    constructor
    · intro a
      obtain ⟨b, hb⟩ := h.1 a
      refine ⟨b, ?_⟩
      rw [snoc_comp_reindex σ f a, snoc_comp_reindex σ g b]
      exact ih σ' hb
    · intro b
      obtain ⟨a, ha⟩ := h.2 b
      refine ⟨a, ?_⟩
      rw [snoc_comp_reindex σ f a, snoc_comp_reindex σ g b]
      exact ih σ' ha

private theorem map_snoc {γ δ : Type*} {m : ℕ} (φ : γ → δ) (u : Fin m → γ) (c : γ) :
    φ ∘ Fin.snoc u c = Fin.snoc (φ ∘ u) (φ c) := by
  funext i
  refine Fin.lastCases (by simp) (fun j => by simp) i

theorem ef_of_orderIso {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) : ∀ (k : ℕ) {m : ℕ} (f : Fin m → α), EFEquiv k f (e ∘ f)
  | 0, _, f => fun i j => ⟨e.lt_iff_lt.symm, e.injective.eq_iff.symm⟩
  | k + 1, _, f => by
    constructor
    · intro a
      refine ⟨e a, ?_⟩
      rw [← map_snoc e f a]
      exact ef_of_orderIso e k (Fin.snoc f a)
    · intro b
      refine ⟨e.symm b, ?_⟩
      have hb : Fin.snoc (e ∘ f) b = e ∘ Fin.snoc f (e.symm b) := by
        rw [map_snoc e f (e.symm b), e.apply_symm_apply]
      rw [hb]
      exact ef_of_orderIso e k (Fin.snoc f (e.symm b))

theorem ef_map_orderIso {α₁ α₂ β₁ β₂ : Type*}
    [LinearOrder α₁] [LinearOrder α₂] [LinearOrder β₁] [LinearOrder β₂]
    (e₁ : α₁ ≃o α₂) (e₂ : β₁ ≃o β₂) :
    ∀ {k m : ℕ} {f : Fin m → α₁} {g : Fin m → β₁},
    EFEquiv k f g → EFEquiv k (e₁ ∘ f) (e₂ ∘ g)
  | 0, _, f, g, h => fun i j => by
    simp only [Function.comp_apply, e₁.lt_iff_lt, e₂.lt_iff_lt,
      e₁.injective.eq_iff, e₂.injective.eq_iff]
    exact h i j
  | k + 1, _, f, g, h => by
    constructor
    · intro a₂
      obtain ⟨b₁, hb⟩ := h.1 (e₁.symm a₂)
      refine ⟨e₂ b₁, ?_⟩
      have ha : Fin.snoc (e₁ ∘ f) a₂ = e₁ ∘ Fin.snoc f (e₁.symm a₂) := by
        rw [map_snoc e₁ f (e₁.symm a₂), e₁.apply_symm_apply]
      rw [ha, ← map_snoc e₂ g b₁]
      exact ef_map_orderIso e₁ e₂ hb
    · intro b₂
      obtain ⟨a₁, ha⟩ := h.2 (e₂.symm b₂)
      refine ⟨e₁ a₁, ?_⟩
      have hb : Fin.snoc (e₂ ∘ g) b₂ = e₂ ∘ Fin.snoc g (e₂.symm b₂) := by
        rw [map_snoc e₂ g (e₂.symm b₂), e₂.apply_symm_apply]
      rw [← map_snoc e₁ f a₁, hb]
      exact ef_map_orderIso e₁ e₂ ha

/-! ### 2. Ordered sum of linear orders and EF composition -/

/-- Ordered sum `α ⊕ₗ β` with every element of `α` strictly below every element of `β`. -/
inductive OrdSum (α β : Type*)
  | inl (a : α)
  | inr (b : β)

namespace OrdSum

noncomputable instance instLinearOrder {α β : Type*} [LinearOrder α] [LinearOrder β] :
    LinearOrder (OrdSum α β) where
  le x y := match x, y with
    | inl a₁, inl a₂ => a₁ ≤ a₂
    | inl _, inr _ => True
    | inr _, inl _ => False
    | inr b₁, inr b₂ => b₁ ≤ b₂
  lt x y := match x, y with
    | inl a₁, inl a₂ => a₁ < a₂
    | inl _, inr _ => True
    | inr _, inl _ => False
    | inr b₁, inr b₂ => b₁ < b₂
  le_refl x := by cases x <;> exact le_rfl
  le_trans x y z := by
    cases x <;> cases y <;> cases z
    · exact le_trans
    · intros; trivial
    · intro _ h; exact False.elim h
    · intros; trivial
    · intro h _; exact False.elim h
    · intro h _; exact False.elim h
    · intro _ h; exact False.elim h
    · exact le_trans
  lt_iff_le_not_ge x y := by
    cases x <;> cases y
    · exact lt_iff_le_not_ge
    · simp
    · simp
    · exact lt_iff_le_not_ge
  le_antisymm x y := by
    cases x <;> cases y
    · intro h₁ h₂; exact congrArg inl (le_antisymm h₁ h₂)
    · intro _ h₂; exact False.elim h₂
    · intro h₁ _; exact False.elim h₁
    · intro h₁ h₂; exact congrArg inr (le_antisymm h₁ h₂)
  le_total x y := by
    cases x <;> cases y
    · exact le_total _ _
    · exact Or.inl trivial
    · exact Or.inr trivial
    · exact le_total _ _
  toDecidableLE := Classical.decRel _

@[simp] theorem inl_lt_inl {α β : Type*} [LinearOrder α] [LinearOrder β] {a₁ a₂ : α} :
    (inl a₁ : OrdSum α β) < inl a₂ ↔ a₁ < a₂ := Iff.rfl

@[simp] theorem inr_lt_inr {α β : Type*} [LinearOrder α] [LinearOrder β] {b₁ b₂ : β} :
    (inr b₁ : OrdSum α β) < inr b₂ ↔ b₁ < b₂ := Iff.rfl

@[simp] theorem inl_lt_inr {α β : Type*} [LinearOrder α] [LinearOrder β] (a : α) (b : β) :
    (inl a : OrdSum α β) < inr b := trivial

@[simp] theorem not_inr_lt_inl {α β : Type*} [LinearOrder α] [LinearOrder β] (a : α) (b : β) :
    ¬ ((inr b : OrdSum α β) < inl a) := not_false

end OrdSum

private def ordSumIdxL (m₁ m₂ : ℕ) : Fin (m₁ + m₂ + 1) → Fin ((m₁ + 1) + m₂) :=
  Fin.lastCases (Fin.castAdd m₂ (Fin.last m₁))
    (Fin.addCases (fun i => Fin.castAdd m₂ i.castSucc) (fun j => Fin.natAdd (m₁ + 1) j))

private def ordSumIdxR (m₁ m₂ : ℕ) : Fin (m₁ + m₂ + 1) → Fin (m₁ + (m₂ + 1)) :=
  Fin.lastCases (Fin.natAdd m₁ (Fin.last m₂))
    (Fin.addCases (fun i => Fin.castAdd (m₂ + 1) i) (fun j => Fin.natAdd m₁ j.castSucc))

private theorem snoc_append_inl {γ₁ γ₂ : Type*} {m₁ m₂ : ℕ}
    (u₁ : Fin m₁ → γ₁) (u₂ : Fin m₂ → γ₂) (c : γ₁) :
    Fin.snoc (Fin.append (OrdSum.inl ∘ u₁) (OrdSum.inr ∘ u₂)) (OrdSum.inl c) =
      (Fin.append (OrdSum.inl ∘ Fin.snoc u₁ c) (OrdSum.inr ∘ u₂)) ∘ ordSumIdxL m₁ m₂ := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [ordSumIdxL]
  · intro i'
    rw [Fin.snoc_castSucc, Function.comp_apply, ordSumIdxL, Fin.lastCases_castSucc]
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) i'
    · simp
    · simp

private theorem snoc_append_inr {γ₁ γ₂ : Type*} {m₁ m₂ : ℕ}
    (u₁ : Fin m₁ → γ₁) (u₂ : Fin m₂ → γ₂) (c : γ₂) :
    Fin.snoc (Fin.append (OrdSum.inl ∘ u₁) (OrdSum.inr ∘ u₂)) (OrdSum.inr c) =
      (Fin.append (OrdSum.inl ∘ u₁) (OrdSum.inr ∘ Fin.snoc u₂ c)) ∘ ordSumIdxR m₁ m₂ := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last, Function.comp_apply, ordSumIdxR, Fin.lastCases_last,
      Fin.append_right, Function.comp_apply, Fin.snoc_last]
  · intro i'
    rw [Fin.snoc_castSucc, Function.comp_apply, ordSumIdxR, Fin.lastCases_castSucc]
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) i'
    · simp
    · simp

/-- Composition of `k`-round EF strategies across an ordered sum `OrdSum`. -/
theorem ef_ordSum {α₁ α₂ β₁ β₂ : Type*}
    [LinearOrder α₁] [LinearOrder α₂] [LinearOrder β₁] [LinearOrder β₂]
    {k : ℕ} :
    ∀ {m₁ m₂ : ℕ} {f₁ : Fin m₁ → α₁} {g₁ : Fin m₁ → β₁}
      {f₂ : Fin m₂ → α₂} {g₂ : Fin m₂ → β₂},
      EFEquiv k f₁ g₁ → EFEquiv k f₂ g₂ →
      EFEquiv k (Fin.append (OrdSum.inl ∘ f₁) (OrdSum.inr ∘ f₂))
                (Fin.append (OrdSum.inl ∘ g₁) (OrdSum.inr ∘ g₂)) := by
  induction k with
  | zero =>
    intro m₁ m₂ f₁ g₁ f₂ g₂ h₁ h₂ i j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp only [Fin.append_left, Function.comp_apply, OrdSum.inl_lt_inl, OrdSum.inl.injEq]
      exact h₁ i₁ j₁
    · simp only [Fin.append_left, Fin.append_right, Function.comp_apply,
        OrdSum.inl_lt_inr, reduceCtorEq, iff_self, and_self]
    · simp only [Fin.append_left, Fin.append_right, Function.comp_apply,
        OrdSum.not_inr_lt_inl, reduceCtorEq, iff_self, and_self]
    · simp only [Fin.append_right, Function.comp_apply, OrdSum.inr_lt_inr, OrdSum.inr.injEq]
      exact h₂ i₂ j₂
  | succ k ih =>
    intro m₁ m₂ f₁ g₁ f₂ g₂ h₁ h₂
    constructor
    · intro x
      cases x with
      | inl a₁ =>
        obtain ⟨b₁, hb₁⟩ := h₁.1 a₁
        refine ⟨OrdSum.inl b₁, ?_⟩
        rw [snoc_append_inl f₁ f₂ a₁, snoc_append_inl g₁ g₂ b₁]
        exact ef_reindex (ordSumIdxL m₁ m₂) (ih hb₁ (ef_step_down h₂))
      | inr a₂ =>
        obtain ⟨b₂, hb₂⟩ := h₂.1 a₂
        refine ⟨OrdSum.inr b₂, ?_⟩
        rw [snoc_append_inr f₁ f₂ a₂, snoc_append_inr g₁ g₂ b₂]
        exact ef_reindex (ordSumIdxR m₁ m₂) (ih (ef_step_down h₁) hb₂)
    · intro y
      cases y with
      | inl b₁ =>
        obtain ⟨a₁, ha₁⟩ := h₁.2 b₁
        refine ⟨OrdSum.inl a₁, ?_⟩
        rw [snoc_append_inl f₁ f₂ a₁, snoc_append_inl g₁ g₂ b₁]
        exact ef_reindex (ordSumIdxL m₁ m₂) (ih ha₁ (ef_step_down h₂))
      | inr b₂ =>
        obtain ⟨a₂, ha₂⟩ := h₂.2 b₂
        refine ⟨OrdSum.inr a₂, ?_⟩
        rw [snoc_append_inr f₁ f₂ a₂, snoc_append_inr g₁ g₂ b₂]
        exact ef_reindex (ordSumIdxR m₁ m₂) (ih (ef_step_down h₁) ha₂)

/-- Empty-tuple special case of `ef_ordSum`. -/
theorem ef_ordSum_empty {α₁ α₂ β₁ β₂ : Type*}
    [LinearOrder α₁] [LinearOrder α₂] [LinearOrder β₁] [LinearOrder β₂] {k : ℕ}
    (h₁ : EFEquiv k (Fin.elim0 : Fin 0 → α₁) (Fin.elim0 : Fin 0 → β₁))
    (h₂ : EFEquiv k (Fin.elim0 : Fin 0 → α₂) (Fin.elim0 : Fin 0 → β₂)) :
    EFEquiv k (Fin.elim0 : Fin 0 → OrdSum α₁ α₂) (Fin.elim0 : Fin 0 → OrdSum β₁ β₂) := by
  have h := ef_ordSum h₁ h₂
  have e₁ : Fin.append (OrdSum.inl ∘ (Fin.elim0 : Fin 0 → α₁))
      (OrdSum.inr ∘ (Fin.elim0 : Fin 0 → α₂)) = Fin.elim0 := by funext i; exact Fin.elim0 i
  have e₂ : Fin.append (OrdSum.inl ∘ (Fin.elim0 : Fin 0 → β₁))
      (OrdSum.inr ∘ (Fin.elim0 : Fin 0 → β₂)) = Fin.elim0 := by funext i; exact Fin.elim0 i
  rwa [e₁, e₂] at h

/-! ### 3. Mostowski–Tarski ordinal EF-equivalence -/

private theorem ord_sub_lt_sub {a b c : Ordinal.{0}} (hab : a ≤ b) (hbc : b < c) :
    b - a < c - a := by
  have h : a + (b - a) < a + (c - a) := by
    rw [Ordinal.add_sub_cancel_of_le hab, Ordinal.add_sub_cancel_of_le (hab.trans hbc.le)]
    exact hbc
  exact (add_lt_add_iff_left a).mp h

private theorem ord_sub_le_sub {a b c : Ordinal.{0}} (hab : a ≤ b) (hbc : b ≤ c) :
    b - a ≤ c - a := by
  have h : a + (b - a) ≤ a + (c - a) := by
    rw [Ordinal.add_sub_cancel_of_le hab, Ordinal.add_sub_cancel_of_le (hab.trans hbc)]
    exact hbc
  exact (add_le_add_iff_left a).mp h

private theorem ord_sub_pos {a b : Ordinal.{0}} (hab : a < b) : 0 < b - a := by
  have h : a + 0 < a + (b - a) := by
    rw [add_zero, Ordinal.add_sub_cancel_of_le hab.le]
    exact hab
  exact (add_lt_add_iff_left a).mp h

private theorem ord_one_le_of_pos {x : Ordinal.{0}} (hx : 0 < x) : 1 ≤ x := by
  simpa using Order.add_one_le_iff.mpr hx

/-- Order isomorphism splitting `Set.Iio α` at a point `a < α` into
`Set.Iio a ⊕ₗ (Unit ⊕ₗ Set.Iio (α - (a + 1)))`. -/
noncomputable def iioSplitIso {α a : Ordinal.{0}} (ha : a < α) :
    Set.Iio α ≃o OrdSum (Set.Iio a) (OrdSum Unit (Set.Iio (α - (a + 1)))) where
  toFun x :=
    if hxa : x.val < a then OrdSum.inl ⟨x.val, hxa⟩
    else if hxe : x.val = a then OrdSum.inr (OrdSum.inl ())
    else OrdSum.inr (OrdSum.inr ⟨x.val - (a + 1), by
      have hax : a + 1 ≤ x.val :=
        Order.add_one_le_iff.mpr (lt_of_le_of_ne (le_of_not_gt hxa) (Ne.symm hxe))
      exact ord_sub_lt_sub hax x.prop⟩)
  invFun y := match y with
    | OrdSum.inl x => ⟨x.val, x.prop.trans ha⟩
    | OrdSum.inr (OrdSum.inl ()) => ⟨a, ha⟩
    | OrdSum.inr (OrdSum.inr z) => ⟨(a + 1) + z.val, by
      have hle : a + 1 ≤ α := Order.add_one_le_iff.mpr ha
      calc (a + 1) + z.val < (a + 1) + (α - (a + 1)) := (add_lt_add_iff_left (a + 1)).mpr z.prop
        _ = α := Ordinal.add_sub_cancel_of_le hle⟩
  left_inv x := by
    dsimp only
    split_ifs with hxa hxe
    · rfl
    · exact Subtype.ext hxe.symm
    · have hax : a + 1 ≤ x.val :=
        Order.add_one_le_iff.mpr (lt_of_le_of_ne (le_of_not_gt hxa) (Ne.symm hxe))
      exact Subtype.ext (Ordinal.add_sub_cancel_of_le hax)
  right_inv y := by
    cases y with
    | inl x =>
      have hx : x.val < a := x.prop
      simp only [hx, ↓reduceDIte]
    | inr y' =>
      cases y' with
      | inl u => cases u; simp
      | inr z =>
        have hgt : a < (a + 1) + z.val := (lt_add_one a).trans_le le_self_add
        have hnotlt : ¬ ((a + 1) + z.val < a) := not_lt.mpr hgt.le
        have hne : (a + 1) + z.val ≠ a := hgt.ne'
        simp only [hnotlt, ↓reduceDIte, hne, OrdSum.inr.injEq]
        exact Subtype.ext (Ordinal.add_sub_cancel (a + 1) z.val)
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk]
    by_cases hxa : x.val < a
    · simp only [hxa, ↓reduceDIte]
      by_cases hya : y.val < a
      · simp only [hya, ↓reduceDIte]; rfl
      · simp only [hya, ↓reduceDIte]
        by_cases hye : y.val = a
        · simp only [hye, ↓reduceDIte]
          exact ⟨fun _ => hxa.le.trans_eq hye.symm, fun _ => trivial⟩
        · simp only [hye, ↓reduceDIte]
          exact ⟨fun _ => hxa.le.trans (le_of_not_gt hya), fun _ => trivial⟩
    · simp only [hxa, ↓reduceDIte]
      by_cases hxe : x.val = a
      · simp only [hxe, ↓reduceDIte]
        by_cases hya : y.val < a
        · simp only [hya, ↓reduceDIte]
          exact ⟨fun h => False.elim h,
            fun h => False.elim ((show a ≤ y.val from hxe ▸ (show x.val ≤ y.val from h)).not_gt hya)⟩
        · simp only [hya, ↓reduceDIte]
          by_cases hye : y.val = a
          · simp only [hye, ↓reduceDIte]
            exact ⟨fun _ => (hxe.trans hye.symm).le, fun _ => le_rfl⟩
          · simp only [hye, ↓reduceDIte]
            exact ⟨fun _ => show x.val ≤ y.val from hxe.le.trans (le_of_not_gt hya), fun _ => trivial⟩
      · simp only [hxe, ↓reduceDIte]
        have hax : a + 1 ≤ x.val :=
          Order.add_one_le_iff.mpr (lt_of_le_of_ne (le_of_not_gt hxa) (Ne.symm hxe))
        have hagt : a < x.val := lt_of_le_of_ne (le_of_not_gt hxa) (Ne.symm hxe)
        by_cases hya : y.val < a
        · simp only [hya, ↓reduceDIte]
          exact ⟨fun h => False.elim h,
            fun h => False.elim (hagt.not_ge ((show x.val ≤ y.val from h).trans hya.le))⟩
        · simp only [hya, ↓reduceDIte]
          by_cases hye : y.val = a
          · simp only [hye, ↓reduceDIte]
            exact ⟨fun h => False.elim h,
              fun h => False.elim (hagt.not_ge ((show x.val ≤ y.val from h).trans hye.le))⟩
          · simp only [hye, ↓reduceDIte]
            have hay : a + 1 ≤ y.val :=
              Order.add_one_le_iff.mpr (lt_of_le_of_ne (le_of_not_gt hya) (Ne.symm hye))
            change x.val - (a + 1) ≤ y.val - (a + 1) ↔ x.val ≤ y.val
            constructor
            · intro h
              calc x.val = (a + 1) + (x.val - (a + 1)) := (Ordinal.add_sub_cancel_of_le hax).symm
                _ ≤ (a + 1) + (y.val - (a + 1)) := (add_le_add_iff_left (a + 1)).mpr h
                _ = y.val := Ordinal.add_sub_cancel_of_le hay
            · intro h
              exact ord_sub_le_sub hax h

@[simp] theorem iioSplitIso_apply_self {α a : Ordinal.{0}} (ha : a < α) :
    iioSplitIso ha ⟨a, ha⟩ = OrdSum.inr (OrdSum.inl ()) := by
  simp [iioSplitIso]

/-- Two ordinals are `OrdModEquiv k` if either they are equal and `< ω^k`, or both are `≥ ω^k`
and have the same remainder modulo `ω^k`. -/
def OrdModEquiv (k : ℕ) (α β : Ordinal.{0}) : Prop :=
  (α < ω ^ (k : Ordinal) ∧ α = β) ∨
  (ω ^ (k : Ordinal) ≤ α ∧ ω ^ (k : Ordinal) ≤ β ∧ α % ω ^ (k : Ordinal) = β % ω ^ (k : Ordinal))

theorem ordModEquiv_refl (k : ℕ) (α : Ordinal.{0}) : OrdModEquiv k α α := by
  by_cases h : α < ω ^ (k : Ordinal)
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨le_of_not_gt h, le_of_not_gt h, rfl⟩

theorem ordModEquiv_symm {k : ℕ} {α β : Ordinal.{0}} (h : OrdModEquiv k α β) :
    OrdModEquiv k β α := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr ⟨h2, h1, h3.symm⟩

private theorem add_omega_opow_eq {k : ℕ} {x : Ordinal.{0}} (hx : x < ω ^ (k : Ordinal)) :
    x + ω ^ (k : Ordinal) = ω ^ (k : Ordinal) := by
  exact Ordinal.add_of_omega0_opow_le hx le_rfl

private theorem sub_eq_self_of_lt_omega_opow {k : ℕ} {x α : Ordinal.{0}}
    (hx : x < ω ^ (k : Ordinal)) (hα : ω ^ (k : Ordinal) ≤ α) :
    α - x = α := by
  have hadd : x + α = α := by
    calc x + α = x + (ω ^ (k : Ordinal) + (α - ω ^ (k : Ordinal))) := by
          rw [Ordinal.add_sub_cancel_of_le hα]
      _ = (x + ω ^ (k : Ordinal)) + (α - ω ^ (k : Ordinal)) := (add_assoc _ _ _).symm
      _ = ω ^ (k : Ordinal) + (α - ω ^ (k : Ordinal)) := by rw [add_omega_opow_eq hx]
      _ = α := Ordinal.add_sub_cancel_of_le hα
  conv_lhs => rw [← hadd]
  exact Ordinal.add_sub_cancel x α

private theorem mod_omega_opow_of_mod_succ {k : ℕ} {α β : Ordinal.{0}}
    (h : α % ω ^ ((k + 1 : ℕ) : Ordinal) = β % ω ^ ((k + 1 : ℕ) : Ordinal)) :
    α % ω ^ (k : Ordinal) = β % ω ^ (k : Ordinal) := by
  have hdvd : ∀ γ : Ordinal.{0},
      γ % ω ^ (k : Ordinal) = (γ % ω ^ ((k + 1 : ℕ) : Ordinal)) % ω ^ (k : Ordinal) := by
    intro γ
    have hdiv := Ordinal.div_add_mod γ (ω ^ ((k + 1 : ℕ) : Ordinal))
    conv_lhs => rw [← hdiv]
    rw [Nat.cast_succ, opow_add_one, mul_assoc]
    exact Ordinal.mul_add_mod_self (ω ^ (k : Ordinal)) _ _
  rw [hdvd α, hdvd β, h]

private theorem add_mul_omega_opow_mod {k : ℕ} {u q r : Ordinal.{0}}
    (hq : 1 ≤ q) (hr : r < ω ^ (k : Ordinal)) :
    (u + ω ^ (k : Ordinal) * q + r) % ω ^ (k : Ordinal) = r := by
  have hpos : (0 : Ordinal) < ω ^ (k : Ordinal) := opow_pos _ omega0_pos
  have hu : u = ω ^ (k : Ordinal) * (u / ω ^ (k : Ordinal)) + u % ω ^ (k : Ordinal) :=
    (Ordinal.div_add_mod u (ω ^ (k : Ordinal))).symm
  have hmod : u % ω ^ (k : Ordinal) < ω ^ (k : Ordinal) := Ordinal.mod_lt u hpos.ne'
  have hq' : q = 1 + (q - 1) := (Ordinal.add_sub_cancel_of_le hq).symm
  have habs : u + ω ^ (k : Ordinal) * q =
      ω ^ (k : Ordinal) * (u / ω ^ (k : Ordinal) + 1 + (q - 1)) := by
    calc u + ω ^ (k : Ordinal) * q
        = ω ^ (k : Ordinal) * (u / ω ^ (k : Ordinal)) + u % ω ^ (k : Ordinal) +
          ω ^ (k : Ordinal) * (1 + (q - 1)) := by rw [← hu, ← hq']
      _ = ω ^ (k : Ordinal) * (u / ω ^ (k : Ordinal)) +
          ((u % ω ^ (k : Ordinal) + ω ^ (k : Ordinal)) + ω ^ (k : Ordinal) * (q - 1)) := by
            rw [mul_add, mul_one, add_assoc, add_assoc]
      _ = ω ^ (k : Ordinal) * (u / ω ^ (k : Ordinal)) +
          (ω ^ (k : Ordinal) + ω ^ (k : Ordinal) * (q - 1)) := by rw [add_omega_opow_eq hmod]
      _ = ω ^ (k : Ordinal) * (u / ω ^ (k : Ordinal) + 1 + (q - 1)) := by
            rw [mul_add, mul_add, mul_one, add_assoc]
  rw [habs, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hr]

private theorem ordModEquiv_step_one {k : ℕ} {α β : Ordinal.{0}}
    (h : OrdModEquiv (k + 1) α β) {a : Ordinal.{0}} (ha : a < α) :
    ∃ b : Ordinal.{0}, b < β ∧ OrdModEquiv k a b ∧ OrdModEquiv k (α - (a + 1)) (β - (b + 1)) := by
  rcases h with ⟨_, rfl⟩ | ⟨hα, hβ, hmod⟩
  · exact ⟨a, ha, ordModEquiv_refl k a, ordModEquiv_refl k (α - (a + 1))⟩
  have hθpos : (0 : Ordinal) < ω ^ (k : Ordinal) := opow_pos _ omega0_pos
  have hθlt : ω ^ (k : Ordinal) < ω ^ ((k + 1 : ℕ) : Ordinal) := by
    rw [Nat.cast_succ, opow_add_one]
    exact (lt_mul_iff_one_lt_right hθpos).mpr one_lt_omega0
  have hmodk : α % ω ^ (k : Ordinal) = β % ω ^ (k : Ordinal) := mod_omega_opow_of_mod_succ hmod
  by_cases ha1 : a < ω ^ (k : Ordinal)
  · -- Case 1: a < ω^k
    have ha1_succ : a + 1 < ω ^ ((k + 1 : ℕ) : Ordinal) :=
      (Order.add_one_le_iff.mpr ha1).trans_lt hθlt
    refine ⟨a, ha1.trans (hθlt.trans_le hβ), Or.inl ⟨ha1, rfl⟩, Or.inr ⟨?_, ?_, ?_⟩⟩
    · rw [sub_eq_self_of_lt_omega_opow ha1_succ hα]; exact hθlt.le.trans hα
    · rw [sub_eq_self_of_lt_omega_opow ha1_succ hβ]; exact hθlt.le.trans hβ
    · rw [sub_eq_self_of_lt_omega_opow ha1_succ hα, sub_eq_self_of_lt_omega_opow ha1_succ hβ]
      exact hmodk
  · push Not at ha1
    by_cases ha2 : α - (a + 1) < ω ^ (k : Ordinal)
    · -- Case 2: α - (a + 1) < ω^k
      let s := α - (a + 1)
      have hs : s < ω ^ (k : Ordinal) := ha2
      have hα_eq : a + 1 + s = α := Ordinal.add_sub_cancel_of_le (Order.add_one_le_iff.mpr ha)
      let θ1 : Ordinal := ω ^ ((k + 1 : ℕ) : Ordinal)
      have hθ1_pos : 0 < θ1 := opow_pos _ omega0_pos
      have h1s : 1 + s < θ1 := by
        have h1 : (1 : Ordinal) < θ1 :=
          (ord_one_le_of_pos hθpos).trans_lt hθlt
        exact (isPrincipal_add_omega0_opow _) h1 (hs.trans hθlt)
      -- Show θ1 * (α / θ1) ≤ a
      have hqa : θ1 * (α / θ1) ≤ a := by
        by_contra hlt
        push Not at hlt
        have ha_div : a / θ1 < α / θ1 := (Ordinal.lt_mul_iff_div_lt hθ1_pos.ne').mp hlt
        have ha_mod : a % θ1 < θ1 := Ordinal.mod_lt a hθ1_pos.ne'
        have hsum_lt : a + (1 + s) < θ1 * (α / θ1) := by
          calc a + (1 + s)
              = (θ1 * (a / θ1) + a % θ1) + (1 + s) := by
                  rw [Ordinal.div_add_mod a θ1]
            _ = θ1 * (a / θ1) + (a % θ1 + (1 + s)) := add_assoc _ _ _
            _ < θ1 * (a / θ1) + θ1 :=
                  (add_lt_add_iff_left _).mpr ((isPrincipal_add_omega0_opow _) ha_mod h1s)
            _ = θ1 * (a / θ1 + 1) := (mul_add_one θ1 _).symm
            _ ≤ θ1 * (α / θ1) := mul_le_mul_right (Order.add_one_le_iff.mpr ha_div) θ1
        have hle_α : θ1 * (α / θ1) ≤ α := Ordinal.mul_div_le α θ1
        rw [← add_assoc] at hsum_lt
        exact (hsum_lt.trans_le hle_α).ne hα_eq
      let t := a - θ1 * (α / θ1)
      have ha_t : θ1 * (α / θ1) + t = a := Ordinal.add_sub_cancel_of_le hqa
      have ht_r : t + 1 + s = α % θ1 := by
        have h1 : θ1 * (α / θ1) + (t + 1 + s) = θ1 * (α / θ1) + α % θ1 := by
          rw [← add_assoc, ← add_assoc, ha_t, hα_eq, Ordinal.div_add_mod α θ1]
        exact (add_left_cancel h1)
      let b := θ1 * (β / θ1) + t
      have hb_eq : b + 1 + s = β := by
        calc b + 1 + s = θ1 * (β / θ1) + (t + 1 + s) := by
              rw [add_assoc (θ1 * (β / θ1)) t 1, add_assoc (θ1 * (β / θ1)) (t + 1) s]
          _ = θ1 * (β / θ1) + β % θ1 := by rw [ht_r, hmod]
          _ = β := Ordinal.div_add_mod β θ1
      have hb_lt : b < β := by
        rw [← hb_eq]
        exact (lt_add_one b).trans_le le_self_add
      have hb_sub : β - (b + 1) = s := by
        conv_lhs => rw [← hb_eq]
        exact Ordinal.add_sub_cancel (b + 1) s
      have hqβ_pos : 1 ≤ β / θ1 :=
        (Ordinal.mul_le_iff_le_div hθ1_pos.ne').mp (by rw [mul_one]; exact hβ)
      have hb_ge : ω ^ (k : Ordinal) ≤ b :=
        hθlt.le.trans ((le_mul_of_one_le_right hθ1_pos.le hqβ_pos).trans le_self_add)
      have hmod_ab : a % ω ^ (k : Ordinal) = b % ω ^ (k : Ordinal) := by
        rw [← ha_t]
        change (θ1 * (α / θ1) + t) % ω ^ (k : Ordinal) = (θ1 * (β / θ1) + t) % ω ^ (k : Ordinal)
        have hmul : ∀ q : Ordinal.{0},
            (θ1 * q + t) % ω ^ (k : Ordinal) = t % ω ^ (k : Ordinal) := by
          intro q
          change (ω ^ ((k + 1 : ℕ) : Ordinal) * q + t) % ω ^ (k : Ordinal) = t % ω ^ (k : Ordinal)
          rw [Nat.cast_succ, opow_add_one, mul_assoc]
          exact Ordinal.mul_add_mod_self _ _ _
        rw [hmul, hmul]
      refine ⟨b, hb_lt, Or.inr ⟨ha1, hb_ge, hmod_ab⟩, Or.inl ⟨hs, hb_sub.symm⟩⟩
    · -- Case 3: ω^k ≤ a and ω^k ≤ α - (a + 1)
      push Not at ha2
      let t := a % ω ^ (k : Ordinal)
      have ht : t < ω ^ (k : Ordinal) := Ordinal.mod_lt a hθpos.ne'
      let b := ω ^ (k : Ordinal) + t
      have hb_lt_θ1 : b < ω ^ ((k + 1 : ℕ) : Ordinal) :=
        (isPrincipal_add_omega0_opow _) hθlt (ht.trans hθlt)
      have hb1_lt_θ1 : b + 1 < ω ^ ((k + 1 : ℕ) : Ordinal) :=
        (isPrincipal_add_omega0_opow _) hb_lt_θ1 ((ord_one_le_of_pos hθpos).trans_lt hθlt)
      have hb_lt : b < β := hb_lt_θ1.trans_le hβ
      have hb_ge : ω ^ (k : Ordinal) ≤ b := le_self_add
      have hb_mod : b % ω ^ (k : Ordinal) = t := by
        simpa [b] using (Ordinal.mul_add_mod_self (ω ^ (k : Ordinal)) 1 t).trans
          (Ordinal.mod_eq_of_lt ht)
      have hb_sub : β - (b + 1) = β := sub_eq_self_of_lt_omega_opow hb1_lt_θ1 hβ
      have ha_sub_mod : (α - (a + 1)) % ω ^ (k : Ordinal) = α % ω ^ (k : Ordinal) := by
        let d := α - (a + 1)
        have hd_ge : ω ^ (k : Ordinal) ≤ d := ha2
        have hd_q : 1 ≤ d / ω ^ (k : Ordinal) :=
          (Ordinal.mul_le_iff_le_div hθpos.ne').mp (by rw [mul_one]; exact hd_ge)
        have hd_r : d % ω ^ (k : Ordinal) < ω ^ (k : Ordinal) := Ordinal.mod_lt d hθpos.ne'
        have hα_eq : (a + 1) + ω ^ (k : Ordinal) * (d / ω ^ (k : Ordinal)) + d % ω ^ (k : Ordinal) = α := by
          rw [add_assoc, Ordinal.div_add_mod d (ω ^ (k : Ordinal))]
          exact Ordinal.add_sub_cancel_of_le (Order.add_one_le_iff.mpr ha)
        conv_rhs => rw [← hα_eq]
        exact (add_mul_omega_opow_mod hd_q hd_r).symm
      refine ⟨b, hb_lt, Or.inr ⟨ha1, hb_ge, hb_mod.symm⟩, Or.inr ⟨ha2, ?_, ?_⟩⟩
      · rw [hb_sub]; exact hθlt.le.trans hβ
      · rw [hb_sub, ha_sub_mod, hmodk]

/-- **Mostowski–Tarski ordinal EF-equivalence theorem**: for every `k : ℕ`, if `OrdModEquiv k α β`,
then `Set.Iio α` and `Set.Iio β` are `k`-EF-equivalent. -/
theorem ef_ordinal_mod_omega_pow :
    ∀ (k : ℕ) {α β : Ordinal.{0}}, OrdModEquiv k α β →
      EFEquiv k (Fin.elim0 : Fin 0 → Set.Iio α) (Fin.elim0 : Fin 0 → Set.Iio β)
  | 0, _, _, _ => fun i => Fin.elim0 i
  | k + 1, α, β, h => by
    have step : ∀ {γ δ : Ordinal.{0}}, OrdModEquiv (k + 1) γ δ →
        ∀ a : Set.Iio γ, ∃ b : Set.Iio δ,
          EFEquiv k (Fin.snoc (Fin.elim0 : Fin 0 → Set.Iio γ) a)
                    (Fin.snoc (Fin.elim0 : Fin 0 → Set.Iio δ) b) := by
      intro γ δ hγδ a
      obtain ⟨b, hb, hab, hsub⟩ := ordModEquiv_step_one hγδ a.prop
      refine ⟨⟨b, hb⟩, ?_⟩
      have hL := ef_ordinal_mod_omega_pow k hab
      have hR := ef_ordinal_mod_omega_pow k hsub
      have hU : EFEquiv k (fun _ : Fin 1 => ()) (fun _ : Fin 1 => ()) :=
        ef_of_orderIso (OrderIso.refl Unit) k (fun _ => ())
      have hUR := ef_ordSum hU hR
      have hAll := ef_ordSum hL hUR
      have hMapped := ef_map_orderIso (iioSplitIso a.prop).symm (iioSplitIso hb).symm hAll
      let σ : Fin 1 → Fin (0 + (1 + 0)) := fun _ => Fin.natAdd 0 (Fin.castAdd 0 ⟨0, by decide⟩)
      have hRe := ef_reindex σ hMapped
      have eq1 : ((iioSplitIso a.prop).symm ∘
          Fin.append (OrdSum.inl ∘ (Fin.elim0 : Fin 0 → Set.Iio a.val))
            (OrdSum.inr ∘ Fin.append (OrdSum.inl ∘ (fun _ : Fin 1 => ()))
              (OrdSum.inr ∘ (Fin.elim0 : Fin 0 → Set.Iio (γ - (a.val + 1)))))) ∘ σ =
          Fin.snoc Fin.elim0 a := by
        funext i; fin_cases i
        simp only [Function.comp_apply, σ, Fin.append_right, Fin.append_left]
        rfl
      have eq2 : ((iioSplitIso hb).symm ∘
          Fin.append (OrdSum.inl ∘ (Fin.elim0 : Fin 0 → Set.Iio b))
            (OrdSum.inr ∘ Fin.append (OrdSum.inl ∘ (fun _ : Fin 1 => ()))
              (OrdSum.inr ∘ (Fin.elim0 : Fin 0 → Set.Iio (δ - (b + 1)))))) ∘ σ =
          Fin.snoc Fin.elim0 ⟨b, hb⟩ := by
        funext i; fin_cases i
        simp only [Function.comp_apply, σ, Fin.append_right, Fin.append_left]
        rfl
      rwa [eq1, eq2] at hRe
    exact ⟨step h, fun b => let ⟨a, ha⟩ := step (ordModEquiv_symm h) b; ⟨a, ef_symm ha⟩⟩

/-! ### 4. Interval decomposition and Full G32 Pure-Order Obstruction Theorem -/

/-- Order isomorphism on `OrdSum` induced by componentwise order isomorphisms. -/
def ordSumCongr {α₁ α₂ β₁ β₂ : Type*}
    [LinearOrder α₁] [LinearOrder α₂] [LinearOrder β₁] [LinearOrder β₂]
    (e₁ : α₁ ≃o β₁) (e₂ : α₂ ≃o β₂) : OrdSum α₁ α₂ ≃o OrdSum β₁ β₂ where
  toFun x := match x with
    | OrdSum.inl a => OrdSum.inl (e₁ a)
    | OrdSum.inr b => OrdSum.inr (e₂ b)
  invFun y := match y with
    | OrdSum.inl a => OrdSum.inl (e₁.symm a)
    | OrdSum.inr b => OrdSum.inr (e₂.symm b)
  left_inv x := by cases x <;> simp
  right_inv y := by cases y <;> simp
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp [LE.le, e₁.le_iff_le, e₂.le_iff_le]

/-- Split any linear order at a threshold `c` into `{z // z < c} ⊕ₗ {z // c ≤ z}`. -/
noncomputable def cutIso {α : Type*} [LinearOrder α] (c : α) :
    α ≃o OrdSum {z : α // z < c} {z : α // c ≤ z} where
  toFun z := if h : z < c then OrdSum.inl ⟨z, h⟩ else OrdSum.inr ⟨z, le_of_not_gt h⟩
  invFun y := match y with | OrdSum.inl z => z.val | OrdSum.inr z => z.val
  left_inv z := by
    by_cases h : z < c <;> simp [h]
  right_inv y := by
    cases y with
    | inl z => simp [z.prop]
    | inr z => simp [not_lt.mpr z.prop]
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk]
    split_ifs with hx hy hy'
    · rfl
    · constructor
      · intro _; exact hx.le.trans (le_of_not_gt hy)
      · intro _; exact trivial
    · constructor
      · intro h; exact False.elim h
      · intro h; exact False.elim ((le_of_not_gt hx).not_gt (h.trans_lt hy'))
    · rfl

/-- Shift isomorphism `{z : {w : Points κ // u ≤ w} // z < t} ≃o Set.Iio (t - u)`. -/
noncomputable def shiftIcoIso {κ : Ordinal.{0}} {u t : Points κ} (hut : u ≤ t) :
    {z : {w : Points κ // u ≤ w} // z < ⟨t, hut⟩} ≃o Set.Iio (t.val - u.val) where
  toFun z := ⟨z.val.val.val - u.val,
    ord_sub_lt_sub z.val.prop z.prop⟩
  invFun x := ⟨⟨⟨u.val + x.val, by
    have hlt : u.val + x.val < t.val := by
      calc u.val + x.val < u.val + (t.val - u.val) := (add_lt_add_iff_left u.val).mpr x.prop
        _ = t.val := Ordinal.add_sub_cancel_of_le hut
    exact hlt.trans t.prop⟩, show u.val ≤ u.val + x.val from le_self_add⟩, by
    change u.val + x.val < t.val
    calc u.val + x.val < u.val + (t.val - u.val) := (add_lt_add_iff_left u.val).mpr x.prop
      _ = t.val := Ordinal.add_sub_cancel_of_le hut⟩
  left_inv z := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact Ordinal.add_sub_cancel_of_le z.val.prop
  right_inv x := by
    apply Subtype.ext
    exact Ordinal.add_sub_cancel u.val x.val
  map_rel_iff' := by
    intro x y
    change x.val.val.val - u.val ≤ y.val.val.val - u.val ↔ x.val.val.val ≤ y.val.val.val
    constructor
    · intro h
      calc x.val.val.val = u.val + (x.val.val.val - u.val) :=
            (Ordinal.add_sub_cancel_of_le x.val.prop).symm
        _ ≤ u.val + (y.val.val.val - u.val) := (add_le_add_iff_left u.val).mpr h
        _ = y.val.val.val := Ordinal.add_sub_cancel_of_le y.val.prop
    · intro h
      exact ord_sub_le_sub x.val.prop h

private theorem sub_sub_succ_eq {a b c : Ordinal.{0}} (hab : a ≤ b) (hbc : b < c) :
    (c - a) - ((b - a) + 1) = c - (b + 1) := by
  have h1 : (b + 1) + (c - (b + 1)) = c := Ordinal.add_sub_cancel_of_le (Order.add_one_le_iff.mpr hbc)
  have h2 : a + ((b - a) + 1 + (c - (b + 1))) = a + (c - a) := by
    rw [← add_assoc, ← add_assoc, Ordinal.add_sub_cancel_of_le hab, h1,
      Ordinal.add_sub_cancel_of_le (hab.trans hbc.le)]
  have h3 : (b - a) + 1 + (c - (b + 1)) = c - a := add_left_cancel h2
  conv_lhs => rw [← h3]
  exact Ordinal.add_sub_cancel ((b - a) + 1) (c - (b + 1))

/-- Combined order isomorphism decomposing `Points κ` into the outer regions `{z // z < u}` and
`{z // t ≤ z}` plus the five inner pieces `[u, x)`, `{x}`, `(x, y)`, `{y}`, `(y, t)`. -/
noncomputable def tripleDecompIso {κ : Ordinal.{0}} {u x y t : Points κ}
    (hux : u < x) (hxy : x < y) (hyt : y < t) :
    Points κ ≃o
      OrdSum {z : Points κ // z < u}
        (OrdSum
          (OrdSum (Set.Iio (x.val - u.val))
            (OrdSum Unit
              (OrdSum (Set.Iio (y.val - (x.val + 1)))
                (OrdSum Unit (Set.Iio (t.val - (y.val + 1)))))))
          {z : Points κ // t ≤ z}) :=
  let hut : u ≤ t := (hux.trans (hxy.trans hyt)).le
  let e1 : Points κ ≃o OrdSum {z : Points κ // z < u} {z : Points κ // u ≤ z} := cutIso u
  let e2 : {z : Points κ // u ≤ z} ≃o
      OrdSum {z : {w : Points κ // u ≤ w} // z < ⟨t, hut⟩}
             {z : {w : Points κ // u ≤ w} // ⟨t, hut⟩ ≤ z} := cutIso (⟨t, hut⟩ : {w : Points κ // u ≤ w})
  let eRight : {z : {w : Points κ // u ≤ w} // ⟨t, hut⟩ ≤ z} ≃o {z : Points κ // t ≤ z} :=
    { toFun := fun z => ⟨z.val.val, z.prop⟩
      invFun := fun z => ⟨⟨z.val, hut.trans z.prop⟩, z.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := fun {_ _} => Iff.rfl }
  let hx_lt : x.val - u.val < t.val - u.val :=
    ord_sub_lt_sub hux.le (hxy.trans hyt)
  let eMid1 := iioSplitIso hx_lt
  have hsub1 : (t.val - u.val) - ((x.val - u.val) + 1) = t.val - (x.val + 1) :=
    sub_sub_succ_eq hux.le (hxy.trans hyt)
  let hy_lt : y.val - (x.val + 1) < t.val - (x.val + 1) :=
    ord_sub_lt_sub (Order.add_one_le_iff.mpr hxy) hyt
  let eMid2 := iioSplitIso hy_lt
  have hsub2 : (t.val - (x.val + 1)) - ((y.val - (x.val + 1)) + 1) = t.val - (y.val + 1) :=
    sub_sub_succ_eq (Order.add_one_le_iff.mpr hxy) hyt
  let eCast1 : Set.Iio ((t.val - u.val) - ((x.val - u.val) + 1)) ≃o Set.Iio (t.val - (x.val + 1)) :=
    OrderIso.setCongr _ _ (by rw [hsub1])
  let eCast2 : Set.Iio ((t.val - (x.val + 1)) - ((y.val - (x.val + 1)) + 1)) ≃o
      Set.Iio (t.val - (y.val + 1)) :=
    OrderIso.setCongr _ _ (by rw [hsub2])
  let eMid : Set.Iio (t.val - u.val) ≃o
      OrdSum (Set.Iio (x.val - u.val))
        (OrdSum Unit
          (OrdSum (Set.Iio (y.val - (x.val + 1)))
            (OrdSum Unit (Set.Iio (t.val - (y.val + 1)))))) :=
    eMid1.trans (ordSumCongr (OrderIso.refl _)
      (ordSumCongr (OrderIso.refl _)
        (eCast1.trans (eMid2.trans (ordSumCongr (OrderIso.refl _)
          (ordSumCongr (OrderIso.refl _) eCast2))))))
  e1.trans (ordSumCongr (OrderIso.refl _)
    (e2.trans (ordSumCongr ((shiftIcoIso hut).trans eMid) eRight)))

private theorem tripleDecompIso_symm_inl {κ : Ordinal.{0}} {u x y t : Points κ}
    (hux : u < x) (hxy : x < y) (hyt : y < t) (z : {w : Points κ // w < u}) :
    (tripleDecompIso hux hxy hyt).symm (OrdSum.inl z) = z.val := by
  simp [tripleDecompIso, cutIso, ordSumCongr]

private theorem tripleDecompIso_symm_right {κ : Ordinal.{0}} {u x y t : Points κ}
    (hux : u < x) (hxy : x < y) (hyt : y < t) (z : {w : Points κ // t ≤ w}) :
    (tripleDecompIso hux hxy hyt).symm (OrdSum.inr (OrdSum.inr z)) = z.val := by
  simp [tripleDecompIso, cutIso, ordSumCongr]

private theorem tripleDecompIso_symm_x {κ : Ordinal.{0}} {u x y t : Points κ}
    (hux : u < x) (hxy : x < y) (hyt : y < t) :
    (tripleDecompIso hux hxy hyt).symm
      (OrdSum.inr (OrdSum.inl (OrdSum.inr (OrdSum.inl ())))) = x := by
  apply Subtype.ext
  simp [tripleDecompIso, cutIso, ordSumCongr, shiftIcoIso, iioSplitIso,
    Ordinal.add_sub_cancel_of_le hux.le]

private theorem tripleDecompIso_symm_y {κ : Ordinal.{0}} {u x y t : Points κ}
    (hux : u < x) (hxy : x < y) (hyt : y < t) :
    (tripleDecompIso hux hxy hyt).symm
      (OrdSum.inr (OrdSum.inl (OrdSum.inr (OrdSum.inr (OrdSum.inr (OrdSum.inl ())))))) = y := by
  apply Subtype.ext
  simp [tripleDecompIso, cutIso, ordSumCongr, shiftIcoIso, iioSplitIso, OrderIso.setCongr]
  rw [← add_assoc, ← add_assoc, Ordinal.add_sub_cancel_of_le hux.le,
    Ordinal.add_sub_cancel_of_le (Order.add_one_le_iff.mpr hxy)]

/-- If `u < x < y < t`, `u < x' < y' < t`, all parameters avoid `[u, t)`, and the three open
intervals `[u, x) / [u, x')`, `(x, y) / (x', y')`, `(y, t) / (y', t)` satisfy `OrdModEquiv k`,
then `(params, x, y, t)` and `(params, x', y', t)` are `k`-EF-equivalent in `Points κ`. -/
theorem ef_triple_replace {κ : Ordinal.{0}} {p k : ℕ}
    (params : Fin p → Points κ) {u x y x' y' t : Points κ}
    (hux : u < x) (hxy : x < y) (hyt : y < t)
    (hux' : u < x') (hxy' : x' < y') (hyt' : y' < t)
    (hpar : ∀ i : Fin p, params i < u ∨ t ≤ params i)
    (h1 : OrdModEquiv k (x.val - u.val) (x'.val - u.val))
    (h2 : y.val - (x.val + 1) = y'.val - (x'.val + 1))
    (h3 : OrdModEquiv k (t.val - (y.val + 1)) (t.val - (y'.val + 1))) :
    EFEquiv k (Fin.append params ![x, y, t]) (Fin.append params ![x', y', t]) := by
  let e := tripleDecompIso hux hxy hyt
  let e' := tripleDecompIso hux' hxy' hyt'
  -- Collect parameters in the left region (< u) and right region (≥ t)
  let leftIdx : List (Fin p) := (List.finRange p).filter (fun i => decide (params i < u))
  let rightIdx : List (Fin p) := (List.finRange p).filter (fun i => decide (t ≤ params i))
  let fL : Fin leftIdx.length → {z : Points κ // z < u} := fun j =>
    ⟨params (leftIdx.get j), of_decide_eq_true (List.mem_filter.mp (List.get_mem leftIdx j)).2⟩
  let fR : Fin (rightIdx.length + 1) → {z : Points κ // t ≤ z} :=
    Fin.snoc (fun j => ⟨params (rightIdx.get j),
      of_decide_eq_true (List.mem_filter.mp (List.get_mem rightIdx j)).2⟩) ⟨t, le_rfl⟩
  have hEF_L : EFEquiv k fL fL := ef_of_orderIso (OrderIso.refl _) k fL
  have hEF_R : EFEquiv k fR fR := ef_of_orderIso (OrderIso.refl _) k fR
  have hEF_1 : EFEquiv k (Fin.elim0 : Fin 0 → Set.Iio (x.val - u.val))
      (Fin.elim0 : Fin 0 → Set.Iio (x'.val - u.val)) := ef_ordinal_mod_omega_pow k h1
  have hEF_2 : EFEquiv k (Fin.elim0 : Fin 0 → Set.Iio (y.val - (x.val + 1)))
      (Fin.elim0 : Fin 0 → Set.Iio (y'.val - (x'.val + 1))) :=
    ef_ordinal_mod_omega_pow k (h2 ▸ ordModEquiv_refl k _)
  have hEF_3 : EFEquiv k (Fin.elim0 : Fin 0 → Set.Iio (t.val - (y.val + 1)))
      (Fin.elim0 : Fin 0 → Set.Iio (t.val - (y'.val + 1))) := ef_ordinal_mod_omega_pow k h3
  have hEF_U : EFEquiv k (fun _ : Fin 1 => ()) (fun _ : Fin 1 => ()) :=
    ef_of_orderIso (OrderIso.refl Unit) k (fun _ => ())
  have hEF_Mid := ef_ordSum hEF_1 (ef_ordSum hEF_U (ef_ordSum hEF_2 (ef_ordSum hEF_U hEF_3)))
  have hEF_All := ef_ordSum hEF_L (ef_ordSum hEF_Mid hEF_R)
  have hEF_Pts := ef_map_orderIso e.symm e'.symm hEF_All
  -- Every target element in `Fin.append params ![x, y, t]` is hit by some index in `hEF_All`
  -- Build the reindexing map `σ : Fin (p + 3) → Fin (leftIdx.length + ((0 + (1 + (0 + (1 + 0)))) + (rightIdx.length + 1)))`
  let N := leftIdx.length + ((0 + (1 + (0 + (1 + 0)))) + (rightIdx.length + 1))
  let idxX : Fin N := Fin.natAdd leftIdx.length (Fin.castAdd (rightIdx.length + 1)
    (Fin.natAdd 0 (Fin.castAdd (0 + (1 + 0)) ⟨0, by decide⟩)))
  let idxY : Fin N := Fin.natAdd leftIdx.length (Fin.castAdd (rightIdx.length + 1)
    (Fin.natAdd 0 (Fin.natAdd 1 (Fin.natAdd 0 (Fin.castAdd 0 ⟨0, by decide⟩)))))
  let idxT : Fin N := Fin.natAdd leftIdx.length (Fin.natAdd (0 + (1 + (0 + (1 + 0))))
    (Fin.last rightIdx.length))
  have hmemL : ∀ i : Fin p, params i < u → ∃ j : Fin leftIdx.length, leftIdx.get j = i := by
    intro i hi
    have hm : i ∈ leftIdx := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩
    exact List.mem_iff_get.mp hm
  have hmemR : ∀ i : Fin p, t ≤ params i → ∃ j : Fin rightIdx.length, rightIdx.get j = i := by
    intro i hi
    have hm : i ∈ rightIdx := List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩
    exact List.mem_iff_get.mp hm
  let σ : Fin (p + 3) → Fin N :=
    Fin.addCases
      (fun i =>
        if hi : params i < u then Fin.castAdd _ (hmemL i hi).choose
        else Fin.natAdd leftIdx.length (Fin.natAdd (0 + (1 + (0 + (1 + 0))))
          ((hmemR i ((hpar i).resolve_left hi)).choose.castSucc)))
      (fun j => match j with
        | ⟨0, _⟩ => idxX
        | ⟨1, _⟩ => idxY
        | ⟨2, _⟩ => idxT)
  have hval_eval : ∀ {x₀ y₀ : Points κ} (hux₀ : u < x₀) (hxy₀ : x₀ < y₀) (hyt₀ : y₀ < t),
      let e₀ := tripleDecompIso hux₀ hxy₀ hyt₀
      (e₀.symm ∘
        Fin.append (OrdSum.inl ∘ fL)
          (OrdSum.inr ∘
            Fin.append
              (OrdSum.inl ∘
                Fin.append (OrdSum.inl ∘ (Fin.elim0 : Fin 0 → Set.Iio (x₀.val - u.val)))
                  (OrdSum.inr ∘
                    Fin.append (OrdSum.inl ∘ (fun _ : Fin 1 => ()))
                      (OrdSum.inr ∘
                        Fin.append (OrdSum.inl ∘ (Fin.elim0 : Fin 0 → Set.Iio (y₀.val - (x₀.val + 1))))
                          (OrdSum.inr ∘
                            Fin.append (OrdSum.inl ∘ (fun _ : Fin 1 => ()))
                              (OrdSum.inr ∘ (Fin.elim0 : Fin 0 → Set.Iio (t.val - (y₀.val + 1))))))))
              (OrdSum.inr ∘ fR))) ∘ σ =
      Fin.append params ![x₀, y₀, t] := by
    intro x₀ y₀ hux₀ hxy₀ hyt₀ e₀
    funext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · simp only [Function.comp_apply, σ, Fin.addCases_left, Fin.append_left]
      split_ifs with hi
      · simp only [Fin.append_left, Function.comp_apply, fL, (hmemL i₁ hi).choose_spec]
        exact tripleDecompIso_symm_inl hux₀ hxy₀ hyt₀ _
      · simp only [Fin.append_right, Function.comp_apply, fR, Fin.snoc_castSucc,
          (hmemR i₁ ((hpar i₁).resolve_left hi)).choose_spec]
        exact tripleDecompIso_symm_right hux₀ hxy₀ hyt₀ _
    · fin_cases i₂
      · -- x₀
        simp only [Function.comp_apply, σ, Fin.addCases_right, Fin.append_right, idxX,
          Fin.append_left]
        exact tripleDecompIso_symm_x hux₀ hxy₀ hyt₀
      · -- y₀
        simp only [Function.comp_apply, σ, Fin.addCases_right, Fin.append_right, idxY,
          Fin.append_left]
        exact tripleDecompIso_symm_y hux₀ hxy₀ hyt₀
      · -- t
        simp only [Function.comp_apply, σ, Fin.addCases_right, Fin.append_right, idxT,
          fR, Fin.snoc_last]
        exact tripleDecompIso_symm_right hux₀ hxy₀ hyt₀ _
  have hRe := ef_reindex σ hEF_Pts
  rw [hval_eval hux hxy hyt, hval_eval hux' hxy' hyt'] at hRe
  exact hRe

/-- From a `twoLeaf` certificate, for any `q < (θ 3).val` there exist `x < y < θ 3` with
`q < x.val` and cofinal step-1 tops below `θ 3` (hence `Gap x.val (ω^ω)`). -/
theorem twoLeaf_cofinal_pair {κ : Ordinal.{0}} (S : CleanRows.Sys (Points κ))
    {θ : ℕ → Points κ} (cert : CleanRows.Cert S twoLeaf θ) {q : Ordinal.{0}}
    (hq : q < (θ 3).val) :
    ∃ x y : Points κ, q < x.val ∧ x < y ∧ y < θ 3 ∧
      ∀ z : Points κ, z < θ 3 → ∃ t, z < t ∧ t < θ 3 ∧ S.Act [x, y, t] 1 := by
  have A : S.Act [θ 3, θ 4, θ 5] 1 :=
    (cert.rows ([0, 1, 2, 3, 4, 5], 3) (by simp [twoLeaf, base])).2 3 4 5 rfl
  have B : S.Act [θ 3, θ 5, θ 6] 1 :=
    (cert.rows ([0, 1, 2, 3, 5, 6], 3) (by simp [twoLeaf, base])).2 3 5 6 rfl
  have m (i j : ℕ) (ij : i < j) (hj : j ≤ 6) :=
    cert.mono i j ij (by simpa [twoLeaf, base] using hj)
  have u := m 3 4 (by decide) (by decide)
  have v := m 4 5 (by decide) (by decide)
  have w := m 5 6 (by decide) (by decide)
  let Q : Points κ := ⟨q, hq.trans (θ 3).prop⟩
  let F : Finset (Points κ) := {Q, θ 3, θ 4, θ 5}
  obtain ⟨h, hm, fix, pin, preserve⟩ := S.reflect [θ 3, θ 5] (θ 6) 1 B F (by
    intro z hz
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hq.trans (u.trans (v.trans w))
    · exact u.trans (v.trans w)
    · exact v.trans w
    · exact w)
  have Qfix : h Q = Q := fix Q (by simp [F]) (by simp; exact ⟨hq, hq.trans (u.trans v)⟩)
  have tfix : h (θ 5) = θ 3 := pin 0 (θ 3) (θ 5) rfl rfl (by simp [F])
  have left : Q < h (θ 3) := by
    simpa [Qfix] using hm Q (by simp [F]) (θ 3) (by simp [F]) hq
  have mid : h (θ 3) < h (θ 4) := hm _ (by simp [F]) _ (by simp [F]) u
  have right : h (θ 4) < θ 3 := by
    simpa [tfix] using hm _ (by simp [F]) _ (by simp [F]) v
  have sn : S.Act [h (θ 3), h (θ 4), θ 3] 1 := by
    have act := preserve _ _ A (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [F])
    simpa [tfix] using act
  exact ⟨h (θ 3), h (θ 4), left, mid, right, clone_top S u v right A sn mid⟩

/-- **G32 Pure-Order Obstruction Theorem (`I1-G32-PURE-ORDER-OBSTRUCTION.md`, Component 9)**:
No `CleanRows.Sys (Points κ)` whose step-one triple predicate `S.Act [x, y, t] 1` is defined
by a single first-order formula in the language of pure order `{<, =}` with finitely many
ordinal parameters can certify `twoLeaf` (regardless of how large `κ` is or how nontriple
facts are defined). -/
theorem no_pureOrder_sys_certifies_twoLeaf {κ : Ordinal.{0}} (S : CleanRows.Sys (Points κ))
    {p : ℕ} (φ : OrderFormula (p + 3)) (params : Fin p → Points κ)
    (hdef : ∀ x y t : Points κ, S.Act [x, y, t] 1 ↔ φ.eval (Fin.append params ![x, y, t]))
    (θ : ℕ → Points κ) :
    ¬ CleanRows.Cert S twoLeaf θ := by
  intro cert
  let a : Points κ := θ 3
  have ha_gap : Gap a.val (ω ^ ((ω : Ordinal) + 1)) := twoLeaf_gap S cert
  let q : ℕ := φ.qRank
  let ϑ : Ordinal.{0} := ω ^ (q : Ordinal)
  have hϑ_pos : 0 < ϑ := opow_pos _ omega0_pos
  have hϑ_lt : ϑ < ω ^ (ω : Ordinal) :=
    (isNormal_opow one_lt_omega0).strictMono (natCast_lt_omega0 q)
  have ha_pos : 0 < a.val :=
    (show (0 : Ordinal) ≤ (θ 0).val from zero_le).trans_lt (cert.mono 0 3 (by decide) (by decide))
  -- Choose `u < a` strictly above every parameter `< a`
  let belowA : Finset (Fin p) := Finset.univ.filter (fun i => params i < a)
  let uVal : Ordinal.{0} := belowA.sup (fun i => (params i).val + 1)
  have hu_lt_a : uVal < a.val := by
    have ha_lim : ∀ w < a.val, w + 1 < a.val := fun w hw => by
      have h1 : (1 : Ordinal) < ω ^ ((ω : Ordinal) + 1) :=
        one_lt_omega0.trans (by
          simpa using (isNormal_opow one_lt_omega0).strictMono
            (one_lt_omega0.trans (lt_add_one ω)))
      exact ((add_lt_add_iff_left w).mpr h1).trans_le (ha_gap w hw)
    rw [Finset.sup_lt_iff ha_pos]
    intro i hi
    exact ha_lim (params i).val (Finset.mem_filter.mp hi).2
  let u : Points κ := ⟨uVal, hu_lt_a.trans a.prop⟩
  have hpar_avoid : ∀ i : Fin p, params i < u ∨ a ≤ params i := by
    intro i
    by_cases hi : params i < a
    · left
      have hmem : i ∈ belowA := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      exact (lt_add_one (params i).val).trans_le (Finset.le_sup (f := fun j => (params j).val + 1) hmem)
    · exact Or.inr (le_of_not_gt hi)
  -- Obtain a cofinal pair `u < x < y < a` with `Gap x.val (ω^ω)`
  obtain ⟨x, y, hux_val, hxy, hya, hcof⟩ := twoLeaf_cofinal_pair S cert hu_lt_a
  have hux : u < x := hux_val
  have hx_gap : Gap x.val (ω ^ (ω : Ordinal)) := gap_of_cofinal_tops S hxy hya hcof
  -- Define `x' = u + ϑ < x` and `y' = x' + (y - x) ≤ y < a`
  have hx'_lt_x : u.val + ϑ < x.val :=
    ((add_lt_add_iff_left u.val).mpr hϑ_lt).trans_le (hx_gap u.val hux)
  let x' : Points κ := ⟨u.val + ϑ, (hx'_lt_x.trans (hxy.trans hya)).trans a.prop⟩
  have hux' : u < x' := lt_add_of_pos_right u.val hϑ_pos
  let σ : Ordinal.{0} := y.val - x.val
  have hσ_pos : 0 < σ := ord_sub_pos hxy
  have hx_add_σ : x.val + σ = y.val := Ordinal.add_sub_cancel_of_le hxy.le
  have hy'_le_y : x'.val + σ ≤ y.val := by
    rw [← hx_add_σ]
    exact add_le_add_left hx'_lt_x.le σ
  let y' : Points κ := ⟨x'.val + σ, (hy'_le_y.trans_lt hya).trans a.prop⟩
  have hxy' : x' < y' := lt_add_of_pos_right x'.val hσ_pos
  have hy'a : y' < a := hy'_le_y.trans_lt hya
  -- Check `OrdModEquiv q (x - u) (x' - u)`
  have h1 : OrdModEquiv q (x.val - u.val) (x'.val - u.val) := by
    have hx'_sub : x'.val - u.val = ϑ := Ordinal.add_sub_cancel u.val ϑ
    have hx_sub_ge : ϑ ≤ x.val - u.val := by
      have hle : u.val + ϑ ≤ u.val + (x.val - u.val) := by
        rw [Ordinal.add_sub_cancel_of_le hux.le]; exact hx'_lt_x.le
      exact (add_le_add_iff_left u.val).mp hle
    have hx_sub_mod : (x.val - u.val) % ϑ = 0 := by
      by_contra hne
      have hpos : 0 < (x.val - u.val) % ϑ := pos_iff_ne_zero.mpr hne
      let s := u.val + ϑ * ((x.val - u.val) / ϑ)
      have hs_lt_x : s < x.val := by
        have h1 : s + (x.val - u.val) % ϑ = x.val := by
          rw [add_assoc, Ordinal.div_add_mod, Ordinal.add_sub_cancel_of_le hux.le]
        rw [← h1]
        exact lt_add_of_pos_right s hpos
      have hs_gap : s + ω ^ (ω : Ordinal) ≤ x.val := hx_gap s hs_lt_x
      have hx_lt : x.val < s + ω ^ (ω : Ordinal) := by
        have h1 : s + (x.val - u.val) % ϑ = x.val := by
          rw [add_assoc, Ordinal.div_add_mod, Ordinal.add_sub_cancel_of_le hux.le]
        rw [← h1]
        exact (add_lt_add_iff_left s).mpr ((Ordinal.mod_lt _ hϑ_pos.ne').trans hϑ_lt)
      exact hs_gap.not_gt hx_lt
    refine Or.inr ⟨hx_sub_ge, hx'_sub.symm.le, ?_⟩
    rw [hx'_sub, Ordinal.mod_self, hx_sub_mod]
  -- Check `y - (x + 1) = y' - (x' + 1)`
  have h2 : y.val - (x.val + 1) = y'.val - (x'.val + 1) := by
    have hσ_ge : 1 ≤ σ := ord_one_le_of_pos hσ_pos
    have hA : (x.val + 1) + (σ - 1) = y.val := by
      rw [add_assoc, Ordinal.add_sub_cancel_of_le hσ_ge, hx_add_σ]
    have hB : (x'.val + 1) + (σ - 1) = y'.val := by
      rw [add_assoc, Ordinal.add_sub_cancel_of_le hσ_ge]
    have eA : y.val - (x.val + 1) = σ - 1 := by
      conv_lhs => rw [← hA]; exact Ordinal.add_sub_cancel (x.val + 1) (σ - 1)
    have eB : y'.val - (x'.val + 1) = σ - 1 := by
      conv_lhs => rw [← hB]; exact Ordinal.add_sub_cancel (x'.val + 1) (σ - 1)
    exact eA.trans eB.symm
  -- Transfer cofinal tops from `(x, y)` to `(x', y')`
  have hcof' : ∀ z : Points κ, z < a → ∃ t, z < t ∧ t < a ∧ S.Act [x', y', t] 1 := by
    intro z hz
    have hyt_bound : y.val + 1 + ϑ < a.val := by
      have h1 : 1 + ϑ < ω ^ ((ω : Ordinal) + 1) := by
        have hlt1 : (1 : Ordinal) < ω ^ ((ω : Ordinal) + 1) :=
          one_lt_omega0.trans (by
            simpa using (isNormal_opow one_lt_omega0).strictMono
              (one_lt_omega0.trans (lt_add_one ω)))
        have hlt2 : ϑ < ω ^ ((ω : Ordinal) + 1) :=
          hϑ_lt.trans ((isNormal_opow one_lt_omega0).strictMono (lt_add_one ω))
        exact (isPrincipal_add_omega0_opow _) hlt1 hlt2
      rw [add_assoc]
      exact ((add_lt_add_iff_left y.val).mpr h1).trans_le (ha_gap y.val hya)
    let z' : Points κ := ⟨max z.val (y.val + 1 + ϑ),
      (max_lt (show z.val < a.val from hz) hyt_bound).trans a.prop⟩
    have hz'a : z' < a := max_lt (show z.val < a.val from hz) hyt_bound
    obtain ⟨t, hz't, hta, hact⟩ := hcof z' hz'a
    have hzt : z < t := (le_max_left z.val _).trans_lt hz't
    have hy1ϑ_lt_t : y.val + 1 + ϑ < t.val := (le_max_right z.val _).trans_lt hz't
    have hyt : y < t := ((lt_add_one y.val).trans (lt_add_of_pos_right _ hϑ_pos)).trans hy1ϑ_lt_t
    have hy't : y' < t := hy'_le_y.trans_lt hyt
    have hpar_t : ∀ i : Fin p, params i < u ∨ t ≤ params i := fun i =>
      (hpar_avoid i).imp_right (fun h => hta.le.trans h)
    -- Check `OrdModEquiv q (t - (y + 1)) (t - (y' + 1))`
    have hmod_sub : ∀ {w : Ordinal.{0}}, w + ϑ ≤ t.val →
        ϑ ≤ t.val - w ∧ (t.val - w) % ϑ = t.val % ϑ := by
      intro w hw
      have hw_le : w ≤ t.val := le_self_add.trans hw
      have hge : ϑ ≤ t.val - w := by
        have hle : w + ϑ ≤ w + (t.val - w) := by
          rw [Ordinal.add_sub_cancel_of_le hw_le]; exact hw
        exact (add_le_add_iff_left w).mp hle
      let d := t.val - w
      have hd_q : 1 ≤ d / ϑ :=
        (Ordinal.mul_le_iff_le_div hϑ_pos.ne').mp (by rw [mul_one]; exact hge)
      have hd_r : d % ϑ < ϑ := Ordinal.mod_lt d hϑ_pos.ne'
      have ht_eq : w + ϑ * (d / ϑ) + d % ϑ = t.val := by
        rw [add_assoc, Ordinal.div_add_mod d ϑ, Ordinal.add_sub_cancel_of_le hw_le]
      refine ⟨hge, ?_⟩
      conv_rhs => rw [← ht_eq]
      exact (add_mul_omega_opow_mod hd_q hd_r).symm
    have h3y := hmod_sub hy1ϑ_lt_t.le
    have hy'1ϑ_le_t : y'.val + 1 + ϑ ≤ t.val :=
      (add_le_add_left (add_le_add_left hy'_le_y 1) ϑ).trans hy1ϑ_lt_t.le
    have h3y' := hmod_sub hy'1ϑ_le_t
    have h3 : OrdModEquiv q (t.val - (y.val + 1)) (t.val - (y'.val + 1)) :=
      Or.inr ⟨h3y.1, h3y'.1, h3y.2.trans h3y'.2.symm⟩
    have hef := ef_triple_replace params hux hxy hyt hux' hxy' hy't hpar_t h1 h2 h3
    have hact' : S.Act [x', y', t] 1 := by
      rw [hdef] at hact ⊢
      exact (ef_preserves_eval φ hef).mp hact
    exact ⟨t, hzt, hta, hact'⟩
  -- `x'` now has `Gap x'.val (ω^ω)`, contradicting `x'.val = u.val + ϑ < u.val + ω^ω`
  have hx'_gap : Gap x'.val (ω ^ (ω : Ordinal)) := gap_of_cofinal_tops S hxy' hy'a hcof'
  have hcontra : u.val + ω ^ (ω : Ordinal) ≤ u.val + ϑ := hx'_gap u.val hux'
  exact ((add_lt_add_iff_left u.val).mpr hϑ_lt).not_ge hcontra

/-! ### 5. `R1Calculator` checks below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def noteOne : ONote := .oadd .zero 1 .zero
private def noteTwo : ONote := .oadd .zero 2 .zero
private def noteThree : ONote := .oadd .zero 3 .zero
private def noteOmega : ONote := .oadd noteOne 1 .zero
private def noteOmegaPlusOne : ONote := .oadd noteOne 1 noteOne
private def noteOmegaSq : ONote := .oadd noteTwo 1 .zero
private def noteOmegaSqPlusTwo : ONote := .oadd noteTwo 1 noteTwo
private def noteOmegaSqPlusThree : ONote := .oadd noteTwo 1 noteThree
private def noteOmegaPowOmega : ONote := .oadd noteOmega 1 .zero
private def noteOmegaPowOmegaPlusOmegaPlusOne : ONote := .oadd noteOmega 1 noteOmegaPlusOne
private def noteOmegaPowOmegaPlusOmegaPlusTwo : ONote :=
  .oadd noteOmega 1 (.oadd noteOne 1 noteTwo)
private def noteOmegaPowOmegaPlusOne : ONote := .oadd noteOmegaPlusOne 1 .zero
private def noteOmegaPowOmegaPlusOneEnd : ONote :=
  .oadd noteOmegaPlusOne 1 (.oadd noteOne 1 noteTwo)
private def noteOmegaPowOmegaPlusOneOver : ONote :=
  .oadd noteOmegaPlusOne 1 (.oadd noteOne 1 noteThree)

/-- `endpoint (ω²) = ω² + 2`, `intervalCheck (ω²) (ω² + 2) = true`, `intervalCheck (ω²) (ω² + 3) = false`. -/
theorem r1check_omegaSq :
    endpoint noteOmegaSq = noteOmegaSqPlusTwo ∧
    intervalCheck ⟨noteOmegaSq, by decide⟩ ⟨noteOmegaSqPlusTwo, by decide⟩ = true ∧
    intervalCheck ⟨noteOmegaSq, by decide⟩ ⟨noteOmegaSqPlusThree, by decide⟩ = false := by
  decide

/-- `endpoint (ω^ω) = ω^ω + ω + 1`, matching the `Gap x (ω^ω)` scale. -/
theorem r1check_omegaPowOmega :
    endpoint noteOmegaPowOmega = noteOmegaPowOmegaPlusOmegaPlusOne ∧
    intervalCheck ⟨noteOmegaPowOmega, by decide⟩ ⟨noteOmegaPowOmegaPlusOmegaPlusOne, by decide⟩ = true ∧
    intervalCheck ⟨noteOmegaPowOmega, by decide⟩ ⟨noteOmegaPowOmegaPlusOmegaPlusTwo, by decide⟩ = false := by
  decide

/-- `endpoint (ω^(ω+1)) = ω^(ω+1) + ω + 2`, matching the `Gap (θ 3) (ω^(ω+1))` scale. -/
theorem r1check_omegaPowOmegaPlusOne :
    endpoint noteOmegaPowOmegaPlusOne = noteOmegaPowOmegaPlusOneEnd ∧
    intervalCheck ⟨noteOmegaPowOmegaPlusOne, by decide⟩ ⟨noteOmegaPowOmegaPlusOneEnd, by decide⟩ = true ∧
    intervalCheck ⟨noteOmegaPowOmegaPlusOne, by decide⟩ ⟨noteOmegaPowOmegaPlusOneOver, by decide⟩ = false := by
  decide

end R1Checks

end LogicUnity.CrossRepo.PureOrderTwoLeafObstruction

#print axioms LogicUnity.CrossRepo.PureOrderTwoLeafObstruction.ef_preserves_eval
#print axioms LogicUnity.CrossRepo.PureOrderTwoLeafObstruction.ef_ordSum
#print axioms LogicUnity.CrossRepo.PureOrderTwoLeafObstruction.ef_ordinal_mod_omega_pow
#print axioms LogicUnity.CrossRepo.PureOrderTwoLeafObstruction.ef_triple_replace
#print axioms LogicUnity.CrossRepo.PureOrderTwoLeafObstruction.twoLeaf_cofinal_pair
#print axioms LogicUnity.CrossRepo.PureOrderTwoLeafObstruction.no_pureOrder_sys_certifies_twoLeaf
#print axioms LogicUnity.CrossRepo.PureOrderTwoLeafObstruction.r1check_omegaSq
#print axioms LogicUnity.CrossRepo.PureOrderTwoLeafObstruction.r1check_omegaPowOmega
#print axioms LogicUnity.CrossRepo.PureOrderTwoLeafObstruction.r1check_omegaPowOmegaPlusOne
