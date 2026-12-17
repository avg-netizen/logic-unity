import Mathlib.SetTheory.Ordinal.Exponential
import R1Calculator.Correctness

/-!
# Weiermann & Wilken (2013): Goodstein Sequences up to `|Π¹₁-CA₀|` (`|ID_{<ω}|`)

Unconditional Lean 4 formalization of Andreas Weiermann & Gunnar Wilken (2013),
*Goodstein sequences for prominent ordinals up to the ordinal of `Π¹₁-CA₀`*
(`2013-goodstein-sequences-for-prominent-ordinals-up-to-the-ordinal-of-pi11-mathrmca0.txt`,
§§2–6), with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`),
zero `sorry`, and zero `native_decide`.
-/

namespace LogicUnity.CrossRepo.Wilken2013GoodsteinPi11CA0

open Ordinal
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ## Section 1: Buchholz Tree Ordinals `T_i` and `D_i` (§2, Defs. 2.1, 2.3; Prop. 2.2) -/

/-- One-step strictly positive functor for Buchholz's tree ordinal class `T_i`. -/
inductive TreeStep (Prev : ℕ → Type) (i : ℕ) : Type
  | zero : TreeStep Prev i
  | succ : TreeStep Prev i → TreeStep Prev i
  | lim : (ℕ → TreeStep Prev i) → TreeStep Prev i
  | sup (j : ℕ) (hj : j < i) : (Prev j → TreeStep Prev i) → TreeStep Prev i

/-- Cumulative family storing `T_0, …, T_{n-1}` by structural recursion on `n : ℕ`. -/
def TreeOrdAux : ℕ → (ℕ → Type)
  | 0 => fun _ => PEmpty
  | n + 1 => fun j => if j < n then TreeOrdAux n j else TreeStep (TreeOrdAux n) n

/-- Buchholz's tree ordinal class `T_i` (`i < ω`), Definition 2.1. -/
abbrev TreeOrd (i : ℕ) : Type := TreeStep (TreeOrdAux i) i

lemma treeOrdAux_eq : ∀ {i j : ℕ}, j < i → TreeOrdAux i j = TreeOrd j
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj => by
      simp only [TreeOrdAux]
      by_cases h : j < n
      · rw [if_pos h]; exact treeOrdAux_eq h
      · have hjn : j = n := by omega
        subst hjn
        rw [if_neg h]

/-- Transport between `TreeOrdAux i j` and `TreeOrd j` for `j < i`. -/
def toTree {i j : ℕ} (hj : j < i) (x : TreeOrdAux i j) : TreeOrd j :=
  cast (treeOrdAux_eq hj) x

/-- Transport between `TreeOrd j` and `TreeOrdAux i j` for `j < i`. -/
def fromTree {i j : ℕ} (hj : j < i) (x : TreeOrd j) : TreeOrdAux i j :=
  cast (treeOrdAux_eq hj).symm x

@[simp] lemma toTree_fromTree {i j : ℕ} (hj : j < i) (x : TreeOrd j) :
    toTree hj (fromTree hj x) = x := by
  simp [toTree, fromTree]

@[simp] lemma fromTree_toTree {i j : ℕ} (hj : j < i) (x : TreeOrdAux i j) :
    fromTree hj (toTree hj x) = x := by
  simp [toTree, fromTree]

namespace TreeOrd

/-- Natural number tree ordinal in `T_i`. -/
def ofNat (i : ℕ) : ℕ → TreeOrd i
  | 0 => .zero
  | n + 1 => .succ (ofNat i n)

/-- Cumulative inclusion `T_i ⊆ T_k` for `i ≤ k`. -/
def lift {i k : ℕ} (h : i ≤ k) : TreeOrd i → TreeOrd k
  | .zero => .zero
  | .succ a => .succ (lift h a)
  | .lim f => .lim (fun n => lift h (f n))
  | .sup j hj f =>
      .sup j (lt_of_lt_of_le hj h) (fun x => lift h (f (fromTree hj (toTree (lt_of_lt_of_le hj h) x))))

@[simp] lemma lift_refl {i : ℕ} (h : i ≤ i) (x : TreeOrd i) : lift h x = x := by
  induction x with
  | zero => rfl
  | succ a ih => simp [lift, ih]
  | lim f ih => simp only [lift]; congr 1; funext n; exact ih n
  | sup j hj f ih =>
      simp only [lift, fromTree_toTree]
      congr 1; funext x; exact ih x

lemma lift_comp {i j k : ℕ} (h1 : i ≤ j) (h2 : j ≤ k) (x : TreeOrd i) :
    lift h2 (lift h1 x) = lift (le_trans h1 h2) x := by
  induction x with
  | zero => rfl
  | succ a ih => simp [lift, ih]
  | lim f ih => simp only [lift]; congr 1; funext n; exact ih n
  | sup r hr f ih =>
      simp only [lift, toTree_fromTree]
      congr 1; funext x; exact ih _

lemma lift_ofNat {i k : ℕ} (h : i ≤ k) (n : ℕ) :
    lift h (ofNat i n) = ofNat k n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ofNat, lift, ih]

/-- Ordinal height `‖α‖` of a tree ordinal (Definition 2.1). -/
noncomputable def norm {i : ℕ} : TreeOrd i → O
  | .zero => 0
  | .succ a => norm a + 1
  | .lim f => ⨆ n : ℕ, (norm (f n) + 1)
  | .sup _ _ f => ⨆ x, (norm (f x) + 1)

@[simp] lemma norm_ofNat (i n : ℕ) : norm (ofNat i n) = (n : O) := by
  induction n with
  | zero => simp [ofNat, norm]
  | succ n ih => simp [ofNat, norm, ih]

@[simp] lemma norm_lift {i k : ℕ} (h : i ≤ k) (x : TreeOrd i) :
    norm (lift h x) = norm x := by
  induction x with
  | zero => rfl
  | succ a ih => simp [lift, norm, ih]
  | lim f ih => simp only [lift, norm]; congr 1; funext n; rw [ih n]
  | sup j hj f ih =>
      simp only [lift, norm]
      apply le_antisymm
      · exact Ordinal.iSup_le (fun x => by
          rw [ih _]
          exact Ordinal.le_iSup (fun y => norm (f y) + 1) _)
      · exact Ordinal.iSup_le (fun y => by
          have := Ordinal.le_iSup
            (fun x => norm (lift h (f (fromTree hj (toTree (lt_of_lt_of_le hj h) x)))) + 1)
            (fromTree (lt_of_lt_of_le hj h) (toTree hj y))
          simpa [toTree_fromTree, fromTree_toTree, ih y] using this)

lemma norm_lt_lim {i : ℕ} (f : ℕ → TreeOrd i) (n : ℕ) :
    norm (f n) < norm (.lim f) := by
  simp only [norm]
  exact lt_of_lt_of_le (Order.lt_succ (norm (f n))) (Ordinal.le_iSup (fun m => norm (f m) + 1) n)

lemma norm_lt_sup {i j : ℕ} (hj : j < i) (f : TreeOrdAux i j → TreeOrd i) (x : TreeOrdAux i j) :
    norm (f x) < norm (.sup j hj f) := by
  simp only [norm]
  exact lt_of_lt_of_le (Order.lt_succ (norm (f x))) (Ordinal.le_iSup (fun y => norm (f y) + 1) x)

/-- Tree ordinal addition (Section 2, p. 2). -/
def add {i : ℕ} (a : TreeOrd i) : TreeOrd i → TreeOrd i
  | .zero => a
  | .succ b => .succ (add a b)
  | .lim f => .lim (fun n => add a (f n))
  | .sup j hj f => .sup j hj (fun x => add a (f x))

@[simp] lemma zero_add {i : ℕ} (a : TreeOrd i) : add .zero a = a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [add, ih]
  | lim f ih => simp only [add]; congr 1; funext n; exact ih n
  | sup j hj f ih => simp only [add]; congr 1; funext x; exact ih x

/-- Proposition 2.2(2): Tree ordinal addition is associative. -/
theorem add_assoc {i : ℕ} (a b c : TreeOrd i) :
    add (add a b) c = add a (add b c) := by
  induction c with
  | zero => rfl
  | succ c ih => simp [add, ih]
  | lim f ih => simp only [add]; congr 1; funext n; exact ih n
  | sup j hj f ih => simp only [add]; congr 1; funext x; exact ih x

lemma lift_add {i k : ℕ} (h : i ≤ k) (a b : TreeOrd i) :
    lift h (add a b) = add (lift h a) (lift h b) := by
  induction b with
  | zero => rfl
  | succ b ih => simp [add, lift, ih]
  | lim f ih => simp only [add, lift]; congr 1; funext n; exact ih n
  | sup j hj f ih => simp only [add, lift]; congr 1; funext x; exact ih _

/-- Exact ordinal norm of a sum: `‖a + b‖ = ‖a‖ + ‖b‖`. -/
theorem norm_add {i : ℕ} (a b : TreeOrd i) : norm (add a b) = norm a + norm b := by
  induction b with
  | zero => simp [add, norm]
  | succ b ih => simp [add, norm, ih, _root_.add_assoc]
  | lim f ih =>
      simp only [add, norm, ih]
      have h1 : ∀ n, norm a + norm (f n) + 1 = norm a + (norm (f n) + 1) :=
        fun n => _root_.add_assoc _ _ _
      simp_rw [h1]
      exact (Ordinal.add_iSup (norm a) (fun n => norm (f n) + 1)).symm
  | sup j hj f ih =>
      haveI : Nonempty (TreeOrdAux i j) := ⟨fromTree hj .zero⟩
      simp only [add, norm, ih]
      have h1 : ∀ x, norm a + norm (f x) + 1 = norm a + (norm (f x) + 1) :=
        fun x => _root_.add_assoc _ _ _
      simp_rw [h1]
      exact (Ordinal.add_iSup (norm a) (fun x => norm (f x) + 1)).symm

/-- Canonical tree ordinals `Ω_0 = (n)_{n ∈ ℕ} ∈ T_0` and `Ω_{i+1} = (ξ)_{ξ ∈ T_i} ∈ T_{i+1}`. -/
def omega : (i : ℕ) → TreeOrd i
  | 0 => .lim (ofNat 0)
  | i + 1 => .sup i (Nat.lt_succ_self i) (fun x => lift (Nat.le_succ i) (toTree (Nat.lt_succ_self i) x))

theorem norm_omega_zero : norm (omega 0) = ω := by
  simp only [omega, norm, norm_ofNat]
  apply le_antisymm
  · exact Ordinal.iSup_le (fun n => Order.succ_le_of_lt (Ordinal.natCast_lt_omega0 n))
  · exact Ordinal.omega0_le.mpr (fun n =>
      le_trans (le_of_lt (Order.lt_succ (n : O)))
        (Ordinal.le_iSup (fun m : ℕ => (m : O) + 1) n))

/-- Buchholz collapsing functions `D_i : T_k → T_i` (Definition 2.3). -/
def D {k : ℕ} : TreeOrd k → ∀ (i : ℕ), TreeOrd i
  | .zero, i => omega i
  | .succ a, i => add (add (D a i) (D a i)) (.succ .zero)
  | .lim f, i => .lim (fun n => D (f n) i)
  | .sup j hj f, i =>
      if h : j < i then
        .sup j h (fun x => D (f (fromTree hj (toTree h x))) i)
      else
        D (f (fromTree hj (D (f (fromTree hj (omega j))) j))) i

lemma D_sup_lt {k j : ℕ} (hj : j < k) (f : TreeOrdAux k j → TreeOrd k) {i : ℕ} (h : j < i) :
    D (.sup j hj f) i = .sup j h (fun x => D (f (fromTree hj (toTree h x))) i) := by
  simp [D, h]

lemma D_sup_ge {k j : ℕ} (hj : j < k) (f : TreeOrdAux k j → TreeOrd k) {i : ℕ} (h : i ≤ j) :
    D (.sup j hj f) i = D (f (fromTree hj (D (f (fromTree hj (omega j))) j))) i := by
  simp [D, not_lt.mpr h]

/-- `D_i` is invariant under cumulative lifting `T_k ⊆ T_m`. -/
lemma D_lift {k m : ℕ} (h : k ≤ m) (a : TreeOrd k) :
    ∀ (i : ℕ), D (lift h a) i = D a i := by
  induction a with
  | zero => intro i; rfl
  | succ a ih => intro i; simp [lift, D, ih i]
  | lim f ih => intro i; simp only [lift, D]; congr 1; funext n; exact ih n i
  | sup j hj f ih =>
      intro i
      by_cases hji : j < i
      · simp only [lift]
        rw [D_sup_lt _ _ hji, D_sup_lt _ _ hji]
        congr 1; funext x
        simpa [toTree_fromTree] using ih _ i
      · have hge : i ≤ j := le_of_not_gt hji
        simp only [lift]
        rw [D_sup_ge _ _ hge, D_sup_ge _ _ hge]
        simp only [toTree_fromTree]
        rw [ih _ j, ih _ i]

end TreeOrd

/-! ## Section 2: Buchholz Terms `BT`, Types `tp`, Fundamental Sequences, and Semantics (§2) -/

@[simp] lemma TreeOrd.lift_zero {i k : ℕ} (h : i ≤ k) : TreeOrd.lift h .zero = .zero := rfl

/-- Type of a Buchholz term (Definition 2.7): `0`, `1`, or `Ω_j` (where `Ω_0 = ω`). -/
inductive Tp : Type
  | zero : Tp
  | one : Tp
  | omega : ℕ → Tp
  deriving DecidableEq, Repr

/-- Buchholz terms `BT` represented as snoc-lists of principal terms `1` and `D_i b` (Def. 2.5). -/
inductive BT : Type
  | zero : BT
  | snocOne : BT → BT
  | snocD : BT → ℕ → BT → BT
  deriving DecidableEq, Repr

/-- Syntactic addition on `BT`. -/
def btAdd (a : BT) : BT → BT
  | .zero => a
  | .snocOne b => .snocOne (btAdd a b)
  | .snocD b i c => .snocD (btAdd a b) i c

/-- Principal term `1` as a `BT` term. -/
def btOne : BT := .snocOne .zero

/-- Natural number `n` as a `BT` term. -/
def btNat : ℕ → BT
  | 0 => .zero
  | n + 1 => .snocOne (btNat n)

/-- Principal term `D_i α` as a `BT` term. -/
def btD (i : ℕ) (a : BT) : BT := .snocD .zero i a

@[simp] lemma btAdd_zero (a : BT) : btAdd a .zero = a := rfl
@[simp] lemma zero_btAdd (b : BT) : btAdd .zero b = b := by
  induction b with
  | zero => rfl
  | snocOne b ih => simp [btAdd, ih]
  | snocD b i c ih _ => simp [btAdd, ih]

lemma btAdd_assoc (a b c : BT) : btAdd (btAdd a b) c = btAdd a (btAdd b c) := by
  induction c with
  | zero => rfl
  | snocOne c ih => simp [btAdd, ih]
  | snocD c i d ih _ => simp [btAdd, ih]

/-- Level `lv(α)` of a `BT` term (Definition 2.5). -/
def lv : BT → ℕ
  | .zero => 0
  | .snocOne a => lv a
  | .snocD a i _ => max (lv a) i

@[simp] lemma lv_btNat (n : ℕ) : lv (btNat n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

@[simp] lemma lv_btD (i : ℕ) (a : BT) : lv (btD i a) = i := by
  simp [btD, lv]

lemma lv_btAdd (a b : BT) : lv (btAdd a b) = max (lv a) (lv b) := by
  induction b with
  | zero => simp [btAdd, lv]
  | snocOne b ih => simp [btAdd, lv, ih]
  | snocD b i c ih _ => simp [btAdd, lv, ih, max_assoc]

/-- Well-formedness of a `BT` term (Definition 2.5): every `D_i b` satisfies `lv(b) ≤ i + 1`. -/
def WF : BT → Prop
  | .zero => True
  | .snocOne a => WF a
  | .snocD a i b => WF a ∧ WF b ∧ lv b ≤ i + 1

lemma wf_btNat (n : ℕ) : WF (btNat n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ih

lemma wf_btAdd {a b : BT} (ha : WF a) (hb : WF b) : WF (btAdd a b) := by
  induction b with
  | zero => exact ha
  | snocOne b ih => exact ih hb
  | snocD b i c ih _ => exact ⟨ih hb.1, hb.2.1, hb.2.2⟩

/-- Type `tp(α)` of a `BT` term (Definition 2.7 / Remark 2.10). -/
def tp : BT → Tp
  | .zero => .zero
  | .snocOne _ => .one
  | .snocD _ i b =>
      match tp b with
      | .zero => .omega i
      | .one => .one
      | .omega j => if j ≤ i then .omega j else .omega i

lemma tp_snocD_ne_zero (a : BT) (i : ℕ) (b : BT) : tp (.snocD a i b) ≠ .zero := by
  simp only [tp]
  cases tp b with
  | zero => simp
  | one => simp
  | omega j => dsimp only; split_ifs <;> simp

lemma tp_eq_zero_iff {a : BT} : tp a = .zero ↔ a = .zero := by
  cases a with
  | zero => simp [tp]
  | snocOne a => simp [tp]
  | snocD a i b => simp [tp_snocD_ne_zero a i b]

lemma tp_btAdd_of_ne_zero {a b : BT} (hb : b ≠ .zero) : tp (btAdd a b) = tp b := by
  cases b with
  | zero => exact absurd rfl hb
  | snocOne b => rfl
  | snocD b i c => rfl

/-- Lemma 2.9: for well-formed `α`, if `tp(α) = Ω_j` then `j ≤ lv(α)`. -/
lemma tp_le_lv (a : BT) (_ha : WF a) {j : ℕ} (ht : tp a = .omega j) : j ≤ lv a := by
  cases a with
  | zero => simp [tp] at ht
  | snocOne a => simp [tp] at ht
  | snocD a i b =>
      simp only [tp] at ht
      cases htb : tp b with
      | zero => rw [htb] at ht; injection ht with h; subst h; exact le_max_right _ _
      | one => rw [htb] at ht; cases ht
      | omega r =>
          rw [htb] at ht; dsimp only at ht
          split_ifs at ht with hri
          · injection ht with h; subst h; exact le_trans hri (le_max_right _ _)
          · injection ht with h; subst h; exact le_max_right _ _

/-- Fundamental sequence step `α[ξ]` for a `BT` term (Definition 2.7 / Remark 2.10). -/
def step : BT → BT → BT
  | .zero, _ => .zero
  | .snocOne a, _ => a
  | .snocD a i b, ξ =>
      match tp b with
      | .zero => btAdd a ξ
      | .one => btAdd a (btAdd (btD i (step b .zero)) (btD i (step b .zero)))
      | .omega j =>
          if j ≤ i then btAdd a (btD i (step b ξ))
          else btAdd a (btD i (step b (btD i (step b ξ))))

/-- Valid level bound for `ξ` in `α[ξ]`: `lv(ξ) ≤ j - 1` when `tp(α) = Ω_j`. -/
def ValidArg : Tp → BT → Prop
  | .zero, _ => True
  | .one, _ => True
  | .omega j, ξ => lv ξ ≤ j - 1

/-- Lemma 2.8: `α[ξ]` is well-formed and satisfies `lv(α[ξ]) ≤ lv(α)`. -/
lemma wf_and_lv_step (a : BT) :
    WF a → ∀ ξ, WF ξ → ValidArg (tp a) ξ → WF (step a ξ) ∧ lv (step a ξ) ≤ lv a := by
  induction a with
  | zero => intro _ _ _ _; exact ⟨trivial, le_refl 0⟩
  | snocOne a _ => intro hfa _ _ _; exact ⟨hfa, le_refl _⟩
  | snocD a i b _ ihb =>
      intro ⟨hfa, hfb, hlvb⟩ ξ hfξ hvξ
      simp only [step]
      cases htb : tp b with
      | zero =>
          simp only [tp, htb, ValidArg] at hvξ
          refine ⟨wf_btAdd hfa hfξ, ?_⟩
          rw [lv_btAdd]
          exact max_le (le_max_left _ _) (le_trans (le_trans hvξ (Nat.sub_le i 1)) (le_max_right _ _))
      | one =>
          have h1 := ihb hfb .zero trivial (by simp [htb, ValidArg])
          have hwfD : WF (btD i (step b .zero)) := ⟨trivial, h1.1, le_trans h1.2 hlvb⟩
          refine ⟨wf_btAdd hfa (wf_btAdd hwfD hwfD), ?_⟩
          rw [lv_btAdd, lv_btAdd, lv_btD, max_self]
          exact le_refl _
      | omega j =>
          dsimp only
          by_cases hji : j ≤ i
          · rw [if_pos hji]
            simp only [tp, htb, if_pos hji, ValidArg] at hvξ
            have h1 := ihb hfb ξ hfξ (by simpa [htb, ValidArg] using hvξ)
            have hwfD : WF (btD i (step b ξ)) := ⟨trivial, h1.1, le_trans h1.2 hlvb⟩
            refine ⟨wf_btAdd hfa hwfD, ?_⟩
            rw [lv_btAdd, lv_btD]; exact le_refl _
          · rw [if_neg hji]
            simp only [tp, htb, if_neg hji, ValidArg] at hvξ
            have hj_le : j ≤ i + 1 := le_trans (tp_le_lv b hfb htb) hlvb
            have hji_eq : j = i + 1 := by omega
            have hvξ' : ValidArg (tp b) ξ := by
              simp only [htb, hji_eq, ValidArg, Nat.add_sub_cancel]
              exact le_trans hvξ (Nat.sub_le i 1)
            have h1 := ihb hfb ξ hfξ hvξ'
            have hwf1 : WF (btD i (step b ξ)) := ⟨trivial, h1.1, le_trans h1.2 hlvb⟩
            have hv1 : ValidArg (tp b) (btD i (step b ξ)) := by
              simp [htb, hji_eq, ValidArg, lv_btD]
            have h2 := ihb hfb (btD i (step b ξ)) hwf1 hv1
            have hwf2 : WF (btD i (step b (btD i (step b ξ)))) :=
              ⟨trivial, h2.1, le_trans h2.2 hlvb⟩
            refine ⟨wf_btAdd hfa hwf2, ?_⟩
            rw [lv_btAdd, lv_btD]; exact le_refl _

lemma wf_step {a ξ : BT} (ha : WF a) (hξ : WF ξ) (hv : ValidArg (tp a) ξ) : WF (step a ξ) :=
  (wf_and_lv_step a ha ξ hξ hv).1

lemma lv_step_le {a ξ : BT} (ha : WF a) (hξ : WF ξ) (hv : ValidArg (tp a) ξ) :
    lv (step a ξ) ≤ lv a :=
  (wf_and_lv_step a ha ξ hξ hv).2

/-- Lemma 2.11: if `tp(α) = Ω_j`, `lv(β) < j`, and `tp(β) = Ω_r` with `r < j`, then `tp(α[β]) = Ω_r`. -/
lemma tp_step_omega (a : BT) :
    WF a → ∀ {j r : ℕ} {β : BT},
      tp a = .omega j → WF β → lv β < j → tp β = .omega r → r < j →
      tp (step a β) = .omega r := by
  induction a with
  | zero => intro _ _ _ _ ht; simp [tp] at ht
  | snocOne _ _ => intro _ _ _ _ ht; simp [tp] at ht
  | snocD a i b _ ihb =>
      intro ⟨_, hfb, hlvb⟩ j r β ht hfβ hlvβ htβ hrj
      simp only [tp] at ht
      simp only [step]
      cases htb : tp b with
      | zero =>
          rw [htb] at ht; injection ht with h; subst h
          have hne : β ≠ .zero := by intro h0; rw [h0] at htβ; simp [tp] at htβ
          simpa [tp_btAdd_of_ne_zero hne] using htβ
      | one => rw [htb] at ht; cases ht
      | omega m =>
          rw [htb] at ht; dsimp only at ht ⊢
          by_cases hmi : m ≤ i
          · rw [if_pos hmi] at ht; injection ht with h; subst h
            rw [if_pos hmi]
            have h1 := ihb hfb htb hfβ hlvβ htβ hrj
            have hri : r ≤ i := le_trans (le_of_lt hrj) hmi
            simp [btD, btAdd, tp, h1, hri]
          · rw [if_neg hmi] at ht; injection ht with h; subst h
            rw [if_neg hmi]
            have hm_le : m ≤ i + 1 := le_trans (tp_le_lv b hfb htb) hlvb
            have hmi_eq : m = i + 1 := by omega
            have h1 := ihb hfb htb hfβ (by omega) htβ (by omega)
            have hri : r ≤ i := le_of_lt hrj
            have hwf1 : WF (btD i (step b β)) := by
              have hv : ValidArg (tp b) β := by simp [htb, hmi_eq, ValidArg]; omega
              exact ⟨trivial, wf_step hfb hfβ hv, le_trans (lv_step_le hfb hfβ hv) hlvb⟩
            have htp1 : tp (btD i (step b β)) = .omega r := by
              simp [btD, tp, h1, hri]
            have h2 := ihb hfb htb hwf1 (by simp [lv_btD]; omega) htp1 (by omega)
            simp only [btD, btAdd, tp]
            rw [show step b (BT.zero.snocD i (step b β)) = step b (btD i (step b β)) from rfl, h2]
            simp [hri]

/-- Canonical interpretation of a `BT` term in `TreeOrd (lv a)` (Definition 2.5). -/
def interp : (a : BT) → TreeOrd (lv a)
  | .zero => .zero
  | .snocOne a => .succ (interp a)
  | .snocD a i b =>
      TreeOrd.add
        (TreeOrd.lift (le_max_left (lv a) i) (interp a))
        (TreeOrd.lift (le_max_right (lv a) i) (TreeOrd.D (interp b) i))

private lemma lift_interp_eq {a b : BT} (hab : a = b) {k : ℕ} (ha : lv a ≤ k) (hb : lv b ≤ k) :
    TreeOrd.lift ha (interp a) = TreeOrd.lift hb (interp b) := by
  subst hab; rfl

lemma interp_btNat (n : ℕ) :
    TreeOrd.lift (le_of_eq (lv_btNat n)) (interp (btNat n)) = TreeOrd.ofNat 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show TreeStep.succ (TreeOrd.lift (le_of_eq (lv_btNat n)) (interp (btNat n))) =
        TreeStep.succ (TreeOrd.ofNat 0 n)
      exact congrArg TreeStep.succ ih

lemma interp_btAdd (a b : BT) :
    interp (btAdd a b) =
      TreeOrd.add
        (TreeOrd.lift (by rw [lv_btAdd]; exact le_max_left _ _) (interp a))
        (TreeOrd.lift (by rw [lv_btAdd]; exact le_max_right _ _) (interp b)) := by
  induction b with
  | zero =>
      simp [interp, TreeOrd.add, lv]
  | snocOne b ih =>
      simp only [btAdd, interp, TreeOrd.lift, TreeOrd.add, ih]
      rfl
  | snocD b i c ih _ =>
      simp only [btAdd, interp]
      rw [ih, TreeOrd.lift_add, TreeOrd.lift_comp, TreeOrd.lift_comp,
          TreeOrd.lift_add, TreeOrd.lift_comp, TreeOrd.lift_comp, TreeOrd.add_assoc]

/-- Continuity of a tree-ordinal family `f : TreeOrd j → TreeOrd k` at limits of level `< j`. -/
def CommutesBelow {j k : ℕ} (hjk : j ≤ k) (f : TreeOrd j → TreeOrd k) : Prop :=
  (∀ g : ℕ → TreeOrd j, f (.lim g) = .lim (fun n => f (g n))) ∧
  (∀ (r : ℕ) (hr : r < j) (g : TreeOrdAux j r → TreeOrd j),
    f (.sup r hr g) =
      .sup r (lt_of_lt_of_le hr hjk)
        (fun x => f (g (fromTree hr (toTree (lt_of_lt_of_le hr hjk) x)))))

/-- Semantic soundness specification for `interp` matching Definition 2.7 / Remark 2.10. -/
def InterpSpec (a : BT) : Prop :=
  match tp a with
  | .zero => interp a = .zero
  | .one =>
      ∃ h : lv (step a .zero) ≤ lv a,
        interp a = .succ (TreeOrd.lift h (interp (step a .zero)))
  | .omega 0 =>
      ∃ h : ∀ n, lv (step a (btNat n)) ≤ lv a,
        interp a = .lim (fun n => TreeOrd.lift (h n) (interp (step a (btNat n))))
  | .omega (j + 1) =>
      ∃ (hj : j < lv a) (f : TreeOrdAux (lv a) j → TreeOrd (lv a)),
        interp a = .sup j hj f ∧
        CommutesBelow (le_of_lt hj) (fun y => f (fromTree hj y)) ∧
        (∀ ξ, WF ξ → ∀ hξ : lv ξ ≤ j,
          ∃ hstep : lv (step a ξ) ≤ lv a,
            f (fromTree hj (TreeOrd.lift hξ (interp ξ))) =
              TreeOrd.lift hstep (interp (step a ξ)))

private lemma commutesBelow_lift {j k : ℕ} (hjk : j ≤ k) :
    CommutesBelow hjk (TreeOrd.lift hjk) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl⟩

private lemma commutesBelow_comp_lift {j k m : ℕ} (hjk : j ≤ k) (hkm : k ≤ m)
    {f : TreeOrd j → TreeOrd k} (hf : CommutesBelow hjk f) :
    CommutesBelow (le_trans hjk hkm) (fun y => TreeOrd.lift hkm (f y)) := by
  refine ⟨fun g => ?_, fun r hr g => ?_⟩
  · dsimp only; rw [hf.1 g]; rfl
  · dsimp only; rw [hf.2 r hr g]
    simp only [TreeOrd.lift]; congr 1; funext x; simp [toTree_fromTree]

private lemma commutesBelow_add {j k : ℕ} (hjk : j ≤ k) (c : TreeOrd k)
    {f : TreeOrd j → TreeOrd k} (hf : CommutesBelow hjk f) :
    CommutesBelow hjk (fun y => TreeOrd.add c (f y)) := by
  refine ⟨fun g => ?_, fun r hr g => ?_⟩
  · dsimp only; rw [hf.1 g]; rfl
  · dsimp only; rw [hf.2 r hr g]; rfl

private lemma commutesBelow_D {j k i : ℕ} (hjk : j ≤ k) (hji : j ≤ i)
    {f : TreeOrd j → TreeOrd k} (hf : CommutesBelow hjk f) :
    CommutesBelow hji (fun y => TreeOrd.D (f y) i) := by
  refine ⟨fun g => ?_, fun r hr g => ?_⟩
  · dsimp only; rw [hf.1 g]; rfl
  · dsimp only; rw [hf.2 r hr g, TreeOrd.D_sup_lt _ _ (lt_of_lt_of_le hr hji)]
    congr 1; funext x; simp [toTree_fromTree]

/-- Exact semantic soundness of `BT` fundamental sequences `α[ξ]` w.r.t. Buchholz tree ordinals. -/
theorem interp_spec (a : BT) : WF a → InterpSpec a := by
  induction a with
  | zero => intro _; rfl
  | snocOne a _ =>
      intro _
      simp only [InterpSpec, tp, step, interp]
      exact ⟨le_refl _, congrArg TreeStep.succ (TreeOrd.lift_refl (le_refl (lv a)) (interp a)).symm⟩
  | snocD a i b _ ihb =>
      intro ⟨_, hfb, hlvb⟩
      have hspec := ihb hfb
      simp only [InterpSpec, tp] at hspec ⊢
      have hli : lv a ≤ lv (.snocD a i b) := le_max_left _ _
      have hri : i ≤ lv (.snocD a i b) := le_max_right _ _
      cases htb : tp b with
      | zero =>
          rw [htb] at hspec
          have h0 : interp b = .zero := hspec
          cases i with
          | zero =>
              refine ⟨fun n => by simp [step, htb, lv_btAdd, lv], ?_⟩
              simp only [interp, h0, TreeOrd.D, TreeOrd.omega, TreeOrd.lift, TreeOrd.add]
              congr 1; funext n
              rw [lift_interp_eq (show step (.snocD a 0 b) (btNat n) = btAdd a (btNat n) by simp [step, htb])
                _ (by simp [lv_btAdd, lv])]
              rw [interp_btAdd, TreeOrd.lift_add, TreeOrd.lift_comp, TreeOrd.lift_comp]
              congr 1
              rw [← interp_btNat n, TreeOrd.lift_comp]
          | succ j =>
              have hj_lt : j < lv (.snocD a (j + 1) b) :=
                lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)
              let g : TreeOrdAux (lv (.snocD a (j + 1) b)) j → TreeOrd (lv (.snocD a (j + 1) b)) :=
                fun x =>
                  TreeOrd.add
                    (TreeOrd.lift hli (interp a))
                    (TreeOrd.lift (le_of_lt hj_lt) (toTree hj_lt x))
              refine ⟨hj_lt, g, ?_, ?_, ?_⟩
              · simp only [interp, h0, TreeOrd.D, TreeOrd.omega, TreeOrd.lift, TreeOrd.add, g]
                congr 1; funext x
                simp [toTree_fromTree, TreeOrd.lift_comp]
              · have hc := commutesBelow_add (le_of_lt hj_lt)
                  (TreeOrd.lift hli (interp a)) (commutesBelow_lift (le_of_lt hj_lt))
                have hfun : (fun y => g (fromTree hj_lt y)) =
                    (fun y => TreeOrd.add (TreeOrd.lift hli (interp a)) (TreeOrd.lift (le_of_lt hj_lt) y)) := by
                  funext y; simp [g]
                rw [hfun]; exact hc
              · intro ξ _ hξ
                have hlv : lv (step (.snocD a (j + 1) b) ξ) ≤ lv (.snocD a (j + 1) b) := by
                  simp only [step, htb, lv_btAdd, lv]
                  exact max_le (le_max_left _ _) (le_trans hξ (le_of_lt hj_lt))
                refine ⟨hlv, ?_⟩
                rw [lift_interp_eq (show step (.snocD a (j + 1) b) ξ = btAdd a ξ by simp [step, htb])
                  _ (by rw [lv_btAdd]; exact max_le hli (le_trans hξ (le_of_lt hj_lt)))]
                rw [interp_btAdd, TreeOrd.lift_add, TreeOrd.lift_comp, TreeOrd.lift_comp]
                simp [g, TreeOrd.lift_comp]
      | one =>
          rw [htb] at hspec
          rcases hspec with ⟨hstep_b, hb_eq⟩
          have hlv : lv (step (.snocD a i b) .zero) ≤ lv (.snocD a i b) := by
            simp [step, htb, lv_btAdd, lv_btD, lv]
          refine ⟨hlv, ?_⟩
          rw [lift_interp_eq (show step (.snocD a i b) .zero =
            btAdd a (btAdd (btD i (step b .zero)) (btD i (step b .zero))) by simp [step, htb])
            _ (by simp [lv_btAdd, lv_btD, lv])]
          simp only [interp, hb_eq, TreeOrd.D, TreeOrd.D_lift, TreeOrd.lift_add, TreeOrd.lift,
            TreeOrd.add, interp_btAdd, btD, TreeOrd.lift_zero, TreeOrd.zero_add,
            TreeOrd.lift_comp]
      | omega m =>
          rw [htb] at hspec
          dsimp only
          by_cases hmi : m ≤ i
          · rw [if_pos hmi]
            cases m with
            | zero =>
                rcases hspec with ⟨hstep_b, hb_eq⟩
                refine ⟨fun n => by simp [step, htb, hmi, lv_btAdd, lv_btD, lv], ?_⟩
                simp only [interp, hb_eq, TreeOrd.D, TreeOrd.lift, TreeOrd.add]
                congr 1; funext n
                rw [lift_interp_eq (show step (.snocD a i b) (btNat n) =
                  btAdd a (btD i (step b (btNat n))) by simp [step, htb, hmi])
                  _ (by simp [lv_btAdd, lv_btD, lv])]
                simp only [interp_btAdd, btD, interp, TreeOrd.lift_add, TreeOrd.lift_zero,
                  TreeOrd.zero_add, TreeOrd.lift_comp, TreeOrd.D_lift]
            | succ r =>
                rcases hspec with ⟨hr_b, f, hb_eq, hcomm, hstep_f⟩
                have hr_i : r < i := Nat.lt_of_succ_le hmi
                have hr_ai : r < lv (.snocD a i b) := lt_of_lt_of_le hr_i hri
                let g : TreeOrdAux (lv (.snocD a i b)) r → TreeOrd (lv (.snocD a i b)) := fun x =>
                  TreeOrd.add
                    (TreeOrd.lift hli (interp a))
                    (TreeOrd.lift hri (TreeOrd.D (f (fromTree hr_b (toTree hr_ai x))) i))
                refine ⟨hr_ai, g, ?_, ?_, ?_⟩
                · simp only [interp, hb_eq]
                  rw [TreeOrd.D_sup_lt hr_b f hr_i]
                  simp only [TreeOrd.lift, TreeOrd.add, g]
                  congr 1; funext x; simp [toTree_fromTree]
                · have hc1 := commutesBelow_D (le_of_lt hr_b) (le_of_lt hr_i) hcomm
                  have hc2 := commutesBelow_comp_lift (le_of_lt hr_i) hri hc1
                  have hc3 := commutesBelow_add (le_of_lt hr_ai) (TreeOrd.lift hli (interp a)) hc2
                  have hfun : (fun y => g (fromTree hr_ai y)) =
                      (fun y => TreeOrd.add (TreeOrd.lift hli (interp a))
                        (TreeOrd.lift hri (TreeOrd.D (f (fromTree hr_b y)) i))) := by
                    funext y; simp [g]
                  rw [hfun]; exact hc3
                · intro ξ hξ hlvξ
                  rcases hstep_f ξ hξ hlvξ with ⟨hstep_b, hf_eq⟩
                  refine ⟨by simp [step, htb, hmi, lv_btAdd, lv_btD, lv], ?_⟩
                  rw [lift_interp_eq (show step (.snocD a i b) ξ =
                    btAdd a (btD i (step b ξ)) by simp [step, htb, hmi])
                    _ (by simp [lv_btAdd, lv_btD, lv])]
                  simp only [g, toTree_fromTree, hf_eq, TreeOrd.D_lift,
                    interp_btAdd, btD, interp, TreeOrd.lift_add, TreeOrd.lift_zero,
                    TreeOrd.zero_add, TreeOrd.lift_comp]
          · rw [if_neg hmi]
            have hm_le : m ≤ i + 1 := le_trans (tp_le_lv b hfb htb) hlvb
            have hm_eq : m = i + 1 := by omega
            subst hm_eq
            rcases hspec with ⟨hi_b, f, hb_eq, hcomm, hstep_f⟩
            have hcomm1 : ∀ h : ℕ → TreeOrd i,
                f (fromTree hi_b (.lim h)) = .lim (fun n => f (fromTree hi_b (h n))) :=
              fun h => hcomm.1 h
            have hcomm2 : ∀ (s : ℕ) (hs : s < i) (h : TreeOrdAux i s → TreeOrd i),
                f (fromTree hi_b (.sup s hs h)) =
                  .sup s (lt_trans hs hi_b)
                    (fun x => f (fromTree hi_b (h (fromTree hs (toTree (lt_trans hs hi_b) x))))) :=
              fun s hs h => hcomm.2 s hs h
            have hD_eq : TreeOrd.D (interp b) i =
                TreeOrd.D (f (fromTree hi_b (TreeOrd.D (f (fromTree hi_b (TreeOrd.omega i))) i))) i := by
              rw [hb_eq, TreeOrd.D_sup_ge hi_b f (le_refl i)]
            cases i with
            | zero =>
                refine ⟨fun n => by simp [step, htb, lv_btAdd, lv_btD, lv], ?_⟩
                simp only [interp, hD_eq]
                have hlim1 : f (fromTree hi_b (TreeOrd.omega 0)) =
                    .lim (fun n => f (fromTree hi_b (TreeOrd.ofNat 0 n))) := hcomm1 (TreeOrd.ofNat 0)
                rw [hlim1]
                have hD1_lim : TreeOrd.D (.lim (fun n => f (fromTree hi_b (TreeOrd.ofNat 0 n)))) 0 =
                    .lim (fun n => TreeOrd.D (f (fromTree hi_b (TreeOrd.ofNat 0 n))) 0) := rfl
                rw [hD1_lim, hcomm1]
                have hD2_lim : TreeOrd.D (.lim (fun n => f (fromTree hi_b (TreeOrd.D (f (fromTree hi_b (TreeOrd.ofNat 0 n))) 0)))) 0 =
                    .lim (fun n => TreeOrd.D (f (fromTree hi_b (TreeOrd.D (f (fromTree hi_b (TreeOrd.ofNat 0 n))) 0))) 0) := rfl
                rw [hD2_lim]
                simp only [TreeOrd.lift, TreeOrd.add]
                congr 1; funext n
                rcases hstep_f (btNat n) (wf_btNat n) (by simp) with ⟨h1, hf1⟩
                rw [← interp_btNat n, hf1, TreeOrd.D_lift]
                have hwf1 : WF (btD 0 (step b (btNat n))) := by
                  have hv : ValidArg (tp b) (btNat n) := by simp [htb, ValidArg]
                  exact ⟨trivial, wf_step hfb (wf_btNat n) hv, le_trans (lv_step_le hfb (wf_btNat n) hv) hlvb⟩
                rcases hstep_f (btD 0 (step b (btNat n))) hwf1 (by simp [lv_btD]) with ⟨h2, hf2⟩
                have hD1 : TreeOrd.lift (by simp [lv_btD] : lv (btD 0 (step b (btNat n))) ≤ 0)
                    (interp (btD 0 (step b (btNat n)))) = TreeOrd.D (interp (step b (btNat n))) 0 := by
                  simp [btD, interp, TreeOrd.lift_zero, TreeOrd.zero_add, TreeOrd.lift_comp]
                rw [← hD1, hf2, TreeOrd.D_lift]
                rw [lift_interp_eq (show step (.snocD a 0 b) (btNat n) =
                  btAdd a (btD 0 (step b (btD 0 (step b (btNat n))))) by simp [step, htb])
                  _ (by simp [lv_btAdd, lv_btD, lv])]
                simp only [interp_btAdd, btD, interp, TreeOrd.lift_add, TreeOrd.lift_zero,
                  TreeOrd.zero_add, TreeOrd.lift_comp]
            | succ r =>
                have hr_lt : r < r + 1 := Nat.lt_succ_self r
                have hr_ai : r < lv (.snocD a (r + 1) b) := lt_of_lt_of_le hr_lt hri
                let core : TreeOrd r → TreeOrd (r + 1) := fun y =>
                  TreeOrd.D (f (fromTree hi_b (TreeOrd.D (f (fromTree hi_b (TreeOrd.lift (Nat.le_succ r) y))) (r + 1)))) (r + 1)
                let g : TreeOrdAux (lv (.snocD a (r + 1) b)) r → TreeOrd (lv (.snocD a (r + 1) b)) := fun x =>
                  TreeOrd.add
                    (TreeOrd.lift hli (interp a))
                    (TreeOrd.lift hri (core (toTree hr_ai x)))
                refine ⟨hr_ai, g, ?_, ?_, ?_⟩
                · simp only [interp, hD_eq]
                  have hsup1 : f (fromTree hi_b (TreeOrd.omega (r + 1))) =
                      .sup r (lt_trans hr_lt hi_b)
                        (fun x => f (fromTree hi_b (TreeOrd.lift (Nat.le_succ r) (toTree (lt_trans hr_lt hi_b) x)))) := by
                    simpa [TreeOrd.omega, toTree_fromTree] using hcomm2 r hr_lt
                      (fun x => TreeOrd.lift (Nat.le_succ r) (toTree hr_lt x))
                  rw [hsup1, TreeOrd.D_sup_lt _ _ hr_lt]
                  rw [hcomm2 r hr_lt, TreeOrd.D_sup_lt _ _ hr_lt]
                  simp only [TreeOrd.lift, TreeOrd.add, g, core]
                  congr 1; funext x; simp [toTree_fromTree]
                · have hc_lift : CommutesBelow (Nat.le_succ r) (TreeOrd.lift (Nat.le_succ r)) :=
                    commutesBelow_lift (Nat.le_succ r)
                  have hc_f1 : CommutesBelow (le_trans (Nat.le_succ r) (le_of_lt hi_b))
                      (fun y => f (fromTree hi_b (TreeOrd.lift (Nat.le_succ r) y))) := by
                    refine ⟨fun h => ?_, fun s hs h => ?_⟩
                    · dsimp only; rw [hc_lift.1, hcomm1]
                    · dsimp only; rw [hc_lift.2 s hs h, hcomm2 s (lt_of_lt_of_le hs (Nat.le_succ r))]
                      congr 1; funext x; simp [toTree_fromTree]
                  have hc_D1 : CommutesBelow (Nat.le_succ r)
                      (fun y => TreeOrd.D (f (fromTree hi_b (TreeOrd.lift (Nat.le_succ r) y))) (r + 1)) :=
                    commutesBelow_D _ (Nat.le_succ r) hc_f1
                  have hc_f2 : CommutesBelow (le_trans (Nat.le_succ r) (le_of_lt hi_b))
                      (fun y => f (fromTree hi_b (TreeOrd.D (f (fromTree hi_b (TreeOrd.lift (Nat.le_succ r) y))) (r + 1)))) := by
                    refine ⟨fun h => ?_, fun s hs h => ?_⟩
                    · dsimp only
                      have hD1' : TreeOrd.D (f (fromTree hi_b (TreeOrd.lift (Nat.le_succ r) (.lim h)))) (r + 1) =
                          .lim (fun n => TreeOrd.D (f (fromTree hi_b (TreeOrd.lift (Nat.le_succ r) (h n)))) (r + 1)) :=
                        hc_D1.1 h
                      rw [hD1', hcomm1]
                    · dsimp only
                      have hD1' := hc_D1.2 s hs h
                      dsimp only at hD1'
                      rw [hD1', hcomm2 s (lt_of_lt_of_le hs (Nat.le_succ r))]
                      congr 1; funext x; simp [toTree_fromTree]
                  have hc_core : CommutesBelow (Nat.le_succ r) core :=
                    commutesBelow_D _ (Nat.le_succ r) hc_f2
                  have hc_lifted := commutesBelow_comp_lift (Nat.le_succ r) hri hc_core
                  have hc_final := commutesBelow_add (le_of_lt hr_ai) (TreeOrd.lift hli (interp a)) hc_lifted
                  have hfun : (fun y => g (fromTree hr_ai y)) =
                      (fun y => TreeOrd.add (TreeOrd.lift hli (interp a)) (TreeOrd.lift hri (core y))) := by
                    funext y; simp [g]
                  rw [hfun]; exact hc_final
                · intro ξ hξ hlvξ
                  have hlvξ' : lv ξ ≤ r + 1 := le_trans hlvξ (Nat.le_succ r)
                  rcases hstep_f ξ hξ hlvξ' with ⟨h1, hf1⟩
                  have hwf1 : WF (btD (r + 1) (step b ξ)) := by
                    have hv : ValidArg (tp b) ξ := by simp [htb, ValidArg]; exact hlvξ'
                    exact ⟨trivial, wf_step hfb hξ hv, le_trans (lv_step_le hfb hξ hv) hlvb⟩
                  rcases hstep_f (btD (r + 1) (step b ξ)) hwf1 (by simp [lv_btD]) with ⟨h2, hf2⟩
                  refine ⟨by simp [step, htb, lv_btAdd, lv_btD, lv], ?_⟩
                  rw [lift_interp_eq (show step (.snocD a (r + 1) b) ξ =
                    btAdd a (btD (r + 1) (step b (btD (r + 1) (step b ξ)))) by
                      simp [step, htb, Nat.not_le_of_gt (Nat.lt_succ_self (r + 1))])
                    _ (by simp [lv_btAdd, lv_btD, lv])]
                  simp only [g, core, toTree_fromTree, TreeOrd.lift_comp]
                  rw [hf1, TreeOrd.D_lift]
                  have hD1 : TreeOrd.lift (by simp [lv_btD] : lv (btD (r + 1) (step b ξ)) ≤ r + 1)
                      (interp (btD (r + 1) (step b ξ))) = TreeOrd.D (interp (step b ξ)) (r + 1) := by
                    simp [btD, interp, TreeOrd.lift_zero, TreeOrd.zero_add, TreeOrd.lift_comp]
                  rw [← hD1, hf2, TreeOrd.D_lift]
                  simp only [interp_btAdd, btD, interp, TreeOrd.lift_add, TreeOrd.lift_zero,
                    TreeOrd.zero_add, TreeOrd.lift_comp]

/-- Strict ordinal descent for successor `BT` terms: `‖α[0]‖ < ‖α‖`. -/
theorem norm_interp_step_one_lt {a : BT} (ha : WF a) (ht : tp a = .one) :
    TreeOrd.norm (interp (step a .zero)) < TreeOrd.norm (interp a) := by
  have hspec := interp_spec a ha
  simp only [InterpSpec, ht] at hspec
  rcases hspec with ⟨h, heq⟩
  rw [heq, TreeOrd.norm, TreeOrd.norm_lift]
  exact Order.lt_succ _

/-- Strict ordinal descent for `ω`-limit `BT` terms: `‖α[n]‖ < ‖α‖`. -/
theorem norm_interp_step_nat_lt {a : BT} (ha : WF a) (ht : tp a = .omega 0) (n : ℕ) :
    TreeOrd.norm (interp (step a (btNat n))) < TreeOrd.norm (interp a) := by
  have hspec := interp_spec a ha
  simp only [InterpSpec, ht] at hspec
  rcases hspec with ⟨h, heq⟩
  rw [heq]
  have := TreeOrd.norm_lt_lim (fun m => TreeOrd.lift (h m) (interp (step a (btNat m)))) n
  simpa [TreeOrd.norm_lift] using this

/-- Strict ordinal descent for `Ω_{j+1}`-limit `BT` terms: `‖α[ξ]‖ < ‖α‖`. -/
theorem norm_interp_step_sup_lt {a ξ : BT} (ha : WF a) (hξ : WF ξ) {j : ℕ}
    (ht : tp a = .omega (j + 1)) (hlvξ : lv ξ ≤ j) :
    TreeOrd.norm (interp (step a ξ)) < TreeOrd.norm (interp a) := by
  have hspec := interp_spec a ha
  simp only [InterpSpec, ht] at hspec
  rcases hspec with ⟨hj, f, heq, _, hstep⟩
  rcases hstep ξ hξ hlvξ with ⟨h1, hf⟩
  rw [heq]
  have := TreeOrd.norm_lt_sup hj f (fromTree hj (TreeOrd.lift hlvξ (interp ξ)))
  rw [hf, TreeOrd.norm_lift] at this
  exact this

/-! ## Section 3: Ordinal `k`-Terms `OT`, Reduction `→`, Change of Base, and Collapse `C_k` (§§3–5) -/

/-- Ordinal `k`-terms `OT` represented as snoc-lists of `1`, `B_b(k)`, and `D_i b` (Def. 3.2). -/
inductive OT : Type
  | zero : OT
  | snocOne : OT → OT
  | snocB : OT → OT → ℕ → OT
  | snocD : OT → ℕ → OT → OT
  deriving DecidableEq, Repr

/-- Syntactic addition on `OT`. -/
def otAdd (a : OT) : OT → OT
  | .zero => a
  | .snocOne b => .snocOne (otAdd a b)
  | .snocB b c k => .snocB (otAdd a b) c k
  | .snocD b i c => .snocD (otAdd a b) i c

/-- Natural number `n` as an `OT` term. -/
def otNat : ℕ → OT
  | 0 => .zero
  | n + 1 => .snocOne (otNat n)

/-- Principal term `B_b(k)` as an `OT` term. -/
def otB (b : OT) (k : ℕ) : OT := .snocB .zero b k

/-- Principal term `D_i b` as an `OT` term. -/
def otD (i : ℕ) (b : OT) : OT := .snocD .zero i b

@[simp] lemma otAdd_zero (a : OT) : otAdd a .zero = a := rfl
@[simp] lemma zero_otAdd (b : OT) : otAdd .zero b = b := by
  induction b with
  | zero => rfl
  | snocOne b ih => simp [otAdd, ih]
  | snocB b c k ih _ => simp [otAdd, ih]
  | snocD b i c ih _ => simp [otAdd, ih]

lemma otAdd_assoc (a b c : OT) : otAdd (otAdd a b) c = otAdd a (otAdd b c) := by
  induction c with
  | zero => rfl
  | snocOne c ih => simp [otAdd, ih]
  | snocB c d k ih _ => simp [otAdd, ih]
  | snocD c i d ih _ => simp [otAdd, ih]

/-- Level `lv(t)` of an ordinal `k`-term (Definition 3.2). -/
def otLv : OT → ℕ
  | .zero => 0
  | .snocOne a => otLv a
  | .snocB a _ _ => otLv a
  | .snocD a i _ => max (otLv a) i

/-- Type `tp(t)` of an ordinal `k`-term (Definition 3.2, extending Definition 2.7). -/
def otTp : OT → Tp
  | .zero => .zero
  | .snocOne _ => .one
  | .snocB _ _ _ => .one
  | .snocD _ i b =>
      match otTp b with
      | .zero => .omega i
      | .one => .one
      | .omega j => if j ≤ i then .omega j else .omega i

/-- Fundamental sequence step `α[ξ]` on `OT` (extending Definition 2.7). -/
def otStep : OT → OT → OT
  | .zero, _ => .zero
  | .snocOne a, _ => a
  | .snocB a _ _, _ => a
  | .snocD a i b, ξ =>
      match otTp b with
      | .zero => otAdd a ξ
      | .one => otAdd a (otAdd (otD i (otStep b .zero)) (otD i (otStep b .zero)))
      | .omega j =>
          if j ≤ i then otAdd a (otD i (otStep b ξ))
          else otAdd a (otD i (otStep b (otD i (otStep b ξ))))

/-- Canonical deterministic one-step reduction function (Definition 3.3, Clauses 1–7). -/
def redStep : OT → Option OT
  | .zero => none
  | .snocOne _ => none
  | .snocB a .zero k => some (otAdd a (otNat k))
  | .snocB a (.snocOne b) k => some (.snocOne (.snocB (.snocB a b k) b k))
  | .snocB a b k =>
      match redStep b with
      | some b' => some (.snocB a b' k)
      | none =>
          if otLv b = 0 then
            some (.snocB a (otStep b (otB (otStep b (otNat k)) k)) k)
          else none
  | .snocD a i (.snocOne b) => some (.snocOne (.snocD (.snocD a i b) i b))
  | .snocD a i b =>
      match redStep b with
      | some b' => some (.snocD a i b')
      | none => none

/-- One-step deterministic reduction relation `→` on `OT` (Definition 3.3). -/
def Red (s t : OT) : Prop := redStep s = some t

/-- Reflexive transitive closure `→*` of `Red`. -/
abbrev RedStar : OT → OT → Prop := Relation.ReflTransGen Red

/-- Irreducibility under `→`. -/
def Irred (t : OT) : Prop := redStep t = none

lemma irred_iff (t : OT) : Irred t ↔ ∀ t', ¬ Red t t' := by
  constructor
  · intro h t' hred; rw [Red, h] at hred; cases hred
  · intro h; cases hs : redStep t with
    | none => exact hs
    | some t' => exact absurd hs (h t')

lemma not_red_zero (t : OT) : ¬ Red .zero t := by intro h; cases h

lemma not_red_snocOne (a t : OT) : ¬ Red (.snocOne a) t := by intro h; cases h

lemma red_B_zero (a : OT) (k : ℕ) : Red (.snocB a .zero k) (otAdd a (otNat k)) := rfl

lemma red_B_succ (a b : OT) (k : ℕ) :
    Red (.snocB a (.snocOne b) k) (.snocOne (.snocB (.snocB a b k) b k)) := rfl

lemma red_D_succ (a : OT) (i : ℕ) (b : OT) :
    Red (.snocD a i (.snocOne b)) (.snocOne (.snocD (.snocD a i b) i b)) := rfl

lemma red_B_cong (a : OT) {b b' : OT} (k : ℕ) (h : Red b b') :
    Red (.snocB a b k) (.snocB a b' k) := by
  cases b with
  | zero => exact absurd h (not_red_zero _)
  | snocOne c => exact absurd h (not_red_snocOne _ _)
  | snocB x y m => simp only [Red, redStep]; rw [h]
  | snocD x i y => simp only [Red, redStep]; rw [h]

lemma red_D_cong (a : OT) (i : ℕ) {b b' : OT} (h : Red b b') :
    Red (.snocD a i b) (.snocD a i b') := by
  cases b with
  | zero => exact absurd h (not_red_zero _)
  | snocOne c => exact absurd h (not_red_snocOne _ _)
  | snocB x y m => simp only [Red, redStep]; rw [h]
  | snocD x j y => simp only [Red, redStep]; rw [h]

lemma red_B_lim (a b : OT) (k : ℕ) (hirr : Irred b) (hlv : otLv b = 0)
    (hne0 : b ≠ .zero) (hnes : ∀ c, b ≠ .snocOne c) :
    Red (.snocB a b k) (.snocB a (otStep b (otB (otStep b (otNat k)) k)) k) := by
  cases b with
  | zero => exact absurd rfl hne0
  | snocOne c => exact absurd rfl (hnes c)
  | snocB x y m => simp only [Red, redStep]; rw [hirr]; simp [hlv]
  | snocD x i y => simp only [Red, redStep]; rw [hirr]; simp [hlv]

/-- Definition 3.3 is deterministic: every `OT` term has at most one `→`-reduct. -/
theorem red_det {s t₁ t₂ : OT} (h1 : Red s t₁) (h2 : Red s t₂) : t₁ = t₂ :=
  Option.some.inj (h1.symm.trans h2)

/-- Uniqueness of normal forms of the shape `s + 1` under `→*` (key half of Lemma 3.4). -/
theorem redStar_snocOne_unique {t s₁ s₂ : OT}
    (h1 : RedStar t (.snocOne s₁)) (h2 : RedStar t (.snocOne s₂)) : s₁ = s₂ := by
  induction h1 using Relation.ReflTransGen.head_induction_on with
  | refl =>
      cases h2 using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head hstep _ => exact absurd hstep (not_red_snocOne _ _)
  | head hstep _ ih =>
      cases h2 using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd hstep (not_red_snocOne _ _)
      | head hstep' hrest' =>
          have heq := red_det hstep hstep'
          subst heq
          exact ih hrest'

/-- Clause 7 of Definition 3.3: `→` is closed under left addition. -/
lemma red_otAdd_left (c : OT) {s t : OT} (h : Red s t) : Red (otAdd c s) (otAdd c t) := by
  cases s with
  | zero => exact absurd h (not_red_zero _)
  | snocOne a => exact absurd h (not_red_snocOne _ _)
  | snocB a b k =>
      cases b with
      | zero =>
          simp only [Red, redStep] at h
          cases h
          simpa [otAdd, otAdd_assoc] using red_B_zero (otAdd c a) k
      | snocOne b =>
          simp only [Red, redStep] at h
          cases h
          simpa [otAdd] using red_B_succ (otAdd c a) b k
      | snocB x y m =>
          simp only [Red, redStep, otAdd] at h ⊢
          cases hb : redStep (.snocB x y m) with
          | some b' => rw [hb] at h; cases h; rfl
          | none =>
              rw [hb] at h
              by_cases hlv : otLv (.snocB x y m) = 0
              · rw [if_pos hlv] at h ⊢; cases h; rfl
              · rw [if_neg hlv] at h; cases h
      | snocD x i y =>
          simp only [Red, redStep, otAdd] at h ⊢
          cases hb : redStep (.snocD x i y) with
          | some b' => rw [hb] at h; cases h; rfl
          | none =>
              rw [hb] at h
              by_cases hlv : otLv (.snocD x i y) = 0
              · rw [if_pos hlv] at h ⊢; cases h; rfl
              · rw [if_neg hlv] at h; cases h
  | snocD a i b =>
      cases b with
      | zero => simp [Red, redStep] at h
      | snocOne b =>
          simp only [Red, redStep] at h
          cases h
          simpa [otAdd] using red_D_succ (otAdd c a) i b
      | snocB x y m =>
          simp only [Red, redStep, otAdd] at h ⊢
          cases hb : redStep (.snocB x y m) with
          | some b' => rw [hb] at h; cases h; rfl
          | none => rw [hb] at h; cases h
      | snocD x j y =>
          simp only [Red, redStep, otAdd] at h ⊢
          cases hb : redStep (.snocD x j y) with
          | some b' => rw [hb] at h; cases h; rfl
          | none => rw [hb] at h; cases h

lemma redStar_B_cong (a : OT) {b b' : OT} (k : ℕ) (h : RedStar b b') :
    RedStar (.snocB a b k) (.snocB a b' k) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (red_B_cong a k hstep)

lemma redStar_D_cong (a : OT) (i : ℕ) {b b' : OT} (h : RedStar b b') :
    RedStar (.snocD a i b) (.snocD a i b') := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (red_D_cong a i hstep)

/-- Change of base `·[k ← l]` (Definition 3.5, repairing the omitted `D_i` clause `(D_i α)' := D_i(α')`). -/
def reBase (k l : ℕ) : OT → OT
  | .zero => .zero
  | .snocOne a => .snocOne (reBase k l a)
  | .snocB a b m => .snocB (reBase k l a) (reBase k l b) (if m = k then l else m)
  | .snocD a i b => .snocD (reBase k l a) i (reBase k l b)

/-- Pointwise collapsing function `C_k : BT → OT` (Definition 4.1). -/
def collapse (k : ℕ) : BT → OT
  | .zero => .zero
  | .snocOne a => .snocOne (collapse k a)
  | .snocD a 0 b => .snocB (collapse k a) (collapse k b) k
  | .snocD a (i + 1) b => .snocD (collapse k a) i (collapse k b)

@[simp] lemma collapse_btNat (k n : ℕ) : collapse k (btNat n) = otNat n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [btNat, otNat, collapse, ih]

lemma collapse_btAdd (k : ℕ) (a b : BT) :
    collapse k (btAdd a b) = otAdd (collapse k a) (collapse k b) := by
  induction b with
  | zero => rfl
  | snocOne b ih => simp [btAdd, collapse, otAdd, ih]
  | snocD b i c ih _ =>
      cases i with
      | zero => simp [btAdd, collapse, otAdd, ih]
      | succ j => simp [btAdd, collapse, otAdd, ih]

/-- Predicate characterizing pure `k`-terms `T_k` (no `D_i` subterms, Definition 3.2). -/
def IsKTerm (k : ℕ) : OT → Prop
  | .zero => True
  | .snocOne a => IsKTerm k a
  | .snocB a b m => IsKTerm k a ∧ m = k ∧ otLv b = 0
  | .snocD _ _ _ => False

/-- Lemma 4.2(1): `C_k α = 0 ↔ α = 0`. -/
lemma collapse_eq_zero_iff (k : ℕ) {a : BT} : collapse k a = .zero ↔ a = .zero := by
  cases a with
  | zero => simp [collapse]
  | snocOne a => simp [collapse]
  | snocD a i b => cases i <;> simp [collapse]

/-- Lemma 4.2(3–4): `lv(C_k α) = lv(α) - 1`. -/
lemma otLv_collapse (k : ℕ) (a : BT) : otLv (collapse k a) = lv a - 1 := by
  induction a with
  | zero => rfl
  | snocOne a ih => simpa [collapse, otLv, lv] using ih
  | snocD a i b ih _ =>
      cases i with
      | zero =>
          simp only [collapse, otLv, lv, Nat.max_zero]
          exact ih
      | succ j =>
          simp only [collapse, otLv, lv, ih]
          omega

/-- Lemma 4.2(3): every level-0 `BT` term collapses to a `k`-term (`T_k`). -/
lemma isKTerm_collapse (k : ℕ) (a : BT) (ha : WF a) (hlv : lv a = 0) :
    IsKTerm k (collapse k a) := by
  induction a with
  | zero => trivial
  | snocOne a ih => exact ih ha hlv
  | snocD a i b iha _ =>
      cases i with
      | zero =>
          have hlva : lv a = 0 := by simp [lv] at hlv; exact hlv
          have hlvb : lv b ≤ 1 := ha.2.2
          refine ⟨iha ha.1 hlva, rfl, ?_⟩
          rw [otLv_collapse]; omega
      | succ j =>
          simp [lv] at hlv

/-- Lemma 4.2(2) & (5): `C_k` preserves type `1` and shifts `Ω_{i+1}` down to `Ω_i`. -/
lemma otTp_collapse_one (k : ℕ) (a : BT) : WF a → tp a = .one → otTp (collapse k a) = .one := by
  induction a with
  | zero => intro _ ht; simp [tp] at ht
  | snocOne _ _ => intro _ _; rfl
  | snocD a i b _ ihb =>
      intro ⟨_, hfb, _⟩ ht
      cases i with
      | zero => rfl
      | succ r =>
          simp only [tp] at ht
          cases htb : tp b with
          | zero => rw [htb] at ht; cases ht
          | one =>
              have h1 := ihb hfb htb
              simp [collapse, otTp, h1]
          | omega j =>
              rw [htb] at ht; dsimp only at ht
              split_ifs at ht

lemma otTp_collapse_omega (k : ℕ) (a : BT) :
    WF a → ∀ {i : ℕ}, tp a = .omega (i + 1) → otTp (collapse k a) = .omega i := by
  induction a with
  | zero => intro _ _ ht; simp [tp] at ht
  | snocOne _ _ => intro _ _ ht; simp [tp] at ht
  | snocD a m b _ ihb =>
      intro ⟨_, hfb, hlvb⟩ i ht
      cases m with
      | zero =>
          simp only [tp] at ht
          cases htb : tp b with
          | zero => rw [htb] at ht; cases ht
          | one => rw [htb] at ht; cases ht
          | omega j =>
              rw [htb] at ht; dsimp only at ht
              split_ifs at ht with hj0
              · injection ht with h; omega
              · injection ht with h; omega
      | succ r =>
          simp only [tp] at ht
          simp only [collapse, otTp]
          cases htb : tp b with
          | zero =>
              rw [htb] at ht; injection ht with h
              have hri : r = i := by omega
              subst hri
              have hb0 : b = .zero := tp_eq_zero_iff.mp htb
              subst hb0; rfl
          | one => rw [htb] at ht; cases ht
          | omega j =>
              rw [htb] at ht; dsimp only at ht
              by_cases hjr : j ≤ r + 1
              · rw [if_pos hjr] at ht; injection ht with h; subst h
                have h1 := ihb hfb htb
                have hir : i ≤ r := by omega
                simp [h1, hir]
              · rw [if_neg hjr] at ht; injection ht with h
                have hri : r = i := by omega
                subst hri
                have hj_le : j ≤ r + 2 := le_trans (tp_le_lv b hfb htb) hlvb
                have hj_eq : j = r + 2 := by omega
                have h1 := ihb hfb (by rw [htb, hj_eq] : tp b = .omega (r + 1 + 1))
                simp [h1]

/-- Lemma 4.3: `(C_k α)[k ← k + 1] = C_{k + 1} α` for all `α ∈ BT` (including level `≥ 1`). -/
theorem reBase_collapse (k : ℕ) (a : BT) :
    reBase k (k + 1) (collapse k a) = collapse (k + 1) a := by
  induction a with
  | zero => rfl
  | snocOne a ih => simp [collapse, reBase, ih]
  | snocD a i b iha ihb =>
      cases i with
      | zero => simp [collapse, reBase, iha, ihb]
      | succ r => simp [collapse, reBase, iha, ihb]

/-- Lemma 5.1(1): if `tp(λ) = Ω_{j+1}` then `C_k λ` is `→`-irreducible, nonzero, and not `s + 1`. -/
lemma collapse_omega_succ_irred (k : ℕ) (a : BT) :
    WF a → ∀ {j : ℕ}, tp a = .omega (j + 1) →
      Irred (collapse k a) ∧ collapse k a ≠ .zero ∧ ∀ c, collapse k a ≠ .snocOne c := by
  induction a with
  | zero => intro _ _ ht; simp [tp] at ht
  | snocOne _ _ => intro _ _ ht; simp [tp] at ht
  | snocD a m b _ ihb =>
      intro ⟨_, hfb, hlvb⟩ j ht
      cases m with
      | zero =>
          simp only [tp] at ht
          cases htb : tp b with
          | zero => rw [htb] at ht; cases ht
          | one => rw [htb] at ht; cases ht
          | omega r =>
              rw [htb] at ht; dsimp only at ht
              split_ifs at ht with hr0 <;> (injection ht with h; omega)
      | succ r =>
          simp only [tp] at ht
          refine ⟨?_, by simp [collapse], fun c => by simp [collapse]⟩
          have hb_irred : Irred (collapse k b) ∧ ∀ c, collapse k b ≠ .snocOne c := by
            cases htb : tp b with
            | zero =>
                have hb0 : b = .zero := tp_eq_zero_iff.mp htb
                subst hb0; exact ⟨rfl, fun c => by simp [collapse]⟩
            | one => rw [htb] at ht; cases ht
            | omega s =>
                rw [htb] at ht; dsimp only at ht
                by_cases hsr : s ≤ r + 1
                · rw [if_pos hsr] at ht; injection ht with h; subst h
                  have h1 := ihb hfb htb
                  exact ⟨h1.1, h1.2.2⟩
                · rw [if_neg hsr] at ht; injection ht with h
                  have hs_le : s ≤ r + 2 := le_trans (tp_le_lv b hfb htb) hlvb
                  have hs_eq : s = r + 2 := by omega
                  have h1 := ihb hfb (by rw [htb, hs_eq] : tp b = .omega (r + 1 + 1))
                  exact ⟨h1.1, h1.2.2⟩
          simp only [Irred, collapse]
          cases hcb : collapse k b with
          | zero => rfl
          | snocOne c => exact absurd hcb (hb_irred.2 c)
          | snocB x y m =>
              have hirr := hb_irred.1
              rw [Irred, hcb] at hirr
              simp [redStep, hirr]
          | snocD x i y =>
              have hirr := hb_irred.1
              rw [Irred, hcb] at hirr
              simp [redStep, hirr]

/-- Lemma 5.1(2): for `tp(λ) = Ω_{j+1}` and `lv(β) ≤ j`, `C_k(λ[β]) = (C_k λ)[C_k β]`. -/
theorem collapse_step_omega_succ (k : ℕ) (a : BT) :
    WF a → ∀ {j : ℕ} {β : BT}, tp a = .omega (j + 1) → WF β → lv β ≤ j →
      collapse k (step a β) = otStep (collapse k a) (collapse k β) := by
  induction a with
  | zero => intro _ _ _ ht; simp [tp] at ht
  | snocOne _ _ => intro _ _ _ ht; simp [tp] at ht
  | snocD a m b _ ihb =>
      intro ⟨_, hfb, hlvb⟩ j β ht hfβ hlvβ
      cases m with
      | zero =>
          simp only [tp] at ht
          cases htb : tp b with
          | zero => rw [htb] at ht; cases ht
          | one => rw [htb] at ht; cases ht
          | omega r =>
              rw [htb] at ht; dsimp only at ht
              split_ifs at ht with hr0 <;> (injection ht with h; omega)
      | succ r =>
          simp only [tp] at ht
          simp only [step, collapse, otStep]
          cases htb : tp b with
          | zero =>
              rw [htb] at ht; injection ht with h
              have hb0 : b = .zero := tp_eq_zero_iff.mp htb
              subst hb0
              simp [collapse, otTp, collapse_btAdd]
          | one => rw [htb] at ht; cases ht
          | omega s =>
              rw [htb] at ht; dsimp only at ht
              by_cases hsr : s ≤ r + 1
              · rw [if_pos hsr] at ht; injection ht with h; subst h
                have h1 := ihb hfb htb hfβ hlvβ
                have htp_cb := otTp_collapse_omega k b hfb htb
                have hjr : j ≤ r := by omega
                simp [htp_cb, if_pos hjr, collapse_btAdd, btD, otD, collapse, h1]
              · rw [if_neg hsr] at ht; injection ht with h
                have hrj : r = j := by omega
                subst hrj
                have hs_le : s ≤ r + 2 := le_trans (tp_le_lv b hfb htb) hlvb
                have hs_eq : s = r + 2 := by omega
                have htb' : tp b = .omega (r + 1 + 1) := by rw [htb, hs_eq]
                have htp_cb := otTp_collapse_omega k b hfb htb'
                have h1 := ihb hfb htb' hfβ (le_trans hlvβ (Nat.le_succ r))
                have hwf1 : WF (btD (r + 1) (step b β)) := by
                  have hv : ValidArg (tp b) β := by simp [htb', ValidArg]; omega
                  exact ⟨trivial, wf_step hfb hfβ hv, le_trans (lv_step_le hfb hfβ hv) hlvb⟩
                have h2 := ihb hfb htb' hwf1 (by simp [lv_btD])
                have hD1 : collapse k (btD (r + 1) (step b β)) =
                    otD r (otStep (collapse k b) (collapse k β)) := by
                  simp [btD, otD, collapse, h1]
                simp only [if_neg hsr, htp_cb, Nat.not_le_of_gt (Nat.lt_succ_self r), ite_false,
                  collapse_btAdd, btD, otD, collapse]
                rw [show BT.zero.snocD (r + 1) (step b β) = btD (r + 1) (step b β) from rfl, h2, hD1]
                rfl

/-- Lemma 5.2: for every `λ ∈ BT` with `tp(λ) = ω`, `C_k λ → C_k(λ[k])`. -/
theorem collapse_lim_red (k : ℕ) (a : BT) :
    WF a → tp a = .omega 0 → Red (collapse k a) (collapse k (step a (btNat k))) := by
  induction a with
  | zero => intro _ ht; simp [tp] at ht
  | snocOne _ _ => intro _ ht; simp [tp] at ht
  | snocD a m b _ ihb =>
      intro ⟨_, hfb, hlvb⟩ ht
      simp only [tp] at ht
      cases m with
      | zero =>
          cases htb : tp b with
          | zero =>
              have hb0 : b = .zero := tp_eq_zero_iff.mp htb
              subst hb0
              simpa [step, htb, collapse, collapse_btAdd, collapse_btNat] using
                red_B_zero (collapse k a) k
          | one => rw [htb] at ht; cases ht
          | omega j =>
              rw [htb] at ht; dsimp only at ht
              by_cases hj0 : j ≤ 0
              · have hj_eq : j = 0 := by omega
                subst hj_eq
                have h1 := ihb hfb htb
                simpa [step, htb, collapse, collapse_btAdd, btD, otAdd] using
                  red_B_cong (collapse k a) k h1
              · have hj_le : j ≤ 1 := le_trans (tp_le_lv b hfb htb) hlvb
                have hj_eq : j = 1 := by omega
                have htb' : tp b = .omega 1 := by rw [htb, hj_eq]
                rcases collapse_omega_succ_irred k b hfb htb' with ⟨hirr, hne0, hnes⟩
                have hlv_cb : otLv (collapse k b) = 0 := by rw [otLv_collapse]; omega
                have hstep1 := collapse_step_omega_succ k b hfb htb' (wf_btNat k) (by simp)
                have hwf1 : WF (btD 0 (step b (btNat k))) := by
                  have hv : ValidArg (tp b) (btNat k) := by simp [htb', ValidArg]
                  exact ⟨trivial, wf_step hfb (wf_btNat k) hv, le_trans (lv_step_le hfb (wf_btNat k) hv) hlvb⟩
                have hstep2 := collapse_step_omega_succ k b hfb htb' hwf1 (by simp [lv_btD])
                have hD1 : collapse k (btD 0 (step b (btNat k))) =
                    otB (otStep (collapse k b) (otNat k)) k := by
                  simpa [btD, otB, collapse, collapse_btNat] using congrArg (fun x => otB x k) hstep1
                have hred := red_B_lim (collapse k a) (collapse k b) k hirr hlv_cb hne0 hnes
                have hstep_eq : step (.snocD a 0 b) (btNat k) =
                    btAdd a (btD 0 (step b (btD 0 (step b (btNat k))))) := by
                  simp [step, htb, hj_eq]
                rw [hstep_eq, collapse_btAdd]
                have hstep2' : collapse k (step b (btD 0 (step b (btNat k)))) =
                    otStep (collapse k b) (otB (otStep (collapse k b) (otNat k)) k) := by
                  rw [hstep2, hD1]
                simpa [btD, collapse, otAdd] using hstep2'.symm ▸ hred
      | succ r =>
          cases htb : tp b with
          | zero => rw [htb] at ht; cases ht
          | one => rw [htb] at ht; cases ht
          | omega j =>
              rw [htb] at ht; dsimp only at ht
              by_cases hjr : j ≤ r + 1
              · rw [if_pos hjr] at ht; injection ht with h; subst h
                have h1 := ihb hfb htb
                simpa [step, htb, collapse, collapse_btAdd, btD, otAdd] using
                  red_D_cong (collapse k a) r h1
              · rw [if_neg hjr] at ht; cases ht

/-- Successor reduction: for `tp(α) = 1`, `C_k α →* C_k(α[0]) + 1`. -/
theorem collapse_succ_redStar (k : ℕ) (a : BT) :
    WF a → tp a = .one → RedStar (collapse k a) (.snocOne (collapse k (step a .zero))) := by
  induction a with
  | zero => intro _ ht; simp [tp] at ht
  | snocOne a _ => intro _ _; exact .refl
  | snocD a m b _ ihb =>
      intro ⟨_, hfb, _⟩ ht
      simp only [tp] at ht
      cases htb : tp b with
      | zero => rw [htb] at ht; cases ht
      | omega j =>
          rw [htb] at ht; dsimp only at ht
          split_ifs at ht
      | one =>
          have h1 := ihb hfb htb
          cases m with
          | zero =>
              have hcong := redStar_B_cong (collapse k a) k h1
              have htail := hcong.tail (red_B_succ (collapse k a) (collapse k (step b .zero)) k)
              simpa [step, htb, collapse, collapse_btAdd, btD, otAdd] using htail
          | succ r =>
              have hcong := redStar_D_cong (collapse k a) r h1
              have htail := hcong.tail (red_D_succ (collapse k a) r (collapse k (step b .zero)))
              simpa [step, htb, collapse, collapse_btAdd, btD, otAdd] using htail

/-! ## Section 4: Ordinal Predecessor `P_k`, Hardy Hierarchy, Lemma 6.2–6.3, and Goodstein Termination (§6) -/

/-- Well-formed level-0 Buchholz terms `BT_0` (countable tree ordinals). -/
abbrev BT0 := { a : BT // WF a ∧ lv a = 0 }

/-- Canonical ordinal height `‖α‖` of a `BT_0` term. -/
noncomputable def ordNorm (a : BT0) : O := TreeOrd.norm (interp a.1)

lemma tp_bt0_not_omega_succ (a : BT0) (j : ℕ) : tp a.1 ≠ .omega (j + 1) := by
  intro ht
  have hle := tp_le_lv a.1 a.2.1 ht
  rw [a.2.2] at hle
  omega

/-- Predecessor step `α[0]` in `BT_0` when `tp(α) = 1`. -/
def stepOne0 (a : BT0) (ht : tp a.1 = .one) : BT0 :=
  ⟨step a.1 .zero,
   wf_step a.2.1 (ξ := .zero) trivial (by simp [ht, ValidArg]),
   by
     have h1 := lv_step_le a.2.1 (ξ := .zero) trivial (by simp [ht, ValidArg])
     have h2 := a.2.2
     omega⟩

/-- Limit step `α[n]` in `BT_0` when `tp(α) = ω`. -/
def stepNat0 (a : BT0) (ht : tp a.1 = .omega 0) (n : ℕ) : BT0 :=
  ⟨step a.1 (btNat n),
   wf_step a.2.1 (wf_btNat n) (by simp [ht, ValidArg]),
   by
     have h1 := lv_step_le a.2.1 (wf_btNat n) (by simp [ht, ValidArg])
     have h2 := a.2.2
     omega⟩

lemma ordNorm_stepOne0_lt (a : BT0) (ht : tp a.1 = .one) :
    ordNorm (stepOne0 a ht) < ordNorm a :=
  norm_interp_step_one_lt a.2.1 ht

lemma ordNorm_stepNat0_lt (a : BT0) (ht : tp a.1 = .omega 0) (n : ℕ) :
    ordNorm (stepNat0 a ht n) < ordNorm a :=
  norm_interp_step_nat_lt a.2.1 ht n

lemma step_nat_ne_zero {a : BT} (ht : tp a = .omega 0) {k : ℕ} (hk : 0 < k) :
    step a (btNat k) ≠ .zero := by
  cases a with
  | zero => simp [tp] at ht
  | snocOne _ => simp [tp] at ht
  | snocD a i b =>
      simp only [step]
      cases htb : tp b with
      | zero =>
          cases k with
          | zero => omega
          | succ m => simp [btNat, btAdd]
      | one => simp [tp, htb] at ht
      | omega j =>
          dsimp only
          split_ifs <;> simp [btD, btAdd]

/-- Ordinal predecessor `P_k : BT_0 → BT_0` (Definition 6.1), terminating by `‖α‖`. -/
noncomputable def P_ord (k : ℕ) (a : BT0) : BT0 :=
  match ht : tp a.1 with
  | .zero => a
  | .one => stepOne0 a ht
  | .omega 0 => P_ord k (stepNat0 a ht k)
  | .omega (j + 1) => absurd ht (tp_bt0_not_omega_succ a j)
termination_by ordNorm a
decreasing_by exact ordNorm_stepNat0_lt a ht k

lemma P_ord_zero (k : ℕ) : (P_ord k ⟨.zero, trivial, rfl⟩).1 = .zero := by
  rw [P_ord]; rfl

lemma P_ord_one (k : ℕ) (a : BT0) (ht : tp a.1 = .one) :
    P_ord k a = stepOne0 a ht := by
  rw [P_ord]; split <;> first | rfl | (exfalso; simp_all)

lemma P_ord_omega (k : ℕ) (a : BT0) (ht : tp a.1 = .omega 0) :
    P_ord k a = P_ord k (stepNat0 a ht k) := by
  rw [P_ord]; split <;> first | rfl | (exfalso; simp_all)

lemma ordNorm_P_ord_lt (k : ℕ) (a : BT0) (hne : a.1 ≠ .zero) :
    ordNorm (P_ord k a) < ordNorm a := by
  match ht : tp a.1 with
  | .zero => exact absurd (tp_eq_zero_iff.mp ht) hne
  | .one =>
      rw [P_ord_one k a ht]
      exact ordNorm_stepOne0_lt a ht
  | .omega 0 =>
      rw [P_ord_omega k a ht]
      have hstep_lt := ordNorm_stepNat0_lt a ht k
      by_cases h0 : (stepNat0 a ht k).1 = .zero
      · have heq : stepNat0 a ht k = ⟨.zero, trivial, rfl⟩ := Subtype.ext h0
        rw [heq]
        have hP0 : (P_ord k ⟨.zero, trivial, rfl⟩).1 = .zero := P_ord_zero k
        have hP0' : P_ord k ⟨.zero, trivial, rfl⟩ = ⟨.zero, trivial, rfl⟩ := Subtype.ext hP0
        rw [hP0']
        exact heq ▸ hstep_lt
      · exact lt_trans (ordNorm_P_ord_lt k (stepNat0 a ht k) h0) hstep_lt
  | .omega (j + 1) => exact absurd ht (tp_bt0_not_omega_succ a j)
termination_by ordNorm a
decreasing_by exact ordNorm_stepNat0_lt a ht k

/-- Core reduction theorem for Lemma 6.2 and Lemma 3.4 on `C_k[BT_0]`:
    for `k > 0` and nonzero `α ∈ BT_0`, `C_k α →* C_k(P_k α) + 1`. -/
theorem collapse_P_ord_redStar (k : ℕ) (hk : 0 < k) (a : BT0) (hne : a.1 ≠ .zero) :
    RedStar (collapse k a.1) (.snocOne (collapse k (P_ord k a).1)) := by
  match ht : tp a.1 with
  | .zero => exact absurd (tp_eq_zero_iff.mp ht) hne
  | .one =>
      rw [P_ord_one k a ht]
      exact collapse_succ_redStar k a.1 a.2.1 ht
  | .omega 0 =>
      rw [P_ord_omega k a ht]
      have h1 : Red (collapse k a.1) (collapse k (stepNat0 a ht k).1) :=
        collapse_lim_red k a.1 a.2.1 ht
      have hne' : (stepNat0 a ht k).1 ≠ .zero := step_nat_ne_zero ht hk
      have h2 := collapse_P_ord_redStar k hk (stepNat0 a ht k) hne'
      exact Relation.ReflTransGen.head h1 h2
  | .omega (j + 1) => exact absurd ht (tp_bt0_not_omega_succ a j)
termination_by ordNorm a
decreasing_by exact ordNorm_stepNat0_lt a ht k

/-- Lemma 3.4 on `C_k[BT_0]`: for `k > 0` and nonzero `α ∈ BT_0`, `C_k α` reduces to a unique `s + 1`. -/
theorem existsUnique_redStar_snocOne (k : ℕ) (hk : 0 < k) (a : BT0) (hne : a.1 ≠ .zero) :
    ∃! s : OT, RedStar (collapse k a.1) (.snocOne s) :=
  ⟨collapse k (P_ord k a).1,
   collapse_P_ord_redStar k hk a hne,
   fun _ hs => redStar_snocOne_unique hs (collapse_P_ord_redStar k hk a hne)⟩

/-- Term-level predecessor `P : OT → OT` (Definition 3.6). -/
noncomputable def P_ot (t : OT) : OT := by
  classical
  exact if h : ∃ s, RedStar t (.snocOne s) then Classical.choose h else .zero

lemma P_ot_zero : P_ot .zero = .zero := by
  classical
  unfold P_ot
  split_ifs with h
  · rcases h with ⟨s, hs⟩
    cases hs using Relation.ReflTransGen.head_induction_on with
    | head hstep _ => exact absurd hstep (not_red_zero _)
  · rfl

lemma P_ot_eq_of_redStar {t s : OT} (h : RedStar t (.snocOne s)) : P_ot t = s := by
  classical
  unfold P_ot
  have hex : ∃ s', RedStar t (.snocOne s') := ⟨s, h⟩
  rw [dif_pos hex]
  exact redStar_snocOne_unique (Classical.choose_spec hex) h

/-- Lemma 6.2: `C_k(P_k α) = P(C_k α)` for all `k > 0` and `α ∈ BT_0`. -/
theorem P_ot_collapse (k : ℕ) (hk : 0 < k) (a : BT0) :
    P_ot (collapse k a.1) = collapse k (P_ord k a).1 := by
  by_cases h0 : a.1 = .zero
  · have ha : a = ⟨.zero, trivial, rfl⟩ := Subtype.ext h0
    subst ha
    rw [P_ord_zero, collapse, P_ot_zero]
  · exact P_ot_eq_of_redStar (collapse_P_ord_redStar k hk a h0)

/-- Iterated ordinal predecessor `P_{k+n} ∘ ⋯ ∘ P_{k+1}` (Remark 6.5). -/
noncomputable def iterP_ord (k : ℕ) : ℕ → BT0 → BT0
  | 0, a => a
  | n + 1, a => P_ord (k + n + 1) (iterP_ord k n a)

lemma iterP_ord_zero_bt (k n : ℕ) :
    (iterP_ord k n ⟨.zero, trivial, rfl⟩).1 = .zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [iterP_ord]
      have heq : iterP_ord k n ⟨.zero, trivial, rfl⟩ = ⟨.zero, trivial, rfl⟩ := Subtype.ext ih
      rw [heq, P_ord_zero]

lemma iterP_ord_succ_shift (k n : ℕ) (a : BT0) :
    iterP_ord k (n + 1) a = iterP_ord (k + 1) n (P_ord (k + 1) a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change P_ord (k + (n + 1) + 1) (iterP_ord k (n + 1) a) =
          P_ord (k + 1 + n + 1) (iterP_ord (k + 1) n (P_ord (k + 1) a))
      rw [ih, show k + (n + 1) + 1 = k + 1 + n + 1 by omega]

/-- Generic base-bumping Goodstein sequence `t_{n+1} = P(t_n[k+n ← k+n+1])` (Definition 6.4). -/
noncomputable def goodsteinSeq (k : ℕ) (t0 : OT) : ℕ → OT
  | 0 => t0
  | n + 1 => P_ot (reBase (k + n) (k + n + 1) (goodsteinSeq k t0 n))

/-- Remark 6.5 (Cichon's trick, Eq. (5)–(6)):
    `goodsteinSeq k (C_k α) n = C_{k+n}(P_{k+n} ⋯ P_{k+1} α)`. -/
theorem goodsteinSeq_collapse (k : ℕ) (a : BT0) (n : ℕ) :
    goodsteinSeq k (collapse k a.1) n = collapse (k + n) (iterP_ord k n a).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [goodsteinSeq, iterP_ord, ih]
      rw [reBase_collapse, P_ot_collapse (k + n + 1) (Nat.succ_pos _), Nat.add_assoc]

/-- Corrected Hardy hierarchy `H_α : ℕ → ℕ` (`H_{α+1}(x) = H_α(x + 1)`), repairing the
    printed typo `h_{α+1}(x) := h_α(x) + 1` on p. 11 (line 476) of Weiermann–Wilken (2013). -/
noncomputable def hardy (a : BT0) (x : ℕ) : ℕ :=
  match ht : tp a.1 with
  | .zero => x
  | .one => hardy (stepOne0 a ht) (x + 1)
  | .omega 0 => hardy (stepNat0 a ht x) x
  | .omega (j + 1) => absurd ht (tp_bt0_not_omega_succ a j)
termination_by ordNorm a
decreasing_by
  · exact ordNorm_stepOne0_lt a ht
  · exact ordNorm_stepNat0_lt a ht x

/-- Literally printed hierarchy `h_α` from line 476 (`h_{α+1}(x) := h_α(x) + 1`) for slip audit. -/
noncomputable def printedH (a : BT0) (x : ℕ) : ℕ :=
  match ht : tp a.1 with
  | .zero => x
  | .one => printedH (stepOne0 a ht) x + 1
  | .omega 0 => printedH (stepNat0 a ht x) x
  | .omega (j + 1) => absurd ht (tp_bt0_not_omega_succ a j)
termination_by ordNorm a
decreasing_by
  · exact ordNorm_stepOne0_lt a ht
  · exact ordNorm_stepNat0_lt a ht x

lemma hardy_zero (x : ℕ) : hardy ⟨.zero, trivial, rfl⟩ x = x := by
  rw [hardy]; rfl

lemma hardy_one (a : BT0) (ht : tp a.1 = .one) (x : ℕ) :
    hardy a x = hardy (stepOne0 a ht) (x + 1) := by
  rw [hardy]; split <;> first | rfl | (exfalso; simp_all)

lemma hardy_omega (a : BT0) (ht : tp a.1 = .omega 0) (x : ℕ) :
    hardy a x = hardy (stepNat0 a ht x) x := by
  rw [hardy]; split <;> first | rfl | (exfalso; simp_all)

lemma printedH_zero (x : ℕ) : printedH ⟨.zero, trivial, rfl⟩ x = x := by
  rw [printedH]; rfl

lemma printedH_one (a : BT0) (ht : tp a.1 = .one) (x : ℕ) :
    printedH a x = printedH (stepOne0 a ht) x + 1 := by
  rw [printedH]; split <;> first | rfl | (exfalso; simp_all)

lemma printedH_omega (a : BT0) (ht : tp a.1 = .omega 0) (x : ℕ) :
    printedH a x = printedH (stepNat0 a ht x) x := by
  rw [printedH]; split <;> first | rfl | (exfalso; simp_all)

lemma hardy_ge (a : BT0) (x : ℕ) : x ≤ hardy a x := by
  match ht : tp a.1 with
  | .zero =>
      have ha : a = ⟨.zero, trivial, rfl⟩ := Subtype.ext (tp_eq_zero_iff.mp ht)
      subst ha; rw [hardy_zero]
  | .one =>
      rw [hardy_one a ht x]
      exact le_trans (Nat.le_succ x) (hardy_ge (stepOne0 a ht) (x + 1))
  | .omega 0 =>
      rw [hardy_omega a ht x]
      exact hardy_ge (stepNat0 a ht x) x
  | .omega (j + 1) => exact absurd ht (tp_bt0_not_omega_succ a j)
termination_by ordNorm a
decreasing_by
  · exact ordNorm_stepOne0_lt a ht
  · exact ordNorm_stepNat0_lt a ht x

lemma hardy_gt (a : BT0) (hne : a.1 ≠ .zero) (x : ℕ) (hx : 0 < x) : x < hardy a x := by
  match ht : tp a.1 with
  | .zero => exact absurd (tp_eq_zero_iff.mp ht) hne
  | .one =>
      rw [hardy_one a ht x]
      exact lt_of_lt_of_le (Nat.lt_succ_self x) (hardy_ge (stepOne0 a ht) (x + 1))
  | .omega 0 =>
      rw [hardy_omega a ht x]
      exact hardy_gt (stepNat0 a ht x) (step_nat_ne_zero ht hx) x hx
  | .omega (j + 1) => exact absurd ht (tp_bt0_not_omega_succ a j)
termination_by ordNorm a
decreasing_by exact ordNorm_stepNat0_lt a ht x

/-- Lemma 6.3 (with corrected `hardy`):
    for every nonzero `α ∈ BT_0` and `k : ℕ`, the ordinal Goodstein process hits `0`
    at step `n = H_α(k + 1) - (k + 1)` (i.e. `s(α, k) = k + n = H_α(k + 1) - 1`), and not earlier. -/
theorem lemma_6_3 (a : BT0) (hne : a.1 ≠ .zero) (k : ℕ) :
    (iterP_ord k (hardy a (k + 1) - (k + 1)) a).1 = .zero ∧
    ∀ n < hardy a (k + 1) - (k + 1), (iterP_ord k n a).1 ≠ .zero := by
  match ht : tp a.1 with
  | .zero => exact absurd (tp_eq_zero_iff.mp ht) hne
  | .one =>
      rw [hardy_one a ht (k + 1)]
      have hge := hardy_ge (stepOne0 a ht) (k + 2)
      by_cases hstep0 : (stepOne0 a ht).1 = .zero
      · have hs : stepOne0 a ht = ⟨.zero, trivial, rfl⟩ := Subtype.ext hstep0
        rw [hs, hardy_zero]
        have hsub : k + 2 - (k + 1) = 1 := by omega
        rw [hsub]
        refine ⟨?_, ?_⟩
        · simp [iterP_ord, P_ord_one k.succ a ht, hs]
        · intro n hn
          have hn0 : n = 0 := by omega
          subst hn0; exact hne
      · have hih := lemma_6_3 (stepOne0 a ht) hstep0 (k + 1)
        have hgt := hardy_gt (stepOne0 a ht) hstep0 (k + 2) (Nat.succ_pos _)
        have hsub : hardy (stepOne0 a ht) (k + 2) - (k + 1) =
            (hardy (stepOne0 a ht) (k + 2) - (k + 2)) + 1 := by omega
        rw [hsub]
        refine ⟨?_, ?_⟩
        · rw [iterP_ord_succ_shift, P_ord_one (k + 1) a ht]
          exact hih.1
        · intro n hn
          cases n with
          | zero => exact hne
          | succ m =>
              rw [iterP_ord_succ_shift, P_ord_one (k + 1) a ht]
              have hm : m < hardy (stepOne0 a ht) (k + 1 + 1) - (k + 1 + 1) := by
                change m < hardy (stepOne0 a ht) (k + 2) - (k + 2)
                omega
              exact hih.2 m hm
  | .omega 0 =>
      rw [hardy_omega a ht (k + 1)]
      have hne' : (stepNat0 a ht (k + 1)).1 ≠ .zero := step_nat_ne_zero ht (Nat.succ_pos k)
      have hih := lemma_6_3 (stepNat0 a ht (k + 1)) hne' k
      have hgt := hardy_gt (stepNat0 a ht (k + 1)) hne' (k + 1) (Nat.succ_pos k)
      have hsub : hardy (stepNat0 a ht (k + 1)) (k + 1) - (k + 1) =
          (hardy (stepNat0 a ht (k + 1)) (k + 1) - (k + 1) - 1) + 1 := by omega
      refine ⟨?_, ?_⟩
      · conv_lhs => rw [hsub]
        rw [iterP_ord_succ_shift, P_ord_omega (k + 1) a ht]
        have h1 := hih.1
        conv_lhs at h1 => rw [hsub]
        rw [iterP_ord_succ_shift] at h1
        exact h1
      · intro n hn
        cases n with
        | zero => exact hne
        | succ m =>
            rw [iterP_ord_succ_shift, P_ord_omega (k + 1) a ht]
            have h2 := hih.2 (m + 1) hn
            rw [iterP_ord_succ_shift] at h2
            exact h2
  | .omega (j + 1) => exact absurd ht (tp_bt0_not_omega_succ a j)
termination_by ordNorm a
decreasing_by
  · exact ordNorm_stepOne0_lt a ht
  · exact ordNorm_stepNat0_lt a ht (k + 1)

/-- Slip audit: at `α = ω + 1` and `k = 2`, the true stopping index is `s(ω + 1, 2) = 7`
    (so `H_{ω+1}(3) - 1 = 7`), whereas the paper's printed `h_{α+1}(x) = h_α(x) + 1` gives `6 ≠ 7`. -/
def btOmegaPlusOne : BT0 :=
  ⟨.snocOne (btD 0 .zero), ⟨trivial, trivial, Nat.zero_le _⟩, by simp [lv, lv_btD]⟩

lemma hardy_btNat (n x : ℕ) : hardy ⟨btNat n, wf_btNat n, lv_btNat n⟩ x = x + n := by
  induction n generalizing x with
  | zero => exact (hardy_zero x).trans (Nat.add_zero x).symm
  | succ n ih =>
      have ht : tp (btNat (n + 1)) = .one := rfl
      rw [hardy_one _ ht x]
      have hstep : stepOne0 ⟨btNat (n + 1), wf_btNat (n + 1), lv_btNat (n + 1)⟩ ht =
          ⟨btNat n, wf_btNat n, lv_btNat n⟩ := Subtype.ext rfl
      rw [hstep, ih (x + 1)]; omega

lemma printedH_btNat (n x : ℕ) : printedH ⟨btNat n, wf_btNat n, lv_btNat n⟩ x = x + n := by
  induction n generalizing x with
  | zero => exact (printedH_zero x).trans (Nat.add_zero x).symm
  | succ n ih =>
      have ht : tp (btNat (n + 1)) = .one := rfl
      rw [printedH_one _ ht x]
      have hstep : stepOne0 ⟨btNat (n + 1), wf_btNat (n + 1), lv_btNat (n + 1)⟩ ht =
          ⟨btNat n, wf_btNat n, lv_btNat n⟩ := Subtype.ext rfl
      rw [hstep, ih x]; omega

theorem printedH_fails_lemma_6_3 :
    hardy btOmegaPlusOne 3 - 1 = 7 ∧
    printedH btOmegaPlusOne 3 - 1 = 6 ∧
    (iterP_ord 2 5 btOmegaPlusOne).1 = .zero ∧
    ∀ n < 5, (iterP_ord 2 n btOmegaPlusOne).1 ≠ .zero := by
  have ht1 : tp btOmegaPlusOne.1 = .one := rfl
  let btOmega : BT0 := ⟨btD 0 .zero, ⟨trivial, trivial, Nat.zero_le _⟩, lv_btD 0 .zero⟩
  have hstep1 : stepOne0 btOmegaPlusOne ht1 = btOmega := Subtype.ext rfl
  have ht_om : tp btOmega.1 = .omega 0 := rfl
  have hhardy : hardy btOmegaPlusOne 3 = 8 := by
    rw [hardy_one btOmegaPlusOne ht1 3, hstep1, hardy_omega btOmega ht_om 4]
    have hstep2 : stepNat0 btOmega ht_om 4 = ⟨btNat 4, wf_btNat 4, lv_btNat 4⟩ := Subtype.ext rfl
    rw [hstep2, hardy_btNat 4 4]
  have hprinted : printedH btOmegaPlusOne 3 = 7 := by
    rw [printedH_one btOmegaPlusOne ht1 3, hstep1, printedH_omega btOmega ht_om 3]
    have hstep2 : stepNat0 btOmega ht_om 3 = ⟨btNat 3, wf_btNat 3, lv_btNat 3⟩ := Subtype.ext rfl
    rw [hstep2, printedH_btNat 3 3]
  have hlem := lemma_6_3 btOmegaPlusOne (by decide) 2
  rw [hhardy] at hlem
  exact ⟨by omega, by omega, hlem.1, hlem.2⟩

/-- Descending `D`-chain `D_i D_{i+1} ⋯ D_{i+m} 0`. -/
def dChain (i : ℕ) : ℕ → BT
  | 0 => btD i .zero
  | m + 1 => btD i (dChain (i + 1) m)

lemma wf_and_lv_dChain (i m : ℕ) : WF (dChain i m) ∧ lv (dChain i m) = i := by
  induction m generalizing i with
  | zero => exact ⟨⟨trivial, trivial, Nat.zero_le _⟩, lv_btD i .zero⟩
  | succ m ih =>
      rcases ih (i + 1) with ⟨hwf, hlv⟩
      exact ⟨⟨trivial, hwf, le_of_eq hlv⟩, lv_btD i _⟩

/-- `τ_0[m] := D_0 D_1 ⋯ D_m 0` approaching `|Π¹₁-CA₀| = |ID_{<ω}|` (p. 11). -/
def tau0Step (m : ℕ) : BT0 :=
  ⟨dChain 0 m, (wf_and_lv_dChain 0 m).1, (wf_and_lv_dChain 0 m).2⟩

/-- `m`-fold application `D_i^{(m)} 0`. -/
def dIter (i : ℕ) : ℕ → BT
  | 0 => .zero
  | m + 1 => btD i (dIter i m)

lemma wf_and_lv_dIter (i m : ℕ) : WF (dIter i m) ∧ lv (dIter i m) ≤ i := by
  induction m with
  | zero => exact ⟨trivial, Nat.zero_le i⟩
  | succ m ih =>
      exact ⟨⟨trivial, ih.1, le_trans ih.2 (Nat.le_succ i)⟩, le_of_eq (lv_btD i _)⟩

/-- Prefix chain `D_i ⋯ D_n a`. -/
def dPrefix (i : ℕ) : ℕ → BT → BT
  | 0, a => btD i a
  | k + 1, a => btD i (dPrefix (i + 1) k a)

lemma wf_and_lv_dPrefix (i k : ℕ) (a : BT) (ha : WF a) (hlva : lv a ≤ i + k + 1) :
    WF (dPrefix i k a) ∧ lv (dPrefix i k a) = i := by
  induction k generalizing i with
  | zero => exact ⟨⟨trivial, ha, hlva⟩, lv_btD i a⟩
  | succ k ih =>
      rcases ih (i + 1) (by omega) with ⟨hwf, hlv⟩
      exact ⟨⟨trivial, hwf, le_of_eq hlv⟩, lv_btD i _⟩

/-- `σ_n[m] := D_0 ⋯ D_n D_n^{(m)} 0` (line 467: `σ_0 = ε_0 = |PA|`, `σ_{n+1} = |ID_{n+1}|`). -/
def sigmaStep (n m : ℕ) : BT0 :=
  let h := wf_and_lv_dPrefix 0 n (dIter n m) (wf_and_lv_dIter n m).1
    (le_trans (wf_and_lv_dIter n m).2 (by omega))
  ⟨dPrefix 0 n (dIter n m), h.1, h.2⟩

/-- Definition 6.4's `D_0 ⋯ D_n D_{n+1}^{(m+1)} 0` (note: equals `sigmaStep (n + 1) m`,
    so its supremum is `σ_{n+1} = |ID_{n+1}|`, shifted by 1 from `σ_n` on line 467). -/
def def64Step (n m : ℕ) : BT0 :=
  let h := wf_and_lv_dPrefix 0 n (dIter (n + 1) (m + 1)) (wf_and_lv_dIter (n + 1) (m + 1)).1
    (le_trans (wf_and_lv_dIter (n + 1) (m + 1)).2 (by omega))
  ⟨dPrefix 0 n (dIter (n + 1) (m + 1)), h.1, h.2⟩

private lemma dPrefix_snoc_eq (i n : ℕ) (a : BT) :
    dPrefix i n (btD (i + n + 1) a) = dPrefix i (n + 1) a := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
      change btD i (dPrefix (i + 1) n (btD (i + (n + 1) + 1) a)) =
          btD i (dPrefix (i + 1) (n + 1) a)
      have hidx : i + (n + 1) + 1 = (i + 1) + n + 1 := by omega
      rw [hidx, ih (i + 1)]

/-- Index-shift audit: Definition 6.4's `D_0 ⋯ D_n D_{n+1}^{(m+1)} 0` equals `σ_{n+1}[m]`. -/
theorem def64Step_eq_sigmaStep_succ (n m : ℕ) :
    (def64Step n m).1 = (sigmaStep (n + 1) m).1 := by
  simpa [def64Step, sigmaStep, dIter] using dPrefix_snoc_eq 0 n (dIter (n + 1) m)

/-- Unconditional termination of the `Π¹₁-CA₀` (`ID_{<ω}`) Goodstein sequence (Definition 6.4). -/
theorem goodstein_Pi11CA0_terminates (m : ℕ) :
    ∃ k : ℕ, goodsteinSeq 2 (collapse 2 (tau0Step m).1) k = .zero := by
  have hne : (tau0Step m).1 ≠ .zero := by cases m <;> simp [tau0Step, dChain, btD]
  refine ⟨hardy (tau0Step m) 3 - 3, ?_⟩
  rw [goodsteinSeq_collapse, (lemma_6_3 (tau0Step m) hne 2).1]
  rfl

/-- Unconditional termination of the `ID_{n+1}` Goodstein sequence (Definition 6.4). -/
theorem goodstein_ID_terminates (n m : ℕ) :
    ∃ k : ℕ, goodsteinSeq 2 (collapse 2 (def64Step n m).1) k = .zero := by
  have hne : (def64Step n m).1 ≠ .zero := by cases n <;> simp [def64Step, dPrefix, btD]
  refine ⟨hardy (def64Step n m) 3 - 3, ?_⟩
  rw [goodsteinSeq_collapse, (lemma_6_3 (def64Step n m) hne 2).1]
  rfl

/-- Unconditional termination of the `σ_0 = ε_0 = |PA|` Goodstein sequence (line 467). -/
theorem goodstein_PA_terminates (m : ℕ) :
    ∃ k : ℕ, goodsteinSeq 2 (collapse 2 (sigmaStep 0 m).1) k = .zero := by
  have hne : (sigmaStep 0 m).1 ≠ .zero := by simp [sigmaStep, dPrefix, btD]
  refine ⟨hardy (sigmaStep 0 m) 3 - 3, ?_⟩
  rw [goodsteinSeq_collapse, (lemma_6_3 (sigmaStep 0 m) hne 2).1]
  rfl

/-! ## Section 5: Exact `< ε₀` Buchholz Heights & `R1Calculator` (`by decide`) Corroborations -/

/-- Exact Buchholz height of `D_0 0`: `‖D_0 0‖ = ω`. -/
theorem norm_interp_D0_zero : TreeOrd.norm (interp (btD 0 .zero)) = ω := by
  simpa [btD, interp, TreeOrd.D, TreeOrd.lift_zero, TreeOrd.zero_add] using TreeOrd.norm_omega_zero

/-- Exact Buchholz height of `D_0 1`: `‖D_0 1‖ = ω * 2 + 1`. -/
theorem norm_interp_D0_one : TreeOrd.norm (interp (btD 0 btOne)) = ω * 2 + 1 := by
  simp only [btD, btOne, interp, TreeOrd.D, TreeOrd.lift_zero, TreeOrd.zero_add,
    TreeOrd.norm_lift, TreeOrd.norm_add, TreeOrd.norm, TreeOrd.norm_omega_zero]
  rw [zero_add, show (2 : O) = 1 + 1 by norm_num, mul_add, mul_one]

private lemma omega_mul_nat_lt_succ (m : ℕ) :
    ω * (m : O) < ω * ((m + 1 : ℕ) : O) := by
  rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  exact lt_add_of_pos_right _ Ordinal.omega0_pos

private lemma norm_D0_ofNat_lt_mul (n : ℕ) :
    ∃ m : ℕ, TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) < ω * (m : O) := by
  induction n with
  | zero =>
      refine ⟨2, ?_⟩
      simp only [TreeOrd.ofNat, TreeOrd.D, TreeOrd.norm_omega_zero]
      have h := omega_mul_nat_lt_succ 1
      simpa only [Nat.cast_one, mul_one] using h
  | succ n ih =>
      rcases ih with ⟨m, hm⟩
      refine ⟨m + m + 1, ?_⟩
      simp only [TreeOrd.ofNat, TreeOrd.D, TreeOrd.norm_add, TreeOrd.norm, zero_add]
      have hle1 : TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) +
          TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) ≤
          ω * (m : O) + TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) :=
        add_le_add_left (le_of_lt hm) _
      have hlt2 : ω * (m : O) + TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) <
          ω * (m : O) + ω * (m : O) :=
        add_lt_add_right hm _
      have hsum : TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) +
          TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) < ω * ((m + m : ℕ) : O) := by
        rw [Nat.cast_add, mul_add]
        exact lt_of_le_of_lt hle1 hlt2
      have hsucc : TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) +
          TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) + 1 ≤ ω * ((m + m : ℕ) : O) :=
        Order.succ_le_of_lt hsum
      exact lt_of_le_of_lt hsucc (omega_mul_nat_lt_succ (m + m))

private lemma norm_D0_ofNat_lt (n : ℕ) : TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) < ω ^ (2 : O) := by
  rcases norm_D0_ofNat_lt_mul n with ⟨m, hm⟩
  have hsq : ω ^ (2 : O) = ω * ω := by
    rw [show (2 : O) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
  rw [hsq]
  have hle : ω * ((m + 1 : ℕ) : O) ≤ ω * ω :=
    mul_le_mul_right (le_of_lt (Ordinal.natCast_lt_omega0 (m + 1))) ω
  exact lt_of_lt_of_le (lt_trans hm (omega_mul_nat_lt_succ m)) hle

private lemma omega_mul_le_norm_D0_ofNat (n : ℕ) :
    ω * ((n + 1 : ℕ) : O) ≤ TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) := by
  induction n with
  | zero =>
      simp [TreeOrd.ofNat, TreeOrd.D, TreeOrd.norm_omega_zero]
  | succ n ih =>
      simp only [TreeOrd.ofNat, TreeOrd.D, TreeOrd.norm_add, TreeOrd.norm]
      have hle : ω * ((n + 1 : ℕ) : O) + ω * ((n + 1 : ℕ) : O) ≤
          TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) +
          TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) :=
        add_le_add ih ih
      have hstep : ω * ((n + 1 + 1 : ℕ) : O) ≤ ω * ((n + 1 : ℕ) : O) + ω * ((n + 1 : ℕ) : O) := by
        rw [← mul_add]
        have hnat : ((n + 1 + 1 : ℕ) : O) ≤ ((n + 1 : ℕ) : O) + ((n + 1 : ℕ) : O) := by
          exact_mod_cast (by omega : n + 1 + 1 ≤ (n + 1) + (n + 1))
        exact mul_le_mul_right hnat ω
      exact le_trans hstep (le_trans hle le_self_add)

/-- Exact Buchholz height of `D_0 (D_0 0)`: `‖D_0 (D_0 0)‖ = ω ^ 2`. -/
theorem norm_interp_D0_D0_zero : TreeOrd.norm (interp (btD 0 (btD 0 .zero))) = ω ^ (2 : O) := by
  have hred : TreeOrd.norm (interp (btD 0 (btD 0 .zero))) =
      ⨆ n : ℕ, TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) + 1 := by
    simp only [btD, interp, TreeOrd.lift_zero, TreeOrd.zero_add, TreeOrd.norm_lift,
      TreeOrd.D_lift, TreeOrd.D, TreeOrd.omega, TreeOrd.norm]
  rw [hred]
  apply le_antisymm
  · exact Ordinal.iSup_le (fun n => Order.succ_le_of_lt (norm_D0_ofNat_lt n))
  · have hlim : (ω ^ (2 : O)) = ⨆ n : ℕ, ω * ((n + 1 : ℕ) : O) := by
      have hsq : ω ^ (2 : O) = ω * ω := by
        rw [show (2 : O) = 1 + 1 by norm_num, Ordinal.opow_add, Ordinal.opow_one]
      rw [hsq]
      apply le_antisymm
      · have hmul : ω * ω = ⨆ n : ℕ, ω * (n : O) := by
          calc ω * ω = ω * ⨆ n : ℕ, (n : O) := by rw [Ordinal.iSup_natCast]
            _ = ⨆ n : ℕ, ω * (n : O) := Ordinal.mul_iSup _ _
        rw [hmul]
        refine Ordinal.iSup_le (fun n => ?_)
        have h1 : (n : O) ≤ ((n + 1 : ℕ) : O) := by exact_mod_cast Nat.le_succ n
        have h2 : ω * (n : O) ≤ ω * ((n + 1 : ℕ) : O) := mul_le_mul_right h1 ω
        exact le_trans h2 (Ordinal.le_iSup (fun m : ℕ => ω * ((m + 1 : ℕ) : O)) n)
      · refine Ordinal.iSup_le (fun n => ?_)
        exact mul_le_mul_right (le_of_lt (Ordinal.natCast_lt_omega0 (n + 1))) ω
    rw [hlim]
    refine Ordinal.iSup_le (fun n => ?_)
    have h1 := omega_mul_le_norm_D0_ofNat n
    have h2 : TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) ≤
        TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 n) 0) + 1 := le_self_add
    exact le_trans (le_trans h1 h2)
      (Ordinal.le_iSup (fun m => TreeOrd.norm (TreeOrd.D (TreeOrd.ofNat 0 m) 0) + 1) n)

section R1CalculatorChecks
open R1Calculator

private def onOmega : ONote := ONote.oadd (ONote.ofNat 1) 1 ONote.zero
private def onOmegaPlus1 : ONote := ONote.oadd (ONote.ofNat 1) 1 (ONote.ofNat 1)
private def onOmega2Plus1 : ONote := ONote.oadd (ONote.ofNat 1) 2 (ONote.ofNat 1)
private def onOmegaSq : ONote := ONote.oadd (ONote.ofNat 2) 1 ONote.zero
private def onOmegaSqPlus2 : ONote := ONote.oadd (ONote.ofNat 2) 1 (ONote.ofNat 2)
private def onOmegaPowOmega : ONote := ONote.oadd onOmega 1 ONote.zero
private def onOmegaPowOmegaPlusOmegaPlus1 : ONote := ONote.oadd onOmega 1 onOmegaPlus1

/-- `R1Calculator` (`by decide`) corroborations for Carlson's `≤_1`-endpoints and intervals
    at the `< ε₀` Buchholz landmarks `ω` (`‖D_0 0‖`), `ω·2+1` (`‖D_0 1‖`),
    `ω²` (`‖D_0(D_0 0)‖`), and `ω^ω`. -/
theorem r1calc_endpoint_omega :
    endpoint onOmega = onOmegaPlus1 := by decide

theorem r1calc_endpoint_omega2Plus1 :
    endpoint onOmega2Plus1 = onOmega2Plus1 := by decide

theorem r1calc_endpoint_omegaSq :
    endpoint onOmegaSq = onOmegaSqPlus2 := by decide

theorem r1calc_endpoint_omegaPowOmega :
    endpoint onOmegaPowOmega = onOmegaPowOmegaPlusOmegaPlus1 := by decide

theorem r1calc_interval_omega :
    intervalCheck ⟨onOmega, by decide⟩ ⟨onOmegaPlus1, by decide⟩ = true := by decide

theorem r1calc_interval_omega2Plus1 :
    intervalCheck ⟨onOmega2Plus1, by decide⟩ ⟨onOmega2Plus1, by decide⟩ = true := by decide

theorem r1calc_interval_omegaSq :
    intervalCheck ⟨onOmegaSq, by decide⟩ ⟨onOmegaSqPlus2, by decide⟩ = true := by decide

theorem r1calc_interval_omegaPowOmega :
    intervalCheck ⟨onOmegaPowOmega, by decide⟩ ⟨onOmegaPowOmegaPlusOmegaPlus1, by decide⟩ = true := by decide

end R1CalculatorChecks

#print axioms interp_spec
#print axioms red_det
#print axioms reBase_collapse
#print axioms collapse_step_omega_succ
#print axioms collapse_lim_red
#print axioms P_ot_collapse
#print axioms lemma_6_3
#print axioms printedH_fails_lemma_6_3
#print axioms def64Step_eq_sigmaStep_succ
#print axioms goodstein_Pi11CA0_terminates
#print axioms goodstein_ID_terminates
#print axioms goodstein_PA_terminates
#print axioms norm_interp_D0_D0_zero
#print axioms r1calc_interval_omegaPowOmega

end LogicUnity.CrossRepo.Wilken2013GoodsteinPi11CA0
