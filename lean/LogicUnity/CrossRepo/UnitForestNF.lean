import LogicUnity.CrossRepo.UnitForestNFJ

/-!
# LogicUnity.CrossRepo.UnitForestNF

A normal-form algebra for the ordinals reached by `UnitForest.U`, a total
evaluator `evalU : U → NF` and a computable comparator (Gemini memo 2026-12-15,
§§3–4, checked by hand and formalized here).

`NF` is a flat Cantor normal form over `ε` and `ω ^ ·`:
`nil = 0`, `eps i r = ε_ (val i) + val r`, `pow e r = ω ^ (val e) + val r`.
(The memo's nested `List Term` is replaced by this isomorphic flat inductive,
so that ordinary structural induction applies.)  `Norm` says the summands are
non-increasing and no `pow` exponent is a lone `eps` term (so every `pow` term
is not an epsilon number).

Main results:
* `cmp_spec` — on normalized forms `cmp x y = compare (val x) (val y)`;
  `val_inj` — `val` is injective on normalized forms;
* `nxt_spec` — `val a < ε_ ζ ↔ val (nxt a) ≤ ζ` (computable `nextEps`);
* `evalU_spec` — `Norm (evalU u)` and `val (evalU u) = U.t u` for every `u : U`;
* `cmpU_spec` — `cmpU u v = compare (U.t u) (U.t v)` for all `u v`;
* call closure: `evalU_M` (syntactic `M`-invariance), `evalU_del`, `cmpU_E_lt`,
  `iSup_val_evalU_E`.
-/

namespace LogicUnity.CrossRepo.UnitForestNF

open Ordinal Order
open LogicUnity.TrackA

/-- Flat Cantor normal forms over `ε_` and `ω ^ ·`. -/
inductive NF : Type
  | nil : NF
  | eps (i r : NF) : NF
  | pow (e r : NF) : NF
  deriving DecidableEq, Repr

namespace NF

/-- Denotation. -/
noncomputable def val : NF → Ordinal.{0}
  | nil => 0
  | eps i r => ε_ (val i) + val r
  | pow e r => ω ^ (val e) + val r

/-- Value of the leading summand. -/
noncomputable def hv : NF → Ordinal.{0}
  | nil => 0
  | eps i _ => ε_ (val i)
  | pow e _ => ω ^ (val e)

/-- Canonical forms. -/
def Norm : NF → Prop
  | nil => True
  | eps i r => Norm i ∧ Norm r ∧ hv r ≤ ε_ (val i)
  | pow e r => Norm e ∧ Norm r ∧ hv r ≤ ω ^ (val e) ∧ ∀ i, e ≠ eps i nil

/-! ### Ordinal facts about forms -/

theorem compare_of_lt {a b : Ordinal.{0}} (h : a < b) : compare a b = .lt :=
  compare_lt_iff_lt.2 h

theorem compare_of_gt {a b : Ordinal.{0}} (h : b < a) : compare a b = .gt :=
  compare_gt_iff_gt.2 h

theorem compare_add_left (a b c : Ordinal.{0}) : compare (a + b) (a + c) = compare b c := by
  rcases lt_trichotomy b c with h | rfl | h
  · rw [compare_of_lt h, compare_of_lt ((add_lt_add_iff_left a).2 h)]
  · simp
  · rw [compare_of_gt h, compare_of_gt ((add_lt_add_iff_left a).2 h)]

theorem hv_le_val : ∀ x : NF, hv x ≤ val x
  | nil => le_rfl
  | eps _ _ => le_self_add
  | pow _ _ => le_self_add

theorem hv_eq_opow : ∀ x : NF, x ≠ nil → ∃ b : Ordinal.{0}, hv x = ω ^ b
  | nil, h => absurd rfl h
  | eps i _, _ => ⟨ε_ (val i), (omega0_opow_epsilon _).symm⟩
  | pow e _, _ => ⟨val e, rfl⟩

theorem hv_pos : ∀ x : NF, x ≠ nil → 0 < hv x
  | nil, h => absurd rfl h
  | eps _ _, _ => epsilon_pos _
  | pow _ _, _ => opow_pos _ omega0_pos

theorem val_pos (x : NF) (h : x ≠ nil) : 0 < val x :=
  lt_of_lt_of_le (hv_pos x h) (hv_le_val x)

/-- A normalized form whose leading summand is below `ω ^ b` is below `ω ^ b`. -/
theorem val_lt_of_hv_lt (b : Ordinal.{0}) : ∀ x : NF, Norm x → hv x < ω ^ b → val x < ω ^ b
  | nil, _, h => h
  | eps i r, hx, h => by
    have hr := val_lt_of_hv_lt b r hx.2.1 (lt_of_le_of_lt hx.2.2 h)
    exact isPrincipal_add_omega0_opow b h hr
  | pow e r, hx, h => by
    have hr := val_lt_of_hv_lt b r hx.2.1 (lt_of_le_of_lt hx.2.2.1 h)
    exact isPrincipal_add_omega0_opow b h hr

theorem val_lt_of_hv_lt_hv {x y : NF} (hx : Norm x) (h : hv x < hv y) : val x < val y := by
  have hy : y ≠ nil := by rintro rfl; exact absurd h (not_lt.2 zero_le)
  obtain ⟨b, hb⟩ := hv_eq_opow y hy
  rw [hb] at h
  exact lt_of_lt_of_le (val_lt_of_hv_lt b x hx h) (hb ▸ hv_le_val y)

/-! ### The comparator -/

mutual
/-- Lexicographic comparison of normal forms. -/
def cmp : NF → NF → Ordering
  | nil, nil => .eq
  | nil, eps _ _ => .lt
  | nil, pow _ _ => .lt
  | eps _ _, nil => .gt
  | pow _ _, nil => .gt
  | eps i r, eps j s => (cmp i j).then (cmp r s)
  | pow e r, pow f s => (cmp e f).then (cmp r s)
  | eps i _, pow e _ => cmpEP i e
  | pow e _, eps i _ => (cmpEP i e).swap
  termination_by x y => sizeOf x + sizeOf y

/-- Compare `ε_ (val i)` with `ω ^ (val e)`: inspects only the leading summands of `e`. -/
def cmpEP (i : NF) : NF → Ordering
  | nil => .gt
  | eps j _ => if cmp i j = .gt then .gt else .lt
  | pow f _ => if cmpEP i f = .gt then .gt else .lt
  termination_by e => sizeOf i + sizeOf e
end

theorem cmpEP_spec (i : NF) : ∀ e : NF,
    (∀ j : NF, sizeOf j < sizeOf e → Norm j → cmp i j = compare (val i) (val j)) →
    Norm e → (∀ k, e ≠ eps k nil) →
    (cmpEP i e = .gt ∧ ω ^ val e < ε_ (val i)) ∨ (cmpEP i e = .lt ∧ ε_ (val i) < ω ^ val e)
  | nil, _, _, _ => by
    left
    refine ⟨by simp [cmpEP], ?_⟩
    simpa [val] using natCast_lt_epsilon 1 (val i)
  | eps j s, H, he, hne => by
    have hs : s ≠ nil := by rintro rfl; exact hne j rfl
    have hc := H j (by simp; omega) he.1
    have hup : ∀ c : Ordinal.{0}, c ≤ val (eps j s) → ε_ (val i) < c →
        ε_ (val i) < ω ^ val (eps j s) := fun c hc hlt =>
      lt_of_lt_of_le hlt (hc.trans (right_le_opow _ one_lt_omega0))
    rcases lt_trichotomy (val i) (val j) with h | h | h
    · right
      refine ⟨by simp [cmpEP, hc, compare_of_lt h], ?_⟩
      exact hup _ (hv_le_val (eps j s)) (veblen_lt_veblen_iff_right.2 h)
    · right
      refine ⟨by simp [cmpEP, hc, h], ?_⟩
      refine hup (val (eps j s)) le_rfl ?_
      show ε_ (val i) < ε_ (val j) + val s
      rw [h]; exact lt_add_of_pos_right _ (val_pos s hs)
    · left
      refine ⟨by simp [cmpEP, hc, compare_of_gt h], ?_⟩
      have h1 : hv (eps j s) < ω ^ ε_ (val i) := by
        rw [omega0_opow_epsilon]; exact veblen_lt_veblen_iff_right.2 h
      have h2 := lt_of_lt_of_eq (val_lt_of_hv_lt _ _ he h1) (omega0_opow_epsilon _)
      have h3 := (opow_lt_opow_iff_right one_lt_omega0).2 h2
      exact lt_of_lt_of_eq h3 (omega0_opow_epsilon _)
  | pow f s, H, he, _ => by
    have ih := cmpEP_spec i f (fun j hj hn => H j (by simp; omega) hn) he.1 he.2.2.2
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨by simp [cmpEP, h1], ?_⟩
      have h3 : hv (pow f s) < ω ^ ε_ (val i) := by rw [omega0_opow_epsilon]; exact h2
      have h4 := (opow_lt_opow_iff_right one_lt_omega0).2
        (lt_of_lt_of_eq (val_lt_of_hv_lt _ _ he h3) (omega0_opow_epsilon _))
      exact lt_of_lt_of_eq h4 (omega0_opow_epsilon _)
    · right
      refine ⟨by simp [cmpEP, h1], ?_⟩
      exact lt_of_lt_of_le h2 ((hv_le_val (pow f s)).trans (right_le_opow _ one_lt_omega0))

/-- **Comparator correctness** on normalized forms. -/
theorem cmp_spec : ∀ x y : NF, Norm x → Norm y → cmp x y = compare (val x) (val y)
  | nil, nil, _, _ => by simp [cmp, val]
  | nil, eps i r, _, _ => by
    rw [cmp]; exact (compare_of_lt (val_pos _ (by simp))).symm
  | nil, pow e r, _, _ => by
    rw [cmp]; exact (compare_of_lt (val_pos _ (by simp))).symm
  | eps i r, nil, _, _ => by
    rw [cmp]; exact (compare_of_gt (val_pos _ (by simp))).symm
  | pow e r, nil, _, _ => by
    rw [cmp]; exact (compare_of_gt (val_pos _ (by simp))).symm
  | eps i r, eps j s, hx, hy => by
    rw [cmp, cmp_spec i j hx.1 hy.1, cmp_spec r s hx.2.1 hy.2.1]
    rcases lt_trichotomy (val i) (val j) with h | h | h
    · rw [compare_of_lt h, compare_of_lt (val_lt_of_hv_lt_hv (y := eps j s) hx
        (show ε_ (val i) < ε_ (val j) from veblen_lt_veblen_iff_right.2 h))]
      rfl
    · rw [h, compare_eq_iff_eq.2 rfl]
      show compare (val r) (val s) = compare (ε_ (val i) + val r) (ε_ (val j) + val s)
      rw [h, compare_add_left]
    · rw [compare_of_gt h, compare_of_gt (val_lt_of_hv_lt_hv (y := eps i r) hy
        (show ε_ (val j) < ε_ (val i) from veblen_lt_veblen_iff_right.2 h))]
      rfl
  | pow e r, pow f s, hx, hy => by
    rw [cmp, cmp_spec e f hx.1 hy.1, cmp_spec r s hx.2.1 hy.2.1]
    rcases lt_trichotomy (val e) (val f) with h | h | h
    · rw [compare_of_lt h, compare_of_lt (val_lt_of_hv_lt_hv (y := pow f s) hx
        (show ω ^ val e < ω ^ val f from (opow_lt_opow_iff_right one_lt_omega0).2 h))]
      rfl
    · rw [h, compare_eq_iff_eq.2 rfl]
      show compare (val r) (val s) = compare (ω ^ val e + val r) (ω ^ val f + val s)
      rw [h, compare_add_left]
    · rw [compare_of_gt h, compare_of_gt (val_lt_of_hv_lt_hv (y := pow e r) hy
        (show ω ^ val f < ω ^ val e from (opow_lt_opow_iff_right one_lt_omega0).2 h))]
      rfl
  | eps i r, pow e s, hx, hy => by
    rw [cmp]
    rcases cmpEP_spec i e (fun j _ hn => cmp_spec i j hx.1 hn) hy.1 hy.2.2.2 with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, compare_of_gt (val_lt_of_hv_lt_hv (y := eps i r) hy (show ω ^ val e < ε_ (val i) from h2))]
    · rw [h1, compare_of_lt (val_lt_of_hv_lt_hv (y := pow e s) hx (show ε_ (val i) < ω ^ val e from h2))]
  | pow e r, eps i s, hx, hy => by
    rw [cmp]
    rcases cmpEP_spec i e (fun j _ hn => cmp_spec i j hy.1 hn) hx.1 hx.2.2.2 with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, compare_of_lt (val_lt_of_hv_lt_hv (y := eps i s) hx (show ω ^ val e < ε_ (val i) from h2))]
      rfl
    · rw [h1, compare_of_gt (val_lt_of_hv_lt_hv (y := pow e r) hy (show ε_ (val i) < ω ^ val e from h2))]
      rfl
  termination_by x y => sizeOf x + sizeOf y

theorem cmpEP_ne_eq (i : NF) : ∀ e : NF, cmpEP i e ≠ .eq
  | nil => by simp [cmpEP]
  | eps j s => by rw [cmpEP]; split_ifs <;> simp
  | pow f s => by rw [cmpEP]; split_ifs <;> simp

/-- `cmp` returns `.eq` only on syntactically equal forms. -/
theorem eq_of_cmp_eq : ∀ x y : NF, cmp x y = .eq → x = y
  | nil, nil, _ => rfl
  | nil, eps _ _, h => by simp [cmp] at h
  | nil, pow _ _, h => by simp [cmp] at h
  | eps _ _, nil, h => by simp [cmp] at h
  | pow _ _, nil, h => by simp [cmp] at h
  | eps i r, eps j s, h => by
    rw [cmp] at h
    cases hc : cmp i j <;> rw [hc] at h
    · simp [Ordering.then] at h
    · rw [eq_of_cmp_eq i j hc, eq_of_cmp_eq r s h]
    · simp [Ordering.then] at h
  | pow e r, pow f s, h => by
    rw [cmp] at h
    cases hc : cmp e f <;> rw [hc] at h
    · simp [Ordering.then] at h
    · rw [eq_of_cmp_eq e f hc, eq_of_cmp_eq r s h]
    · simp [Ordering.then] at h
  | eps i _, pow e _, h => by rw [cmp] at h; exact absurd h (cmpEP_ne_eq i e)
  | pow e _, eps i _, h => by
    rw [cmp] at h
    cases hc : cmpEP i e <;> rw [hc] at h
    · simp [Ordering.swap] at h
    · exact absurd hc (cmpEP_ne_eq i e)
    · simp [Ordering.swap] at h
  termination_by x y => sizeOf x + sizeOf y

/-- `val` is injective on normalized forms (canonicity). -/
theorem val_inj {x y : NF} (hx : Norm x) (hy : Norm y) (h : val x = val y) : x = y :=
  eq_of_cmp_eq x y (by rw [cmp_spec x y hx hy, h, compare_eq_iff_eq.2 rfl])

theorem cmp_lt_iff {x y : NF} (hx : Norm x) (hy : Norm y) : cmp x y = .lt ↔ val x < val y := by
  rw [cmp_spec x y hx hy]; exact compare_lt_iff_lt

theorem cmp_eq_iff {x y : NF} (hx : Norm x) (hy : Norm y) : cmp x y = .eq ↔ val x = val y := by
  rw [cmp_spec x y hx hy]; exact compare_eq_iff_eq

theorem cmp_gt_iff {x y : NF} (hx : Norm x) (hy : Norm y) : cmp x y = .gt ↔ val y < val x := by
  rw [cmp_spec x y hx hy]; exact compare_gt_iff_gt

/-! ### Exact operations -/

/-- A single summand. -/
def IsTerm : NF → Prop
  | nil => False
  | eps _ r => r = nil
  | pow _ r => r = nil

theorem val_eq_hv_of_isTerm : ∀ t : NF, IsTerm t → val t = hv t
  | nil, h => h.elim
  | eps _ _, h => by simp only [IsTerm] at h; subst h; simp [val, hv]
  | pow _ _, h => by simp only [IsTerm] at h; subst h; simp [val, hv]

theorem ne_nil_of_isTerm {t : NF} (h : IsTerm t) : t ≠ nil := by
  rintro rfl; exact h

/-- `1`. -/
def one : NF := pow nil nil

theorem val_one : val one = 1 := by simp [one, val]
theorem norm_one : Norm one := ⟨trivial, trivial, by simp [hv], fun _ h => by cases h⟩
theorem isTerm_one : IsTerm one := rfl

/-- `ω ^ e` as a single summand. -/
def opw (e : NF) : NF :=
  match e with
  | eps i nil => eps i nil
  | _ => pow e nil

theorem opw_spec (e : NF) (he : Norm e) :
    Norm (opw e) ∧ IsTerm (opw e) ∧ val (opw e) = ω ^ val e := by
  unfold opw
  split
  · rename_i i
    refine ⟨⟨he.1, trivial, by simp [hv]⟩, rfl, ?_⟩
    simp [val]
  · rename_i hne
    refine ⟨⟨he, trivial, by simp [hv], fun i h => hne i h⟩, rfl, by simp [val]⟩

/-- Add a single summand `t` to `x`. -/
def add1 : NF → NF → NF
  | nil, t => t
  | eps i r, t => if cmp (eps i nil) t = .lt then t else eps i (add1 r t)
  | pow e r, t => if cmp (pow e nil) t = .lt then t else pow e (add1 r t)

theorem add1_spec (t : NF) (ht : Norm t) (htt : IsTerm t) : ∀ x : NF, Norm x →
    Norm (add1 x t) ∧ val (add1 x t) = val x + val t ∧
      (hv (add1 x t) = hv x ∨ hv (add1 x t) = hv t)
  | nil, _ => ⟨ht, by simp [add1, val], Or.inr rfl⟩
  | eps i r, hx => by
    have hi1 : Norm (eps i nil) := ⟨hx.1, trivial, by simp [hv]⟩
    obtain ⟨b, hb⟩ := hv_eq_opow t (ne_nil_of_isTerm htt)
    have hvt := val_eq_hv_of_isTerm t htt
    by_cases hc : cmp (eps i nil) t = .lt
    · have hlt : ε_ (val i) < val t := by
        have := (cmp_lt_iff hi1 ht).1 hc; simpa [val] using this
      simp only [add1, hc, if_true]
      refine ⟨ht, ?_, by simp⟩
      have hxlt : val (eps i r) < ω ^ b :=
        val_lt_of_hv_lt b _ hx (by rw [← hb, ← hvt]; exact hlt)
      rw [hvt, hb, add_omega0_opow hxlt]
    · have hle : val t ≤ ε_ (val i) := by
        rw [cmp_lt_iff hi1 ht] at hc; simpa [val] using not_lt.1 hc
      simp only [add1, hc, if_false]
      obtain ⟨h1, h2, h3⟩ := add1_spec t ht htt r hx.2.1
      refine ⟨⟨hx.1, h1, ?_⟩, ?_, Or.inl rfl⟩
      · rcases h3 with h3 | h3
        · rw [h3]; exact hx.2.2
        · rw [h3, ← hvt]; exact hle
      · simp only [val, h2, add_assoc]
  | pow e r, hx => by
    have hi1 : Norm (pow e nil) := ⟨hx.1, trivial, by simp [hv], hx.2.2.2⟩
    obtain ⟨b, hb⟩ := hv_eq_opow t (ne_nil_of_isTerm htt)
    have hvt := val_eq_hv_of_isTerm t htt
    by_cases hc : cmp (pow e nil) t = .lt
    · have hlt : ω ^ val e < val t := by
        have := (cmp_lt_iff hi1 ht).1 hc; simpa [val] using this
      simp only [add1, hc, if_true]
      refine ⟨ht, ?_, by simp⟩
      have hxlt : val (pow e r) < ω ^ b :=
        val_lt_of_hv_lt b _ hx (by rw [← hb, ← hvt]; exact hlt)
      rw [hvt, hb, add_omega0_opow hxlt]
    · have hle : val t ≤ ω ^ val e := by
        rw [cmp_lt_iff hi1 ht] at hc; simpa [val] using not_lt.1 hc
      simp only [add1, hc, if_false]
      obtain ⟨h1, h2, h3⟩ := add1_spec t ht htt r hx.2.1
      refine ⟨⟨hx.1, h1, ?_, hx.2.2.2⟩, ?_, Or.inl rfl⟩
      · rcases h3 with h3 | h3
        · rw [h3]; exact hx.2.2.1
        · rw [h3, ← hvt]; exact hle
      · simp only [val, h2, add_assoc]

/-- Computable `nextEps`. -/
def nxt : NF → NF
  | nil => nil
  | eps i _ => add1 i one
  | pow e _ => nxt e

theorem nxt_spec : ∀ a : NF, Norm a →
    Norm (nxt a) ∧ ∀ ζ : Ordinal.{0}, val a < ε_ ζ ↔ val (nxt a) ≤ ζ
  | nil, _ => ⟨trivial, fun ζ => by simp [nxt, val]⟩
  | eps i r, ha => by
    obtain ⟨h1, h2, _⟩ := add1_spec one norm_one isTerm_one i ha.1
    refine ⟨h1, fun ζ => ?_⟩
    simp only [nxt, h2, val_one]
    constructor
    · intro h
      have : ε_ (val i) < ε_ ζ := lt_of_le_of_lt (hv_le_val (eps i r)) h
      exact Order.add_one_le_of_lt (veblen_lt_veblen_iff_right.1 this)
    · intro h
      have h3 : ε_ (val i) < ε_ ζ :=
        veblen_lt_veblen_iff_right.2 (Order.add_one_le_iff.mp h)
      have := val_lt_of_hv_lt (ε_ ζ) (eps i r) ha (by rw [omega0_opow_epsilon]; exact h3)
      rwa [omega0_opow_epsilon] at this
  | pow e r, ha => by
    obtain ⟨h1, h2⟩ := nxt_spec e ha.1
    refine ⟨h1, fun ζ => ?_⟩
    simp only [nxt]
    rw [← h2]
    constructor
    · intro h
      have : ω ^ val e < ω ^ ε_ ζ := by
        rw [omega0_opow_epsilon]; exact lt_of_le_of_lt (hv_le_val (pow e r)) h
      exact (opow_lt_opow_iff_right one_lt_omega0).1 this
    · intro h
      have h3 : hv (pow e r) < ω ^ ε_ ζ := (opow_lt_opow_iff_right one_lt_omega0).2 h
      have := val_lt_of_hv_lt (ε_ ζ) (pow e r) ha h3
      rwa [omega0_opow_epsilon] at this

theorem val_nxt (a : NF) (ha : Norm a) : val (nxt a) = nextEps (val a) := by
  apply le_antisymm
  · exact ((nxt_spec a ha).2 _).1 ((lt_eps_iff_nextEps_le _ _).2 le_rfl)
  · exact (lt_eps_iff_nextEps_le _ _).1 (((nxt_spec a ha).2 _).2 le_rfl)

/-- Remove a leading `1` (used to read `l = 1 + β`). -/
def dropOne : NF → NF
  | pow nil r => r
  | l => l

theorem dropOne_spec (l : NF) (hl : Norm l) (h0 : l ≠ nil) (h1 : l ≠ one) :
    Norm (dropOne l) ∧ 1 ≤ val (dropOne l) ∧ val l = 1 + val (dropOne l) := by
  have big : ∀ x : NF, Norm x → ω ≤ hv x → 1 ≤ val x ∧ val x = 1 + val x := fun x _ hw => by
    have hω : ω ≤ val x := hw.trans (hv_le_val x)
    exact ⟨one_lt_omega0.le.trans hω, (one_add_of_omega0_le hω).symm⟩
  match l, hl with
  | nil, _ => exact absurd rfl h0
  | eps i r, hl =>
    exact ⟨hl, big _ hl (omega0_lt_epsilon _).le⟩
  | pow nil r, hl =>
    have hr : r ≠ nil := by rintro rfl; exact h1 rfl
    refine ⟨hl.2.1, Order.one_le_iff_pos.2 (val_pos r hr), ?_⟩
    simp [dropOne, val]
  | pow (eps i s) r, hl =>
    refine ⟨hl, big _ hl ?_⟩
    have : 1 ≤ val (eps i s) := Order.one_le_iff_pos.2 (val_pos _ (by simp))
    show ω ≤ ω ^ val (eps i s)
    simpa using opow_le_opow_right omega0_pos this
  | pow (pow e s) r, hl =>
    refine ⟨hl, big _ hl ?_⟩
    have : 1 ≤ val (pow e s) := Order.one_le_iff_pos.2 (val_pos _ (by simp))
    show ω ≤ ω ^ val (pow e s)
    simpa using opow_le_opow_right omega0_pos this

/-- `J l a` on normal forms. -/
def evalJ (l a : NF) : NF :=
  if l = nil then add1 a (opw a)
  else if l = one then eps (nxt a) nil
  else eps (add1 (nxt a) (opw (dropOne l))) nil

theorem evalJ_spec (l a : NF) (hl : Norm l) (ha : Norm a) :
    Norm (evalJ l a) ∧ val (evalJ l a) = J (val l) (val a) := by
  have hleast : ∀ η, val a < ε_ η ↔ val (nxt a) ≤ η := (nxt_spec a ha).2
  unfold evalJ
  split_ifs with h0 h1
  · subst h0
    obtain ⟨o1, o2, o3⟩ := opw_spec a ha
    obtain ⟨a1, a2, _⟩ := add1_spec _ o1 o2 a ha
    exact ⟨a1, by rw [a2, o3, val, J_zero]⟩
  · subst h1
    refine ⟨⟨(nxt_spec a ha).1, trivial, by simp [hv]⟩, ?_⟩
    rw [val_one, J_one_eq_eps_of_least hleast]
    simp [val]
  · obtain ⟨d1, d2, d3⟩ := dropOne_spec l hl h0 h1
    obtain ⟨o1, o2, o3⟩ := opw_spec _ d1
    obtain ⟨a1, a2, _⟩ := add1_spec _ o1 o2 _ (nxt_spec a ha).1
    refine ⟨⟨a1, trivial, by simp [hv]⟩, ?_⟩
    rw [d3, J_one_add_eq_of_least hleast d2]
    simp [val, a2, o3]

end NF

open NF

/-- **The evaluator** on unit forests. -/
def evalU : U → NF
  | .nil => .nil
  | .child i k => add1 (evalU i) (opw (evalU k))
  | .unit i l => evalJ (evalU l) (evalU i)

/-- **`evalU` is exact**: canonical, with value the valuation `U.t`. -/
theorem evalU_spec : ∀ u : U, Norm (evalU u) ∧ val (evalU u) = U.t u
  | .nil => ⟨trivial, rfl⟩
  | .child i k => by
    obtain ⟨hi1, hi2⟩ := evalU_spec i
    obtain ⟨hk1, hk2⟩ := evalU_spec k
    obtain ⟨o1, o2, o3⟩ := opw_spec _ hk1
    obtain ⟨a1, a2, _⟩ := add1_spec _ o1 o2 _ hi1
    exact ⟨a1, by rw [evalU, a2, o3, hi2, hk2]; rfl⟩
  | .unit i l => by
    obtain ⟨hi1, hi2⟩ := evalU_spec i
    obtain ⟨hl1, hl2⟩ := evalU_spec l
    obtain ⟨j1, j2⟩ := evalJ_spec _ _ hl1 hi1
    exact ⟨j1, by rw [evalU, j2, hi2, hl2]; rfl⟩

theorem norm_evalU (u : U) : Norm (evalU u) := (evalU_spec u).1

theorem val_evalU (u : U) : val (evalU u) = U.t u := (evalU_spec u).2

theorem hasRankU_evalU (u : U) : HasRankU u (val (evalU u)) := by
  rw [val_evalU]; exact theorem_J u

/-- Computable comparison of unit forests. -/
def cmpU (u v : U) : Ordering := cmp (evalU u) (evalU v)

/-- **Comparator correctness on all of `U`.** -/
theorem cmpU_spec (u v : U) : cmpU u v = compare (U.t u) (U.t v) := by
  rw [cmpU, cmp_spec _ _ (norm_evalU u) (norm_evalU v), val_evalU, val_evalU]

theorem cmpU_lt_iff (u v : U) : cmpU u v = .lt ↔ U.t u < U.t v := by
  rw [cmpU_spec]; exact compare_lt_iff_lt

theorem cmpU_eq_iff (u v : U) : cmpU u v = .eq ↔ U.t u = U.t v := by
  rw [cmpU_spec]; exact compare_eq_iff_eq

theorem cmpU_gt_iff (u v : U) : cmpU u v = .gt ↔ U.t v < U.t u := by
  rw [cmpU_spec]; exact compare_gt_iff_gt

/-- Equal normal forms exactly when equal valuations (equivalently, equal ranks). -/
theorem evalU_eq_iff (u v : U) : evalU u = evalU v ↔ U.t u = U.t v := by
  constructor
  · intro h; rw [← val_evalU, ← val_evalU, h]
  · intro h
    exact val_inj (norm_evalU u) (norm_evalU v) (by rw [val_evalU, val_evalU, h])

theorem evalU_eq_iff_rank (u v : U) : evalU u = evalU v ↔ ∀ α, HasRankU u α ↔ HasRankU v α := by
  rw [evalU_eq_iff]
  constructor
  · intro h α; rw [hasRankU_iff, hasRankU_iff, h]
  · intro h
    have := (h (U.t u)).1 (theorem_J u)
    exact ((hasRankU_iff v _).1 this)

/-! ### Call closure -/

/-- **Syntactic `M`-invariance**: a transient step does not change the normal form. -/
theorem evalU_M {u : U} (h : U.steps u ≠ 0) : evalU (U.M u) = evalU u :=
  (evalU_eq_iff _ _).2 (U.t_M u h)

/-- `M` is the identity on non-transient forests. -/
theorem M_of_steps_zero : ∀ u : U, U.steps u = 0 → U.M u = u
  | .nil, _ => rfl
  | .child i k, h => by
    show U.child i (U.M k) = _
    rw [M_of_steps_zero k h]
  | .unit i .nil, h => by simp [U.steps] at h
  | .unit i (.child a b), h => by
    show U.unit i (U.M (.child a b)) = _
    rw [M_of_steps_zero (.child a b) h]
  | .unit i (.unit a b), h => by
    show U.unit i (U.M (.unit a b)) = _
    rw [M_of_steps_zero (.unit a b) h]

/-- Every iterate of `M` (in particular the full transient normalization
`U.M^[U.steps u] u`) has the same normal form. -/
theorem evalU_M_iterate (u : U) : ∀ n : ℕ, evalU (U.M^[n] u) = evalU u := by
  intro n
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    by_cases h : U.steps u = 0
    · rw [M_of_steps_zero u h]
    · exact evalU_M h

/-- Successor step `del`. -/
theorem evalU_del (i : U) : val (evalU (.child i .nil)) = val (evalU i) + 1 ∧
    cmpU i (.child i .nil) = .lt := by
  have h : U.t (.child i .nil) = U.t i + 1 := by simp [U.t]
  refine ⟨by rw [val_evalU, val_evalU, h], ?_⟩
  rw [cmpU_lt_iff, h]; exact lt_add_one _

/-- **`E`-descent**. -/
theorem cmpU_E_lt {u : U} (h : U.Lim u) (m : ℕ) : cmpU (U.E m u) u = .lt :=
  (cmpU_lt_iff _ _).2 ((U.E_facts u h).1 m)

theorem iSup_val_evalU_E {u : U} (h : U.Lim u) :
    ⨆ m : ℕ, val (evalU (U.E (m + 1) u)) = val (evalU u) := by
  simp only [val_evalU]; exact (U.E_facts u h).2

end LogicUnity.CrossRepo.UnitForestNF

#print axioms LogicUnity.CrossRepo.UnitForestNF.cmpU_spec
#print axioms LogicUnity.CrossRepo.UnitForestNF.evalU_spec
#print axioms LogicUnity.CrossRepo.UnitForestNF.evalU_M
#print axioms LogicUnity.CrossRepo.UnitForestNF.cmpU_E_lt
