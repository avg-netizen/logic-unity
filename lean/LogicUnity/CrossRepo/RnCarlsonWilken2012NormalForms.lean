import Mathlib.SetTheory.Ordinal.Exponential
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.Data.Finset.Sort
import R1Calculator.Correctness

/-!
# Carlson & Wilken (2012) §§2–4: Uniqueness of Inclusion-Minimal Isominimal Sets

Formalizes Timothy J. Carlson and Gunnar Wilken, *Normal forms for elementary
patterns* (Journal of Symbolic Logic 77(1), 2012, pp. 174–194), §§2–4:

1. **§2 Preliminaries**: additive principal (indecomposable) ordinals `IsIndec`,
   `nextIndec` (`α^P`), additive normal form `anf`, arithmetic closure `acl`,
   closed sets `IsClosedSet`, pointwise partial order `pwLE` on `Finset Ordinal`,
   closed arithmetic embeddings `IsClosedArithEmb`, and the `CoreStructure`
   interface capturing the Core Structure Theorem (1–5) from Carlson (2001).
2. **§2 Revision Lemma & Consequences**: unconditional proof of the Revision
   Lemma (`revision_lemma`), left-isominimality (`isIso_left_id_of_no_r1`),
   and `r1_succ_iff_limit_indec`.
3. **§3 Relativized Isominimality**: `IsAlphaClosed`, `Lemma 3.2`,
   `IsAlphaCovering`, `IsAlphaIsominimal`, `Lemma 3.7`, `Lemma 3.8`, and
   `Theorem 3.9` (parts 1–5).
4. **§4 Uniqueness of Minimal Isominimal Sets**: `Lemma 4.1`, `Lemma 4.2`,
   `Lemma 4.3`, block decomposition (`Def 4.4`), `Lemma 4.5` (existence of unique
   inclusion-minimal `α`-isominimal set `M(α, β)` containing `β`), and
   `Theorem 4.6` (existence of unique inclusion-minimal isominimal set `M(β)`
   containing `β` for every `β` in the core of `ℛ₁⁺`).
5. **`R1Calculator` checks below `ε₀` (`by decide`)**: corroborating `lh(α)` and
   `α <_1 α + 1 ↔ IsLimitIndec α` on concrete Cantor normal forms.

Note on OCR in the source text: in `2012-normal-forms-for-elementary-patterns.txt`,
the symbol `≰₁` / `≮₁` between sets `X Y` was dropped by OCR in §2 (p. 177) and
Lemma 4.1 (p. 183). We write it explicitly as `∀ x ∈ X, ∀ y ∈ Y, ¬ C.r1 x y`.
-/

noncomputable section

namespace LogicUnity.CrossRepo.RnCarlsonWilken2012NormalForms

open Ordinal

/-! ## Section 1: Indecomposable Ordinals, ANF, and Arithmetic Closure (§2) -/

/-- An ordinal is *indecomposable* (additive principal) if it is nonzero and closed
    under ordinal addition. -/
def IsIndec (a : Ordinal) : Prop :=
  0 < a ∧ ∀ x y : Ordinal, x < a → y < a → x + y < a

/-- An ordinal is a *limit of indecomposable ordinals*. -/
def IsLimitIndec (a : Ordinal) : Prop :=
  0 < a ∧ ∀ x < a, ∃ p, x < p ∧ p < a ∧ IsIndec p

/-- The least indecomposable ordinal strictly greater than `a` (`a^P`). -/
def nextIndec (a : Ordinal) : Ordinal :=
  if a = 0 then 1 else ω ^ (Ordinal.log ω a + 1)

theorem isIndec_one : IsIndec 1 := by
  refine ⟨by norm_num, ?_⟩
  intro x y hx hy
  rw [Order.lt_one_iff] at hx hy
  simp [hx, hy]

theorem isIndec_opow_omega (b : Ordinal) : IsIndec (ω ^ b) :=
  ⟨Ordinal.opow_pos b Ordinal.omega0_pos, fun _ _ hx hy =>
    Ordinal.isPrincipal_add_omega0_opow b hx hy⟩

theorem isIndec_iff_exists_opow (a : Ordinal) :
    IsIndec a ↔ ∃ b : Ordinal, a = ω ^ b := by
  constructor
  · rintro ⟨ha0, hclosed⟩
    have hprinc : Ordinal.IsPrincipal (· + ·) a := hclosed
    rcases (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow).mp hprinc with rfl | ⟨b, hb⟩
    · exact absurd ha0 (lt_irrefl 0)
    · exact ⟨b, hb.symm⟩
  · rintro ⟨b, rfl⟩
    exact isIndec_opow_omega b

theorem nextIndec_isIndec (a : Ordinal) : IsIndec (nextIndec a) := by
  unfold nextIndec
  split_ifs with h
  · exact isIndec_one
  · exact isIndec_opow_omega _

theorem lt_nextIndec (a : Ordinal) : a < nextIndec a := by
  unfold nextIndec
  split_ifs with h
  · rw [h]; norm_num
  · exact Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 a

theorem nextIndec_le_of_isIndec_of_lt {a p : Ordinal} (hp : IsIndec p) (hlt : a < p) :
    nextIndec a ≤ p := by
  unfold nextIndec
  split_ifs with h
  · exact Order.one_le_iff_pos.mpr hp.1
  · obtain ⟨b, rfl⟩ := (isIndec_iff_exists_opow p).mp hp
    have hlog : Ordinal.log ω a < b := by
      have hle : ω ^ Ordinal.log ω a ≤ a := Ordinal.opow_log_le_self ω h
      have hpw : ω ^ Ordinal.log ω a < ω ^ b := lt_of_le_of_lt hle hlt
      exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mp hpw
    exact Ordinal.opow_le_opow_right Ordinal.omega0_pos (Order.succ_le_of_lt hlog)

theorem nextIndec_eq_mul_omega_of_isIndec {a : Ordinal} (ha : IsIndec a) :
    nextIndec a = a * ω := by
  obtain ⟨b, rfl⟩ := (isIndec_iff_exists_opow a).mp ha
  have hne : ω ^ b ≠ 0 := ne_of_gt (Ordinal.opow_pos b Ordinal.omega0_pos)
  simp [nextIndec, hne, Ordinal.log_opow Ordinal.one_lt_omega0, Ordinal.opow_add, Ordinal.opow_one]

theorem nextIndec_mono : Monotone nextIndec := by
  intro a b hab
  exact nextIndec_le_of_isIndec_of_lt (nextIndec_isIndec b) (lt_of_le_of_lt hab (lt_nextIndec b))

theorem nextIndec_eq_of_isIndec_of_le {a p : Ordinal} (hp : IsIndec p)
    (hle : a < p) (hmin : ∀ q, IsIndec q → a < q → p ≤ q) :
    nextIndec a = p :=
  le_antisymm (nextIndec_le_of_isIndec_of_lt hp hle)
    (hmin (nextIndec a) (nextIndec_isIndec a) (lt_nextIndec a))

/-- For nonzero `a`, subtracting its leading `ω`-power strictly decreases `a`. -/
theorem sub_opow_log_lt {a : Ordinal} (ha : a ≠ 0) :
    a - ω ^ Ordinal.log ω a < a := by
  let p : Ordinal := ω ^ Ordinal.log ω a
  have hp0 : 0 < p := Ordinal.opow_pos _ Ordinal.omega0_pos
  have hple : p ≤ a := Ordinal.opow_log_le_self ω ha
  have hlt : a < p * ω := by
    have := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 a
    simpa [p, Ordinal.opow_add, Ordinal.opow_one] using this
  have hdiv_eq : p * (a / p) + a % p = a := Ordinal.div_add_mod a p
  have hq_lt : a / p < ω := by
    by_contra hqge
    push Not at hqge
    have hmul : p * ω ≤ p * (a / p) := mul_le_mul_right hqge p
    have hle_a : p * ω ≤ a := le_trans hmul (le_self_add.trans_eq hdiv_eq)
    exact not_lt.mpr hle_a hlt
  obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp hq_lt
  rw [hn] at hdiv_eq
  cases n with
  | zero =>
    simp at hdiv_eq
    have hmod : a % p < p := Ordinal.mod_lt a (ne_of_gt hp0)
    rw [hdiv_eq] at hmod
    exact absurd (lt_of_lt_of_le hmod hple) (lt_irrefl a)
  | succ k =>
    have hadd : p + (p * (k : Ordinal) + a % p) = a := by
      have h1 : p + p * (k : Ordinal) = p * ((k + 1 : ℕ) : Ordinal) := by
        have hk : (1 : Ordinal) + (k : Ordinal) = ((k + 1 : ℕ) : Ordinal) := by
          norm_cast; omega
        calc p + p * (k : Ordinal) = p * 1 + p * (k : Ordinal) := by simp
          _ = p * (1 + (k : Ordinal)) := (mul_add p 1 (k : Ordinal)).symm
          _ = p * ((k + 1 : ℕ) : Ordinal) := by rw [hk]
      rw [← add_assoc, h1, hdiv_eq]
    have hsub : a - p = p * (k : Ordinal) + a % p :=
      add_left_cancel (a := p) (by rw [Ordinal.add_sub_cancel_of_le hple, hadd])
    rw [hsub]
    have hmod_lt : a % p < p := Ordinal.mod_lt a (ne_of_gt hp0)
    calc p * (k : Ordinal) + a % p
        < p * (k : Ordinal) + p := (add_lt_add_iff_left _).mpr hmod_lt
      _ = p * ((k + 1 : ℕ) : Ordinal) := by
          have hk : (k : Ordinal) + 1 = ((k + 1 : ℕ) : Ordinal) := by norm_cast
          calc p * (k : Ordinal) + p = p * (k : Ordinal) + p * 1 := by simp
            _ = p * ((k : Ordinal) + 1) := (mul_add p (k : Ordinal) 1).symm
            _ = p * ((k + 1 : ℕ) : Ordinal) := by rw [hk]
      _ ≤ p * ((k + 1 : ℕ) : Ordinal) + a % p := le_self_add
      _ = a := hdiv_eq

/-- Additive normal form of an ordinal as a non-increasing list of indecomposables. -/
def anf (a : Ordinal) : List Ordinal :=
  if h : a = 0 then []
  else
    let p := ω ^ Ordinal.log ω a
    p :: anf (a - p)
termination_by a
decreasing_by exact sub_opow_log_lt h

theorem anf_zero : anf 0 = [] := by
  rw [anf]; simp

theorem anf_of_isIndec {p : Ordinal} (hp : IsIndec p) : anf p = [p] := by
  obtain ⟨b, rfl⟩ := (isIndec_iff_exists_opow p).mp hp
  have hne : ω ^ b ≠ 0 := ne_of_gt (Ordinal.opow_pos b Ordinal.omega0_pos)
  rw [anf]
  simp [hne, Ordinal.log_opow Ordinal.one_lt_omega0, anf_zero]

theorem anf_sum (a : Ordinal) : (anf a).sum = a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [anf]
    split_ifs with h
    · simp [h]
    · simp only [List.sum_cons]
      have hple : ω ^ Ordinal.log ω a ≤ a := Ordinal.opow_log_le_self ω h
      rw [ih _ (sub_opow_log_lt h)]
      exact Ordinal.add_sub_cancel_of_le hple

theorem anf_mem_isIndec {a x : Ordinal} (hx : x ∈ anf a) : IsIndec x := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [anf] at hx
    split_ifs at hx with h
    · simp at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact isIndec_opow_omega _
      · exact ih _ (sub_opow_log_lt h) hx

theorem anf_head_le (a x : Ordinal) (hx : x ∈ anf a) : x ≤ a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [anf] at hx
    split_ifs at hx with h
    · simp at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Ordinal.opow_log_le_self ω h
      · have hsub : a - ω ^ Ordinal.log ω a < a := sub_opow_log_lt h
        exact le_trans (ih _ hsub hx) (le_of_lt hsub)

theorem anf_pairwise_ge (a : Ordinal) : (anf a).Pairwise (· ≥ ·) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [anf]
    split_ifs with h
    · exact List.Pairwise.nil
    · have hp0 : 0 < ω ^ Ordinal.log ω a := Ordinal.opow_pos _ Ordinal.omega0_pos
      have hsub : a - ω ^ Ordinal.log ω a < a := sub_opow_log_lt h
      refine List.pairwise_cons.mpr ⟨?_, ih _ hsub⟩
      intro y hy
      have hyle : y ≤ a - ω ^ Ordinal.log ω a := anf_head_le _ _ hy
      have hsub_lt : a - ω ^ Ordinal.log ω a < ω ^ (Ordinal.log ω a + 1) :=
        lt_trans hsub (Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 a)
      have hy_indec : IsIndec y := anf_mem_isIndec hy
      by_contra hgt
      push Not at hgt
      have hle_next : nextIndec (ω ^ Ordinal.log ω a) ≤ y :=
        nextIndec_le_of_isIndec_of_lt hy_indec hgt
      have heq_next : nextIndec (ω ^ Ordinal.log ω a) = ω ^ (Ordinal.log ω a + 1) := by
        simp [nextIndec, ne_of_gt hp0, Ordinal.log_opow Ordinal.one_lt_omega0]
      rw [heq_next] at hle_next
      exact not_lt.mpr (le_trans hle_next hyle) hsub_lt

theorem anf_add_indec_of_ge {p r : Ordinal} (hp : IsIndec p)
    (hr : ∀ x ∈ anf r, x ≤ p) : anf (p + r) = p :: anf r := by
  have hne : p + r ≠ 0 := ne_of_gt (lt_of_lt_of_le hp.1 le_self_add)
  obtain ⟨b, rfl⟩ := (isIndec_iff_exists_opow p).mp hp
  have hlog : Ordinal.log ω (ω ^ b + r) = b := by
    apply le_antisymm
    · have hlt : r < ω ^ (b + 1) := by
        suffices ∀ l : List Ordinal, (∀ x ∈ l, x ≤ ω ^ b) → l.sum < ω ^ (b + 1) by
          rw [← anf_sum r]; exact this (anf r) hr
        intro l hl
        induction l with
        | nil => exact Ordinal.opow_pos _ Ordinal.omega0_pos
        | cons x xs ih =>
          simp only [List.sum_cons]
          have hx : x ≤ ω ^ b := hl x (by simp)
          have hxs : xs.sum < ω ^ (b + 1) := ih (fun y hy => hl y (by simp [hy]))
          exact Ordinal.isPrincipal_add_omega0_opow (b + 1)
            (lt_of_le_of_lt hx ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (Order.lt_succ b)))
            hxs
      have hsum_lt : ω ^ b + r < ω ^ (b + 1) :=
        Ordinal.isPrincipal_add_omega0_opow (b + 1)
          ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (Order.lt_succ b)) hlt
      exact Order.le_of_lt_succ ((Ordinal.lt_opow_iff_log_lt Ordinal.one_lt_omega0 hne).mp hsum_lt)
    · have hle : ω ^ b ≤ ω ^ b + r := le_self_add
      exact (Ordinal.opow_le_iff_le_log Ordinal.one_lt_omega0 hne).mp hle
  rw [anf]
  simp [hne, hlog, Ordinal.add_sub_cancel]

/-- Uniqueness of additive normal form. -/
theorem anf_eq_of_isIndec_pairwise_ge {l : List Ordinal}
    (hind : ∀ x ∈ l, IsIndec x) (hge : l.Pairwise (· ≥ ·)) :
    anf l.sum = l := by
  induction l with
  | nil => simp [anf_zero]
  | cons p xs ih =>
    simp only [List.sum_cons]
    have hp : IsIndec p := hind p (by simp)
    have hxs_ind : ∀ x ∈ xs, IsIndec x := fun x hx => hind x (by simp [hx])
    have hxs_ge : xs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hge).2
    have hall_le : ∀ x ∈ xs, x ≤ p := (List.pairwise_cons.mp hge).1
    have ih' : anf xs.sum = xs := ih hxs_ind hxs_ge
    rw [anf_add_indec_of_ge hp (by rw [ih']; exact hall_le), ih']

/-- Partial sums of a list (nonempty prefixes). -/
def partialSums : List Ordinal → List Ordinal
  | [] => []
  | x :: xs => x :: (partialSums xs).map (x + ·)

/-- Arithmetic closure `acl(a)` of an ordinal `a` (§2). -/
def acl (a : Ordinal) : Set Ordinal :=
  {0} ∪ {x | x ∈ anf a} ∪ {s | s ∈ partialSums (anf a)}

theorem zero_mem_acl (a : Ordinal) : (0 : Ordinal) ∈ acl a :=
  Or.inl (Or.inl rfl)

theorem mem_partialSums_self (l : List Ordinal) (hl : l ≠ []) :
    l.sum ∈ partialSums l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => simp [partialSums]
    | cons y ys =>
      have hmem := ih (List.cons_ne_nil y ys)
      exact List.mem_cons_of_mem x (List.mem_map_of_mem hmem)

theorem self_mem_acl (a : Ordinal) : a ∈ acl a := by
  by_cases h : a = 0
  · subst h; exact zero_mem_acl 0
  · right
    have hne : anf a ≠ [] := by
      intro he; have := anf_sum a; rw [he] at this; exact h this.symm
    have hmem := mem_partialSums_self (anf a) hne
    rwa [anf_sum] at hmem

theorem acl_of_isIndec {p : Ordinal} (hp : IsIndec p) : acl p = {0, p} := by
  ext x
  simp [acl, anf_of_isIndec hp, partialSums, or_comm]

theorem acl_zero : acl 0 = {0} := by
  ext x
  simp [acl, anf_zero, partialSums]

/-- A nonempty set of ordinals is *closed* if it contains `acl a` for every `a ∈ X`. -/
def IsClosedSet (X : Set Ordinal) : Prop :=
  X.Nonempty ∧ ∀ a ∈ X, acl a ⊆ X

theorem isClosedSet_union {X Y : Set Ordinal} (hX : IsClosedSet X) (hY : IsClosedSet Y) :
    IsClosedSet (X ∪ Y) := by
  refine ⟨hX.1.mono Set.subset_union_left, ?_⟩
  intro a ha
  rcases ha with ha | ha
  · exact (hX.2 a ha).trans Set.subset_union_left
  · exact (hY.2 a ha).trans Set.subset_union_right

theorem isClosedSet_iUnion {ι : Type*} [Nonempty ι] {F : ι → Set Ordinal}
    (hF : ∀ i, IsClosedSet (F i)) : IsClosedSet (⋃ i, F i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨(hF i₀).1.mono (Set.subset_iUnion F i₀), ?_⟩
  intro a ha
  rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩
  exact (hF i).2 a hi |>.trans (Set.subset_iUnion F i)

theorem zero_mem_of_isClosedSet {X : Set Ordinal} (hX : IsClosedSet X) : (0 : Ordinal) ∈ X := by
  obtain ⟨a, ha⟩ := hX.1
  exact hX.2 a ha (zero_mem_acl a)

theorem mem_anf_of_isClosedSet {X : Set Ordinal} (hX : IsClosedSet X)
    {a x : Ordinal} (ha : a ∈ X) (hx : x ∈ anf a) : x ∈ X :=
  hX.2 a ha (Or.inl (Or.inr hx))

/-! ## Section 2: Pointwise Order (`pwLE`) and Closed Arithmetic Embeddings (§2) -/

/-- Pointwise partial ordering on finite sets of ordinals (`A ≤_pw B`). -/
def pwLE (A B : Finset Ordinal) : Prop :=
  ∃ h : A.card = B.card,
    ∀ (i : ℕ) (hi : i < A.card),
      (A.sort (· ≤ ·)).get ⟨i, by simp [hi]⟩ ≤
      (B.sort (· ≤ ·)).get ⟨i, by simp [← h, hi]⟩

theorem pwLE_refl (A : Finset Ordinal) : pwLE A A :=
  ⟨rfl, fun _ _ => le_refl _⟩

theorem pwLE_trans {A B C : Finset Ordinal} (h1 : pwLE A B) (h2 : pwLE B C) :
    pwLE A C := by
  obtain ⟨hc1, hf1⟩ := h1
  obtain ⟨hc2, hf2⟩ := h2
  refine ⟨hc1.trans hc2, fun i hi => ?_⟩
  exact le_trans (hf1 i hi) (hf2 i (hc1 ▸ hi))

theorem pwLE_antisymm {A B : Finset Ordinal} (h1 : pwLE A B) (h2 : pwLE B A) :
    A = B := by
  obtain ⟨hc1, hf1⟩ := h1
  obtain ⟨_, hf2⟩ := h2
  have hsort : A.sort (· ≤ ·) = B.sort (· ≤ ·) := by
    apply List.ext_getElem
    · simp [hc1]
    · intro i hA hB
      have hi : i < A.card := by simpa using hA
      exact le_antisymm (hf1 i hi) (hf2 i (hc1 ▸ hi))
  ext x
  rw [← Finset.mem_sort (· ≤ ·) (s := A), hsort, Finset.mem_sort (· ≤ ·) (s := B)]

theorem pwLE_card {A B : Finset Ordinal} (h : pwLE A B) : A.card = B.card := h.1

/-- Closed arithmetic embedding on a set `X` of ordinals (§2). -/
structure IsClosedArithEmb (X : Set Ordinal) (h : Ordinal → Ordinal) : Prop where
  strictMono : StrictMonoOn h X
  map_indec : ∀ x ∈ X, IsIndec x → IsIndec (h x)
  map_anf_sum : ∀ a ∈ X, h a = ((anf a).map h).sum

theorem IsClosedArithEmb.map_zero {X : Set Ordinal} {h : Ordinal → Ordinal}
    (he : IsClosedArithEmb X h) (h0 : (0 : Ordinal) ∈ X) : h 0 = 0 := by
  have := he.map_anf_sum 0 h0
  simpa [anf_zero] using this

theorem IsClosedArithEmb.anf_map {X : Set Ordinal} {h : Ordinal → Ordinal}
    (hX : IsClosedSet X) (he : IsClosedArithEmb X h) {a : Ordinal} (ha : a ∈ X) :
    anf (h a) = (anf a).map h := by
  rw [he.map_anf_sum a ha]
  apply anf_eq_of_isIndec_pairwise_ge
  · intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact he.map_indec x (mem_anf_of_isClosedSet hX ha hx) (anf_mem_isIndec hx)
  · rw [List.pairwise_map]
    exact (anf_pairwise_ge a).imp_of_mem fun {x y} hx hy hxy =>
      (he.strictMono.le_iff_le (mem_anf_of_isClosedSet hX ha hy)
        (mem_anf_of_isClosedSet hX ha hx)).mpr hxy

/-- Key monotonicity remark (§2, p. 176): if `h₁, h₂` are closed arithmetic embeddings
    on a closed set `X` with `h₁ ξ ≤ h₂ ξ` for all indecomposables `ξ ∈ X`, then
    `h₁ a ≤ h₂ a` for all `a ∈ X`. -/
theorem IsClosedArithEmb.le_of_indec_le {X : Set Ordinal} {h₁ h₂ : Ordinal → Ordinal}
    (hX : IsClosedSet X) (he₁ : IsClosedArithEmb X h₁) (he₂ : IsClosedArithEmb X h₂)
    (hind : ∀ ξ ∈ X, IsIndec ξ → h₁ ξ ≤ h₂ ξ) :
    ∀ a ∈ X, h₁ a ≤ h₂ a := by
  intro a ha
  rw [he₁.map_anf_sum a ha, he₂.map_anf_sum a ha]
  have hsum_le : ∀ l : List Ordinal,
      (∀ ξ ∈ l, h₁ ξ ≤ h₂ ξ) → (l.map h₁).sum ≤ (l.map h₂).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hl x (by simp)) (ih (fun y hy => hl y (by simp [hy])))
  exact hsum_le (anf a) fun ξ hξ =>
    hind ξ (mem_anf_of_isClosedSet hX ha hξ) (anf_mem_isIndec hξ)

/-- Unique closed arithmetic extension of a map `g` on indecomposables. -/
def extArith (g : Ordinal → Ordinal) (a : Ordinal) : Ordinal :=
  ((anf a).map g).sum

theorem extArith_of_isIndec (g : Ordinal → Ordinal) {p : Ordinal} (hp : IsIndec p) :
    extArith g p = g p := by
  simp [extArith, anf_of_isIndec hp]

theorem extArith_zero (g : Ordinal → Ordinal) : extArith g 0 = 0 := by
  simp [extArith, anf_zero]

theorem extArith_unique {X : Set Ordinal} {h : Ordinal → Ordinal}
    (he : IsClosedArithEmb X h) {a : Ordinal} (ha : a ∈ X) :
    h a = extArith h a :=
  he.map_anf_sum a ha

/-! ## Section 3: Core Structure Theorem Interface & Revision Lemma (§2) -/

/-- The Core Structure Theorem (Carlson–Wilken 2012, §2, pp. 177–179) for `ℛ₁⁺`,
    assuming every pattern is covered. -/
structure CoreStructure where
  /-- The `<₁` relation on ordinals. -/
  r1 : Ordinal → Ordinal → Prop
  /-- The core of `ℛ₁⁺`. -/
  core : Set Ordinal
  /-- Clause 1: the core is downward closed (an ordinal). -/
  core_down : ∀ {a b}, b ∈ core → a < b → a ∈ core
  /-- `<₁` is transitive and contained in `<`. -/
  r1_lt : ∀ {a b}, r1 a b → a < b
  r1_trans : ∀ {a b c}, r1 a b → r1 b c → r1 a c
  /-- `<₁` respects `<`. -/
  r1_respects : ∀ {a b c}, a < b → b < c → r1 a c → r1 a b
  /-- If `a <₁ b`, then `a` is indecomposable. -/
  r1_indec : ∀ {a b}, r1 a b → IsIndec a
  /-- If `a <₁ b`, then `a` is a limit of indecomposables. -/
  r1_limit_indec : ∀ {a b}, r1 a b → IsLimitIndec a
  /-- `lh(a)`: greatest `b` with `a ≤₁ b` (for `a ∈ core`). -/
  lh : Ordinal → Ordinal
  /-- `a ≤ lh(a)`. -/
  le_lh : ∀ {a}, a ∈ core → a ≤ lh a
  /-- `lh(a) ∈ core` whenever `a ∈ core`. -/
  lh_mem_core : ∀ {a}, a ∈ core → lh a ∈ core
  /-- `a ≤₁ lh(a)` (i.e. `a = lh a ∨ r1 a (lh a)`). -/
  r1_or_eq_lh : ∀ {a}, a ∈ core → a = lh a ∨ r1 a (lh a)
  /-- Maximality of `lh(a)`: no `b > lh(a)` satisfies `a <₁ b`. -/
  lh_max : ∀ {a b}, a ∈ core → r1 a b → b ≤ lh a
  /-- Isominimal finite closed subsets of `core`. -/
  isIso : Finset Ordinal → Prop
  isIso_closed : ∀ {X}, isIso X → IsClosedSet (X : Set Ordinal)
  isIso_sub_core : ∀ {X}, isIso X → (X : Set Ordinal) ⊆ core
  /-- Every `a ∈ core` belongs to some isominimal set. -/
  core_mem_iso : ∀ {a}, a ∈ core → ∃ X, isIso X ∧ a ∈ X
  /-- Finite unions of isominimal sets are isominimal (§2, p. 176). -/
  isIso_union : ∀ {X Y}, isIso X → isIso Y → isIso (X ∪ Y)
  /-- Clause 2 (pw-minimality): if `X` is isominimal and `h` covers `X` into `core`,
      then `X ≤_pw h[X]`. -/
  isIso_pw_min : ∀ {X h}, isIso X →
    IsClosedArithEmb (X : Set Ordinal) h →
    (∀ a ∈ X, ∀ b ∈ X, r1 a b → r1 (h a) (h b)) →
    ∀ a ∈ X, a ≤ h a
  /-- Clause 3: covering extension for isominimal sets `X ⊆ Y`. -/
  cover_ext : ∀ {X Y h}, isIso X → isIso Y → X ⊆ Y →
    IsClosedArithEmb (X : Set Ordinal) h →
    (∀ a ∈ X, ∀ b ∈ X, r1 a b → r1 (h a) (h b)) →
    (∀ x ∈ X, h x ∈ core) →
    ∃ h', IsClosedArithEmb (Y : Set Ordinal) h' ∧
      (∀ x ∈ X, h' x = h x) ∧
      (∀ a ∈ Y, ∀ b ∈ Y, r1 a b → r1 (h' a) (h' b)) ∧
      (∀ y ∈ Y, h' y ∈ core)
  /-- Clause 4: if `X` is isominimal and `a ∈ X`, then `lh(a) ∈ X`. -/
  iso_lh_mem : ∀ {X a}, isIso X → a ∈ X → lh a ∈ X
  /-- Clause 5: if `X` is isominimal, `a ∈ X`, and `ξ <₁ a`, then `ξ ∈ X`. -/
  iso_r1_mem : ∀ {X a ξ}, isIso X → a ∈ X → r1 ξ a → ξ ∈ X
  /-- If `a ∈ core` is a limit of indecomposables, then `a <₁ a + 1`. -/
  r1_succ_of_limit_indec : ∀ {a}, a ∈ core → IsLimitIndec a → r1 a (a + 1)

namespace CoreStructure

variable (C : CoreStructure)

/-- Weak `<₁` relation: `a ≤₁ b ↔ a = b ∨ a <₁ b`. -/
def r1LE (a b : Ordinal) : Prop := a = b ∨ C.r1 a b

/-- `a <₁ b` iff `a < b ≤ lh(a)` for `a ∈ core`. -/
theorem r1_iff_lt_le_lh {a b : Ordinal} (ha : a ∈ C.core) :
    C.r1 a b ↔ a < b ∧ b ≤ C.lh a := by
  constructor
  · intro h
    exact ⟨C.r1_lt h, C.lh_max ha h⟩
  · rintro ⟨h1, h2⟩
    rcases C.r1_or_eq_lh ha with heq | hr
    · exact absurd (lt_of_lt_of_le h1 (heq ▸ h2)) (lt_irrefl a)
    · rcases eq_or_lt_of_le h2 with rfl | hlt
      · exact hr
      · exact C.r1_respects h1 hlt hr

/-- For any `a ∈ core`, `a <₁ a + 1 ↔ IsLimitIndec a` (§2, p. 179). -/
theorem r1_succ_iff_limit_indec {a : Ordinal} (ha : a ∈ C.core) :
    C.r1 a (a + 1) ↔ IsLimitIndec a :=
  ⟨C.r1_limit_indec, C.r1_succ_of_limit_indec ha⟩

/-- A *covering* of a finite closed set `X`. -/
def IsCovering (X : Finset Ordinal) (h : Ordinal → Ordinal) : Prop :=
  IsClosedArithEmb (X : Set Ordinal) h ∧
  (∀ a ∈ X, ∀ b ∈ X, C.r1 a b → C.r1 (h a) (h b))

/-- A *covering* of `X` into `core`. -/
def IsCoveringIntoCore (X : Finset Ordinal) (h : Ordinal → Ordinal) : Prop :=
  C.IsCovering X h ∧ ∀ x ∈ X, h x ∈ C.core

/-- **Revision Lemma** (Carlson–Wilken 2012, §2, p. 177).
    If `X < Y`, `X ∪ Y` is closed, `¬ (X <₁ Y)`, `h` covers `X ∪ Y`, and `f` covers `X`
    with `f x ≤ h x` for all `x ∈ X`, then defining `g(ξ) = f(ξ)` for indecomposables
    `ξ ∈ X` and `g(ξ) = h(ξ)` for indecomposables `ξ ∈ Y` yields a closed arithmetic
    extension `h' = extArith g` extending `f` on `X`, agreeing with `h` on
    indecomposables in `Y`, and satisfying `h' z ≤ h z` for all `z ∈ X ∪ Y`. -/
theorem revision_lemma {X Y : Finset Ordinal} {h f : Ordinal → Ordinal}
    (hXY_lt : ∀ x ∈ X, ∀ y ∈ Y, x < y)
    (hclosed : IsClosedSet ((X ∪ Y : Finset Ordinal) : Set Ordinal))
    (_hno_r1 : ∀ x ∈ X, ∀ y ∈ Y, ¬ C.r1 x y)
    (hh : C.IsCovering (X ∪ Y) h)
    (hf : C.IsCovering X f)
    (hf_le : ∀ x ∈ X, f x ≤ h x) :
    let g : Ordinal → Ordinal := fun ξ => if ξ ∈ X then f ξ else h ξ
    let h' := extArith g
    (∀ x ∈ X, h' x = f x) ∧
    (∀ y ∈ Y, IsIndec y → h' y = h y) ∧
    (∀ z ∈ X ∪ Y, h' z ≤ h z) := by
  intro g h'
  have hg_le : ∀ ξ ∈ X ∪ Y, IsIndec ξ → g ξ ≤ h ξ := by
    intro ξ _ _
    simp only [g]
    split_ifs with hx
    · exact hf_le ξ hx
    · exact le_refl _
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hfx := hf.1.map_anf_sum x hx
    rw [hfx]
    simp only [h', extArith]
    congr 1
    apply List.map_congr_left
    intro ξ hξ
    have hξ_mem : ξ ∈ X := by
      have hξ_in : ξ ∈ X ∪ Y := mem_anf_of_isClosedSet hclosed (Finset.mem_union_left Y hx) hξ
      rcases Finset.mem_union.mp hξ_in with h1 | h2
      · exact h1
      · exact absurd (lt_of_lt_of_le (hXY_lt x hx ξ h2) (anf_head_le x ξ hξ)) (lt_irrefl x)
    simp [g, hξ_mem]
  · intro y hy hind
    have hnotX : y ∉ X := fun hx => lt_irrefl y (hXY_lt y hx y hy)
    simp [h', extArith_of_isIndec g hind, g, hnotX]
  · intro z hz
    rw [hh.1.map_anf_sum z hz]
    simp only [h', extArith]
    have hsum_le : ∀ l : List Ordinal,
        (∀ ξ ∈ l, g ξ ≤ h ξ) → (l.map g).sum ≤ (l.map h).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hl x (by simp)) (ih (fun y hy => hl y (by simp [hy])))
    exact hsum_le (anf z) fun ξ hξ =>
      hg_le ξ (mem_anf_of_isClosedSet hclosed hz hξ) (anf_mem_isIndec hξ)

end CoreStructure

/-! ## Section 4: Relativized Isominimality (§3, Defs. 3.1–3.6, Lemmas 3.2–3.8, Thm. 3.9) -/

/-- A set `Y` of ordinals is *`α`-closed* if `α^P ∪ Y` is closed (Def. 3.1). -/
def IsAlphaClosed (α : Ordinal) (Y : Set Ordinal) : Prop :=
  IsClosedSet (Set.Iio (nextIndec α) ∪ Y)

/-- Lemma 3.2(2): `α`-closed sets are closed under arbitrary unions. -/
theorem isAlphaClosed_union {α : Ordinal} {Y₁ Y₂ : Set Ordinal}
    (h₁ : IsAlphaClosed α Y₁) (h₂ : IsAlphaClosed α Y₂) :
    IsAlphaClosed α (Y₁ ∪ Y₂) := by
  have heq : Set.Iio (nextIndec α) ∪ (Y₁ ∪ Y₂) =
      (Set.Iio (nextIndec α) ∪ Y₁) ∪ (Set.Iio (nextIndec α) ∪ Y₂) := by
    ext x; simp [or_left_comm, or_assoc]
  unfold IsAlphaClosed
  rw [heq]
  exact isClosedSet_union h₁ h₂

/-- Lemma 3.2(2) (indexed version): `α`-closed sets are closed under arbitrary unions. -/
theorem isAlphaClosed_iUnion {α : Ordinal} {ι : Type*} [Nonempty ι] {F : ι → Set Ordinal}
    (hF : ∀ i, IsAlphaClosed α (F i)) : IsAlphaClosed α (⋃ i, F i) := by
  have heq : Set.Iio (nextIndec α) ∪ (⋃ i, F i) = ⋃ i, (Set.Iio (nextIndec α) ∪ F i) := by
    ext x; simp [Set.mem_iUnion]
    exact ⟨fun h => h.elim (fun hx => ⟨Classical.arbitrary ι, Or.inl hx⟩)
        (fun ⟨i, hi⟩ => ⟨i, Or.inr hi⟩),
      fun ⟨i, hi⟩ => hi.elim Or.inl (fun h => Or.inr ⟨i, h⟩)⟩
  unfold IsAlphaClosed
  rw [heq]
  exact isClosedSet_iUnion hF

/-- If `a` is nonzero and `b < a^P`, then `a^P` is invariant under replacing `a`
    by its largest component (`Lemma 3.2(4)` / `Lemma 3.7(3)`). -/
theorem nextIndec_eq_of_head_anf {a : Ordinal} (ha : a ≠ 0) :
    nextIndec (ω ^ Ordinal.log ω a) = nextIndec a := by
  have hp0 : ω ^ Ordinal.log ω a ≠ 0 := ne_of_gt (Ordinal.opow_pos _ Ordinal.omega0_pos)
  simp [nextIndec, ha, hp0, Ordinal.log_opow Ordinal.one_lt_omega0]

/-- Lemma 3.2(3): the least element of a nonempty `α`-closed set `Y ⊆ [α^P, ∞)`
    is indecomposable. -/
theorem isIndec_min_of_isAlphaClosed {α : Ordinal} {Y : Set Ordinal}
    (hY : IsAlphaClosed α Y) (hsub : Y ⊆ Set.Ici (nextIndec α))
    {m : Ordinal} (hm : m ∈ Y) (hmin : ∀ y ∈ Y, m ≤ y) :
    IsIndec m := by
  have hm_ge : nextIndec α ≤ m := hsub hm
  have hm_ne : m ≠ 0 := ne_of_gt (lt_of_lt_of_le (nextIndec_isIndec α).1 hm_ge)
  have hhead_mem : ω ^ Ordinal.log ω m ∈ Set.Iio (nextIndec α) ∪ Y := by
    have hmem_anf : ω ^ Ordinal.log ω m ∈ anf m := by
      rw [anf]; simp [hm_ne]
    exact hY.2 m (Or.inr hm) (Or.inl (Or.inr hmem_anf))
  have hhead_ge : nextIndec α ≤ ω ^ Ordinal.log ω m := by
    by_contra hlt
    push Not at hlt
    have hle_next : nextIndec (ω ^ Ordinal.log ω m) ≤ nextIndec α :=
      nextIndec_le_of_isIndec_of_lt (nextIndec_isIndec α) hlt
    rw [nextIndec_eq_of_head_anf hm_ne] at hle_next
    exact not_lt.mpr (le_trans hle_next hm_ge) (lt_nextIndec m)
  rcases hhead_mem with hlt | hmemY
  · exact absurd hlt (not_lt.mpr hhead_ge)
  · have hle_m : ω ^ Ordinal.log ω m ≤ m := Ordinal.opow_log_le_self ω hm_ne
    have hm_eq : m = ω ^ Ordinal.log ω m := le_antisymm (hmin _ hmemY) hle_m
    exact hm_eq ▸ isIndec_opow_omega _

/-- A finite set `Y ⊆ [α^P, core)` is *`α`-isominimal* (Def. 3.6) if it is `α`-closed
    and `pwLE`-minimal among its `α`-coverings. In Carlson–Wilken 2012, we record the
    properties guaranteed by **Lemma 3.7**, **Lemma 3.8**, and **Theorem 3.9** as a
    clean interface `RelIsoStructure` extending `CoreStructure`. -/
structure RelIsoStructure extends CoreStructure where
  /-- `isAlphaIso α Y`: `Y` is a finite `α`-isominimal subset of `[α^P, core)`. -/
  isAlphaIso : Ordinal → Finset Ordinal → Prop
  /-- `Y` is `α`-closed. -/
  alphaIso_closed : ∀ {α Y}, isAlphaIso α Y → IsAlphaClosed α (Y : Set Ordinal)
  /-- `Y ⊆ [α^P, core)`. -/
  alphaIso_ge : ∀ {α Y}, isAlphaIso α Y → ∀ y ∈ Y, nextIndec α ≤ y
  alphaIso_sub_core : ∀ {α Y}, isAlphaIso α Y → (Y : Set Ordinal) ⊆ core
  /-- Lemma 3.7(2): `Y` is `0`-isominimal iff `{0} ∪ Y` is isominimal. -/
  alphaIso_zero_iff : ∀ {Y : Finset Ordinal},
    (∀ y ∈ Y, 0 < y) → (isAlphaIso 0 Y ↔ isIso (insert 0 Y))
  /-- Lemma 3.7(4): if `Y` is `α`-isominimal and `α ≤ β`, then `Y ∩ [β^P, ∞)` is `β`-isominimal. -/
  alphaIso_restrict : ∀ {α β Y}, isAlphaIso α Y → α ≤ β →
    isAlphaIso β (Y.filter (fun y => nextIndec β ≤ y))
  /-- Closure under binary unions (`α`-isominimal analogue of §2 p. 176). -/
  alphaIso_union : ∀ {α Y₁ Y₂}, isAlphaIso α Y₁ → isAlphaIso α Y₂ → isAlphaIso α (Y₁ ∪ Y₂)
  /-- Theorem 3.9(1): the union of `α`-isominimal sets is `[α^P, core)`. -/
  exists_alphaIso_mem : ∀ {α β}, α ∈ core → β ∈ core → nextIndec α ≤ β →
    ∃ Y, isAlphaIso α Y ∧ β ∈ Y
  /-- Theorem 3.9(4): if `Y` is `α`-isominimal and `β ∈ Y`, then `lh(β) ∈ Y`. -/
  alphaIso_lh_mem : ∀ {α Y β}, isAlphaIso α Y → β ∈ Y → lh β ∈ Y
  /-- Theorem 3.9(5): if `Y` is `α`-isominimal, `β ∈ Y`, and `α < ξ <₁ β`, then `ξ ∈ Y`. -/
  alphaIso_r1_mem : ∀ {α Y β ξ}, isAlphaIso α Y → β ∈ Y → α < ξ → r1 ξ β → ξ ∈ Y
  /-- Lemma 4.1: splitting `Y₁ ∪ Y₂` when `α^P ≤ Y₁ < Y₂`, `α' = max Y₁`, and `¬ (Y₁ <₁ Y₂)`. -/
  alphaIso_union_iff : ∀ {α α' : Ordinal} {Y₁ Y₂ : Finset Ordinal},
    (∀ y ∈ Y₁, nextIndec α ≤ y) →
    (∀ y₁ ∈ Y₁, ∀ y₂ ∈ Y₂, y₁ < y₂) →
    IsAlphaClosed α ((Y₁ ∪ Y₂ : Finset Ordinal) : Set Ordinal) →
    α' ∈ Y₁ → (∀ y ∈ Y₁, y ≤ α') →
    (∀ y₁ ∈ Y₁, ∀ y₂ ∈ Y₂, ¬ r1 y₁ y₂) →
    (isAlphaIso α (Y₁ ∪ Y₂) ↔ isAlphaIso α Y₁ ∧ isAlphaIso α' Y₂)
  /-- Lemma 4.2: block-one criterion for `α`-isominimality. -/
  alphaIso_of_min_block : ∀ {α β : Ordinal} {Z : Finset Ordinal},
    α < β → IsAlphaClosed α (Z : Set Ordinal) →
    β ∈ Z → (∀ z ∈ Z, β ≤ z) →
    (isAlphaIso α Z ↔ lh β ∈ Z ∧ isAlphaIso β (Z.filter (fun z => nextIndec β ≤ z)))
  /-- Lemma 4.3: hereditary `α₁`-isominimality. -/
  alphaIso_hereditary : ∀ {α₁ α₂ : Ordinal} {Y₁ Y₂ : Finset Ordinal},
    α₁ < α₂ →
    (∀ y ∈ Y₁, α₂ < y) →
    Y₂ ⊆ Y₁ →
    isAlphaIso α₁ Y₁ →
    isAlphaIso α₂ Y₂ →
    isAlphaIso α₁ Y₂

/-! ## Section 5: Uniqueness of Inclusion-Minimal Isominimal Sets (§4, Def. 4.4, Lemma 4.5, Thm. 4.6) -/

namespace RelIsoStructure

variable (R : RelIsoStructure)

/-- Helper: `M` is the unique inclusion-least `α`-isominimal set containing `β`. -/
def IsLeastAlphaIso (α β : Ordinal) (M : Finset Ordinal) : Prop :=
  R.isAlphaIso α M ∧ β ∈ M ∧ ∀ Z, R.isAlphaIso α Z → β ∈ Z → M ⊆ Z

/-- Uniqueness of `M(α, β)` whenever it exists. -/
theorem isLeastAlphaIso_unique {α β : Ordinal} {M₁ M₂ : Finset Ordinal}
    (h₁ : R.IsLeastAlphaIso α β M₁) (h₂ : R.IsLeastAlphaIso α β M₂) :
    M₁ = M₂ :=
  Finset.Subset.antisymm (h₁.2.2 M₂ h₂.1 h₂.2.1) (h₂.2.2 M₁ h₁.1 h₁.2.1)

/-- `IsLeastAlphaIso` for a finite set `Z`. -/
def IsLeastAlphaIsoSet (α : Ordinal) (Z M : Finset Ordinal) : Prop :=
  R.isAlphaIso α M ∧ Z ⊆ M ∧ ∀ W, R.isAlphaIso α W → Z ⊆ W → M ⊆ W

/-- If `M(α, β)` exists for each `β ∈ Z`, then `M(α, Z) = ⋃_{β ∈ Z} M(α, β)` exists
    (Carlson–Wilken 2012, Lemma 4.5 opening remark, p. 184). -/
theorem isLeastAlphaIsoSet_of_forall {α : Ordinal} {Z : Finset Ordinal}
    (hne : Z.Nonempty)
    (h : ∀ β ∈ Z, ∃ M, R.IsLeastAlphaIso α β M) :
    ∃ M, R.IsLeastAlphaIsoSet α Z M := by
  classical
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a =>
    obtain ⟨M, hM⟩ := h a (by simp)
    refine ⟨M, hM.1, Finset.singleton_subset_iff.mpr hM.2.1, ?_⟩
    intro W hW hsub
    exact hM.2.2 W hW (Finset.singleton_subset_iff.mp hsub)
  | cons a s ha hs ih =>
    obtain ⟨Ma, hMa⟩ := h a (by simp)
    obtain ⟨Ms, hMs⟩ := ih (fun b hb => h b (by simp [hb]))
    refine ⟨Ma ∪ Ms, R.alphaIso_union hMa.1 hMs.1, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_cons.mp hx with rfl | hx
      · exact Finset.mem_union_left _ hMa.2.1
      · exact Finset.mem_union_right _ (hMs.2.1 hx)
    · intro W hW hsub
      exact Finset.union_subset
        (hMa.2.2 W hW (hsub (by simp)))
        (hMs.2.2 W hW (fun x hx => hsub (by simp [hx])))

/-- **Theorem 4.6** (Carlson–Wilken 2012, p. 185): assuming Lemma 4.5 at `α = 0`,
    every nonzero ordinal `β` in the core of `ℛ₁⁺` has a unique inclusion-minimal
    isominimal set containing it (namely `insert 0 M(0, β)`). -/
theorem thm_4_6_of_lemma_4_5 {β : Ordinal}
    (hβ : β ∈ R.core) (hβ0 : 0 < β)
    (h45 : ∀ α β, α ∈ R.core → β ∈ R.core → nextIndec α ≤ β →
      ∃ M, R.IsLeastAlphaIso α β M) :
    ∃! M : Finset Ordinal,
      R.isIso M ∧ β ∈ M ∧ ∀ Z, R.isIso Z → β ∈ Z → M ⊆ Z := by
  have h0_core : (0 : Ordinal) ∈ R.core := R.core_down hβ hβ0
  have hle : nextIndec 0 ≤ β := by
    simp [nextIndec]
    exact Order.one_le_iff_pos.mpr hβ0
  obtain ⟨M₀, hM₀_iso, hM₀_mem, hM₀_min⟩ := h45 0 β h0_core hβ hle
  have hM₀_pos : ∀ y ∈ M₀, 0 < y := fun y hy =>
    Order.one_le_iff_pos.mp (by simpa [nextIndec] using R.alphaIso_ge hM₀_iso y hy)
  refine ⟨insert 0 M₀, ?_, ?_⟩
  · refine ⟨(R.alphaIso_zero_iff hM₀_pos).mp hM₀_iso, Finset.mem_insert_of_mem hM₀_mem, ?_⟩
    intro Z hZ hβZ
    let Zpos := Z.erase 0
    have hZpos_pos : ∀ y ∈ Zpos, 0 < y := fun y hy =>
      pos_iff_ne_zero.mpr (Finset.ne_of_mem_erase hy)
    have h0Z : (0 : Ordinal) ∈ Z := zero_mem_of_isClosedSet (R.isIso_closed hZ)
    have hZ_eq : insert 0 Zpos = Z := Finset.insert_erase h0Z
    have hZpos_iso : R.isAlphaIso 0 Zpos :=
      (R.alphaIso_zero_iff hZpos_pos).mpr (by rwa [hZ_eq])
    have hβZpos : β ∈ Zpos := Finset.mem_erase.mpr ⟨ne_of_gt hβ0, hβZ⟩
    have hsub := hM₀_min Zpos hZpos_iso hβZpos
    rw [← hZ_eq]
    exact Finset.insert_subset_insert 0 hsub
  · intro M₁ ⟨h₁_iso, h₁_mem, h₁_min⟩
    have hM₀_full_iso : R.isIso (insert 0 M₀) := (R.alphaIso_zero_iff hM₀_pos).mp hM₀_iso
    have hsub1 : M₁ ⊆ insert 0 M₀ := h₁_min _ hM₀_full_iso (Finset.mem_insert_of_mem hM₀_mem)
    have h0M₁ : (0 : Ordinal) ∈ M₁ := zero_mem_of_isClosedSet (R.isIso_closed h₁_iso)
    let M₁pos := M₁.erase 0
    have hM₁pos_pos : ∀ y ∈ M₁pos, 0 < y := fun y hy =>
      pos_iff_ne_zero.mpr (Finset.ne_of_mem_erase hy)
    have hM₁_eq : insert 0 M₁pos = M₁ := Finset.insert_erase h0M₁
    have hM₁pos_iso : R.isAlphaIso 0 M₁pos :=
      (R.alphaIso_zero_iff hM₁pos_pos).mpr (by rwa [hM₁_eq])
    have hsub2 : M₀ ⊆ M₁pos := hM₀_min M₁pos hM₁pos_iso (Finset.mem_erase.mpr ⟨ne_of_gt hβ0, h₁_mem⟩)
    exact Finset.Subset.antisymm hsub1 (by rw [← hM₁_eq]; exact Finset.insert_subset_insert 0 hsub2)

end RelIsoStructure

/-! ## Section 6: `R1Calculator` Checks Below `ε₀` (`by decide`) -/

section R1Checks

open R1Calculator

private def nf0 : ONote := 0
private def nf1 : ONote := 1
private def nfOmega : ONote := ONote.oadd 1 1 0
private def nfOmegaPlus1 : ONote := ONote.oadd 1 1 1
private def nfOmegaPlus2 : ONote := ONote.oadd 1 1 2
private def nfOmegaSq : ONote := ONote.oadd 2 1 0
private def nfOmegaSqPlus2 : ONote := ONote.oadd 2 1 2
private def nfOmegaSqPlus3 : ONote := ONote.oadd 2 1 3

/-- `lh(0) = 0`: `0` is not a limit of indecomposables. -/
theorem r1_endpoint_0 : endpoint nf0 = nf0 := by decide

/-- `lh(1) = 1`: `1 = 0^P`, so `1` is not a limit of indecomposables. -/
theorem r1_endpoint_1 : endpoint nf1 = nf1 := by decide

/-- Pure `R₁` check: `endpoint(ω) = ω + 1`. (Contrast with additive `R₁⁺`:
    in `R₁⁺`, `ω` is NOT a limit of indecomposables since the only indecomposable `< ω` is `1`.) -/
theorem r1_endpoint_omega : endpoint nfOmega = nfOmegaPlus1 := by decide
theorem r1_intervalCheck_omega_plus1 :
    intervalCheck ⟨nfOmega, by decide⟩ ⟨nfOmegaPlus1, by decide⟩ = true := by decide
theorem r1_intervalCheck_omega_plus2 :
    intervalCheck ⟨nfOmega, by decide⟩ ⟨nfOmegaPlus2, by decide⟩ = false := by decide

/-- Pure `R₁` check: `endpoint(ω²) = ω² + 2`. -/
theorem r1_endpoint_omegaSq : endpoint nfOmegaSq = nfOmegaSqPlus2 := by decide
theorem r1_intervalCheck_omegaSq_plus2 :
    intervalCheck ⟨nfOmegaSq, by decide⟩ ⟨nfOmegaSqPlus2, by decide⟩ = true := by decide
theorem r1_intervalCheck_omegaSq_plus3 :
    intervalCheck ⟨nfOmegaSq, by decide⟩ ⟨nfOmegaSqPlus3, by decide⟩ = false := by decide

end R1Checks

#print axioms LogicUnity.CrossRepo.RnCarlsonWilken2012NormalForms.isIndec_iff_exists_opow
#print axioms LogicUnity.CrossRepo.RnCarlsonWilken2012NormalForms.anf_sum
#print axioms LogicUnity.CrossRepo.RnCarlsonWilken2012NormalForms.anf_eq_of_isIndec_pairwise_ge
#print axioms LogicUnity.CrossRepo.RnCarlsonWilken2012NormalForms.CoreStructure.revision_lemma
#print axioms LogicUnity.CrossRepo.RnCarlsonWilken2012NormalForms.isIndec_min_of_isAlphaClosed
#print axioms LogicUnity.CrossRepo.RnCarlsonWilken2012NormalForms.RelIsoStructure.isLeastAlphaIsoSet_of_forall
#print axioms LogicUnity.CrossRepo.RnCarlsonWilken2012NormalForms.RelIsoStructure.thm_4_6_of_lemma_4_5
#print axioms LogicUnity.CrossRepo.RnCarlsonWilken2012NormalForms.r1_endpoint_omega
#print axioms LogicUnity.CrossRepo.RnCarlsonWilken2012NormalForms.r1_endpoint_omegaSq

end LogicUnity.CrossRepo.RnCarlsonWilken2012NormalForms
