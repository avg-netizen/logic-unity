import LogicUnity.CrossRepo.RnAdditiveComponents
import R1Calculator.Correctness

/-!
# RnElementaryNormalForms: Carlson & Wilken (2012) Normal Forms for Elementary Patterns (Components 3 & 6)

Formalizes Sections 2–4 of Timothy J. Carlson and Gunnar Wilken,
*Normal Forms for Elementary Patterns*, Journal of Symbolic Logic 77(1), 2012, pp. 174–194:

1. **Additive Normal Form, Arithmetic Closure, and Closed Arithmetic Embeddings (§2)**:
   - Indecomposable (additive principal) ordinals `Indec`, next indecomposable `nextIndec` (`α^p`),
     Cantor additive normal form `anf`, arithmetic closure `acl`, closed finite sets `IsClosed`,
     and unique extension `extendArith` of strictly monotone maps on indecomposables.
   - Unconditional **Revision Lemma** for any additive `R₁⁺` presentation `presents (· ≤ 1) true Q`.
   - `CoreStructure Q hQ core` interface (Carlson & Wilken 2012 §2 Core Structure Theorem (1)–(5))
     and its §2 consequences: union of isominimal sets, prefix isominimality under `X < Y ∧ X ≰₁ Y`,
     existence and uniqueness of `lh(α)`, `αᵢ₊₁ = αᵢ^p ↔ lh(αᵢ₊₁) = αᵢ₊₁`, and
     `α <_1 α + 1 ↔ α` is a limit of indecomposable ordinals.

2. **Relativized Isominimality (§3)**:
   - `α`-closed sets (`Def 3.1`, `Lemma 3.2(1–4)`), relative pattern `[X : Y]` (`Def 3.3`,
     `Lemma 3.4(1–2)`), `α`-isomorphism, `α`-covering, `α`-isominimality (`Def 3.5–3.6`),
     `Lemma 3.7(1–4)`, `Lemma 3.8`, and the full **Relativized Core Structure Theorem 3.9(1–5)**.

3. **Uniqueness of Minimal Isominimal Sets — Normal Forms (§4)**:
   - `Lemma 4.1`, `Lemma 4.2`, `Lemma 4.3`, block decomposition (`Def 4.4`),
     **`Lemma 4.5`** (unique inclusion-smallest `α`-isominimal set `M(α, β)` and `M(α, Z)`), and
     **`Theorem 4.6`** (unique inclusion-smallest isominimal normal form `NF(β)` for every
     `β < core` and `NF(Z)` for every finite `Z ⊆ Iio core`).

4. **Concrete Normal-Form Computations and `R1Calculator` `< ε₀` Verification (`by decide`)**.
-/

namespace LogicUnity.CrossRepo.RnElementaryNormalForms

open Classical OriginalProblems.Patterns Ordinal Proofs.N27 Proofs.N61
open LogicUnity.CrossRepo.RnAdditiveComponents
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Indecomposables, `nextIndec` (`α^p`), Additive Normal Form, and `acl` -/

/-- An ordinal is indecomposable (additively principal) iff it is a power of `ω`. -/
def Indec (α : O) : Prop := ∃ ξ : O, α = (ω : O) ^ ξ

theorem indec_pos {α : O} (h : Indec α) : 0 < α := by
  rcases h with ⟨ξ, rfl⟩
  exact Ordinal.opow_pos ξ Ordinal.omega0_pos

theorem indec_ne_zero {α : O} (h : Indec α) : α ≠ 0 :=
  ne_of_gt (indec_pos h)

theorem indec_omega0_opow (ξ : O) : Indec ((ω : O) ^ ξ) := ⟨ξ, rfl⟩

theorem indec_one : Indec (1 : O) := ⟨0, by simp⟩

theorem indec_omega0 : Indec (ω : O) := ⟨1, by simp⟩

theorem indec_add_lt {α β γ : O} (hα : Indec α) (hβ : β < α) (hγ : γ < α) : β + γ < α := by
  rcases hα with ⟨ξ, rfl⟩
  exact Ordinal.isPrincipal_add_omega0_opow ξ hβ hγ

theorem indec_add_absorb {α β : O} (hβ : Indec β) (h : α < β) : α + β = β := by
  apply le_antisymm _ le_add_self
  have hsub : β ≤ β - α := by
    by_contra hlt
    have := indec_add_lt hβ h (lt_of_not_ge hlt)
    rw [Ordinal.add_sub_cancel_of_le (le_of_lt h)] at this
    exact lt_irrefl β this
  calc α + β ≤ α + (β - α) := add_le_add_right hsub α
    _ = β := Ordinal.add_sub_cancel_of_le (le_of_lt h)

theorem indec_iff_isPrincipal {α : O} : Indec α ↔ 0 < α ∧ Ordinal.IsPrincipal (· + ·) α := by
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨Ordinal.opow_pos ξ Ordinal.omega0_pos, Ordinal.isPrincipal_add_omega0_opow ξ⟩
  · rintro ⟨hpos, hp⟩
    rcases (Ordinal.isPrincipal_add_iff_zero_or_omega0_opow.mp hp).resolve_left (ne_of_gt hpos)
      with ⟨ξ, hξ⟩
    exact ⟨ξ, hξ.symm⟩

/-- The largest indecomposable component of a nonzero ordinal `α` (and `0` for `α = 0`). -/
noncomputable def largestComp (α : O) : O :=
  if α = 0 then 0 else (ω : O) ^ (Ordinal.log ω α)

theorem largestComp_zero : largestComp 0 = 0 := if_pos rfl

theorem largestComp_of_ne_zero {α : O} (h : α ≠ 0) :
    largestComp α = (ω : O) ^ (Ordinal.log ω α) := if_neg h

theorem indec_largestComp {α : O} (h : α ≠ 0) : Indec (largestComp α) := by
  rw [largestComp_of_ne_zero h]
  exact indec_omega0_opow _

theorem largestComp_le (α : O) : largestComp α ≤ α := by
  by_cases h : α = 0
  · simp [h, largestComp]
  · rw [largestComp_of_ne_zero h]
    exact Ordinal.opow_log_le_self ω h

theorem largestComp_eq_self {α : O} (h : Indec α) : largestComp α = α := by
  rcases h with ⟨ξ, rfl⟩
  rw [largestComp_of_ne_zero (ne_of_gt (Ordinal.opow_pos ξ Ordinal.omega0_pos)),
      Ordinal.log_opow Ordinal.one_lt_omega0]

theorem lt_largestComp_mul_omega0 {α : O} (h : α ≠ 0) : α < largestComp α * ω := by
  rw [largestComp_of_ne_zero h, ← Ordinal.opow_succ]
  exact Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α

private theorem mul_nat_succ_comm (c : O) (n : ℕ) :
    c * ((n + 1 : ℕ) : O) = c + c * (n : O) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ih, add_assoc]
    congr 1
    rw [← ih, Nat.cast_succ, mul_add, mul_one]

theorem sub_largestComp_lt {α : O} (h : α ≠ 0) : α - largestComp α < α := by
  by_contra hge
  have hge' : α ≤ α - largestComp α := le_of_not_gt hge
  have hadd : largestComp α + α ≤ α := by
    calc largestComp α + α ≤ largestComp α + (α - largestComp α) :=
          add_le_add_right hge' _
      _ = α := Ordinal.add_sub_cancel_of_le (largestComp_le α)
  have hmul : ∀ n : ℕ, largestComp α * (n : O) ≤ α := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [mul_nat_succ_comm]
      exact (add_le_add_right ih _).trans hadd
  have hω : largestComp α * ω ≤ α := by
    rw [← Ordinal.iSup_natCast, Ordinal.mul_iSup]
    exact Ordinal.iSup_le hmul
  exact not_le_of_gt (lt_largestComp_mul_omega0 h) hω

/-- `nextIndec α` (`α^p`): the least indecomposable ordinal strictly greater than `α`. -/
noncomputable def nextIndec (α : O) : O :=
  if α = 0 then 1 else (ω : O) ^ (Ordinal.log ω α + 1)

theorem nextIndec_zero : nextIndec 0 = 1 := if_pos rfl

theorem nextIndec_of_ne_zero {α : O} (h : α ≠ 0) :
    nextIndec α = (ω : O) ^ (Ordinal.log ω α + 1) := if_neg h

theorem indec_nextIndec (α : O) : Indec (nextIndec α) := by
  by_cases h : α = 0
  · rw [h, nextIndec_zero]; exact indec_one
  · rw [nextIndec_of_ne_zero h]; exact indec_omega0_opow _

theorem lt_nextIndec (α : O) : α < nextIndec α := by
  by_cases h : α = 0
  · simp [h, nextIndec_zero]
  · rw [nextIndec_of_ne_zero h]
    exact Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α

theorem nextIndec_le_of_indec_of_lt {α β : O} (hβ : Indec β) (h : α < β) : nextIndec α ≤ β := by
  by_cases h0 : α = 0
  · rw [h0, nextIndec_zero]
    exact Order.one_le_iff_pos.mpr (indec_pos hβ)
  · rw [nextIndec_of_ne_zero h0]
    rcases hβ with ⟨ξ, rfl⟩
    apply Ordinal.opow_le_opow_right Ordinal.omega0_pos
    have hlog : Ordinal.log ω α < ξ := by
      by_contra hge
      have hle : ξ ≤ Ordinal.log ω α := le_of_not_gt hge
      have : (ω : O) ^ ξ ≤ α :=
        (Ordinal.opow_le_opow_right Ordinal.omega0_pos hle).trans (Ordinal.opow_log_le_self ω h0)
      exact not_le_of_gt h this
    exact Order.succ_le_of_lt hlog

theorem nextIndec_isLeast (α : O) : IsLeast {β : O | Indec β ∧ α < β} (nextIndec α) :=
  ⟨⟨indec_nextIndec α, lt_nextIndec α⟩, fun _ ⟨h1, h2⟩ => nextIndec_le_of_indec_of_lt h1 h2⟩

theorem nextIndec_mono {α β : O} (h : α ≤ β) : nextIndec α ≤ nextIndec β :=
  nextIndec_le_of_indec_of_lt (indec_nextIndec β) (lt_of_le_of_lt h (lt_nextIndec β))

theorem nextIndec_eq_largestComp {α : O} (h : α ≠ 0) :
    nextIndec α = nextIndec (largestComp α) := by
  rw [nextIndec_of_ne_zero h, largestComp_of_ne_zero h,
      nextIndec_of_ne_zero (ne_of_gt (Ordinal.opow_pos _ Ordinal.omega0_pos)),
      Ordinal.log_opow Ordinal.one_lt_omega0]

theorem nextIndec_eq_mul_omega0 {α : O} (h : α ≠ 0) : nextIndec α = α * ω := by
  apply le_antisymm
  · rw [nextIndec_of_ne_zero h, Ordinal.opow_add, Ordinal.opow_one]
    exact mul_le_mul_left (Ordinal.opow_log_le_self ω h) ω
  · rw [nextIndec_of_ne_zero h]
    calc α * ω = α * (⨆ n : ℕ, (n : O)) := by rw [Ordinal.iSup_natCast]
      _ = ⨆ n : ℕ, α * (n : O) := Ordinal.mul_iSup _ _
      _ ≤ (ω : O) ^ (Ordinal.log ω α + 1) := by
        apply Ordinal.iSup_le
        intro n
        have hlt : α * (n : O) < (ω : O) ^ (Ordinal.log ω α + 1) := by
          have hind := indec_omega0_opow (Ordinal.log ω α + 1)
          have hα : α < (ω : O) ^ (Ordinal.log ω α + 1) :=
            Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 α
          induction n with
          | zero => simpa using indec_pos hind
          | succ k ih =>
            rw [Nat.cast_succ, mul_add, mul_one]
            exact indec_add_lt hind ih hα
        exact le_of_lt hlt

set_option linter.unusedVariables false in
/-- Additive Normal Form `anf α`: nonincreasing list of indecomposable ordinals summing to `α`. -/
noncomputable def anf (α : O) : List O :=
  if h : α = 0 then []
  else largestComp α :: anf (α - largestComp α)
termination_by α
decreasing_by exact sub_largestComp_lt h

theorem anf_zero : anf 0 = [] := by rw [anf, dif_pos rfl]

theorem anf_of_ne_zero {α : O} (h : α ≠ 0) :
    anf α = largestComp α :: anf (α - largestComp α) := by
  rw [anf, dif_neg h]

theorem anf_sum (α : O) : (anf α).sum = α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h : α = 0
    · simp [h, anf_zero]
    · rw [anf_of_ne_zero h, List.sum_cons, ih _ (sub_largestComp_lt h),
          Ordinal.add_sub_cancel_of_le (largestComp_le α)]

theorem anf_indec (α : O) : ∀ c ∈ anf α, Indec c := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h : α = 0
    · simp [h, anf_zero]
    · rw [anf_of_ne_zero h]
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact indec_largestComp h
      · exact ih _ (sub_largestComp_lt h) c hc'

private theorem le_sum_of_mem {l : List O} {c : O} (hc : c ∈ l) : c ≤ l.sum := by
  induction l with
  | nil => cases hc
  | cons x xs ih =>
    rcases List.mem_cons.mp hc with rfl | h'
    · exact le_self_add
    · exact (ih h').trans le_add_self

theorem anf_le_largestComp {α : O} (h : α ≠ 0) :
    ∀ c ∈ anf (α - largestComp α), c ≤ largestComp α := by
  intro c hc
  by_contra hgt
  have hlt : largestComp α < c := lt_of_not_ge hgt
  have hc_le : c ≤ α - largestComp α := by
    rw [← anf_sum (α - largestComp α)]
    exact le_sum_of_mem hc
  have hci : Indec c := anf_indec _ c hc
  have h1 : largestComp α + c ≤ α := by
    calc largestComp α + c ≤ largestComp α + (α - largestComp α) := add_le_add_right hc_le _
      _ = α := Ordinal.add_sub_cancel_of_le (largestComp_le α)
  have h2 : c ≤ α := le_add_self.trans h1
  have h3 : nextIndec (largestComp α) ≤ c := nextIndec_le_of_indec_of_lt hci hlt
  rw [← nextIndec_eq_largestComp h] at h3
  exact not_le_of_gt (lt_nextIndec α) (h3.trans h2)

theorem anf_pairwise (α : O) : (anf α).Pairwise (· ≥ ·) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases h : α = 0
    · simp [h, anf_zero]
    · rw [anf_of_ne_zero h, List.pairwise_cons]
      exact ⟨fun c hc => anf_le_largestComp h c hc, ih _ (sub_largestComp_lt h)⟩

theorem anf_of_indec {α : O} (h : Indec α) : anf α = [α] := by
  rw [anf_of_ne_zero (indec_ne_zero h), largestComp_eq_self h, Ordinal.sub_self, anf_zero]

private theorem sum_lt_of_indec_lt {b : O} (hb : Indec b) :
    ∀ {l : List O}, (∀ c ∈ l, c < b) → l.sum < b := by
  intro l hl
  induction l with
  | nil => simpa using indec_pos hb
  | cons x xs ih =>
    rw [List.sum_cons]
    exact indec_add_lt hb (hl x (by simp)) (ih (fun c hc => hl c (by simp [hc])))

/-- Sum of a nonincreasing list of indecomposables has leading term equal to its head. -/
theorem largestComp_sum_cons {a : O} {l : List O} (ha : Indec a)
    (_hl : ∀ c ∈ l, Indec c) (hle : ∀ c ∈ l, c ≤ a) :
    largestComp (a + l.sum) = a := by
  have hpos : a + l.sum ≠ 0 := ne_of_gt (lt_of_lt_of_le (indec_pos ha) le_self_add)
  have hlt : a + l.sum < nextIndec a :=
    indec_add_lt (indec_nextIndec a) (lt_nextIndec a)
      (sum_lt_of_indec_lt (indec_nextIndec a) fun c hc => lt_of_le_of_lt (hle c hc) (lt_nextIndec a))
  rcases ha with ⟨ξ, rfl⟩
  rw [largestComp_of_ne_zero hpos]
  congr 1
  apply le_antisymm
  · by_contra hgt
    have hsucc : ξ + 1 ≤ Ordinal.log ω ((ω : O) ^ ξ + l.sum) := Order.succ_le_of_lt (lt_of_not_ge hgt)
    have hle' : (ω : O) ^ (ξ + 1) ≤ (ω : O) ^ ξ + l.sum :=
      (Ordinal.opow_le_opow_right Ordinal.omega0_pos hsucc).trans (Ordinal.opow_log_le_self ω hpos)
    rw [nextIndec_of_ne_zero (ne_of_gt (Ordinal.opow_pos ξ Ordinal.omega0_pos)),
        Ordinal.log_opow Ordinal.one_lt_omega0] at hlt
    exact not_le_of_gt hlt hle'
  · have hle : (ω : O) ^ ξ ≤ (ω : O) ^ ξ + l.sum := le_self_add
    have hlog := Ordinal.log_mono_right ω hle
    rwa [Ordinal.log_opow Ordinal.one_lt_omega0] at hlog

/-- Uniqueness of Additive Normal Form. -/
theorem anf_eq_of_spec {l : List O} (hl : ∀ c ∈ l, Indec c) (hp : l.Pairwise (· ≥ ·)) :
    anf l.sum = l := by
  induction l with
  | nil => simp [anf_zero]
  | cons a xs ih =>
    rw [List.pairwise_cons] at hp
    have ha : Indec a := hl a (by simp)
    have hxs : ∀ c ∈ xs, Indec c := fun c hc => hl c (by simp [hc])
    have hne : a + xs.sum ≠ 0 := ne_of_gt (lt_of_lt_of_le (indec_pos ha) le_self_add)
    rw [List.sum_cons, anf_of_ne_zero hne, largestComp_sum_cons ha hxs hp.1,
        Ordinal.add_sub_cancel, ih hxs hp.2]

/-- Partial sums of a list of ordinals: `[a₀, a₀ + a₁, …]`. -/
def partialSums : List O → List O
  | [] => []
  | a :: l => a :: (partialSums l).map (a + ·)

private theorem sum_mem_partialSums {l : List O} (hl : l ≠ []) : l.sum ∈ partialSums l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a xs ih =>
    cases xs with
    | nil => simp [partialSums]
    | cons b bs =>
      have hih : (b :: bs).sum ∈ partialSums (b :: bs) := ih (by simp)
      change a + (b :: bs).sum ∈ a :: (partialSums (b :: bs)).map (a + ·)
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(b :: bs).sum, hih, rfl⟩)

private theorem le_sum_of_mem_partialSums {l : List O} {x : O} (hx : x ∈ partialSums l) :
    x ≤ l.sum := by
  induction l generalizing x with
  | nil => cases hx
  | cons a xs ih =>
    simp only [partialSums, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · exact le_self_add
    · exact add_le_add_right (ih hy) a

private theorem mem_partialSums_of_prefix {l q : List O} (hqne : q ≠ []) (hpre : q <+: l) :
    q.sum ∈ partialSums l := by
  induction l generalizing q with
  | nil =>
    rcases List.prefix_nil.mp hpre with rfl
    exact absurd rfl hqne
  | cons a xs ih =>
    cases q with
    | nil => exact absurd rfl hqne
    | cons b qs =>
      rcases List.cons_prefix_cons.mp hpre with ⟨rfl, hqs⟩
      cases qs with
      | nil => simp [partialSums]
      | cons c cs =>
        simp only [partialSums, List.sum_cons, List.mem_cons, List.mem_map]
        right
        exact ⟨(c :: cs).sum, ih (by simp) hqs, rfl⟩

theorem partialSums_mem_anf_prefix {l : List O} {x : O} (hx : x ∈ partialSums l) :
    ∃ p : List O, p ≠ [] ∧ p <+: l ∧ x = p.sum := by
  induction l generalizing x with
  | nil => cases hx
  | cons a xs ih =>
    simp only [partialSums, List.mem_cons, List.mem_map] at hx
    rcases hx with hxa | ⟨y, hy, rfl⟩
    · exact ⟨[a], by simp, List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩, by simp [hxa]⟩
    · rcases ih hy with ⟨p, _, hpre, rfl⟩
      exact ⟨a :: p, by simp, List.cons_prefix_cons.mpr ⟨rfl, hpre⟩, by simp⟩

/-- Arithmetic closure `acl α`: `{0}` together with all components and partial sums of `anf α`. -/
noncomputable def acl (α : O) : Finset O :=
  insert 0 ((anf α).toFinset ∪ (partialSums (anf α)).toFinset)

/-- Arithmetic closure of a finite set of ordinals. -/
noncomputable def aclSet (Y : Finset O) : Finset O :=
  Y.biUnion acl

theorem zero_mem_acl (α : O) : (0 : O) ∈ acl α := by simp [acl]

theorem self_mem_acl (α : O) : α ∈ acl α := by
  by_cases h : α = 0
  · rw [h]; exact zero_mem_acl 0
  · simp only [acl, Finset.mem_insert, Finset.mem_union, List.mem_toFinset]
    right; right
    have hsum : (anf α).sum = α := anf_sum α
    have hne : anf α ≠ [] := by
      intro heq; rw [heq, List.sum_nil] at hsum; exact h hsum.symm
    have hmem := sum_mem_partialSums hne
    rwa [hsum] at hmem

theorem mem_acl_of_mem_anf {α c : O} (hc : c ∈ anf α) : c ∈ acl α := by
  simp [acl, hc]

theorem le_of_mem_acl {α x : O} (hx : x ∈ acl α) : x ≤ α := by
  simp only [acl, Finset.mem_insert, Finset.mem_union, List.mem_toFinset] at hx
  rcases hx with rfl | hx | hx
  · exact zero_le
  · rw [← anf_sum α]; exact le_sum_of_mem hx
  · rw [← anf_sum α]; exact le_sum_of_mem_partialSums hx

theorem acl_zero : acl 0 = {0} := by simp [acl, anf_zero, partialSums]

theorem acl_of_indec {α : O} (h : Indec α) : acl α = {0, α} := by
  simp [acl, anf_of_indec h, partialSums]

theorem acl_subset_acl_of_mem {α β : O} (h : β ∈ acl α) : acl β ⊆ acl α := by
  simp only [acl, Finset.mem_insert, Finset.mem_union, List.mem_toFinset] at h
  rcases h with rfl | h | h
  · rw [acl_zero]; intro x hx; simp only [Finset.mem_singleton] at hx; rw [hx]; exact zero_mem_acl α
  · rw [acl_of_indec (anf_indec α β h)]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_acl α
    · exact mem_acl_of_mem_anf h
  · rcases partialSums_mem_anf_prefix h with ⟨p, _, hpre, rfl⟩
    have hp_ind : ∀ c ∈ p, Indec c := fun c hc => anf_indec α c (hpre.subset hc)
    have hp_pw : p.Pairwise (· ≥ ·) := (anf_pairwise α).sublist hpre.sublist
    have hanf : anf p.sum = p := anf_eq_of_spec hp_ind hp_pw
    intro x hx
    simp only [acl, hanf, Finset.mem_insert, Finset.mem_union, List.mem_toFinset] at hx ⊢
    rcases hx with rfl | hx | hx
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (hpre.subset hx))
    · right; right
      rcases partialSums_mem_anf_prefix hx with ⟨q, hqne, hqpre, rfl⟩
      exact mem_partialSums_of_prefix hqne (hqpre.trans hpre)

/-- A finite set of ordinals is closed iff it is nonempty and contains `acl α` for every `α ∈ X`. -/
def IsClosed (X : Finset O) : Prop :=
  X.Nonempty ∧ ∀ α ∈ X, acl α ⊆ X

theorem zero_mem_of_isClosed {X : Finset O} (hX : IsClosed X) : (0 : O) ∈ X := by
  rcases hX.1 with ⟨a, ha⟩
  exact hX.2 a ha (zero_mem_acl a)

theorem isClosed_acl (α : O) : IsClosed (acl α) :=
  ⟨⟨0, zero_mem_acl α⟩, fun _ h => acl_subset_acl_of_mem h⟩

theorem IsClosed.union {X Y : Finset O} (hX : IsClosed X) (hY : IsClosed Y) :
    IsClosed (X ∪ Y) := by
  refine ⟨hX.1.mono Finset.subset_union_left, fun a ha => ?_⟩
  rcases Finset.mem_union.mp ha with haX | haY
  · exact (hX.2 a haX).trans Finset.subset_union_left
  · exact (hY.2 a haY).trans Finset.subset_union_right

theorem isClosed_aclSet {Y : Finset O} (hY : Y.Nonempty) : IsClosed (aclSet Y) := by
  rcases hY with ⟨y, hy⟩
  refine ⟨⟨0, Finset.mem_biUnion.mpr ⟨y, hy, zero_mem_acl y⟩⟩, fun a ha => ?_⟩
  rcases Finset.mem_biUnion.mp ha with ⟨z, hz, haz⟩
  exact (acl_subset_acl_of_mem haz).trans (Finset.subset_biUnion_of_mem acl hz)

theorem subset_aclSet (Y : Finset O) : Y ⊆ aclSet Y :=
  fun y hy => Finset.mem_biUnion.mpr ⟨y, hy, self_mem_acl y⟩

theorem isClosed_iff_aclSet_eq {X : Finset O} (hX : X.Nonempty) :
    IsClosed X ↔ aclSet X = X := by
  constructor
  · intro hc
    apply Finset.Subset.antisymm
    · intro a ha
      rcases Finset.mem_biUnion.mp ha with ⟨x, hx, hax⟩
      exact hc.2 x hx hax
    · exact subset_aclSet X
  · intro heq
    rw [← heq]
    exact isClosed_aclSet hX

/-- The indecomposable elements of a finite set `X`. -/
noncomputable def indecs (X : Finset O) : Finset O :=
  X.filter Indec

theorem mem_indecs_of_mem_anf {X : Finset O} (hX : IsClosed X) {a c : O}
    (ha : a ∈ X) (hc : c ∈ anf a) : c ∈ indecs X :=
  Finset.mem_filter.mpr ⟨hX.2 a ha (mem_acl_of_mem_anf hc), anf_indec a c hc⟩

/-- Closed arithmetic embedding on a closed finite set `X`: strictly order-preserving on `X`,
    preserves `0` and the graph of `+` on `X`, maps `X` onto a closed set, and preserves `Indec`. -/
structure IsClosedArithEmb (X : Finset O) (h : O → O) : Prop where
  strictMono : StrictMonoOn h (X : Set O)
  map_zero : h 0 = 0
  map_add : ∀ a ∈ X, ∀ b ∈ X, a + b ∈ X → h (a + b) = h a + h b
  closed_image : IsClosed (X.image h)
  map_indec : ∀ a ∈ X, Indec a ↔ Indec (h a)

/-- Canonical extension of a map `f` on indecomposables to all ordinals via `anf`. -/
noncomputable def extendArith (f : O → O) (α : O) : O :=
  ((anf α).map f).sum

theorem extendArith_zero (f : O → O) : extendArith f 0 = 0 := by
  simp [extendArith, anf_zero]

theorem extendArith_of_indec (f : O → O) {α : O} (h : Indec α) :
    extendArith f α = f α := by
  simp [extendArith, anf_of_indec h]

/-- Split a nonincreasing list `l` into prefix `≥ b0` and suffix `< b0`. -/
private theorem split_ge_lt (b0 : O) : ∀ {l : List O}, l.Pairwise (· ≥ ·) →
    ∃ l1 l2 : List O, l1 ++ l2 = l ∧ (∀ x ∈ l1, b0 ≤ x) ∧ (∀ x ∈ l2, x < b0) := by
  intro l hp
  induction l with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons a xs ih =>
    rw [List.pairwise_cons] at hp
    by_cases hle : b0 ≤ a
    · rcases ih hp.2 with ⟨l1, l2, hsp, h1, h2⟩
      exact ⟨a :: l1, l2, by simp [hsp],
        fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hle) (h1 x), h2⟩
    · refine ⟨[], a :: xs, rfl, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | h'
      · exact lt_of_not_ge hle
      · exact lt_of_le_of_lt (hp.1 x h') (lt_of_not_ge hle)

/-- `extendArith` preserves addition whenever `f` is monotone on components and maps them to `Indec`. -/
theorem extendArith_add {f : O → O} {a b : O}
    (hf_mono : ∀ x ∈ anf a, ∀ y ∈ anf b, x < y → f x < f y)
    (hf_ind_b : ∀ y ∈ anf b, Indec (f y)) :
    extendArith f (a + b) = extendArith f a + extendArith f b := by
  by_cases hb : b = 0
  · simp [hb, extendArith_zero]
  · have hsum_a := anf_sum a
    have hsum_b := anf_sum b
    have hp_a := anf_pairwise a
    have hp_b := anf_pairwise b
    have hi_a := anf_indec a
    have hi_b := anf_indec b
    have hlb : anf b ≠ [] := by
      intro heq; rw [heq, List.sum_nil] at hsum_b; exact hb hsum_b.symm
    rcases List.exists_cons_of_ne_nil hlb with ⟨b0, bs, hbeq⟩
    have hb0_mem : b0 ∈ anf b := by rw [hbeq]; simp
    have hb0_ind : Indec b0 := hi_b b0 hb0_mem
    have hfb0_ind : Indec (f b0) := hf_ind_b b0 hb0_mem
    rcases split_ge_lt b0 hp_a with ⟨l1, l2, hsplit, hl1_ge, hl2_lt⟩
    have hl2_sum_lt : l2.sum < b0 := sum_lt_of_indec_lt hb0_ind hl2_lt
    have hfl2_sum_lt : (l2.map f).sum < f b0 := by
      apply sum_lt_of_indec_lt hfb0_ind
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hf_mono x (by rw [← hsplit]; exact List.mem_append_right _ hx) b0 hb0_mem (hl2_lt x hx)
    have hab : a + b = (l1 ++ anf b).sum := by
      calc a + b = (l1 ++ l2).sum + (b0 :: bs).sum := by rw [hsplit, hsum_a, ← hbeq, hsum_b]
        _ = l1.sum + (l2.sum + b0 + bs.sum) := by
              rw [List.sum_append, List.sum_cons, add_assoc, add_assoc]
        _ = l1.sum + (b0 + bs.sum) := by rw [indec_add_absorb hb0_ind hl2_sum_lt]
        _ = (l1 ++ anf b).sum := by rw [List.sum_append, hbeq, List.sum_cons]
    have hpw_ab : (l1 ++ anf b).Pairwise (· ≥ ·) := by
      rw [List.pairwise_append]
      refine ⟨hp_a.sublist (by rw [← hsplit]; exact List.sublist_append_left l1 l2), hp_b, ?_⟩
      intro x hx y hy
      rw [hbeq] at hy hp_b
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hl1_ge x hx
      · exact ((List.pairwise_cons.mp hp_b).1 y hy').trans (hl1_ge x hx)
    have hind_ab : ∀ c ∈ l1 ++ anf b, Indec c := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hi_a c (by rw [← hsplit]; exact List.mem_append_left _ h1)
      · exact hi_b c h2
    have hanf_ab : anf (a + b) = l1 ++ anf b := by
      rw [hab]; exact anf_eq_of_spec hind_ab hpw_ab
    calc extendArith f (a + b)
        = (l1.map f).sum + (f b0 + (bs.map f).sum) := by
            simp only [extendArith, hanf_ab, List.map_append, List.sum_append, hbeq,
                       List.map_cons, List.sum_cons]
      _ = (l1.map f).sum + ((l2.map f).sum + f b0 + (bs.map f).sum) := by
            rw [indec_add_absorb hfb0_ind hfl2_sum_lt]
      _ = ((l1 ++ l2).map f).sum + ((b0 :: bs).map f).sum := by
            rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_assoc, add_assoc]
      _ = extendArith f a + extendArith f b := by
            simp only [extendArith, hsplit, hbeq]

private theorem list_sum_lt_of_anf_lt {f : O → O} :
    ∀ {l1 l2 : List O},
      (∀ c ∈ l1, Indec c) → (∀ c ∈ l2, Indec c) →
      l1.Pairwise (· ≥ ·) → l2.Pairwise (· ≥ ·) →
      (∀ x ∈ l1, Indec (f x)) → (∀ y ∈ l2, Indec (f y)) →
      (∀ x ∈ l1, ∀ y ∈ l2, x < y → f x < f y) →
      l1.sum < l2.sum → (l1.map f).sum < (l2.map f).sum := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ _ _ _ hf2 _ hlt
    cases l2 with
    | nil => simp at hlt
    | cons b bs =>
      rw [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons]
      exact lt_of_lt_of_le (indec_pos (hf2 b (by simp))) le_self_add
  | cons a xs ih =>
    intro l2 hi1 hi2 hp1 hp2 hf1 hf2 hmono hlt
    cases l2 with
    | nil =>
      rw [List.sum_nil] at hlt
      exact absurd hlt (not_lt_of_ge zero_le)
    | cons b bs =>
      rw [List.pairwise_cons] at hp1 hp2
      have ha : Indec a := hi1 a (by simp)
      have hb : Indec b := hi2 b (by simp)
      have hfa : Indec (f a) := hf1 a (by simp)
      have hfb : Indec (f b) := hf2 b (by simp)
      rcases lt_trichotomy a b with hab | rfl | hba
      · -- a < b: (a :: xs).map f sums to < f b ≤ (b :: bs).map f
        have hlt_fb : ((a :: xs).map f).sum < f b := by
          apply sum_lt_of_indec_lt hfb
          intro y hy
          rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          rcases List.mem_cons.mp hx with hxa | hx'
          · rw [hxa]; exact hmono a (by simp) b (by simp) hab
          · exact hmono x (by simp [hx']) b (by simp) (lt_of_le_of_lt (hp1.1 x hx') hab)
        exact lt_of_lt_of_le hlt_fb (by rw [List.map_cons, List.sum_cons]; exact le_self_add)
      · -- a = b: cancel a on both sides
        rw [List.sum_cons, List.sum_cons, add_lt_add_iff_left] at hlt
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, add_lt_add_iff_left]
        exact ih (fun c hc => hi1 c (by simp [hc])) (fun c hc => hi2 c (by simp [hc]))
          hp1.2 hp2.2 (fun x hx => hf1 x (by simp [hx])) (fun y hy => hf2 y (by simp [hy]))
          (fun x hx y hy => hmono x (by simp [hx]) y (by simp [hy])) hlt
      · -- b < a: impossible since (b :: bs).sum < nextIndec b ≤ a ≤ (a :: xs).sum
        have hle1 : nextIndec b ≤ a := nextIndec_le_of_indec_of_lt ha hba
        have hlt2 : (b :: bs).sum < nextIndec b :=
          sum_lt_of_indec_lt (indec_nextIndec b) fun c hc => by
            rcases List.mem_cons.mp hc with hcb | hc'
            · rw [hcb]; exact lt_nextIndec b
            · exact lt_of_le_of_lt (hp2.1 c hc') (lt_nextIndec b)
        exact absurd hlt (not_lt_of_ge ((le_of_lt hlt2).trans (hle1.trans le_self_add)))

/-- Extension Lemma (Carlson & Wilken 2012, §2 p. 176): any strictly monotone map `f` on
    `indecs X` into `Indec` extends uniquely to a closed arithmetic embedding `extendArith f` on `X`. -/
theorem extendArith_isClosedArithEmb {X : Finset O} (hX : IsClosed X) {f : O → O}
    (hf_mono : StrictMonoOn f (indecs X : Set O))
    (hf_ind : ∀ c ∈ indecs X, Indec (f c)) :
    IsClosedArithEmb X (extendArith f) where
  strictMono := by
    intro a ha b hb hab
    have h1 := list_sum_lt_of_anf_lt (f := f) (anf_indec a) (anf_indec b)
      (anf_pairwise a) (anf_pairwise b)
      (fun x hx => hf_ind x (mem_indecs_of_mem_anf hX ha hx))
      (fun y hy => hf_ind y (mem_indecs_of_mem_anf hX hb hy))
      (fun x hx y hy hxy => hf_mono (mem_indecs_of_mem_anf hX ha hx)
        (mem_indecs_of_mem_anf hX hb hy) hxy)
      (by rwa [anf_sum, anf_sum])
    exact h1
  map_zero := extendArith_zero f
  map_add := by
    intro a ha b hb _
    exact extendArith_add
      (fun x hx y hy hxy => hf_mono (mem_indecs_of_mem_anf hX ha hx)
        (mem_indecs_of_mem_anf hX hb hy) hxy)
      (fun y hy => hf_ind y (mem_indecs_of_mem_anf hX hb hy))
  closed_image := by
    refine ⟨⟨0, Finset.mem_image.mpr ⟨0, zero_mem_of_isClosed hX, extendArith_zero f⟩⟩, ?_⟩
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    have hanf_img : anf (extendArith f a) = (anf a).map f := by
      apply anf_eq_of_spec
      · intro c hc
        rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
        exact hf_ind x (mem_indecs_of_mem_anf hX ha hx)
      · rw [List.pairwise_map]
        have hp := anf_pairwise a
        have hmem : ∀ c ∈ anf a, c ∈ indecs X := fun c hc => mem_indecs_of_mem_anf hX ha hc
        clear hy
        generalize hl : anf a = l at hp hmem
        clear hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          rw [List.pairwise_cons] at hp ⊢
          refine ⟨fun z hz => ?_, ih hp.2 (fun c hc => hmem c (by simp [hc]))⟩
          rcases lt_or_eq_of_le (hp.1 z hz) with hlt | rfl
          · exact le_of_lt (hf_mono (hmem z (by simp [hz])) (hmem x (by simp)) hlt)
          · exact le_rfl
    intro z hz
    simp only [acl, hanf_img, Finset.mem_insert, Finset.mem_union, List.mem_toFinset] at hz
    rcases hz with rfl | hz | hz
    · exact Finset.mem_image.mpr ⟨0, zero_mem_of_isClosed hX, extendArith_zero f⟩
    · rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
      exact Finset.mem_image.mpr ⟨x, hX.2 a ha (mem_acl_of_mem_anf hx),
        extendArith_of_indec f (anf_indec a x hx)⟩
    · rcases partialSums_mem_anf_prefix hz with ⟨p, hpne, hpre, rfl⟩
      -- p is a nonempty prefix of (anf a).map f, so p = q.map f for a nonempty prefix q of anf a
      have hq : ∃ q : List O, q ≠ [] ∧ q <+: anf a ∧ p = q.map f := by
        clear hz
        generalize hl : anf a = l at hpre
        clear hl
        induction l generalizing p with
        | nil =>
          simp at hpre; exact absurd hpre hpne
        | cons x xs ih =>
          cases p with
          | nil => exact absurd rfl hpne
          | cons y ys =>
            rw [List.map_cons, List.cons_prefix_cons] at hpre
            rcases hpre with ⟨rfl, hys⟩
            cases ys with
            | nil => exact ⟨[x], by simp, List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩, by simp⟩
            | cons z zs =>
              rcases ih (z :: zs) (by simp) hys with ⟨q, _, hqpre, hqeq⟩
              exact ⟨x :: q, by simp, List.cons_prefix_cons.mpr ⟨rfl, hqpre⟩, by simp [hqeq]⟩
      rcases hq with ⟨q, hqne, hqpre, rfl⟩
      have hq_mem : q.sum ∈ X := by
        apply hX.2 a ha
        simp only [acl, Finset.mem_insert, Finset.mem_union, List.mem_toFinset]
        right; right
        exact mem_partialSums_of_prefix hqne hqpre
      have hanf_q : anf q.sum = q :=
        anf_eq_of_spec (fun c hc => anf_indec a c (hqpre.subset hc))
          ((anf_pairwise a).sublist hqpre.sublist)
      exact Finset.mem_image.mpr ⟨q.sum, hq_mem, by simp [extendArith, hanf_q]⟩
  map_indec := by
    intro a ha
    constructor
    · intro hia
      rw [extendArith_of_indec f hia]
      exact hf_ind a (Finset.mem_filter.mpr ⟨ha, hia⟩)
    · intro hifa
      by_cases h0 : a = 0
      · rw [h0, extendArith_zero] at hifa
        exact absurd (indec_pos hifa) (lt_irrefl 0)
      · have hne : anf a ≠ [] := by
          intro heq; have := anf_sum a; rw [heq, List.sum_nil] at this; exact h0 this.symm
        rcases List.exists_cons_of_ne_nil hne with ⟨c, cs, hceq⟩
        cases cs with
        | nil =>
          have : a = c := by rw [← anf_sum a, hceq]; simp
          rw [this]; exact anf_indec a c (by rw [hceq]; simp)
        | cons d ds =>
          -- extendArith f a = f c + ((d :: ds).map f).sum with both summands > 0 and ≤ f c
          have hc_ind : Indec (f c) := hf_ind c (mem_indecs_of_mem_anf hX ha (by rw [hceq]; simp))
          have hd_ind : Indec (f d) := hf_ind d (mem_indecs_of_mem_anf hX ha (by rw [hceq]; simp))
          have hpos2 : 0 < ((d :: ds).map f).sum :=
            lt_of_lt_of_le (indec_pos hd_ind) (by rw [List.map_cons, List.sum_cons]; exact le_self_add)
          have hlt1 : f c < extendArith f a := by
            simp only [extendArith, hceq, List.map_cons, List.sum_cons]
            exact lt_add_of_pos_right _ hpos2
          have hlt2 : ((d :: ds).map f).sum < extendArith f a := by
            have hpw := anf_pairwise a
            rw [hceq, List.pairwise_cons] at hpw
            have hle_fc : ∀ y ∈ (d :: ds).map f, y ≤ f c := by
              intro y hy
              rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
              rcases lt_or_eq_of_le (hpw.1 x hx) with hlt | rfl
              · exact le_of_lt (hf_mono (mem_indecs_of_mem_anf hX ha (by rw [hceq]; simp [hx]))
                  (mem_indecs_of_mem_anf hX ha (by rw [hceq]; simp)) hlt)
              · exact le_rfl
            have hsum_lt : ((d :: ds).map f).sum < nextIndec (f c) :=
              sum_lt_of_indec_lt (indec_nextIndec (f c)) fun y hy =>
                lt_of_le_of_lt (hle_fc y hy) (lt_nextIndec (f c))
            -- Actually f c + s > s because if f c + s = s then largestComp s > f c, impossible
            by_contra hge
            have hle' : extendArith f a ≤ ((d :: ds).map f).sum := le_of_not_gt hge
            have heq' : f c + ((d :: ds).map f).sum = ((d :: ds).map f).sum :=
              le_antisymm (by simpa [extendArith, hceq] using hle') le_add_self
            have hmul : ∀ n : ℕ, f c * (n : O) ≤ ((d :: ds).map f).sum := by
              intro n
              induction n with
              | zero => simp
              | succ n ih =>
                rw [mul_nat_succ_comm]
                exact (add_le_add_right ih _).trans (le_of_eq heq')
            have hω : nextIndec (f c) ≤ ((d :: ds).map f).sum := by
              rw [nextIndec_eq_mul_omega0 (indec_ne_zero hc_ind), ← Ordinal.iSup_natCast, Ordinal.mul_iSup]
              exact Ordinal.iSup_le hmul
            exact not_le_of_gt hsum_lt hω
          have hsum_eq : f c + ((d :: ds).map f).sum = extendArith f a := by
            simp [extendArith, hceq]
          have := indec_add_lt hifa hlt1 hlt2
          rw [hsum_eq] at this
          exact absurd this (lt_irrefl _)

/-- Any closed arithmetic embedding on a closed set `X` agrees with `extendArith h` on `X`. -/
theorem IsClosedArithEmb.eq_extendArith {X : Finset O} (hX : IsClosed X) {h : O → O}
    (hh : IsClosedArithEmb X h) {a : O} (ha : a ∈ X) :
    h a = extendArith h a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    by_cases h0 : a = 0
    · rw [h0, hh.map_zero, extendArith_zero]
    · have hne : anf a ≠ [] := by
        intro heq; have := anf_sum a; rw [heq, List.sum_nil] at this; exact h0 this.symm
      rcases List.exists_cons_of_ne_nil hne with ⟨c, cs, hceq⟩
      cases cs with
      | nil =>
        have hac : a = c := by rw [← anf_sum a, hceq]; simp
        have hic : Indec a := hac ▸ anf_indec a c (by rw [hceq]; simp)
        rw [extendArith_of_indec h hic]
      | cons d ds =>
        -- Split off the last element of anf a: p ++ [last], both in acl a ⊆ X and < a!
        have hsplit_last : ∃ p : List O, ∃ e : O, p ≠ [] ∧ anf a = p ++ [e] := by
          refine ⟨(c :: d :: ds).dropLast, (c :: d :: ds).getLast (by simp), ?_, ?_⟩
          · simp
          · rw [hceq, List.dropLast_append_getLast]
        rcases hsplit_last with ⟨p, e, hpne, hpeq⟩
        have hp_pre : p <+: anf a := ⟨[e], hpeq.symm⟩
        have hp_mem : p.sum ∈ X := by
          apply hX.2 a ha
          simp only [acl, Finset.mem_insert, Finset.mem_union, List.mem_toFinset]
          right; right; exact mem_partialSums_of_prefix hpne hp_pre
        have he_mem_anf : e ∈ anf a := by rw [hpeq]; simp
        have he_mem : e ∈ X := hX.2 a ha (mem_acl_of_mem_anf he_mem_anf)
        have he_ind : Indec e := anf_indec a e he_mem_anf
        have hsum_eq : p.sum + e = a := by
          rw [← anf_sum a, hpeq, List.sum_append, List.sum_singleton]
        have hp_lt : p.sum < a := by
          rw [← hsum_eq]; exact lt_add_of_pos_right _ (indec_pos he_ind)
        have hanf_p : anf p.sum = p :=
          anf_eq_of_spec (fun x hx => anf_indec a x (hp_pre.subset hx))
            ((anf_pairwise a).sublist hp_pre.sublist)
        rw [← hsum_eq, hh.map_add p.sum hp_mem e he_mem (hsum_eq.symm ▸ ha),
            ih p.sum hp_lt hp_mem]
        simp only [extendArith, hsum_eq, hpeq, hanf_p, List.map_append, List.map_singleton,
                   List.sum_append, List.sum_singleton]

/-- Monotonicity of closed arithmetic embeddings from their values on indecomposables (p. 176). -/
theorem IsClosedArithEmb.le_of_indecs_le {X : Finset O} (hX : IsClosed X) {h₁ h₂ : O → O}
    (hh₁ : IsClosedArithEmb X h₁) (hh₂ : IsClosedArithEmb X h₂)
    (hle : ∀ c ∈ indecs X, h₁ c ≤ h₂ c) {a : O} (ha : a ∈ X) :
    h₁ a ≤ h₂ a := by
  rw [hh₁.eq_extendArith hX ha, hh₂.eq_extendArith hX ha]
  simp only [extendArith]
  have hmem : ∀ c ∈ anf a, h₁ c ≤ h₂ c := fun c hc => hle c (mem_indecs_of_mem_anf hX ha hc)
  clear ha hh₁ hh₂ hle hX
  generalize hl : anf a = l at hmem
  clear hl
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact add_le_add (hmem x (by simp)) (ih fun c hc => hmem c (by simp [hc]))

theorem IsClosedArithEmb.eq_of_indecs_eq {X : Finset O} (hX : IsClosed X) {h₁ h₂ : O → O}
    (hh₁ : IsClosedArithEmb X h₁) (hh₂ : IsClosedArithEmb X h₂)
    (heq : ∀ c ∈ indecs X, h₁ c = h₂ c) {a : O} (ha : a ∈ X) :
    h₁ a = h₂ a :=
  le_antisymm
    (hh₁.le_of_indecs_le hX hh₂ (fun c hc => le_of_eq (heq c hc)) ha)
    (hh₂.le_of_indecs_le hX hh₁ (fun c hc => le_of_eq (heq c hc).symm) ha)

theorem IsClosedArithEmb.id {X : Finset O} (hX : IsClosed X) : IsClosedArithEmb X id where
  strictMono := fun _ _ _ _ h => h
  map_zero := rfl
  map_add := fun _ _ _ _ _ => rfl
  closed_image := by simpa using hX
  map_indec := fun _ _ => Iff.rfl

theorem IsClosedArithEmb.comp {X : Finset O} {h₁ h₂ : O → O}
    (hh₁ : IsClosedArithEmb X h₁) (hh₂ : IsClosedArithEmb (X.image h₁) h₂) :
    IsClosedArithEmb X (h₂ ∘ h₁) where
  strictMono := fun a ha b hb hab =>
    hh₂.strictMono (Finset.mem_image_of_mem h₁ ha) (Finset.mem_image_of_mem h₁ hb)
      (hh₁.strictMono ha hb hab)
  map_zero := by simp [hh₁.map_zero, hh₂.map_zero]
  map_add := fun a ha b hb hab => by
    simp only [Function.comp_apply, hh₁.map_add a ha b hb hab]
    exact hh₂.map_add (h₁ a) (Finset.mem_image_of_mem h₁ ha)
      (h₁ b) (Finset.mem_image_of_mem h₁ hb)
      (by rw [← hh₁.map_add a ha b hb hab]; exact Finset.mem_image_of_mem h₁ hab)
  closed_image := by
    have : X.image (h₂ ∘ h₁) = (X.image h₁).image h₂ := by
      ext y; simp [Finset.mem_image]
    rw [this]; exact hh₂.closed_image
  map_indec := fun a ha =>
    (hh₁.map_indec a ha).trans (hh₂.map_indec (h₁ a) (Finset.mem_image_of_mem h₁ ha))

/-- Inverse of a strictly monotone map on a finite set `X`. -/
noncomputable def finInv (X : Finset O) (h : O → O) (y : O) : O :=
  if hy : ∃ x ∈ X, h x = y then Classical.choose hy else 0

theorem finInv_apply {X : Finset O} {h : O → O} (hm : StrictMonoOn h (X : Set O))
    {x : O} (hx : x ∈ X) : finInv X h (h x) = x := by
  have hex : ∃ z ∈ X, h z = h x := ⟨x, hx, rfl⟩
  rw [finInv, dif_pos hex]
  exact hm.injOn (Classical.choose_spec hex).1 hx (Classical.choose_spec hex).2

theorem apply_finInv {X : Finset O} {h : O → O} {y : O} (hy : y ∈ X.image h) :
    h (finInv X h y) = y := by
  have hex : ∃ x ∈ X, h x = y := Finset.mem_image.mp hy
  rw [finInv, dif_pos hex]
  exact (Classical.choose_spec hex).2

theorem finInv_mem {X : Finset O} {h : O → O} {y : O} (hy : y ∈ X.image h) :
    finInv X h y ∈ X := by
  have hex : ∃ x ∈ X, h x = y := Finset.mem_image.mp hy
  rw [finInv, dif_pos hex]
  exact (Classical.choose_spec hex).1

theorem image_finInv {X : Finset O} {h : O → O} (hm : StrictMonoOn h (X : Set O)) :
    (X.image h).image (finInv X h) = X := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact finInv_mem (Finset.mem_image.mpr hy)
  · intro hx
    exact ⟨h x, ⟨x, hx, rfl⟩, finInv_apply hm hx⟩

/-- For a closed arithmetic embedding `h` on closed `X`, `anf (h a) = (anf a).map h`. -/
theorem IsClosedArithEmb.anf_map {X : Finset O} (hX : IsClosed X) {h : O → O}
    (hh : IsClosedArithEmb X h) {a : O} (ha : a ∈ X) :
    anf (h a) = (anf a).map h := by
  rw [hh.eq_extendArith hX ha]
  apply anf_eq_of_spec
  · intro c hc
    rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
    exact (hh.map_indec x (hX.2 a ha (mem_acl_of_mem_anf hx))).mp (anf_indec a x hx)
  · rw [List.pairwise_map]
    have hp := anf_pairwise a
    have hmem : ∀ c ∈ anf a, c ∈ X := fun c hc => hX.2 a ha (mem_acl_of_mem_anf hc)
    generalize hl : anf a = l at hp hmem
    clear hl
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.pairwise_cons] at hp ⊢
      refine ⟨fun z hz => ?_, ih hp.2 (fun c hc => hmem c (by simp [hc]))⟩
      rcases lt_or_eq_of_le (hp.1 z hz) with hlt | rfl
      · exact le_of_lt (hh.strictMono (hmem z (by simp [hz])) (hmem x (by simp)) hlt)
      · exact le_rfl

theorem IsClosedArithEmb.inv {X : Finset O} (hX : IsClosed X) {h : O → O}
    (hh : IsClosedArithEmb X h) :
    IsClosedArithEmb (X.image h) (finInv X h) where
  strictMono := by
    intro y₁ hy₁ y₂ hy₂ hlt
    have hx₁ := finInv_mem hy₁
    have hx₂ := finInv_mem hy₂
    by_contra hge
    have hle : finInv X h y₂ ≤ finInv X h y₁ := le_of_not_gt hge
    rcases lt_or_eq_of_le hle with hlt' | heq
    · have := hh.strictMono hx₂ hx₁ hlt'
      rw [apply_finInv hy₁, apply_finInv hy₂] at this
      exact not_lt_of_gt hlt this
    · have : y₂ = y₁ := by rw [← apply_finInv hy₂, heq, apply_finInv hy₁]
      exact ne_of_lt hlt this.symm
  map_zero := by
    have h0 := zero_mem_of_isClosed hX
    have := finInv_apply hh.strictMono h0
    rwa [hh.map_zero] at this
  map_add := by
    have h_eq_ext : ∀ y ∈ X.image h, finInv X h y = extendArith (finInv X h) y := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [finInv_apply hh.strictMono hx]
      simp only [extendArith, hh.anf_map hX hx, List.map_map]
      have hmap : List.map (finInv X h ∘ h) (anf x) = anf x := by
        calc List.map (finInv X h ∘ h) (anf x) = List.map (_root_.id : O → O) (anf x) :=
              List.map_congr_left fun c hc =>
                finInv_apply hh.strictMono (hX.2 x hx (mem_acl_of_mem_anf hc))
          _ = anf x := List.map_id _
      rw [hmap, anf_sum]
    intro y₁ hy₁ y₂ hy₂ hy12
    rw [h_eq_ext _ hy12, h_eq_ext _ hy₁, h_eq_ext _ hy₂]
    apply extendArith_add
    · intro a ha b hb hab
      have haX : a ∈ X.image h := hh.closed_image.2 y₁ hy₁ (mem_acl_of_mem_anf ha)
      have hbX : b ∈ X.image h := hh.closed_image.2 y₂ hy₂ (mem_acl_of_mem_anf hb)
      by_contra hge
      rcases lt_or_eq_of_le (le_of_not_gt hge) with hlt' | heq
      · have := hh.strictMono (finInv_mem hbX) (finInv_mem haX) hlt'
        rw [apply_finInv haX, apply_finInv hbX] at this
        exact not_lt_of_gt hab this
      · have : b = a := by rw [← apply_finInv hbX, heq, apply_finInv haX]
        exact ne_of_lt hab this.symm
    · intro b hb
      have hbX : b ∈ X.image h := hh.closed_image.2 y₂ hy₂ (mem_acl_of_mem_anf hb)
      exact (hh.map_indec _ (finInv_mem hbX)).mpr (by rw [apply_finInv hbX]; exact anf_indec y₂ b hb)
  closed_image := by rw [image_finInv hh.strictMono]; exact hX
  map_indec := by
    intro y hy
    have := hh.map_indec (finInv X h y) (finInv_mem hy)
    rw [apply_finInv hy] at this
    exact this.symm

/-! ### 2. Pointwise Order, Patterns, Coverings, Isominimality, Revision Lemma, and Core Structure (§2) -/

/-- Uniqueness of strictly monotone bijections between finite sets of ordinals. -/
theorem strictMonoOn_eq_of_image_eq {A B : Finset O} {f g : O → O}
    (hf : StrictMonoOn f (A : Set O)) (hg : StrictMonoOn g (A : Set O))
    (himgf : A.image f = B) (himgg : A.image g = B) :
    ∀ a ∈ A, f a = g a := by
  intro a ha
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    -- Prove f a ≤ g a and g a ≤ f a symmetrically
    suffices hle : ∀ {f₁ f₂ : O → O}, StrictMonoOn f₁ (A : Set O) → StrictMonoOn f₂ (A : Set O) →
        A.image f₁ = B → A.image f₂ = B → (∀ x ∈ A, x < a → f₁ x = f₂ x) → f₁ a ≤ f₂ a by
      exact le_antisymm (hle hf hg himgf himgg fun x hx hxa => ih x hxa hx)
        (hle hg hf himgg himgf fun x hx hxa => (ih x hxa hx).symm)
    intro f₁ f₂ hf₁ hf₂ himg₁ himg₂ hprev
    by_contra hgt
    have hlt : f₂ a < f₁ a := lt_of_not_ge hgt
    have hmem : f₂ a ∈ A.image f₁ := by
      rw [himg₁, ← himg₂]; exact Finset.mem_image_of_mem f₂ ha
    rcases Finset.mem_image.mp hmem with ⟨x, hx, hfx⟩
    rcases lt_trichotomy x a with hxa | rfl | hax
    · have : f₁ x = f₂ x := hprev x hx hxa
      rw [this] at hfx
      exact ne_of_lt (hf₂ hx ha hxa) hfx
    · exact ne_of_lt hlt hfx.symm
    · exact lt_asymm hlt (hfx ▸ hf₁ ha hx hax)

/-- Pointwise partial order `A ≤_pw B` on finite sets of ordinals. -/
def pwLe (A B : Finset O) : Prop :=
  ∃ f : O → O, StrictMonoOn f (A : Set O) ∧ A.image f = B ∧ ∀ a ∈ A, a ≤ f a

theorem pwLe_refl (A : Finset O) : pwLe A A :=
  ⟨id, fun _ _ _ _ h => h, by simp, fun _ _ => le_rfl⟩

theorem pwLe_trans {A B C : Finset O} (h1 : pwLe A B) (h2 : pwLe B C) : pwLe A C := by
  rcases h1 with ⟨f, hf, rfl, hfle⟩
  rcases h2 with ⟨g, hg, rfl, hgle⟩
  refine ⟨g ∘ f, fun a ha b hb hab => hg (Finset.mem_image_of_mem f ha)
    (Finset.mem_image_of_mem f hb) (hf ha hb hab), ?_, fun a ha =>
    (hfle a ha).trans (hgle (f a) (Finset.mem_image_of_mem f ha))⟩
  ext x; simp [Finset.mem_image]

theorem pwLe_antisymm {A B : Finset O} (h1 : pwLe A B) (h2 : pwLe B A) : A = B := by
  rcases h1 with ⟨f, hf, rfl, hfle⟩
  rcases h2 with ⟨g, hg, himg, hgle⟩
  have hgf : ∀ a ∈ A, g (f a) = a := by
    apply strictMonoOn_eq_of_image_eq (B := A)
    · intro a ha b hb hab
      exact hg (Finset.mem_image_of_mem f ha) (Finset.mem_image_of_mem f hb) (hf ha hb hab)
    · exact fun _ _ _ _ h => h
    · convert himg using 1; ext x; simp [Finset.mem_image]
    · simp
  have hfeq : ∀ a ∈ A, f a = a := fun a ha => by
    apply le_antisymm _ (hfle a ha)
    have := hgle (f a) (Finset.mem_image_of_mem f ha)
    rwa [hgf a ha] at this
  ext x
  simp only [Finset.mem_image]
  constructor
  · intro hx; exact ⟨x, hx, hfeq x hx⟩
  · rintro ⟨a, ha, rfl⟩; rwa [hfeq a ha]

theorem pwLe_iff_of_strictMonoOn {A B : Finset O} {f : O → O}
    (hf : StrictMonoOn f (A : Set O)) (himg : A.image f = B) :
    pwLe A B ↔ ∀ a ∈ A, a ≤ f a := by
  constructor
  · rintro ⟨g, hg, himgg, hgle⟩ a ha
    have := strictMonoOn_eq_of_image_eq hf hg himg himgg a ha
    rw [this]; exact hgle a ha
  · intro h; exact ⟨f, hf, himg, h⟩

/-- A pattern of resemblance of order one (Carlson & Wilken 2012, §2 p. 176). -/
structure Pattern where
  univ : Finset O
  rel : O → O → Prop
  closed : IsClosed univ
  refl : ∀ a ∈ univ, rel a a
  trans : ∀ a ∈ univ, ∀ b ∈ univ, ∀ c ∈ univ, rel a b → rel b c → rel a c
  le : ∀ a ∈ univ, ∀ b ∈ univ, rel a b → a ≤ b
  between : ∀ a ∈ univ, ∀ b ∈ univ, ∀ c ∈ univ, a ≤ b → b ≤ c → rel a c → rel a b
  indec_of_lt : ∀ a ∈ univ, ∀ b ∈ univ, a < b → rel a b → Indec a

/-- `h` is a covering from `(X, rX)` into `(Ord, rY)`. -/
def IsCoveringOn (rX rY : O → O → Prop) (X : Finset O) (h : O → O) : Prop :=
  IsClosedArithEmb X h ∧ ∀ a ∈ X, ∀ b ∈ X, rX a b → rY (h a) (h b)

/-- `h` is a closed isomorphism from `(X, rX)` onto `(X.image h, rY)`. -/
def IsIsoOn (rX rY : O → O → Prop) (X : Finset O) (h : O → O) : Prop :=
  IsClosedArithEmb X h ∧ ∀ a ∈ X, ∀ b ∈ X, rX a b ↔ rY (h a) (h b)

/-- `(Y, rY)` is a covering of `(X, rX)`. -/
def Covers (rX rY : O → O → Prop) (X Y : Finset O) : Prop :=
  ∃ h : O → O, IsCoveringOn rX rY X h ∧ X.image h = Y

/-- `(X, rX)` and `(Y, rY)` are isomorphic. -/
def Iso (rX rY : O → O → Prop) (X Y : Finset O) : Prop :=
  ∃ h : O → O, IsIsoOn rX rY X h ∧ X.image h = Y

theorem IsIsoOn.toCovering {rX rY : O → O → Prop} {X : Finset O} {h : O → O}
    (hh : IsIsoOn rX rY X h) : IsCoveringOn rX rY X h :=
  ⟨hh.1, fun a ha b hb hab => (hh.2 a ha b hb).mp hab⟩

theorem Iso.toCovers {rX rY : O → O → Prop} {X Y : Finset O}
    (h : Iso rX rY X Y) : Covers rX rY X Y :=
  let ⟨f, hf, himg⟩ := h; ⟨f, hf.toCovering, himg⟩

/-- A finite closed set `X` is isominimal in `Q` iff it is pointwise minimal among all
    finite closed sets isomorphic to it in `Q`. -/
def Isominimal (Q : Rows) (X : Finset O) : Prop :=
  IsClosed X ∧ ∀ Y : Finset O, Iso (Q 1) (Q 1) X Y → pwLe X Y

/-- **Revision Lemma** (Carlson & Wilken 2012, §2 p. 177) — proved unconditionally for every
    additive `R₁⁺` presentation `presents (· ≤ 1) true Q`. -/
theorem revision_lemma {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {X Y : Finset O} (hXY_lt : ∀ x ∈ X, ∀ y ∈ Y, x < y)
    (hclosed : IsClosed (X ∪ Y)) (hclosedX : IsClosed X)
    (hno_edge : ∀ x ∈ X, ∀ y ∈ Y, ¬ Q 1 x y)
    {h f : O → O} (hh : IsCoveringOn (Q 1) (Q 1) (X ∪ Y) h)
    (hf : IsCoveringOn (Q 1) (Q 1) X f)
    (hle : ∀ x ∈ X, f x ≤ h x) :
    ∃ h' : O → O, IsCoveringOn (Q 1) (Q 1) (X ∪ Y) h' ∧
      (∀ x ∈ X, h' x = f x) ∧
      (∀ y ∈ indecs Y, h' y = h y) ∧
      (∀ z ∈ X ∪ Y, h' z ≤ h z) := by
  let g : O → O := fun a => if a ∈ X then f a else h a
  have hg_mono : StrictMonoOn g (indecs (X ∪ Y) : Set O) := by
    intro a ha b hb hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    by_cases haX : a ∈ X <;> by_cases hbX : b ∈ X
    · simp only [g, if_pos haX, if_pos hbX]
      exact hf.1.strictMono haX hbX hab
    · simp only [g, if_pos haX, if_neg hbX]
      exact lt_of_le_of_lt (hle a haX) (hh.1.strictMono (Finset.mem_union_left Y haX) hb'.1 hab)
    · have haY : a ∈ Y := (Finset.mem_union.mp ha'.1).resolve_left haX
      exact absurd hab (not_lt_of_gt (hXY_lt b hbX a haY))
    · simp only [g, if_neg haX, if_neg hbX]
      exact hh.1.strictMono ha'.1 hb'.1 hab
  have hg_ind : ∀ c ∈ indecs (X ∪ Y), Indec (g c) := by
    intro c hc
    have hc' := Finset.mem_filter.mp hc
    by_cases hcX : c ∈ X
    · simp only [g, if_pos hcX]; exact (hf.1.map_indec c hcX).mp hc'.2
    · simp only [g, if_neg hcX]; exact (hh.1.map_indec c hc'.1).mp hc'.2
  let h' : O → O := extendArith g
  have hh'_emb : IsClosedArithEmb (X ∪ Y) h' := extendArith_isClosedArithEmb hclosed hg_mono hg_ind
  have hh'_X : ∀ x ∈ X, h' x = f x := by
    intro x hx
    rw [hf.1.eq_extendArith hclosedX hx]
    simp only [h', extendArith]
    congr 1
    apply List.map_congr_left
    intro c hc
    simp only [g, if_pos (hclosedX.2 x hx (mem_acl_of_mem_anf hc))]
  have hh'_Y : ∀ y ∈ indecs Y, h' y = h y := by
    intro y hy
    have hy' := Finset.mem_filter.mp hy
    have hy_notX : y ∉ X := fun hyX => lt_irrefl y (hXY_lt y hyX y hy'.1)
    simp only [h', extendArith_of_indec g hy'.2, g, if_neg hy_notX]
  have hh'_le : ∀ z ∈ X ∪ Y, h' z ≤ h z := by
    intro z hz
    apply hh'_emb.le_of_indecs_le hclosed hh.1 _ hz
    intro c hc
    have hc' := Finset.mem_filter.mp hc
    simp only [h', extendArith_of_indec g hc'.2, g]
    split_ifs with hcX
    · exact hle c hcX
    · exact le_rfl
  refine ⟨h', ⟨hh'_emb, ?_⟩, hh'_X, hh'_Y, hh'_le⟩
  intro a ha b hb hab
  rcases eq_or_lt_of_le (presented_row_le hQ (by decide) hab) with rfl | hlt
  · exact row_reflexive hQ one_pos (by decide) _
  · have ha_ind : Indec a := by
      by_contra hni
      have h0_or_np : a = 0 ∨ ¬ Ordinal.IsPrincipal (· + ·) a := by
        by_cases h0 : a = 0
        · exact Or.inl h0
        · exact Or.inr fun hp => hni (indec_iff_isPrincipal.mpr ⟨pos_iff_ne_zero.mpr h0, hp⟩)
      exact ne_of_lt hlt (additive_rowOne_eq_of_zero_or_not_principal hQ (by decide) h0_or_np hab).symm
    by_cases haX : a ∈ X
    · have hbX : b ∈ X := by
        rcases Finset.mem_union.mp hb with hbX | hbY
        · exact hbX
        · exact absurd hab (hno_edge a haX b hbY)
      rw [hh'_X a haX, hh'_X b hbX]
      exact hf.2 a haX b hbX hab
    · have haY : a ∈ Y := (Finset.mem_union.mp ha).resolve_left haX
      have ha_indY : a ∈ indecs Y := Finset.mem_filter.mpr ⟨haY, ha_ind⟩
      rw [hh'_Y a ha_indY]
      have hcov_ab : Q 1 (h a) (h b) := hh.2 a ha b hb hab
      have hle1 : h a ≤ h' b := by
        rw [← hh'_Y a ha_indY]
        exact le_of_lt (hh'_emb.strictMono ha hb hlt)
      exact rowOne_between hQ (by decide) hle1 (hh'_le b hb) hcov_ab

/-! ### Unconditional `R₁⁺` Properties of `nextIndec` and Limits of Indecomposables -/

theorem isSuccLimit_omega0_opow {v : O} (hv : (0 : O) < v) :
    Order.IsSuccLimit ((ω : O) ^ v) := by
  have h1v : (1 : O) ≤ v := by simpa using Order.succ_le_of_lt hv
  have hsum : (1 : O) + (v - 1) = v := Ordinal.add_sub_cancel_of_le h1v
  rw [← hsum, Ordinal.opow_add, Ordinal.opow_one]
  exact Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0
    (Ordinal.opow_pos _ Ordinal.omega0_pos)

theorem trailingPower_succ_eq_zero (u : O) : Proofs.Dec8.trailingPower (u + 1) = 0 := by
  unfold Proofs.Dec8.trailingPower
  apply le_antisymm _ zero_le
  apply csSup_le
  · exact ⟨0, by simp⟩
  · intro v hv
    by_contra hpos
    have hvpos : (0 : O) < v := pos_iff_ne_zero.mpr (fun h => hpos (by simp [h]))
    rcases hv with ⟨q, hq⟩
    have hqne : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      exact ne_of_gt (add_pos_of_right zero_lt_one u) hq
    have hlim_pow : Order.IsSuccLimit ((ω : O) ^ v) := isSuccLimit_omega0_opow hvpos
    have hlim_prod : Order.IsSuccLimit ((ω : O) ^ v * q) :=
      Ordinal.isSuccLimit_mul_left hlim_pow (pos_iff_ne_zero.mpr hqne)
    rw [← hq] at hlim_prod
    exact Order.not_isSuccLimit_succ u hlim_prod

theorem nextIndec_ne_omega0_opow (α : O) : (ω : O) ^ nextIndec α ≠ nextIndec α := by
  by_cases hα : α = 0
  · subst hα
    rw [nextIndec_zero, Ordinal.opow_one]
    exact ne_of_gt Ordinal.one_lt_omega0
  · rw [nextIndec_of_ne_zero hα]
    intro heq
    have h1 := (Ordinal.opow_right_inj Ordinal.one_lt_omega0).mp heq
    have hlim : Order.IsSuccLimit ((ω : O) ^ (Ordinal.log ω α + 1)) :=
      isSuccLimit_omega0_opow (add_pos_of_right zero_lt_one _)
    rw [h1] at hlim
    exact Order.not_isSuccLimit_succ (Ordinal.log ω α) hlim

theorem nonEpsilonCap_nextIndec (α : O) : Proofs.Dec8.nonEpsilonCap (nextIndec α) = nextIndec α := by
  unfold Proofs.Dec8.nonEpsilonCap
  by_cases hα : α = 0
  · subst hα
    rw [nextIndec_zero]
    rw [dif_neg]
    rintro ⟨u, hu, heq⟩
    have h1u : (1 : O) ≤ u := by simpa using Order.succ_le_of_lt hu
    have hle : (ω : O) ≤ (ω : O) ^ u := by
      simpa using (Ordinal.opow_le_opow_right Ordinal.omega0_pos h1u)
    rw [← heq] at hle
    exact not_lt_of_ge hle Ordinal.one_lt_omega0
  · rw [nextIndec_of_ne_zero hα]
    have hex : ∃ u > (0 : O), (ω : O) ^ (Ordinal.log ω α + 1) = (ω : O) ^ u :=
      ⟨Ordinal.log ω α + 1, add_pos_of_right zero_lt_one _, rfl⟩
    rw [dif_pos hex]
    have hchoose : hex.choose = Ordinal.log ω α + 1 :=
      ((Ordinal.opow_right_inj Ordinal.one_lt_omega0).mp hex.choose_spec.2).symm
    rw [hchoose, trailingPower_succ_eq_zero, add_zero]

/-- Unconditionally in any additive `R₁⁺` presentation, `α^p ≤₁ y ↔ y = α^p`. -/
theorem rowOne_nextIndec_iff {Q : Rows} (hQ : presents (· ≤ 1) true Q) (α y : O) :
    Q 1 (nextIndec α) y ↔ y = nextIndec α := by
  rw [Proofs.Dec8.rowOne_iff_nonEpsilonCap hQ (nextIndec_ne_omega0_opow α),
      nonEpsilonCap_nextIndec]
  constructor
  · rintro ⟨h1, h2⟩; exact le_antisymm h2 h1
  · rintro rfl; exact ⟨le_rfl, le_rfl⟩

/-- Unconditionally in any additive `R₁⁺` presentation, if `α ≤₁ β` with `α < β`, then `α` is
    a limit of indecomposable ordinals. -/
theorem limit_indec_of_strict_rowOne {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {α β : O} (h : Q 1 α β) (hlt : α < β) :
    Indec α ∧ ∀ γ < α, nextIndec γ < α := by
  have hind : Indec α := by
    by_contra hni
    have h0_or_np : α = 0 ∨ ¬ Ordinal.IsPrincipal (· + ·) α := by
      by_cases h0 : α = 0
      · exact Or.inl h0
      · exact Or.inr fun hp => hni (indec_iff_isPrincipal.mpr ⟨pos_iff_ne_zero.mpr h0, hp⟩)
    exact ne_of_lt hlt (additive_rowOne_eq_of_zero_or_not_principal hQ (by decide) h0_or_np h).symm
  refine ⟨hind, fun γ hγ => ?_⟩
  have hle : nextIndec γ ≤ α := nextIndec_le_of_indec_of_lt hind hγ
  rcases lt_or_eq_of_le hle with hlt' | heq
  · exact hlt'
  · rw [← heq] at h
    have := (rowOne_nextIndec_iff hQ γ β).mp h
    rw [heq] at this
    exact absurd this.symm (ne_of_lt hlt)

/-! ### Isomorphism & Covering Algebra -/

theorem IsCoveringOn.id {r : O → O → Prop} {X : Finset O} (hX : IsClosed X) :
    IsCoveringOn r r X _root_.id :=
  ⟨IsClosedArithEmb.id hX, fun _ _ _ _ h => h⟩

theorem IsIsoOn.id {r : O → O → Prop} {X : Finset O} (hX : IsClosed X) :
    IsIsoOn r r X _root_.id :=
  ⟨IsClosedArithEmb.id hX, fun _ _ _ _ => Iff.rfl⟩

theorem IsCoveringOn.comp {r₁ r₂ r₃ : O → O → Prop} {X : Finset O} {f g : O → O}
    (hf : IsCoveringOn r₁ r₂ X f) (hg : IsCoveringOn r₂ r₃ (X.image f) g) :
    IsCoveringOn r₁ r₃ X (g ∘ f) :=
  ⟨hf.1.comp hg.1, fun a ha b hb hab =>
    hg.2 (f a) (Finset.mem_image_of_mem f ha) (f b) (Finset.mem_image_of_mem f hb)
      (hf.2 a ha b hb hab)⟩

theorem IsIsoOn.comp {r₁ r₂ r₃ : O → O → Prop} {X : Finset O} {f g : O → O}
    (hf : IsIsoOn r₁ r₂ X f) (hg : IsIsoOn r₂ r₃ (X.image f) g) :
    IsIsoOn r₁ r₃ X (g ∘ f) :=
  ⟨hf.1.comp hg.1, fun a ha b hb =>
    (hf.2 a ha b hb).trans
      (hg.2 (f a) (Finset.mem_image_of_mem f ha) (f b) (Finset.mem_image_of_mem f hb))⟩

theorem IsIsoOn.inv {r₁ r₂ : O → O → Prop} {X : Finset O} {h : O → O}
    (hX : IsClosed X) (hh : IsIsoOn r₁ r₂ X h) :
    IsIsoOn r₂ r₁ (X.image h) (finInv X h) := by
  refine ⟨hh.1.inv hX, fun a ha b hb => ?_⟩
  have ha' := finInv_mem ha
  have hb' := finInv_mem hb
  rw [hh.2 _ ha' _ hb', apply_finInv ha, apply_finInv hb]

theorem Iso.refl {r : O → O → Prop} {X : Finset O} (hX : IsClosed X) : Iso r r X X :=
  ⟨_root_.id, IsIsoOn.id hX, by simp⟩

theorem Iso.symm {r₁ r₂ : O → O → Prop} {X Y : Finset O} (hX : IsClosed X)
    (h : Iso r₁ r₂ X Y) : Iso r₂ r₁ Y X := by
  rcases h with ⟨f, hf, rfl⟩
  refine ⟨finInv X f, hf.inv hX, ?_⟩
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact finInv_mem hy
  · intro hx; exact ⟨f x, Finset.mem_image_of_mem f hx, finInv_apply hf.1.strictMono hx⟩

theorem Iso.trans {r₁ r₂ r₃ : O → O → Prop} {X Y Z : Finset O}
    (h1 : Iso r₁ r₂ X Y) (h2 : Iso r₂ r₃ Y Z) : Iso r₁ r₃ X Z := by
  rcases h1 with ⟨f, hf, rfl⟩
  rcases h2 with ⟨g, hg, rfl⟩
  refine ⟨g ∘ f, hf.comp hg, ?_⟩
  ext x; simp [Finset.mem_image]

theorem IsClosedArithEmb.mono {X Y : Finset O} {h : O → O}
    (hh : IsClosedArithEmb Y h) (hXY : X ⊆ Y) (hX : IsClosed X) :
    IsClosedArithEmb X h := by
  have heq : ∀ x ∈ X, h x = extendArith h x := by
    intro x hx
    suffices ∀ l : List O, (∀ c ∈ l, Indec c) → l.Pairwise (· ≥ ·) →
        (∀ s ∈ partialSums l, s ∈ X) → (∀ c ∈ l, c ∈ X) →
        h l.sum = (l.map h).sum by
      simpa [extendArith, anf_sum] using this (anf x) (anf_indec x) (anf_pairwise x)
        (fun s hs => hX.2 x hx (by simp [acl, hs]))
        (fun c hc => hX.2 x hx (mem_acl_of_mem_anf hc))
    intro l
    induction l using List.reverseRecOn with
    | nil => intros; simpa using hh.map_zero
    | append_singleton l a ih =>
      intro hind hpw hps hmem
      have haX : a ∈ X := hmem a (by simp)
      have hl_ind : ∀ c ∈ l, Indec c := fun c hc => hind c (by simp [hc])
      have hl_pw : l.Pairwise (· ≥ ·) := (List.pairwise_append.mp hpw).1
      have hl_mem : ∀ c ∈ l, c ∈ X := fun c hc => hmem c (by simp [hc])
      have hl_ps : ∀ s ∈ partialSums l, s ∈ X := fun s hs => by
        rcases partialSums_mem_anf_prefix hs with ⟨p, hpne, hpre, rfl⟩
        exact hps _ (mem_partialSums_of_prefix hpne (hpre.trans (List.prefix_append l [a])))
      by_cases hl : l = []
      · subst hl; simp
      · have hlsum : l.sum ∈ X := hl_ps _ (sum_mem_partialSums hl)
        have hsum : l.sum + a ∈ X := by
          have : (l ++ [a]).sum ∈ partialSums (l ++ [a]) := sum_mem_partialSums (by simp)
          simpa [List.sum_append] using hps _ this
        rw [List.sum_append, List.sum_singleton, List.map_append, List.map_singleton,
            List.sum_append, List.sum_singleton,
            hh.map_add l.sum (hXY hlsum) a (hXY haX) (hXY hsum),
            ih hl_ind hl_pw hl_ps hl_mem]
  have hmono_ind : StrictMonoOn h (indecs X : Set O) := fun a ha b hb hab =>
    hh.strictMono (hXY (Finset.mem_filter.mp ha).1) (hXY (Finset.mem_filter.mp hb).1) hab
  have hind_img : ∀ c ∈ indecs X, Indec (h c) := fun c hc =>
    (hh.map_indec c (hXY (Finset.mem_filter.mp hc).1)).mp (Finset.mem_filter.mp hc).2
  have hext := extendArith_isClosedArithEmb hX hmono_ind hind_img
  refine ⟨fun a ha b hb hab => hh.strictMono (hXY ha) (hXY hb) hab,
    hh.map_zero,
    fun a ha b hb hab => hh.map_add a (hXY ha) b (hXY hb) (hXY hab), ?_,
    fun a ha => hh.map_indec a (hXY ha)⟩
  have himg : X.image h = X.image (extendArith h) := by
    ext y; simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (heq x hx).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, heq x hx⟩
  rw [himg]
  exact hext.closed_image

theorem IsCoveringOn.mono {r₁ r₂ : O → O → Prop} {X Y : Finset O} {h : O → O}
    (hh : IsCoveringOn r₁ r₂ Y h) (hXY : X ⊆ Y) (hX : IsClosed X) :
    IsCoveringOn r₁ r₂ X h :=
  ⟨hh.1.mono hXY hX, fun a ha b hb hab => hh.2 a (hXY ha) b (hXY hb) hab⟩

theorem IsIsoOn.mono {r₁ r₂ : O → O → Prop} {X Y : Finset O} {h : O → O}
    (hh : IsIsoOn r₁ r₂ Y h) (hXY : X ⊆ Y) (hX : IsClosed X) :
    IsIsoOn r₁ r₂ X h :=
  ⟨hh.1.mono hXY hX, fun a ha b hb => hh.2 a (hXY ha) b (hXY hb)⟩

/-- Every finite closed subset of an additive `R₁⁺` presentation is a `Pattern`. -/
def patternOfClosed {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {X : Finset O} (hX : IsClosed X) : Pattern where
  univ := X
  rel := Q 1
  closed := hX
  refl := fun a _ => row_reflexive hQ one_pos (by decide) a
  trans := fun _ _ _ _ _ _ h1 h2 => rowOne_transitive hQ (by decide) h1 h2
  le := fun _ _ _ _ h => presented_row_le hQ (by decide) h
  between := fun _ _ _ _ _ _ h1 h2 h3 => rowOne_between hQ (by decide) h1 h2 h3
  indec_of_lt := fun _ _ _ _ hlt h => (limit_indec_of_strict_rowOne hQ h hlt).1

/-! ### Core Structure Theorem Interface (Carlson & Wilken 2012, §2 pp. 177–178) -/

/-- Interface for the Core Structure Theorem (Carlson & Wilken 2012, §2, summarizing
    Carlson 2001 Theorem 5.9 & Corollary 6.11). -/
structure CoreStructure {Q : Rows} (hQ : presents (· ≤ 1) true Q) (core : O) : Prop where
  /-- (1) The core is an ordinal equal to the union of all finite isominimal sets. -/
  mem_core_iff : ∀ α : O, α < core ↔ ∃ X : Finset O, Isominimal Q X ∧ α ∈ X
  /-- (2a) Every pattern is isomorphic to an isominimal set. -/
  exists_iso_isominimal : ∀ P : Pattern, ∃ X : Finset O, Isominimal Q X ∧ Iso P.rel (Q 1) P.univ X
  /-- (2b) Every covering of an isominimal set `X` satisfies `X ≤_pw X'`. -/
  isominimal_le_covering : ∀ {X Y : Finset O}, Isominimal Q X → Covers (Q 1) (Q 1) X Y → pwLe X Y
  /-- (3) Any covering into the core of an isominimal subset `X ⊆ Y` extends to `Y`. -/
  covering_extend : ∀ {X Y : Finset O} {h : O → O},
    Isominimal Q X → Isominimal Q Y → X ⊆ Y →
    IsCoveringOn (Q 1) (Q 1) X h → (∀ x ∈ X, h x < core) →
    ∃ h' : O → O, IsCoveringOn (Q 1) (Q 1) Y h' ∧
      (∀ x ∈ X, h' x = h x) ∧ (∀ y ∈ Y, h' y < core)
  /-- (4) A maximal `≤₁`-witness in an isominimal set is globally maximal. -/
  max_rowOne_global : ∀ {X : Finset O} {α β : O},
    Isominimal Q X → α ∈ X → β ∈ X → Q 1 α β →
    (∀ γ ∈ X, Q 1 α γ → γ ≤ β) → ∀ γ : O, Q 1 α γ → γ ≤ β
  /-- (5) Isominimal sets are downward closed under `≤₁`. -/
  downward_rowOne : ∀ {X : Finset O} {α ξ : O},
    Isominimal Q X → α ∈ X → Q 1 ξ α → ξ ∈ X

namespace CoreStructure

variable {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}

theorem isominimal_iso_eq (_cs : CoreStructure hQ core) {X Y : Finset O}
    (hX : Isominimal Q X) (hY : Isominimal Q Y) (hiso : Iso (Q 1) (Q 1) X Y) : X = Y :=
  pwLe_antisymm (hX.2 Y hiso) (hY.2 X (hiso.symm hX.1))

theorem unique_isominimal_iso (cs : CoreStructure hQ core) (P : Pattern) :
    ∃! X : Finset O, Isominimal Q X ∧ Iso P.rel (Q 1) P.univ X := by
  rcases cs.exists_iso_isominimal P with ⟨X, hX, hiso⟩
  refine ⟨X, ⟨hX, hiso⟩, fun Y ⟨hY, hisoY⟩ => ?_⟩
  exact (cs.isominimal_iso_eq hX hY ((hiso.symm P.closed).trans hisoY)).symm

theorem isominimal_le_apply (cs : CoreStructure hQ core) {X : Finset O} {h : O → O}
    (hX : Isominimal Q X) (hh : IsCoveringOn (Q 1) (Q 1) X h) :
    ∀ x ∈ X, x ≤ h x :=
  (pwLe_iff_of_strictMonoOn hh.1.strictMono rfl).mp
    (cs.isominimal_le_covering hX ⟨h, hh, rfl⟩)

theorem isClosed_union {X Y : Finset O} (hX : IsClosed X) (hY : IsClosed Y) :
    IsClosed (X ∪ Y) :=
  ⟨hX.1.mono Finset.subset_union_left, fun x hx c hc => by
    rcases Finset.mem_union.mp hx with hxX | hxY
    · exact Finset.mem_union_left Y (hX.2 x hxX hc)
    · exact Finset.mem_union_right X (hY.2 x hxY hc)⟩

theorem isominimal_union (cs : CoreStructure hQ core) {X Y : Finset O}
    (hX : Isominimal Q X) (hY : Isominimal Q Y) : Isominimal Q (X ∪ Y) := by
  have hXY : IsClosed (X ∪ Y) := isClosed_union hX.1 hY.1
  rcases cs.exists_iso_isominimal (patternOfClosed hQ hXY) with ⟨Z, hZ, ⟨h, hh, himg⟩⟩
  dsimp only [patternOfClosed] at hh himg
  have hle_left : ∀ a ∈ X ∪ Y, h a ≤ a := by
    have hZle : pwLe Z (X ∪ Y) := hZ.2 (X ∪ Y) ((Iso.symm hXY ⟨h, hh, himg⟩))
    have hinv_le : ∀ z ∈ Z, z ≤ finInv (X ∪ Y) h z := by
      rw [← himg] at hZle ⊢
      exact (pwLe_iff_of_strictMonoOn (hh.1.inv hXY).strictMono (by
        ext x; rw [Finset.mem_image]; constructor
        · rintro ⟨y, hy, rfl⟩; exact finInv_mem hy
        · intro hx; exact ⟨h x, Finset.mem_image_of_mem h hx, finInv_apply hh.1.strictMono hx⟩)).mp hZle
    intro a ha
    have hmem : h a ∈ Z := himg ▸ Finset.mem_image_of_mem h ha
    have := hinv_le (h a) hmem
    rwa [finInv_apply hh.1.strictMono ha] at this
  have hge_X : ∀ x ∈ X, x ≤ h x :=
    cs.isominimal_le_apply hX (hh.toCovering.mono Finset.subset_union_left hX.1)
  have hge_Y : ∀ y ∈ Y, y ≤ h y :=
    cs.isominimal_le_apply hY (hh.toCovering.mono Finset.subset_union_right hY.1)
  have heq : ∀ a ∈ X ∪ Y, h a = a := fun a ha => by
    apply le_antisymm (hle_left a ha)
    rcases Finset.mem_union.mp ha with haX | haY
    · exact hge_X a haX
    · exact hge_Y a haY
  have hZeq : Z = X ∪ Y := by
    rw [← himg]
    ext a
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩; rwa [heq x hx]
    · intro ha; exact ⟨a, ha, heq a ha⟩
  rwa [← hZeq]

theorem isominimal_subset_core (cs : CoreStructure hQ core) {X : Finset O}
    (hX : Isominimal Q X) : ∀ x ∈ X, x < core :=
  fun x hx => (cs.mem_core_iff x).mpr ⟨X, hX, hx⟩

theorem isominimal_singleton_zero (cs : CoreStructure hQ core) : Isominimal Q {0} := by
  have hcl : IsClosed ({0} : Finset O) := by simpa [acl_zero] using isClosed_acl 0
  rcases cs.exists_iso_isominimal (patternOfClosed hQ hcl) with ⟨Z, hZ, ⟨h, hh, himg⟩⟩
  dsimp only [patternOfClosed] at hh himg
  have hZeq : Z = {0} := by
    rw [← himg]; ext y; simp [hh.1.map_zero]
  rwa [← hZeq]

theorem exists_isominimal_superset (cs : CoreStructure hQ core) {F : Finset O}
    (hF : ∀ a ∈ F, a < core) : ∃ X : Finset O, Isominimal Q X ∧ F ⊆ X := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨{0}, cs.isominimal_singleton_zero, Finset.empty_subset _⟩
  | insert a s _ ih =>
    rcases (cs.mem_core_iff a).mp (hF a (Finset.mem_insert_self a s)) with ⟨Xa, hXa, haXa⟩
    rcases ih (fun x hx => hF x (Finset.mem_insert_of_mem hx)) with ⟨Xs, hXs, hsXs⟩
    refine ⟨Xa ∪ Xs, cs.isominimal_union hXa hXs, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact Finset.mem_union_left Xs haXa
    · exact Finset.mem_union_right Xa (hsXs hxs)

/-- Consequence of the Revision Lemma and Core Structure Theorem (2)
    (Carlson & Wilken 2012, §2 p. 179). -/
theorem isominimal_left_of_union (cs : CoreStructure hQ core) {X Y : Finset O}
    (hXY_lt : ∀ x ∈ X, ∀ y ∈ Y, x < y)
    (hclosedX : IsClosed X)
    (hno_edge : ∀ x ∈ X, ∀ y ∈ Y, ¬ Q 1 x y)
    (hiso : Isominimal Q (X ∪ Y)) : Isominimal Q X := by
  rcases cs.exists_iso_isominimal (patternOfClosed hQ hclosedX) with ⟨Z, hZ, ⟨f, hf, himg⟩⟩
  dsimp only [patternOfClosed] at hf himg
  have hfle : ∀ x ∈ X, f x ≤ x := by
    have hZle : pwLe Z X := hZ.2 X (Iso.symm hclosedX ⟨f, hf, himg⟩)
    have hinv_le : ∀ z ∈ Z, z ≤ finInv X f z := by
      rw [← himg] at hZle ⊢
      exact (pwLe_iff_of_strictMonoOn (hf.1.inv hclosedX).strictMono (by
        ext x; rw [Finset.mem_image]; constructor
        · rintro ⟨y, hy, rfl⟩; exact finInv_mem hy
        · intro hx; exact ⟨f x, Finset.mem_image_of_mem f hx, finInv_apply hf.1.strictMono hx⟩)).mp hZle
    intro x hx
    have := hinv_le (f x) (himg ▸ Finset.mem_image_of_mem f hx)
    rwa [finInv_apply hf.1.strictMono hx] at this
  rcases revision_lemma hQ hXY_lt hiso.1 hclosedX hno_edge
      (IsCoveringOn.id hiso.1) hf.toCovering hfle with
    ⟨h', hh', hh'_X, _, _⟩
  have hge := cs.isominimal_le_apply hiso hh'
  have hfeq : ∀ x ∈ X, f x = x := fun x hx =>
    le_antisymm (hfle x hx) (hh'_X x hx ▸ hge x (Finset.mem_union_left Y hx))
  have hZeq : Z = X := by
    rw [← himg]; ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; rwa [hfeq a ha]
    · intro hx; exact ⟨x, hx, hfeq x hx⟩
  rwa [← hZeq]

/-- Existence and uniqueness of `lh(α)` for every `α < core` (Carlson & Wilken 2012, §2 p. 179). -/
theorem existsUnique_lh (cs : CoreStructure hQ core) {α : O} (hα : α < core) :
    ∃! β : O, Q 1 α β ∧ ∀ γ : O, Q 1 α γ → γ ≤ β := by
  classical
  rcases (cs.mem_core_iff α).mp hα with ⟨X, hX, hαX⟩
  let S := X.filter (fun γ => Q 1 α γ)
  have hSne : S.Nonempty := ⟨α, Finset.mem_filter.mpr ⟨hαX, row_reflexive hQ one_pos (by decide) α⟩⟩
  let β := S.max' hSne
  have hβS : β ∈ S := Finset.max'_mem S hSne
  have hβX : β ∈ X := (Finset.mem_filter.mp hβS).1
  have hαβ : Q 1 α β := (Finset.mem_filter.mp hβS).2
  have hmax_loc : ∀ γ ∈ X, Q 1 α γ → γ ≤ β := fun γ hγX hαγ =>
    Finset.le_max' S γ (Finset.mem_filter.mpr ⟨hγX, hαγ⟩)
  have hmax_glob : ∀ γ : O, Q 1 α γ → γ ≤ β :=
    cs.max_rowOne_global hX hαX hβX hαβ hmax_loc
  exact ⟨β, ⟨hαβ, hmax_glob⟩, fun β' ⟨h1, h2⟩ => le_antisymm (hmax_glob β' h1) (h2 β hαβ)⟩

/-- `lh(α)`: the largest ordinal `β` such that `α ≤₁ β` (defined for `α < core`). -/
noncomputable def lh (cs : CoreStructure hQ core) (α : O) : O :=
  if h : α < core then (cs.existsUnique_lh h).choose else α

theorem lh_rowOne (cs : CoreStructure hQ core) {α : O} (hα : α < core) :
    Q 1 α (cs.lh α) := by
  simp only [lh, dif_pos hα]
  exact (cs.existsUnique_lh hα).choose_spec.1.1

theorem rowOne_le_lh (cs : CoreStructure hQ core) {α γ : O} (hα : α < core) (h : Q 1 α γ) :
    γ ≤ cs.lh α := by
  simp only [lh, dif_pos hα]
  exact (cs.existsUnique_lh hα).choose_spec.1.2 γ h

theorem le_lh (cs : CoreStructure hQ core) {α : O} (hα : α < core) : α ≤ cs.lh α :=
  cs.rowOne_le_lh hα (row_reflexive hQ one_pos (by decide) α)

theorem lh_mem_of_isominimal (cs : CoreStructure hQ core) {X : Finset O} {α : O}
    (hX : Isominimal Q X) (hαX : α ∈ X) : cs.lh α ∈ X := by
  classical
  have hα : α < core := cs.isominimal_subset_core hX α hαX
  let S := X.filter (fun γ => Q 1 α γ)
  have hSne : S.Nonempty := ⟨α, Finset.mem_filter.mpr ⟨hαX, row_reflexive hQ one_pos (by decide) α⟩⟩
  let β := S.max' hSne
  have hβS : β ∈ S := Finset.max'_mem S hSne
  have hβX : β ∈ X := (Finset.mem_filter.mp hβS).1
  have hαβ : Q 1 α β := (Finset.mem_filter.mp hβS).2
  have hmax_glob : ∀ γ : O, Q 1 α γ → γ ≤ β :=
    cs.max_rowOne_global hX hαX hβX hαβ
      (fun γ hγX hαγ => Finset.le_max' S γ (Finset.mem_filter.mpr ⟨hγX, hαγ⟩))
  have hβeq : β = cs.lh α := le_antisymm (cs.rowOne_le_lh hα hαβ) (hmax_glob _ (cs.lh_rowOne hα))
  rwa [← hβeq]

theorem lh_lt_core (cs : CoreStructure hQ core) {α : O} (hα : α < core) : cs.lh α < core := by
  rcases (cs.mem_core_iff α).mp hα with ⟨X, hX, hαX⟩
  exact cs.isominimal_subset_core hX _ (cs.lh_mem_of_isominimal hX hαX)

theorem lh_eq_self_of_nextIndec (cs : CoreStructure hQ core) {α : O} (h : nextIndec α < core) :
    cs.lh (nextIndec α) = nextIndec α :=
  (rowOne_nextIndec_iff hQ α (cs.lh (nextIndec α))).mp (cs.lh_rowOne h)

/-- Carlson & Wilken 2012, §2 p. 179: in an isominimal set `X`, an indecomposable `α ∈ X`
    equals `prev^p` (where `prev` is the previous indecomposable in `X`, or `0`) iff `lh(α) = α`. -/
theorem nextIndec_iff_lh_eq (cs : CoreStructure hQ core) {X : Finset O} {α prev : O}
    (hX : Isominimal Q X) (hα : α ∈ indecs X)
    (hprev_lt : prev < α)
    (hprev_max : ∀ c ∈ indecs X, c < α → c ≤ prev) :
    α = nextIndec prev ↔ cs.lh α = α := by
  have hαX : α ∈ X := (Finset.mem_filter.mp hα).1
  have hα_ind : Indec α := (Finset.mem_filter.mp hα).2
  have hα_core : α < core := cs.isominimal_subset_core hX α hαX
  constructor
  · intro heq
    rw [heq] at hα_core ⊢
    exact cs.lh_eq_self_of_nextIndec hα_core
  · intro hlh
    have hle : nextIndec prev ≤ α := nextIndec_le_of_indec_of_lt hα_ind hprev_lt
    rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      let g : O → O := fun c => if c = α then nextIndec prev else c
      have hg_mono : StrictMonoOn g (indecs X : Set O) := by
        intro a ha b hb hab
        by_cases haα : a = α <;> by_cases hbα : b = α
        · subst haα hbα; exact absurd hab (lt_irrefl _)
        · simp only [g, if_pos haα, if_neg hbα]; subst haα; exact lt_trans hlt hab
        · simp only [g, if_neg haα, if_pos hbα]; subst hbα
          have h1 : a ≤ prev := hprev_max a ha hab
          exact lt_of_le_of_lt h1 (nextIndec_isLeast prev).1.2
        · simp only [g, if_neg haα, if_neg hbα]; exact hab
      have hg_ind : ∀ c ∈ indecs X, Indec (g c) := by
        intro c hc
        simp only [g]
        split_ifs
        · exact (nextIndec_isLeast prev).1.1
        · exact (Finset.mem_filter.mp hc).2
      let h : O → O := extendArith g
      have hh_emb : IsClosedArithEmb X h := extendArith_isClosedArithEmb hX.1 hg_mono hg_ind
      have hh_le : ∀ x ∈ X, h x ≤ x := by
        intro x hx
        have := hh_emb.le_of_indecs_le hX.1 (IsClosedArithEmb.id hX.1) (fun c hc => by
          simp only [h, extendArith_of_indec g (Finset.mem_filter.mp hc).2, g, _root_.id]
          split_ifs with hcα
          · subst hcα; exact le_of_lt hlt
          · exact le_rfl) hx
        simpa using this
      have hh_cov : IsCoveringOn (Q 1) (Q 1) X h := by
        refine ⟨hh_emb, fun a ha b hb hab => ?_⟩
        rcases eq_or_lt_of_le (presented_row_le hQ (by decide) hab) with rfl | hlt_ab
        · exact row_reflexive hQ one_pos (by decide) _
        · have ha_ind : Indec a := (limit_indec_of_strict_rowOne hQ hab hlt_ab).1
          have ha_ne : a ≠ α := by
            intro rfl
            have hb_le : b ≤ cs.lh a := cs.rowOne_le_lh hα_core hab
            rw [hlh] at hb_le
            exact not_lt_of_ge hb_le hlt_ab
          have hha : h a = a := by
            simp [h, extendArith_of_indec g ha_ind, g, if_neg ha_ne]
          rw [hha]
          have hle1 : a ≤ h b := by
            rw [← hha]; exact le_of_lt (hh_emb.strictMono ha hb hlt_ab)
          exact rowOne_between hQ (by decide) hle1 (hh_le b hb) hab
      have hge := cs.isominimal_le_apply hX hh_cov α hαX
      have hhα : h α = nextIndec prev := by
        simp [h, extendArith_of_indec g hα_ind, g]
      rw [hhα] at hge
      exact not_lt_of_ge hge hlt
    · exact heq.symm

/-- Carlson & Wilken 2012, §2 p. 179: for `α < core`, `α ≤₁ α + 1` iff `α` is a limit of
    indecomposable ordinals. -/
theorem rowOne_succ_iff_limit_indec (cs : CoreStructure hQ core) {α : O} (hα : α < core) :
    Q 1 α (α + 1) ↔ Indec α ∧ ∀ γ < α, nextIndec γ < α := by
  classical
  constructor
  · intro h
    exact limit_indec_of_strict_rowOne hQ h (lt_add_of_pos_right α zero_lt_one)
  · rintro ⟨hα_ind, hlim⟩
    rcases (cs.mem_core_iff α).mp hα with ⟨X, hX, hαX⟩
    let S := (indecs X).filter (· < α)
    let prev : O := if hS : S.Nonempty then S.max' hS else 0
    have hprev_lt : prev < α := by
      simp only [prev]
      split_ifs with hS
      · exact (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      · exact indec_pos hα_ind
    have hprev_max : ∀ c ∈ indecs X, c < α → c ≤ prev := by
      intro c hc hlt
      have hcS : c ∈ S := Finset.mem_filter.mpr ⟨hc, hlt⟩
      have hS : S.Nonempty := ⟨c, hcS⟩
      simp only [prev, dif_pos hS]
      exact Finset.le_max' S c hcS
    have hne : α ≠ nextIndec prev := ne_of_gt (hlim prev hprev_lt)
    have hlh_ne : cs.lh α ≠ α := fun heq =>
      hne ((cs.nextIndec_iff_lh_eq hX (Finset.mem_filter.mpr ⟨hαX, hα_ind⟩) hprev_lt hprev_max).mpr heq)
    have hlh_gt : α < cs.lh α := lt_of_le_of_ne (cs.le_lh hα) hlh_ne.symm
    have hsucc_le : α + 1 ≤ cs.lh α := Order.succ_le_of_lt hlh_gt
    exact rowOne_between hQ (by decide) le_self_add hsucc_le (cs.lh_rowOne hα)

/-- Inserting `nextIndec (max X)` into a finite isominimal set `X` preserves isominimality. -/
theorem isominimal_insert_nextIndec (cs : CoreStructure hQ core) {X : Finset O}
    (hX : Isominimal Q X) :
    Isominimal Q (insert (nextIndec (X.max' hX.1.1)) X) := by
  let μ := X.max' hX.1.1
  let β := nextIndec μ
  have hβ_ind : Indec β := (nextIndec_isLeast μ).1.1
  have hX_lt_β : ∀ x ∈ X, x < β := fun x hx =>
    lt_of_le_of_lt (Finset.le_max' X x hx) (nextIndec_isLeast μ).1.2
  have hcl_ins : IsClosed (insert β X) := by
    refine ⟨⟨β, Finset.mem_insert_self β X⟩, fun x hx c hc => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxX
    · rw [acl_of_indec hβ_ind] at hc
      rcases Finset.mem_insert.mp hc with rfl | hc'
      · exact Finset.mem_insert_of_mem (zero_mem_of_isClosed hX.1)
      · rw [Finset.mem_singleton.mp hc']; exact Finset.mem_insert_self β X
    · exact Finset.mem_insert_of_mem (hX.1.2 x hxX hc)
  have hno_edge : ∀ x ∈ X, ¬ Q 1 x β := fun x hx h => by
    have hlh_mem : cs.lh x ∈ X := cs.lh_mem_of_isominimal hX hx
    have hβ_le : β ≤ cs.lh x := cs.rowOne_le_lh (cs.isominimal_subset_core hX x hx) h
    exact not_lt_of_ge hβ_le (hX_lt_β (cs.lh x) hlh_mem)
  rcases cs.exists_iso_isominimal (patternOfClosed hQ hcl_ins) with ⟨Z, hZ, ⟨f, hf, himg⟩⟩
  dsimp only [patternOfClosed] at hf himg
  have hZ_union : Z = X.image f ∪ {f β} := by
    rw [← himg]; ext y; simp [Finset.mem_image, or_comm]
  have hX_img_lt : ∀ a ∈ X.image f, ∀ b ∈ ({f β} : Finset O), a < b := by
    intro a ha b hb
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rw [Finset.mem_singleton.mp hb]
    exact hf.1.strictMono (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self β X) (hX_lt_β x hx)
  have hX_img_no : ∀ a ∈ X.image f, ∀ b ∈ ({f β} : Finset O), ¬ Q 1 a b := by
    intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rw [Finset.mem_singleton.mp hb] at hab
    exact hno_edge x hx ((hf.2 x (Finset.mem_insert_of_mem hx) β (Finset.mem_insert_self β X)).mpr hab)
  have hX_img_cl : IsClosed (X.image f) :=
    (hf.1.mono (Finset.subset_insert β X) hX.1).closed_image
  have hX_img_iso : Isominimal Q (X.image f) :=
    cs.isominimal_left_of_union hX_img_lt hX_img_cl hX_img_no (hZ_union ▸ hZ)
  have hX_eq : X.image f = X :=
    (cs.isominimal_iso_eq hX hX_img_iso ⟨f, hf.mono (Finset.subset_insert β X) hX.1, rfl⟩).symm
  have hf_id : ∀ x ∈ X, f x = x :=
    strictMonoOn_eq_of_image_eq (hf.1.mono (Finset.subset_insert β X) hX.1).strictMono
      (fun _ _ _ _ h => h) hX_eq (by simp)
  have hfβ_Z : f β ∈ Z := himg ▸ Finset.mem_image_of_mem f (Finset.mem_insert_self β X)
  have hfβ_ind : Indec (f β) := (hf.1.map_indec β (Finset.mem_insert_self β X)).mp hβ_ind
  have hfβ_max : ∀ z ∈ Z, z ≤ f β := by
    intro z hz
    rw [hZ_union] at hz
    rcases Finset.mem_union.mp hz with hzX | hzβ
    · exact le_of_lt (hX_img_lt z hzX (f β) (Finset.mem_singleton_self _))
    · rw [Finset.mem_singleton.mp hzβ]
  have hlh_fβ : cs.lh (f β) = f β := by
    have hcore_fβ := cs.isominimal_subset_core hZ (f β) hfβ_Z
    exact le_antisymm (hfβ_max _ (cs.lh_mem_of_isominimal hZ hfβ_Z)) (cs.le_lh hcore_fβ)
  -- Largest indecomposable in `Z` below `f β` is `largestComp μ` (if `μ ≠ 0`) or `0` (if `μ = 0`).
  let prev : O := if μ = 0 then 0 else largestComp μ
  have hprev_lt : prev < f β := by
    by_cases hμ : μ = 0
    · simp only [prev, if_pos hμ]; exact indec_pos hfβ_ind
    · simp only [prev, if_neg hμ]
      have hlcX : largestComp μ ∈ X :=
        hX.1.2 μ (Finset.max'_mem X hX.1.1) (mem_acl_of_mem_anf (by rw [anf_of_ne_zero hμ]; simp))
      have hlc_img : largestComp μ ∈ X.image f := hX_eq.symm ▸ hlcX
      exact hX_img_lt _ hlc_img _ (Finset.mem_singleton_self _)
  have hprev_max : ∀ c ∈ indecs Z, c < f β → c ≤ prev := by
    intro c hc hlt
    have hcZ : c ∈ Z := (Finset.mem_filter.mp hc).1
    have hc_ind : Indec c := (Finset.mem_filter.mp hc).2
    have hcX : c ∈ X := by
      rw [hZ_union, hX_eq] at hcZ
      rcases Finset.mem_union.mp hcZ with hcX | hcβ
      · exact hcX
      · exact absurd (Finset.mem_singleton.mp hcβ) (ne_of_lt hlt)
    have hc_le_μ : c ≤ μ := Finset.le_max' X c hcX
    by_cases hμ : μ = 0
    · rw [hμ] at hc_le_μ
      exact absurd (le_antisymm hc_le_μ zero_le) (ne_of_gt (indec_pos hc_ind))
    · simp only [prev, if_neg hμ]
      have hlt_next : c < nextIndec (largestComp μ) := by
        rw [← nextIndec_eq_largestComp hμ]
        exact lt_of_le_of_lt hc_le_μ (nextIndec_isLeast μ).1.2
      by_contra hgt
      have := nextIndec_le_of_indec_of_lt hc_ind (lt_of_not_ge hgt)
      exact not_lt_of_ge this hlt_next
  have hfβ_eq : f β = nextIndec prev :=
    (cs.nextIndec_iff_lh_eq hZ (Finset.mem_filter.mpr ⟨hfβ_Z, hfβ_ind⟩) hprev_lt hprev_max).mpr hlh_fβ
  have hnext_prev : nextIndec prev = β := by
    by_cases hμ : μ = 0
    · simp [prev, hμ, β]
    · simp only [prev, if_neg hμ, β]
      exact (nextIndec_eq_largestComp hμ).symm
  have hZeq : Z = insert β X := by
    rw [hZ_union, hX_eq, hfβ_eq, hnext_prev]
    ext y; simp [or_comm]
  rwa [← hZeq]

theorem nextIndec_lt_core (cs : CoreStructure hQ core) {α : O} (hα : α < core) :
    nextIndec α < core := by
  rcases (cs.mem_core_iff α).mp hα with ⟨X, hX, hαX⟩
  have hle : nextIndec α ≤ nextIndec (X.max' hX.1.1) :=
    nextIndec_mono (Finset.le_max' X α hαX)
  have hlt : nextIndec (X.max' hX.1.1) < core :=
    cs.isominimal_subset_core (cs.isominimal_insert_nextIndec hX) _ (Finset.mem_insert_self _ _)
  exact lt_of_le_of_lt hle hlt

end CoreStructure

/-! ## Section 3: Relativized Isominimality (Carlson & Wilken 2012, §3 pp. 180–183) -/

/-- Definition 3.1: `Y ⊆ [α^p, ∞)` is `α`-closed iff `α^p ∪ Y` is closed. -/
def IsAlphaClosed (α : O) (Y : Finset O) : Prop :=
  (∀ y ∈ Y, nextIndec α ≤ y) ∧ ∀ y ∈ Y, ∀ c ∈ acl y, nextIndec α ≤ c → c ∈ Y

/-- Canonical base `acl(Y) ∩ α^p` (with `0` included so it is always nonempty). -/
noncomputable def alphaBase (α : O) (Y : Finset O) : Finset O :=
  insert 0 ((aclSet Y).filter (· < nextIndec α))

theorem alphaBase_lt (α : O) (Y : Finset O) :
    ∀ x ∈ alphaBase α Y, x < nextIndec α := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact indec_pos (nextIndec_isLeast α).1.1
  · exact (Finset.mem_filter.mp hx').2

theorem alphaBase_closed (α : O) (Y : Finset O) : IsClosed (alphaBase α Y) := by
  refine ⟨⟨0, Finset.mem_insert_self 0 _⟩, fun x hx c hc => ?_⟩
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · rw [acl_zero] at hc
    rw [Finset.mem_singleton.mp hc]
    exact Finset.mem_insert_self 0 _
  · rcases Finset.mem_filter.mp hx' with ⟨hxacl, hxlt⟩
    rcases Finset.mem_biUnion.mp hxacl with ⟨y, hyY, hxy⟩
    have hc_le : c ≤ x := le_of_mem_acl hc
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨y, hyY, acl_subset_acl_of_mem hxy hc⟩, lt_of_le_of_lt hc_le hxlt⟩)

theorem alphaBase_subset_of_closed {α : O} {X Y : Finset O}
    (hY_ge : ∀ y ∈ Y, nextIndec α ≤ y) (hXY : IsClosed (X ∪ Y)) :
    alphaBase α Y ⊆ X := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · have h0 := zero_mem_of_isClosed hXY
    rcases Finset.mem_union.mp h0 with h0X | h0Y
    · exact h0X
    · exact absurd (hY_ge 0 h0Y) (not_le_of_gt (indec_pos (nextIndec_isLeast α).1.1))
  · rcases Finset.mem_filter.mp hx' with ⟨hxacl, hxlt⟩
    rcases Finset.mem_biUnion.mp hxacl with ⟨y, hyY, hxy⟩
    have hxXY : x ∈ X ∪ Y := hXY.2 y (Finset.mem_union_right X hyY) hxy
    rcases Finset.mem_union.mp hxXY with hxX | hxY
    · exact hxX
    · exact absurd (hY_ge x hxY) (not_le_of_gt hxlt)

/-- Lemma 3.2(1): Equivalent characterizations of `α`-closed sets. -/
theorem isAlphaClosed_iff_exists_closed {α : O} {Y : Finset O} :
    IsAlphaClosed α Y ↔
      (∀ y ∈ Y, nextIndec α ≤ y) ∧
      ∃ X : Finset O, (∀ x ∈ X, x < nextIndec α) ∧ IsClosed (X ∪ Y) := by
  constructor
  · rintro ⟨hge, hcl⟩
    refine ⟨hge, alphaBase α Y, alphaBase_lt α Y, ?_⟩
    refine ⟨⟨0, Finset.mem_union_left Y (Finset.mem_insert_self 0 _)⟩, fun z hz c hc => ?_⟩
    rcases Finset.mem_union.mp hz with hzX | hzY
    · exact Finset.mem_union_left Y ((alphaBase_closed α Y).2 z hzX hc)
    · by_cases hlt : c < nextIndec α
      · exact Finset.mem_union_left Y (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨z, hzY, hc⟩, hlt⟩))
      · exact Finset.mem_union_right _ (hcl z hzY c hc (le_of_not_gt hlt))
  · rintro ⟨hge, X, hXlt, hXY⟩
    refine ⟨hge, fun y hy c hc hcge => ?_⟩
    have hcXY : c ∈ X ∪ Y := hXY.2 y (Finset.mem_union_right X hy) hc
    rcases Finset.mem_union.mp hcXY with hcX | hcY
    · exact absurd (hXlt c hcX) (not_lt_of_ge hcge)
    · exact hcY

/-- Lemma 3.2(1)(c): `Y` is `α`-closed iff `Y ⊆ [α^p, ∞)` and `alphaBase α Y ∪ Y` is closed. -/
theorem isAlphaClosed_iff_alphaBase_union_closed {α : O} {Y : Finset O} :
    IsAlphaClosed α Y ↔
      (∀ y ∈ Y, nextIndec α ≤ y) ∧ IsClosed (alphaBase α Y ∪ Y) := by
  constructor
  · rintro ⟨hge, hcl⟩
    refine ⟨hge, ⟨0, Finset.mem_union_left Y (Finset.mem_insert_self 0 _)⟩, fun z hz c hc => ?_⟩
    rcases Finset.mem_union.mp hz with hzX | hzY
    · exact Finset.mem_union_left Y ((alphaBase_closed α Y).2 z hzX hc)
    · by_cases hlt : c < nextIndec α
      · exact Finset.mem_union_left Y (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨z, hzY, hc⟩, hlt⟩))
      · exact Finset.mem_union_right _ (hcl z hzY c hc (le_of_not_gt hlt))
  · rintro ⟨hge, hcl⟩
    exact isAlphaClosed_iff_exists_closed.mpr ⟨hge, alphaBase α Y, alphaBase_lt α Y, hcl⟩

/-- Lemma 3.2(2): `α`-closed sets are closed under finite unions. -/
theorem isAlphaClosed_union {α : O} {Y₁ Y₂ : Finset O}
    (h1 : IsAlphaClosed α Y₁) (h2 : IsAlphaClosed α Y₂) :
    IsAlphaClosed α (Y₁ ∪ Y₂) := by
  refine ⟨fun y hy => ?_, fun y hy c hc hge => ?_⟩
  · rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact h1.1 y hy1
    · exact h2.1 y hy2
  · rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact Finset.mem_union_left Y₂ (h1.2 y hy1 c hc hge)
    · exact Finset.mem_union_right Y₁ (h2.2 y hy2 c hc hge)

/-- Lemma 3.2(3): The least element of a nonempty `α`-closed set is indecomposable. -/
theorem indec_min_of_isAlphaClosed {α : O} {Y : Finset O}
    (hY : IsAlphaClosed α Y) (hne : Y.Nonempty) : Indec (Y.min' hne) := by
  let β := Y.min' hne
  have hβY : β ∈ Y := Finset.min'_mem Y hne
  have hβge : nextIndec α ≤ β := hY.1 β hβY
  have hβne : β ≠ 0 := ne_of_gt (lt_of_lt_of_le (indec_pos (nextIndec_isLeast α).1.1) hβge)
  have hlc_mem : largestComp β ∈ acl β :=
    mem_acl_of_mem_anf (by rw [anf_of_ne_zero hβne]; simp)
  have hlc_ge : nextIndec α ≤ largestComp β := by
    by_contra hlt
    have hlt' : largestComp β < nextIndec α := lt_of_not_ge hlt
    have hβ_lt : β < nextIndec α := by
      have hind := (nextIndec_isLeast α).1.1
      have hsum : (anf β).sum = β := anf_sum β
      rw [← hsum]
      have hall : ∀ c ∈ anf β, c < nextIndec α := by
        intro c hc
        have hpw := anf_pairwise β
        rw [anf_of_ne_zero hβne] at hc hpw
        rcases List.mem_cons.mp hc with rfl | hct
        · exact hlt'
        · exact lt_of_le_of_lt ((List.pairwise_cons.mp hpw).1 c hct) hlt'
      suffices ∀ l : List O, (∀ c ∈ l, c < nextIndec α) → l.sum < nextIndec α from
        this (anf β) hall
      intro l
      induction l with
      | nil => intro _; exact indec_pos hind
      | cons a t ih =>
        intro ht
        rw [List.sum_cons]
        exact indec_add_lt hind (ht a (by simp)) (ih (fun c hc => ht c (by simp [hc])))
    exact not_lt_of_ge hβge hβ_lt
  have hlcY : largestComp β ∈ Y := hY.2 β hβY (largestComp β) hlc_mem hlc_ge
  have hle1 : β ≤ largestComp β := Finset.min'_le Y _ hlcY
  have hle2 : largestComp β ≤ β := largestComp_le β
  change Indec β
  rw [le_antisymm hle1 hle2]
  exact indec_largestComp hβne

/-- Lemma 3.2(4): If `α ≠ 0`, `α`-closedness depends only on `largestComp α`. -/
theorem isAlphaClosed_iff_largestComp {α : O} (hα : α ≠ 0) {Y : Finset O} :
    IsAlphaClosed α Y ↔ IsAlphaClosed (largestComp α) Y := by
  simp only [IsAlphaClosed, nextIndec_eq_largestComp hα]

/-- Definition 3.3: The relativized relation `[X : Y]` on `X ∪ Y`, trivializing `≤₁` outside `Y`. -/
def relRel (Q : Rows) (Y : Finset O) (a b : O) : Prop :=
  Q 1 a b ∧ (a = b ∨ a ∈ Y)

/-- `[X : Y]` as a `Pattern` whenever `X ∪ Y` is closed. -/
noncomputable def relPattern {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {X Y : Finset O} (hXY : IsClosed (X ∪ Y)) : Pattern where
  univ := X ∪ Y
  rel := relRel Q Y
  closed := hXY
  refl := fun a _ => ⟨row_reflexive hQ one_pos (by decide) a, Or.inl rfl⟩
  trans := fun a _ b _ c _ ⟨h1, hc1⟩ ⟨h2, hc2⟩ =>
    ⟨rowOne_transitive hQ (by decide) h1 h2, by
      rcases hc1 with rfl | haY
      · exact hc2
      · exact Or.inr haY⟩
  le := fun _ _ _ _ ⟨h, _⟩ => presented_row_le hQ (by decide) h
  between := fun a _ b _ c _ h1 h2 ⟨h3, hc3⟩ =>
    ⟨rowOne_between hQ (by decide) h1 h2 h3, by
      rcases hc3 with rfl | haY
      · exact Or.inl (le_antisymm h1 h2)
      · exact Or.inr haY⟩
  indec_of_lt := fun _ _ _ _ hlt ⟨h, _⟩ => (limit_indec_of_strict_rowOne hQ h hlt).1

/-- Any strictly monotone bijection `X ∪ Y₁ → X ∪ Y₂` with `X < Y₁` and `X < Y₂` fixes `X`
    pointwise and maps `Y₁` onto `Y₂`. -/
theorem strictMonoOn_fixes_left_of_union {X Y₁ Y₂ : Finset O} {h : O → O}
    (h1 : ∀ x ∈ X, ∀ y ∈ Y₁, x < y)
    (h2 : ∀ x ∈ X, ∀ y ∈ Y₂, x < y)
    (hmono : StrictMonoOn h ((X ∪ Y₁ : Finset O) : Set O))
    (himg : (X ∪ Y₁).image h = X ∪ Y₂) :
    (∀ x ∈ X, h x = x) ∧ Y₁.image h = Y₂ := by
  have hX_img : X.image h = X := by
    have hcard_eq : (X.image h).card = X.card :=
      Finset.card_image_of_injOn (hmono.mono (by simp)).injOn
    have hX_sub : X.image h ⊆ X := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hxX, rfl⟩
      have hmem : h x ∈ X ∪ Y₂ := himg ▸ Finset.mem_image_of_mem h (Finset.mem_union_left Y₁ hxX)
      rcases Finset.mem_union.mp hmem with hX' | hY₂'
      · exact hX'
      · exfalso
        -- If `h x ∈ Y₂`, then every `a ∈ X` has `a < h x`, so `X` lies strictly below `h x`,
        -- forcing `(X ∪ Y₁).filter (· < x)` to have cardinality ≥ `X.card`, impossible since it's `< X.card`.
        have hlt_sub : X ⊆ ((X ∪ Y₁).filter (· < x)).image h := by
          intro a haX
          have ha_mem : a ∈ (X ∪ Y₁).image h := himg.symm ▸ Finset.mem_union_left Y₂ haX
          rcases Finset.mem_image.mp ha_mem with ⟨u, hu, rfl⟩
          refine Finset.mem_image_of_mem h (Finset.mem_filter.mpr ⟨hu, ?_⟩)
          by_contra hge
          rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hxu
          · exact lt_irrefl _ (h2 _ haX _ hY₂')
          · have := hmono (Finset.mem_union_left Y₁ hxX) hu hxu
            exact not_lt_of_ge (le_of_lt this) (h2 _ haX _ hY₂')
        have hfilt_sub : (X ∪ Y₁).filter (· < x) ⊆ X.erase x := by
          intro u hu
          rcases Finset.mem_filter.mp hu with ⟨huXY, hux⟩
          refine Finset.mem_erase.mpr ⟨ne_of_lt hux, ?_⟩
          rcases Finset.mem_union.mp huXY with huX | huY₁
          · exact huX
          · exact absurd (h1 x hxX u huY₁) (not_lt_of_gt hux)
        have hc1 : X.card ≤ ((X ∪ Y₁).filter (· < x)).card :=
          (Finset.card_le_card hlt_sub).trans Finset.card_image_le
        have hc2 : ((X ∪ Y₁).filter (· < x)).card ≤ (X.erase x).card :=
          Finset.card_le_card hfilt_sub
        have hc3 : (X.erase x).card < X.card := Finset.card_erase_lt_of_mem hxX
        omega
    exact Finset.eq_of_subset_of_card_le hX_sub (by rw [hcard_eq])
  have hfix : ∀ x ∈ X, h x = x :=
    strictMonoOn_eq_of_image_eq (hmono.mono (by simp)) (fun _ _ _ _ h => h) hX_img (by simp)
  refine ⟨hfix, ?_⟩
  ext z
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hmem : h y ∈ X ∪ Y₂ := himg ▸ Finset.mem_image_of_mem h (Finset.mem_union_right X hy)
    rcases Finset.mem_union.mp hmem with hX' | hY₂'
    · exfalso
      have heq : h y = h (h y) := (hfix (h y) hX').symm
      have hy_eq : y = h y := hmono.injOn (Finset.mem_union_right X hy)
        (Finset.mem_union_left Y₁ hX') heq
      rw [← hy_eq] at hX'
      exact lt_irrefl y (h1 y hX' y hy)
    · exact hY₂'
  · intro hzY₂
    have hmem : z ∈ (X ∪ Y₁).image h := himg.symm ▸ Finset.mem_union_right X hzY₂
    rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
    rcases Finset.mem_union.mp hu with huX | huY₁
    · rw [hfix u huX] at hzY₂
      exact absurd (h2 u huX u hzY₂) (lt_irrefl u)
    · exact ⟨u, huY₁, rfl⟩

/-- Lemma 3.4(1–2): `α`-isomorphism and `α`-covering are independent of the choice of `X ⊆ α^p`
    (equivalently, they reduce to `alphaBase α Y₁ = alphaBase α Y₂` and `[X₁ : Y₁] → [X₂ : Y₂]`). -/
theorem alphaBase_eq_of_closedArithEmb {α : O} {X Y₁ Y₂ : Finset O} {h : O → O}
    (hX_lt : ∀ x ∈ X, x < nextIndec α)
    (hY₁_ge : ∀ y ∈ Y₁, nextIndec α ≤ y)
    (hY₂_ge : ∀ y ∈ Y₂, nextIndec α ≤ y)
    (hXY₁ : IsClosed (X ∪ Y₁))
    (hh : IsClosedArithEmb (X ∪ Y₁) h)
    (himg : (X ∪ Y₁).image h = X ∪ Y₂) :
    alphaBase α Y₁ = alphaBase α Y₂ := by
  have h1 : ∀ x ∈ X, ∀ y ∈ Y₁, x < y := fun x hx y hy => lt_of_lt_of_le (hX_lt x hx) (hY₁_ge y hy)
  have h2 : ∀ x ∈ X, ∀ y ∈ Y₂, x < y := fun x hx y hy => lt_of_lt_of_le (hX_lt x hx) (hY₂_ge y hy)
  rcases strictMonoOn_fixes_left_of_union h1 h2 hh.strictMono himg with ⟨hfix, hYimg⟩
  -- For every `y ∈ Y₁`, `acl (h y) ∩ [0, α^p) = acl y ∩ [0, α^p)`.
  have hacl_eq : ∀ y ∈ Y₁, (acl (h y)).filter (· < nextIndec α) = (acl y).filter (· < nextIndec α) := by
    intro y hy
    have hmap := hh.anf_map hXY₁ (Finset.mem_union_right X hy)
    ext c
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hc, hclt⟩
      refine ⟨?_, hclt⟩
      -- `c ∈ acl (h y)` and `h y ∈ (X ∪ Y₁).image h`, so `c = h d` for `d ∈ acl y`
      have hc_img : c ∈ (X ∪ Y₁).image h :=
        hh.closed_image.2 (h y) (Finset.mem_image_of_mem h (Finset.mem_union_right X hy)) hc
      have hcX : c ∈ X := by
        rw [himg] at hc_img
        rcases Finset.mem_union.mp hc_img with hcX | hcY₂
        · exact hcX
        · exact absurd (hY₂_ge c hcY₂) (not_le_of_gt hclt)
      -- Use `anf (h y) = (anf y).map h`:
      have hsub : ∀ z ∈ acl (h y), ∃ d ∈ acl y, h d = z := by
        intro z hz
        simp only [acl, Finset.mem_insert, Finset.mem_union, List.mem_toFinset] at hz
        rcases hz with rfl | hzanf | hzps
        · exact ⟨0, zero_mem_acl y, hh.map_zero⟩
        · rw [hmap, List.mem_map] at hzanf
          rcases hzanf with ⟨d, hd, rfl⟩
          exact ⟨d, mem_acl_of_mem_anf hd, rfl⟩
        · rw [hmap] at hzps
          rcases partialSums_mem_anf_prefix hzps with ⟨p, hpne, hpre, rfl⟩
          rcases List.prefix_map_iff.mp hpre with ⟨q, hqpre, rfl⟩
          have hqne : q ≠ [] := by intro hq0; subst hq0; exact hpne rfl
          have hqsum_mem : q.sum ∈ acl y := by
            simp only [acl, Finset.mem_insert, Finset.mem_union, List.mem_toFinset]
            exact Or.inr (Or.inr (mem_partialSums_of_prefix hqne hqpre))
          have hqsum_eq : h q.sum = (q.map h).sum := by
            rw [hh.eq_extendArith hXY₁ (hXY₁.2 y (Finset.mem_union_right X hy) hqsum_mem)]
            have hanf_q : anf q.sum = q :=
              anf_eq_of_spec (fun a ha => anf_indec y a (hqpre.subset ha))
                ((anf_pairwise y).sublist hqpre.sublist)
            simp [extendArith, hanf_q]
          exact ⟨q.sum, hqsum_mem, hqsum_eq⟩
      rcases hsub c hc with ⟨d, hd, hdc⟩
      have hd_mem : d ∈ X ∪ Y₁ := hXY₁.2 y (Finset.mem_union_right X hy) hd
      have heq : h d = h c := hdc.trans (hfix c hcX).symm
      have hdc_eq : d = c := hh.strictMono.injOn hd_mem (Finset.mem_union_left Y₁ hcX) heq
      rwa [← hdc_eq]
    · rintro ⟨hc, hclt⟩
      refine ⟨?_, hclt⟩
      have hcX : c ∈ X := by
        have hcXY := hXY₁.2 y (Finset.mem_union_right X hy) hc
        rcases Finset.mem_union.mp hcXY with hcX | hcY₁
        · exact hcX
        · exact absurd (hY₁_ge c hcY₁) (not_le_of_gt hclt)
      rw [← hfix c hcX]
      -- `c ∈ acl y` implies `h c ∈ acl (h y)`
      simp only [acl, Finset.mem_insert, Finset.mem_union, List.mem_toFinset] at hc ⊢
      rcases hc with rfl | hcanf | hcps
      · left; exact hh.map_zero
      · right; left; rw [hmap]; exact List.mem_map_of_mem hcanf
      · right; right; rw [hmap]
        rcases partialSums_mem_anf_prefix hcps with ⟨q, hqne, hqpre, rfl⟩
        have hqsum_mem : q.sum ∈ acl y := by
          simp only [acl, Finset.mem_insert, Finset.mem_union, List.mem_toFinset]
          exact Or.inr (Or.inr (mem_partialSums_of_prefix hqne hqpre))
        have hqsum_eq : h q.sum = (q.map h).sum := by
          rw [hh.eq_extendArith hXY₁ (hXY₁.2 y (Finset.mem_union_right X hy) hqsum_mem)]
          have hanf_q : anf q.sum = q := anf_eq_of_spec
            (fun a ha => anf_indec y a (hqpre.subset ha))
            ((anf_pairwise y).sublist hqpre.sublist)
          simp [extendArith, hanf_q]
        rw [hqsum_eq]
        exact mem_partialSums_of_prefix (by simp [hqne]) (hqpre.map h)
  ext x
  simp only [alphaBase, Finset.mem_insert, Finset.mem_filter, aclSet, Finset.mem_biUnion]
  constructor
  · rintro (rfl | ⟨⟨y, hy, hxy⟩, hxlt⟩)
    · exact Or.inl rfl
    · right
      have hxy' : x ∈ (acl (h y)).filter (· < nextIndec α) := by
        rw [hacl_eq y hy]; exact Finset.mem_filter.mpr ⟨hxy, hxlt⟩
      exact ⟨⟨h y, hYimg ▸ Finset.mem_image_of_mem h hy, (Finset.mem_filter.mp hxy').1⟩, hxlt⟩
  · rintro (rfl | ⟨⟨z, hz, hxz⟩, hxlt⟩)
    · exact Or.inl rfl
    · right
      rw [← hYimg] at hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have hxy' : x ∈ (acl y).filter (· < nextIndec α) := by
        rw [← hacl_eq y hy]; exact Finset.mem_filter.mpr ⟨hxz, hxlt⟩
      exact ⟨⟨y, hy, (Finset.mem_filter.mp hxy').1⟩, hxlt⟩

/-- Extending a closed arithmetic embedding from `[X₁ : Y₁] → [X₁ : Y₂]` to `[X : Y₁] → [X : Y₂]`
    when `X₁ ⊆ X ⊆ [0, α^p)`. -/
theorem extend_covering_base {Q : Rows} (hQ : presents (· ≤ 1) true Q) {α : O}
    {X Y₁ Y₂ : Finset O} {h : O → O}
    (hX_lt : ∀ x ∈ X, x < nextIndec α)
    (hY₁ : IsAlphaClosed α Y₁) (hY₂ : IsAlphaClosed α Y₂)
    (hXY₁ : IsClosed (X ∪ Y₁))
    (hbase : alphaBase α Y₁ = alphaBase α Y₂)
    (hh : IsCoveringOn (relRel Q Y₁) (relRel Q Y₂) (alphaBase α Y₁ ∪ Y₁) h)
    (himg : (alphaBase α Y₁ ∪ Y₁).image h = alphaBase α Y₂ ∪ Y₂) :
    ∃ h' : O → O, IsCoveringOn (relRel Q Y₁) (relRel Q Y₂) (X ∪ Y₁) h' ∧
      (X ∪ Y₁).image h' = X ∪ Y₂ ∧
      (∀ x ∈ X, h' x = x) ∧ (∀ y ∈ Y₁, h' y = h y) := by
  have h1 : ∀ x ∈ alphaBase α Y₁, ∀ y ∈ Y₁, x < y :=
    fun x hx y hy => lt_of_lt_of_le (alphaBase_lt α Y₁ x hx) (hY₁.1 y hy)
  have h2 : ∀ x ∈ alphaBase α Y₁, ∀ y ∈ Y₂, x < y :=
    fun x hx y hy => lt_of_lt_of_le (alphaBase_lt α Y₁ x hx) (hY₂.1 y hy)
  rcases strictMonoOn_fixes_left_of_union h1 h2 hh.1.strictMono (hbase ▸ himg) with ⟨hfix_base, hYimg⟩
  let g : O → O := fun c => if c < nextIndec α then c else h c
  have hg_mono : StrictMonoOn g (indecs (X ∪ Y₁) : Set O) := by
    intro a ha b hb hab
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    by_cases halt : a < nextIndec α <;> by_cases hblt : b < nextIndec α
    · simp only [g, if_pos halt, if_pos hblt]; exact hab
    · simp only [g, if_pos halt, if_neg hblt]
      have hbY₁ : b ∈ Y₁ := (Finset.mem_union.mp hb'.1).resolve_left (fun hbX => hblt (hX_lt b hbX))
      have hhbY₂ : h b ∈ Y₂ := hYimg ▸ Finset.mem_image_of_mem h hbY₁
      exact lt_of_lt_of_le halt (hY₂.1 (h b) hhbY₂)
    · exact absurd hab (not_lt_of_gt (lt_of_lt_of_le hblt (le_of_not_gt halt)))
    · simp only [g, if_neg halt, if_neg hblt]
      have haY₁ : a ∈ Y₁ := (Finset.mem_union.mp ha'.1).resolve_left (fun haX => halt (hX_lt a haX))
      have hbY₁ : b ∈ Y₁ := (Finset.mem_union.mp hb'.1).resolve_left (fun hbX => hblt (hX_lt b hbX))
      exact hh.1.strictMono (Finset.mem_union_right _ haY₁) (Finset.mem_union_right _ hbY₁) hab
  have hg_ind : ∀ c ∈ indecs (X ∪ Y₁), Indec (g c) := by
    intro c hc
    have hc' := Finset.mem_filter.mp hc
    by_cases hclt : c < nextIndec α
    · simp only [g, if_pos hclt]; exact hc'.2
    · simp only [g, if_neg hclt]
      have hcY₁ : c ∈ Y₁ := (Finset.mem_union.mp hc'.1).resolve_left (fun hcX => hclt (hX_lt c hcX))
      exact (hh.1.map_indec c (Finset.mem_union_right _ hcY₁)).mp hc'.2
  let h' : O → O := extendArith g
  have hh'_emb : IsClosedArithEmb (X ∪ Y₁) h' := extendArith_isClosedArithEmb hXY₁ hg_mono hg_ind
  have hh'_X : ∀ x ∈ X, h' x = x := by
    intro x hx
    have hmap : (anf x).map g = anf x := by
      calc (anf x).map g = (anf x).map (_root_.id : O → O) :=
            List.map_congr_left fun c hc => by
              have hclt : c < nextIndec α := lt_of_le_of_lt (le_of_mem_acl (mem_acl_of_mem_anf hc)) (hX_lt x hx)
              simp [g, if_pos hclt]
        _ = anf x := List.map_id _
    simp [h', extendArith, hmap, anf_sum]
  have hh'_Y : ∀ y ∈ Y₁, h' y = h y := by
    intro y hy
    have hcl_base := (isAlphaClosed_iff_alphaBase_union_closed.mp hY₁).2
    rw [hh.1.eq_extendArith hcl_base (Finset.mem_union_right _ hy)]
    simp only [h', extendArith]
    congr 1
    apply List.map_congr_left
    intro c hc
    by_cases hclt : c < nextIndec α
    · simp only [g, if_pos hclt]
      have hcbase : c ∈ alphaBase α Y₁ :=
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨y, hy, mem_acl_of_mem_anf hc⟩, hclt⟩)
      exact (hfix_base c hcbase).symm
    · simp only [g, if_neg hclt]
  have hh'_img : (X ∪ Y₁).image h' = X ∪ Y₂ := by
    ext z
    simp only [Finset.mem_image, Finset.mem_union]
    constructor
    · rintro ⟨a, haX | haY₁, rfl⟩
      · left; rwa [hh'_X a haX]
      · right; rw [hh'_Y a haY₁, ← hYimg]; exact Finset.mem_image_of_mem h haY₁
    · rintro (hzX | hzY₂)
      · exact ⟨z, Or.inl hzX, hh'_X z hzX⟩
      · rw [← hYimg] at hzY₂
        rcases Finset.mem_image.mp hzY₂ with ⟨y, hy, rfl⟩
        exact ⟨y, Or.inr hy, hh'_Y y hy⟩
  refine ⟨h', ⟨hh'_emb, ?_⟩, hh'_img, hh'_X, hh'_Y⟩
  intro a ha b hb ⟨hq, hcond⟩
  rcases hcond with rfl | haY₁
  · exact ⟨row_reflexive hQ one_pos (by decide) _, Or.inl rfl⟩
  · have hbY₁ : b ∈ Y₁ := by
      rcases Finset.mem_union.mp hb with hbX | hbY₁
      · exfalso
        have hle := presented_row_le hQ (by decide) hq
        exact not_lt_of_ge (hY₁.1 a haY₁) (lt_of_le_of_lt hle (hX_lt b hbX))
      · exact hbY₁
    rw [hh'_Y a haY₁, hh'_Y b hbY₁]
    exact hh.2 a (Finset.mem_union_right _ haY₁) b (Finset.mem_union_right _ hbY₁) ⟨hq, Or.inr haY₁⟩

/-- Lemma 3.4(2): `[X : Y₂]` is a covering of `[X : Y₁]` iff `alphaBase α Y₁ = alphaBase α Y₂`
    and `[alphaBase α Y₂ : Y₂]` is a covering of `[alphaBase α Y₁ : Y₁]`. -/
theorem lemma_3_4_covers {Q : Rows} (hQ : presents (· ≤ 1) true Q) {α : O}
    {X Y₁ Y₂ : Finset O}
    (hX_lt : ∀ x ∈ X, x < nextIndec α)
    (hY₁ : IsAlphaClosed α Y₁) (hY₂ : IsAlphaClosed α Y₂)
    (hXY₁ : IsClosed (X ∪ Y₁)) (_hXY₂ : IsClosed (X ∪ Y₂)) :
    Covers (relRel Q Y₁) (relRel Q Y₂) (X ∪ Y₁) (X ∪ Y₂) ↔
      alphaBase α Y₁ = alphaBase α Y₂ ∧
      Covers (relRel Q Y₁) (relRel Q Y₂) (alphaBase α Y₁ ∪ Y₁) (alphaBase α Y₂ ∪ Y₂) := by
  constructor
  · rintro ⟨h, hh, himg⟩
    have hbase := alphaBase_eq_of_closedArithEmb hX_lt hY₁.1 hY₂.1 hXY₁ hh.1 himg
    have h1 : ∀ x ∈ X, ∀ y ∈ Y₁, x < y := fun x hx y hy => lt_of_lt_of_le (hX_lt x hx) (hY₁.1 y hy)
    have h2 : ∀ x ∈ X, ∀ y ∈ Y₂, x < y := fun x hx y hy => lt_of_lt_of_le (hX_lt x hx) (hY₂.1 y hy)
    rcases strictMonoOn_fixes_left_of_union h1 h2 hh.1.strictMono himg with ⟨hfix, hYimg⟩
    have hsub : alphaBase α Y₁ ∪ Y₁ ⊆ X ∪ Y₁ :=
      Finset.union_subset_union_left (alphaBase_subset_of_closed hY₁.1 hXY₁)
    have hcl1 := (isAlphaClosed_iff_alphaBase_union_closed.mp hY₁).2
    refine ⟨hbase, h, hh.mono hsub hcl1, ?_⟩
    rw [Finset.image_union, hYimg, ← hbase]
    congr 1
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [hfix a (alphaBase_subset_of_closed hY₁.1 hXY₁ ha)]
    · intro hx
      exact ⟨x, hx, hfix x (alphaBase_subset_of_closed hY₁.1 hXY₁ hx)⟩
  · rintro ⟨hbase, h, hh, himg⟩
    rcases extend_covering_base hQ hX_lt hY₁ hY₂ hXY₁ hbase hh himg with ⟨h', hh', himg', _, _⟩
    exact ⟨h', hh', himg'⟩

/-- Lemma 3.4(1): `[X : Y₁]` is isomorphic to `[X : Y₂]` iff `alphaBase α Y₁ = alphaBase α Y₂`
    and `[alphaBase α Y₁ : Y₁]` is isomorphic to `[alphaBase α Y₂ : Y₂]`. -/
theorem lemma_3_4_iso {Q : Rows} (hQ : presents (· ≤ 1) true Q) {α : O}
    {X Y₁ Y₂ : Finset O}
    (hX_lt : ∀ x ∈ X, x < nextIndec α)
    (hY₁ : IsAlphaClosed α Y₁) (hY₂ : IsAlphaClosed α Y₂)
    (hXY₁ : IsClosed (X ∪ Y₁)) (_hXY₂ : IsClosed (X ∪ Y₂)) :
    Iso (relRel Q Y₁) (relRel Q Y₂) (X ∪ Y₁) (X ∪ Y₂) ↔
      alphaBase α Y₁ = alphaBase α Y₂ ∧
      Iso (relRel Q Y₁) (relRel Q Y₂) (alphaBase α Y₁ ∪ Y₁) (alphaBase α Y₂ ∪ Y₂) := by
  constructor
  · rintro ⟨h, hh, himg⟩
    have hbase := alphaBase_eq_of_closedArithEmb hX_lt hY₁.1 hY₂.1 hXY₁ hh.1 himg
    have h1 : ∀ x ∈ X, ∀ y ∈ Y₁, x < y := fun x hx y hy => lt_of_lt_of_le (hX_lt x hx) (hY₁.1 y hy)
    have h2 : ∀ x ∈ X, ∀ y ∈ Y₂, x < y := fun x hx y hy => lt_of_lt_of_le (hX_lt x hx) (hY₂.1 y hy)
    rcases strictMonoOn_fixes_left_of_union h1 h2 hh.1.strictMono himg with ⟨hfix, hYimg⟩
    have hsub : alphaBase α Y₁ ∪ Y₁ ⊆ X ∪ Y₁ :=
      Finset.union_subset_union_left (alphaBase_subset_of_closed hY₁.1 hXY₁)
    have hcl1 := (isAlphaClosed_iff_alphaBase_union_closed.mp hY₁).2
    refine ⟨hbase, h, hh.mono hsub hcl1, ?_⟩
    rw [Finset.image_union, hYimg, ← hbase]
    congr 1
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [hfix a (alphaBase_subset_of_closed hY₁.1 hXY₁ ha)]
    · intro hx
      exact ⟨x, hx, hfix x (alphaBase_subset_of_closed hY₁.1 hXY₁ hx)⟩
  · rintro ⟨hbase, h, hh, himg⟩
    rcases extend_covering_base hQ hX_lt hY₁ hY₂ hXY₁ hbase hh.toCovering himg with
      ⟨h', hh', himg', hh'_X, hh'_Y⟩
    refine ⟨h', ⟨hh'.1, fun a ha b hb => ⟨hh'.2 a ha b hb, ?_⟩⟩, himg'⟩
    intro ⟨hq, hcond⟩
    rcases hcond with heq | hhaY₂
    · have hab : a = b := hh'.1.strictMono.injOn ha hb heq
      subst hab
      exact ⟨row_reflexive hQ one_pos (by decide) _, Or.inl rfl⟩
    · have haY₁ : a ∈ Y₁ := by
        rcases Finset.mem_union.mp ha with haX | haY₁
        · exfalso
          rw [hh'_X a haX] at hhaY₂
          exact not_lt_of_ge (hY₂.1 a hhaY₂) (hX_lt a haX)
        · exact haY₁
      have hbY₁ : b ∈ Y₁ := by
        rcases Finset.mem_union.mp hb with hbX | hbY₁
        · exfalso
          rw [hh'_X b hbX] at hq
          have hle := presented_row_le hQ (by decide) hq
          exact not_lt_of_ge (hY₂.1 _ hhaY₂) (lt_of_le_of_lt hle (hX_lt b hbX))
        · exact hbY₁
      rw [hh'_Y a haY₁] at hq hhaY₂
      rw [hh'_Y b hbY₁] at hq
      exact (hh.2 a (Finset.mem_union_right _ haY₁) b (Finset.mem_union_right _ hbY₁)).mpr
        ⟨hq, Or.inr hhaY₂⟩

/-- Definition 3.5: `Y₁` is `α`-isomorphic to `Y₂`. -/
def AlphaIso (Q : Rows) (α : O) (Y₁ Y₂ : Finset O) : Prop :=
  IsAlphaClosed α Y₁ ∧ IsAlphaClosed α Y₂ ∧
    alphaBase α Y₁ = alphaBase α Y₂ ∧
    Iso (relRel Q Y₁) (relRel Q Y₂) (alphaBase α Y₁ ∪ Y₁) (alphaBase α Y₂ ∪ Y₂)

/-- Definition 3.5: `Y₂` is an `α`-covering of `Y₁`. -/
def AlphaCovers (Q : Rows) (α : O) (Y₁ Y₂ : Finset O) : Prop :=
  IsAlphaClosed α Y₁ ∧ IsAlphaClosed α Y₂ ∧
    alphaBase α Y₁ = alphaBase α Y₂ ∧
    Covers (relRel Q Y₁) (relRel Q Y₂) (alphaBase α Y₁ ∪ Y₁) (alphaBase α Y₂ ∪ Y₂)

/-- Definition 3.6: `Y` is `α`-isominimal iff it is `α`-closed and `≤_pw`-minimal among its
    `α`-coverings. -/
def AlphaIsominimal (Q : Rows) (α : O) (Y : Finset O) : Prop :=
  IsAlphaClosed α Y ∧ ∀ Z : Finset O, AlphaCovers Q α Y Z → pwLe Z Y → Z = Y

theorem AlphaIso.toAlphaCovers {Q : Rows} {α : O} {Y₁ Y₂ : Finset O}
    (h : AlphaIso Q α Y₁ Y₂) : AlphaCovers Q α Y₁ Y₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.toCovers⟩

theorem AlphaCovers.refl {Q : Rows} {α : O} {Y : Finset O} (hY : IsAlphaClosed α Y) :
    AlphaCovers Q α Y Y :=
  ⟨hY, hY, rfl, (Iso.refl (isAlphaClosed_iff_alphaBase_union_closed.mp hY).2).toCovers⟩

theorem AlphaCovers.trans {Q : Rows} {α : O} {Y₁ Y₂ Y₃ : Finset O}
    (h1 : AlphaCovers Q α Y₁ Y₂) (h2 : AlphaCovers Q α Y₂ Y₃) : AlphaCovers Q α Y₁ Y₃ := by
  rcases h1 with ⟨hY₁, _, hbase1, f, hf, himg1⟩
  rcases h2 with ⟨_, hY₃, hbase2, g, hg, himg2⟩
  refine ⟨hY₁, hY₃, hbase1.trans hbase2, g ∘ f, hf.comp (himg1 ▸ hg), ?_⟩
  rw [← himg2, ← himg1]
  ext x; simp [Finset.mem_image]

/-- Lemma 3.7(1): `Y₂` is a `0`-covering of `Y₁` iff `{0} ∪ Y₂` is a covering of `{0} ∪ Y₁`. -/
theorem lemma_3_7_1 {Q : Rows} (hQ : presents (· ≤ 1) true Q) {Y₁ Y₂ : Finset O}
    (hY₁ : IsAlphaClosed 0 Y₁) (hY₂ : IsAlphaClosed 0 Y₂) :
    AlphaCovers Q 0 Y₁ Y₂ ↔ Covers (Q 1) (Q 1) (insert 0 Y₁) (insert 0 Y₂) := by
  have hb1 : alphaBase 0 Y₁ = {0} := by
    ext x; simp only [alphaBase, nextIndec_zero, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Order.lt_one_iff]
    tauto
  have hb2 : alphaBase 0 Y₂ = {0} := by
    ext x; simp only [alphaBase, nextIndec_zero, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Order.lt_one_iff]
    tauto
  have hrel : ∀ (Y : Finset O), (∀ y ∈ Y, (1 : O) ≤ y) →
      ∀ a ∈ insert (0 : O) Y, ∀ b ∈ insert (0 : O) Y, relRel Q Y a b ↔ Q 1 a b := by
    intro Y hge a ha b hb
    constructor
    · exact And.left
    · intro hq
      refine ⟨hq, ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | haY
      · exact Or.inl (additive_rowOne_eq_of_zero_or_not_principal hQ (by decide) (Or.inl rfl) hq).symm
      · exact Or.inr haY
  have hge1 : ∀ y ∈ Y₁, (1 : O) ≤ y := by simpa [nextIndec_zero] using hY₁.1
  have hge2 : ∀ y ∈ Y₂, (1 : O) ≤ y := by simpa [nextIndec_zero] using hY₂.1
  simp only [AlphaCovers, hY₁, hY₂, hb1, hb2, true_and, Finset.singleton_union]
  constructor
  · rintro ⟨h, hh, himg⟩
    refine ⟨h, ⟨hh.1, fun a ha b hb hab => ?_⟩, himg⟩
    have := hh.2 a ha b hb ((hrel Y₁ hge1 a ha b hb).mpr hab)
    exact this.1
  · rintro ⟨h, hh, himg⟩
    refine ⟨h, ⟨hh.1, fun a ha b hb hab => ?_⟩, himg⟩
    have hha : h a ∈ insert 0 Y₂ := himg ▸ Finset.mem_image_of_mem h ha
    have hhb : h b ∈ insert 0 Y₂ := himg ▸ Finset.mem_image_of_mem h hb
    exact (hrel Y₂ hge2 (h a) hha (h b) hhb).mpr (hh.2 a ha b hb hab.1)

/-- Lemma 3.7(2): `Y ⊆ [1, ∞)` is `0`-isominimal iff `{0} ∪ Y` is isominimal. -/
theorem lemma_3_7_2 {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) {Y : Finset O}
    (hY_pos : ∀ y ∈ Y, (1 : O) ≤ y) :
    AlphaIsominimal Q 0 Y ↔ Isominimal Q (insert 0 Y) := by
  have hcl_iff : ∀ W : Finset O, (∀ w ∈ W, (1 : O) ≤ w) → (IsAlphaClosed 0 W ↔ IsClosed (insert 0 W)) := by
    intro W hW
    rw [isAlphaClosed_iff_alphaBase_union_closed]
    have hb : alphaBase 0 W = {0} := by
      ext x; simp only [alphaBase, nextIndec_zero, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter, Order.lt_one_iff]; tauto
    rw [hb, Finset.singleton_union]
    exact ⟨And.right, fun h => ⟨by simpa [nextIndec_zero] using hW, h⟩⟩
  constructor
  · rintro ⟨hYcl, hmin⟩
    have hcl0 : IsClosed (insert 0 Y) := (hcl_iff Y hY_pos).mp hYcl
    rcases cs.exists_iso_isominimal (patternOfClosed hQ hcl0) with ⟨Z, hZ, ⟨f, hf, himg⟩⟩
    dsimp only [patternOfClosed] at hf himg
    have hZle : pwLe Z (insert 0 Y) := hZ.2 (insert 0 Y) (Iso.symm hcl0 ⟨f, hf, himg⟩)
    let Z' := Z.erase 0
    have hZ'_ge : ∀ z ∈ Z', (1 : O) ≤ z := fun z hz => by
      have hne : z ≠ 0 := (Finset.mem_erase.mp hz).1
      simpa using Order.succ_le_of_lt (pos_iff_ne_zero.mpr hne)
    have hZ_eq : insert 0 Z' = Z := Finset.insert_erase (zero_mem_of_isClosed hZ.1)
    have hZ'_cl : IsAlphaClosed 0 Z' := (hcl_iff Z' hZ'_ge).mpr (hZ_eq.symm ▸ hZ.1)
    have hcov : AlphaCovers Q 0 Y Z' :=
      (lemma_3_7_1 hQ hYcl hZ'_cl).mpr ⟨f, hf.toCovering, himg.trans hZ_eq.symm⟩
    have hZ'le : pwLe Z' Y := by
      rcases hZle with ⟨g, hg, hginv, hgle⟩
      have h0Z : (0 : O) ∈ Z := zero_mem_of_isClosed hZ.1
      have hg0 : g 0 = 0 := by
        have h0Y : (0 : O) ∈ insert 0 Y := Finset.mem_insert_self 0 Y
        have h1 : ∀ x ∈ ({0} : Finset O), ∀ y ∈ Z', x < y := fun x hx y hy => by
          rw [Finset.mem_singleton.mp hx]; exact pos_iff_ne_zero.mpr (Finset.mem_erase.mp hy).1
        have h2 : ∀ x ∈ ({0} : Finset O), ∀ y ∈ Y, x < y := fun x hx y hy => by
          rw [Finset.mem_singleton.mp hx]; exact lt_of_lt_of_le zero_lt_one (hY_pos y hy)
        have hu1 : ({0} : Finset O) ∪ Z' = Z := by rw [Finset.singleton_union, hZ_eq]
        have hu2 : ({0} : Finset O) ∪ Y = insert 0 Y := Finset.singleton_union 0 Y
        exact (strictMonoOn_fixes_left_of_union h1 h2 (hu1.symm ▸ hg) (hu1.symm ▸ hu2.symm ▸ hginv)).1 0
          (Finset.mem_singleton_self 0)
      have himg' : Z'.image g = Y := by
        have h1 : ∀ x ∈ ({0} : Finset O), ∀ y ∈ Z', x < y := fun x hx y hy => by
          rw [Finset.mem_singleton.mp hx]; exact pos_iff_ne_zero.mpr (Finset.mem_erase.mp hy).1
        have h2 : ∀ x ∈ ({0} : Finset O), ∀ y ∈ Y, x < y := fun x hx y hy => by
          rw [Finset.mem_singleton.mp hx]; exact lt_of_lt_of_le zero_lt_one (hY_pos y hy)
        have hu1 : ({0} : Finset O) ∪ Z' = Z := by rw [Finset.singleton_union, hZ_eq]
        have hu2 : ({0} : Finset O) ∪ Y = insert 0 Y := Finset.singleton_union 0 Y
        exact (strictMonoOn_fixes_left_of_union h1 h2 (hu1.symm ▸ hg) (hu1.symm ▸ hu2.symm ▸ hginv)).2
      exact ⟨g, hg.mono (Finset.erase_subset 0 Z), himg', fun z hz => hgle z (Finset.mem_of_mem_erase hz)⟩
    have hZ'eq : Z' = Y := hmin Z' hcov hZ'le
    rw [← hZ'eq, hZ_eq]
    exact hZ
  · intro hiso
    refine ⟨(hcl_iff Y hY_pos).mpr hiso.1, fun Z hcov hZle => ?_⟩
    have hcov0 : Covers (Q 1) (Q 1) (insert 0 Y) (insert 0 Z) :=
      (lemma_3_7_1 hQ ((hcl_iff Y hY_pos).mpr hiso.1) hcov.2.1).mp hcov
    have hle0 : pwLe (insert 0 Y) (insert 0 Z) := cs.isominimal_le_covering hiso hcov0
    have hZle0 : pwLe (insert 0 Z) (insert 0 Y) := by
      rcases hZle with ⟨g, hg, himg, hgle⟩
      let g' : O → O := fun x => if x = 0 then 0 else g x
      refine ⟨g', ?_, ?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | haZ <;>
        rcases Finset.mem_insert.mp hb with rfl | hbZ
        · exact absurd hab (lt_irrefl _)
        · have hbne : b ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (by simpa [nextIndec_zero] using hcov.2.1.1 b hbZ))
          simp only [g', if_pos rfl, if_neg hbne]
          exact lt_of_lt_of_le zero_lt_one (hY_pos (g b) (himg ▸ Finset.mem_image_of_mem g hbZ))
        · exact absurd hab (not_lt_of_ge zero_le)
        · have hane : a ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (by simpa [nextIndec_zero] using hcov.2.1.1 a haZ))
          have hbne : b ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (by simpa [nextIndec_zero] using hcov.2.1.1 b hbZ))
          simp only [g', if_neg hane, if_neg hbne]
          exact hg haZ hbZ hab
      · ext y
        simp only [Finset.mem_image, Finset.mem_insert]
        constructor
        · rintro ⟨a, rfl | haZ, rfl⟩
          · left; simp [g']
          · right
            have hane : a ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (by simpa [nextIndec_zero] using hcov.2.1.1 a haZ))
            simp only [g', if_neg hane]
            exact himg ▸ Finset.mem_image_of_mem g haZ
        · rintro (rfl | hyY)
          · exact ⟨0, Or.inl rfl, by simp [g']⟩
          · rw [← himg] at hyY
            rcases Finset.mem_image.mp hyY with ⟨z, hzZ, rfl⟩
            have hzne : z ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (by simpa [nextIndec_zero] using hcov.2.1.1 z hzZ))
            exact ⟨z, Or.inr hzZ, by simp [g', if_neg hzne]⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | haZ
        · simp [g']
        · have hane : a ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (by simpa [nextIndec_zero] using hcov.2.1.1 a haZ))
          simp only [g', if_neg hane]; exact hgle a haZ
    have heq0 : insert 0 Z = insert 0 Y := pwLe_antisymm hZle0 hle0
    have h0Z : (0 : O) ∉ Z := fun h => not_lt_of_ge (by simpa [nextIndec_zero] using hcov.2.1.1 0 h) (zero_lt_one : (0 : O) < 1)
    have h0Y : (0 : O) ∉ Y := fun h => not_lt_of_ge (hY_pos 0 h) (zero_lt_one : (0 : O) < 1)
    ext x
    have := Finset.ext_iff.mp heq0 x
    simp only [Finset.mem_insert] at this
    by_cases hx : x = 0
    · subst hx; exact ⟨fun h => absurd h h0Z, fun h => absurd h h0Y⟩
    · simpa [hx] using this

/-- Lemma 3.7(3): If `α ≠ 0`, `α`-isominimality depends only on `largestComp α`. -/
theorem lemma_3_7_3 {Q : Rows} {α : O} (hα : α ≠ 0) {Y : Finset O} :
    AlphaIsominimal Q α Y ↔ AlphaIsominimal Q (largestComp α) Y := by
  simp only [AlphaIsominimal, AlphaCovers, IsAlphaClosed, alphaBase, nextIndec_eq_largestComp hα]

/-- Lemma 3.7(4): If `Y` is `α`-isominimal and `α ≤ β`, then `Y ∩ [β^p, ∞)` is `β`-isominimal. -/
theorem lemma_3_7_4 {Q : Rows} (hQ : presents (· ≤ 1) true Q) {α β : O} {Y : Finset O}
    (hαβ : α ≤ β) (hY : AlphaIsominimal Q α Y) :
    AlphaIsominimal Q β (Y.filter (nextIndec β ≤ ·)) := by
  let Y₁ := Y.filter (· < nextIndec β)
  let Y₂ := Y.filter (nextIndec β ≤ ·)
  have hY_union : Y₁ ∪ Y₂ = Y := by
    ext x; simp only [Y₁, Y₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx; by_cases hlt : x < nextIndec β <;> [exact Or.inl ⟨hx, hlt⟩; exact Or.inr ⟨hx, le_of_not_gt hlt⟩]
  have hY₂_cl : IsAlphaClosed β Y₂ := by
    refine ⟨fun y hy => (Finset.mem_filter.mp hy).2, fun y hy c hc hcge => ?_⟩
    have hyY : y ∈ Y := (Finset.mem_filter.mp hy).1
    have hcge_α : nextIndec α ≤ c := (nextIndec_mono hαβ).trans hcge
    exact Finset.mem_filter.mpr ⟨hY.1.2 y hyY c hc hcge_α, hcge⟩
  refine ⟨hY₂_cl, fun Z hcov hZle => ?_⟩
  let X := alphaBase α Y ∪ Y₁
  have hX_lt : ∀ x ∈ X, x < nextIndec β := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxB | hxY₁
    · exact lt_of_lt_of_le (alphaBase_lt α Y x hxB) (nextIndec_mono hαβ)
    · exact (Finset.mem_filter.mp hxY₁).2
  have hXY₂_cl : IsClosed (X ∪ Y₂) := by
    have heq : X ∪ Y₂ = alphaBase α Y ∪ Y := by rw [Finset.union_assoc, hY_union]
    rw [heq]; exact (isAlphaClosed_iff_alphaBase_union_closed.mp hY.1).2
  have hXZ_cl : IsClosed (X ∪ Z) := by
    refine ⟨⟨0, Finset.mem_union_left Z (Finset.mem_union_left Y₁ (Finset.mem_insert_self 0 _))⟩,
      fun u hu c hc => ?_⟩
    rcases Finset.mem_union.mp hu with huX | huZ
    · have huXY₂ : u ∈ X ∪ Y₂ := Finset.mem_union_left Y₂ huX
      have hcXY₂ := hXY₂_cl.2 u huXY₂ hc
      rcases Finset.mem_union.mp hcXY₂ with hcX | hcY₂
      · exact Finset.mem_union_left Z hcX
      · exfalso
        have hcle : c ≤ u := le_of_mem_acl hc
        exact not_lt_of_ge ((Finset.mem_filter.mp hcY₂).2) (lt_of_le_of_lt hcle (hX_lt u huX))
    · by_cases hclt : c < nextIndec β
      · have hcB : c ∈ alphaBase β Z :=
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨u, huZ, hc⟩, hclt⟩)
        rw [← hcov.2.2.1] at hcB
        exact Finset.mem_union_left Z (alphaBase_subset_of_closed hY₂_cl.1 hXY₂_cl hcB)
      · exact Finset.mem_union_right X (hcov.2.1.2 u huZ c hc (le_of_not_gt hclt))
  have hcov_X : Covers (relRel Q Y₂) (relRel Q Z) (X ∪ Y₂) (X ∪ Z) :=
    (lemma_3_4_covers hQ hX_lt hY₂_cl hcov.2.1 hXY₂_cl hXZ_cl).mpr ⟨hcov.2.2.1, hcov.2.2.2⟩
  rcases hcov_X with ⟨h, hh, himg⟩
  have h1 : ∀ x ∈ X, ∀ y ∈ Y₂, x < y := fun x hx y hy => lt_of_lt_of_le (hX_lt x hx) (hY₂_cl.1 y hy)
  have h2 : ∀ x ∈ X, ∀ y ∈ Z, x < y := fun x hx y hy => lt_of_lt_of_le (hX_lt x hx) (hcov.2.1.1 y hy)
  rcases strictMonoOn_fixes_left_of_union h1 h2 hh.1.strictMono himg with ⟨hfix, hZimg⟩
  -- Now `Y₁ ∪ Z` is an `α`-covering of `Y` with `Y₁ ∪ Z ≤_pw Y`!
  have hY₁Z_cl : IsAlphaClosed α (Y₁ ∪ Z) := by
    refine ⟨fun y hy => ?_, fun y hy c hc hge => ?_⟩
    · rcases Finset.mem_union.mp hy with hy1 | hyZ
      · exact hY.1.1 y (Finset.mem_filter.mp hy1).1
      · exact (nextIndec_mono hαβ).trans (hcov.2.1.1 y hyZ)
    · have hyXZ : y ∈ X ∪ Z := by
        rcases Finset.mem_union.mp hy with hy1 | hyZ
        · exact Finset.mem_union_left Z (Finset.mem_union_right _ hy1)
        · exact Finset.mem_union_right X hyZ
      have hcXZ := hXZ_cl.2 y hyXZ hc
      rcases Finset.mem_union.mp hcXZ with hcX | hcZ
      · rcases Finset.mem_union.mp hcX with hcB | hcY₁
        · exact absurd (alphaBase_lt α Y c hcB) (not_lt_of_ge hge)
        · exact Finset.mem_union_left Z hcY₁
      · exact Finset.mem_union_right Y₁ hcZ
  have hcov_α : Covers (relRel Q Y) (relRel Q (Y₁ ∪ Z)) (alphaBase α Y ∪ Y) (alphaBase α Y ∪ (Y₁ ∪ Z)) := by
    have heq1 : X ∪ Y₂ = alphaBase α Y ∪ Y := by rw [Finset.union_assoc, hY_union]
    have heq2 : X ∪ Z = alphaBase α Y ∪ (Y₁ ∪ Z) := Finset.union_assoc _ _ _
    refine ⟨h, ⟨heq1 ▸ hh.1, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, heq1 ▸ heq2 ▸ himg⟩
    rcases hcond with rfl | haY
    · exact ⟨row_reflexive hQ one_pos (by decide) _, Or.inl rfl⟩
    · by_cases ha_lt : a < nextIndec β
      · have haY₁ : a ∈ Y₁ := Finset.mem_filter.mpr ⟨haY, ha_lt⟩
        have hha : h a = a := hfix a (Finset.mem_union_right _ haY₁)
        have hha_mem : h a ∈ Y₁ ∪ Z := by rw [hha]; exact Finset.mem_union_left Z haY₁
        have hhb_le : h b ≤ b := by
          by_cases hb_lt : b < nextIndec β
          · have hbX : b ∈ X := by
              rw [← heq1] at hb
              rcases Finset.mem_union.mp hb with hbX | hbY₂
              · exact hbX
              · exact absurd (hY₂_cl.1 b hbY₂) (not_le_of_gt hb_lt)
            rw [hfix b hbX]
          · have hbY₂ : b ∈ Y₂ := by
              rw [← heq1] at hb
              rcases Finset.mem_union.mp hb with hbX | hbY₂
              · exact absurd (hX_lt b hbX) hb_lt
              · exact hbY₂
            rcases hZle with ⟨g, hg, hginv, hgle⟩
            change Z.image g = Y₂ at hginv
            have himg_gh : Y₂.image (fun y => g (h y)) = Y₂ := by
              change Y₂.image (g ∘ h) = Y₂
              rw [← Finset.image_image, hZimg, hginv]
            have hgh : ∀ y ∈ Y₂, g (h y) = y := strictMonoOn_eq_of_image_eq (B := Y₂)
              (fun u hu v hv huv => hg (hZimg ▸ Finset.mem_image_of_mem h hu)
                (hZimg ▸ Finset.mem_image_of_mem h hv)
                (hh.1.strictMono (Finset.mem_union_right X hu) (Finset.mem_union_right X hv) huv))
              (fun _ _ _ _ h => h) himg_gh (by simp)
            have := hgle (h b) (hZimg ▸ Finset.mem_image_of_mem h hbY₂)
            rwa [hgh b hbY₂] at this
        have hle1 : a ≤ h b := by
          rw [← hha]
          have hle_ab := presented_row_le hQ (by decide) hq
          rcases eq_or_lt_of_le hle_ab with rfl | hlt_ab
          · exact le_rfl
          · exact le_of_lt (hh.1.strictMono (heq1.symm ▸ ha) (heq1.symm ▸ hb) hlt_ab)
        exact ⟨by rw [hha]; exact rowOne_between hQ (by decide) hle1 hhb_le hq, Or.inr hha_mem⟩
      · have haY₂ : a ∈ Y₂ := Finset.mem_filter.mpr ⟨haY, le_of_not_gt ha_lt⟩
        have hres := hh.2 a (heq1.symm ▸ ha) b (heq1.symm ▸ hb) ⟨hq, Or.inr haY₂⟩
        refine ⟨hres.1, ?_⟩
        rcases hres.2 with heq | hhaZ
        · exact Or.inl heq
        · exact Or.inr (Finset.mem_union_right Y₁ hhaZ)
  have hcov_α' : AlphaCovers Q α Y (Y₁ ∪ Z) := by
    have hcl_Y₁Z : IsClosed (alphaBase α Y ∪ (Y₁ ∪ Z)) := by
      rw [← Finset.union_assoc]; exact hXZ_cl
    have hcl_Y : IsClosed (alphaBase α Y ∪ Y) := (isAlphaClosed_iff_alphaBase_union_closed.mp hY.1).2
    have hlt_B : ∀ x ∈ alphaBase α Y, x < nextIndec α := alphaBase_lt α Y
    have hpair := (lemma_3_4_covers hQ hlt_B hY.1 hY₁Z_cl hcl_Y hcl_Y₁Z).mp hcov_α
    exact ⟨hY.1, hY₁Z_cl, hpair.1, hpair.2⟩
  have hpw : pwLe (Y₁ ∪ Z) Y := by
    rcases hZle with ⟨g, hg, hginv, hgle⟩
    change Z.image g = Y₂ at hginv
    let g' : O → O := fun x => if x < nextIndec β then x else g x
    refine ⟨g', ?_, ?_, ?_⟩
    · intro a ha b hb hab
      by_cases halt : a < nextIndec β <;> by_cases hblt : b < nextIndec β
      · simp only [g', if_pos halt, if_pos hblt]; exact hab
      · simp only [g', if_pos halt, if_neg hblt]
        have hbZ : b ∈ Z := (Finset.mem_union.mp hb).resolve_left (fun hb1 => hblt (Finset.mem_filter.mp hb1).2)
        have hgbY₂ : g b ∈ Y₂ := hginv ▸ Finset.mem_image_of_mem g hbZ
        exact lt_of_lt_of_le halt (hY₂_cl.1 (g b) hgbY₂)
      · exact absurd hab (not_lt_of_gt (lt_of_lt_of_le hblt (le_of_not_gt halt)))
      · simp only [g', if_neg halt, if_neg hblt]
        have haZ : a ∈ Z := (Finset.mem_union.mp ha).resolve_left (fun ha1 => halt (Finset.mem_filter.mp ha1).2)
        have hbZ : b ∈ Z := (Finset.mem_union.mp hb).resolve_left (fun hb1 => hblt (Finset.mem_filter.mp hb1).2)
        exact hg haZ hbZ hab
    · rw [← hY_union]
      ext y
      simp only [Finset.mem_image, Finset.mem_union]
      constructor
      · rintro ⟨a, ha1 | haZ, rfl⟩
        · left; simp only [g', if_pos (Finset.mem_filter.mp ha1).2]; exact ha1
        · right
          have hage : ¬ a < nextIndec β := not_lt_of_ge (hcov.2.1.1 a haZ)
          simp only [g', if_neg hage]
          exact hginv ▸ Finset.mem_image_of_mem g haZ
      · rintro (hy1 | hy2)
        · exact ⟨y, Or.inl hy1, by simp [g', if_pos (Finset.mem_filter.mp hy1).2]⟩
        · rw [← hginv] at hy2
          rcases Finset.mem_image.mp hy2 with ⟨z, hzZ, rfl⟩
          exact ⟨z, Or.inr hzZ, by simp [g', if_neg (not_lt_of_ge (hcov.2.1.1 z hzZ))]⟩
    · intro a ha
      rcases Finset.mem_union.mp ha with ha1 | haZ
      · simp [g', if_pos (Finset.mem_filter.mp ha1).2]
      · simp only [g', if_neg (not_lt_of_ge (hcov.2.1.1 a haZ))]; exact hgle a haZ
  have heq : Y₁ ∪ Z = Y := hY.2 (Y₁ ∪ Z) hcov_α' hpw
  ext z
  have hmem := Finset.ext_iff.mp heq z
  simp only [Finset.mem_union, Y₁, Finset.mem_filter] at hmem ⊢
  constructor
  · intro hz
    exact ⟨hmem.mp (Or.inr hz), hcov.2.1.1 z hz⟩
  · rintro ⟨hzY, hzge⟩
    rcases hmem.mpr hzY with ⟨_, hlt⟩ | hzZ
    · exact absurd hlt (not_lt_of_ge hzge)
    · exact hzZ

/-- Lemma 3.8: If `Y` is `α`-isominimal and `β = min Y`, then `α^p < β ↔ β < lh(β)`. -/
theorem lemma_3_8 {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) {α : O} {Y : Finset O}
    (hY : AlphaIsominimal Q α Y) (hne : Y.Nonempty)
    (hβ_core : Y.min' hne < core) :
    nextIndec α < Y.min' hne ↔ Y.min' hne < cs.lh (Y.min' hne) := by
  let β := Y.min' hne
  have hβY : β ∈ Y := Finset.min'_mem Y hne
  have hβ_ind : Indec β := indec_min_of_isAlphaClosed hY.1 hne
  have hβ_ge : nextIndec α ≤ β := hY.1.1 β hβY
  constructor
  · intro hlt
    by_contra hnot
    have hlh : cs.lh β = β := le_antisymm (le_of_not_gt hnot) (cs.le_lh hβ_core)
    let X := alphaBase α Y
    have hXY_cl : IsClosed (X ∪ Y) := (isAlphaClosed_iff_alphaBase_union_closed.mp hY.1).2
    let g : O → O := fun c => if c = β then nextIndec α else c
    have hg_mono : StrictMonoOn g (indecs (X ∪ Y) : Set O) := by
      intro a ha b hb hab
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      by_cases haβ : a = β <;> by_cases hbβ : b = β
      · subst haβ hbβ; exact absurd hab (lt_irrefl _)
      · simp only [g, if_pos haβ, if_neg hbβ]; subst haβ; exact lt_trans hlt hab
      · simp only [g, if_neg haβ, if_pos hbβ]; subst hbβ
        have haX : a ∈ X := by
          rcases Finset.mem_union.mp ha'.1 with haX | haY
          · exact haX
          · exact absurd (Finset.min'_le Y a haY) (not_le_of_gt hab)
        exact alphaBase_lt α Y a haX
      · simp only [g, if_neg haβ, if_neg hbβ]; exact hab
    have hg_ind : ∀ c ∈ indecs (X ∪ Y), Indec (g c) := by
      intro c hc
      by_cases hcβ : c = β
      · simp only [g, if_pos hcβ]; exact (nextIndec_isLeast α).1.1
      · simp only [g, if_neg hcβ]; exact (Finset.mem_filter.mp hc).2
    let h : O → O := extendArith g
    have hh_emb : IsClosedArithEmb (X ∪ Y) h := extendArith_isClosedArithEmb hXY_cl hg_mono hg_ind
    have hh_X : ∀ x ∈ X, h x = x := by
      intro x hx
      have hmap : (anf x).map g = anf x := by
        calc (anf x).map g = (anf x).map (_root_.id : O → O) :=
              List.map_congr_left fun c hc => by
                have hc_lt : c < β := lt_of_le_of_lt (le_of_mem_acl (mem_acl_of_mem_anf hc))
                  (lt_of_lt_of_le (alphaBase_lt α Y x hx) hβ_ge)
                simp [g, if_neg (ne_of_lt hc_lt)]
          _ = anf x := List.map_id _
      simp [h, extendArith, hmap, anf_sum]
    have hh_le : ∀ z ∈ X ∪ Y, h z ≤ z := fun z hz => by
      have := hh_emb.le_of_indecs_le hXY_cl (IsClosedArithEmb.id hXY_cl) (fun c hc => by
        simp only [h, extendArith_of_indec g (Finset.mem_filter.mp hc).2, g, _root_.id]
        split_ifs with hcβ
        · subst hcβ; exact le_of_lt hlt
        · exact le_rfl) hz
      simpa using this
    let Z := Y.image h
    have hZ_ge : ∀ z ∈ Z, nextIndec α ≤ z := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have hβle : β ≤ y := Finset.min'_le Y y hy
      have hhβ : h β = nextIndec α := by simp [h, extendArith_of_indec g hβ_ind, g]
      rcases eq_or_lt_of_le hβle with rfl | hβlt
      · rw [hhβ]
      · exact le_of_lt (hhβ ▸ hh_emb.strictMono (Finset.mem_union_right X hβY) (Finset.mem_union_right X hy) hβlt)
    have hXZ_img : (X ∪ Y).image h = X ∪ Z := by
      rw [Finset.image_union]
      congr 1
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [hh_X a ha]
      · intro hx; exact ⟨x, hx, hh_X x hx⟩
    have hZ_cl : IsAlphaClosed α Z :=
      isAlphaClosed_iff_exists_closed.mpr ⟨hZ_ge, X, alphaBase_lt α Y, hXZ_img ▸ hh_emb.closed_image⟩
    have hcov_X : Covers (relRel Q Y) (relRel Q Z) (X ∪ Y) (X ∪ Z) := by
      refine ⟨h, ⟨hh_emb, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, hXZ_img⟩
      rcases hcond with rfl | haY
      · exact ⟨row_reflexive hQ one_pos (by decide) _, Or.inl rfl⟩
      · have hhaZ : h a ∈ Z := Finset.mem_image_of_mem h haY
        rcases eq_or_lt_of_le (presented_row_le hQ (by decide) hq) with rfl | hlt_ab
        · exact ⟨row_reflexive hQ one_pos (by decide) _, Or.inl rfl⟩
        · have ha_ind : Indec a := (limit_indec_of_strict_rowOne hQ hq hlt_ab).1
          have ha_ne : a ≠ β := by
            intro rfl
            exact not_lt_of_ge (hlh ▸ cs.rowOne_le_lh hβ_core hq) hlt_ab
          have hha : h a = a := by simp [h, extendArith_of_indec g ha_ind, g, if_neg ha_ne]
          have hle1 : a ≤ h b := by rw [← hha]; exact le_of_lt (hh_emb.strictMono ha hb hlt_ab)
          exact ⟨by rw [hha]; exact rowOne_between hQ (by decide) hle1 (hh_le b hb) hq, Or.inr hhaZ⟩
    have hcov_α : AlphaCovers Q α Y Z := by
      have hpair := (lemma_3_4_covers hQ (alphaBase_lt α Y) hY.1 hZ_cl hXY_cl (hXZ_img ▸ hh_emb.closed_image)).mp hcov_X
      exact ⟨hY.1, hZ_cl, hpair.1, hpair.2⟩
    have hZle : pwLe Z Y := by
      refine ⟨finInv (X ∪ Y) h,
        (hh_emb.inv hXY_cl).strictMono.mono (by rw [hXZ_img]; exact Finset.subset_union_right),
        ?_, fun z hz => ?_⟩
      · ext y
        rw [Finset.mem_image]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rcases Finset.mem_image.mp hz with ⟨a, haY, rfl⟩
          rwa [finInv_apply hh_emb.strictMono (Finset.mem_union_right X haY)]
        · intro hy
          exact ⟨h y, Finset.mem_image_of_mem h hy,
            finInv_apply hh_emb.strictMono (Finset.mem_union_right X hy)⟩
      · rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        rw [finInv_apply hh_emb.strictMono (Finset.mem_union_right X hy)]
        exact hh_le y (Finset.mem_union_right X hy)
    have hZeq : Z = Y := hY.2 Z hcov_α hZle
    have hmem : nextIndec α ∈ Y := by
      rw [← hZeq]
      have hhβ : h β = nextIndec α := by simp [h, extendArith_of_indec g hβ_ind, g]
      exact hhβ ▸ Finset.mem_image_of_mem h hβY
    exact not_lt_of_ge (Finset.min'_le Y _ hmem) hlt
  · intro hlh
    rcases lt_or_eq_of_le hβ_ge with hlt | heq
    · exact hlt
    · exfalso
      have h1 : Q 1 β (cs.lh β) := cs.lh_rowOne hβ_core
      rw [← heq] at h1
      have h2 := (rowOne_nextIndec_iff hQ α _).mp h1
      rw [heq] at h2
      exact ne_of_gt hlh h2

/-- Finite unions of `α`-isominimal sets are `α`-isominimal. -/
theorem alphaIsominimal_union {Q : Rows} (hQ : presents (· ≤ 1) true Q) {α : O}
    {Y₁ Y₂ : Finset O}
    (h1 : AlphaIsominimal Q α Y₁) (h2 : AlphaIsominimal Q α Y₂) :
    AlphaIsominimal Q α (Y₁ ∪ Y₂) := by
  have hclU : IsAlphaClosed α (Y₁ ∪ Y₂) := isAlphaClosed_union h1.1 h2.1
  refine ⟨hclU, fun Z hcov hZle => ?_⟩
  let X := alphaBase α (Y₁ ∪ Y₂)
  have hX_lt : ∀ x ∈ X, x < nextIndec α := alphaBase_lt α (Y₁ ∪ Y₂)
  have hXU : IsClosed (X ∪ (Y₁ ∪ Y₂)) := (isAlphaClosed_iff_alphaBase_union_closed.mp hclU).2
  rcases hcov.2.2.2 with ⟨h, hh, himg⟩
  have hX_lt_U : ∀ x ∈ X, ∀ y ∈ Y₁ ∪ Y₂, x < y :=
    fun x hx y hy => lt_of_lt_of_le (hX_lt x hx) (hclU.1 y hy)
  have hX_lt_Z : ∀ x ∈ X, ∀ z ∈ Z, x < z :=
    fun x hx z hz => lt_of_lt_of_le (hX_lt x hx) (hcov.2.1.1 z hz)
  have himg' : (X ∪ (Y₁ ∪ Y₂)).image h = X ∪ Z := by rw [himg, ← hcov.2.2.1]
  rcases strictMonoOn_fixes_left_of_union hX_lt_U hX_lt_Z hh.1.strictMono himg' with
    ⟨hfix, hZimg⟩
  have hh_le : ∀ y ∈ Y₁ ∪ Y₂, h y ≤ y := by
    rcases hZle with ⟨g, hg, hginv, hgle⟩
    have himg_gh : (Y₁ ∪ Y₂).image (fun y => g (h y)) = Y₁ ∪ Y₂ := by
      change (Y₁ ∪ Y₂).image (g ∘ h) = Y₁ ∪ Y₂
      rw [← Finset.image_image, hZimg, hginv]
    have hgh : ∀ y ∈ Y₁ ∪ Y₂, g (h y) = y := strictMonoOn_eq_of_image_eq (B := Y₁ ∪ Y₂)
      (fun u hu v hv huv => hg (hZimg ▸ Finset.mem_image_of_mem h hu)
        (hZimg ▸ Finset.mem_image_of_mem h hv)
        (hh.1.strictMono (Finset.mem_union_right X hu) (Finset.mem_union_right X hv) huv))
      (fun _ _ _ _ h => h) himg_gh (by simp)
    intro y hy
    have := hgle (h y) (hZimg ▸ Finset.mem_image_of_mem h hy)
    rwa [hgh y hy] at this
  -- Helper: restricting `h` to a subset `Y ⊆ Y₁ ∪ Y₂` which is `α`-isominimal forces `h = id` on `Y`.
  have hfix_sub : ∀ Y : Finset O, Y ⊆ Y₁ ∪ Y₂ → AlphaIsominimal Q α Y → ∀ y ∈ Y, h y = y := by
    intro Y hYsub hYiso
    have hXY_cl : IsClosed (X ∪ Y) := by
      refine ⟨⟨0, Finset.mem_union_left Y (Finset.mem_insert_self 0 _)⟩, fun z hz c hc => ?_⟩
      rcases Finset.mem_union.mp hz with hzX | hzY
      · exact Finset.mem_union_left Y ((alphaBase_closed α (Y₁ ∪ Y₂)).2 z hzX hc)
      · by_cases hclt : c < nextIndec α
        · exact Finset.mem_union_left Y (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_biUnion.mpr ⟨z, hYsub hzY, hc⟩, hclt⟩))
        · exact Finset.mem_union_right X (hYiso.1.2 z hzY c hc (le_of_not_gt hclt))
    have hYimg_ge : ∀ z ∈ Y.image h, nextIndec α ≤ z := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact hcov.2.1.1 (h y) (hZimg ▸ Finset.mem_image_of_mem h (hYsub hy))
    have hsub_XY : X ∪ Y ⊆ X ∪ (Y₁ ∪ Y₂) := Finset.union_subset_union_right hYsub
    have hXYimg : (X ∪ Y).image h = X ∪ Y.image h := by
      rw [Finset.image_union]; congr 1
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [hfix a ha]
      · intro hx; exact ⟨x, hx, hfix x hx⟩
    have hYimg_cl : IsAlphaClosed α (Y.image h) :=
      isAlphaClosed_iff_exists_closed.mpr ⟨hYimg_ge, X, hX_lt,
        hXYimg ▸ (hh.1.mono hsub_XY hXY_cl).closed_image⟩
    have hcov_XY : Covers (relRel Q Y) (relRel Q (Y.image h)) (X ∪ Y) (X ∪ Y.image h) := by
      refine ⟨h, ⟨hh.1.mono hsub_XY hXY_cl, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, hXYimg⟩
      rcases hcond with rfl | haY
      · exact ⟨row_reflexive hQ one_pos (by decide) _, Or.inl rfl⟩
      · have hres := hh.2 a (hsub_XY ha) b (hsub_XY hb) ⟨hq, Or.inr (hYsub haY)⟩
        exact ⟨hres.1, Or.inr (Finset.mem_image_of_mem h haY)⟩
    have hcov_α : AlphaCovers Q α Y (Y.image h) := by
      have hpair := (lemma_3_4_covers hQ hX_lt hYiso.1 hYimg_cl hXY_cl
        (hXYimg ▸ (hh.1.mono hsub_XY hXY_cl).closed_image)).mp hcov_XY
      exact ⟨hYiso.1, hYimg_cl, hpair.1, hpair.2⟩
    have hpw : pwLe (Y.image h) Y := by
      refine ⟨finInv (X ∪ Y) h,
        ((hh.1.mono hsub_XY hXY_cl).inv hXY_cl).strictMono.mono (by rw [hXYimg]; exact Finset.subset_union_right),
        ?_, fun z hz => ?_⟩
      · ext y; rw [Finset.mem_image]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rcases Finset.mem_image.mp hz with ⟨a, haY, rfl⟩
          rwa [finInv_apply (hh.1.mono hsub_XY hXY_cl).strictMono (Finset.mem_union_right X haY)]
        · intro hy
          exact ⟨h y, Finset.mem_image_of_mem h hy,
            finInv_apply (hh.1.mono hsub_XY hXY_cl).strictMono (Finset.mem_union_right X hy)⟩
      · rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
        rw [finInv_apply (hh.1.mono hsub_XY hXY_cl).strictMono (Finset.mem_union_right X hy)]
        exact hh_le y (hYsub hy)
    have hYeq : Y.image h = Y := hYiso.2 (Y.image h) hcov_α hpw
    exact strictMonoOn_eq_of_image_eq
      (hh.1.strictMono.mono (by intro y hy; exact Finset.mem_union_right X (hYsub hy)))
      (fun _ _ _ _ h => h) hYeq (by simp)
  have hfix1 := hfix_sub Y₁ Finset.subset_union_left h1
  have hfix2 := hfix_sub Y₂ Finset.subset_union_right h2
  rw [← hZimg]
  ext z
  simp only [Finset.mem_image, Finset.mem_union]
  constructor
  · rintro ⟨y, hy1 | hy2, rfl⟩
    · left; rwa [hfix1 y hy1]
    · right; rwa [hfix2 y hy2]
  · rintro (hz1 | hz2)
    · exact ⟨z, Or.inl hz1, hfix1 z hz1⟩
    · exact ⟨z, Or.inr hz2, hfix2 z hz2⟩

/-- Finite isomorphism-type code for closed subsets of `Ord` of cardinality `≤ N`. -/
private abbrev FinPatternCode (N : ℕ) :=
  Fin (N + 1) × (Fin N × Fin N → Option (Fin N)) × (Fin N × Fin N → Bool) × (Fin N → Bool)

/-- There are only finitely many isominimal sets of cardinality `≤ N`. -/
theorem isominimal_card_le_finite {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) (N : ℕ) :
    { U : Finset O | Isominimal Q U ∧ U.card ≤ N }.Finite := by
  classical
  let S := { U : Finset O | Isominimal Q U ∧ U.card ≤ N }
  let code : S → FinPatternCode N := fun ⟨U, _, hle⟩ =>
    let e : Fin U.card ≃o U := U.orderIsoOfFin rfl
    ( ⟨U.card, Nat.lt_succ_of_le hle⟩
    , fun ⟨i, j⟩ =>
        if hi : i.val < U.card then
          if hj : j.val < U.card then
            if h : ∃ l : Fin U.card, (e ⟨i.val, hi⟩ : O) + (e ⟨j.val, hj⟩ : O) = (e l : O) then
              some ⟨h.choose.val, lt_of_lt_of_le h.choose.isLt hle⟩
            else none
          else none
        else none
    , fun ⟨i, j⟩ =>
        if hi : i.val < U.card then
          if hj : j.val < U.card then decide (Q 1 (e ⟨i.val, hi⟩) (e ⟨j.val, hj⟩))
          else false
        else false
    , fun i =>
        if hi : i.val < U.card then decide (Indec (e ⟨i.val, hi⟩ : O)) else false )
  have hinj : Function.Injective code := by
    rintro ⟨U₁, hU₁, hle₁⟩ ⟨U₂, hU₂, hle₂⟩ heq
    ext1
    have hcard : U₁.card = U₂.card := by
      have := congrArg (fun p => p.1.val) heq
      simpa [code] using this
    let e₁ : Fin U₁.card ≃o U₁ := U₁.orderIsoOfFin rfl
    let e₂ : Fin U₂.card ≃o U₂ := U₂.orderIsoOfFin rfl
    let castIdx : Fin U₁.card ≃o Fin U₂.card := Fin.castOrderIso hcard
    let f : O → O := fun x => if hx : x ∈ U₁ then (e₂ (castIdx (e₁.symm ⟨x, hx⟩)) : O) else 0
    have hf_apply : ∀ i : Fin U₁.card, f (e₁ i : O) = (e₂ (castIdx i) : O) := fun i => by
      simp only [f, dif_pos (e₁ i).2]
      have : (⟨(e₁ i : O), (e₁ i).2⟩ : U₁) = e₁ i := rfl
      rw [this, OrderIso.symm_apply_apply]
    have hf_mono : StrictMonoOn f (U₁ : Set O) := by
      intro a ha b hb hab
      have ha' : a = (e₁ (e₁.symm ⟨a, ha⟩) : O) := by simp
      have hb' : b = (e₁ (e₁.symm ⟨b, hb⟩) : O) := by simp
      rw [ha', hb', hf_apply, hf_apply]
      have hlt_idx : e₁.symm ⟨a, ha⟩ < e₁.symm ⟨b, hb⟩ :=
        e₁.symm.strictMono (show (⟨a, ha⟩ : U₁) < ⟨b, hb⟩ from hab)
      exact e₂.strictMono (castIdx.strictMono hlt_idx)
    have hf_img : U₁.image f = U₂ := by
      ext y
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩
        simp only [f, dif_pos ha]; exact (e₂ _).2
      · intro hy
        let j : Fin U₂.card := e₂.symm ⟨y, hy⟩
        let i : Fin U₁.card := castIdx.symm j
        refine ⟨(e₁ i : O), (e₁ i).2, ?_⟩
        rw [hf_apply, OrderIso.apply_symm_apply]
        simp [j]
    have hpos1 : 0 < U₁.card := Finset.card_pos.mpr hU₁.1.1
    have hpos2 : 0 < U₂.card := hcard ▸ hpos1
    have he1_zero : (e₁ ⟨0, hpos1⟩ : O) = 0 := by
      apply le_antisymm _ zero_le
      have h0mem : (0 : O) ∈ U₁ := zero_mem_of_isClosed hU₁.1
      have h0le : (⟨0, hpos1⟩ : Fin U₁.card) ≤ e₁.symm ⟨0, h0mem⟩ := Nat.zero_le _
      have hmono := e₁.monotone h0le
      rw [OrderIso.apply_symm_apply] at hmono
      exact hmono
    have he2_zero : (e₂ ⟨0, hpos2⟩ : O) = 0 := by
      apply le_antisymm _ zero_le
      have h0mem : (0 : O) ∈ U₂ := zero_mem_of_isClosed hU₂.1
      have h0le : (⟨0, hpos2⟩ : Fin U₂.card) ≤ e₂.symm ⟨0, h0mem⟩ := Nat.zero_le _
      have hmono := e₂.monotone h0le
      rw [OrderIso.apply_symm_apply] at hmono
      exact hmono
    have hf_zero : f 0 = 0 := by
      have h0 : f (e₁ ⟨0, hpos1⟩ : O) = (e₂ (castIdx ⟨0, hpos1⟩) : O) := hf_apply ⟨0, hpos1⟩
      have hc0 : castIdx ⟨0, hpos1⟩ = ⟨0, hpos2⟩ := by ext; rfl
      rw [he1_zero, hc0, he2_zero] at h0
      exact h0
    have hf_add : ∀ a ∈ U₁, ∀ b ∈ U₁, a + b ∈ U₁ → f (a + b) = f a + f b := by
      intro a ha b hb hab
      let i := e₁.symm ⟨a, ha⟩
      let j := e₁.symm ⟨b, hb⟩
      let l := e₁.symm ⟨a + b, hab⟩
      have hiN : i.val < N := lt_of_lt_of_le i.isLt hle₁
      have hjN : j.val < N := lt_of_lt_of_le j.isLt hle₁
      have hi2 : i.val < U₂.card := hcard ▸ i.isLt
      have hj2 : j.val < U₂.card := hcard ▸ j.isLt
      have hadd_eq := congrFun (congrArg (fun p => p.2.1) heq) (⟨i.val, hiN⟩, ⟨j.val, hjN⟩)
      simp only [code, dif_pos i.isLt, dif_pos j.isLt, dif_pos hi2, dif_pos hj2] at hadd_eq
      have hex1 : ∃ l' : Fin U₁.card, (e₁ ⟨i.val, i.isLt⟩ : O) + (e₁ ⟨j.val, j.isLt⟩ : O) = (e₁ l' : O) :=
        ⟨l, by simp [i, j, l]⟩
      rw [dif_pos hex1] at hadd_eq
      split_ifs at hadd_eq with hex2
      · have hval : hex1.choose.val = hex2.choose.val := by
          have := Option.some.inj hadd_eq
          exact congrArg Fin.val this
        have hch1 : hex1.choose = l := by
          apply e₁.injective
          ext; simpa [i, j, l] using hex1.choose_spec.symm
        have hch2 : hex2.choose = castIdx l := by
          ext; rw [← hval, hch1]; rfl
        have hspec2 := hex2.choose_spec
        rw [hch2] at hspec2
        have ha_eq : a = (e₁ i : O) := by simp [i]
        have hb_eq : b = (e₁ j : O) := by simp [j]
        have hab_eq : a + b = (e₁ l : O) := by simp [l]
        rw [hab_eq, ha_eq, hb_eq, hf_apply, hf_apply, hf_apply]
        exact hspec2.symm
    have hf_indec : ∀ a ∈ U₁, Indec a ↔ Indec (f a) := by
      intro a ha
      let i := e₁.symm ⟨a, ha⟩
      have hiN : i.val < N := lt_of_lt_of_le i.isLt hle₁
      have hi2 : i.val < U₂.card := hcard ▸ i.isLt
      have hind_eq := congrFun (congrArg (fun p => p.2.2.2) heq) ⟨i.val, hiN⟩
      simp only [code, dif_pos i.isLt, dif_pos hi2] at hind_eq
      have ha_eq : a = (e₁ i : O) := by simp [i]
      rw [ha_eq, hf_apply]
      have hc : (castIdx i : Fin U₂.card) = ⟨i.val, hi2⟩ := by ext; rfl
      rw [hc]
      exact decide_eq_decide.mp hind_eq
    have hf_rel : ∀ a ∈ U₁, ∀ b ∈ U₁, Q 1 a b ↔ Q 1 (f a) (f b) := by
      intro a ha b hb
      let i := e₁.symm ⟨a, ha⟩
      let j := e₁.symm ⟨b, hb⟩
      have hiN : i.val < N := lt_of_lt_of_le i.isLt hle₁
      have hjN : j.val < N := lt_of_lt_of_le j.isLt hle₁
      have hi2 : i.val < U₂.card := hcard ▸ i.isLt
      have hj2 : j.val < U₂.card := hcard ▸ j.isLt
      have hrel_eq := congrFun (congrArg (fun p => p.2.2.1) heq) (⟨i.val, hiN⟩, ⟨j.val, hjN⟩)
      simp only [code, dif_pos i.isLt, dif_pos j.isLt, dif_pos hi2, dif_pos hj2] at hrel_eq
      have ha_eq : a = (e₁ i : O) := by simp [i]
      have hb_eq : b = (e₁ j : O) := by simp [j]
      rw [ha_eq, hb_eq, hf_apply, hf_apply]
      have hci : (castIdx i : Fin U₂.card) = ⟨i.val, hi2⟩ := by ext; rfl
      have hcj : (castIdx j : Fin U₂.card) = ⟨j.val, hj2⟩ := by ext; rfl
      rw [hci, hcj]
      exact decide_eq_decide.mp hrel_eq
    have hiso : Iso (Q 1) (Q 1) U₁ U₂ :=
      ⟨f, ⟨⟨hf_mono, hf_zero, hf_add, hf_img ▸ hU₂.1, hf_indec⟩, hf_rel⟩, hf_img⟩
    exact cs.isominimal_iso_eq hU₁ hU₂ hiso
  haveI : Finite S := Finite.of_injective code hinj
  exact Set.toFinite S

/-- Theorem 3.9(1): For `α < core`, the union of the `α`-isominimal sets is `[α^p, core)`. -/
theorem theorem_3_9_1 {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) {α β : O}
    (hβ_core : β < core) (hβ_ge : nextIndec α ≤ β) :
    ∃ Y : Finset O, AlphaIsominimal Q α Y ∧ β ∈ Y ∧ ∀ y ∈ Y, y < core := by
  rcases (cs.mem_core_iff β).mp hβ_core with ⟨X, hX, hβX⟩
  let X' := X.erase 0
  have hX'_pos : ∀ x ∈ X', (1 : O) ≤ x := fun x hx => by
    simpa using Order.succ_le_of_lt (pos_iff_ne_zero.mpr (Finset.mem_erase.mp hx).1)
  have hX_eq : insert 0 X' = X := Finset.insert_erase (zero_mem_of_isClosed hX.1)
  have hX'_iso0 : AlphaIsominimal Q 0 X' := (lemma_3_7_2 cs hX'_pos).mpr (hX_eq ▸ hX)
  have hY_iso : AlphaIsominimal Q α (X'.filter (nextIndec α ≤ ·)) :=
    lemma_3_7_4 hQ zero_le hX'_iso0
  refine ⟨X'.filter (nextIndec α ≤ ·), hY_iso, ?_, fun y hy => ?_⟩
  · have hβne : β ≠ 0 := ne_of_gt (lt_of_lt_of_le (indec_pos (nextIndec_isLeast α).1.1) hβ_ge)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hβne, hβX⟩, hβ_ge⟩
  · exact cs.isominimal_subset_core hX y (Finset.mem_of_mem_erase (Finset.mem_filter.mp hy).1)

/-! ### Helper lemmas for Theorem 3.9(2–5) and Section 4 -/

private theorem finInv_strictMonoOn {B : Finset O} {f : O → O}
    (hmono : StrictMonoOn f (B : Set O)) :
    StrictMonoOn (finInv B f) ((B.image f : Finset O) : Set O) := by
  intro a ha b hb hab
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
  rw [finInv_apply hmono hx, finInv_apply hmono hy]
  by_contra hge
  rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hyx
  · exact lt_irrefl _ hab
  · exact not_lt_of_ge (le_of_lt (hmono hy hx hyx)) hab

private theorem list_sum_map_le_aux {g : O → O} :
    ∀ l : List O, (∀ c ∈ l, g c ≤ c) → (l.map g).sum ≤ l.sum
  | [], _ => le_rfl
  | a :: t, h => add_le_add (h a (by simp)) (list_sum_map_le_aux t fun c hc => h c (by simp [hc]))

private theorem pwLe_of_strictMonoOn_le {A B : Finset O} {f : O → O}
    (hmono : StrictMonoOn f (B : Set O)) (himg : B.image f = A)
    (hle : ∀ b ∈ B, f b ≤ b) : pwLe A B := by
  refine ⟨finInv B f, (finInv_strictMonoOn hmono).mono (by rw [himg]), ?_, fun a ha => ?_⟩
  · ext b
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [← himg] at ha
      rcases Finset.mem_image.mp ha with ⟨b', hb', rfl⟩
      rwa [finInv_apply hmono hb']
    · intro hb
      exact ⟨f b, himg ▸ Finset.mem_image_of_mem f hb, finInv_apply hmono hb⟩
  · rw [← himg] at ha
    rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩
    rw [finInv_apply hmono hb]
    exact hle b hb

private theorem strictMonoOn_le_of_pwLe {A B : Finset O} {f : O → O}
    (hmono : StrictMonoOn f (B : Set O)) (himg : B.image f = A)
    (hpw : pwLe A B) : ∀ b ∈ B, f b ≤ b := by
  rcases hpw with ⟨g, hg, hginv, hgle⟩
  have hcomp_img : B.image (fun b => g (f b)) = B := by
    change B.image (g ∘ f) = B
    rw [← Finset.image_image, himg, hginv]
  have hcomp_id : ∀ b ∈ B, g (f b) = b := strictMonoOn_eq_of_image_eq (B := B)
    (fun u hu v hv huv => hg (himg ▸ Finset.mem_image_of_mem f hu)
      (himg ▸ Finset.mem_image_of_mem f hv) (hmono hu hv huv))
    (fun _ _ _ _ h => h) hcomp_img (by simp)
  intro b hb
  have := hgle (f b) (himg ▸ Finset.mem_image_of_mem f hb)
  rwa [hcomp_id b hb] at this

private theorem pwLe_right_of_union {A B₁ B₂ : Finset O}
    (h1 : ∀ a ∈ A, ∀ b ∈ B₁, a < b)
    (h2 : ∀ a ∈ A, ∀ b ∈ B₂, a < b)
    (hpw : pwLe (A ∪ B₁) (A ∪ B₂)) : pwLe B₁ B₂ := by
  rcases hpw with ⟨g, hg, himg, hle⟩
  rcases strictMonoOn_fixes_left_of_union h1 h2 hg himg with ⟨_, hBimg⟩
  exact ⟨g, hg.mono (by simp), hBimg, fun b hb => hle b (Finset.mem_union_right A hb)⟩

private theorem isClosed_left_of_union {X Y : Finset O}
    (hXne : X.Nonempty) (hXY : IsClosed (X ∪ Y))
    (hlt : ∀ x ∈ X, ∀ y ∈ Y, x < y) : IsClosed X := by
  refine ⟨hXne, fun x hx c hc => ?_⟩
  have hcXY := hXY.2 x (Finset.mem_union_left Y hx) hc
  rcases Finset.mem_union.mp hcXY with hcX | hcY
  · exact hcX
  · exact absurd (hlt x hx c hcY) (not_lt_of_ge (le_of_mem_acl hc))

/-- `alphaBase α Y ∪ acl α` is a closed finite set `< nextIndec α` containing `α` whose union with
    any `α`-closed `Y` is closed. -/
private theorem exists_closed_base_mem {α : O} {Y : Finset O} (hY : IsAlphaClosed α Y) :
    ∃ X : Finset O, α ∈ X ∧ (∀ x ∈ X, x < nextIndec α) ∧ IsClosed X ∧ IsClosed (X ∪ Y) := by
  refine ⟨alphaBase α Y ∪ acl α, Finset.mem_union_right _ (self_mem_acl α), ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact alphaBase_lt α Y x hx1
    · exact lt_of_le_of_lt (le_of_mem_acl hx2) (nextIndec_isLeast α).1.2
  · exact (alphaBase_closed α Y).union (isClosed_acl α)
  · have hcl1 : IsClosed (alphaBase α Y ∪ Y) := (isAlphaClosed_iff_alphaBase_union_closed.mp hY).2
    have heq : (alphaBase α Y ∪ acl α) ∪ Y = (alphaBase α Y ∪ Y) ∪ acl α := by
      ext z; simp [or_assoc, or_comm]
    rw [heq]
    exact hcl1.union (isClosed_acl α)

/-- If `f` is a closed arithmetic embedding on `X ∪ Y` with `α ∈ X` and `f α = α`, and
    `nextIndec α ≤ Y`, then `nextIndec α ≤ f[Y]`. -/
private theorem closedArithEmb_preserves_ge_nextIndec {α : O} {X Y : Finset O} {f : O → O}
    (hXY : IsClosed (X ∪ Y)) (hαX : α ∈ X) (hYge : ∀ y ∈ Y, nextIndec α ≤ y)
    (hf : IsClosedArithEmb (X ∪ Y) f) (hfixα : f α = α) :
    ∀ y ∈ Y, nextIndec α ≤ f y := by
  intro y hy
  have hyne : y ≠ 0 := ne_of_gt (lt_of_lt_of_le (indec_pos (nextIndec_isLeast α).1.1) (hYge y hy))
  have hlc_mem : largestComp y ∈ X ∪ Y :=
    hXY.2 y (Finset.mem_union_right X hy) (mem_acl_of_mem_anf (by rw [anf_of_ne_zero hyne]; simp))
  have hlc_ind : Indec (largestComp y) := indec_largestComp hyne
  have hlc_ge : nextIndec α ≤ largestComp y := by
    by_contra hlt
    have hle_α : largestComp y ≤ α := by
      by_contra hgt
      exact not_lt_of_ge (nextIndec_le_of_indec_of_lt hlc_ind (lt_of_not_ge hgt)) (lt_of_not_ge hlt)
    have hlt_y : y < nextIndec α := by
      calc y < nextIndec y := (nextIndec_isLeast y).1.2
        _ = nextIndec (largestComp y) := nextIndec_eq_largestComp hyne
        _ ≤ nextIndec α := nextIndec_mono hle_α
    exact not_lt_of_ge (hYge y hy) hlt_y
  have hlc_gt_α : α < largestComp y := lt_of_lt_of_le (nextIndec_isLeast α).1.2 hlc_ge
  have hflc_ind : Indec (f (largestComp y)) := (hf.map_indec _ hlc_mem).mp hlc_ind
  have hflc_gt_α : α < f (largestComp y) := by
    rw [← hfixα]
    exact hf.strictMono (Finset.mem_union_left Y hαX) hlc_mem hlc_gt_α
  have hflc_ge : nextIndec α ≤ f (largestComp y) :=
    nextIndec_le_of_indec_of_lt hflc_ind hflc_gt_α
  have hflc_le_fy : f (largestComp y) ≤ f y := by
    rcases eq_or_lt_of_le (largestComp_le y) with heq | hlt
    · rw [heq]
    · exact le_of_lt (hf.strictMono hlc_mem (Finset.mem_union_right X hy) hlt)
  exact le_trans hflc_ge hflc_le_fy

/-- Every `α`-isominimal set (for `α < core`) lies inside `core`. -/
theorem alphaIsominimal_subset_core {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) {α : O} (hα : α < core) {Y : Finset O}
    (hY : AlphaIsominimal Q α Y) : ∀ y ∈ Y, y < core := by
  rcases exists_closed_base_mem hY.1 with ⟨X, hαX, hXlt, hXcl, hXYcl⟩
  have hXcore : ∀ x ∈ X, x < core := fun x hx =>
    lt_trans (hXlt x hx) (cs.nextIndec_lt_core hα)
  rcases cs.exists_isominimal_superset hXcore with ⟨Xplus, hXplus, hXXplus⟩
  have hcl_all : IsClosed (Xplus ∪ Y) := by
    have heq : Xplus ∪ Y = Xplus ∪ (X ∪ Y) := by
      ext z; simp only [Finset.mem_union]; tauto
    rw [heq]; exact hXplus.1.union hXYcl
  rcases cs.exists_iso_isominimal (patternOfClosed hQ hcl_all) with ⟨U, hU, ⟨g, hg, himg⟩⟩
  dsimp only [patternOfClosed] at hg himg
  have hg_le : ∀ z ∈ Xplus ∪ Y, g z ≤ z := by
    intro z hz
    have hcov_inv : IsCoveringOn (Q 1) (Q 1) U (finInv (Xplus ∪ Y) g) := by
      refine ⟨(hg.1.inv hcl_all).mono (by rw [himg]) (himg ▸ hg.1.closed_image), fun a ha b hb hab => ?_⟩
      rw [← himg] at ha hb
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
      rw [finInv_apply hg.1.strictMono hu, finInv_apply hg.1.strictMono hv]
      exact (hg.2 u hu v hv).mpr hab
    have hge := cs.isominimal_le_apply hU hcov_inv (g z) (himg ▸ Finset.mem_image_of_mem g hz)
    rwa [finInv_apply hg.1.strictMono hz] at hge
  have hg_fix_Xp : ∀ x ∈ Xplus, g x = x := by
    intro x hx
    have hge := cs.isominimal_le_apply hXplus (hg.mono Finset.subset_union_left hXplus.1).toCovering x hx
    exact le_antisymm (hg_le x (Finset.mem_union_left Y hx)) hge
  have hg_fix_X : ∀ x ∈ X, g x = x := fun x hx => hg_fix_Xp x (hXXplus hx)
  have hZge : ∀ z ∈ Y.image g, nextIndec α ≤ z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    exact closedArithEmb_preserves_ge_nextIndec hXYcl hαX hY.1.1
      (hg.1.mono (Finset.union_subset_union_left hXXplus) hXYcl) (hg_fix_X α hαX) y hy
  have hXY_img : (X ∪ Y).image g = X ∪ Y.image g := by
    rw [Finset.image_union]; congr 1
    ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; rwa [hg_fix_X a ha]
    · intro hx; exact ⟨x, hx, hg_fix_X x hx⟩
  have hZcl : IsAlphaClosed α (Y.image g) :=
    isAlphaClosed_iff_exists_closed.mpr ⟨hZge, X, hXlt,
      hXY_img ▸ (hg.1.mono (Finset.union_subset_union_left hXXplus) hXYcl).closed_image⟩
  have hcov_XY : Covers (relRel Q Y) (relRel Q (Y.image g)) (X ∪ Y) (X ∪ Y.image g) := by
    refine ⟨g, ⟨hg.1.mono (Finset.union_subset_union_left hXXplus) hXYcl,
      fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, hXY_img⟩
    refine ⟨(hg.2 a (Finset.union_subset_union_left hXXplus ha) b
      (Finset.union_subset_union_left hXXplus hb)).mp hq, ?_⟩
    rcases hcond with rfl | haY
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_image_of_mem g haY)
  have hcov_α : AlphaCovers Q α Y (Y.image g) := by
    have hpair := (lemma_3_4_covers hQ hXlt hY.1 hZcl hXYcl
      (hXY_img ▸ (hg.1.mono (Finset.union_subset_union_left hXXplus) hXYcl).closed_image)).mp hcov_XY
    exact ⟨hY.1, hZcl, hpair.1, hpair.2⟩
  have hpw : pwLe (Y.image g) Y :=
    pwLe_of_strictMonoOn_le (hg.1.strictMono.mono (by simp)) rfl
      (fun y hy => hg_le y (Finset.mem_union_right Xplus hy))
  have hYeq : Y.image g = Y := hY.2 (Y.image g) hcov_α hpw
  intro y hy
  rw [← hYeq] at hy
  rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
  exact cs.isominimal_subset_core hU (g y') (himg ▸ Finset.mem_image_of_mem g (Finset.mem_union_right Xplus hy'))

/-- Corollary of `lemma_3_8`: if `Y` is `α`-isominimal, nonempty, and `nextIndec α ∉ Y`,
    then `Y.min'` has a strict `≤₁`-successor in `Y`. -/
private theorem exists_gt_rowOne_min_of_not_mem_nextIndec {Q : Rows} {hQ : presents (· ≤ 1) true Q}
    {α : O} {Y : Finset O} (hY : AlphaIsominimal Q α Y) (hYne : Y.Nonempty)
    (hnot : nextIndec α ∉ Y) :
    ∃ y ∈ Y, Y.min' hYne < y ∧ Q 1 (Y.min' hYne) y := by
  classical
  by_contra hno
  push Not at hno
  let β := Y.min' hYne
  have hβY : β ∈ Y := Finset.min'_mem Y hYne
  have hβ_ind : Indec β := indec_min_of_isAlphaClosed hY.1 hYne
  have hlt : nextIndec α < β := lt_of_le_of_ne (hY.1.1 β hβY) (fun heq => hnot (heq ▸ hβY))
  let X := alphaBase α Y
  have hXY_cl : IsClosed (X ∪ Y) := (isAlphaClosed_iff_alphaBase_union_closed.mp hY.1).2
  let g : O → O := fun c => if c = β then nextIndec α else c
  let h : O → O := extendArith g
  have hg_mono : StrictMonoOn g (indecs (X ∪ Y) : Set O) := by
    intro a ha b hb hab
    have haXY := (Finset.mem_filter.mp ha).1
    have hbXY := (Finset.mem_filter.mp hb).1
    simp only [g]
    split_ifs with haβ hbβ hbβ
    · subst haβ; subst hbβ; exact absurd hab (lt_irrefl _)
    · subst haβ; exact lt_trans hlt hab
    · subst hbβ
      rcases Finset.mem_union.mp haXY with haX | haY
      · exact alphaBase_lt α Y a haX
      · exact absurd hab (not_lt_of_ge (Finset.min'_le Y a haY))
    · exact hab
  have hg_ind : ∀ c ∈ indecs (X ∪ Y), Indec (g c) := fun c hc => by
    simp only [g]
    split_ifs
    · exact (nextIndec_isLeast α).1.1
    · exact (Finset.mem_filter.mp hc).2
  have hh_emb : IsClosedArithEmb (X ∪ Y) h :=
    extendArith_isClosedArithEmb hXY_cl hg_mono hg_ind
  have hg_le : ∀ c ∈ indecs (X ∪ Y), g c ≤ c := fun c _ => by
    by_cases hc : c = β
    · subst hc; simp [g, le_of_lt hlt]
    · simp [g, hc]
  have hh_le : ∀ z ∈ X ∪ Y, h z ≤ z := fun z hz => by
    have hsub : ∀ c ∈ anf z, g c ≤ c := fun c hc =>
      hg_le c (Finset.mem_filter.mpr ⟨hXY_cl.2 z hz (mem_acl_of_mem_anf hc), anf_indec z c hc⟩)
    calc h z = ((anf z).map g).sum := rfl
      _ ≤ (anf z).sum := list_sum_map_le_aux (anf z) hsub
      _ = z := anf_sum z
  have hh_X : ∀ x ∈ X, h x = x := fun x hx => by
    have hsub : ∀ c ∈ anf x, g c = c := fun c hc => by
      simp only [g, if_neg (ne_of_lt (lt_trans (lt_of_le_of_lt (le_of_mem_acl (mem_acl_of_mem_anf hc))
        (alphaBase_lt α Y x hx)) hlt))]
    change ((anf x).map g).sum = x
    rw [List.map_congr_left hsub]
    simpa using anf_sum x
  let Z := Y.image h
  have hZ_ge : ∀ z ∈ Z, nextIndec α ≤ z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    have hβle : β ≤ y := Finset.min'_le Y y hy
    have hhβ : h β = nextIndec α := by simp [h, extendArith_of_indec g hβ_ind, g]
    rcases eq_or_lt_of_le hβle with rfl | hβlt
    · rw [hhβ]
    · exact le_of_lt (hhβ ▸ hh_emb.strictMono (Finset.mem_union_right X hβY) (Finset.mem_union_right X hy) hβlt)
  have hXZ_img : (X ∪ Y).image h = X ∪ Z := by
    rw [Finset.image_union]; congr 1
    ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; rwa [hh_X a ha]
    · intro hx; exact ⟨x, hx, hh_X x hx⟩
  have hZ_cl : IsAlphaClosed α Z :=
    isAlphaClosed_iff_exists_closed.mpr ⟨hZ_ge, X, alphaBase_lt α Y, hXZ_img ▸ hh_emb.closed_image⟩
  have hcov_X : Covers (relRel Q Y) (relRel Q Z) (X ∪ Y) (X ∪ Z) := by
    refine ⟨h, ⟨hh_emb, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, hXZ_img⟩
    rcases hcond with rfl | haY
    · exact ⟨row_reflexive hQ one_pos (by decide) _, Or.inl rfl⟩
    · have hhaZ : h a ∈ Z := Finset.mem_image_of_mem h haY
      rcases eq_or_lt_of_le (presented_row_le hQ (by decide) hq) with rfl | hlt_ab
      · exact ⟨row_reflexive hQ one_pos (by decide) _, Or.inl rfl⟩
      · have ha_ind : Indec a := (limit_indec_of_strict_rowOne hQ hq hlt_ab).1
        have ha_ne : a ≠ β := by
          intro rfl
          have hbY : b ∈ Y := by
            rcases Finset.mem_union.mp hb with hbX | hbY
            · exact absurd (lt_trans hlt hlt_ab) (not_lt_of_ge (le_of_lt (alphaBase_lt α Y b hbX)))
            · exact hbY
          exact hno b hbY hlt_ab hq
        have hha : h a = a := by simp [h, extendArith_of_indec g ha_ind, g, if_neg ha_ne]
        have hle1 : a ≤ h b := by rw [← hha]; exact le_of_lt (hh_emb.strictMono ha hb hlt_ab)
        exact ⟨by rw [hha]; exact rowOne_between hQ (by decide) hle1 (hh_le b hb) hq, Or.inr hhaZ⟩
  have hcov_α : AlphaCovers Q α Y Z := by
    have hpair := (lemma_3_4_covers hQ (alphaBase_lt α Y) hY.1 hZ_cl hXY_cl (hXZ_img ▸ hh_emb.closed_image)).mp hcov_X
    exact ⟨hY.1, hZ_cl, hpair.1, hpair.2⟩
  have hZeq : Z = Y := hY.2 Z hcov_α
    (pwLe_of_strictMonoOn_le (hh_emb.strictMono.mono (by simp)) rfl (fun y hy => hh_le y (Finset.mem_union_right X hy)))
  have hmem : nextIndec α ∈ Y := by
    rw [← hZeq]
    have hhβ : h β = nextIndec α := by simp [h, extendArith_of_indec g hβ_ind, g]
    exact hhβ ▸ Finset.mem_image_of_mem h hβY
  exact hnot hmem

/-- `AlphaCovers` is reflexive on `α`-closed sets. -/
theorem alphaCovers_refl {Q : Rows} {α : O} {Y : Finset O}
    (hY : IsAlphaClosed α Y) : AlphaCovers Q α Y Y := by
  refine ⟨hY, hY, rfl, id, ⟨⟨fun _ _ _ _ h => h, rfl, fun _ _ _ _ _ => rfl, ?_, fun _ _ => Iff.rfl⟩,
    fun _ _ _ _ h => h⟩, Finset.image_id⟩
  rw [Finset.image_id]
  exact (isAlphaClosed_iff_alphaBase_union_closed.mp hY).2

/-- `AlphaCovers` is transitive. -/
theorem alphaCovers_trans {Q : Rows} {α : O} {Y₁ Y₂ Y₃ : Finset O}
    (h12 : AlphaCovers Q α Y₁ Y₂) (h23 : AlphaCovers Q α Y₂ Y₃) :
    AlphaCovers Q α Y₁ Y₃ := by
  refine ⟨h12.1, h23.2.1, h12.2.2.1.trans h23.2.2.1, ?_⟩
  rcases h12.2.2.2 with ⟨f, hf, hf_img⟩
  rcases h23.2.2.2 with ⟨g, hg, hg_img⟩
  rw [← h12.2.2.1] at hf_img
  rw [← h12.2.2.1] at hg hg_img
  refine ⟨g ∘ f, ⟨⟨fun a ha b hb hab => hg.1.strictMono (hf_img ▸ Finset.mem_image_of_mem f ha)
      (hf_img ▸ Finset.mem_image_of_mem f hb) (hf.1.strictMono ha hb hab),
    by simp [hf.1.map_zero, hg.1.map_zero],
    fun a ha b hb hab => by
      simp only [Function.comp_apply]
      rw [hf.1.map_add a ha b hb hab]
      exact hg.1.map_add (f a) (hf_img ▸ Finset.mem_image_of_mem f ha)
        (f b) (hf_img ▸ Finset.mem_image_of_mem f hb)
        (hf.1.map_add a ha b hb hab ▸ hf_img ▸ Finset.mem_image_of_mem f hab),
    by rw [Finset.image_image.symm, hf_img, hg_img]; exact (isAlphaClosed_iff_alphaBase_union_closed.mp h23.2.1).2,
    fun a ha => (hf.1.map_indec a ha).trans (hg.1.map_indec (f a) (hf_img ▸ Finset.mem_image_of_mem f ha))⟩,
    fun a ha b hb hab => hg.2 (f a) (hf_img ▸ Finset.mem_image_of_mem f ha)
      (f b) (hf_img ▸ Finset.mem_image_of_mem f hb) (hf.2 a ha b hb hab)⟩,
    by rw [← Finset.image_image, hf_img, hg_img]⟩

/-- Shared helper: for any closed `X < nextIndec α` and two `α`-closed sets `W₁, W₂` with
    `X ∪ W₁` and `X ∪ W₂` closed, any isomorphisms `e₁, e₂` of `[X : W₁]` and `[X : W₂]`
    onto isominimal sets agree on `X` and map `X` onto the same isominimal set `X*`. -/
private theorem relIso_eq_on_base {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) {α : O} {X W₁ W₂ U₁ U₂ : Finset O} {e₁ e₂ : O → O}
    (hXlt : ∀ x ∈ X, x < nextIndec α) (hXcl : IsClosed X)
    (hW₁ : IsAlphaClosed α W₁) (hW₂ : IsAlphaClosed α W₂)
    (hU₁ : Isominimal Q U₁) (hU₂ : Isominimal Q U₂)
    (he₁ : IsIsoOn (relRel Q W₁) (Q 1) (X ∪ W₁) e₁) (himg₁ : (X ∪ W₁).image e₁ = U₁)
    (he₂ : IsIsoOn (relRel Q W₂) (Q 1) (X ∪ W₂) e₂) (himg₂ : (X ∪ W₂).image e₂ = U₂) :
    Isominimal Q (X.image e₁) ∧ X.image e₁ = X.image e₂ ∧ ∀ x ∈ X, e₁ x = e₂ x := by
  have hX_isom : ∀ {W U : Finset O} {e : O → O},
      IsAlphaClosed α W → Isominimal Q U →
      IsIsoOn (relRel Q W) (Q 1) (X ∪ W) e → (X ∪ W).image e = U →
      Isominimal Q (X.image e) := by
    intro W U e hW hU he himg
    have hU_eq : U = X.image e ∪ W.image e := by rw [← himg, Finset.image_union]
    have hlt_img : ∀ a ∈ X.image e, ∀ b ∈ W.image e, a < b := by
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨w, hw, rfl⟩
      exact he.1.strictMono (Finset.mem_union_left W hx) (Finset.mem_union_right X hw)
        (lt_of_lt_of_le (hXlt x hx) (hW.1 w hw))
    have hno_img : ∀ a ∈ X.image e, ∀ b ∈ W.image e, ¬ Q 1 a b := by
      intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨w, hw, rfl⟩
      have hrel := (he.2 x (Finset.mem_union_left W hx) w (Finset.mem_union_right X hw)).mpr hab
      rcases hrel.2 with rfl | hxW
      · exact not_lt_of_ge (hW.1 x hw) (hXlt x hx)
      · exact not_lt_of_ge (hW.1 x hxW) (hXlt x hx)
    have hXimg_cl : IsClosed (X.image e) := (he.1.mono Finset.subset_union_left hXcl).closed_image
    exact cs.isominimal_left_of_union hlt_img hXimg_cl hno_img (hU_eq ▸ hU)
  have hX1_iso : Isominimal Q (X.image e₁) := hX_isom hW₁ hU₁ he₁ himg₁
  have hX2_iso : Isominimal Q (X.image e₂) := hX_isom hW₂ hU₂ he₂ himg₂
  have hX_iso_12 : Iso (Q 1) (Q 1) (X.image e₁) (X.image e₂) := by
    let inv1 := finInv X e₁
    have hinv1_app : ∀ x ∈ X, inv1 (e₁ x) = x := fun x hx =>
      finInv_apply (he₁.1.strictMono.mono (by simp)) hx
    have hinv1_mem : ∀ a ∈ X.image e₁, inv1 a ∈ X := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩; rwa [hinv1_app x hx]
    have hinv1_emb : IsClosedArithEmb (X.image e₁) inv1 :=
      (he₁.1.mono Finset.subset_union_left hXcl).inv hXcl
    have he2_X : IsClosedArithEmb X e₂ := he₂.1.mono Finset.subset_union_left hXcl
    have hcomp_img : (X.image e₁).image (e₂ ∘ inv1) = X.image e₂ := by
      ext z; simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨a, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, by rw [hinv1_app x hx]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨e₁ x, ⟨x, hx, rfl⟩, by rw [hinv1_app x hx]⟩
    refine ⟨e₂ ∘ inv1, ⟨⟨
      fun a ha b hb hab => he2_X.strictMono (hinv1_mem a ha) (hinv1_mem b hb)
        (hinv1_emb.strictMono ha hb hab),
      by simp [hinv1_emb.map_zero, he2_X.map_zero],
      fun a ha b hb hab => by
        simp only [Function.comp_apply]
        rw [hinv1_emb.map_add a ha b hb hab]
        exact he2_X.map_add _ (hinv1_mem a ha) _ (hinv1_mem b hb)
          (hinv1_emb.map_add a ha b hb hab ▸ hinv1_mem _ hab),
      hcomp_img ▸ hX2_iso.1,
      fun a ha => (hinv1_emb.map_indec a ha).trans (he2_X.map_indec _ (hinv1_mem a ha))⟩,
      fun a ha b hb => by
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
        simp only [Function.comp_apply, hinv1_app x hx, hinv1_app y hy]
        rw [← he₁.2 x (Finset.mem_union_left W₁ hx) y (Finset.mem_union_left W₁ hy),
            ← he₂.2 x (Finset.mem_union_left W₂ hx) y (Finset.mem_union_left W₂ hy)]
        have hxW1 : x ∉ W₁ := fun h => not_lt_of_ge (hW₁.1 x h) (hXlt x hx)
        have hxW2 : x ∉ W₂ := fun h => not_lt_of_ge (hW₂.1 x h) (hXlt x hx)
        simp [relRel, hxW1, hxW2]⟩, hcomp_img⟩
  have hXeq : X.image e₁ = X.image e₂ := cs.isominimal_iso_eq hX1_iso hX2_iso hX_iso_12
  have hpt : ∀ x ∈ X, e₁ x = e₂ x :=
    strictMonoOn_eq_of_image_eq (he₁.1.strictMono.mono (by simp))
      (he₂.1.strictMono.mono (by simp)) hXeq rfl
  exact ⟨hX1_iso, hXeq, hpt⟩

/-- Theorem 3.9(2): For `α < core` and any `α`-closed `Y`, the `α`-coverings of `Y` have a
    `≤_pw`-least element `Z₀`, which is `α`-isomorphic to `Y` and `α`-isominimal. -/
theorem theorem_3_9_2 {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) {α : O} (hα : α < core) {Y : Finset O}
    (hY : IsAlphaClosed α Y) :
    ∃ Z₀ : Finset O, AlphaIso Q α Y Z₀ ∧ AlphaIsominimal Q α Z₀ ∧
      ∀ Z, AlphaCovers Q α Y Z → pwLe Z₀ Z := by
  classical
  let X := alphaBase α Y ∪ acl α
  have hαX : α ∈ X := Finset.mem_union_right _ (self_mem_acl α)
  have hXlt : ∀ x ∈ X, x < nextIndec α := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact alphaBase_lt α Y x hx1
    · exact lt_of_le_of_lt (le_of_mem_acl hx2) (nextIndec_isLeast α).1.2
  have hXcl : IsClosed X := (alphaBase_closed α Y).union (isClosed_acl α)
  have hXZcl : ∀ {Z : Finset O}, AlphaCovers Q α Y Z → IsClosed (X ∪ Z) := by
    intro Z hcov
    have hclZ : IsClosed (alphaBase α Z ∪ Z) := (isAlphaClosed_iff_alphaBase_union_closed.mp hcov.2.1).2
    have heq : X ∪ Z = (alphaBase α Z ∪ Z) ∪ acl α := by
      simp only [X, hcov.2.2.1]; ext z; simp [or_assoc, or_comm]
    rw [heq]; exact hclZ.union (isClosed_acl α)
  have hXYcl : IsClosed (X ∪ Y) := hXZcl (alphaCovers_refl hY)
  rcases cs.exists_iso_isominimal (relPattern hQ hXYcl) with ⟨UY, hUY, ⟨e, he, he_img⟩⟩
  dsimp only [relPattern] at he he_img
  -- Helper: from `hcov : AlphaCovers Q α Y Z` and `f : Iso [X : Z'] U` with `Z ⊆ Z'`,
  -- we get `c : X ∪ Y → X ∪ Z` covering `[X : Y]` to `[X : Z]` and `∀ y ∈ Y, e y ≤ f (c y)`.
  have hbound : ∀ {Z Z' U : Finset O} {f : O → O},
      (hcov : AlphaCovers Q α Y Z) → (hZ' : IsAlphaClosed α Z') →
      (hXZ' : IsClosed (X ∪ Z')) → (hsub : Z ⊆ Z') →
      (hU : Isominimal Q U) →
      (hf : IsIsoOn (relRel Q Z') (Q 1) (X ∪ Z') f) → ((X ∪ Z').image f = U) →
      ∃ c : O → O, IsCoveringOn (relRel Q Y) (relRel Q Z) (X ∪ Y) c ∧
        (X ∪ Y).image c = X ∪ Z ∧ (∀ x ∈ X, c x = x) ∧ Y.image c = Z ∧
        (∀ y ∈ Y, e y ≤ f (c y)) := by
    intro Z Z' U f hcov hZ' hXZ' hsub hU hf hf_img
    have hcov_X : Covers (relRel Q Y) (relRel Q Z) (X ∪ Y) (X ∪ Z) :=
      (lemma_3_4_covers hQ hXlt hY hcov.2.1 hXYcl (hXZcl hcov)).mpr ⟨hcov.2.2.1, hcov.2.2.2⟩
    rcases hcov_X with ⟨c, hc, hc_img⟩
    have hlt_Y : ∀ x ∈ X, ∀ y ∈ Y, x < y := fun x hx y hy => lt_of_lt_of_le (hXlt x hx) (hY.1 y hy)
    have hlt_Z : ∀ x ∈ X, ∀ z ∈ Z, x < z := fun x hx z hz => lt_of_lt_of_le (hXlt x hx) (hcov.2.1.1 z hz)
    rcases strictMonoOn_fixes_left_of_union hlt_Y hlt_Z hc.1.strictMono hc_img with ⟨hcfix, hcYimg⟩
    -- Build covering `f ∘ c ∘ finInv (X ∪ Y) e` on `UY`
    let invE := finInv (X ∪ Y) e
    have hinvE_emb : IsClosedArithEmb UY invE := by
      have := he.1.inv hXYcl; rwa [he_img] at this
    have hsub_XZ : X ∪ Z ⊆ X ∪ Z' := Finset.union_subset_union_right hsub
    have hcov_UY : IsCoveringOn (Q 1) (Q 1) UY (fun u => f (c (invE u))) := by
      have hmem_inv : ∀ u ∈ UY, invE u ∈ X ∪ Y := by
        intro u hu
        rw [← he_img] at hu
        rcases Finset.mem_image.mp hu with ⟨a, ha, rfl⟩
        change finInv (X ∪ Y) e (e a) ∈ X ∪ Y
        rwa [finInv_apply he.1.strictMono ha]
      have hmem_c : ∀ u ∈ UY, c (invE u) ∈ X ∪ Z := fun u hu =>
        hc_img ▸ Finset.mem_image_of_mem c (hmem_inv u hu)
      have hfc_emb : IsClosedArithEmb UY (fun u => f (c (invE u))) := by
        have hcomp_c : IsClosedArithEmb UY (c ∘ invE) :=
          ⟨fun a ha b hb hab => hc.1.strictMono (hmem_inv a ha) (hmem_inv b hb) (hinvE_emb.strictMono ha hb hab),
           by simp only [Function.comp_apply, hinvE_emb.map_zero, hc.1.map_zero],
           fun a ha b hb hab => by
             simp only [Function.comp_apply]
             rw [hinvE_emb.map_add a ha b hb hab]
             exact hc.1.map_add _ (hmem_inv a ha) _ (hmem_inv b hb)
               (hinvE_emb.map_add a ha b hb hab ▸ hmem_inv _ hab),
           by
             have himg_eq : UY.image (c ∘ invE) = X ∪ Z := by
               ext z; simp only [Finset.mem_image, Function.comp_apply]
               rw [← hc_img, Finset.mem_image]
               constructor
               · rintro ⟨u, hu, rfl⟩; exact ⟨invE u, hmem_inv u hu, rfl⟩
               · rintro ⟨a, ha, rfl⟩
                 exact ⟨e a, he_img ▸ Finset.mem_image_of_mem e ha,
                   by change c (finInv (X ∪ Y) e (e a)) = c a; rw [finInv_apply he.1.strictMono ha]⟩
             rw [himg_eq]; exact hXZcl hcov,
           fun a ha => (hinvE_emb.map_indec a ha).trans (hc.1.map_indec _ (hmem_inv a ha))⟩
        refine ⟨fun a ha b hb hab => hf.1.strictMono (hsub_XZ (hmem_c a ha)) (hsub_XZ (hmem_c b hb))
            (hcomp_c.strictMono ha hb hab),
          by simp only [hinvE_emb.map_zero, hc.1.map_zero, hf.1.map_zero],
          fun a ha b hb hab => by
            have hadd_c := hcomp_c.map_add a ha b hb hab
            dsimp only [Function.comp_apply] at hadd_c
            rw [hadd_c]
            exact hf.1.map_add _ (hsub_XZ (hmem_c a ha)) _ (hsub_XZ (hmem_c b hb))
              (hadd_c ▸ hsub_XZ (hmem_c _ hab)),
          ?_,
          fun a ha => (hcomp_c.map_indec a ha).trans (hf.1.map_indec _ (hsub_XZ (hmem_c a ha)))⟩
        have himg_f : UY.image (fun u => f (c (invE u))) = (X ∪ Z).image f := by
          ext z; simp only [Finset.mem_image]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨c (invE u), hmem_c u hu, rfl⟩
          · rintro ⟨w, hw, rfl⟩
            rw [← hc_img] at hw
            rcases Finset.mem_image.mp hw with ⟨a, ha, rfl⟩
            exact ⟨e a, he_img ▸ Finset.mem_image_of_mem e ha,
              by change f (c (finInv (X ∪ Y) e (e a))) = f (c a); rw [finInv_apply he.1.strictMono ha]⟩
        rw [himg_f]
        exact (hf.1.mono hsub_XZ (hXZcl hcov)).closed_image
      refine ⟨hfc_emb, fun a ha b hb hab => ?_⟩
      rw [← he_img] at ha hb
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
      change Q 1 (f (c (finInv (X ∪ Y) e (e u)))) (f (c (finInv (X ∪ Y) e (e v))))
      rw [finInv_apply he.1.strictMono hu, finInv_apply he.1.strictMono hv]
      have hrelY : relRel Q Y u v := (he.2 u hu v hv).mpr hab
      have hrelZ : relRel Q Z (c u) (c v) := hc.2 u hu v hv hrelY
      have hrelZ' : relRel Q Z' (c u) (c v) :=
        ⟨hrelZ.1, hrelZ.2.imp id (fun h => hsub h)⟩
      exact (hf.2 (c u) (hsub_XZ (hc_img ▸ Finset.mem_image_of_mem c hu))
        (c v) (hsub_XZ (hc_img ▸ Finset.mem_image_of_mem c hv))).mp hrelZ'
    refine ⟨c, hc, hc_img, hcfix, hcYimg, fun y hy => ?_⟩
    have hge := cs.isominimal_le_apply hUY hcov_UY (e y) (he_img ▸ Finset.mem_image_of_mem e (Finset.mem_union_right X hy))
    change e y ≤ f (c (finInv (X ∪ Y) e (e y))) at hge
    rwa [finInv_apply he.1.strictMono (Finset.mem_union_right X hy)] at hge
  -- Claim 1: Downward directedness of `AlphaCovers Q α Y` (within `core`) under `pwLe`.
  have hXcore : ∀ x ∈ X, x < core := fun x hx => lt_trans (hXlt x hx) (cs.nextIndec_lt_core hα)
  have hdir : ∀ Z₁ Z₂, AlphaCovers Q α Y Z₁ → (∀ z ∈ Z₁, z < core) →
      AlphaCovers Q α Y Z₂ → (∀ z ∈ Z₂, z < core) →
      ∃ W, AlphaCovers Q α Y W ∧ (∀ w ∈ W, w < core) ∧ pwLe W Z₁ ∧ pwLe W Z₂ := by
    intro Z₁ Z₂ hcov₁ hZ₁c hcov₂ hZ₂c
    have hZ12 : IsAlphaClosed α (Z₁ ∪ Z₂) := isAlphaClosed_union hcov₁.2.1 hcov₂.2.1
    have hXZ12 : IsClosed (X ∪ (Z₁ ∪ Z₂)) := by
      have heq : X ∪ (Z₁ ∪ Z₂) = (X ∪ Z₁) ∪ (X ∪ Z₂) := by ext z; simp [or_assoc, or_comm, or_left_comm]
      rw [heq]; exact (hXZcl hcov₁).union (hXZcl hcov₂)
    rcases cs.exists_iso_isominimal (relPattern hQ hXZ12) with ⟨U12, hU12, ⟨f, hf, hf_img⟩⟩
    dsimp only [relPattern] at hf hf_img
    have ⟨_, _, hfe_X⟩ := relIso_eq_on_base cs hXlt hXcl hY hZ12 hUY hU12 he he_img hf hf_img
    rcases hbound hcov₁ hZ12 hXZ12 Finset.subset_union_left hU12 hf hf_img with
      ⟨c₁, hc₁, hc₁_img, _, hc₁Y, hle₁⟩
    rcases hbound hcov₂ hZ12 hXZ12 Finset.subset_union_right hU12 hf hf_img with
      ⟨c₂, hc₂, hc₂_img, _, hc₂Y, hle₂⟩
    -- Invert `f` on `U12` as a covering of `U12` and extend to `U12 ∪ UY`
    let invF := finInv (X ∪ (Z₁ ∪ Z₂)) f
    have hcov_invF : IsCoveringOn (Q 1) (Q 1) U12 invF := by
      have hinvF_emb : IsClosedArithEmb U12 invF := by
        have := hf.1.inv hXZ12; rwa [hf_img] at this
      refine ⟨hinvF_emb, fun a ha b hb hab => ?_⟩
      rw [← hf_img] at ha hb
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
      change Q 1 (finInv (X ∪ (Z₁ ∪ Z₂)) f (f u)) (finInv (X ∪ (Z₁ ∪ Z₂)) f (f v))
      rw [finInv_apply hf.1.strictMono hu, finInv_apply hf.1.strictMono hv]
      exact ((hf.2 u hu v hv).mpr hab).1
    have hinvF_core : ∀ a ∈ U12, invF a < core := by
      intro a ha
      rw [← hf_img] at ha
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      change finInv (X ∪ (Z₁ ∪ Z₂)) f (f u) < core
      rw [finInv_apply hf.1.strictMono hu]
      rcases Finset.mem_union.mp hu with huX | huZ
      · exact hXcore u huX
      · rcases Finset.mem_union.mp huZ with hu1 | hu2
        · exact hZ₁c u hu1
        · exact hZ₂c u hu2
    rcases cs.covering_extend hU12 (cs.isominimal_union hU12 hUY) Finset.subset_union_left hcov_invF hinvF_core with
      ⟨h, hh_cov, hh_ext, hh_core⟩
    have hhe_X : ∀ x ∈ X, h (e x) = x := by
      intro x hx
      rw [hfe_X x hx, hh_ext (f x) (hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_union_left _ hx))]
      exact finInv_apply hf.1.strictMono (Finset.mem_union_left _ hx)
    have hhe_emb : IsClosedArithEmb (X ∪ Y) (h ∘ e) := by
      have hUY_sub : UY ⊆ U12 ∪ UY := Finset.subset_union_right
      have hmem_e : ∀ a ∈ X ∪ Y, e a ∈ U12 ∪ UY := fun a ha =>
        hUY_sub (he_img ▸ Finset.mem_image_of_mem e ha)
      refine ⟨fun a ha b hb hab => hh_cov.1.strictMono (hmem_e a ha) (hmem_e b hb) (he.1.strictMono ha hb hab),
        by simp [he.1.map_zero, hh_cov.1.map_zero],
        fun a ha b hb hab => by
          simp only [Function.comp_apply]
          rw [he.1.map_add a ha b hb hab]
          exact hh_cov.1.map_add _ (hmem_e a ha) _ (hmem_e b hb)
            (he.1.map_add a ha b hb hab ▸ hmem_e _ hab),
        by
          have : (X ∪ Y).image (h ∘ e) = UY.image h := by
            rw [← he_img, ← Finset.image_image]
          rw [this]; exact (hh_cov.1.mono hUY_sub hUY.1).closed_image,
        fun a ha => (he.1.map_indec a ha).trans (hh_cov.1.map_indec _ (hmem_e a ha))⟩
    let W := Y.image (h ∘ e)
    have hWge : ∀ w ∈ W, nextIndec α ≤ w := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      exact closedArithEmb_preserves_ge_nextIndec hXYcl hαX hY.1 hhe_emb (hhe_X α hαX) y hy
    have hXW_img : (X ∪ Y).image (h ∘ e) = X ∪ W := by
      rw [Finset.image_union]; congr 1
      ext x; simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [hhe_X a ha]
      · intro hx; exact ⟨x, hx, hhe_X x hx⟩
    have hWcl : IsAlphaClosed α W :=
      isAlphaClosed_iff_exists_closed.mpr ⟨hWge, X, hXlt, hXW_img ▸ hhe_emb.closed_image⟩
    have hcov_W_X : Covers (relRel Q Y) (relRel Q W) (X ∪ Y) (X ∪ W) := by
      refine ⟨h ∘ e, ⟨hhe_emb, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, hXW_img⟩
      have hq_e : Q 1 (e a) (e b) := (he.2 a ha b hb).mp ⟨hq, hcond⟩
      have hq_h : Q 1 (h (e a)) (h (e b)) :=
        hh_cov.2 (e a) (Finset.mem_union_right U12 (he_img ▸ Finset.mem_image_of_mem e ha))
          (e b) (Finset.mem_union_right U12 (he_img ▸ Finset.mem_image_of_mem e hb)) hq_e
      refine ⟨hq_h, ?_⟩
      rcases hcond with rfl | haY
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_image_of_mem (h ∘ e) haY)
    have hcov_W : AlphaCovers Q α Y W := by
      have hpair := (lemma_3_4_covers hQ hXlt hY hWcl hXYcl (hXW_img ▸ hhe_emb.closed_image)).mp hcov_W_X
      exact ⟨hY, hWcl, hpair.1, hpair.2⟩
    have hpw_of : ∀ {Z : Finset O} {c : O → O}, Z ⊆ Z₁ ∪ Z₂ →
        StrictMonoOn c (Y : Set O) → Y.image c = Z → (∀ y ∈ Y, e y ≤ f (c y)) → pwLe W Z := by
      intro Z c hZsub hcmono hcY hle
      let g := fun z => h (e (finInv Y c z))
      have hg_mono : StrictMonoOn g (Z : Set O) := by
        intro u hu v hv huv
        have hinv_u : finInv Y c u ∈ Y := by
          rw [← hcY] at hu; rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
          rwa [finInv_apply hcmono hy]
        have hinv_v : finInv Y c v ∈ Y := by
          rw [← hcY] at hv; rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
          rwa [finInv_apply hcmono hy]
        exact hhe_emb.strictMono (Finset.mem_union_right X hinv_u) (Finset.mem_union_right X hinv_v)
          ((finInv_strictMonoOn hcmono) (hcY ▸ hu) (hcY ▸ hv) huv)
      have hg_img : Z.image g = W := by
        ext w; simp only [Finset.mem_image, W, g, Function.comp_apply]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [← hcY] at hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          exact ⟨y, hy, by rw [finInv_apply hcmono hy]⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨c y, hcY ▸ Finset.mem_image_of_mem c hy, by rw [finInv_apply hcmono hy]⟩
      refine pwLe_of_strictMonoOn_le hg_mono hg_img (fun z hz => ?_)
      rw [← hcY] at hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      simp only [g, finInv_apply hcmono hy]
      have hcy_mem : c y ∈ X ∪ (Z₁ ∪ Z₂) := Finset.mem_union_right X (hZsub (hcY ▸ Finset.mem_image_of_mem c hy))
      have hfcy_U12 : f (c y) ∈ U12 := hf_img ▸ Finset.mem_image_of_mem f hcy_mem
      have hey_UY : e y ∈ UY := he_img ▸ Finset.mem_image_of_mem e (Finset.mem_union_right X hy)
      have hle_h : h (e y) ≤ h (f (c y)) := by
        rcases eq_or_lt_of_le (hle y hy) with heq | hlt
        · rw [heq]
        · exact le_of_lt (hh_cov.1.strictMono (Finset.mem_union_right U12 hey_UY)
            (Finset.mem_union_left UY hfcy_U12) hlt)
      rw [hh_ext (f (c y)) hfcy_U12] at hle_h
      dsimp only [invF] at hle_h
      rwa [finInv_apply hf.1.strictMono hcy_mem] at hle_h
    have hWcore : ∀ w ∈ W, w < core := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      exact hh_core (e y) (Finset.mem_union_right U12 (he_img ▸ Finset.mem_image_of_mem e (Finset.mem_union_right X hy)))
    exact ⟨W, hcov_W, hWcore,
      hpw_of Finset.subset_union_left (hc₁.1.strictMono.mono (by simp)) hc₁Y hle₁,
      hpw_of Finset.subset_union_right (hc₂.1.strictMono.mono (by simp)) hc₂Y hle₂⟩
  -- Claim 2: Finite coinitial subset `Z'_set` of `α`-coverings of `Y`.
  rcases cs.exists_isominimal_superset hXcore with ⟨Xplus, hXplus, hXXplus⟩
  let Z'_set : Set (Finset O) := { Z | AlphaCovers Q α Y Z ∧ Isominimal Q (Xplus ∪ Z) }
  have hcoinit : ∀ Z, AlphaCovers Q α Y Z → ∃ Z' ∈ Z'_set, pwLe Z' Z := by
    intro Z hcovZ
    have hXZ : IsClosed (X ∪ Z) := hXZcl hcovZ
    have hcl_all : IsClosed (Xplus ∪ Z) := by
      have heq : Xplus ∪ Z = Xplus ∪ (X ∪ Z) := by ext z; simp only [Finset.mem_union]; tauto
      rw [heq]; exact hXplus.1.union hXZ
    rcases cs.exists_iso_isominimal (patternOfClosed hQ hcl_all) with ⟨U, hU, ⟨g, hg, himg⟩⟩
    dsimp only [patternOfClosed] at hg himg
    have hg_le : ∀ z ∈ Xplus ∪ Z, g z ≤ z := by
      intro z hz
      have hcov_inv : IsCoveringOn (Q 1) (Q 1) U (finInv (Xplus ∪ Z) g) := by
        refine ⟨(hg.1.inv hcl_all).mono (by rw [himg]) (himg ▸ hg.1.closed_image), fun a ha b hb hab => ?_⟩
        rw [← himg] at ha hb
        rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
        rw [finInv_apply hg.1.strictMono hu, finInv_apply hg.1.strictMono hv]
        exact (hg.2 u hu v hv).mpr hab
      have hge := cs.isominimal_le_apply hU hcov_inv (g z) (himg ▸ Finset.mem_image_of_mem g hz)
      rwa [finInv_apply hg.1.strictMono hz] at hge
    have hg_fix_Xp : ∀ x ∈ Xplus, g x = x := fun x hx =>
      le_antisymm (hg_le x (Finset.mem_union_left Z hx))
        (cs.isominimal_le_apply hXplus (hg.mono Finset.subset_union_left hXplus.1).toCovering x hx)
    have hg_fix_X : ∀ x ∈ X, g x = x := fun x hx => hg_fix_Xp x (hXXplus hx)
    let Z' := Z.image g
    have hZ'ge : ∀ z ∈ Z', nextIndec α ≤ z := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
      exact closedArithEmb_preserves_ge_nextIndec hXZ hαX hcovZ.2.1.1
        (hg.1.mono (Finset.union_subset_union_left hXXplus) hXZ) (hg_fix_X α hαX) w hw
    have hXZ'_img : (X ∪ Z).image g = X ∪ Z' := by
      rw [Finset.image_union]; congr 1
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [hg_fix_X a ha]
      · intro hx; exact ⟨x, hx, hg_fix_X x hx⟩
    have hZ'cl : IsAlphaClosed α Z' :=
      isAlphaClosed_iff_exists_closed.mpr ⟨hZ'ge, X, hXlt,
        hXZ'_img ▸ (hg.1.mono (Finset.union_subset_union_left hXXplus) hXZ).closed_image⟩
    have hcov_ZZ'_X : Covers (relRel Q Z) (relRel Q Z') (X ∪ Z) (X ∪ Z') := by
      refine ⟨g, ⟨hg.1.mono (Finset.union_subset_union_left hXXplus) hXZ,
        fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, hXZ'_img⟩
      refine ⟨(hg.2 a (Finset.union_subset_union_left hXXplus ha) b
        (Finset.union_subset_union_left hXXplus hb)).mp hq, ?_⟩
      rcases hcond with rfl | haZ
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_image_of_mem g haZ)
    have hcov_ZZ' : AlphaCovers Q α Z Z' := by
      have hpair := (lemma_3_4_covers hQ hXlt hcovZ.2.1 hZ'cl hXZ
        (hXZ'_img ▸ (hg.1.mono (Finset.union_subset_union_left hXXplus) hXZ).closed_image)).mp hcov_ZZ'_X
      exact ⟨hcovZ.2.1, hZ'cl, hpair.1, hpair.2⟩
    have hXpZ'_eq : Xplus ∪ Z' = U := by
      rw [← himg, Finset.image_union]
      congr 1
      ext x; simp only [Finset.mem_image]
      constructor
      · intro hx; exact ⟨x, hx, hg_fix_Xp x hx⟩
      · rintro ⟨a, ha, rfl⟩; rwa [hg_fix_Xp a ha]
    refine ⟨Z', ⟨alphaCovers_trans hcovZ hcov_ZZ', hXpZ'_eq ▸ hU⟩,
      pwLe_of_strictMonoOn_le (hg.1.strictMono.mono (by simp)) rfl
        (fun z hz => hg_le z (Finset.mem_union_right Xplus hz))⟩
  have hZ'_fin : Z'_set.Finite := by
    let S_iso := { U : Finset O | Isominimal Q U ∧ U.card ≤ Xplus.card + Y.card }
    have hS_fin : S_iso.Finite := isominimal_card_le_finite cs (Xplus.card + Y.card)
    have hsub : Z'_set ⊆ ⋃ U ∈ S_iso, (U.powerset : Set (Finset O)) := by
      intro Z ⟨hcovZ, hUZ⟩
      have hcardZ : Z.card = Y.card := by
        rcases hcovZ.2.2.2 with ⟨c, hc, hc_img⟩
        have hlt_Y : ∀ x ∈ alphaBase α Y, ∀ y ∈ Y, x < y :=
          fun x hx y hy => lt_of_lt_of_le (alphaBase_lt α Y x hx) (hY.1 y hy)
        have hlt_Z : ∀ x ∈ alphaBase α Y, ∀ z ∈ Z, x < z :=
          fun x hx z hz => lt_of_lt_of_le (alphaBase_lt α Y x hx) (hcovZ.2.1.1 z hz)
        rw [← hcovZ.2.2.1] at hc_img
        have hcY := (strictMonoOn_fixes_left_of_union hlt_Y hlt_Z hc.1.strictMono hc_img).2
        rw [← hcY]
        exact Finset.card_image_of_injOn (hc.1.strictMono.mono (by simp)).injOn
      have hcardU : (Xplus ∪ Z).card ≤ Xplus.card + Y.card :=
        (Finset.card_union_le Xplus Z).trans (by rw [hcardZ])
      exact Set.mem_biUnion (show Xplus ∪ Z ∈ S_iso from ⟨hUZ, hcardU⟩)
        (Finset.mem_coe.mpr (Finset.mem_powerset.mpr Finset.subset_union_right))
    exact (hS_fin.biUnion fun U _ => U.powerset.finite_toSet).subset hsub
  -- Build a common lower bound `Z₀` for `Z'_fin`, hence least element of all `α`-coverings of `Y`.
  have hZ'_ne : Z'_set.Nonempty := by
    rcases hcoinit Y (alphaCovers_refl hY) with ⟨Z', hZ', _⟩
    exact ⟨Z', hZ'⟩
  have hlb_fin : ∀ s : Finset (Finset O), s.Nonempty →
      (∀ Z ∈ s, AlphaCovers Q α Y Z ∧ ∀ z ∈ Z, z < core) →
      ∃ W, AlphaCovers Q α Y W ∧ (∀ w ∈ W, w < core) ∧ ∀ Z ∈ s, pwLe W Z := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | @insert A s hA ih =>
      intro _ hall
      by_cases hs : s.Nonempty
      · rcases ih hs (fun Z hZ => hall Z (Finset.mem_insert_of_mem hZ)) with ⟨W₁, hW₁, hW₁c, hle₁⟩
        have hA' := hall A (Finset.mem_insert_self A s)
        rcases hdir A W₁ hA'.1 hA'.2 hW₁ hW₁c with ⟨W, hW, hWc, hWA, hWW₁⟩
        refine ⟨W, hW, hWc, fun Z hZ => ?_⟩
        rcases Finset.mem_insert.mp hZ with rfl | hZs
        · exact hWA
        · exact pwLe_trans hWW₁ (hle₁ Z hZs)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        have hA' := hall A (Finset.mem_insert_self A ∅)
        exact ⟨A, hA'.1, hA'.2, fun Z hZ => by
          rw [Finset.mem_singleton.mp hZ]; exact pwLe_refl A⟩
  rcases hlb_fin hZ'_fin.toFinset (by rcases hZ'_ne with ⟨Z', hZ'⟩; exact ⟨Z', hZ'_fin.mem_toFinset.mpr hZ'⟩)
    (fun Z hZ =>
      have hZ' := hZ'_fin.mem_toFinset.mp hZ
      ⟨hZ'.1, fun z hz => cs.isominimal_subset_core hZ'.2 z (Finset.mem_union_right Xplus hz)⟩) with
    ⟨Z₀, hcov₀, hZ₀_core, hlb₀⟩
  have hmin₀ : ∀ Z, AlphaCovers Q α Y Z → pwLe Z₀ Z := by
    intro Z hcovZ
    rcases hcoinit Z hcovZ with ⟨Z', hZ', hZ'Z⟩
    exact pwLe_trans (hlb₀ Z' (hZ'_fin.mem_toFinset.mpr hZ')) hZ'Z
  have hZ₀_isom : AlphaIsominimal Q α Z₀ :=
    ⟨hcov₀.2.1, fun Z hcovZ hpw => pwLe_antisymm hpw (hmin₀ Z (alphaCovers_trans hcov₀ hcovZ))⟩
  -- Finally, show `AlphaIso Q α Y Z₀`.
  have hZ₀_iso : AlphaIso Q α Y Z₀ := by
    have hXZ₀ : IsClosed (X ∪ Z₀) := hXZcl hcov₀
    rcases cs.exists_iso_isominimal (relPattern hQ hXZ₀) with ⟨U₀, hU₀, ⟨f, hf, hf_img⟩⟩
    dsimp only [relPattern] at hf hf_img
    have ⟨_, _, hfe_X⟩ := relIso_eq_on_base cs hXlt hXcl hY hcov₀.2.1 hUY hU₀ he he_img hf hf_img
    rcases hbound hcov₀ hcov₀.2.1 hXZ₀ (Finset.Subset.refl Z₀) hU₀ hf hf_img with
      ⟨c₀, hc₀, hc₀_img, hc₀_fix, hc₀Y, hle₀⟩
    let invF := finInv (X ∪ Z₀) f
    have hcov_invF : IsCoveringOn (Q 1) (Q 1) U₀ invF := by
      have hinvF_emb : IsClosedArithEmb U₀ invF := by
        have := hf.1.inv hXZ₀; rwa [hf_img] at this
      refine ⟨hinvF_emb, fun a ha b hb hab => ?_⟩
      rw [← hf_img] at ha hb
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
      change Q 1 (finInv (X ∪ Z₀) f (f u)) (finInv (X ∪ Z₀) f (f v))
      rw [finInv_apply hf.1.strictMono hu, finInv_apply hf.1.strictMono hv]
      exact ((hf.2 u hu v hv).mpr hab).1
    have hinvF_core : ∀ a ∈ U₀, invF a < core := by
      intro a ha
      rw [← hf_img] at ha
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      change finInv (X ∪ Z₀) f (f u) < core
      rw [finInv_apply hf.1.strictMono hu]
      rcases Finset.mem_union.mp hu with huX | huZ
      · exact hXcore u huX
      · exact hZ₀_core u huZ
    rcases cs.covering_extend hU₀ (cs.isominimal_union hU₀ hUY) Finset.subset_union_left hcov_invF hinvF_core with
      ⟨h, hh_cov, hh_ext, _⟩
    have hhe_X : ∀ x ∈ X, h (e x) = x := by
      intro x hx
      rw [hfe_X x hx, hh_ext (f x) (hf_img ▸ Finset.mem_image_of_mem f (Finset.mem_union_left _ hx))]
      exact finInv_apply hf.1.strictMono (Finset.mem_union_left _ hx)
    have hhe_emb : IsClosedArithEmb (X ∪ Y) (h ∘ e) := by
      have hUY_sub : UY ⊆ U₀ ∪ UY := Finset.subset_union_right
      have hmem_e : ∀ a ∈ X ∪ Y, e a ∈ U₀ ∪ UY := fun a ha =>
        hUY_sub (he_img ▸ Finset.mem_image_of_mem e ha)
      refine ⟨fun a ha b hb hab => hh_cov.1.strictMono (hmem_e a ha) (hmem_e b hb) (he.1.strictMono ha hb hab),
        by simp [he.1.map_zero, hh_cov.1.map_zero],
        fun a ha b hb hab => by
          simp only [Function.comp_apply]
          rw [he.1.map_add a ha b hb hab]
          exact hh_cov.1.map_add _ (hmem_e a ha) _ (hmem_e b hb)
            (he.1.map_add a ha b hb hab ▸ hmem_e _ hab),
        by
          have : (X ∪ Y).image (h ∘ e) = UY.image h := by rw [← he_img, ← Finset.image_image]
          rw [this]; exact (hh_cov.1.mono hUY_sub hUY.1).closed_image,
        fun a ha => (he.1.map_indec a ha).trans (hh_cov.1.map_indec _ (hmem_e a ha))⟩
    let W := Y.image (h ∘ e)
    have hWge : ∀ w ∈ W, nextIndec α ≤ w := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      exact closedArithEmb_preserves_ge_nextIndec hXYcl hαX hY.1 hhe_emb (hhe_X α hαX) y hy
    have hXW_img : (X ∪ Y).image (h ∘ e) = X ∪ W := by
      rw [Finset.image_union]; congr 1
      ext x; simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [hhe_X a ha]
      · intro hx; exact ⟨x, hx, hhe_X x hx⟩
    have hWcl : IsAlphaClosed α W :=
      isAlphaClosed_iff_exists_closed.mpr ⟨hWge, X, hXlt, hXW_img ▸ hhe_emb.closed_image⟩
    have hcov_W_X : Covers (relRel Q Y) (relRel Q W) (X ∪ Y) (X ∪ W) := by
      refine ⟨h ∘ e, ⟨hhe_emb, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, hXW_img⟩
      have hq_e : Q 1 (e a) (e b) := (he.2 a ha b hb).mp ⟨hq, hcond⟩
      have hq_h : Q 1 (h (e a)) (h (e b)) :=
        hh_cov.2 (e a) (Finset.mem_union_right U₀ (he_img ▸ Finset.mem_image_of_mem e ha))
          (e b) (Finset.mem_union_right U₀ (he_img ▸ Finset.mem_image_of_mem e hb)) hq_e
      refine ⟨hq_h, ?_⟩
      rcases hcond with rfl | haY
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_image_of_mem (h ∘ e) haY)
    have hcov_W : AlphaCovers Q α Y W := by
      have hpair := (lemma_3_4_covers hQ hXlt hY hWcl hXYcl (hXW_img ▸ hhe_emb.closed_image)).mp hcov_W_X
      exact ⟨hY, hWcl, hpair.1, hpair.2⟩
    have hhe_le_c₀ : ∀ y ∈ Y, h (e y) ≤ c₀ y := by
      intro y hy
      have hcy_mem : c₀ y ∈ X ∪ Z₀ := Finset.mem_union_right X (hc₀Y ▸ Finset.mem_image_of_mem c₀ hy)
      have hfcy_U₀ : f (c₀ y) ∈ U₀ := hf_img ▸ Finset.mem_image_of_mem f hcy_mem
      have hey_UY : e y ∈ UY := he_img ▸ Finset.mem_image_of_mem e (Finset.mem_union_right X hy)
      have hle_h : h (e y) ≤ h (f (c₀ y)) := by
        rcases eq_or_lt_of_le (hle₀ y hy) with heq | hlt
        · rw [heq]
        · exact le_of_lt (hh_cov.1.strictMono (Finset.mem_union_right U₀ hey_UY)
            (Finset.mem_union_left UY hfcy_U₀) hlt)
      rw [hh_ext (f (c₀ y)) hfcy_U₀] at hle_h
      dsimp only [invF] at hle_h
      rwa [finInv_apply hf.1.strictMono hcy_mem] at hle_h
    have hpw_WZ₀ : pwLe W Z₀ := by
      let g := fun z => h (e (finInv Y c₀ z))
      have hc₀mono : StrictMonoOn c₀ (Y : Set O) := hc₀.1.strictMono.mono (by simp)
      refine pwLe_of_strictMonoOn_le (f := g)
        (fun u hu v hv huv => by
          have hu' : finInv Y c₀ u ∈ Y := by
            rw [← hc₀Y] at hu; rcases Finset.mem_image.mp hu with ⟨y, hy, rfl⟩
            rwa [finInv_apply hc₀mono hy]
          have hv' : finInv Y c₀ v ∈ Y := by
            rw [← hc₀Y] at hv; rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
            rwa [finInv_apply hc₀mono hy]
          exact hhe_emb.strictMono (Finset.mem_union_right X hu') (Finset.mem_union_right X hv')
            ((finInv_strictMonoOn hc₀mono) (hc₀Y ▸ hu) (hc₀Y ▸ hv) huv))
        (by
          ext w; simp only [Finset.mem_image, W, g, Function.comp_apply]
          constructor
          · rintro ⟨z, hz, rfl⟩
            rw [← hc₀Y] at hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
            exact ⟨y, hy, by rw [finInv_apply hc₀mono hy]⟩
          · rintro ⟨y, hy, rfl⟩
            exact ⟨c₀ y, hc₀Y ▸ Finset.mem_image_of_mem c₀ hy, by rw [finInv_apply hc₀mono hy]⟩)
        (fun z hz => by
          rw [← hc₀Y] at hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
          simp only [g, finInv_apply hc₀mono hy]; exact hhe_le_c₀ y hy)
    have hWeq : W = Z₀ := pwLe_antisymm hpw_WZ₀ (hmin₀ W hcov_W)
    have hhe_eq_c₀ : ∀ y ∈ Y, h (e y) = c₀ y :=
      strictMonoOn_eq_of_image_eq (hhe_emb.strictMono.mono (by simp))
        (hc₀.1.strictMono.mono (by simp)) (hWeq.trans hc₀Y.symm) rfl
    have he_eq_fc₀ : ∀ a ∈ X ∪ Y, e a = f (c₀ a) := by
      intro a ha
      rcases Finset.mem_union.mp ha with haX | haY
      · rw [hc₀_fix a haX, hfe_X a haX]
      · have hcy_mem : c₀ a ∈ X ∪ Z₀ := Finset.mem_union_right X (hc₀Y ▸ Finset.mem_image_of_mem c₀ haY)
        have h1 : h (e a) = h (f (c₀ a)) := by
          rw [hhe_eq_c₀ a haY, hh_ext (f (c₀ a)) (hf_img ▸ Finset.mem_image_of_mem f hcy_mem)]
          dsimp only [invF]
          exact (finInv_apply hf.1.strictMono hcy_mem).symm
        exact hh_cov.1.strictMono.injOn
          (Finset.mem_union_right U₀ (he_img ▸ Finset.mem_image_of_mem e ha))
          (Finset.mem_union_left UY (hf_img ▸ Finset.mem_image_of_mem f hcy_mem)) h1
    have hiso_X : Iso (relRel Q Y) (relRel Q Z₀) (X ∪ Y) (X ∪ Z₀) := by
      refine ⟨c₀, ⟨hc₀.1, fun a ha b hb => ?_⟩, hc₀_img⟩
      rw [he.2 a ha b hb, he_eq_fc₀ a ha, he_eq_fc₀ b hb,
          ← hf.2 (c₀ a) (hc₀_img ▸ Finset.mem_image_of_mem c₀ ha)
            (c₀ b) (hc₀_img ▸ Finset.mem_image_of_mem c₀ hb)]
    have hpair := (lemma_3_4_iso hQ hXlt hY hcov₀.2.1 hXYcl hXZ₀).mp hiso_X
    exact ⟨hY, hcov₀.2.1, hpair.1, hpair.2⟩
  exact ⟨Z₀, hZ₀_iso, hZ₀_isom, hmin₀⟩

/-- Theorem 3.9(3a): If `Y₁ ⊆ Y₂` are `α`-isominimal (`α < core`), `X < nextIndec α` with
    `α ∈ X` and `X ∪ Y₂` closed, and `e₁, e₂` are isomorphisms of `[X : Y₁]` and `[X : Y₂]`
    onto isominimal sets, then `e₁` and `e₂` agree on `X ∪ Y₁` (so `e₂[X ∪ Y₁]` is isominimal). -/
theorem theorem_3_9_3a {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) {α : O} (hα : α < core)
    {Y₁ Y₂ X U₁ U₂ : Finset O} {e₁ e₂ : O → O}
    (hY₁ : AlphaIsominimal Q α Y₁) (hY₂ : AlphaIsominimal Q α Y₂) (hsub : Y₁ ⊆ Y₂)
    (hXlt : ∀ x ∈ X, x < nextIndec α) (hX_ne : X.Nonempty) (hXY₂ : IsClosed (X ∪ Y₂))
    (hU₁ : Isominimal Q U₁) (hU₂ : Isominimal Q U₂)
    (he₁ : IsIsoOn (relRel Q Y₁) (Q 1) (X ∪ Y₁) e₁) (himg₁ : (X ∪ Y₁).image e₁ = U₁)
    (he₂ : IsIsoOn (relRel Q Y₂) (Q 1) (X ∪ Y₂) e₂) (himg₂ : (X ∪ Y₂).image e₂ = U₂) :
    (∀ x ∈ X ∪ Y₁, e₁ x = e₂ x) ∧ Isominimal Q ((X ∪ Y₁).image e₂) := by
  classical
  have hXcl : IsClosed X := isClosed_left_of_union hX_ne hXY₂
    (fun x hx y hy => lt_of_lt_of_le (hXlt x hx) (hY₂.1.1 y hy))
  have hXY₁ : IsClosed (X ∪ Y₁) := by
    refine ⟨hX_ne.mono Finset.subset_union_left, fun z hz c hc => ?_⟩
    rcases Finset.mem_union.mp hz with hzX | hzY₁
    · exact Finset.mem_union_left Y₁ (hXcl.2 z hzX hc)
    · by_cases hclt : c < nextIndec α
      · have hcXY₂ := hXY₂.2 z (Finset.mem_union_right X (hsub hzY₁)) hc
        rcases Finset.mem_union.mp hcXY₂ with hcX | hcY₂
        · exact Finset.mem_union_left Y₁ hcX
        · exact absurd (hY₂.1.1 c hcY₂) (not_le_of_gt hclt)
      · exact Finset.mem_union_right X (hY₁.1.2 z hzY₁ c hc (le_of_not_gt hclt))
  have ⟨hXstar_iso, hXstar_eq, he_X⟩ :=
    relIso_eq_on_base cs hXlt hXcl hY₁.1 hY₂.1 hU₁ hU₂ he₁ himg₁ he₂ himg₂
  -- Fast path when `Y₁ = ∅`
  by_cases hY₁_ne : Y₁.Nonempty
  · have hY₂_ne : Y₂.Nonempty := hY₁_ne.mono hsub
    have hXcore : ∀ x ∈ X, x < core := fun x hx => lt_trans (hXlt x hx) (cs.nextIndec_lt_core hα)
    have hY₂core : ∀ y ∈ Y₂, y < core := alphaIsominimal_subset_core cs hα hY₂
    -- `e₁ x ≤ e₂ x` for all `x ∈ X ∪ Y₁`
    have he1_le_e2 : ∀ x ∈ X ∪ Y₁, e₁ x ≤ e₂ x := by
      let inv1 := finInv (X ∪ Y₁) e₁
      have hsub_XY : X ∪ Y₁ ⊆ X ∪ Y₂ := Finset.union_subset_union_right hsub
      have hcov_U₁ : IsCoveringOn (Q 1) (Q 1) U₁ (e₂ ∘ inv1) := by
        have hinv1_iso : IsIsoOn (Q 1) (relRel Q Y₁) U₁ inv1 := by
          have := he₁.inv hXY₁; rwa [himg₁] at this
        have he2_cov : IsCoveringOn (relRel Q Y₁) (Q 1) (X ∪ Y₁) e₂ := by
          refine ⟨he₂.1.mono hsub_XY hXY₁, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩
          exact (he₂.2 a (hsub_XY ha) b (hsub_XY hb)).mp ⟨hq, hcond.imp id (fun h => hsub h)⟩
        have hcomp := hinv1_iso.toCovering.comp (by
          have : U₁.image inv1 = X ∪ Y₁ := by
            rw [← himg₁]; exact image_finInv he₁.1.strictMono
          rwa [this])
        exact hcomp
      intro x hx
      have hge := cs.isominimal_le_apply hU₁ hcov_U₁ (e₁ x) (himg₁ ▸ Finset.mem_image_of_mem e₁ hx)
      change e₁ x ≤ e₂ (finInv (X ∪ Y₁) e₁ (e₁ x)) at hge
      rwa [finInv_apply he₁.1.strictMono hx] at hge
    -- Let `X* = X.image e₁` and `κ = nextIndec (X*.max' _)`.
    let Xstar := X.image e₁
    have hXstar_eq' : Xstar = X.image e₂ := hXstar_eq
    have hXstar_ne : Xstar.Nonempty := hXstar_iso.1.1
    let κ := nextIndec (Xstar.max' hXstar_ne)
    have hκ_ind : Indec κ := (nextIndec_isLeast _).1.1
    have hXstar_lt_κ : ∀ a ∈ Xstar, a < κ := fun a ha =>
      lt_of_le_of_lt (Finset.le_max' Xstar a ha) (nextIndec_isLeast _).1.2
    have hκ_le_indec : ∀ {c : O}, Indec c → (∀ a ∈ Xstar, a < c) → κ ≤ c := by
      intro c hc hgt
      exact nextIndec_le_of_indec_of_lt hc (hgt _ (Finset.max'_mem Xstar hXstar_ne))
    have hκ_ins_iso : Isominimal Q (insert κ Xstar) := cs.isominimal_insert_nextIndec hXstar_iso
    have hU₂_κ_iso : Isominimal Q (insert κ U₂) := by
      have heq : insert κ U₂ = insert κ Xstar ∪ U₂ := by
        ext z; simp only [Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro (rfl | hz)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr hz
        · rintro ((rfl | hzX) | hzU)
          · exact Or.inl rfl
          · right; rw [hXstar_eq'] at hzX
            rcases Finset.mem_image.mp hzX with ⟨x, hx, rfl⟩
            exact himg₂ ▸ Finset.mem_image_of_mem e₂ (Finset.mem_union_left Y₂ hx)
          · exact Or.inr hzU
      rw [heq]; exact cs.isominimal_union hκ_ins_iso hU₂
    -- `κ ≤ e₁ y` for all `y ∈ Y₁`, and `κ ≤ e₂ y` for all `y ∈ Y₂`.
    have hκ_le_e₁Y : ∀ y ∈ Y₁, κ ≤ e₁ y := by
      let μ₁ := Y₁.min' hY₁_ne
      have hμ₁Y : μ₁ ∈ Y₁ := Finset.min'_mem Y₁ hY₁_ne
      have hμ₁_ind : Indec μ₁ := indec_min_of_isAlphaClosed hY₁.1 hY₁_ne
      have he₁μ₁_ind : Indec (e₁ μ₁) := (he₁.1.map_indec μ₁ (Finset.mem_union_right X hμ₁Y)).mp hμ₁_ind
      have hXstar_lt_μ₁ : ∀ a ∈ Xstar, a < e₁ μ₁ := by
        intro a ha; rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        exact he₁.1.strictMono (Finset.mem_union_left Y₁ hx) (Finset.mem_union_right X hμ₁Y)
          (lt_of_lt_of_le (hXlt x hx) (hY₁.1.1 μ₁ hμ₁Y))
      have hκ_le_μ₁ : κ ≤ e₁ μ₁ := hκ_le_indec he₁μ₁_ind hXstar_lt_μ₁
      intro y hy
      rcases eq_or_lt_of_le (Finset.min'_le Y₁ y hy) with heq | hlt
      · rwa [← heq]
      · exact le_trans hκ_le_μ₁ (le_of_lt (he₁.1.strictMono (Finset.mem_union_right X hμ₁Y) (Finset.mem_union_right X hy) hlt))
    -- Build covering `h` of `U₁ ∪ insert κ U₂` extending `e₂⁻¹` with `h κ = nextIndec α`.
    let inv2 := finInv (X ∪ Y₂) e₂
    have hinv2_app : ∀ a ∈ X ∪ Y₂, inv2 (e₂ a) = a := fun a ha => finInv_apply he₂.1.strictMono ha
    have hinv2_cov : IsCoveringOn (Q 1) (Q 1) U₂ inv2 := by
      have hinv2_emb : IsClosedArithEmb U₂ inv2 := by
        have := he₂.1.inv hXY₂; rwa [himg₂] at this
      refine ⟨hinv2_emb, fun a ha b hb hab => ?_⟩
      rw [← himg₂] at ha hb
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨v, hv, rfl⟩
      rw [hinv2_app u hu, hinv2_app v hv]
      exact ((he₂.2 u hu v hv).mpr hab).1
    have hinv2_core : ∀ a ∈ U₂, inv2 a < core := by
      intro a ha; rw [← himg₂] at ha
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      rw [hinv2_app u hu]
      rcases Finset.mem_union.mp hu with huX | huY₂
      · exact hXcore u huX
      · exact hY₂core u huY₂
    have hex_h : ∃ h : O → O, IsCoveringOn (Q 1) (Q 1) (U₁ ∪ insert κ U₂) h ∧
        (∀ u ∈ U₂, h u = inv2 u) ∧ h κ = nextIndec α := by
      by_cases hmem_next : nextIndec α ∈ Y₂
      · -- Case 1: `nextIndec α ∈ Y₂`, so `e₂ (nextIndec α) = κ` and `insert κ U₂ = U₂`.
        have he₂_next_U₂ : e₂ (nextIndec α) ∈ U₂ :=
          himg₂ ▸ Finset.mem_image_of_mem e₂ (Finset.mem_union_right X hmem_next)
        have he₂_next_ind : Indec (e₂ (nextIndec α)) :=
          (he₂.1.map_indec _ (Finset.mem_union_right X hmem_next)).mp (nextIndec_isLeast α).1.1
        have hlh_eq : cs.lh (e₂ (nextIndec α)) = e₂ (nextIndec α) := by
          have hlh_mem : cs.lh (e₂ (nextIndec α)) ∈ U₂ := cs.lh_mem_of_isominimal hU₂ he₂_next_U₂
          rw [← himg₂] at hlh_mem
          rcases Finset.mem_image.mp hlh_mem with ⟨z, hz, hz_eq⟩
          have hq : Q 1 (e₂ (nextIndec α)) (e₂ z) := by
            rw [hz_eq]; exact cs.lh_rowOne (cs.isominimal_subset_core hU₂ _ he₂_next_U₂)
          have hrel := (he₂.2 _ (Finset.mem_union_right X hmem_next) z hz).mpr hq
          have hz_eq' : z = nextIndec α := (rowOne_nextIndec_iff hQ α z).mp hrel.1
          rw [← hz_eq, hz_eq']
        -- Largest indecomposable in `U₂` below `e₂ (nextIndec α)` is `largestComp (Xstar.max')` (or 0)
        let μX := Xstar.max' hXstar_ne
        let prev : O := if μX = 0 then 0 else largestComp μX
        have hprev_lt : prev < e₂ (nextIndec α) := by
          by_cases hμ0 : μX = 0
          · simp only [prev, if_pos hμ0]; exact indec_pos he₂_next_ind
          · simp only [prev, if_neg hμ0]
            have hlc_mem : largestComp μX ∈ Xstar :=
              hXstar_iso.1.2 μX (Finset.max'_mem Xstar hXstar_ne)
                (mem_acl_of_mem_anf (by rw [anf_of_ne_zero hμ0]; simp))
            rw [hXstar_eq'] at hlc_mem
            rcases Finset.mem_image.mp hlc_mem with ⟨x, hx, hx_eq⟩
            rw [← hx_eq]
            exact he₂.1.strictMono (Finset.mem_union_left Y₂ hx) (Finset.mem_union_right X hmem_next) (hXlt x hx)
        have hprev_max : ∀ c ∈ indecs U₂, c < e₂ (nextIndec α) → c ≤ prev := by
          intro c hc hlt
          have hcU₂ := (Finset.mem_filter.mp hc).1
          have hc_ind := (Finset.mem_filter.mp hc).2
          rw [← himg₂] at hcU₂
          rcases Finset.mem_image.mp hcU₂ with ⟨a, ha, rfl⟩
          have haX : a ∈ X := by
            rcases Finset.mem_union.mp ha with haX | haY₂
            · exact haX
            · exfalso
              have hge : nextIndec α ≤ a := hY₂.1.1 a haY₂
              rcases eq_or_lt_of_le hge with rfl | hlt'
              · exact lt_irrefl _ hlt
              · exact not_lt_of_ge (le_of_lt (he₂.1.strictMono (Finset.mem_union_right X hmem_next)
                  (Finset.mem_union_right X haY₂) hlt')) hlt
          have hea_Xstar : e₂ a ∈ Xstar := hXstar_eq' ▸ Finset.mem_image_of_mem e₂ haX
          have hle_μX : e₂ a ≤ μX := Finset.le_max' Xstar _ hea_Xstar
          by_cases hμ0 : μX = 0
          · rw [hμ0] at hle_μX
            exact absurd (le_antisymm hle_μX zero_le) (ne_of_gt (indec_pos hc_ind))
          · simp only [prev, if_neg hμ0]
            by_contra hgt
            have hnext_le := nextIndec_le_of_indec_of_lt hc_ind (lt_of_not_ge hgt)
            have hlt_next : e₂ a < nextIndec (largestComp μX) := by
              rw [← nextIndec_eq_largestComp hμ0]
              exact lt_of_le_of_lt hle_μX (nextIndec_isLeast μX).1.2
            exact not_lt_of_ge hnext_le hlt_next
        have he₂_next_eq_κ : e₂ (nextIndec α) = κ := by
          have h1 := (cs.nextIndec_iff_lh_eq hU₂ (Finset.mem_filter.mpr ⟨he₂_next_U₂, he₂_next_ind⟩)
            hprev_lt hprev_max).mpr hlh_eq
          have hnext_prev : nextIndec prev = κ := by
            by_cases hμ0 : μX = 0
            · change nextIndec prev = nextIndec μX
              simp only [prev, if_pos hμ0, hμ0]
            · simp only [prev, if_neg hμ0, κ]; exact (nextIndec_eq_largestComp hμ0).symm
          exact h1.trans hnext_prev
        have hκ_mem_U₂ : κ ∈ U₂ := he₂_next_eq_κ ▸ he₂_next_U₂
        have hins_eq : insert κ U₂ = U₂ := Finset.insert_eq_of_mem hκ_mem_U₂
        rcases cs.covering_extend hU₂ (cs.isominimal_union hU₁ hU₂) Finset.subset_union_right hinv2_cov hinv2_core with
          ⟨h, hh_cov, hh_ext, _⟩
        have hu_eq : U₁ ∪ insert κ U₂ = U₁ ∪ U₂ := by rw [hins_eq]
        refine ⟨h, hu_eq.symm ▸ hh_cov, hh_ext, ?_⟩
        rw [hh_ext κ hκ_mem_U₂, ← he₂_next_eq_κ, hinv2_app (nextIndec α) (Finset.mem_union_right X hmem_next)]
      · -- Case 2: `nextIndec α ∉ Y₂`, so `κ < e₂[Y₂]` and we define `h₀` on `insert κ U₂`.
        let μ₂ := Y₂.min' hY₂_ne
        have hμ₂Y : μ₂ ∈ Y₂ := Finset.min'_mem Y₂ hY₂_ne
        have hμ₂_ind : Indec μ₂ := indec_min_of_isAlphaClosed hY₂.1 hY₂_ne
        have hnext_lt_μ₂ : nextIndec α < μ₂ :=
          lt_of_le_of_ne (hY₂.1.1 μ₂ hμ₂Y) (fun h => hmem_next (h ▸ hμ₂Y))
        have he₂μ₂_ind : Indec (e₂ μ₂) := (he₂.1.map_indec μ₂ (Finset.mem_union_right X hμ₂Y)).mp hμ₂_ind
        have hXstar_lt_μ₂ : ∀ a ∈ Xstar, a < e₂ μ₂ := by
          intro a ha; rw [hXstar_eq'] at ha; rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
          exact he₂.1.strictMono (Finset.mem_union_left Y₂ hx) (Finset.mem_union_right X hμ₂Y)
            (lt_of_lt_of_le (hXlt x hx) (hY₂.1.1 μ₂ hμ₂Y))
        have hκ_le_μ₂ : κ ≤ e₂ μ₂ := hκ_le_indec he₂μ₂_ind hXstar_lt_μ₂
        have hκ_lt_μ₂ : κ < e₂ μ₂ := by
          rcases lt_or_eq_of_le hκ_le_μ₂ with hlt | heq
          · exact hlt
          · exfalso
            rcases exists_gt_rowOne_min_of_not_mem_nextIndec (hQ := hQ) hY₂ hY₂_ne hmem_next with
              ⟨y, hyY₂, hμ₂_lt_y, hq⟩
            have hqe : Q 1 (e₂ μ₂) (e₂ y) :=
              (he₂.2 μ₂ (Finset.mem_union_right X hμ₂Y) y (Finset.mem_union_right X hyY₂)).mp ⟨hq, Or.inr hμ₂Y⟩
            rw [← heq] at hqe
            have heq_y : e₂ y = κ := (rowOne_nextIndec_iff hQ _ (e₂ y)).mp hqe
            rw [heq] at heq_y
            exact ne_of_lt (he₂.1.strictMono (Finset.mem_union_right X hμ₂Y) (Finset.mem_union_right X hyY₂) hμ₂_lt_y) heq_y.symm
        have hκ_lt_e₂Y : ∀ y ∈ Y₂, κ < e₂ y := fun y hy =>
          lt_of_lt_of_le hκ_lt_μ₂ (by
            rcases eq_or_lt_of_le (Finset.min'_le Y₂ y hy) with heq' | hlt
            · exact le_of_eq (congrArg e₂ heq')
            · exact le_of_lt (he₂.1.strictMono (Finset.mem_union_right X hμ₂Y) (Finset.mem_union_right X hy) hlt))
        have hκ_not_U₂ : κ ∉ U₂ := by
          intro hmem; rw [← himg₂] at hmem
          rcases Finset.mem_image.mp hmem with ⟨a, ha, ha_eq⟩
          rcases Finset.mem_union.mp ha with haX | haY₂
          · exact lt_irrefl κ (ha_eq ▸ hXstar_lt_κ (e₂ a) (hXstar_eq' ▸ Finset.mem_image_of_mem e₂ haX))
          · exact lt_irrefl κ (ha_eq ▸ hκ_lt_e₂Y a haY₂)
        -- Define `h₀ := extendArith g₀` on `insert κ U₂`: `κ ↦ nextIndec α`, `u ∈ U₂ ↦ inv2 u`.
        let g₀ : O → O := fun u => if u = κ then nextIndec α else inv2 u
        let h₀ : O → O := extendArith g₀
        have hg₀_mono : StrictMonoOn g₀ (indecs (insert κ U₂) : Set O) := by
          intro a ha b hb hab
          have ha' := Finset.mem_insert.mp (Finset.mem_filter.mp ha).1
          have hb' := Finset.mem_insert.mp (Finset.mem_filter.mp hb).1
          simp only [g₀]
          rcases ha' with rfl | haU <;> rcases hb' with rfl | hbU
          · exact absurd hab (lt_irrefl _)
          · rw [if_pos rfl, if_neg (ne_of_gt hab)]
            rw [← himg₂] at hbU; rcases Finset.mem_image.mp hbU with ⟨v, hv, rfl⟩
            rw [hinv2_app v hv]
            rcases Finset.mem_union.mp hv with hvX | hvY₂
            · exact absurd hab (not_lt_of_ge (le_of_lt (hXstar_lt_κ (e₂ v) (hXstar_eq' ▸ Finset.mem_image_of_mem e₂ hvX))))
            · exact lt_of_lt_of_le hnext_lt_μ₂ (Finset.min'_le Y₂ v hvY₂)
          · rw [if_neg (ne_of_lt hab), if_pos rfl]
            rw [← himg₂] at haU; rcases Finset.mem_image.mp haU with ⟨u, hu, rfl⟩
            rw [hinv2_app u hu]
            rcases Finset.mem_union.mp hu with huX | huY₂
            · exact hXlt u huX
            · exact absurd hab (not_lt_of_ge (le_of_lt (hκ_lt_e₂Y u huY₂)))
          · rw [if_neg (ne_of_mem_of_not_mem haU hκ_not_U₂), if_neg (ne_of_mem_of_not_mem hbU hκ_not_U₂)]
            exact hinv2_cov.1.strictMono haU hbU hab
        have hg₀_ind : ∀ u ∈ indecs (insert κ U₂), Indec (g₀ u) := by
          intro u hu
          rcases Finset.mem_insert.mp (Finset.mem_filter.mp hu).1 with rfl | huU
          · simp only [g₀, if_pos rfl]; exact (nextIndec_isLeast α).1.1
          · simp only [g₀, if_neg (ne_of_mem_of_not_mem huU hκ_not_U₂)]
            exact (hinv2_cov.1.map_indec u huU).mp (Finset.mem_filter.mp hu).2
        have hh₀_emb : IsClosedArithEmb (insert κ U₂) h₀ :=
          extendArith_isClosedArithEmb hU₂_κ_iso.1 hg₀_mono hg₀_ind
        have hh₀_κ : h₀ κ = nextIndec α := by simp [h₀, extendArith_of_indec g₀ hκ_ind, g₀]
        have hh₀_U₂ : ∀ u ∈ U₂, h₀ u = inv2 u := by
          intro u hu
          rw [hinv2_cov.1.eq_extendArith hU₂.1 hu]
          change ((anf u).map g₀).sum = ((anf u).map inv2).sum
          congr 1
          apply List.map_congr_left
          intro c hc
          have hcU₂ : c ∈ U₂ := hU₂.1.2 u hu (mem_acl_of_mem_anf hc)
          simp only [g₀, if_neg (ne_of_mem_of_not_mem hcU₂ hκ_not_U₂)]
        have hh₀_cov : IsCoveringOn (Q 1) (Q 1) (insert κ U₂) h₀ := by
          refine ⟨hh₀_emb, fun a ha b hb hab => ?_⟩
          rcases eq_or_lt_of_le (presented_row_le hQ (by decide) hab) with rfl | hlt_ab
          · exact row_reflexive hQ one_pos (by decide) _
          · have ha_ne_κ : a ≠ κ := by
              intro rfl
              exact ne_of_lt hlt_ab ((rowOne_nextIndec_iff hQ _ b).mp hab).symm
            have haU₂ : a ∈ U₂ := (Finset.mem_insert.mp ha).resolve_left ha_ne_κ
            have hb_ne_κ : b ≠ κ := by
              intro rfl
              rw [← himg₂] at haU₂; rcases Finset.mem_image.mp haU₂ with ⟨u, hu, rfl⟩
              rcases Finset.mem_union.mp hu with huX | huY₂
              · have hea_Xstar : e₂ u ∈ Xstar := hXstar_eq' ▸ Finset.mem_image_of_mem e₂ huX
                have hlh_Xstar : cs.lh (e₂ u) ∈ Xstar := cs.lh_mem_of_isominimal hXstar_iso hea_Xstar
                have hκ_le_lh : κ ≤ cs.lh (e₂ u) :=
                  cs.rowOne_le_lh (cs.isominimal_subset_core hXstar_iso _ hea_Xstar) hab
                exact not_lt_of_ge hκ_le_lh (hXstar_lt_κ _ hlh_Xstar)
              · exact not_lt_of_ge (le_of_lt (hκ_lt_e₂Y u huY₂)) hlt_ab
            have hbU₂ : b ∈ U₂ := (Finset.mem_insert.mp hb).resolve_left hb_ne_κ
            rw [hh₀_U₂ a haU₂, hh₀_U₂ b hbU₂]
            exact hinv2_cov.2 a haU₂ b hbU₂ hab
        have hh₀_core : ∀ u ∈ insert κ U₂, h₀ u < core := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huU
          · rw [hh₀_κ]; exact cs.nextIndec_lt_core hα
          · rw [hh₀_U₂ u huU]; exact hinv2_core u huU
        rcases cs.covering_extend hU₂_κ_iso (cs.isominimal_union hU₁ hU₂_κ_iso)
          Finset.subset_union_right hh₀_cov hh₀_core with ⟨h, hh_cov, hh_ext, _⟩
        refine ⟨h, hh_cov, fun u hu => ?_, ?_⟩
        · rw [hh_ext u (Finset.mem_insert_of_mem hu), hh₀_U₂ u hu]
        · rw [hh_ext κ (Finset.mem_insert_self κ U₂), hh₀_κ]
    -- Use `h` to show `h[e₁[Y₁]] = Y₁`, hence `e₁ = e₂` on `X ∪ Y₁`.
    rcases hex_h with ⟨h, hh_cov, hh_U₂, hh_κ⟩
    have hhe₁_X : ∀ x ∈ X, h (e₁ x) = x := by
      intro x hx
      rw [he_X x hx, hh_U₂ (e₂ x) (himg₂ ▸ Finset.mem_image_of_mem e₂ (Finset.mem_union_left Y₂ hx)),
          hinv2_app x (Finset.mem_union_left Y₂ hx)]
    have hhe₁_emb : IsClosedArithEmb (X ∪ Y₁) (h ∘ e₁) := by
      have hU₁_sub : U₁ ⊆ U₁ ∪ insert κ U₂ := Finset.subset_union_left
      have hmem : ∀ a ∈ X ∪ Y₁, e₁ a ∈ U₁ ∪ insert κ U₂ := fun a ha =>
        hU₁_sub (himg₁ ▸ Finset.mem_image_of_mem e₁ ha)
      refine ⟨fun a ha b hb hab => hh_cov.1.strictMono (hmem a ha) (hmem b hb) (he₁.1.strictMono ha hb hab),
        by simp [he₁.1.map_zero, hh_cov.1.map_zero],
        fun a ha b hb hab => by
          simp only [Function.comp_apply]
          rw [he₁.1.map_add a ha b hb hab]
          exact hh_cov.1.map_add _ (hmem a ha) _ (hmem b hb)
            (he₁.1.map_add a ha b hb hab ▸ hmem _ hab),
        by
          have : (X ∪ Y₁).image (h ∘ e₁) = U₁.image h := by rw [← himg₁, ← Finset.image_image]
          rw [this]; exact (hh_cov.1.mono hU₁_sub hU₁.1).closed_image,
        fun a ha => (he₁.1.map_indec a ha).trans (hh_cov.1.map_indec _ (hmem a ha))⟩
    let W := Y₁.image (h ∘ e₁)
    have hWge : ∀ w ∈ W, nextIndec α ≤ w := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
      have hκ_mem : κ ∈ U₁ ∪ insert κ U₂ := Finset.mem_union_right U₁ (Finset.mem_insert_self κ U₂)
      have hey_mem : e₁ y ∈ U₁ ∪ insert κ U₂ :=
        Finset.mem_union_left _ (himg₁ ▸ Finset.mem_image_of_mem e₁ (Finset.mem_union_right X hy))
      rcases eq_or_lt_of_le (hκ_le_e₁Y y hy) with heq | hlt
      · simp only [Function.comp_apply, ← heq, hh_κ, le_rfl]
      · exact le_of_lt (hh_κ ▸ hh_cov.1.strictMono hκ_mem hey_mem hlt)
    have hXW_img : (X ∪ Y₁).image (h ∘ e₁) = X ∪ W := by
      rw [Finset.image_union]; congr 1
      ext x; simp only [Finset.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [hhe₁_X a ha]
      · intro hx; exact ⟨x, hx, hhe₁_X x hx⟩
    have hWcl : IsAlphaClosed α W :=
      isAlphaClosed_iff_exists_closed.mpr ⟨hWge, X, hXlt, hXW_img ▸ hhe₁_emb.closed_image⟩
    have hcov_W_X : Covers (relRel Q Y₁) (relRel Q W) (X ∪ Y₁) (X ∪ W) := by
      refine ⟨h ∘ e₁, ⟨hhe₁_emb, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, hXW_img⟩
      have hq_e : Q 1 (e₁ a) (e₁ b) := (he₁.2 a ha b hb).mp ⟨hq, hcond⟩
      have hq_h : Q 1 (h (e₁ a)) (h (e₁ b)) :=
        hh_cov.2 (e₁ a) (Finset.mem_union_left _ (himg₁ ▸ Finset.mem_image_of_mem e₁ ha))
          (e₁ b) (Finset.mem_union_left _ (himg₁ ▸ Finset.mem_image_of_mem e₁ hb)) hq_e
      refine ⟨hq_h, ?_⟩
      rcases hcond with rfl | haY₁
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_image_of_mem (h ∘ e₁) haY₁)
    have hcov_W : AlphaCovers Q α Y₁ W := by
      have hpair := (lemma_3_4_covers hQ hXlt hY₁.1 hWcl hXY₁ (hXW_img ▸ hhe₁_emb.closed_image)).mp hcov_W_X
      exact ⟨hY₁.1, hWcl, hpair.1, hpair.2⟩
    have hhe₁_le_id : ∀ y ∈ Y₁, h (e₁ y) ≤ y := by
      intro y hy
      have hey_U₁ : e₁ y ∈ U₁ ∪ insert κ U₂ :=
        Finset.mem_union_left _ (himg₁ ▸ Finset.mem_image_of_mem e₁ (Finset.mem_union_right X hy))
      have he₂y_U₂ : e₂ y ∈ U₂ := himg₂ ▸ Finset.mem_image_of_mem e₂ (Finset.mem_union_right X (hsub hy))
      have he₂y_all : e₂ y ∈ U₁ ∪ insert κ U₂ := Finset.mem_union_right _ (Finset.mem_insert_of_mem he₂y_U₂)
      have hle_h : h (e₁ y) ≤ h (e₂ y) := by
        rcases eq_or_lt_of_le (he1_le_e2 y (Finset.mem_union_right X hy)) with heq | hlt
        · rw [heq]
        · exact le_of_lt (hh_cov.1.strictMono hey_U₁ he₂y_all hlt)
      rwa [hh_U₂ (e₂ y) he₂y_U₂, hinv2_app y (Finset.mem_union_right X (hsub hy))] at hle_h
    have hWeq : W = Y₁ := hY₁.2 W hcov_W
      (pwLe_of_strictMonoOn_le (hhe₁_emb.strictMono.mono (by simp)) rfl hhe₁_le_id)
    have hhe₁_Y₁ : ∀ y ∈ Y₁, h (e₁ y) = y :=
      strictMonoOn_eq_of_image_eq (hhe₁_emb.strictMono.mono (by simp))
        (fun _ _ _ _ h => h) hWeq (by simp)
    have he_eq : ∀ x ∈ X ∪ Y₁, e₁ x = e₂ x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxX | hxY₁
      · exact he_X x hxX
      · have hey_all : e₁ x ∈ U₁ ∪ insert κ U₂ :=
          Finset.mem_union_left _ (himg₁ ▸ Finset.mem_image_of_mem e₁ hx)
        have he₂y_U₂ : e₂ x ∈ U₂ := himg₂ ▸ Finset.mem_image_of_mem e₂ (Finset.mem_union_right X (hsub hxY₁))
        have he₂y_all : e₂ x ∈ U₁ ∪ insert κ U₂ := Finset.mem_union_right _ (Finset.mem_insert_of_mem he₂y_U₂)
        have h1 : h (e₁ x) = h (e₂ x) := by
          rw [hhe₁_Y₁ x hxY₁, hh_U₂ (e₂ x) he₂y_U₂, hinv2_app x (Finset.mem_union_right X (hsub hxY₁))]
        exact hh_cov.1.strictMono.injOn hey_all he₂y_all h1
    have himg_eq : (X ∪ Y₁).image e₂ = U₁ := by
      rw [← himg₁]; exact Finset.image_congr (fun x hx => (he_eq x hx).symm)
    exact ⟨he_eq, himg_eq ▸ hU₁⟩
  · -- `Y₁ = ∅`: trivial since `e₁` and `e₂` already agree on `X`.
    rw [Finset.not_nonempty_iff_eq_empty] at hY₁_ne
    subst hY₁_ne
    simp only [Finset.union_empty]
    exact ⟨he_X, hXstar_eq ▸ hXstar_iso⟩

/-- Theorem 3.9(3b): If `Y₁ ⊆ Y₂` are `α`-isominimal (`α < core`), `X < nextIndec α` with
    `α ∈ X` and `X ∪ Y₂` closed, then any covering `h` of `[X : Y₁]` into the core extends
    to a covering `h'` of `[X : Y₂]` into the core. -/
theorem theorem_3_9_3b {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) {α : O} (hα : α < core)
    {Y₁ Y₂ X : Finset O} {h : O → O}
    (hY₁ : AlphaIsominimal Q α Y₁) (hY₂ : AlphaIsominimal Q α Y₂) (hsub : Y₁ ⊆ Y₂)
    (hXlt : ∀ x ∈ X, x < nextIndec α) (hX_ne : X.Nonempty) (hXY₂ : IsClosed (X ∪ Y₂))
    (hcov : IsCoveringOn (relRel Q Y₁) (Q 1) (X ∪ Y₁) h)
    (hcore : ∀ x ∈ X ∪ Y₁, h x < core) :
    ∃ h' : O → O, IsCoveringOn (relRel Q Y₂) (Q 1) (X ∪ Y₂) h' ∧
      (∀ x ∈ X ∪ Y₁, h' x = h x) ∧ ∀ x ∈ X ∪ Y₂, h' x < core := by
  have hXcl : IsClosed X := isClosed_left_of_union hX_ne hXY₂
    (fun x hx y hy => lt_of_lt_of_le (hXlt x hx) (hY₂.1.1 y hy))
  have hXY₁ : IsClosed (X ∪ Y₁) := by
    refine ⟨hX_ne.mono Finset.subset_union_left, fun z hz c hc => ?_⟩
    rcases Finset.mem_union.mp hz with hzX | hzY₁
    · exact Finset.mem_union_left Y₁ (hXcl.2 z hzX hc)
    · by_cases hclt : c < nextIndec α
      · have hcXY₂ := hXY₂.2 z (Finset.mem_union_right X (hsub hzY₁)) hc
        rcases Finset.mem_union.mp hcXY₂ with hcX | hcY₂
        · exact Finset.mem_union_left Y₁ hcX
        · exact absurd (hY₂.1.1 c hcY₂) (not_le_of_gt hclt)
      · exact Finset.mem_union_right X (hY₁.1.2 z hzY₁ c hc (le_of_not_gt hclt))
  rcases cs.exists_iso_isominimal (relPattern hQ hXY₁) with ⟨U₁, hU₁, ⟨e₁, he₁, himg₁⟩⟩
  rcases cs.exists_iso_isominimal (relPattern hQ hXY₂) with ⟨U₂, hU₂, ⟨e₂, he₂, himg₂⟩⟩
  dsimp only [relPattern] at he₁ himg₁ he₂ himg₂
  have ⟨he_eq, _⟩ := theorem_3_9_3a cs hα hY₁ hY₂ hsub hXlt hX_ne hXY₂ hU₁ hU₂ he₁ himg₁ he₂ himg₂
  have hU₁_sub_U₂ : U₁ ⊆ U₂ := by
    intro u hu; rw [← himg₁] at hu; rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rw [he_eq x hx]
    exact himg₂ ▸ Finset.mem_image_of_mem e₂ (Finset.union_subset_union_right hsub hx)
  let inv1 := finInv (X ∪ Y₁) e₁
  have hinv1_iso : IsIsoOn (Q 1) (relRel Q Y₁) U₁ inv1 := by
    have := he₁.inv hXY₁; rwa [himg₁] at this
  have hcov_U₁ : IsCoveringOn (Q 1) (Q 1) U₁ (h ∘ inv1) :=
    hinv1_iso.toCovering.comp (by
      have : U₁.image inv1 = X ∪ Y₁ := by rw [← himg₁]; exact image_finInv he₁.1.strictMono
      rwa [this])
  have hcore_U₁ : ∀ u ∈ U₁, (h ∘ inv1) u < core := by
    intro u hu; rw [← himg₁] at hu; rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    change h (finInv (X ∪ Y₁) e₁ (e₁ x)) < core
    rw [finInv_apply he₁.1.strictMono hx]; exact hcore x hx
  rcases cs.covering_extend hU₁ hU₂ hU₁_sub_U₂ hcov_U₁ hcore_U₁ with ⟨g, hg_cov, hg_ext, hg_core⟩
  refine ⟨g ∘ e₂, he₂.toCovering.comp (himg₂ ▸ hg_cov), fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Function.comp_apply, ← he_eq x hx]
    rw [hg_ext (e₁ x) (himg₁ ▸ Finset.mem_image_of_mem e₁ hx)]
    change h (finInv (X ∪ Y₁) e₁ (e₁ x)) = h x
    exact congrArg h (finInv_apply he₁.1.strictMono hx)
  · exact hg_core (e₂ x) (himg₂ ▸ Finset.mem_image_of_mem e₂ hx)

/-- Theorem 3.9(4): Every `α`-isominimal set (`α < core`) is closed under `lh`. -/
theorem theorem_3_9_4 {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) {α β : O} (hα : α < core) {Y : Finset O}
    (hY : AlphaIsominimal Q α Y) (hβ : β ∈ Y) :
    cs.lh β ∈ Y := by
  have hβ_core : β < core := alphaIsominimal_subset_core cs hα hY β hβ
  have hlh_core : cs.lh β < core := cs.lh_lt_core hβ_core
  have hlh_ge : nextIndec α ≤ cs.lh β := le_trans (hY.1.1 β hβ) (cs.le_lh hβ_core)
  rcases theorem_3_9_1 cs hlh_core hlh_ge with ⟨Y_lh, hY_lh, hlh_mem, _⟩
  let Y₂ := Y ∪ Y_lh
  have hY₂ : AlphaIsominimal Q α Y₂ := alphaIsominimal_union hQ hY hY_lh
  rcases exists_closed_base_mem hY₂.1 with ⟨X, hαX, hXlt, _, hXY₂⟩
  have hXcl : IsClosed X := isClosed_left_of_union ⟨α, hαX⟩ hXY₂
    (fun x hx y hy => lt_of_lt_of_le (hXlt x hx) (hY₂.1.1 y hy))
  have hXY₁ : IsClosed (X ∪ Y) := by
    refine ⟨⟨α, Finset.mem_union_left Y hαX⟩, fun z hz c hc => ?_⟩
    rcases Finset.mem_union.mp hz with hzX | hzY
    · exact Finset.mem_union_left Y (hXcl.2 z hzX hc)
    · by_cases hclt : c < nextIndec α
      · have hcXY₂ := hXY₂.2 z (Finset.mem_union_right X (Finset.mem_union_left Y_lh hzY)) hc
        rcases Finset.mem_union.mp hcXY₂ with hcX | hcY₂
        · exact Finset.mem_union_left Y hcX
        · exact absurd (hY₂.1.1 c hcY₂) (not_le_of_gt hclt)
      · exact Finset.mem_union_right X (hY.1.2 z hzY c hc (le_of_not_gt hclt))
  rcases cs.exists_iso_isominimal (relPattern hQ hXY₁) with ⟨U₁, hU₁, ⟨e₁, he₁, himg₁⟩⟩
  rcases cs.exists_iso_isominimal (relPattern hQ hXY₂) with ⟨U₂, hU₂, ⟨e₂, he₂, himg₂⟩⟩
  dsimp only [relPattern] at he₁ himg₁ he₂ himg₂
  have ⟨_, hU₁_iso⟩ := theorem_3_9_3a cs hα hY hY₂ Finset.subset_union_left hXlt ⟨α, hαX⟩ hXY₂
    hU₁ hU₂ he₁ himg₁ he₂ himg₂
  have heβ_mem : e₂ β ∈ (X ∪ Y).image e₂ := Finset.mem_image_of_mem e₂ (Finset.mem_union_right X hβ)
  have hlh_eβ_mem : cs.lh (e₂ β) ∈ (X ∪ Y).image e₂ := cs.lh_mem_of_isominimal hU₁_iso heβ_mem
  rcases Finset.mem_image.mp hlh_eβ_mem with ⟨γ, hγXY, hγ_eq⟩
  have hγXY₂ : γ ∈ X ∪ Y₂ := Finset.union_subset_union_right Finset.subset_union_left hγXY
  have hlh_Y₂ : cs.lh β ∈ Y₂ := Finset.mem_union_right Y hlh_mem
  have hq_e : Q 1 (e₂ β) (e₂ (cs.lh β)) :=
    (he₂.2 β (Finset.mem_union_right X (Finset.mem_union_left Y_lh hβ))
      (cs.lh β) (Finset.mem_union_right X hlh_Y₂)).mp ⟨cs.lh_rowOne hβ_core, Or.inr (Finset.mem_union_left Y_lh hβ)⟩
  have hle1 : e₂ (cs.lh β) ≤ e₂ γ := by
    rw [hγ_eq]
    exact cs.rowOne_le_lh (cs.isominimal_subset_core hU₁_iso _ heβ_mem) hq_e
  have hle_lh_γ : cs.lh β ≤ γ := by
    by_contra hgt
    exact not_lt_of_ge hle1 (he₂.1.strictMono hγXY₂ (Finset.mem_union_right X hlh_Y₂) (lt_of_not_ge hgt))
  have hq_eγ : Q 1 (e₂ β) (e₂ γ) := by
    rw [hγ_eq]; exact cs.lh_rowOne (cs.isominimal_subset_core hU₁_iso _ heβ_mem)
  have hq_βγ : Q 1 β γ :=
    ((he₂.2 β (Finset.mem_union_right X (Finset.mem_union_left Y_lh hβ)) γ hγXY₂).mpr hq_eγ).1
  have hle_γ_lh : γ ≤ cs.lh β := cs.rowOne_le_lh hβ_core hq_βγ
  have hγ_eq_lh : γ = cs.lh β := le_antisymm hle_γ_lh hle_lh_γ
  rw [← hγ_eq_lh]
  rcases Finset.mem_union.mp hγXY with hγX | hγY
  · exact absurd (hγ_eq_lh ▸ hlh_ge) (not_le_of_gt (hXlt γ hγX))
  · exact hγY

/-- Theorem 3.9(5): Every `α`-isominimal set (`α < core`) is downward closed under `≤₁`
    within `[nextIndec α, ∞)`. -/
theorem theorem_3_9_5 {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) {α β ξ : O} (hα : α < core) {Y : Finset O}
    (hY : AlphaIsominimal Q α Y) (hβ : β ∈ Y) (hξ_ge : nextIndec α ≤ ξ) (hξ_row : Q 1 ξ β) :
    ξ ∈ Y := by
  have hβ_core : β < core := alphaIsominimal_subset_core cs hα hY β hβ
  have hξ_core : ξ < core := lt_of_le_of_lt (presented_row_le hQ (by decide) hξ_row) hβ_core
  rcases theorem_3_9_1 cs hξ_core hξ_ge with ⟨Y_ξ, hY_ξ, hξ_mem, _⟩
  let Y₂ := Y ∪ Y_ξ
  have hY₂ : AlphaIsominimal Q α Y₂ := alphaIsominimal_union hQ hY hY_ξ
  rcases exists_closed_base_mem hY₂.1 with ⟨X, hαX, hXlt, _, hXY₂⟩
  have hXcl : IsClosed X := isClosed_left_of_union ⟨α, hαX⟩ hXY₂
    (fun x hx y hy => lt_of_lt_of_le (hXlt x hx) (hY₂.1.1 y hy))
  have hXY₁ : IsClosed (X ∪ Y) := by
    refine ⟨⟨α, Finset.mem_union_left Y hαX⟩, fun z hz c hc => ?_⟩
    rcases Finset.mem_union.mp hz with hzX | hzY
    · exact Finset.mem_union_left Y (hXcl.2 z hzX hc)
    · by_cases hclt : c < nextIndec α
      · have hcXY₂ := hXY₂.2 z (Finset.mem_union_right X (Finset.mem_union_left Y_ξ hzY)) hc
        rcases Finset.mem_union.mp hcXY₂ with hcX | hcY₂
        · exact Finset.mem_union_left Y hcX
        · exact absurd (hY₂.1.1 c hcY₂) (not_le_of_gt hclt)
      · exact Finset.mem_union_right X (hY.1.2 z hzY c hc (le_of_not_gt hclt))
  rcases cs.exists_iso_isominimal (relPattern hQ hXY₁) with ⟨U₁, hU₁, ⟨e₁, he₁, himg₁⟩⟩
  rcases cs.exists_iso_isominimal (relPattern hQ hXY₂) with ⟨U₂, hU₂, ⟨e₂, he₂, himg₂⟩⟩
  dsimp only [relPattern] at he₁ himg₁ he₂ himg₂
  have ⟨_, hU₁_iso⟩ := theorem_3_9_3a cs hα hY hY₂ Finset.subset_union_left hXlt ⟨α, hαX⟩ hXY₂
    hU₁ hU₂ he₁ himg₁ he₂ himg₂
  have heβ_mem : e₂ β ∈ (X ∪ Y).image e₂ := Finset.mem_image_of_mem e₂ (Finset.mem_union_right X hβ)
  have hξ_Y₂ : ξ ∈ Y₂ := Finset.mem_union_right Y hξ_mem
  have hq_e : Q 1 (e₂ ξ) (e₂ β) :=
    (he₂.2 ξ (Finset.mem_union_right X hξ_Y₂) β
      (Finset.mem_union_right X (Finset.mem_union_left Y_ξ hβ))).mp ⟨hξ_row, Or.inr hξ_Y₂⟩
  have heξ_mem : e₂ ξ ∈ (X ∪ Y).image e₂ := cs.downward_rowOne hU₁_iso heβ_mem hq_e
  rcases Finset.mem_image.mp heξ_mem with ⟨γ, hγXY, hγ_eq⟩
  have hγ_eq_ξ : γ = ξ := he₂.1.strictMono.injOn
    (Finset.union_subset_union_right Finset.subset_union_left hγXY)
    (Finset.mem_union_right X hξ_Y₂) hγ_eq
  rw [← hγ_eq_ξ]
  rcases Finset.mem_union.mp hγXY with hγX | hγY
  · exact absurd (hγ_eq_ξ ▸ hξ_ge) (not_le_of_gt (hXlt γ hγX))
  · exact hγY

/-! ## Section 4: Normal Forms (Carlson & Wilken 2012, §4) -/

/-- Corollary of Theorem 3.9(2): if `Y` is `α`-isominimal (`α < core`) and `Z` is `α`-covered
    by `Y`, then `Y ≤_pw Z`. -/
theorem alphaIsominimal_pwLe_of_covers {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) {α : O} (hα : α < core) {Y Z : Finset O}
    (hY : AlphaIsominimal Q α Y) (hcov : AlphaCovers Q α Y Z) :
    pwLe Y Z := by
  rcases theorem_3_9_2 cs hα hY.1 with ⟨Z₀, hZ₀_iso, _, hmin⟩
  have hZ₀_eq : Z₀ = Y := hY.2 Z₀ hZ₀_iso.toAlphaCovers (hmin Y (alphaCovers_refl hY.1))
  exact hZ₀_eq ▸ hmin Z hcov

/-- Pointwise inequality for any `α`-isominimal set `Y` (`α < core`) and any covering `h` of
    `[X : Y]` fixing `X` with `nextIndec α ≤ h[Y]`: `y ≤ h y` for all `y ∈ Y`. -/
theorem alphaIsominimal_le_apply {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) {α : O} (hα : α < core) {X Y : Finset O} {h : O → O}
    (hY : AlphaIsominimal Q α Y)
    (hXlt : ∀ x ∈ X, x < nextIndec α) (hXY : IsClosed (X ∪ Y))
    (hcov : IsCoveringOn (relRel Q Y) (Q 1) (X ∪ Y) h)
    (hfix : ∀ x ∈ X, h x = x)
    (hge : ∀ y ∈ Y, nextIndec α ≤ h y) :
    ∀ y ∈ Y, y ≤ h y := by
  let Z := Y.image h
  have hXZ_img : (X ∪ Y).image h = X ∪ Z := by
    rw [Finset.image_union]; congr 1
    ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; rwa [hfix a ha]
    · intro hx; exact ⟨x, hx, hfix x hx⟩
  have hZcl : IsAlphaClosed α Z :=
    isAlphaClosed_iff_exists_closed.mpr
      ⟨fun z hz => by rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; exact hge y hy,
       X, hXlt, hXZ_img ▸ hcov.1.closed_image⟩
  have hcov_X : Covers (relRel Q Y) (relRel Q Z) (X ∪ Y) (X ∪ Z) := by
    refine ⟨h, ⟨hcov.1, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, hXZ_img⟩
    refine ⟨hcov.2 a ha b hb ⟨hq, hcond⟩, ?_⟩
    rcases hcond with rfl | haY
    · exact Or.inl rfl
    · exact Or.inr (Finset.mem_image_of_mem h haY)
  have hcov_α : AlphaCovers Q α Y Z := by
    have hpair := (lemma_3_4_covers hQ hXlt hY.1 hZcl hXY (hXZ_img ▸ hcov.1.closed_image)).mp hcov_X
    exact ⟨hY.1, hZcl, hpair.1, hpair.2⟩
  have hpw := alphaIsominimal_pwLe_of_covers cs hα hY hcov_α
  rcases hpw with ⟨f, hf_mono, hf_img, hf_le⟩
  have hfeq : ∀ y ∈ Y, f y = h y :=
    strictMonoOn_eq_of_image_eq hf_mono (hcov.1.strictMono.mono (by simp)) hf_img rfl
  intro y hy
  rw [← hfeq y hy]
  exact hf_le y hy

/-- If `nextIndec α₁ = nextIndec α₂`, then `α₁`-closure and `α₁`-isominimality coincide
    with `α₂`-closure and `α₂`-isominimality. -/
theorem isAlphaClosed_of_nextIndec_eq {α₁ α₂ : O} (h : nextIndec α₁ = nextIndec α₂) {Y : Finset O} :
    IsAlphaClosed α₁ Y ↔ IsAlphaClosed α₂ Y := by
  simp only [IsAlphaClosed, h]

theorem alphaBase_of_nextIndec_eq {α₁ α₂ : O} (h : nextIndec α₁ = nextIndec α₂) (Y : Finset O) :
    alphaBase α₁ Y = alphaBase α₂ Y := by
  simp only [alphaBase, h]

theorem alphaCovers_of_nextIndec_eq {Q : Rows} {α₁ α₂ : O} (h : nextIndec α₁ = nextIndec α₂)
    {Y Z : Finset O} : AlphaCovers Q α₁ Y Z ↔ AlphaCovers Q α₂ Y Z := by
  simp only [AlphaCovers, isAlphaClosed_of_nextIndec_eq h, alphaBase_of_nextIndec_eq h]

theorem alphaIsominimal_of_nextIndec_eq {Q : Rows} {α₁ α₂ : O} (h : nextIndec α₁ = nextIndec α₂)
    {Y : Finset O} : AlphaIsominimal Q α₁ Y ↔ AlphaIsominimal Q α₂ Y := by
  simp only [AlphaIsominimal, isAlphaClosed_of_nextIndec_eq h, alphaCovers_of_nextIndec_eq h]

/-- The empty set is vacuously `α`-isominimal for every `α`. -/
theorem alphaIsominimal_empty (Q : Rows) (α : O) : AlphaIsominimal Q α ∅ := by
  refine ⟨⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩,
    fun Z _ hpw => ?_⟩
  rcases hpw with ⟨f, _, hf_img, _⟩
  exact Finset.image_eq_empty.mp hf_img

/-- A finite union of `α`-isominimal sets is `α`-isominimal. -/
theorem alphaIsominimal_biUnion {Q : Rows} (hQ : presents (· ≤ 1) true Q) {α : O}
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Finset O)
    (hf : ∀ i ∈ s, AlphaIsominimal Q α (f i)) :
    AlphaIsominimal Q α (s.biUnion f) := by
  induction s using Finset.induction_on with
  | empty => simpa using alphaIsominimal_empty Q α
  | @insert a t ha ih =>
    rw [Finset.biUnion_insert]
    exact alphaIsominimal_union hQ (hf a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Helper: if `Y` is `α`-closed and `Z` is `α`-covered by `Y` with `Z ≤_pw Y`, then for any
    closed base `X < nextIndec α` with `X ∪ Y` and `X ∪ Z` closed, there is a covering `h` of
    `[X : Y]` onto `[X : Z]` fixing `X` and satisfying `h y ≤ y` for all `y ∈ Y`. -/
private lemma exists_covering_of_alphaCovers_pwLe {Q : Rows} (hQ : presents (· ≤ 1) true Q)
    {α : O} {X Y Z : Finset O}
    (hXlt : ∀ x ∈ X, x < nextIndec α)
    (hY : IsAlphaClosed α Y) (hZ : IsAlphaClosed α Z)
    (hXY : IsClosed (X ∪ Y)) (hXZ : IsClosed (X ∪ Z))
    (hcov : AlphaCovers Q α Y Z) (hpw : pwLe Z Y) :
    ∃ h : O → O, IsCoveringOn (relRel Q Y) (relRel Q Z) (X ∪ Y) h ∧
      (X ∪ Y).image h = X ∪ Z ∧ (∀ x ∈ X, h x = x) ∧ Y.image h = Z ∧ ∀ y ∈ Y, h y ≤ y := by
  have hcov_X : Covers (relRel Q Y) (relRel Q Z) (X ∪ Y) (X ∪ Z) :=
    (lemma_3_4_covers hQ hXlt hY hZ hXY hXZ).mpr ⟨hcov.2.2.1, hcov.2.2.2⟩
  rcases hcov_X with ⟨h, hh_cov, hh_img⟩
  have hXltY : ∀ x ∈ X, ∀ y ∈ Y, x < y := fun x hx y hy => lt_of_lt_of_le (hXlt x hx) (hY.1 y hy)
  have hXltZ : ∀ x ∈ X, ∀ z ∈ Z, x < z := fun x hx z hz => lt_of_lt_of_le (hXlt x hx) (hZ.1 z hz)
  have ⟨hfix, hYimg⟩ :=
    strictMonoOn_fixes_left_of_union hXltY hXltZ hh_cov.1.strictMono hh_img
  have hle : ∀ y ∈ Y, h y ≤ y := by
    rcases hpw with ⟨f, hf_mono, hf_img, hf_le⟩
    have hcomp_mono : StrictMonoOn (f ∘ h) (Y : Set O) := by
      intro a ha b hb hab
      exact hf_mono (hYimg ▸ Finset.mem_image_of_mem h ha)
        (hYimg ▸ Finset.mem_image_of_mem h hb)
        (hh_cov.1.strictMono (Finset.mem_union_right X ha) (Finset.mem_union_right X hb) hab)
    have hcomp_img : Y.image (f ∘ h) = Y := by
      rw [← Finset.image_image, hYimg, hf_img]
    have hcomp_id : ∀ y ∈ Y, (f ∘ h) y = y :=
      strictMonoOn_eq_of_image_eq hcomp_mono (fun _ _ _ _ h => h) hcomp_img (by simp)
    intro y hy
    have h1 := hf_le (h y) (hYimg ▸ Finset.mem_image_of_mem h hy)
    rwa [show f (h y) = y from hcomp_id y hy] at h1
  exact ⟨h, hh_cov, hh_img, hfix, hYimg, hle⟩

private lemma anf_sum_self (a : O) : (anf a).sum = a := by
  have hid : IsClosedArithEmb (acl a) id :=
    ⟨fun _ _ _ _ h => h, rfl, fun _ _ _ _ _ => rfl, by simpa using isClosed_acl a, fun _ _ => Iff.rfl⟩
  have h := hid.eq_extendArith (isClosed_acl a) (self_mem_acl a)
  simpa [extendArith] using h.symm

/-- Adding non-indecomposable sums to an `α`-isominimal set preserves `α`-isominimality
    provided the result is `α`-closed and introduces no new indecomposables. -/
theorem alphaIsominimal_of_same_indecs {Q : Rows} (hQ : presents (· ≤ 1) true Q) {α : O}
    {M₀ M : Finset O} (hsub : M₀ ⊆ M) (hM₀ : AlphaIsominimal Q α M₀) (hMcl : IsAlphaClosed α M)
    (hind : ∀ c ∈ indecs M, c ∈ M₀) :
    AlphaIsominimal Q α M := by
  refine ⟨hMcl, fun Z hcov hpw => ?_⟩
  let X := alphaBase α M ∪ alphaBase α Z
  have hXlt : ∀ x ∈ X, x < nextIndec α := fun x hx => by
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact alphaBase_lt α M x hx1
    · exact alphaBase_lt α Z x hx2
  have hXcl : IsClosed X := (alphaBase_closed α M).union (alphaBase_closed α Z)
  have hXM : IsClosed (X ∪ M) := by
    have h1 := (isAlphaClosed_iff_alphaBase_union_closed.mp hMcl).2
    have heq : X ∪ M = (alphaBase α M ∪ M) ∪ alphaBase α Z := by
      ext a; simp only [X, Finset.mem_union]; tauto
    rw [heq]; exact h1.union (alphaBase_closed α Z)
  have hXZ : IsClosed (X ∪ Z) := by
    have h1 := (isAlphaClosed_iff_alphaBase_union_closed.mp hcov.2.1).2
    have heq : X ∪ Z = (alphaBase α Z ∪ Z) ∪ alphaBase α M := by
      ext a; simp only [X, Finset.mem_union]; tauto
    rw [heq]; exact h1.union (alphaBase_closed α M)
  have hXM₀ : IsClosed (X ∪ M₀) := by
    refine ⟨hXcl.1.mono Finset.subset_union_left, fun z hz c hc => ?_⟩
    rcases Finset.mem_union.mp hz with hzX | hzM₀
    · exact Finset.mem_union_left M₀ (hXcl.2 z hzX hc)
    · by_cases hclt : c < nextIndec α
      · rcases Finset.mem_union.mp (hXM.2 z (Finset.mem_union_right X (hsub hzM₀)) hc) with hcX | hcM
        · exact Finset.mem_union_left M₀ hcX
        · exact absurd (hMcl.1 c hcM) (not_le_of_gt hclt)
      · exact Finset.mem_union_right X (hM₀.1.2 z hzM₀ c hc (le_of_not_gt hclt))
  rcases exists_covering_of_alphaCovers_pwLe hQ hXlt hMcl hcov.2.1 hXM hXZ hcov hpw with
    ⟨h, hh_cov, _, hfix, hMimg, hle⟩
  -- Restrict `h` to `X ∪ M₀`
  let Z₀ := M₀.image h
  have hXZ₀_img : (X ∪ M₀).image h = X ∪ Z₀ := by
    rw [Finset.image_union]; congr 1
    ext x; simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩; rwa [hfix a ha]
    · intro hx; exact ⟨x, hx, hfix x hx⟩
  have hh_M₀_emb : IsClosedArithEmb (X ∪ M₀) h :=
    hh_cov.1.mono (Finset.union_subset_union_right hsub) hXM₀
  have hZ₀_ge : ∀ z ∈ Z₀, nextIndec α ≤ z := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
    exact hcov.2.1.1 (h m) (hMimg ▸ Finset.mem_image_of_mem h (hsub hm))
  have hZ₀_cl : IsAlphaClosed α Z₀ :=
    isAlphaClosed_iff_exists_closed.mpr ⟨hZ₀_ge, X, hXlt, hXZ₀_img ▸ hh_M₀_emb.closed_image⟩
  have hcov_M₀_X : Covers (relRel Q M₀) (relRel Q Z₀) (X ∪ M₀) (X ∪ Z₀) := by
    refine ⟨h, ⟨hh_M₀_emb, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, hXZ₀_img⟩
    have hq' := (hh_cov.2 a (Finset.union_subset_union_right hsub ha)
      b (Finset.union_subset_union_right hsub hb) ⟨hq, hcond.imp id (fun h => hsub h)⟩).1
    exact ⟨hq', hcond.imp (fun h => by subst h; rfl) (fun haM₀ => Finset.mem_image_of_mem h haM₀)⟩
  have hcov_M₀ : AlphaCovers Q α M₀ Z₀ := by
    have hpair := (lemma_3_4_covers hQ hXlt hM₀.1 hZ₀_cl hXM₀ (hXZ₀_img ▸ hh_M₀_emb.closed_image)).mp hcov_M₀_X
    exact ⟨hM₀.1, hZ₀_cl, hpair.1, hpair.2⟩
  have hZ₀_eq : Z₀ = M₀ := hM₀.2 Z₀ hcov_M₀
    (pwLe_of_strictMonoOn_le (hh_M₀_emb.strictMono.mono (by simp)) rfl (fun m hm => hle m (hsub hm)))
  have hh_fix_M₀ : ∀ m ∈ M₀, h m = m :=
    strictMonoOn_eq_of_image_eq (hh_M₀_emb.strictMono.mono (by simp)) (fun _ _ _ _ h => h) hZ₀_eq (by simp)
  -- `h` fixes every indecomposable in `X ∪ M`, hence fixes all of `M`.
  have hh_fix_M : ∀ m ∈ M, h m = m := by
    intro m hm
    rw [hh_cov.1.eq_extendArith hXM (Finset.mem_union_right X hm)]
    change ((anf m).map h).sum = m
    have hmap : (anf m).map h = (anf m).map id := by
      apply List.map_congr_left
      intro c hc
      have hc_ind : Indec c := indec_of_mem_anf hc
      rcases Finset.mem_union.mp (hXM.2 m (Finset.mem_union_right X hm) (mem_acl_of_mem_anf hc)) with hcX | hcM
      · exact hfix c hcX
      · exact hh_fix_M₀ c (hind c (Finset.mem_filter.mpr ⟨hcM, hc_ind⟩))
    rw [hmap, List.map_id, anf_sum_self]
  rw [← hMimg]
  ext z; simp only [Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩; rwa [hh_fix_M m hm]
  · intro hz; exact ⟨z, hz, hh_fix_M z hz⟩

/-- Lemma 4.1 (Carlson & Wilken 2012): Splitting an `α`-isominimal set at a gap with
    no `≤₁`-edges crossing from `Y₁` to `Y₂` and `min Y₂` indecomposable. -/
theorem lemma_4_1 {Q : Rows} (hQ : presents (· ≤ 1) true Q) {α : O}
    {Y₁ Y₂ : Finset O} (hY₁_ne : Y₁.Nonempty) (hY₂_ne : Y₂.Nonempty)
    (hlt : ∀ a ∈ Y₁, ∀ b ∈ Y₂, a < b)
    (hcl : IsAlphaClosed α (Y₁ ∪ Y₂))
    (hmin_ind : Indec (Y₂.min' hY₂_ne))
    (hno_edge : ∀ a ∈ Y₁, ∀ b ∈ Y₂, ¬ Q 1 a b) :
    AlphaIsominimal Q α (Y₁ ∪ Y₂) ↔
      AlphaIsominimal Q α Y₁ ∧ AlphaIsominimal Q (Y₁.max' hY₁_ne) Y₂ := by
  let α' := Y₁.max' hY₁_ne
  have hα'_mem : α' ∈ Y₁ := Finset.max'_mem Y₁ hY₁_ne
  have hα_le_α' : α ≤ α' := le_trans (le_of_lt (nextIndec_isLeast α).1.2)
    (hcl.1 α' (Finset.mem_union_left Y₂ hα'_mem))
  have hnext_le_Y₂ : ∀ b ∈ Y₂, nextIndec α' ≤ b := fun b hb =>
    le_trans (nextIndec_le_of_indec_of_lt hmin_ind (hlt α' hα'_mem _ (Finset.min'_mem Y₂ hY₂_ne)))
      (Finset.min'_le Y₂ b hb)
  have hY₁_lt_next : ∀ a ∈ Y₁, a < nextIndec α' := fun a ha =>
    lt_of_le_of_lt (Finset.le_max' Y₁ a ha) (nextIndec_isLeast α').1.2
  have hY₁_cl : IsAlphaClosed α Y₁ := by
    refine ⟨fun a ha => hcl.1 a (Finset.mem_union_left Y₂ ha), fun a ha c hc hcge => ?_⟩
    rcases Finset.mem_union.mp (hcl.2 a (Finset.mem_union_left Y₂ ha) c hc hcge) with hcY₁ | hcY₂
    · exact hcY₁
    · exact absurd (le_of_mem_acl hc) (not_le_of_gt (hlt a ha c hcY₂))
  have hY₂_eq_filter : (Y₁ ∪ Y₂).filter (nextIndec α' ≤ ·) = Y₂ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hxY₁ | hxY₂, hge⟩
      · exact absurd hge (not_le_of_gt (hY₁_lt_next x hxY₁))
      · exact hxY₂
    · intro hxY₂; exact ⟨Or.inr hxY₂, hnext_le_Y₂ x hxY₂⟩
  constructor
  · -- `(⇒)`
    intro hY
    refine ⟨⟨hY₁_cl, fun Z₁ hcov₁ hpw₁ => ?_⟩, hY₂_eq_filter ▸ lemma_3_7_4 hQ hα_le_α' hY⟩
    let X := alphaBase α (Y₁ ∪ Y₂) ∪ alphaBase α Z₁
    have hXlt : ∀ x ∈ X, x < nextIndec α := fun x hx => by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact alphaBase_lt α (Y₁ ∪ Y₂) x hx1
      · exact alphaBase_lt α Z₁ x hx2
    have hXcl : IsClosed X := (alphaBase_closed α (Y₁ ∪ Y₂)).union (alphaBase_closed α Z₁)
    have hXY : IsClosed (X ∪ (Y₁ ∪ Y₂)) := by
      have h1 := (isAlphaClosed_iff_alphaBase_union_closed.mp hcl).2
      have heq : X ∪ (Y₁ ∪ Y₂) = (alphaBase α (Y₁ ∪ Y₂) ∪ (Y₁ ∪ Y₂)) ∪ alphaBase α Z₁ := by
        ext a; simp only [X, Finset.mem_union]; tauto
      rw [heq]; exact h1.union (alphaBase_closed α Z₁)
    have hXY₁ : IsClosed (X ∪ Y₁) := by
      refine ⟨hXcl.1.mono Finset.subset_union_left, fun z hz c hc => ?_⟩
      rcases Finset.mem_union.mp hz with hzX | hzY₁
      · exact Finset.mem_union_left Y₁ (hXcl.2 z hzX hc)
      · by_cases hclt : c < nextIndec α
        · rcases Finset.mem_union.mp (hXY.2 z (Finset.mem_union_right X (Finset.mem_union_left Y₂ hzY₁)) hc) with hcX | hcY
          · exact Finset.mem_union_left Y₁ hcX
          · exact absurd (hcl.1 c hcY) (not_le_of_gt hclt)
        · exact Finset.mem_union_right X (hY₁_cl.2 z hzY₁ c hc (le_of_not_gt hclt))
    have hXZ₁ : IsClosed (X ∪ Z₁) := by
      have h1 := (isAlphaClosed_iff_alphaBase_union_closed.mp hcov₁.2.1).2
      have heq : X ∪ Z₁ = (alphaBase α Z₁ ∪ Z₁) ∪ alphaBase α (Y₁ ∪ Y₂) := by
        ext a; simp only [X, Finset.mem_union]; tauto
      rw [heq]; exact h1.union (alphaBase_closed α (Y₁ ∪ Y₂))
    rcases exists_covering_of_alphaCovers_pwLe hQ hXlt hY₁_cl hcov₁.2.1 hXY₁ hXZ₁ hcov₁ hpw₁ with
      ⟨h, hh_cov, _, hfix, hY₁img, hle₁⟩
    -- Extend `h` to `f := extendArith g` on `X ∪ (Y₁ ∪ Y₂)` fixing indecomposables in `Y₂`.
    let g : O → O := fun c => if c ∈ Y₂ then c else h c
    let f : O → O := extendArith g
    have hg_mono : StrictMonoOn g (indecs (X ∪ (Y₁ ∪ Y₂)) : Set O) := by
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).1
      have hb' := (Finset.mem_filter.mp hb).1
      simp only [g]
      by_cases ha₂ : a ∈ Y₂ <;> by_cases hb₂ : b ∈ Y₂
      · rw [if_pos ha₂, if_pos hb₂]; exact hab
      · exfalso
        have hb1 : b ∈ X ∪ Y₁ := by
          rcases Finset.mem_union.mp hb' with hbX | hbY
          · exact Finset.mem_union_left Y₁ hbX
          · exact Finset.mem_union_right X ((Finset.mem_union.mp hbY).resolve_right hb₂)
        rcases Finset.mem_union.mp hb1 with hbX | hbY₁
        · exact not_lt_of_ge (hcl.1 a (Finset.mem_union_right Y₁ ha₂)) (lt_trans hab (hXlt b hbX))
        · exact not_lt_of_ge (le_of_lt (hlt b hbY₁ a ha₂)) hab
      · rw [if_neg ha₂, if_pos hb₂]
        have ha1 : a ∈ X ∪ Y₁ := by
          rcases Finset.mem_union.mp ha' with haX | haY
          · exact Finset.mem_union_left Y₁ haX
          · exact Finset.mem_union_right X ((Finset.mem_union.mp haY).resolve_right ha₂)
        rcases Finset.mem_union.mp ha1 with haX | haY₁
        · rw [hfix a haX]; exact lt_of_lt_of_le (hXlt a haX) (hcl.1 b (Finset.mem_union_right Y₁ hb₂))
        · exact lt_of_le_of_lt (hle₁ a haY₁) (hlt a haY₁ b hb₂)
      · rw [if_neg ha₂, if_neg hb₂]
        have ha1 : a ∈ X ∪ Y₁ := by
          rcases Finset.mem_union.mp ha' with haX | haY
          · exact Finset.mem_union_left Y₁ haX
          · exact Finset.mem_union_right X ((Finset.mem_union.mp haY).resolve_right ha₂)
        have hb1 : b ∈ X ∪ Y₁ := by
          rcases Finset.mem_union.mp hb' with hbX | hbY
          · exact Finset.mem_union_left Y₁ hbX
          · exact Finset.mem_union_right X ((Finset.mem_union.mp hbY).resolve_right hb₂)
        exact hh_cov.1.strictMono ha1 hb1 hab
    have hg_ind : ∀ c ∈ indecs (X ∪ (Y₁ ∪ Y₂)), Indec (g c) := by
      intro c hc
      have hc' := (Finset.mem_filter.mp hc).1
      have hc_ind := (Finset.mem_filter.mp hc).2
      simp only [g]
      by_cases hc₂ : c ∈ Y₂
      · rw [if_pos hc₂]; exact hc_ind
      · rw [if_neg hc₂]
        have hc1 : c ∈ X ∪ Y₁ := by
          rcases Finset.mem_union.mp hc' with hcX | hcY
          · exact Finset.mem_union_left Y₁ hcX
          · exact Finset.mem_union_right X ((Finset.mem_union.mp hcY).resolve_right hc₂)
        exact (hh_cov.1.map_indec c hc1).mp hc_ind
    have hf_emb : IsClosedArithEmb (X ∪ (Y₁ ∪ Y₂)) f :=
      extendArith_isClosedArithEmb hXY hg_mono hg_ind
    have hf_eq_h : ∀ a ∈ X ∪ Y₁, f a = h a := by
      intro a ha
      rw [hh_cov.1.eq_extendArith hXY₁ ha]
      change ((anf a).map g).sum = ((anf a).map h).sum
      congr 1; apply List.map_congr_left
      intro c hc
      have hc1 : c ∈ X ∪ Y₁ := hXY₁.2 a ha (mem_acl_of_mem_anf hc)
      have hc_not_Y₂ : c ∉ Y₂ := by
        intro hc₂
        rcases Finset.mem_union.mp hc1 with hcX | hcY₁
        · exact not_lt_of_ge (hcl.1 c (Finset.mem_union_right Y₁ hc₂)) (hXlt c hcX)
        · exact lt_irrefl c (hlt c hcY₁ c hc₂)
      simp only [g, if_neg hc_not_Y₂]
    have hg_le : ∀ c ∈ indecs (X ∪ (Y₁ ∪ Y₂)), g c ≤ c := by
      intro c hc
      have hc' := (Finset.mem_filter.mp hc).1
      simp only [g]
      by_cases hc₂ : c ∈ Y₂
      · rw [if_pos hc₂]
      · rw [if_neg hc₂]
        rcases Finset.mem_union.mp hc' with hcX | hcY
        · rw [hfix c hcX]
        · exact hle₁ c ((Finset.mem_union.mp hcY).resolve_right hc₂)
    have hf_le : ∀ a ∈ X ∪ (Y₁ ∪ Y₂), f a ≤ a := by
      intro a ha
      change ((anf a).map g).sum ≤ a
      conv_rhs => rw [← anf_sum_self a]
      have hsub_ind : ∀ c ∈ anf a, g c ≤ c := fun c hc =>
        hg_le c (Finset.mem_filter.mpr ⟨hXY.2 a ha (mem_acl_of_mem_anf hc), indec_of_mem_anf hc⟩)
      clear ha
      induction (anf a) with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hsub_ind c (by simp)) (ih (fun d hd => hsub_ind d (by simp [hd])))
    let Z := (Y₁ ∪ Y₂).image f
    have hXZ_img : (X ∪ (Y₁ ∪ Y₂)).image f = X ∪ Z := by
      rw [Finset.image_union]; congr 1
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [hf_eq_h a (Finset.mem_union_left Y₁ ha), hfix a ha]
      · intro hx; exact ⟨x, hx, by rw [hf_eq_h x (Finset.mem_union_left Y₁ hx), hfix x hx]⟩
    have hZ_ge : ∀ z ∈ Z, nextIndec α ≤ z := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      rcases Finset.mem_union.mp hy with hy₁ | hy₂
      · rw [hf_eq_h y (Finset.mem_union_right X hy₁)]
        exact hcov₁.2.1.1 (h y) (hY₁img ▸ Finset.mem_image_of_mem h hy₁)
      · have hmin_mem : Y₂.min' hY₂_ne ∈ Y₂ := Finset.min'_mem Y₂ hY₂_ne
        have hf_min : f (Y₂.min' hY₂_ne) = Y₂.min' hY₂_ne := by
          simp [f, extendArith_of_indec g hmin_ind, g, hmin_mem]
        have hle_y : f (Y₂.min' hY₂_ne) ≤ f y := by
          rcases eq_or_lt_of_le (Finset.min'_le Y₂ y hy₂) with heq | hlt'
          · exact le_of_eq (congrArg f heq)
          · exact le_of_lt (hf_emb.strictMono (Finset.mem_union_right X (Finset.mem_union_right Y₁ hmin_mem))
              (Finset.mem_union_right X (Finset.mem_union_right Y₁ hy₂)) hlt')
        exact le_trans (hcl.1 _ (Finset.mem_union_right Y₁ hmin_mem)) (hf_min ▸ hle_y)
    have hZ_cl : IsAlphaClosed α Z :=
      isAlphaClosed_iff_exists_closed.mpr ⟨hZ_ge, X, hXlt, hXZ_img ▸ hf_emb.closed_image⟩
    have hcov_Z_X : Covers (relRel Q (Y₁ ∪ Y₂)) (relRel Q Z) (X ∪ (Y₁ ∪ Y₂)) (X ∪ Z) := by
      refine ⟨f, ⟨hf_emb, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, hXZ_img⟩
      rcases eq_or_lt_of_le (presented_row_le hQ (by decide) hq) with rfl | hlt_ab
      · exact ⟨row_reflexive hQ one_pos (by decide) _, Or.inl rfl⟩
      · have haY : a ∈ Y₁ ∪ Y₂ := hcond.resolve_left (ne_of_lt hlt_ab)
        refine ⟨?_, Or.inr (Finset.mem_image_of_mem f haY)⟩
        rcases Finset.mem_union.mp haY with haY₁ | haY₂
        · have hbY₁ : b ∈ Y₁ := by
            rcases Finset.mem_union.mp hb with hbX | hbY
            · exact absurd (lt_trans (hXlt b hbX) (lt_of_le_of_lt (hY₁_cl.1 a haY₁) hlt_ab)) (lt_irrefl _)
            · rcases Finset.mem_union.mp hbY with hbY₁ | hbY₂
              · exact hbY₁
              · exact absurd hq (hno_edge a haY₁ b hbY₂)
          rw [hf_eq_h a (Finset.mem_union_right X haY₁), hf_eq_h b (Finset.mem_union_right X hbY₁)]
          exact (hh_cov.2 a (Finset.mem_union_right X haY₁) b (Finset.mem_union_right X hbY₁) ⟨hq, Or.inr haY₁⟩).1
        · have ha_ind : Indec a := (limit_indec_of_strict_rowOne hQ hq hlt_ab).1
          have hfa_eq : f a = a := by simp [f, extendArith_of_indec g ha_ind, g, haY₂]
          rw [hfa_eq]
          have ha_lt_fb : a < f b := hfa_eq ▸ hf_emb.strictMono ha hb hlt_ab
          exact row_between hQ (by decide) hq (le_of_lt ha_lt_fb) (hf_le b hb)
    have hcov_Z : AlphaCovers Q α (Y₁ ∪ Y₂) Z := by
      have hpair := (lemma_3_4_covers hQ hXlt hcl hZ_cl hXY (hXZ_img ▸ hf_emb.closed_image)).mp hcov_Z_X
      exact ⟨hcl, hZ_cl, hpair.1, hpair.2⟩
    have hZ_eq : Z = Y₁ ∪ Y₂ := hY.2 Z hcov_Z
      (pwLe_of_strictMonoOn_le (hf_emb.strictMono.mono (by simp)) rfl
        (fun y hy => hf_le y (Finset.mem_union_right X hy)))
    have hf_fix : ∀ y ∈ Y₁ ∪ Y₂, f y = y :=
      strictMonoOn_eq_of_image_eq (hf_emb.strictMono.mono (by simp)) (fun _ _ _ _ h => h) hZ_eq (by simp)
    rw [← hY₁img]
    ext z; simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hf_eq_h y (Finset.mem_union_right X hy), hf_fix y (Finset.mem_union_left Y₂ hy)]
      exact hy
    · intro hz
      exact ⟨z, hz, by rw [← hf_eq_h z (Finset.mem_union_right X hz), hf_fix z (Finset.mem_union_left Y₂ hz)]⟩
  · -- `(⇐)`
    rintro ⟨hY₁, hY₂⟩
    refine ⟨hcl, fun Z hcov hpw => ?_⟩
    let X := alphaBase α (Y₁ ∪ Y₂) ∪ alphaBase α Z
    have hXlt : ∀ x ∈ X, x < nextIndec α := fun x hx => by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · exact alphaBase_lt α (Y₁ ∪ Y₂) x hx1
      · exact alphaBase_lt α Z x hx2
    have hXcl : IsClosed X := (alphaBase_closed α (Y₁ ∪ Y₂)).union (alphaBase_closed α Z)
    have hXY : IsClosed (X ∪ (Y₁ ∪ Y₂)) := by
      have h1 := (isAlphaClosed_iff_alphaBase_union_closed.mp hcl).2
      have heq : X ∪ (Y₁ ∪ Y₂) = (alphaBase α (Y₁ ∪ Y₂) ∪ (Y₁ ∪ Y₂)) ∪ alphaBase α Z := by
        ext a; simp only [X, Finset.mem_union]; tauto
      rw [heq]; exact h1.union (alphaBase_closed α Z)
    have hXZ : IsClosed (X ∪ Z) := by
      have h1 := (isAlphaClosed_iff_alphaBase_union_closed.mp hcov.2.1).2
      have heq : X ∪ Z = (alphaBase α Z ∪ Z) ∪ alphaBase α (Y₁ ∪ Y₂) := by
        ext a; simp only [X, Finset.mem_union]; tauto
      rw [heq]; exact h1.union (alphaBase_closed α (Y₁ ∪ Y₂))
    rcases exists_covering_of_alphaCovers_pwLe hQ hXlt hcl hcov.2.1 hXY hXZ hcov hpw with
      ⟨h, hh_cov, _, hfix, hYimg, hle⟩
    -- Step 1: `h` fixes `Y₁` by `α`-isominimality of `Y₁`.
    have hXY₁ : IsClosed (X ∪ Y₁) := by
      refine ⟨hXcl.1.mono Finset.subset_union_left, fun z hz c hc => ?_⟩
      rcases Finset.mem_union.mp hz with hzX | hzY₁
      · exact Finset.mem_union_left Y₁ (hXcl.2 z hzX hc)
      · by_cases hclt : c < nextIndec α
        · rcases Finset.mem_union.mp (hXY.2 z (Finset.mem_union_right X (Finset.mem_union_left Y₂ hzY₁)) hc) with hcX | hcY
          · exact Finset.mem_union_left Y₁ hcX
          · exact absurd (hcl.1 c hcY) (not_le_of_gt hclt)
        · exact Finset.mem_union_right X (hY₁_cl.2 z hzY₁ c hc (le_of_not_gt hclt))
    let Z₁ := Y₁.image h
    have hXZ₁_img : (X ∪ Y₁).image h = X ∪ Z₁ := by
      rw [Finset.image_union]; congr 1
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [hfix a ha]
      · intro hx; exact ⟨x, hx, hfix x hx⟩
    have hh_Y₁_emb : IsClosedArithEmb (X ∪ Y₁) h :=
      hh_cov.1.mono (Finset.union_subset_union_right Finset.subset_union_left) hXY₁
    have hZ₁_ge : ∀ z ∈ Z₁, nextIndec α ≤ z := fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      exact hcov.2.1.1 (h y) (hYimg ▸ Finset.mem_image_of_mem h (Finset.mem_union_left Y₂ hy))
    have hZ₁_cl : IsAlphaClosed α Z₁ :=
      isAlphaClosed_iff_exists_closed.mpr ⟨hZ₁_ge, X, hXlt, hXZ₁_img ▸ hh_Y₁_emb.closed_image⟩
    have hcov_Y₁_X : Covers (relRel Q Y₁) (relRel Q Z₁) (X ∪ Y₁) (X ∪ Z₁) := by
      refine ⟨h, ⟨hh_Y₁_emb, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, hXZ₁_img⟩
      have hq' := (hh_cov.2 a (Finset.union_subset_union_right Finset.subset_union_left ha)
        b (Finset.union_subset_union_right Finset.subset_union_left hb)
        ⟨hq, hcond.imp id (fun ha₁ => Finset.mem_union_left Y₂ ha₁)⟩).1
      exact ⟨hq', hcond.imp (fun h => by subst h; rfl) (fun ha₁ => Finset.mem_image_of_mem h ha₁)⟩
    have hcov_Y₁ : AlphaCovers Q α Y₁ Z₁ := by
      have hpair := (lemma_3_4_covers hQ hXlt hY₁.1 hZ₁_cl hXY₁ (hXZ₁_img ▸ hh_Y₁_emb.closed_image)).mp hcov_Y₁_X
      exact ⟨hY₁.1, hZ₁_cl, hpair.1, hpair.2⟩
    have hZ₁_eq : Z₁ = Y₁ := hY₁.2 Z₁ hcov_Y₁
      (pwLe_of_strictMonoOn_le (hh_Y₁_emb.strictMono.mono (by simp)) rfl
        (fun y hy => hle y (Finset.mem_union_left Y₂ hy)))
    have hh_fix_Y₁ : ∀ y ∈ Y₁, h y = y :=
      strictMonoOn_eq_of_image_eq (hh_Y₁_emb.strictMono.mono (by simp)) (fun _ _ _ _ h => h) hZ₁_eq (by simp)
    -- Step 2: `h` fixes `Y₂` by `α'`-isominimality of `Y₂`.
    let X' := X ∪ Y₁
    let Z₂ := Y₂.image h
    have hX'lt : ∀ x ∈ X', x < nextIndec α' := fun x hx => by
      rcases Finset.mem_union.mp hx with hxX | hxY₁
      · exact lt_of_lt_of_le (hXlt x hxX) (nextIndec_mono hα_le_α')
      · exact hY₁_lt_next x hxY₁
    have hX'fix : ∀ x ∈ X', h x = x := fun x hx => by
      rcases Finset.mem_union.mp hx with hxX | hxY₁
      · exact hfix x hxX
      · exact hh_fix_Y₁ x hxY₁
    have hX'Y₂_eq : X' ∪ Y₂ = X ∪ (Y₁ ∪ Y₂) := Finset.union_assoc X Y₁ Y₂
    have hX'Z₂_img : (X' ∪ Y₂).image h = X' ∪ Z₂ := by
      rw [Finset.image_union]; congr 1
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [hX'fix a ha]
      · intro hx; exact ⟨x, hx, hX'fix x hx⟩
    have hZ₂_ge : ∀ z ∈ Z₂, nextIndec α' ≤ z := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have hmin_mem : Y₂.min' hY₂_ne ∈ Y₂ := Finset.min'_mem Y₂ hY₂_ne
      have hmin_ind' : Indec (h (Y₂.min' hY₂_ne)) :=
        (hh_cov.1.map_indec _ (Finset.mem_union_right X (Finset.mem_union_right Y₁ hmin_mem))).mp hmin_ind
      have hα'_lt : α' < h (Y₂.min' hY₂_ne) := by
        rw [← hh_fix_Y₁ α' hα'_mem]
        exact hh_cov.1.strictMono (Finset.mem_union_right X (Finset.mem_union_left Y₂ hα'_mem))
          (Finset.mem_union_right X (Finset.mem_union_right Y₁ hmin_mem)) (hlt α' hα'_mem _ hmin_mem)
      have hnext_le_min : nextIndec α' ≤ h (Y₂.min' hY₂_ne) :=
        nextIndec_le_of_indec_of_lt hmin_ind' hα'_lt
      rcases eq_or_lt_of_le (Finset.min'_le Y₂ y hy) with heq | hlt'
      · exact heq ▸ hnext_le_min
      · exact le_trans hnext_le_min (le_of_lt (hh_cov.1.strictMono
          (Finset.mem_union_right X (Finset.mem_union_right Y₁ hmin_mem))
          (Finset.mem_union_right X (Finset.mem_union_right Y₁ hy)) hlt'))
    have hZ₂_cl : IsAlphaClosed α' Z₂ :=
      isAlphaClosed_iff_exists_closed.mpr ⟨hZ₂_ge, X', hX'lt, hX'Z₂_img ▸ hX'Y₂_eq ▸ hh_cov.1.closed_image⟩
    have hcov_Y₂_X' : Covers (relRel Q Y₂) (relRel Q Z₂) (X' ∪ Y₂) (X' ∪ Z₂) := by
      refine ⟨h, ⟨hX'Y₂_eq ▸ hh_cov.1, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, hX'Z₂_img⟩
      have hq' := (hh_cov.2 a (hX'Y₂_eq ▸ ha) b (hX'Y₂_eq ▸ hb)
        ⟨hq, hcond.imp id (fun ha₂ => Finset.mem_union_right Y₁ ha₂)⟩).1
      exact ⟨hq', hcond.imp (fun h => by subst h; rfl) (fun ha₂ => Finset.mem_image_of_mem h ha₂)⟩
    have hcov_Y₂ : AlphaCovers Q α' Y₂ Z₂ := by
      have hpair := (lemma_3_4_covers hQ hX'lt hY₂.1 hZ₂_cl (hX'Y₂_eq ▸ hXY)
        (hX'Z₂_img ▸ hX'Y₂_eq ▸ hh_cov.1.closed_image)).mp hcov_Y₂_X'
      exact ⟨hY₂.1, hZ₂_cl, hpair.1, hpair.2⟩
    have hZ₂_eq : Z₂ = Y₂ := hY₂.2 Z₂ hcov_Y₂
      (pwLe_of_strictMonoOn_le ((hX'Y₂_eq ▸ hh_cov.1).strictMono.mono (by simp)) rfl
        (fun y hy => hle y (Finset.mem_union_right Y₁ hy)))
    have hh_fix_Y₂ : ∀ y ∈ Y₂, h y = y :=
      strictMonoOn_eq_of_image_eq ((hX'Y₂_eq ▸ hh_cov.1).strictMono.mono (by simp))
        (fun _ _ _ _ h => h) hZ₂_eq (by simp)
    rw [← hYimg]
    ext z; simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases Finset.mem_union.mp hy with hy₁ | hy₂
      · rw [hh_fix_Y₁ y hy₁]; exact Finset.mem_union_left Y₂ hy₁
      · rw [hh_fix_Y₂ y hy₂]; exact Finset.mem_union_right Y₁ hy₂
    · intro hz
      rcases Finset.mem_union.mp hz with hz₁ | hz₂
      · exact ⟨z, Finset.mem_union_left Y₂ hz₁, hh_fix_Y₁ z hz₁⟩
      · exact ⟨z, Finset.mem_union_right Y₁ hz₂, hh_fix_Y₂ z hz₂⟩

/-- Lemma 4.2 (Carlson & Wilken 2012): Characterization of `α`-isominimal sets with a given
    least element `β` (assuming some `α`-isominimal set `Y` has least element `β`). -/
theorem lemma_4_2 {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) {α β : O} (hα : α < core) (hβ : β < core)
    {Y Z : Finset O} (hY : AlphaIsominimal Q α Y) (hY_ne : Y.Nonempty) (hY_min : Y.min' hY_ne = β)
    (hZ_cl : IsAlphaClosed α Z) (hZ_ne : Z.Nonempty) (hZ_min : Z.min' hZ_ne = β) :
    AlphaIsominimal Q α Z ↔
      cs.lh β ∈ Z ∧ AlphaIsominimal Q β (Z.filter (nextIndec β ≤ ·)) := by
  have hβ_Z : β ∈ Z := hZ_min ▸ Finset.min'_mem Z hZ_ne
  have hβ_Y : β ∈ Y := hY_min ▸ Finset.min'_mem Y hY_ne
  have hβ_ind : Indec β := hZ_min ▸ indec_min_of_isAlphaClosed hZ_cl hZ_ne
  have hα_le_β : α ≤ β := le_trans (le_of_lt (nextIndec_isLeast α).1.2) (hZ_cl.1 β hβ_Z)
  constructor
  · intro hZ
    exact ⟨theorem_3_9_4 cs hα hZ hβ_Z, lemma_3_7_4 hQ hα_le_β hZ⟩
  · rintro ⟨hlh_Z, hZ_hi⟩
    refine ⟨hZ_cl, fun Z' hcov hpw => ?_⟩
    let Z_hi := Z.filter (nextIndec β ≤ ·)
    let Y_hi := Y.filter (nextIndec β ≤ ·)
    have hY_hi : AlphaIsominimal Q β Y_hi := lemma_3_7_4 hQ hα_le_β hY
    have hYZ_hi : AlphaIsominimal Q β (Y_hi ∪ Z_hi) := alphaIsominimal_union hQ hY_hi hZ_hi
    -- Choose a common closed base `X < nextIndec α` for `Y`, `Z`, `Z'`.
    let X := alphaBase α Y ∪ alphaBase α Z ∪ alphaBase α Z'
    have hXlt : ∀ x ∈ X, x < nextIndec α := fun x hx => by
      rcases Finset.mem_union.mp hx with hx1 | hx3
      · rcases Finset.mem_union.mp hx1 with hx1' | hx2
        · exact alphaBase_lt α Y x hx1'
        · exact alphaBase_lt α Z x hx2
      · exact alphaBase_lt α Z' x hx3
    have hXcl : IsClosed X :=
      ((alphaBase_closed α Y).union (alphaBase_closed α Z)).union (alphaBase_closed α Z')
    have hXY : IsClosed (X ∪ Y) := by
      have h1 := (isAlphaClosed_iff_alphaBase_union_closed.mp hY.1).2
      have heq : X ∪ Y = (alphaBase α Y ∪ Y) ∪ (alphaBase α Z ∪ alphaBase α Z') := by
        ext a; simp only [X, Finset.mem_union]; tauto
      rw [heq]; exact h1.union ((alphaBase_closed α Z).union (alphaBase_closed α Z'))
    have hXZ : IsClosed (X ∪ Z) := by
      have h1 := (isAlphaClosed_iff_alphaBase_union_closed.mp hZ_cl).2
      have heq : X ∪ Z = (alphaBase α Z ∪ Z) ∪ (alphaBase α Y ∪ alphaBase α Z') := by
        ext a; simp only [X, Finset.mem_union]; tauto
      rw [heq]; exact h1.union ((alphaBase_closed α Y).union (alphaBase_closed α Z'))
    have hXZ' : IsClosed (X ∪ Z') := by
      have h1 := (isAlphaClosed_iff_alphaBase_union_closed.mp hcov.2.1).2
      have heq : X ∪ Z' = (alphaBase α Z' ∪ Z') ∪ (alphaBase α Y ∪ alphaBase α Z) := by
        ext a; simp only [X, Finset.mem_union]; tauto
      rw [heq]; exact h1.union ((alphaBase_closed α Y).union (alphaBase_closed α Z))
    rcases exists_covering_of_alphaCovers_pwLe hQ hXlt hZ_cl hcov.2.1 hXZ hXZ' hcov hpw with
      ⟨h, hh_cov, _, hfix, hZimg, hle⟩
    -- Base `X' = X ∪ ((Y ∪ Z).filter (< nextIndec β))` has the exact same indecomposables as `X ∪ {β}`.
    let X' := X ∪ (Y ∪ Z).filter (· < nextIndec β)
    have hX'lt : ∀ x ∈ X', x < nextIndec β := fun x hx => by
      rcases Finset.mem_union.mp hx with hxX | hxYZ
      · exact lt_of_lt_of_le (hXlt x hxX) (nextIndec_mono hα_le_β)
      · exact (Finset.mem_filter.mp hxYZ).2
    have hX'_ne : X'.Nonempty := hXcl.1.mono Finset.subset_union_left
    have hX'_indecs : ∀ c ∈ indecs (X' ∪ Z_hi), c ∈ indecs (X ∪ Z) := by
      intro c hc
      have hc' := (Finset.mem_filter.mp hc).1
      have hc_ind := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨?_, hc_ind⟩
      rcases Finset.mem_union.mp hc' with hcX' | hcZhi
      · rcases Finset.mem_union.mp hcX' with hcX | hcYZ
        · exact Finset.mem_union_left Z hcX
        · have hclt := (Finset.mem_filter.mp hcYZ).2
          have hc_ge_β : β ≤ c := by
            rcases Finset.mem_union.mp (Finset.mem_filter.mp hcYZ).1 with hcY | hcZ
            · exact hY_min ▸ Finset.min'_le Y c hcY
            · exact hZ_min ▸ Finset.min'_le Z c hcZ
          have hc_eq_β : c = β := by
            rcases eq_or_lt_of_le hc_ge_β with rfl | hgt
            · rfl
            · exact absurd hclt (not_lt_of_ge (nextIndec_le_of_indec_of_lt hc_ind hgt))
          exact Finset.mem_union_right X (hc_eq_β ▸ hβ_Z)
      · exact Finset.mem_union_right X (Finset.mem_filter.mp hcZhi).1
    have hX'YZ_eq : X' ∪ (Y_hi ∪ Z_hi) = X ∪ (Y ∪ Z) := by
      ext a; simp only [X', Y_hi, Z_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((haX | ⟨haY | haZ, _⟩) | ⟨haY, _⟩ | ⟨haZ, _⟩) <;> tauto
      · rintro (haX | haY | haZ)
        · exact Or.inl (Or.inl haX)
        · by_cases hlt : a < nextIndec β
          · exact Or.inl (Or.inr ⟨Or.inl haY, hlt⟩)
          · exact Or.inr (Or.inl ⟨haY, le_of_not_gt hlt⟩)
        · by_cases hlt : a < nextIndec β
          · exact Or.inl (Or.inr ⟨Or.inr haZ, hlt⟩)
          · exact Or.inr (Or.inr ⟨haZ, le_of_not_gt hlt⟩)
    have hX'YZ_cl : IsClosed (X' ∪ (Y_hi ∪ Z_hi)) := by
      rw [hX'YZ_eq]
      have heq : X ∪ (Y ∪ Z) = (X ∪ Y) ∪ (X ∪ Z) := by
        ext a; simp only [Finset.mem_union]; tauto
      rw [heq]; exact hXY.union hXZ
    have hX'Zhi_cl : IsClosed (X' ∪ Z_hi) := by
      refine ⟨hX'_ne.mono Finset.subset_union_left, fun z hz c hc => ?_⟩
      by_cases hclt : c < nextIndec β
      · have hc_all := hX'YZ_cl.2 z (Finset.union_subset_union_right Finset.subset_union_right hz) hc
        rcases Finset.mem_union.mp hc_all with hcX' | hcHi
        · exact Finset.mem_union_left Z_hi hcX'
        · rcases Finset.mem_union.mp hcHi with hcYhi | hcZhi
          · exact absurd (Finset.mem_filter.mp hcYhi).2 (not_le_of_gt hclt)
          · exact absurd (Finset.mem_filter.mp hcZhi).2 (not_le_of_gt hclt)
      · rcases Finset.mem_union.mp hz with hzX' | hzZhi
        · exact absurd (le_trans (le_of_not_gt hclt) (le_of_mem_acl hc)) (not_le_of_gt (hX'lt z hzX'))
        · exact Finset.mem_union_right X' (hZ_hi.1.2 z hzZhi c hc (le_of_not_gt hclt))
    -- `h₁ := extendArith h` is a covering of `[X' : Z_hi]` into `core` agreeing with `h` on `X ∪ Z`.
    let h₁ : O → O := extendArith h
    have hh₁_emb : IsClosedArithEmb (X' ∪ Z_hi) h₁ := by
      refine extendArith_isClosedArithEmb hX'Zhi_cl ?_ ?_
      · intro a ha b hb hab
        exact hh_cov.1.strictMono (Finset.mem_filter.mp (hX'_indecs a ha)).1
          (Finset.mem_filter.mp (hX'_indecs b hb)).1 hab
      · intro c hc
        exact (hh_cov.1.map_indec c (Finset.mem_filter.mp (hX'_indecs c hc)).1).mp
          (Finset.mem_filter.mp hc).2
    have hh₁_eq_h : ∀ a ∈ X ∪ Z, h₁ a = h a := fun a ha => (hh_cov.1.eq_extendArith hXZ ha).symm
    have hh₁_cov : IsCoveringOn (relRel Q Z_hi) (Q 1) (X' ∪ Z_hi) h₁ := by
      refine ⟨hh₁_emb, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩
      rcases eq_or_lt_of_le (presented_row_le hQ (by decide) hq) with rfl | hlt_ab
      · exact row_reflexive hQ one_pos (by decide) _
      · have haZhi : a ∈ Z_hi := hcond.resolve_left (ne_of_lt hlt_ab)
        have haZ : a ∈ Z := (Finset.mem_filter.mp haZhi).1
        have hbZ : b ∈ Z := by
          rcases Finset.mem_union.mp hb with hbX' | hbZhi
          · exact absurd (lt_of_le_of_lt (Finset.mem_filter.mp haZhi).2 hlt_ab)
              (not_lt_of_ge (le_of_lt (hX'lt b hbX')))
          · exact (Finset.mem_filter.mp hbZhi).1
        rw [hh₁_eq_h a (Finset.mem_union_right X haZ), hh₁_eq_h b (Finset.mem_union_right X hbZ)]
        exact (hh_cov.2 a (Finset.mem_union_right X haZ) b (Finset.mem_union_right X hbZ) ⟨hq, Or.inr haZ⟩).1
    have hh₁_le : ∀ a ∈ X' ∪ Z_hi, h₁ a ≤ a := by
      intro a ha
      change ((anf a).map h).sum ≤ a
      conv_rhs => rw [← anf_sum_self a]
      have hsub_c : ∀ c ∈ anf a, h c ≤ c := fun c hc => by
        have hcXZ := (Finset.mem_filter.mp (hX'_indecs c
          (Finset.mem_filter.mpr ⟨hX'Zhi_cl.2 a ha (mem_acl_of_mem_anf hc), indec_of_mem_anf hc⟩))).1
        rcases Finset.mem_union.mp hcXZ with hcX | hcZ
        · rw [hfix c hcX]
        · exact hle c hcZ
      clear ha
      induction (anf a) with
      | nil => simp
      | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_le_add (hsub_c c (by simp)) (ih (fun d hd => hsub_c d (by simp [hd])))
    have hh₁_core : ∀ a ∈ X' ∪ Z_hi, h₁ a < core := by
      intro a ha
      refine lt_of_le_of_lt (hh₁_le a ha) ?_
      rcases Finset.mem_union.mp ha with haX' | haZhi
      · exact lt_trans (hX'lt a haX') (cs.nextIndec_lt_core hβ)
      · exact alphaIsominimal_subset_core cs hβ hZ_hi a haZhi
    -- Extend `h₁` to `h⁺` covering `[X' : Y_hi ∪ Z_hi]` by Theorem 3.9(3b).
    rcases theorem_3_9_3b cs hβ hZ_hi hYZ_hi Finset.subset_union_right hX'lt hX'_ne hX'YZ_cl hh₁_cov hh₁_core with
      ⟨h_plus, hp_cov, hp_ext, _⟩
    have hp_eq_h : ∀ a ∈ X ∪ Z, h_plus a = h a := fun a ha => by
      have ha' : a ∈ X' ∪ Z_hi := by
        rcases Finset.mem_union.mp ha with haX | haZ
        · exact Finset.mem_union_left Z_hi (Finset.mem_union_left _ haX)
        · by_cases hlt : a < nextIndec β
          · exact Finset.mem_union_left Z_hi (Finset.mem_union_right X (Finset.mem_filter.mpr ⟨Finset.mem_union_right Y haZ, hlt⟩))
          · exact Finset.mem_union_right X' (Finset.mem_filter.mpr ⟨haZ, le_of_not_gt hlt⟩)
      rw [hp_ext a ha', hh₁_eq_h a ha]
    -- Show `h_plus` restricted to `X ∪ Y` covers `[X : Y]`.
    have hXY_sub : X ∪ Y ⊆ X' ∪ (Y_hi ∪ Z_hi) := by
      rw [hX'YZ_eq]; exact Finset.union_subset_union_right Finset.subset_union_left
    have hp_XY_cov : IsCoveringOn (relRel Q Y) (Q 1) (X ∪ Y) h_plus := by
      refine ⟨hp_cov.1.mono hXY_sub hXY, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩
      rcases eq_or_lt_of_le (presented_row_le hQ (by decide) hq) with rfl | hlt_ab
      · exact row_reflexive hQ one_pos (by decide) _
      · have haY : a ∈ Y := hcond.resolve_left (ne_of_lt hlt_ab)
        by_cases hage : nextIndec β ≤ a
        · exact hp_cov.2 a (hXY_sub ha) b (hXY_sub hb)
            ⟨hq, Or.inr (Finset.mem_union_left Z_hi (Finset.mem_filter.mpr ⟨haY, hage⟩))⟩
        · have ha_ind : Indec a := (limit_indec_of_strict_rowOne hQ hq hlt_ab).1
          have ha_eq_β : a = β := by
            rcases eq_or_lt_of_le (hY_min ▸ Finset.min'_le Y a haY) with rfl | hgt
            · rfl
            · exact absurd (nextIndec_le_of_indec_of_lt ha_ind hgt) hage
          subst ha_eq_β
          have hb_le_lh : b ≤ cs.lh β := cs.rowOne_le_lh hβ hq
          have hq_h_lh : Q 1 (h β) (h (cs.lh β)) :=
            (hh_cov.2 β (Finset.mem_union_right X hβ_Z) (cs.lh β) (Finset.mem_union_right X hlh_Z)
              ⟨cs.lh_rowOne hβ, Or.inr hβ_Z⟩).1
          rw [hp_eq_h β (Finset.mem_union_right X hβ_Z)]
          have hlh_mem_all : cs.lh β ∈ X' ∪ (Y_hi ∪ Z_hi) := by
            rw [hX'YZ_eq]; exact Finset.mem_union_right X (Finset.mem_union_right Y hlh_Z)
          have hpb_le : h_plus b ≤ h_plus (cs.lh β) := by
            rcases eq_or_lt_of_le hb_le_lh with rfl | hlt_b
            · exact le_rfl
            · exact le_of_lt (hp_cov.1.strictMono (hXY_sub hb) hlh_mem_all hlt_b)
          rw [hp_eq_h (cs.lh β) (Finset.mem_union_right X hlh_Z)] at hpb_le
          have hβ_lt_pb : h β < h_plus b := by
            rw [← hp_eq_h β (Finset.mem_union_right X hβ_Z)]
            exact hp_cov.1.strictMono (hXY_sub ha) (hXY_sub hb) hlt_ab
          exact row_between hQ (by decide) hq_h_lh (le_of_lt hβ_lt_pb) hpb_le
    -- Apply `alphaIsominimal_le_apply` to `Y` and `h_plus` to get `β ≤ h β`, hence `h β = β`!
    have hp_fix_X : ∀ x ∈ X, h_plus x = x := fun x hx => by
      rw [hp_eq_h x (Finset.mem_union_left Z hx), hfix x hx]
    have hp_ge_Y : ∀ y ∈ Y, nextIndec α ≤ h_plus y := by
      intro y hy
      have hβ_ge : nextIndec α ≤ h β := hcov.2.1.1 (h β) (hZimg ▸ Finset.mem_image_of_mem h hβ_Z)
      rw [← hp_eq_h β (Finset.mem_union_right X hβ_Z)] at hβ_ge
      rcases eq_or_lt_of_le (hY_min ▸ Finset.min'_le Y y hy) with rfl | hlt_y
      · exact hβ_ge
      · exact le_trans hβ_ge (le_of_lt (hp_cov.1.strictMono
          (hXY_sub (Finset.mem_union_right X hβ_Y)) (hXY_sub (Finset.mem_union_right X hy)) hlt_y))
    have hβ_le_hβ : β ≤ h β := by
      have := alphaIsominimal_le_apply cs hα hY hXlt hXY hp_XY_cov hp_fix_X hp_ge_Y β hβ_Y
      rwa [hp_eq_h β (Finset.mem_union_right X hβ_Z)] at this
    have hh_β : h β = β := le_antisymm (hle β hβ_Z) hβ_le_hβ
    -- Now `h` fixes `X_Z := X ∪ (Z.filter (< nextIndec β))`, so by `β`-isominimality of `Z_hi`,
    -- `h` fixes `Z_hi` as well, hence fixes all of `Z`!
    let X_Z := X ∪ Z.filter (· < nextIndec β)
    have hXZ_lt : ∀ x ∈ X_Z, x < nextIndec β := fun x hx => by
      rcases Finset.mem_union.mp hx with hxX | hxZ
      · exact lt_of_lt_of_le (hXlt x hxX) (nextIndec_mono hα_le_β)
      · exact (Finset.mem_filter.mp hxZ).2
    have hXZ_eq : X_Z ∪ Z_hi = X ∪ Z := by
      ext a; simp only [X_Z, Z_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((haX | ⟨haZ, _⟩) | ⟨haZ, _⟩) <;> tauto
      · rintro (haX | haZ)
        · exact Or.inl (Or.inl haX)
        · by_cases hlt : a < nextIndec β
          · exact Or.inl (Or.inr ⟨haZ, hlt⟩)
          · exact Or.inr ⟨haZ, le_of_not_gt hlt⟩
    have hh_fix_XZ : ∀ x ∈ X_Z, h x = x := by
      intro x hx
      have hxXZ : x ∈ X ∪ Z := hXZ_eq ▸ Finset.mem_union_left Z_hi hx
      rw [hh_cov.1.eq_extendArith hXZ hxXZ]
      change ((anf x).map h).sum = x
      have hmap : (anf x).map h = (anf x).map id := by
        apply List.map_congr_left
        intro c hc
        have hc_ind : Indec c := indec_of_mem_anf hc
        have hc_lt : c < nextIndec β := lt_of_le_of_lt (le_of_mem_acl (mem_acl_of_mem_anf hc)) (hXZ_lt x hx)
        rcases Finset.mem_union.mp (hXZ.2 x hxXZ (mem_acl_of_mem_anf hc)) with hcX | hcZ
        · exact hfix c hcX
        · have hc_eq_β : c = β := by
            rcases eq_or_lt_of_le (hZ_min ▸ Finset.min'_le Z c hcZ) with rfl | hgt
            · rfl
            · exact absurd hc_lt (not_lt_of_ge (nextIndec_le_of_indec_of_lt hc_ind hgt))
          rw [hc_eq_β, hh_β]
      rw [hmap, List.map_id, anf_sum_self]
    let Z'_hi := Z_hi.image h
    have hXZ'_hi_img : (X_Z ∪ Z_hi).image h = X_Z ∪ Z'_hi := by
      rw [Finset.image_union]; congr 1
      ext x; simp only [Finset.mem_image]
      constructor
      · rintro ⟨a, ha, rfl⟩; rwa [hh_fix_XZ a ha]
      · intro hx; exact ⟨x, hx, hh_fix_XZ x hx⟩
    have hZ'_hi_ge : ∀ z ∈ Z'_hi, nextIndec β ≤ z := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
      have hZ_hi_ne : Z_hi.Nonempty := ⟨y, hy⟩
      let μ := Z_hi.min' hZ_hi_ne
      have hμ_mem : μ ∈ Z_hi := Finset.min'_mem Z_hi hZ_hi_ne
      have hμ_ind : Indec μ := indec_min_of_isAlphaClosed hZ_hi.1 hZ_hi_ne
      have hμ_ind' : Indec (h μ) :=
        (hh_cov.1.map_indec μ (Finset.mem_union_right X (Finset.mem_filter.mp hμ_mem).1)).mp hμ_ind
      have hβ_lt_hμ : β < h μ := by
        rw [← hh_β]
        exact hh_cov.1.strictMono (Finset.mem_union_right X hβ_Z)
          (Finset.mem_union_right X (Finset.mem_filter.mp hμ_mem).1)
          (lt_of_lt_of_le (nextIndec_isLeast β).1.2 (Finset.mem_filter.mp hμ_mem).2)
      have hnext_le : nextIndec β ≤ h μ := nextIndec_le_of_indec_of_lt hμ_ind' hβ_lt_hμ
      rcases eq_or_lt_of_le (Finset.min'_le Z_hi y hy) with heq | hlt'
      · exact heq ▸ hnext_le
      · exact le_trans hnext_le (le_of_lt (hh_cov.1.strictMono
          (Finset.mem_union_right X (Finset.mem_filter.mp hμ_mem).1)
          (Finset.mem_union_right X (Finset.mem_filter.mp hy).1) hlt'))
    have hZ'_hi_cl : IsAlphaClosed β Z'_hi :=
      isAlphaClosed_iff_exists_closed.mpr ⟨hZ'_hi_ge, X_Z, hXZ_lt, hXZ'_hi_img ▸ hXZ_eq ▸ hh_cov.1.closed_image⟩
    have hcov_Zhi_X : Covers (relRel Q Z_hi) (relRel Q Z'_hi) (X_Z ∪ Z_hi) (X_Z ∪ Z'_hi) := by
      refine ⟨h, ⟨hXZ_eq ▸ hh_cov.1, fun a ha b hb ⟨hq, hcond⟩ => ?_⟩, hXZ'_hi_img⟩
      have hq' := (hh_cov.2 a (hXZ_eq ▸ ha) b (hXZ_eq ▸ hb)
        ⟨hq, hcond.imp id (fun haZ => (Finset.mem_filter.mp haZ).1)⟩).1
      exact ⟨hq', hcond.imp (fun h => by subst h; rfl) (fun haZ => Finset.mem_image_of_mem h haZ)⟩
    have hcov_Zhi : AlphaCovers Q β Z_hi Z'_hi := by
      have hpair := (lemma_3_4_covers hQ hXZ_lt hZ_hi.1 hZ'_hi_cl (hXZ_eq ▸ hXZ)
        (hXZ'_hi_img ▸ hXZ_eq ▸ hh_cov.1.closed_image)).mp hcov_Zhi_X
      exact ⟨hZ_hi.1, hZ'_hi_cl, hpair.1, hpair.2⟩
    have hZ'_hi_eq : Z'_hi = Z_hi := hZ_hi.2 Z'_hi hcov_Zhi
      (pwLe_of_strictMonoOn_le ((hXZ_eq ▸ hh_cov.1).strictMono.mono
        (fun x hx => Finset.mem_union_right X_Z hx)) rfl
        (fun y hy => hle y (Finset.mem_filter.mp hy).1))
    have hh_fix_Zhi : ∀ y ∈ Z_hi, h y = y :=
      strictMonoOn_eq_of_image_eq ((hXZ_eq ▸ hh_cov.1).strictMono.mono
        (fun x hx => Finset.mem_union_right X_Z hx))
        (fun _ _ _ _ h => h) hZ'_hi_eq (by simp)
    have hh_fix_Z : ∀ y ∈ Z, h y = y := fun y hy => by
      by_cases hlt : y < nextIndec β
      · exact hh_fix_XZ y (Finset.mem_union_right X (Finset.mem_filter.mpr ⟨hy, hlt⟩))
      · exact hh_fix_Zhi y (Finset.mem_filter.mpr ⟨hy, le_of_not_gt hlt⟩)
    rw [← hZimg]
    ext z; simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; rwa [hh_fix_Z y hy]
    · intro hz; exact ⟨z, hz, hh_fix_Z z hz⟩

/-- Lemma 4.3 (Carlson & Wilken 2012): If `α₁ ≤ α₂`, `nextIndec α₂ ≤ Y₁`, `Y₂ ⊆ Y₁`,
    `Y₁` is `α₁`-isominimal, and `Y₂` is `α₂`-isominimal, then `Y₂` is `α₁`-isominimal. -/
theorem lemma_4_3 {Q : Rows} {hQ : presents (· ≤ 1) true Q} {core : O}
    (cs : CoreStructure hQ core) {α₁ α₂ : O} (hα₁ : α₁ < core) (hα₂ : α₂ < core)
    (hα_le : α₁ ≤ α₂) {Y₁ Y₂ : Finset O}
    (hY₁_ge : ∀ y ∈ Y₁, nextIndec α₂ ≤ y) (hsub : Y₂ ⊆ Y₁)
    (hY₁ : AlphaIsominimal Q α₁ Y₁) (hY₂ : AlphaIsominimal Q α₂ Y₂) :
    AlphaIsominimal Q α₁ Y₂ := by
  have hY₂_cl₁ : IsAlphaClosed α₁ Y₂ := by
    refine ⟨fun y hy => le_trans (nextIndec_mono hα_le) (hY₂.1.1 y hy), fun y hy c hc hcge => ?_⟩
    have hcY₁ : c ∈ Y₁ := hY₁.1.2 y (hsub hy) c hc hcge
    exact hY₂.1.2 y hy c hc (hY₁_ge c hcY₁)
  have hY₁_α₂ : AlphaIsominimal Q α₂ Y₁ := by
    have hfilt : Y₁.filter (nextIndec α₂ ≤ ·) = Y₁ := Finset.filter_true_of_mem hY₁_ge
    exact hfilt ▸ lemma_3_7_4 hQ hα_le hY₁
  refine ⟨hY₂_cl₁, fun Y₂' hcov hpw => ?_⟩
  let X := alphaBase α₁ Y₁ ∪ alphaBase α₁ Y₂' ∪ acl α₁
  have hα₁X : α₁ ∈ X := Finset.mem_union_right _ (self_mem_acl α₁)
  have hXlt₁ : ∀ x ∈ X, x < nextIndec α₁ := fun x hx => by
    rcases Finset.mem_union.mp hx with hx1 | hx3
    · rcases Finset.mem_union.mp hx1 with hx1' | hx2
      · exact alphaBase_lt α₁ Y₁ x hx1'
      · exact alphaBase_lt α₁ Y₂' x hx2
    · exact lt_of_le_of_lt (le_of_mem_acl hx3) (nextIndec_isLeast α₁).1.2
  have hXlt₂ : ∀ x ∈ X, x < nextIndec α₂ := fun x hx =>
    lt_of_lt_of_le (hXlt₁ x hx) (nextIndec_mono hα_le)
  have hXcl : IsClosed X :=
    ((alphaBase_closed α₁ Y₁).union (alphaBase_closed α₁ Y₂')).union (isClosed_acl α₁)
  have hXY₁ : IsClosed (X ∪ Y₁) := by
    have h1 := (isAlphaClosed_iff_alphaBase_union_closed.mp hY₁.1).2
    have heq : X ∪ Y₁ = (alphaBase α₁ Y₁ ∪ Y₁) ∪ (alphaBase α₁ Y₂' ∪ acl α₁) := by
      ext a; simp only [X, Finset.mem_union]; tauto
    rw [heq]; exact h1.union ((alphaBase_closed α₁ Y₂').union (isClosed_acl α₁))
  have hXY₂ : IsClosed (X ∪ Y₂) := by
    refine ⟨hXcl.1.mono Finset.subset_union_left, fun z hz c hc => ?_⟩
    rcases Finset.mem_union.mp hz with hzX | hzY₂
    · exact Finset.mem_union_left Y₂ (hXcl.2 z hzX hc)
    · by_cases hclt : c < nextIndec α₁
      · rcases Finset.mem_union.mp (hXY₁.2 z (Finset.mem_union_right X (hsub hzY₂)) hc) with hcX | hcY₁
        · exact Finset.mem_union_left Y₂ hcX
        · exact absurd (hY₁.1.1 c hcY₁) (not_le_of_gt hclt)
      · exact Finset.mem_union_right X (hY₂_cl₁.2 z hzY₂ c hc (le_of_not_gt hclt))
  have hXY₂' : IsClosed (X ∪ Y₂') := by
    have h1 := (isAlphaClosed_iff_alphaBase_union_closed.mp hcov.2.1).2
    have heq : X ∪ Y₂' = (alphaBase α₁ Y₂' ∪ Y₂') ∪ (alphaBase α₁ Y₁ ∪ acl α₁) := by
      ext a; simp only [X, Finset.mem_union]; tauto
    rw [heq]; exact h1.union ((alphaBase_closed α₁ Y₁).union (isClosed_acl α₁))
  rcases exists_covering_of_alphaCovers_pwLe hQ hXlt₁ hY₂_cl₁ hcov.2.1 hXY₂ hXY₂' hcov hpw with
    ⟨h, hh_cov, _, hfix, hY₂img, hle⟩
  have hh_cov_Q : IsCoveringOn (relRel Q Y₂) (Q 1) (X ∪ Y₂) h :=
    ⟨hh_cov.1, fun a ha b hb hab => (hh_cov.2 a ha b hb hab).1⟩
  have hh_core : ∀ a ∈ X ∪ Y₂, h a < core := fun a ha => by
    rcases Finset.mem_union.mp ha with haX | haY₂
    · rw [hfix a haX]; exact lt_trans (hXlt₁ a haX) (cs.nextIndec_lt_core hα₁)
    · exact lt_of_le_of_lt (hle a haY₂) (alphaIsominimal_subset_core cs hα₂ hY₂ a haY₂)
  rcases theorem_3_9_3b cs hα₂ hY₂ hY₁_α₂ hsub hXlt₂ ⟨α₁, hα₁X⟩ hXY₁ hh_cov_Q hh_core with
    ⟨h_plus, hp_cov, hp_ext, _⟩
  have hp_fix : ∀ x ∈ X, h_plus x = x := fun x hx => by
    rw [hp_ext x (Finset.mem_union_left Y₂ hx), hfix x hx]
  have hp_ge : ∀ y ∈ Y₁, nextIndec α₁ ≤ h_plus y := by
    intro y hy
    have hY₁_ne : Y₁.Nonempty := ⟨y, hy⟩
    let μ := Y₁.min' hY₁_ne
    have hμ_mem : μ ∈ Y₁ := Finset.min'_mem Y₁ hY₁_ne
    have hμ_ind : Indec μ := indec_min_of_isAlphaClosed hY₁.1 hY₁_ne
    have hμ_ind' : Indec (h_plus μ) :=
      (hp_cov.1.map_indec μ (Finset.mem_union_right X hμ_mem)).mp hμ_ind
    have hα₁_lt : α₁ < h_plus μ := by
      rw [← hp_fix α₁ hα₁X]
      exact hp_cov.1.strictMono (Finset.mem_union_left Y₁ hα₁X) (Finset.mem_union_right X hμ_mem)
        (lt_of_lt_of_le (nextIndec_isLeast α₁).1.2 (hY₁.1.1 μ hμ_mem))
    have hnext_le : nextIndec α₁ ≤ h_plus μ := nextIndec_le_of_indec_of_lt hμ_ind' hα₁_lt
    rcases eq_or_lt_of_le (Finset.min'_le Y₁ y hy) with heq | hlt'
    · exact heq ▸ hnext_le
    · exact le_trans hnext_le (le_of_lt (hp_cov.1.strictMono
        (Finset.mem_union_right X hμ_mem) (Finset.mem_union_right X hy) hlt'))
  have hY₁_le : ∀ y ∈ Y₁, y ≤ h_plus y :=
    alphaIsominimal_le_apply cs hα₁ hY₁ hXlt₁ hXY₁ hp_cov hp_fix hp_ge
  have hh_fix_Y₂ : ∀ y ∈ Y₂, h y = y := fun y hy =>
    le_antisymm (hle y hy) (by have := hY₁_le y (hsub hy); rwa [hp_ext y (Finset.mem_union_right X hy)] at this)
  rw [← hY₂img]
  ext z; simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; rwa [hh_fix_Y₂ y hy]
  · intro hz; exact ⟨z, hz, hh_fix_Y₂ z hz⟩

end LogicUnity.CrossRepo.RnElementaryNormalForms
