import LogicUnity.CrossRepo.AppDyadicOutputBound
import LogicUnity.CrossRepo.QiEvaluatorPrefixControl
import LogicUnity.TrackA.RawRank3

/-! # Hardy visibility (lemma L1 of the moving sweep), abstract part

Qi's numeric evaluator on the literal tapes `pat3 x` (rows `N`, `C`, `T`) dominates the Hardy
hierarchy along any system of fundamental sequences that

* has the Bachmann property on a region `α < B` (`FundSys`), and
* is dominated by the term rule: `fs (t3 x) m ≤ t3 (E3 m x)` for limit terms (`Dom`).

* `hardy` — the Hardy hierarchy `H_0 n = n`, `H_(α+1) n = H_α (n+1)`, `H_λ n = H_(λ[n]) n`.
* `FundSys.reach_of_between` — Bachmann gives `β →_n λ[n]` whenever `λ[n] ≤ β < λ`.
* `FundSys.hardy_mono` — `H_α` is monotone, and `hardy_le_of_reach` — `H` is monotone
  along `→_n`.
* `hardy_le_output` — **`Computes (pat3 x) m v → H_(t3 x)(m) ≤ v`** (Top `x`, `m > 0`).
* `valid_pat3` — every whole-pattern tape is a valid BLP, so with `pow_output_le_F`:
  `hardy_pow_le_F` — `2^(H_(t3 x)(m)) ≤ sig H (uL (m + (pat3 x).length))`.

The concrete Bachmann system and the domination below `ε₁` are in
`HardyVisibilityStd.lean`.
-/

namespace LogicUnity.CrossRepo.HardyVisibility

open Ordinal Order
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.TrackA.U3
open QiEvaluator

/-! ### The Hardy hierarchy along an arbitrary assignment of fundamental sequences -/

/-- Hardy hierarchy along `fs`; at a limit `λ` with `¬ fs λ n < λ` it returns `0`
(never used inside a fundamental-sequence system). -/
noncomputable def hardy (fs : Ordinal.{0} → ℕ → Ordinal.{0}) (α : Ordinal.{0}) : ℕ → ℕ :=
  Ordinal.limitRecOn (motive := fun _ => ℕ → ℕ) α (fun n => n) (fun _ h n => h (n + 1))
    (fun l _ IH n => if hl : fs l n < l then IH (fs l n) hl n else 0)

section hardy

variable (fs : Ordinal.{0} → ℕ → Ordinal.{0})

theorem hardy_zero (n : ℕ) : hardy fs 0 n = n := by
  unfold hardy; rw [limitRecOn_zero]

theorem hardy_succ (β : Ordinal.{0}) (n : ℕ) : hardy fs (β + 1) n = hardy fs β (n + 1) := by
  unfold hardy; rw [limitRecOn_add_one]

theorem hardy_limit {l : Ordinal.{0}} (hl : IsSuccLimit l) {n : ℕ} (h : fs l n < l) :
    hardy fs l n = hardy fs (fs l n) n := by
  unfold hardy; rw [limitRecOn_limit _ _ _ _ hl]; simp [h]

/-- `β →_n γ`: `γ` is reached from `β` by predecessor steps and `n`-th fundamental-sequence
steps. -/
inductive Reach (n : ℕ) : Ordinal.{0} → Ordinal.{0} → Prop
  | refl (β : Ordinal.{0}) : Reach n β β
  | succ {β γ : Ordinal.{0}} : Reach n β γ → Reach n (β + 1) γ
  | lim {β γ : Ordinal.{0}} : IsSuccLimit β → fs β n < β → Reach n (fs β n) γ → Reach n β γ

end hardy

/-- A system of fundamental sequences on the region below `B`, with the Bachmann property
(in the form `λ[n] < β < λ → λ[n] ≤ β[n]`) and monotone in `n`. -/
structure FundSys where
  fs : Ordinal.{0} → ℕ → Ordinal.{0}
  B : Ordinal.{0}
  lt : ∀ l < B, IsSuccLimit l → ∀ n, fs l n < l
  mono : ∀ l < B, IsSuccLimit l → ∀ n, fs l n ≤ fs l (n + 1)
  bach : ∀ l < B, IsSuccLimit l → ∀ n β, fs l n < β → β < l → IsSuccLimit β → fs l n ≤ fs β n

namespace FundSys

variable (S : FundSys)

/-- **Bachmann ⇒ descent.** Between `λ[n]` and `λ` every ordinal descends to `λ[n]`. -/
theorem reach_of_between {l : Ordinal.{0}} (hlB : l < S.B) (hl : IsSuccLimit l) (n : ℕ) :
    ∀ β, S.fs l n ≤ β → β < l → Reach S.fs n β (S.fs l n) := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hle hlt
    rcases hle.lt_or_eq with hlt' | heq
    · rcases zero_or_succ_or_isSuccLimit β with h0 | ⟨γ, hγ⟩ | hβ
      · subst h0; exact absurd hlt' (not_lt.2 zero_le)
      · subst hγ
        have hγ1 : S.fs l n ≤ γ := Order.lt_succ_iff.1 hlt'
        have := ih γ (Order.lt_succ γ) hγ1 ((Order.lt_succ γ).trans hlt)
        rw [Order.succ_eq_add_one]
        exact Reach.succ this
      · have hβB : β < S.B := hlt.trans hlB
        have h1 := S.bach l hlB hl n β hlt' hlt hβ
        have h2 := S.lt β hβB hβ n
        exact Reach.lim hβ h2 (ih _ h2 h1 (h2.trans hlt))
    · rw [← heq]; exact Reach.refl _

/-- Monotonicity of `H_α` and of `H` along descents, by one induction. -/
theorem hardy_facts : ∀ α, α < S.B →
    (∀ n, hardy S.fs α n ≤ hardy S.fs α (n + 1)) ∧
      ∀ n γ, Reach S.fs n α γ → hardy S.fs γ n ≤ hardy S.fs α n := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hαB
    -- descents from below `α`
    have reachBelow : ∀ β < α, ∀ n γ, Reach S.fs n β γ → hardy S.fs γ n ≤ hardy S.fs β n :=
      fun β hβ => (ih β hβ (hβ.trans hαB)).2
    have monoBelow : ∀ β < α, ∀ n, hardy S.fs β n ≤ hardy S.fs β (n + 1) :=
      fun β hβ => (ih β hβ (hβ.trans hαB)).1
    refine ⟨fun n => ?_, fun n γ hr => ?_⟩
    · rcases zero_or_succ_or_isSuccLimit α with h0 | ⟨β, hβ⟩ | hl
      · subst h0; rw [hardy_zero, hardy_zero]; omega
      · subst hβ
        rw [Order.succ_eq_add_one, hardy_succ, hardy_succ]
        exact monoBelow β (lt_add_one β) (n + 1)
      · have h0 := S.lt α hαB hl n
        have h1 := S.lt α hαB hl (n + 1)
        rw [hardy_limit S.fs hl h0, hardy_limit S.fs hl h1]
        have r := S.reach_of_between hαB hl n (S.fs α (n + 1)) (S.mono α hαB hl n) h1
        exact (reachBelow _ h1 n _ r).trans (monoBelow _ h1 n)
    · cases hr with
      | refl => exact le_rfl
      | @succ β _ hr' =>
        rw [hardy_succ]
        have hβ : β < β + 1 := lt_add_one β
        exact (reachBelow β hβ n γ hr').trans (monoBelow β hβ n)
      | lim hl hlt hr' =>
        rw [hardy_limit S.fs hl hlt]
        exact reachBelow _ hlt n γ hr'

theorem hardy_mono {α : Ordinal.{0}} (hα : α < S.B) : Monotone (hardy S.fs α) :=
  monotone_nat_of_le_succ (S.hardy_facts α hα).1

theorem hardy_le_of_reach {α γ : Ordinal.{0}} (hα : α < S.B) {n : ℕ} (h : Reach S.fs n α γ) :
    hardy S.fs γ n ≤ hardy S.fs α n :=
  (S.hardy_facts α hα).2 n γ h

/-- **The comparison step.** If `λ[n] ≤ β < λ` then `H_λ(n) ≤ H_β(n)`. -/
theorem hardy_limit_le {l β : Ordinal.{0}} (hlB : l < S.B) (hl : IsSuccLimit l) {n : ℕ}
    (hle : S.fs l n ≤ β) (hlt : β < l) : hardy S.fs l n ≤ hardy S.fs β n := by
  rw [hardy_limit S.fs hl (S.lt l hlB hl n)]
  exact S.hardy_le_of_reach (hlt.trans hlB) (S.reach_of_between hlB hl n β hle hlt)

end FundSys

/-! ### The shape of a whole-pattern tape from its raw case -/

theorem case_pat3_nil : Raw.case (pat3 .nil) = .zero := rfl

theorem pat3_child_nil (i : U3) :
    pat3 (.child i .nil) = base ++ enc3 i 0 0 0 3 ++ [nodeRow 0 (3 + size3 i)] := by
  simp [pat3, enc3, List.append_assoc]

theorem case_pat3_succ (i : U3) : Raw.case (pat3 (.child i .nil)) = .successor := by
  rw [pat3_child_nil, case_node]; rfl

theorem dropLast_pat3_succ (i : U3) : (pat3 (.child i .nil)).dropLast = pat3 i := by
  rw [pat3_child_nil, List.dropLast_concat]; rfl

/-- A whole-pattern term is the empty term, a successor, a transient or a limit. -/
theorem top_shape {x : U3} (hx : Top x) :
    x = .nil ∨ (∃ i, x = .child i .nil ∧ Top i) ∨ steps3 x ≠ 0 ∨ Lim3 x := by
  cases hx with
  | nil => exact Or.inl rfl
  | @child i k hi hk =>
    by_cases hk0 : k = .nil
    · subst hk0; exact Or.inr (Or.inl ⟨i, rfl, hi⟩)
    · by_cases hs : steps3 (.child i k) = 0
      · exact Or.inr (Or.inr (Or.inr ⟨hk0, hs⟩))
      · exact Or.inr (Or.inr (Or.inl hs))

theorem Lim3.ne_succ {i : U3} (h : Lim3 (.child i .nil)) : False := h.1 rfl

/-- The value of a limit term is a limit ordinal. -/
theorem isSuccLimit_t3 {x : U3} (hx : Ok x) (hl : Lim3 x) : IsSuccLimit (t3 x) := by
  obtain ⟨h1, h2⟩ := (E3_facts x).1 hx hl
  rcases zero_or_succ_or_isSuccLimit (t3 x) with h0 | ⟨β, hβ⟩ | h
  · exact absurd (h1 0) (by rw [h0]; exact not_lt.2 zero_le)
  · exfalso
    have hle : ⨆ m : ℕ, t3 (E3 (m + 1) x) ≤ β := Ordinal.iSup_le fun m => by
      have := h1 (m + 1); rw [← hβ] at this; exact Order.lt_succ_iff.1 this
    rw [h2, ← hβ] at hle
    exact absurd hle (not_le.2 (Order.lt_succ β))
  · exact h

/-! ### The main inequality -/

/-- Domination of the system by the term rule on limit terms below the region. -/
def Dom (S : FundSys) : Prop :=
  ∀ x : U3, Ok x → Lim3 x → t3 x < S.B → ∀ m, 0 < m → S.fs (t3 x) m ≤ t3 (E3 m x)

private theorem trace_mono {g : ℕ → ℕ} {N : ℕ} (step : ∀ i < N, g i < g (i + 1))
    {i j : ℕ} (ij : i ≤ j) (jN : j ≤ N) : g i ≤ g j := by
  induction j with
  | zero => rw [Nat.le_zero.1 ij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (step j (by omega)).le
    · rw [le_antisymm ij h]

/-- **Hardy visibility.** Qi's numeric `f` on the tape of a whole-pattern term dominates the
Hardy function of the term's rank, for every Bachmann system dominated by the term rule. -/
theorem hardy_le_output (S : FundSys) (dom : Dom S) {p : Pat} {m v : ℕ}
    (run : Computes p m v) : ∀ x : U3, Top x → p = pat3 x → t3 x < S.B →
      hardy S.fs (t3 x) m ≤ v := by
  induction run with
  | @zero p m tag hm =>
    intro x hx e hB
    subst e
    rcases top_shape hx with rfl | ⟨i, rfl, _⟩ | hs | hl
    · show hardy S.fs 0 m ≤ _
      rw [hardy_zero]
      exact Nat.le_mul_of_pos_right m (Nat.two_pow_pos m)
    · rw [case_pat3_succ] at tag; cases tag
    · rw [case_pat3_trans hx hs] at tag; cases tag
    · rw [case_pat3_lim hx.ok hl] at tag; cases tag
  | @del p m v tag _ _ =>
    intro x hx e _
    subst e
    rcases top_shape hx with rfl | ⟨i, rfl, _⟩ | hs | hl
    · rw [case_pat3_nil] at tag; cases tag
    · rw [case_pat3_succ] at tag; cases tag
    · rw [case_pat3_trans hx hs] at tag; cases tag
    · rw [case_pat3_lim hx.ok hl] at tag; cases tag
  | @succ p m v tag g start step finish ih =>
    intro x hx e hB
    subst e
    rcases top_shape hx with rfl | ⟨i, rfl, hi⟩ | hs | hl
    · rw [case_pat3_nil] at tag; cases tag
    · have hm : 0 < m := (step 0 (Nat.two_pow_pos m)).positive.1 |> fun h => start ▸ h
      have htB : t3 i < S.B := lt_of_lt_of_le (by
        show t3 i < t3 i + ω ^ (0 : Ordinal.{0})
        rw [opow_zero]; exact lt_add_one _) hB.le
      have ht : t3 (.child i .nil) = t3 i + 1 := by
        show t3 i + ω ^ (0 : Ordinal.{0}) = _
        rw [opow_zero]
      rw [ht, hardy_succ]
      have two : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      have inc : ∀ j < 2 ^ m, g j < g (j + 1) := fun j hj => (step j hj).input_lt_output
      have g1 : m + 1 ≤ g 1 := by
        have := inc 0 (by omega); rw [start, zero_add] at this; omega
      have h1 : hardy S.fs (t3 i) (g 1) ≤ g 2 :=
        ih 1 (by omega) i hi (dropLast_pat3_succ i) htB
      calc hardy S.fs (t3 i) (m + 1) ≤ hardy S.fs (t3 i) (g 1) := S.hardy_mono htB g1
        _ ≤ g 2 := h1
        _ ≤ g (2 ^ m) := trace_mono inc two le_rfl
        _ = v := finish
    · rw [case_pat3_trans hx hs] at tag; cases tag
    · rw [case_pat3_lim hx.ok hl] at tag; cases tag
  | @lim p q m v tag openAt sub ih =>
    intro x hx e hB
    subst e
    rcases top_shape hx with rfl | ⟨i, rfl, _⟩ | hs | hl
    · rw [case_pat3_nil] at tag; cases tag
    · rw [case_pat3_succ] at tag; cases tag
    · rw [case_pat3_trans hx hs] at tag; cases tag
    · have hm : 0 < m := sub.positive.1
      have eq : q = pat3 (E3 m x) := by
        rw [E_pat3 m hx.ok hl] at openAt; exact (Option.some.inj openAt).symm
      have hlt : t3 (E3 m x) < t3 x := ((E3_facts x).1 hx.ok hl).1 m
      have hIH := ih (E3 m x) (top_E3 m hx) eq (hlt.trans hB)
      exact (S.hardy_limit_le hB (isSuccLimit_t3 hx.ok hl) (dom x hx.ok hl hB m hm) hlt).trans hIH
  | @trans p q m v tag move sub ih =>
    intro x hx e hB
    subst e
    rcases top_shape hx with rfl | ⟨i, rfl, _⟩ | hs | hl
    · rw [case_pat3_nil] at tag; cases tag
    · rw [case_pat3_succ] at tag; cases tag
    · have eq : q = pat3 (M3 x) := by
        rw [M_pat3 hx hs] at move; exact (Option.some.inj move).symm
      have ht : t3 (M3 x) = t3 x := (val_M3 x).1 hx.ok hs
      have := ih (M3 x) (top_M3 hx) eq (ht ▸ hB)
      rwa [ht] at this
    · rw [case_pat3_lim hx.ok hl] at tag; cases tag

end LogicUnity.CrossRepo.HardyVisibility

#print axioms LogicUnity.CrossRepo.HardyVisibility.hardy_le_output
