import LogicUnity.CrossRepo.HardyVisibilityGamma0
import R1Calculator.Correctness

/-! # Uniform Generalization of Goodstein's Theorem and Cichon's Hardy Identity (Wilken 2026)

Formalizes Sections 2–3 of Gunnar Wilken (2026), *Uniform generalization of Goodstein's theorem
and Cichon's independence proof* (`arXiv:2609.24214v2`), instantiates the framework on both
`ε₀` (Wilken §2 Example 1) and the Feferman–Schütte ordinal `Γ₀`, and connects the resulting
`Γ₀`-Goodstein termination lengths to Candidate A's Qi evaluator and Laver's `F` via
`HardyVisibilityGamma0` (A-R1127).

## Contents
1. **Abstract Wilken Goodstein Systems (`WilkenGoodsteinSystem`)**:
   - Axioms for `(τ, fs, master)` (with the corrected successor axiom `fs (β + 1) n = β` in place
     of Wilken's slightly over-stated literal ordinal-addition Axiom 2, whose non-NF counterexample
     is proved in Section 2).
   - `G`, `P`, `iterStep`, `iStar`, Lemmas 2.1–2.6, Corollaries 2.7 & 2.9, Definition 2.8
     (`MaxQuot`), Lemma 2.10 (`MaxQuot k ⊆ MaxQuot (k + 1)`), Theorem 2.11 (`MaxQuot k ≃o ℕ` and
     true predecessor), Definition 3.1 (`baseRep`, `baseChange`, `goodsteinSeq`), termination,
     and Cichon's exact Hardy identity `k + goodsteinLen k α = hardy fs α k`.
2. **Concrete Instantiations on `ε₀` and `Γ₀`**:
   - Binary Veblen system `fsW` on `Γ₀` (modifying `fsΓ` so strong Bachmann holds at `n = 0`
     while agreeing literally with `fsΓ` and Wilken's Example 1 below `ε₀`).
   - `eps0Goodstein : WilkenGoodsteinSystem` (`τ = ε₀`), plus Wilken Footnote 2's `k = 1`
     counterexample (`G 1 (ω^2) = G 1 ω = 1`) and the Axiom 2 non-NF counterexample.
   - `gamma0Goodstein : WilkenGoodsteinSystem` (`τ = Γ₀`) with master sequence
     `1, ω, ε₀, φ(ω, 0), φ(ε₀, 0), … → Γ₀`.
3. **Candidate A / Laver-`F` Bridge at `Γ₀`**:
   - `hardy_fsW_le_fsΓ`: `hardy fsW α k ≤ hardy fsΓ α (k + 1)` for all `α < Γ₀` and `1 ≤ k`.
   - `goodstein_gamma0_le_qi_and_F`: for every `α < Γ₀` (including every `masterΓ n`), a valid
     BLP tape `P` of exact raw rank `α` dominates `k + goodsteinLen k α` via Qi's evaluator and
     Laver's `F` (under total `F`).
4. **`R1Calculator` Grounding Checks Below `ε₀`** (`by decide`).
-/

namespace LogicUnity.CrossRepo.Wilken2026UniformGoodstein

open Ordinal Order
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.HardyVisibility
open LogicUnity.CrossRepo.HardyVisibility.Std
  (Canon exists_canon canon_mul canon_unique pre ex canon_pre_ex pre_ex_eq
   canon_ne_zero_of_limit canon_le exp_gt gap canon_add isSuccLimit_sub opow_dvd natSucc_lt_omega0)
open LogicUnity.CrossRepo.HardyVisibility.Veblen
  (nf nf_unique isSuccLimit_opow opow_veblen veblen_eq_opow isSuccLimit_veblen prev)
open LogicUnity.CrossRepo.HardyVisibilityGamma0
  (fsΓ pvΓ prinΓ fsΓ_canon prinΓ_of_nf fsΓ_veblen_of_nf lt_mono_posΓ invVeblen₁_lt_of_lt_gamma0
   hardy_visibility_gamma0 hardy_pow_le_F_gamma0 hardy_F_of_rank_gamma0)

noncomputable section
open Classical

abbrev O := Ordinal.{0}

/-! ## Section 1: Abstract Wilken (2026) Uniform Goodstein Framework (§§2–3) -/

/-- A fundamental-sequence system with a master sequence on an initial segment `τ`, satisfying
the axioms of Wilken (2026) §2 (with the successor clause `fs (β + 1) n = β` that Wilken's
proofs actually use; see Section 2 for the non-NF counterexample to literal `(ξ + η)[n] = ξ + η[n]`). -/
structure WilkenGoodsteinSystem where
  τ : O
  fs : O → ℕ → O
  master : ℕ → O
  fs_zero : ∀ n, fs 0 n = 0
  fs_succ : ∀ {β}, β < τ → ∀ n, fs (β + 1) n = β
  fs_lim_pos : ∀ {l}, l < τ → IsSuccLimit l → 0 < fs l 0
  fs_lim_strictMono : ∀ {l}, l < τ → IsSuccLimit l → StrictMono (fs l)
  fs_lim_lt : ∀ {l}, l < τ → IsSuccLimit l → ∀ n, fs l n < l
  fs_lim_iSup : ∀ {l}, l < τ → IsSuccLimit l → (⨆ n, fs l n) = l
  bachmann : ∀ {α β}, α < τ → IsSuccLimit α → ∀ n,
    fs α n < β → β < α → IsSuccLimit β → fs α n ≤ fs β 0
  master_lt : ∀ n, master n < τ
  master_strictMono : StrictMono master
  master_iSup : (⨆ n, master n) = τ
  master_step : ∀ n, fs (master (n + 1)) 0 = master n

namespace WilkenGoodsteinSystem

variable (S : WilkenGoodsteinSystem)

theorem fs_lim_mono {l : O} (hlτ : l < S.τ) (hl : IsSuccLimit l) {m n : ℕ} (h : m ≤ n) :
    S.fs l m ≤ S.fs l n :=
  (S.fs_lim_strictMono hlτ hl).monotone h

theorem fs_lim_pos_n {l : O} (hlτ : l < S.τ) (hl : IsSuccLimit l) (n : ℕ) :
    0 < S.fs l n :=
  lt_of_lt_of_le (S.fs_lim_pos hlτ hl) (S.fs_lim_mono hlτ hl (Nat.zero_le n))

theorem fs_lt_of_pos {α : O} (hα : α < S.τ) (hpos : 0 < α) (n : ℕ) : S.fs α n < α := by
  rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, hβ⟩ | hl
  · exact absurd hpos (lt_irrefl _)
  · rw [Order.succ_eq_add_one] at hβ
    rw [← hβ, S.fs_succ ((lt_add_one β).trans (hβ.symm ▸ hα)) n]
    exact lt_add_one β
  · exact S.fs_lim_lt hα hl n

theorem bachmann_all {α β : O} (hα : α < S.τ) (hl : IsSuccLimit α) (n : ℕ)
    (h1 : S.fs α n < β) (h2 : β < α) : S.fs α n ≤ S.fs β 0 := by
  rcases zero_or_succ_or_isSuccLimit β with rfl | ⟨γ, hγ⟩ | hβl
  · exact absurd h1 (not_lt.2 zero_le)
  · rw [Order.succ_eq_add_one] at hγ
    rw [← hγ, S.fs_succ ((lt_add_one γ).trans ((hγ.symm ▸ h2).trans hα)) 0]
    exact Order.lt_add_one_iff.1 (hγ.symm ▸ h1)
  · exact S.bachmann hα hl n h1 h2 hβl

/-- Package `S` as a `HardyVisibility.FundSys` on `Iio S.τ`. -/
def toFundSys : FundSys where
  fs := S.fs
  B := S.τ
  lt _ hlτ hl n := S.fs_lim_lt hlτ hl n
  mono _ hlτ hl n := S.fs_lim_mono hlτ hl (Nat.le_succ n)
  bach _ hlτ hl n _ h1 h2 hβ :=
    (S.bachmann hlτ hl n h1 h2 hβ).trans (S.fs_lim_mono (h2.trans hlτ) hβ (Nat.zero_le n))

/-! ### Operations `G_k` and `P_k` (Wilken §2.1) -/

/-- `G_k(α)` (Wilken §2.1): counts successor stages in the `·[k-1]`-descent from `α` to `0`. -/
def G (k : ℕ) (α : O) : ℕ :=
  Ordinal.limitRecOn (motive := fun _ => ℕ) α
    0
    (fun _ ih => ih + 1)
    (fun l _ IH => if h : S.fs l (k - 1) < l then IH (S.fs l (k - 1)) h else 0)

/-- `P_k(α)` (Wilken §2.1): generalized predecessor along `·[k-1]`. -/
def P (k : ℕ) (α : O) : O :=
  Ordinal.limitRecOn (motive := fun _ => O) α
    0
    (fun β _ => β)
    (fun l _ IH => if h : S.fs l (k - 1) < l then IH (S.fs l (k - 1)) h else 0)

theorem G_zero (k : ℕ) : S.G k 0 = 0 := by unfold G; rw [limitRecOn_zero]

theorem G_succ (k : ℕ) (β : O) : S.G k (β + 1) = S.G k β + 1 := by
  unfold G; rw [limitRecOn_add_one]

theorem G_lim (k : ℕ) {l : O} (hlτ : l < S.τ) (hl : IsSuccLimit l) :
    S.G k l = S.G k (S.fs l (k - 1)) := by
  unfold G; rw [limitRecOn_limit _ _ _ _ hl]; simp [S.fs_lim_lt hlτ hl (k - 1)]

theorem P_zero (k : ℕ) : S.P k 0 = 0 := by unfold P; rw [limitRecOn_zero]

theorem P_succ (k : ℕ) (β : O) : S.P k (β + 1) = β := by unfold P; rw [limitRecOn_add_one]

theorem P_lim (k : ℕ) {l : O} (hlτ : l < S.τ) (hl : IsSuccLimit l) :
    S.P k l = S.P k (S.fs l (k - 1)) := by
  unfold P; rw [limitRecOn_limit _ _ _ _ hl]; simp [S.fs_lim_lt hlτ hl (k - 1)]

theorem P_lt_of_pos (k : ℕ) {α : O} (hα : α < S.τ) (hpos : 0 < α) : S.P k α < α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, hβ⟩ | hl
    · exact absurd hpos (lt_irrefl _)
    · rw [Order.succ_eq_add_one] at hβ; rw [← hβ, S.P_succ]; exact lt_add_one β
    · rw [S.P_lim k hα hl]
      have hlt := S.fs_lim_lt hα hl (k - 1)
      exact (ih _ hlt (hlt.trans hα) (S.fs_lim_pos_n hα hl (k - 1))).trans hlt

theorem P_le (k : ℕ) {α : O} (hα : α < S.τ) : S.P k α ≤ α := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ α) with rfl | hpos
  · rw [S.P_zero]
  · exact (S.P_lt_of_pos k hα hpos).le

theorem P_lt_tau (k : ℕ) {α : O} (hα : α < S.τ) : S.P k α < S.τ :=
  (S.P_le k hα).trans_lt hα

theorem G_pos_of_pos (k : ℕ) {α : O} (hα : α < S.τ) (hpos : 0 < α) : 0 < S.G k α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, hβ⟩ | hl
    · exact absurd hpos (lt_irrefl _)
    · rw [Order.succ_eq_add_one] at hβ; rw [← hβ, S.G_succ]; omega
    · rw [S.G_lim k hα hl]
      have hlt := S.fs_lim_lt hα hl (k - 1)
      exact ih _ hlt (hlt.trans hα) (S.fs_lim_pos_n hα hl (k - 1))

theorem G_eq_zero_iff (k : ℕ) {α : O} (hα : α < S.τ) : S.G k α = 0 ↔ α = 0 := by
  constructor
  · intro h
    rcases eq_or_lt_of_le (zero_le : 0 ≤ α) with rfl | hpos
    · rfl
    · exact absurd h (Nat.ne_of_gt (S.G_pos_of_pos k hα hpos))
  · rintro rfl; exact S.G_zero k

/-- **Wilken (2026) Lemma 2.1**: `G_k (P_k α) = G_k α - 1`. -/
theorem lemma_2_1 (k : ℕ) {α : O} (hα : α < S.τ) : S.G k (S.P k α) = S.G k α - 1 := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, hβ⟩ | hl
    · rw [S.P_zero, S.G_zero]
    · rw [Order.succ_eq_add_one] at hβ; rw [← hβ, S.P_succ, S.G_succ]; omega
    · rw [S.P_lim k hα hl, S.G_lim k hα hl]
      have hlt := S.fs_lim_lt hα hl (k - 1)
      exact ih _ hlt (hlt.trans hα)

/-- Iterated fundamental-sequence descent `α[n]^i` (Wilken §2.1). -/
def iterStep (n : ℕ) (α : O) : ℕ → O
  | 0 => α
  | i + 1 => S.fs (iterStep n α i) n

theorem iterStep_zero (n : ℕ) (α : O) : S.iterStep n α 0 = α := rfl
theorem iterStep_succ (n : ℕ) (α : O) (i : ℕ) :
    S.iterStep n α (i + 1) = S.fs (S.iterStep n α i) n := rfl

theorem iterStep_add (n : ℕ) (α : O) (i j : ℕ) :
    S.iterStep n α (i + j) = S.iterStep n (S.iterStep n α i) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Nat.add_succ, iterStep_succ, ih]

theorem iterStep_le (n : ℕ) {α : O} (hα : α < S.τ) : ∀ i, S.iterStep n α i ≤ α := by
  intro i
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [iterStep_succ]
    rcases eq_or_lt_of_le (zero_le : 0 ≤ S.iterStep n α i) with h0 | hpos
    · rw [← h0, S.fs_zero]; exact zero_le
    · exact (S.fs_lt_of_pos (ih.trans_lt hα) hpos n).le.trans ih

theorem iterStep_lt_tau (n : ℕ) {α : O} (hα : α < S.τ) (i : ℕ) : S.iterStep n α i < S.τ :=
  (S.iterStep_le n hα i).trans_lt hα

theorem iterStep_antitone (n : ℕ) {α : O} (hα : α < S.τ) {i j : ℕ} (h : i ≤ j) :
    S.iterStep n α j ≤ S.iterStep n α i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [S.iterStep_add]
  exact S.iterStep_le n (S.iterStep_lt_tau n hα i) d

theorem iterStep_terminates (n : ℕ) {α : O} (hα : α < S.τ) : ∃ i, S.iterStep n α i = 0 := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases eq_or_lt_of_le (zero_le : 0 ≤ α) with rfl | hpos
    · exact ⟨0, rfl⟩
    · have hlt := S.fs_lt_of_pos hα hpos n
      obtain ⟨i, hi⟩ := ih _ hlt (hlt.trans hα)
      refine ⟨i + 1, ?_⟩
      rw [Nat.add_comm, S.iterStep_add]
      exact hi

/-- `i⋆_{k,α}`: minimal `i` such that `α[k-1]^i = 0`. -/
def iStar (k : ℕ) {α : O} (hα : α < S.τ) : ℕ :=
  Nat.find (S.iterStep_terminates (k - 1) hα)

theorem iterStep_iStar (k : ℕ) {α : O} (hα : α < S.τ) :
    S.iterStep (k - 1) α (S.iStar k hα) = 0 :=
  Nat.find_spec (S.iterStep_terminates (k - 1) hα)

theorem iterStep_pos_of_lt_iStar (k : ℕ) {α : O} (hα : α < S.τ) {i : ℕ} (hi : i < S.iStar k hα) :
    0 < S.iterStep (k - 1) α i :=
  pos_iff_ne_zero.2 (Nat.find_min (S.iterStep_terminates (k - 1) hα) hi)

/-- **Wilken (2026) Lemma 2.2 (part 1)**: along `α[k-1]^i`, `G_k` is weakly decreasing and drops
by 1 at `i` iff `α[k-1]^i` is a successor ordinal (staying constant at limits). -/
theorem lemma_2_2_step (k : ℕ) {α : O} (hα : α < S.τ) (i : ℕ) :
    (S.G k (S.iterStep (k - 1) α (i + 1)) ≤ S.G k (S.iterStep (k - 1) α i)) ∧
    (S.G k (S.iterStep (k - 1) α (i + 1)) < S.G k (S.iterStep (k - 1) α i) ↔
      ∃ β, S.iterStep (k - 1) α i = β + 1) := by
  have hxτ : S.iterStep (k - 1) α i < S.τ := S.iterStep_lt_tau (k - 1) hα i
  rw [S.iterStep_succ]
  generalize hx : S.iterStep (k - 1) α i = x at hxτ ⊢
  rcases zero_or_succ_or_isSuccLimit x with rfl | ⟨β, hβ⟩ | hl
  · rw [S.fs_zero, S.G_zero]
    refine ⟨le_rfl, ⟨fun h => absurd h (lt_irrefl _), fun ⟨γ, hγ⟩ => ?_⟩⟩
    exact absurd hγ.symm (ne_of_gt (lt_of_le_of_lt zero_le (lt_add_one γ)))
  · rw [Order.succ_eq_add_one] at hβ
    rw [← hβ, S.fs_succ ((lt_add_one β).trans (hβ.symm ▸ hxτ)), S.G_succ]
    exact ⟨Nat.le_succ _, ⟨fun _ => ⟨β, rfl⟩, fun _ => Nat.lt_succ_self _⟩⟩
  · rw [S.G_lim k hxτ hl]
    refine ⟨le_rfl, ⟨fun h => absurd h (lt_irrefl _), fun ⟨γ, hγ⟩ => ?_⟩⟩
    rw [hγ, ← Order.succ_eq_add_one] at hl
    exact absurd hl (Order.not_isSuccLimit_succ γ)

theorem G_iterStep_antitone (k : ℕ) {α : O} (hα : α < S.τ) {i j : ℕ} (h : i ≤ j) :
    S.G k (S.iterStep (k - 1) α j) ≤ S.G k (S.iterStep (k - 1) α i) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (S.lemma_2_2_step k hα _).1.trans ih

/-- Every `P_k`-iterate appears along `iterStep (k - 1)` right after a successor stage. -/
theorem P_eq_iterStep_succ (k : ℕ) {α : O} (hα : α < S.τ) (hpos : 0 < α) :
    ∃ i, S.iterStep (k - 1) α i = S.P k α + 1 ∧
      S.iterStep (k - 1) α (i + 1) = S.P k α ∧
      ∀ j ≤ i, S.G k (S.iterStep (k - 1) α j) = S.G k α := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, hβ⟩ | hl
    · exact absurd hpos (lt_irrefl _)
    · rw [Order.succ_eq_add_one] at hβ
      refine ⟨0, ?_, ?_, fun j hj => by obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; rfl⟩
      · rw [S.iterStep_zero, ← hβ, S.P_succ]
      · rw [S.iterStep_succ, S.iterStep_zero, ← hβ, S.P_succ,
            S.fs_succ ((lt_add_one β).trans (hβ.symm ▸ hα))]
    · have hlt := S.fs_lim_lt hα hl (k - 1)
      obtain ⟨i, hi1, hi2, hi3⟩ := ih _ hlt (hlt.trans hα) (S.fs_lim_pos_n hα hl (k - 1))
      refine ⟨i + 1, ?_, ?_, fun j hj => ?_⟩
      · rw [Nat.add_comm, S.iterStep_add, S.P_lim k hα hl]; exact hi1
      · rw [show i + 1 + 1 = 1 + (i + 1) by omega, S.iterStep_add, S.P_lim k hα hl]; exact hi2
      · cases j with
        | zero => rfl
        | succ j' =>
          rw [show j' + 1 = 1 + j' by omega, S.iterStep_add, S.G_lim k hα hl]
          exact hi3 j' (by omega)

/-- Iterated `P_k` satisfies `G_k (P_k^[j] α) = G_k α - j` (Wilken Lemma 2.2 / 2.6(3)). -/
theorem G_iterate_P (k : ℕ) {α : O} (hα : α < S.τ) :
    ∀ j, S.G k ((S.P k)^[j] α) = S.G k α - j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : (S.P k)^[j] α < S.τ := by
      clear ih
      induction j with
      | zero => exact hα
      | succ j' ih' => rw [Function.iterate_succ_apply']; exact S.P_lt_tau k ih'
    rw [Function.iterate_succ_apply', S.lemma_2_1 k hlt, ih]; omega

theorem iterate_P_lt_tau (k : ℕ) {α : O} (hα : α < S.τ) (j : ℕ) : (S.P k)^[j] α < S.τ := by
  induction j with
  | zero => exact hα
  | succ j ih => rw [Function.iterate_succ_apply']; exact S.P_lt_tau k ih

theorem iterate_P_eq_zero_iff (k : ℕ) {α : O} (hα : α < S.τ) (j : ℕ) :
    (S.P k)^[j] α = 0 ↔ S.G k α ≤ j := by
  rw [← S.G_eq_zero_iff k (S.iterate_P_lt_tau k hα j), S.G_iterate_P k hα j]
  omega

/-- Every `P_k^[j] α` occurs as `iterStep (k - 1) α i` for some `i` (Wilken Lemma 2.2 part 2). -/
theorem exists_iterStep_of_iterate_P (k : ℕ) {α : O} (hα : α < S.τ) :
    ∀ j, ∃ i, S.iterStep (k - 1) α i = (S.P k)^[j] α := by
  intro j
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨i, hi⟩ := ih
    rw [Function.iterate_succ_apply']
    set y := (S.P k)^[j] α
    have hyτ : y < S.τ := S.iterate_P_lt_tau k hα j
    rcases eq_or_lt_of_le (zero_le : 0 ≤ y) with h0 | hpos
    · refine ⟨i, ?_⟩; rw [hi, ← h0, S.P_zero]
    · obtain ⟨m, _, hm2, _⟩ := S.P_eq_iterStep_succ k hyτ hpos
      refine ⟨i + (m + 1), ?_⟩
      rw [S.iterStep_add, hi, hm2]

theorem add_one_lt_tau {α : O} (hα : α < S.τ) : α + 1 < S.τ := by
  rw [← S.master_iSup] at hα
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hα
  exact (Order.add_one_le_of_lt hn).trans_lt ((S.master_strictMono (Nat.lt_succ_self n)).trans (S.master_lt (n + 1)))

theorem add_nat_lt_tau {α : O} (hα : α < S.τ) (l : ℕ) : α + (l : O) < S.τ := by
  induction l with
  | zero => simpa using hα
  | succ l ih =>
    rw [Nat.cast_succ, ← add_assoc]
    exact S.add_one_lt_tau ih

theorem G_add_nat (k : ℕ) (α : O) (l : ℕ) : S.G k (α + (l : O)) = S.G k α + l := by
  induction l with
  | zero => simp
  | succ l ih => rw [Nat.cast_succ, ← add_assoc, S.G_succ, ih]; omega

/-! ### Maximality Quotients (Wilken §2.2, Lemmas 2.3–2.10 & Theorem 2.11) -/

/-- **Wilken (2026) Lemma 2.3**: For `k ≥ 2` and `α ∈ (β[j], β)`, descending from `α` along
`·[k-1]` hits `β[j]` via a successor stage, and hence `G_k(β[j]) < G_k(α)`. -/
theorem lemma_2_3 {j k : ℕ} (hk : 2 ≤ k) {α β : O} (hβ : β < S.τ)
    (h1 : S.fs β j < α) (h2 : α < β) :
    (∃ h, S.iterStep (k - 1) α (h + 1) = S.fs β j ∧
      ∃ γ, S.iterStep (k - 1) α h = γ + 1) ∧
    S.G k (S.fs β j) < S.G k α := by
  have hβlim : IsSuccLimit β := by
    rcases zero_or_succ_or_isSuccLimit β with rfl | ⟨γ, hγ⟩ | hl
    · exact absurd h2 (not_lt.2 zero_le)
    · rw [Order.succ_eq_add_one] at hγ
      rw [← hγ, S.fs_succ ((lt_add_one γ).trans (hγ.symm ▸ hβ)) j] at h1
      exact absurd (Order.add_one_le_of_lt h1) (not_le.2 (hγ.symm ▸ h2))
    · exact hl
  have hατ : α < S.τ := h2.trans hβ
  have hex : ∃ i, S.iterStep (k - 1) α i ≤ S.fs β j := by
    obtain ⟨i, hi⟩ := S.iterStep_terminates (k - 1) hατ
    exact ⟨i, hi.symm ▸ zero_le⟩
  have hm_le : S.iterStep (k - 1) α (Nat.find hex) ≤ S.fs β j := Nat.find_spec hex
  have hm_pos : 0 < Nat.find hex := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, S.iterStep_zero] at hm_le
      exact absurd (h1.trans_le hm_le) (lt_irrefl _)
    · exact hpos
  obtain ⟨h, hh_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
  rw [hh_eq] at hm_le
  have hh_gt : S.fs β j < S.iterStep (k - 1) α h :=
    not_le.1 (Nat.find_min hex (hh_eq.symm ▸ Nat.lt_succ_self h))
  set x := S.iterStep (k - 1) α h
  have hx_lt_β : x < β := (S.iterStep_le (k - 1) hατ h).trans_lt h2
  have hxτ : x < S.τ := hx_lt_β.trans hβ
  have hx_succ : ∃ γ, x = γ + 1 := by
    rcases zero_or_succ_or_isSuccLimit x with h0 | ⟨γ, hγ⟩ | hxl
    · exact absurd (h0 ▸ hh_gt) (not_lt.2 zero_le)
    · exact ⟨γ, (Order.succ_eq_add_one γ ▸ hγ).symm⟩
    · exfalso
      have hbach : S.fs β j ≤ S.fs x 0 := S.bachmann hβ hβlim j hh_gt hx_lt_β hxl
      have hstr : S.fs x 0 < S.fs x (k - 1) :=
        S.fs_lim_strictMono hxτ hxl (by omega)
      have hstep : S.iterStep (k - 1) α (h + 1) = S.fs x (k - 1) := rfl
      exact not_lt.2 hm_le (hstep ▸ hbach.trans_lt hstr)
  obtain ⟨γ, hγ⟩ := hx_succ
  have heq : S.iterStep (k - 1) α (h + 1) = S.fs β j := by
    have hstep : S.iterStep (k - 1) α (h + 1) = γ := by
      rw [S.iterStep_succ]
      change S.fs x (k - 1) = γ
      rw [hγ, S.fs_succ ((lt_add_one γ).trans (hγ ▸ hxτ))]
    rw [hstep] at hm_le ⊢
    exact le_antisymm hm_le (Order.lt_add_one_iff.1 (hγ ▸ hh_gt))
  have hGlt : S.G k (S.fs β j) < S.G k α := by
    rw [← heq]
    have h1' : S.G k (S.iterStep (k - 1) α (h + 1)) < S.G k (S.iterStep (k - 1) α h) :=
      (S.lemma_2_2_step k hατ h).2.2 ⟨γ, hγ⟩
    exact lt_of_lt_of_le h1' (S.G_iterStep_antitone k hατ (Nat.zero_le h))
  exact ⟨⟨h, heq, γ, hγ⟩, hGlt⟩

/-- `α < τ` is maximal with respect to `G_k` (Wilken §2.2). -/
def IsMaximal (k : ℕ) (α : O) : Prop :=
  α < S.τ ∧ ∀ β < S.τ, S.G k β = S.G k α → β ≤ α

/-- **Wilken (2026) Lemma 2.4**: For `k ≥ 2`, `(G_k(τ_n))` is strictly increasing, and every `τ_n`
is strongly maximal (`β > τ_n → G_k(β) > G_k(τ_n)`), hence maximal with respect to `G_k`. -/
theorem lemma_2_4_strictMono {k : ℕ} (hk : 2 ≤ k) :
    StrictMono (fun n => S.G k (S.master n)) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have hlt := S.master_strictMono (Nat.lt_succ_self n)
  rcases zero_or_succ_or_isSuccLimit (S.master (n + 1)) with h0 | ⟨γ, hγ⟩ | hl
  · exact absurd (h0 ▸ hlt) (not_lt.2 zero_le)
  · rw [Order.succ_eq_add_one] at hγ
    have hγeq : S.master n = γ := by
      rw [← S.master_step n, ← hγ, S.fs_succ ((lt_add_one γ).trans (hγ.symm ▸ S.master_lt (n + 1))) 0]
    rw [hγeq, ← hγ, S.G_succ]; omega
  · have hpos : S.fs (S.master (n + 1)) 0 < S.fs (S.master (n + 1)) (k - 1) :=
      S.fs_lim_strictMono (S.master_lt (n + 1)) hl (by omega)
    have hlt2 : S.fs (S.master (n + 1)) (k - 1) < S.master (n + 1) :=
      S.fs_lim_lt (S.master_lt (n + 1)) hl (k - 1)
    have h23 := (S.lemma_2_3 hk (S.master_lt (n + 1)) hpos hlt2).2
    rw [S.master_step n, ← S.G_lim k (S.master_lt (n + 1)) hl] at h23
    exact h23

theorem lemma_2_4_strong {k : ℕ} (hk : 2 ≤ k) (n : ℕ) {β : O}
    (h1 : S.master n < β) (h2 : β < S.τ) : S.G k (S.master n) < S.G k β := by
  have hex : ∃ j, n ≤ j ∧ β < S.master (j + 1) := by
    rw [← S.master_iSup] at h2
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 h2
    refine ⟨max n m, le_max_left _ _, ?_⟩
    exact hm.trans_le (S.master_strictMono.monotone (by omega))
  have hj_spec := Nat.find_spec hex
  have hle_j : S.master (Nat.find hex) ≤ β := by
    by_cases hjn : Nat.find hex = n
    · rw [hjn]; exact h1.le
    · have hgt : n < Nat.find hex := Nat.lt_of_le_of_ne hj_spec.1 (Ne.symm hjn)
      obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.find hex ≠ 0)
      have hmin := Nat.find_min hex (hj'.symm ▸ Nat.lt_succ_self j')
      push Not at hmin
      rw [hj']
      exact hmin (by omega)
  rcases hle_j.eq_or_lt with heq | hlt_j
  · have hnj : n < Nat.find hex := S.master_strictMono.lt_iff_lt.1 (by rw [heq]; exact h1)
    rw [← heq]
    exact S.lemma_2_4_strictMono hk hnj
  · have h23 := (S.lemma_2_3 hk (S.master_lt (Nat.find hex + 1)) (by rw [S.master_step]; exact hlt_j) hj_spec.2).2
    rw [S.master_step] at h23
    exact lt_of_le_of_lt ((S.lemma_2_4_strictMono hk).monotone hj_spec.1) h23

theorem lemma_2_4_maximal {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : S.IsMaximal k (S.master n) :=
  ⟨S.master_lt n, fun β hβ hG => by
    by_contra h
    exact absurd hG (Nat.ne_of_gt (S.lemma_2_4_strong hk n (not_le.1 h) hβ))⟩

/-- **Wilken (2026) Lemma 2.5**: Maximality with respect to `G_k` (`k ≥ 2`) implies strong
maximality (`α < β < τ → G_k(α) < G_k(β)`). -/
theorem lemma_2_5 {k : ℕ} (hk : 2 ≤ k) {α : O} (hmax : S.IsMaximal k α) :
    ∀ β, α < β → β < S.τ → S.G k α < S.G k β := by
  by_contra h
  push Not at h
  have hex : ∃ β : O, α < β ∧ β < S.τ ∧ S.G k β ≤ S.G k α := h
  set T : Set O := {β : O | α < β ∧ β < S.τ ∧ S.G k β ≤ S.G k α}
  have hTne : T.Nonempty := let ⟨b, hb⟩ := hex; ⟨b, hb⟩
  set β := sInf T
  have hβ_mem : α < β ∧ β < S.τ ∧ S.G k β ≤ S.G k α := csInf_mem hTne
  have hβ_min : ∀ γ, α < γ → γ < β → S.G k α < S.G k γ := by
    intro γ h1 h2
    by_contra hle
    exact not_lt.2 (csInf_le (OrderBot.bddBelow T) (show γ ∈ T from ⟨h1, h2.trans hβ_mem.2.1, not_lt.1 hle⟩)) h2
  have hex_i : ∃ i, S.iterStep (k - 1) β i ≤ α := by
    obtain ⟨i, hi⟩ := S.iterStep_terminates (k - 1) hβ_mem.2.1
    exact ⟨i, hi.symm ▸ zero_le⟩
  have hm_le : S.iterStep (k - 1) β (Nat.find hex_i) ≤ α := Nat.find_spec hex_i
  have hm_pos : 0 < Nat.find hex_i := by
    rcases Nat.eq_zero_or_pos (Nat.find hex_i) with h0 | hpos
    · rw [h0, S.iterStep_zero] at hm_le; exact absurd (hβ_mem.1.trans_le hm_le) (lt_irrefl _)
    · exact hpos
  obtain ⟨i, hi_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm_pos)
  rw [hi_eq] at hm_le
  have hi_gt : α < S.iterStep (k - 1) β i := not_le.1 (Nat.find_min hex_i (hi_eq.symm ▸ Nat.lt_succ_self i))
  set x := S.iterStep (k - 1) β i
  have hxτ : x < S.τ := S.iterStep_lt_tau (k - 1) hβ_mem.2.1 i
  rcases hm_le.eq_or_lt with heq | hlt
  · rcases zero_or_succ_or_isSuccLimit x with h0 | ⟨γ, hγ⟩ | hxl
    · exact absurd (h0 ▸ hi_gt) (not_lt.2 zero_le)
    · rw [Order.succ_eq_add_one] at hγ
      have hG1 : S.G k α < S.G k x := by
        rw [← heq]; exact (S.lemma_2_2_step k hβ_mem.2.1 i).2.2 ⟨γ, hγ.symm⟩
      have hG2 : S.G k x ≤ S.G k β := S.G_iterStep_antitone k hβ_mem.2.1 (Nat.zero_le i)
      exact not_le.2 (hG1.trans_le hG2) hβ_mem.2.2
    · have hGeq : S.G k x = S.G k α := by
        rw [← heq, S.iterStep_succ, S.G_lim k hxτ hxl]
      exact not_lt.2 (hmax.2 x hxτ hGeq) hi_gt
  · have h23 := (S.lemma_2_3 hk hxτ hlt hi_gt).2
    have hGx_lt : S.G k x < S.G k α := by
      have hxl : IsSuccLimit x := by
        rcases zero_or_succ_or_isSuccLimit x with h0 | ⟨γ, hγ⟩ | hxl
        · exact absurd (h0 ▸ hi_gt) (not_lt.2 zero_le)
        · rw [Order.succ_eq_add_one] at hγ
          rw [S.iterStep_succ] at hlt
          change S.fs x (k - 1) < α at hlt
          rw [← hγ, S.fs_succ ((lt_add_one γ).trans (hγ.symm ▸ hxτ))] at hlt
          exact absurd (Order.add_one_le_of_lt hlt) (not_le.2 (hγ.symm ▸ hi_gt))
        · exact hxl
      rwa [← S.G_lim k hxτ hxl] at h23
    cases i with
    | zero =>
      -- `x = β`, so `G_k β < G_k α`; set `l = G_k α - G_k β`, then `G_k (β + l) = G_k α` and `α < β + l`
      set l := S.G k α - S.G k β
      have hGl : S.G k (β + (l : O)) = S.G k α := by
        rw [S.G_add_nat]; omega
      have hlt_add : α < β + (l : O) := hβ_mem.1.trans_le le_self_add
      exact not_lt.2 (hmax.2 (β + (l : O)) (S.add_nat_lt_tau hβ_mem.2.1 l) hGl) hlt_add
    | succ i' =>
      have hx_lt_β : x < β := by
        have hstep : S.iterStep (k - 1) β 1 < β :=
          S.fs_lt_of_pos hβ_mem.2.1 (lt_of_le_of_lt zero_le hβ_mem.1) (k - 1)
        exact (S.iterStep_antitone (k - 1) hβ_mem.2.1 (Nat.succ_le_succ (Nat.zero_le i'))).trans_lt hstep
      exact not_lt.2 hGx_lt.le (hβ_min x hi_gt hx_lt_β)

/-- **Wilken (2026) Lemma 2.6 (part 1)**: Along the `·[k-1]`-descent from `τ_n`, every `β ≥ τ_n[k-1]^i`
has `G_k(β) ≥ G_k(τ_n[k-1]^i)`. -/
theorem lemma_2_6_1 {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∀ i β, S.iterStep (k - 1) (S.master n) i ≤ β → β < S.τ →
      S.G k (S.iterStep (k - 1) (S.master n) i) ≤ S.G k β := by
  intro i
  induction i with
  | zero =>
    intro β hle hβ
    rcases hle.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (S.lemma_2_4_strong hk n hlt hβ).le
  | succ i ih =>
    intro β hle hβ
    set x := S.iterStep (k - 1) (S.master n) i
    have hxτ : x < S.τ := S.iterStep_lt_tau (k - 1) (S.master_lt n) i
    by_cases hxb : x ≤ β
    · exact (S.lemma_2_2_step k (S.master_lt n) i).1.trans (ih β hxb hβ)
    · have hbx : β < x := not_le.1 hxb
      rcases hle.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (S.lemma_2_3 hk hxτ (show S.fs x (k - 1) < β from hlt) hbx).2.le

/-- **Wilken (2026) Lemma 2.6 (part 2)**: Every `P_k^[j] (τ_n)` is maximal with respect to `G_k`. -/
theorem lemma_2_6_2 {k : ℕ} (hk : 2 ≤ k) (n j : ℕ) :
    S.IsMaximal k ((S.P k)^[j] (S.master n)) := by
  induction j with
  | zero => exact S.lemma_2_4_maximal hk n
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    set y := (S.P k)^[j] (S.master n)
    have hyτ : y < S.τ := ih.1
    rcases eq_or_lt_of_le (zero_le : 0 ≤ y) with h0 | hpos
    · rw [← h0, S.P_zero]
      refine ⟨S.master_lt 0 |>.trans_le le_rfl |>.trans_le' zero_le, fun β hβ hG => ?_⟩
      rw [S.G_zero] at hG
      rw [(S.G_eq_zero_iff k hβ).1 hG]
    · obtain ⟨i₀, hi₀⟩ := S.exists_iterStep_of_iterate_P k (S.master_lt n) j
      obtain ⟨m, hm1, hm2, _⟩ := S.P_eq_iterStep_succ k hyτ hpos
      refine ⟨S.P_lt_tau k hyτ, fun β hβ hG => ?_⟩
      by_contra hgt
      have hge : S.P k y + 1 ≤ β := Order.add_one_le_of_lt (not_le.1 hgt)
      have hstep : S.iterStep (k - 1) (S.master n) (i₀ + m) = S.P k y + 1 := by
        rw [S.iterStep_add, hi₀, hm1]
      have hGge : S.G k (S.P k y + 1) ≤ S.G k β :=
        hstep ▸ S.lemma_2_6_1 hk n (i₀ + m) β (hstep ▸ hge) hβ
      rw [S.G_succ, hG] at hGge
      omega

/-- **Wilken (2026) Lemma 2.6 (part 4)**: For `n₀ ≤ n`, `τ_{n₀}` is a `P_k`-iterate of `τ_n`. -/
theorem lemma_2_6_4 {k : ℕ} (hk : 2 ≤ k) {n₀ n : ℕ} (h : n₀ ≤ n) :
    ∃ j, (S.P k)^[j] (S.master n) = S.master n₀ := by
  set j := S.G k (S.master n) - S.G k (S.master n₀)
  refine ⟨j, ?_⟩
  have hle : S.G k (S.master n₀) ≤ S.G k (S.master n) :=
    (S.lemma_2_4_strictMono hk).monotone h
  have hGeq : S.G k ((S.P k)^[j] (S.master n)) = S.G k (S.master n₀) := by
    rw [S.G_iterate_P k (S.master_lt n) j]; omega
  have hmax1 := S.lemma_2_6_2 hk n j
  have hmax2 := S.lemma_2_4_maximal hk n₀
  exact le_antisymm (hmax2.2 _ hmax1.1 hGeq) (hmax1.2 _ hmax2.1 hGeq.symm)

/-- **Wilken (2026) Corollary 2.7 (part 1)**: For every `m : ℕ`, there is a maximal `α < τ` with
`G_k(α) = m`. -/
theorem cor_2_7_1 {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    ∃ α, S.IsMaximal k α ∧ S.G k α = m := by
  have hm : m ≤ S.G k (S.master m) := (S.lemma_2_4_strictMono hk).id_le m
  set j := S.G k (S.master m) - m
  refine ⟨(S.P k)^[j] (S.master m), S.lemma_2_6_2 hk m j, ?_⟩
  rw [S.G_iterate_P k (S.master_lt m) j]; omega

/-- **Wilken (2026) Corollary 2.9**: `α` is maximal with respect to `G_k` iff `α = P_k^[j] (τ_n)`
for some `n, j`. -/
theorem cor_2_9 {k : ℕ} (hk : 2 ≤ k) {α : O} :
    S.IsMaximal k α ↔ ∃ n j, α = (S.P k)^[j] (S.master n) := by
  constructor
  · intro hmax
    obtain ⟨β, hβmax, hβG⟩ := S.cor_2_7_1 hk (S.G k α)
    have hm : S.G k α ≤ S.G k (S.master (S.G k α)) :=
      (S.lemma_2_4_strictMono hk).id_le (S.G k α)
    set n := S.G k α
    set j := S.G k (S.master n) - S.G k α
    have hmax' := S.lemma_2_6_2 hk n j
    have hG' : S.G k ((S.P k)^[j] (S.master n)) = S.G k α := by
      rw [S.G_iterate_P k (S.master_lt n) j]; omega
    exact ⟨n, j, le_antisymm (hmax'.2 α hmax.1 hG'.symm) (hmax.2 _ hmax'.1 hG')⟩
  · rintro ⟨n, j, rfl⟩
    exact S.lemma_2_6_2 hk n j

/-- **Wilken (2026) Corollary 2.7 (part 2)**: `P_k` preserves maximality with respect to `G_k`. -/
theorem cor_2_7_2 {k : ℕ} (hk : 2 ≤ k) {α : O} (hmax : S.IsMaximal k α) :
    S.IsMaximal k (S.P k α) := by
  obtain ⟨n, j, rfl⟩ := (S.cor_2_9 hk).1 hmax
  rw [← Function.iterate_succ_apply' (S.P k) j]
  exact S.lemma_2_6_2 hk n (j + 1)

/-- **Wilken (2026) Definition 2.8**: The maximality quotient `τ / G_k`. -/
def MaxQuot (k : ℕ) : Type 1 := { α : O // S.IsMaximal k α }

instance (k : ℕ) : LinearOrder (S.MaxQuot k) := Subtype.instLinearOrder _

/-- **Wilken (2026) Lemma 2.10**: The maximality quotients are `⊆`-increasing:
`IsMaximal k α → IsMaximal (k + 1) α` for `k ≥ 2`. -/
theorem lemma_2_10 {k : ℕ} (hk : 2 ≤ k) {α : O} (hmax : S.IsMaximal k α) :
    S.IsMaximal (k + 1) α := by
  have hk1 : 2 ≤ k + 1 := by omega
  have hsub : ∀ γ, γ < S.τ → ∀ i, ∃ j, S.iterStep k γ j = S.iterStep (k - 1) γ i := by
    intro γ hγ i
    induction i with
    | zero => exact ⟨0, rfl⟩
    | succ i ih =>
      obtain ⟨j, hj⟩ := ih
      have hxτ : S.iterStep (k - 1) γ i < S.τ := S.iterStep_lt_tau (k - 1) hγ i
      rw [S.iterStep_succ]
      generalize hx : S.iterStep (k - 1) γ i = x at hxτ hj ⊢
      rcases zero_or_succ_or_isSuccLimit x with rfl | ⟨δ, hδ⟩ | hxl
      · refine ⟨j + 1, ?_⟩
        rw [S.iterStep_succ, hj, S.fs_zero, S.fs_zero]
      · rw [Order.succ_eq_add_one] at hδ
        refine ⟨j + 1, ?_⟩
        rw [S.iterStep_succ, hj, ← hδ, S.fs_succ ((lt_add_one δ).trans (hδ.symm ▸ hxτ)),
            S.fs_succ ((lt_add_one δ).trans (hδ.symm ▸ hxτ))]
      · have h1 : S.fs x (k - 1) < S.fs x k := S.fs_lim_strictMono hxτ hxl (by omega)
        have h2 : S.fs x k < x := S.fs_lim_lt hxτ hxl k
        obtain ⟨⟨h, hh, _⟩, _⟩ := S.lemma_2_3 hk1 hxτ h1 h2
        refine ⟨j + (1 + (h + 1)), ?_⟩
        rw [S.iterStep_add, hj, S.iterStep_add]
        simpa [S.iterStep_succ, S.iterStep_zero] using hh
  obtain ⟨n, m, rfl⟩ := (S.cor_2_9 hk).1 hmax
  cases m with
  | zero => exact S.lemma_2_4_maximal hk1 n
  | succ m' =>
    rw [Function.iterate_succ_apply']
    set y := (S.P k)^[m'] (S.master n)
    have hyτ : y < S.τ := S.iterate_P_lt_tau k (S.master_lt n) m'
    rcases eq_or_lt_of_le (zero_le : 0 ≤ y) with h0 | hpos
    · rw [← h0, S.P_zero]
      refine ⟨lt_of_le_of_lt zero_le (S.master_lt 0), fun β hβ hG => ?_⟩
      rw [S.G_zero] at hG
      rw [(S.G_eq_zero_iff (k + 1) hβ).1 hG]
    · obtain ⟨i₀, hi₀⟩ := S.exists_iterStep_of_iterate_P k (S.master_lt n) m'
      obtain ⟨r, hr1, _, _⟩ := S.P_eq_iterStep_succ k hyτ hpos
      have hstep : S.iterStep (k - 1) (S.master n) (i₀ + r) = S.P k y + 1 := by
        rw [S.iterStep_add, hi₀, hr1]
      obtain ⟨j, hj⟩ := hsub (S.master n) (S.master_lt n) (i₀ + r)
      rw [hstep] at hj
      refine ⟨S.P_lt_tau k hyτ, fun β hβ hG => ?_⟩
      by_contra hgt
      have hge : S.P k y + 1 ≤ β := Order.add_one_le_of_lt (not_le.1 hgt)
      have hGge : S.G (k + 1) (S.P k y + 1) ≤ S.G (k + 1) β := by
        have h1 := S.lemma_2_6_1 hk1 n j β (by simpa [hj] using hge) hβ
        simpa [hj] using h1
      rw [S.G_succ, hG] at hGge
      omega

/-- **Wilken (2026) Theorem 2.11**: `G_k` restricts to an order isomorphism `τ/G_k ≃o ℕ`. -/
def GEquiv {k : ℕ} (hk : 2 ≤ k) : S.MaxQuot k ≃o ℕ where
  toFun x := S.G k x.1
  invFun m := ⟨Classical.choose (S.cor_2_7_1 hk m), (Classical.choose_spec (S.cor_2_7_1 hk m)).1⟩
  left_inv x := by
    apply Subtype.ext
    set y := Classical.choose (S.cor_2_7_1 hk (S.G k x.1))
    have hy := Classical.choose_spec (S.cor_2_7_1 hk (S.G k x.1))
    exact le_antisymm (x.2.2 y hy.1.1 hy.2) (hy.1.2 x.1 x.2.1 hy.2.symm)
  right_inv m := (Classical.choose_spec (S.cor_2_7_1 hk m)).2
  map_rel_iff' {a b} := by
    constructor
    · intro hle
      by_contra hgt
      exact not_lt.2 hle (S.lemma_2_5 hk b.2 a.1 (not_le.1 hgt) a.2.1)
    · intro hle
      rcases hle.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (S.lemma_2_5 hk a.2 b.1 hlt b.2.1).le

/-- **Wilken (2026) Theorem 2.11 (second part)**: `P_k` is the exact predecessor on `τ/G_k`. -/
theorem thm_2_11_pred {k : ℕ} (hk : 2 ≤ k) {α : O} (hα : S.IsMaximal k α) :
    S.IsMaximal k (S.P k α) ∧
    S.G k (S.P k α) = S.G k α - 1 ∧
    ∀ β, S.IsMaximal k β → β < α → β ≤ S.P k α := by
  refine ⟨S.cor_2_7_2 hk hα, S.lemma_2_1 k hα.1, fun β hβ hlt => ?_⟩
  have hGlt : S.G k β < S.G k α := S.lemma_2_5 hk hβ α hlt hα.1
  have hGle : S.G k β ≤ S.G k (S.P k α) := by rw [S.lemma_2_1 k hα.1]; omega
  exact (S.GEquiv hk).map_rel_iff.1 (show S.GEquiv hk ⟨β, hβ⟩ ≤ S.GEquiv hk ⟨S.P k α, S.cor_2_7_2 hk hα⟩ from hGle)

/-! ### Goodstein Process and Cichon's Exact Hardy Identity (Wilken §3) -/

/-- Base-`k` representation `N[k ↦ ω]` (Wilken Def 3.1): unique `α ∈ τ/G_k` with `G_k(α) = N`. -/
def baseRep (k : ℕ) (hk : 2 ≤ k) (N : ℕ) : O :=
  ((S.GEquiv hk).symm N).1

theorem baseRep_isMaximal (k : ℕ) (hk : 2 ≤ k) (N : ℕ) :
    S.IsMaximal k (S.baseRep k hk N) :=
  ((S.GEquiv hk).symm N).2

theorem G_baseRep (k : ℕ) (hk : 2 ≤ k) (N : ℕ) :
    S.G k (S.baseRep k hk N) = N :=
  (S.GEquiv hk).apply_symm_apply N

theorem baseRep_G (k : ℕ) (hk : 2 ≤ k) {α : O} (hα : S.IsMaximal k α) :
    S.baseRep k hk (S.G k α) = α :=
  congrArg Subtype.val ((S.GEquiv hk).symm_apply_apply ⟨α, hα⟩)

/-- Base change `N[k ↦ l]` (Wilken Def 3.1). -/
def baseChange (k l : ℕ) (hk : 2 ≤ k) (N : ℕ) : ℕ :=
  S.G l (S.baseRep k hk N)

/-- Iterated generalized predecessor `P_{k+l} ∘ … ∘ P_{k+1} (α)` (Wilken §3, eq. (3)). -/
def iterP (k : ℕ) (α : O) : ℕ → O
  | 0 => α
  | l + 1 => S.P (k + l + 1) (iterP k α l)

theorem iterP_zero (k : ℕ) (α : O) : S.iterP k α 0 = α := rfl
theorem iterP_succ (k : ℕ) (α : O) (l : ℕ) :
    S.iterP k α (l + 1) = S.P (k + l + 1) (S.iterP k α l) := rfl

theorem iterP_le (k : ℕ) {α : O} (hα : α < S.τ) : ∀ l, S.iterP k α l ≤ α := by
  intro l
  induction l with
  | zero => exact le_rfl
  | succ l ih => exact (S.P_le (k + l + 1) (ih.trans_lt hα)).trans ih

theorem iterP_lt_tau (k : ℕ) {α : O} (hα : α < S.τ) (l : ℕ) : S.iterP k α l < S.τ :=
  (S.iterP_le k hα l).trans_lt hα

theorem iterP_isMaximal {k : ℕ} (hk : 2 ≤ k) {α : O} (hα : S.IsMaximal k α) :
    ∀ l, S.IsMaximal (k + l) (S.iterP k α l) := by
  intro l
  induction l with
  | zero => simpa [iterP] using hα
  | succ l ih =>
    rw [S.iterP_succ, show k + (l + 1) = k + l + 1 by omega]
    exact S.cor_2_7_2 (by omega) (S.lemma_2_10 (by omega) ih)

/-- The generalized Goodstein sequence starting at `N` in base `k ≥ 2` (Wilken §3):
`g_0 = N`, `g_{l+1} = g_l[k+l ↦ k+l+1] - 1`. -/
def goodsteinSeq (k : ℕ) (hk : 2 ≤ k) (N : ℕ) : ℕ → ℕ
  | 0 => N
  | l + 1 => S.baseChange (k + l) (k + l + 1) (by omega) (goodsteinSeq k hk N l) - 1

/-- Exact correspondence between the numeric Goodstein sequence and the ordinal `iterP` sequence
(Wilken §3, eq. `N_{l+1} = G_{k+l}(P_{k+l} … P_{k+1} α)`). -/
theorem goodsteinSeq_eq_G_iterP (k : ℕ) (hk : 2 ≤ k) (N : ℕ) :
    ∀ l, S.goodsteinSeq k hk N l = S.G (k + l) (S.iterP k (S.baseRep k hk N) l) := by
  intro l
  induction l with
  | zero => simp [goodsteinSeq, iterP, S.G_baseRep]
  | succ l ih =>
    rw [goodsteinSeq, ih, baseChange]
    have hmax := S.iterP_isMaximal hk (S.baseRep_isMaximal k hk N) l
    rw [S.baseRep_G (k + l) (by omega) hmax]
    rw [show k + (l + 1) = k + l + 1 by omega, S.iterP_succ]
    exact (S.lemma_2_1 (k + l + 1) hmax.1).symm

/-- **Generalized Goodstein termination (Wilken §3, eq. (3) / Corollary 3.2)**:
`∀ k, ∀ α < τ, ∃ l, P_{k+l} … P_{k+1} α = 0`. -/
theorem iterP_terminates (k : ℕ) {α : O} (hα : α < S.τ) :
    ∃ l, S.iterP k α l = 0 := by
  revert k
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro k
    rcases eq_or_lt_of_le (zero_le : 0 ≤ α) with rfl | hpos
    · exact ⟨0, rfl⟩
    · have hlt : S.P (k + 1) α < α := S.P_lt_of_pos (k + 1) hα hpos
      obtain ⟨l, hl⟩ := ih _ hlt (hlt.trans hα) (k + 1)
      refine ⟨l + 1, ?_⟩
      have hshift : ∀ m, S.iterP k α (m + 1) = S.iterP (k + 1) (S.P (k + 1) α) m := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [S.iterP_succ k α (m + 1), S.iterP_succ (k + 1) (S.P (k + 1) α) m, ihm,
              show k + (m + 1) + 1 = k + 1 + m + 1 by omega]
      rw [hshift l, hl]

/-- Termination of the numeric generalized Goodstein sequence (Wilken Corollary 3.2). -/
theorem goodsteinSeq_terminates (k : ℕ) (hk : 2 ≤ k) (N : ℕ) :
    ∃ l, S.goodsteinSeq k hk N l = 0 := by
  obtain ⟨l, hl⟩ := S.iterP_terminates k (S.baseRep_isMaximal k hk N).1
  exact ⟨l, by rw [S.goodsteinSeq_eq_G_iterP k hk N l, hl, S.G_zero]⟩

/-- Minimal termination length `min { l | P_{k+l} … P_{k+1} α = 0 }` (Wilken eq. (4)). -/
def goodsteinLen (k : ℕ) {α : O} (hα : α < S.τ) : ℕ :=
  Nat.find (S.iterP_terminates k hα)

theorem iterP_goodsteinLen (k : ℕ) {α : O} (hα : α < S.τ) :
    S.iterP k α (S.goodsteinLen k hα) = 0 :=
  Nat.find_spec (S.iterP_terminates k hα)

/-- **Cichon's exact Hardy identity (Wilken 2026 eq. (6))**:
For all `α < τ` and all `k : ℕ`, `k + goodsteinLen k α = hardy S.fs α k`. -/
theorem cichon_hardy_eq {α : O} (hα : α < S.τ) :
    ∀ k, k + S.goodsteinLen k hα = hardy S.fs α k := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro k
    rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, hβ⟩ | hl
    · have h0 : S.goodsteinLen k hα = 0 := by
        unfold goodsteinLen; exact (Nat.find_eq_zero _).2 rfl
      rw [h0, Nat.add_zero, hardy_zero]
    · rw [Order.succ_eq_add_one] at hβ
      subst hβ
      have hβτ : β < S.τ := (lt_add_one β).trans hα
      have hshift : ∀ m, S.iterP k (β + 1) (m + 1) = S.iterP (k + 1) β m := by
        intro m
        induction m with
        | zero => simp [iterP, S.P_succ]
        | succ m ihm =>
          rw [S.iterP_succ k (β + 1) (m + 1), S.iterP_succ (k + 1) β m, ihm,
              show k + (m + 1) + 1 = k + 1 + m + 1 by omega]
      have hlen : S.goodsteinLen k hα = S.goodsteinLen (k + 1) hβτ + 1 := by
        unfold goodsteinLen
        apply le_antisymm
        · exact Nat.find_min' _ (by rw [hshift]; exact Nat.find_spec (S.iterP_terminates (k + 1) hβτ))
        · have hLpos : 0 < Nat.find (S.iterP_terminates k hα) := by
            by_contra h0
            have hL0 : Nat.find (S.iterP_terminates k hα) = 0 := by omega
            have hspec := Nat.find_spec (S.iterP_terminates k hα)
            rw [hL0, S.iterP_zero] at hspec
            exact absurd hspec (ne_of_gt (lt_of_le_of_lt zero_le (lt_add_one β)))
          obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hLpos)
          have hspec := Nat.find_spec (S.iterP_terminates k hα)
          rw [hL', hshift] at hspec
          have := Nat.find_min' (S.iterP_terminates (k + 1) hβτ) hspec
          omega
      rw [hlen, show k + (S.goodsteinLen (k + 1) hβτ + 1) = (k + 1) + S.goodsteinLen (k + 1) hβτ by omega,
          ih β (lt_add_one β) hβτ (k + 1), hardy_succ]
    · have hlt := S.fs_lim_lt hα hl k
      have hfsτ : S.fs α k < S.τ := hlt.trans hα
      have hfspos : 0 < S.fs α k := S.fs_lim_pos_n hα hl k
      have hstep1 : S.P (k + 1) α = S.P (k + 1) (S.fs α k) := by
        simpa using S.P_lim (k + 1) hα hl
      have heq_pos : ∀ m, 0 < m → S.iterP k α m = S.iterP k (S.fs α k) m := by
        intro m hm
        obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
        induction m' with
        | zero => exact hstep1
        | succ m' ihm' =>
          rw [S.iterP_succ k α (m' + 1), S.iterP_succ k (S.fs α k) (m' + 1), ihm' (Nat.succ_pos _)]
      have hlen : S.goodsteinLen k hα = S.goodsteinLen k hfsτ := by
        unfold goodsteinLen
        have hpos1 : 0 < Nat.find (S.iterP_terminates k hα) := by
          by_contra h0
          have hspec := Nat.find_spec (S.iterP_terminates k hα)
          rw [show Nat.find (S.iterP_terminates k hα) = 0 by omega, S.iterP_zero] at hspec
          exact hl.ne_bot hspec
        have hpos2 : 0 < Nat.find (S.iterP_terminates k hfsτ) := by
          by_contra h0
          have hspec := Nat.find_spec (S.iterP_terminates k hfsτ)
          rw [show Nat.find (S.iterP_terminates k hfsτ) = 0 by omega, S.iterP_zero] at hspec
          exact ne_of_gt hfspos hspec
        apply le_antisymm
        · exact Nat.find_min' _ (by rw [heq_pos _ hpos2]; exact Nat.find_spec (S.iterP_terminates k hfsτ))
        · exact Nat.find_min' _ (by rw [← heq_pos _ hpos1]; exact Nat.find_spec (S.iterP_terminates k hα))
      rw [hlen, ih _ hlt hfsτ k, hardy_limit S.fs hl hlt]

/-- Numeric Goodstein termination length equals `hardy S.fs (baseRep k hk N) k - k`. -/
theorem goodsteinSeq_length_eq_hardy (k : ℕ) (hk : 2 ≤ k) (N : ℕ) :
    k + Nat.find (S.goodsteinSeq_terminates k hk N) = hardy S.fs (S.baseRep k hk N) k := by
  have heq : Nat.find (S.goodsteinSeq_terminates k hk N) =
      S.goodsteinLen k (S.baseRep_isMaximal k hk N).1 := by
    unfold goodsteinLen
    apply le_antisymm
    · refine Nat.find_min' _ ?_
      rw [S.goodsteinSeq_eq_G_iterP, Nat.find_spec (S.iterP_terminates k (S.baseRep_isMaximal k hk N).1), S.G_zero]
    · refine Nat.find_min' _ ?_
      have hspec := Nat.find_spec (S.goodsteinSeq_terminates k hk N)
      rw [S.goodsteinSeq_eq_G_iterP] at hspec
      exact (S.G_eq_zero_iff _ (S.iterP_lt_tau k (S.baseRep_isMaximal k hk N).1 _)).1 hspec
  rw [heq, S.cichon_hardy_eq]

/-- At the `n`-th master ordinal `τ_n`, the numeric Goodstein sequence starting from
`N = G_k(τ_n)` in base `k ≥ 2` has exact length `hardy S.fs (master n) k - k`. -/
theorem goodstein_master_eq_hardy (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    k + Nat.find (S.goodsteinSeq_terminates k hk (S.G k (S.master n))) =
      hardy S.fs (S.master n) k := by
  rw [S.goodsteinSeq_length_eq_hardy k hk (S.G k (S.master n)),
      S.baseRep_G k hk (S.lemma_2_4_maximal hk n)]

end WilkenGoodsteinSystem

/-! ## Section 2: Concrete Instantiations on `ε₀` and `Γ₀` -/

private theorem add_one_ne_zero'' (x : O) : x + 1 ≠ 0 :=
  ne_of_gt (lt_of_le_of_lt zero_le (lt_add_one x))

private theorem veblen_le_left' {a b : O} (h : a ≤ b) (c : O) : veblen a c ≤ veblen b c := by
  rcases h.lt_or_eq with hlt | rfl
  · rw [← veblen_veblen_of_lt hlt c]
    exact veblen_le_veblen_iff_right.2 (right_le_veblen b c)
  · exact le_rfl

private theorem veblen_lt_left_of_lt {a b c : O} (hab : a < b) (hc : c < veblen b c) :
    veblen a c < veblen b c := by
  rw [← veblen_veblen_of_lt hab c]
  exact veblen_lt_veblen_iff_right.2 hc

private theorem succ_lt_veblen (K x : O) : x + 1 < veblen K (x + 1) := by
  have hle : x + 1 ≤ veblen K (x + 1) := right_le_veblen K (x + 1)
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hlim : IsSuccLimit (veblen K (x + 1)) := isSuccLimit_veblen (Or.inr (add_one_ne_zero'' x))
    rw [← heq, ← Order.succ_eq_add_one] at hlim
    exact Order.not_isSuccLimit_succ x hlim

private theorem one_le_veblen (K c : O) : (1 : O) ≤ veblen K c := by
  have h0 : (1 : O) ≤ veblen K 0 := by
    rw [← opow_zero (a := ω), ← veblen_zero_apply]
    exact veblen_le_left' (zero_le : 0 ≤ K) 0
  exact h0.trans (veblen_le_veblen_iff_right.2 zero_le)

private theorem zero_lt_veblen (K c : O) : (0 : O) < veblen K c :=
  lt_of_lt_of_le zero_lt_one (one_le_veblen K c)

private theorem iterate_veblen_strictMono (K x : O) (hx : x < veblen K x) :
    StrictMono (fun n => (veblen K)^[n] x) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact veblen_lt_veblen_iff_right.2 ih

private theorem veblen_lt_gamma_zero {a b : O} (ha : a < Γ₀) (hb : b < Γ₀) : veblen a b < Γ₀ := by
  obtain ⟨n₁, hn₁⟩ := lt_gamma_zero.1 ha
  obtain ⟨n₂, hn₂⟩ := lt_gamma_zero.1 hb
  set n := max n₁ n₂
  have hg_mono : Monotone (fun k => (fun x => veblen x 0)^[k] 0) := by
    refine monotone_nat_of_le_succ fun k => ?_
    rw [Function.iterate_succ_apply']
    exact left_le_veblen _ 0
  have ha' : a < (fun x => veblen x 0)^[n] 0 := hn₁.trans_le (hg_mono (le_max_left _ _))
  have hb' : b < (fun x => veblen x 0)^[n + 1] 0 :=
    (hn₂.trans_le (hg_mono (le_max_right _ _))).trans_le (hg_mono (Nat.le_succ n))
  refine lt_gamma_zero.2 ⟨n + 1, ?_⟩
  have hfix : veblen a ((fun x => veblen x 0)^[n + 1] 0) = (fun x => veblen x 0)^[n + 1] 0 := by
    rw [Function.iterate_succ_apply']
    exact veblen_veblen_of_lt ha' 0
  rw [← hfix]
  exact veblen_lt_veblen_iff_right.2 hb'

private theorem veblen_one_zero_le_of_opow_le {p : O} (hp : ω ^ p ≤ p) : veblen 1 0 ≤ p := by
  have hp_eq : ω ^ p = p := le_antisymm hp (right_le_opow p one_lt_omega0)
  have hp_pos : 0 < p := by rw [← hp_eq]; exact opow_pos p omega0_pos
  have hl : IsLeast {β : O | 0 < veblen 1 β} 0 := ⟨zero_lt_veblen 1 0, fun _ _ => zero_le⟩
  have hG := (LogicUnity.CrossRepo.DeepTermCompare2.least_form one_ne_zero
    (LogicUnity.CrossRepo.DeepTermCompare3.G_least 1) hl).1
  rw [← hG]
  refine (LogicUnity.CrossRepo.DeepTermCompare3.G_least 1 0).2 ⟨hp_pos, fun j hj => ?_⟩
  have hj0 : j = 0 := Order.lt_one_iff.1 hj
  rw [hj0, veblen_zero_apply, hp_eq]

private theorem iterate_veblen_lt_veblen_succ {K₀ β : O} (hβ : ¬ IsSuccLimit β) (m : ℕ) :
    (veblen K₀)^[m] (prev (K₀ + 1) β + 1) < veblen (K₀ + 1) β := by
  induction m with
  | zero =>
    unfold prev
    split_ifs with h0
    · rw [h0, zero_add]
      have hlim := isSuccLimit_veblen (K := K₀ + 1) (a := 0) (Or.inl (add_one_ne_zero'' K₀))
      simpa using hlim.add_one_lt (zero_lt_veblen (K₀ + 1) 0)
    · have hpred : Ordinal.pred β + 1 = β := by
        rcases zero_or_succ_or_isSuccLimit β with rfl | ⟨γ, hγ⟩ | hl
        · exact absurd rfl h0
        · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
        · exact absurd hl hβ
      have hlt : veblen (K₀ + 1) (Ordinal.pred β) < veblen (K₀ + 1) β :=
        veblen_lt_veblen_iff_right.2 (lt_of_lt_of_eq (lt_add_one _) hpred)
      exact (isSuccLimit_veblen (Or.inl (add_one_ne_zero'' K₀))).add_one_lt hlt
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    rw [← veblen_veblen_of_lt (lt_add_one K₀) β]
    exact veblen_lt_veblen_iff_right.2 ih

/-- One principal step for the Wilken-Bachmann binary Veblen system `fsW` on `Γ₀`. -/
def stepAuxW (α c : O) (rec : ∀ β, β < α → ℕ → O) (n : ℕ) : O :=
  if c = 0 then 0
  else if hβ : IsSuccLimit (invVeblen₂ c) ∧ invVeblen₂ c < α then
    veblen (invVeblen₁ c) (rec (invVeblen₂ c) hβ.2 n)
  else if hK : IsSuccLimit (invVeblen₁ c) ∧ invVeblen₁ c < α then
    veblen (rec (invVeblen₁ c) hK.2 n)
      (if invVeblen₂ c = 0 then 0 else veblen (invVeblen₁ c) (Ordinal.pred (invVeblen₂ c)) + 1)
  else if invVeblen₁ c = 0 then
    ω ^ Ordinal.pred (invVeblen₂ c) *
      (if ω ^ Ordinal.pred (invVeblen₂ c) = Ordinal.pred (invVeblen₂ c) then (n : O) + 2 else (n : O) + 1)
  else
    (veblen (Ordinal.pred (invVeblen₁ c)))^[n + 1] (prev (invVeblen₁ c) (invVeblen₂ c) + 1)

def stepW (α : O) (rec : ∀ β, β < α → ℕ → O) (n : ℕ) : O :=
  pre α + stepAuxW α (ex α) rec n

/-- Wilken-Bachmann binary Veblen fundamental sequence system `fsW` on `Γ₀`.
Agrees literally with `fsΓ` (and Wilken's Example 1) below `ε₀`, satisfies strong Bachmann
at `n = 0` on all of `Γ₀`, and is sandwiched by `fsΓ α n ≤ fsW α n ≤ fsΓ α (n + 1)`. -/
def fsW : O → ℕ → O := wellFounded_lt.fix stepW

/-- Principal fundamental term `φ(K, β)[n]` for `fsW`. -/
def pvW (K β : O) (n : ℕ) : O :=
  if IsSuccLimit β then veblen K (fsW β n)
  else if IsSuccLimit K then veblen (fsW K n) (if β = 0 then 0 else veblen K (Ordinal.pred β) + 1)
  else if K = 0 then
    ω ^ Ordinal.pred β * (if ω ^ Ordinal.pred β = Ordinal.pred β then (n : O) + 2 else (n : O) + 1)
  else (veblen (Ordinal.pred K))^[n + 1] (prev K β + 1)

def prinW (c : O) (n : ℕ) : O := pvW (invVeblen₁ c) (invVeblen₂ c) n

theorem fsW_zero (n : ℕ) : fsW 0 n = 0 := by
  have e := congrFun (wellFounded_lt.fix_eq (C := fun _ => ℕ → O) stepW 0) n
  change fsW 0 n = _ at e
  rw [e]; simp [stepW, stepAuxW, pre, ex]

theorem fsW_succ (β : O) (n : ℕ) : fsW (β + 1) n = β := by
  have hcan : Canon (β + 1) β 0 := ⟨by rw [opow_zero], by rw [opow_zero]; exact one_dvd β⟩
  obtain ⟨hp, he⟩ := pre_ex_eq hcan
  have e := congrFun (wellFounded_lt.fix_eq (C := fun _ => ℕ → O) stepW (β + 1)) n
  change fsW (β + 1) n = _ at e
  rw [e]; unfold stepW stepAuxW; rw [hp, he, if_pos rfl, add_zero]

theorem fsW_canon {α ζ c : O} (h : Canon α ζ c) (hc : c ≠ 0) (hα : α < Γ₀) (n : ℕ) :
    fsW α n = ζ + prinW c n := by
  obtain ⟨hp, he⟩ := pre_ex_eq h
  have e := congrFun (wellFounded_lt.fix_eq (C := fun _ => ℕ → O) stepW α) n
  change fsW α n = _ at e
  rw [e]; unfold stepW; rw [hp, he]; unfold stepAuxW; rw [if_neg hc]; unfold prinW pvW
  have hβlt : invVeblen₂ c < α := lt_of_lt_of_le (invVeblen₂_lt c) (canon_le h)
  have hKlt : invVeblen₁ c < α :=
    lt_of_lt_of_le (invVeblen₁_lt_of_lt_gamma0 (lt_of_le_of_lt (canon_le h) hα)) (canon_le h)
  by_cases hlβ : IsSuccLimit (invVeblen₂ c)
  · rw [dif_pos ⟨hlβ, hβlt⟩, if_pos hlβ]; rfl
  · rw [dif_neg (fun h' => hlβ h'.1), if_neg hlβ]
    by_cases hlK : IsSuccLimit (invVeblen₁ c)
    · rw [dif_pos ⟨hlK, hKlt⟩, if_pos hlK]; rfl
    · rw [dif_neg (fun h' => hlK h'.1), if_neg hlK]

theorem prinW_of_nf {c K β : O} (e : ω ^ c = veblen K β) (h : β < veblen K β) (n : ℕ) :
    prinW c n = pvW K β n := by
  obtain ⟨e1, e2⟩ := nf c
  obtain ⟨rfl, rfl⟩ := nf_unique (e1.trans e) (by rw [e1]; exact e2) h
  rfl

theorem fsW_veblen_of_nf {K β : O} (h : β < veblen K β) (hKβ : veblen K β < Γ₀)
    (hne : K ≠ 0 ∨ β ≠ 0) (n : ℕ) :
    fsW (veblen K β) n = pvW K β n := by
  obtain ⟨c, hc⟩ := veblen_eq_opow K β
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [opow_zero] at hc
    have hl := isSuccLimit_veblen hne
    rw [hc] at hl; exact absurd hl (by simpa using Order.not_isSuccLimit_succ (0 : O))
  have hcan : Canon (veblen K β) 0 c := ⟨by rw [zero_add, hc], dvd_zero _⟩
  rw [fsW_canon hcan hc0 hKβ n, zero_add, prinW_of_nf hc.symm h n]

theorem pvW_limit {K β : O} (hβ : IsSuccLimit β) (n : ℕ) :
    pvW K β n = veblen K (fsW β n) := by
  unfold pvW; rw [if_pos hβ]

theorem pvW_limK {K β : O} (hK : IsSuccLimit K) (hβ : ¬ IsSuccLimit β) (n : ℕ) :
    pvW K β n = veblen (fsW K n) (if β = 0 then 0 else veblen K (Ordinal.pred β) + 1) := by
  unfold pvW; rw [if_neg hβ, if_pos hK]

theorem pvW_zero {β : O} (hβ : ¬ IsSuccLimit β) (n : ℕ) :
    pvW 0 β n =
      ω ^ Ordinal.pred β *
        (if ω ^ Ordinal.pred β = Ordinal.pred β then (n : O) + 2 else (n : O) + 1) := by
  unfold pvW; rw [if_neg hβ, if_neg not_isSuccLimit_zero, if_pos rfl]

theorem pvW_succK {K₀ β : O} (hβ : ¬ IsSuccLimit β) (n : ℕ) :
    pvW (K₀ + 1) β n = (veblen K₀)^[n + 1] (prev (K₀ + 1) β + 1) := by
  unfold pvW
  rw [if_neg hβ, if_neg (by rw [← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ K₀),
      if_neg (add_one_ne_zero'' K₀), Ordinal.pred_add_one]

/-- Positivity, `< α`, and strict monotonicity in `n` for `fsW` below `Γ₀`. -/
theorem lt_strictMono_posW : ∀ α < Γ₀, IsSuccLimit α →
    0 < fsW α 0 ∧ StrictMono (fsW α) ∧ ∀ n, fsW α n < α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hlim
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hlim.ne_bot
    have hc0 : c ≠ 0 := canon_ne_zero_of_limit hcan hlim
    have hKβ_eq : veblen (invVeblen₁ c) (invVeblen₂ c) = ω ^ c := (nf c).1
    have hβlt : invVeblen₂ c < ω ^ c := (nf c).2
    have hwc_le : ω ^ c ≤ α := canon_le hcan
    have hKlt : invVeblen₁ c < ω ^ c := invVeblen₁_lt_of_lt_gamma0 (lt_of_le_of_lt hwc_le hα)
    set K := invVeblen₁ c
    set β := invVeblen₂ c
    have hfs : ∀ m, fsW α m = ζ + pvW K β m := fun m => fsW_canon hcan hc0 hα m
    suffices hpv : 0 < pvW K β 0 ∧ StrictMono (pvW K β) ∧ ∀ n, pvW K β n < ω ^ c by
      refine ⟨by rw [hfs 0]; exact lt_of_lt_of_le hpv.1 le_add_self,
        fun a b hab => by rw [hfs a, hfs b]; exact (isNormal_add_right ζ).strictMono (hpv.2.1 hab),
        fun n => by rw [hfs n, hcan.1]; exact (isNormal_add_right ζ).strictMono (hpv.2.2 n)⟩
    by_cases hlβ : IsSuccLimit β
    · have hβ_lt_α : β < α := lt_of_lt_of_le hβlt hwc_le
      obtain ⟨_, hsm, hlt⟩ := ih β hβ_lt_α (hβ_lt_α.trans hα) hlβ
      refine ⟨by rw [pvW_limit hlβ]; exact zero_lt_veblen K _,
        fun a b hab => by rw [pvW_limit hlβ, pvW_limit hlβ]; exact veblen_lt_veblen_iff_right.2 (hsm hab),
        fun n => by rw [pvW_limit hlβ, ← hKβ_eq]; exact veblen_lt_veblen_iff_right.2 (hlt n)⟩
    · by_cases hlK : IsSuccLimit K
      · have hK_lt_α : K < α := lt_of_lt_of_le hKlt hwc_le
        obtain ⟨_, hsm, hlt⟩ := ih K hK_lt_α (hK_lt_α.trans hα) hlK
        set arg := if β = 0 then 0 else veblen K (Ordinal.pred β) + 1
        have harg_lt : ∀ b, arg < veblen b arg := by
          intro b; dsimp [arg]
          split_ifs with hβ0
          · exact zero_lt_veblen b 0
          · exact succ_lt_veblen b _
        have harg_lt_K : arg < veblen K β := by
          dsimp [arg]
          split_ifs with hβ0
          · rw [hβ0]; exact zero_lt_veblen K 0
          · have hpred : Ordinal.pred β + 1 = β := by
              rcases zero_or_succ_or_isSuccLimit β with h0 | ⟨γ, hγ⟩ | hl'
              · exact absurd h0 hβ0
              · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
              · exact absurd hl' hlβ
            have hlt' : veblen K (Ordinal.pred β) < veblen K β :=
              veblen_lt_veblen_iff_right.2 (lt_of_lt_of_eq (lt_add_one _) hpred)
            exact (isSuccLimit_veblen (Or.inl hlK.ne_bot)).add_one_lt hlt'
        refine ⟨by rw [pvW_limK hlK hlβ]; exact zero_lt_veblen _ _,
          fun a b hab => by
            rw [pvW_limK hlK hlβ, pvW_limK hlK hlβ]
            exact veblen_lt_left_of_lt (hsm hab) (harg_lt _),
          fun n => by
            rw [pvW_limK hlK hlβ, ← hKβ_eq, ← veblen_veblen_of_lt (hlt n) β]
            exact veblen_lt_veblen_iff_right.2 harg_lt_K⟩
      · by_cases hK0 : K = 0
        · have hβ0 : β ≠ 0 := by
            intro h0; rw [hK0, h0, veblen_zero_apply, opow_zero] at hKβ_eq
            have : (1 : O) < ω ^ c := by
              rw [← opow_zero (a := ω)]
              exact (opow_lt_opow_iff_right one_lt_omega0).2 (pos_iff_ne_zero.2 hc0)
            exact absurd hKβ_eq.symm (ne_of_gt this)
          have hpred : Ordinal.pred β + 1 = β := by
            rcases zero_or_succ_or_isSuccLimit β with h0 | ⟨γ, hγ⟩ | hl'
            · exact absurd h0 hβ0
            · rw [← hγ, Order.succ_eq_add_one, Ordinal.pred_add_one]
            · exact absurd hl' hlβ
          have hpos_pow : 0 < ω ^ Ordinal.pred β := opow_pos _ omega0_pos
          refine ⟨by
              rw [hK0, pvW_zero hlβ]
              split_ifs <;> exact mul_pos hpos_pow (by positivity),
            fun a b hab => by
              rw [hK0, pvW_zero hlβ, pvW_zero hlβ]
              split_ifs
              · exact (Ordinal.isNormal_mul_right hpos_pow).strictMono
                  (by exact_mod_cast (by omega : a + 2 < b + 2))
              · exact (Ordinal.isNormal_mul_right hpos_pow).strictMono
                  (by exact_mod_cast (by omega : a + 1 < b + 1)),
            fun n => by
              rw [hK0, pvW_zero hlβ, ← hKβ_eq, hK0, veblen_zero_apply]
              conv_rhs => rw [← hpred]
              rw [opow_add, opow_one]
              split_ifs
              · exact (Ordinal.isNormal_mul_right hpos_pow).strictMono
                  (by exact_mod_cast Ordinal.natCast_lt_omega0 (n + 2))
              · exact (Ordinal.isNormal_mul_right hpos_pow).strictMono
                  (by exact_mod_cast Ordinal.natCast_lt_omega0 (n + 1))⟩
        · rcases zero_or_succ_or_isSuccLimit K with h0 | ⟨K₀, hK₀⟩ | hl'
          · exact absurd h0 hK0
          · rw [Order.succ_eq_add_one] at hK₀
            have hx : prev (K₀ + 1) β + 1 < veblen K₀ (prev (K₀ + 1) β + 1) :=
              succ_lt_veblen K₀ _
            have hsm := iterate_veblen_strictMono K₀ (prev (K₀ + 1) β + 1) hx
            refine ⟨by
                rw [← hK₀, pvW_succK hlβ, Function.iterate_succ_apply']
                exact zero_lt_veblen K₀ _,
              fun a b hab => by
                rw [← hK₀, pvW_succK hlβ, pvW_succK hlβ]
                exact hsm (Nat.succ_lt_succ hab),
              fun n => by
                rw [← hK₀, pvW_succK hlβ, ← hKβ_eq, ← hK₀]
                exact iterate_veblen_lt_veblen_succ hlβ (n + 1)⟩
          · exact absurd hl' hlK

/-- Sandwich inequality: `fsΓ α n ≤ fsW α n ≤ fsΓ α (n + 1)` for all `α < Γ₀` and `n : ℕ`. -/
theorem fsΓ_le_fsW_le_fsΓ_succ : ∀ α < Γ₀, IsSuccLimit α →
    ∀ n, fsΓ α n ≤ fsW α n ∧ fsW α n ≤ fsΓ α (n + 1) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hlim n
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hlim.ne_bot
    have hc0 : c ≠ 0 := canon_ne_zero_of_limit hcan hlim
    have hβlt : invVeblen₂ c < α := lt_of_lt_of_le (invVeblen₂_lt c) (canon_le hcan)
    have hKlt : invVeblen₁ c < α :=
      lt_of_lt_of_le (invVeblen₁_lt_of_lt_gamma0 (lt_of_le_of_lt (canon_le hcan) hα)) (canon_le hcan)
    rw [fsΓ_canon hcan hc0 hα n, fsW_canon hcan hc0 hα n, fsΓ_canon hcan hc0 hα (n + 1)]
    suffices h : pvΓ (invVeblen₁ c) (invVeblen₂ c) n ≤ pvW (invVeblen₁ c) (invVeblen₂ c) n ∧
        pvW (invVeblen₁ c) (invVeblen₂ c) n ≤ pvΓ (invVeblen₁ c) (invVeblen₂ c) (n + 1) by
      exact ⟨add_le_add_right h.1 ζ, add_le_add_right h.2 ζ⟩
    set K := invVeblen₁ c
    set β := invVeblen₂ c
    unfold pvΓ pvW
    by_cases hlβ : IsSuccLimit β
    · rw [if_pos hlβ, if_pos hlβ, if_pos hlβ]
      obtain ⟨h1, h2⟩ := ih β hβlt (hβlt.trans hα) hlβ n
      exact ⟨veblen_le_veblen_iff_right.2 h1, veblen_le_veblen_iff_right.2 h2⟩
    · rw [if_neg hlβ, if_neg hlβ, if_neg hlβ]
      by_cases hlK : IsSuccLimit K
      · rw [if_pos hlK, if_pos hlK, if_pos hlK]
        obtain ⟨h1, h2⟩ := ih K hKlt (hKlt.trans hα) hlK n
        exact ⟨veblen_le_left' h1 _, veblen_le_left' h2 _⟩
      · rw [if_neg hlK, if_neg hlK, if_neg hlK]
        by_cases hK0 : K = 0
        · rw [if_pos hK0, if_pos hK0, if_pos hK0]
          split_ifs
          · refine ⟨mul_le_mul_right ?_ _, mul_le_mul_right ?_ _⟩
            · exact add_le_add_right (by norm_num) (n : O)
            · push_cast; rw [add_assoc]; norm_num
          · refine ⟨le_rfl, mul_le_mul_right ?_ _⟩
            exact add_le_add_left (by exact_mod_cast Nat.le_succ n) 1
        · rw [if_neg hK0, if_neg hK0, if_neg hK0]
          refine ⟨?_, le_rfl⟩
          rw [Function.iterate_succ_apply']
          exact right_le_veblen _ _

/-- `⨆ n, fsW α n = α` for every limit `α < Γ₀` (immediate from `fsΓ ≤ fsW < α` and `iSup_fsΓ`). -/
theorem iSup_fsW {α : O} (hα : α < Γ₀) (hlim : IsSuccLimit α) : (⨆ n, fsW α n) = α := by
  apply le_antisymm
  · exact ciSup_le fun n => ((lt_strictMono_posW α hα hlim).2.2 n).le
  · have hbd : BddAbove (Set.range (fsW α)) :=
      ⟨α, by rintro _ ⟨n, rfl⟩; exact ((lt_strictMono_posW α hα hlim).2.2 n).le⟩
    calc α = ⨆ n, fsΓ α n := (HardyVisibilityGamma0.iSup_fsΓ α hα hlim).symm
      _ ≤ ⨆ n, fsW α n := ciSup_mono hbd fun n => (fsΓ_le_fsW_le_fsΓ_succ α hα hlim n).1

/-- Below `ε₀`, `fsW` agrees literally with `fsΓ` (and with Wilken 2026 §2 Example 1). -/
private theorem zero_lt_gamma0 : (0 : O) < Γ₀ := by simp

private theorem one_lt_gamma0 : (1 : O) < Γ₀ := by
  simpa using natCast_lt_gamma (o := (0 : O)) 1

theorem fsW_eq_fsΓ_below_eps0 : ∀ α < veblen 1 0, IsSuccLimit α →
    ∀ n, fsW α n = fsΓ α n := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hlim n
    have hαΓ : α < Γ₀ := hα.trans (veblen_lt_gamma_zero one_lt_gamma0 zero_lt_gamma0)
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hlim.ne_bot
    have hc0 : c ≠ 0 := canon_ne_zero_of_limit hcan hlim
    have hwc_lt : ω ^ c < veblen 1 0 := lt_of_le_of_lt (canon_le hcan) hα
    have hK0 : invVeblen₁ c = 0 := by
      by_contra hne
      have h1 : (1 : O) ≤ invVeblen₁ c := Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 hne)
      have hge : veblen 1 0 ≤ ω ^ c := by
        rw [← (nf c).1]
        exact (veblen_le_left' h1 0).trans (veblen_le_veblen_iff_right.2 zero_le)
      exact not_lt.2 hge hwc_lt
    have hβeq : invVeblen₂ c = c := by
      have h := (nf c).1
      rw [hK0, veblen_zero_apply] at h
      exact (opow_right_inj one_lt_omega0).1 h
    have hc_lt_wc : c < ω ^ c := by simpa [hβeq] using (nf c).2
    rw [fsW_canon hcan hc0 hαΓ n, fsΓ_canon hcan hc0 hαΓ n]
    congr 1
    unfold prinW prinΓ pvW pvΓ
    rw [hK0, hβeq]
    by_cases hlc : IsSuccLimit c
    · rw [if_pos hlc, if_pos hlc]
      have hc_lt : c < α := lt_of_lt_of_le hc_lt_wc (canon_le hcan)
      rw [ih c hc_lt (hc_lt.trans hα) hlc n]
    · rw [if_neg hlc, if_neg hlc, if_neg not_isSuccLimit_zero, if_neg not_isSuccLimit_zero,
          if_pos rfl, if_pos rfl]
      have hne_fix : ω ^ Ordinal.pred c ≠ Ordinal.pred c := by
        intro hfix
        have hge : veblen 1 0 ≤ Ordinal.pred c := veblen_one_zero_le_of_opow_le hfix.le
        exact not_lt.2 hge ((Ordinal.pred_le_self c).trans_lt (hc_lt_wc.trans hwc_lt))
      rw [if_neg hne_fix]

/-- `veblen K γ ≤ pvW K (γ + 1) 0` for all `K, γ`. -/
private theorem veblen_le_pvW_succ (K γ : O) : veblen K γ ≤ pvW K (γ + 1) 0 := by
  have hnl : ¬ IsSuccLimit (γ + 1) := by
    rw [← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ γ
  by_cases hlK : IsSuccLimit K
  · rw [pvW_limK hlK hnl, if_neg (add_one_ne_zero'' γ), Ordinal.pred_add_one]
    exact (le_of_lt (lt_add_one _)).trans (right_le_veblen _ _)
  · by_cases hK0 : K = 0
    · rw [hK0, pvW_zero hnl, veblen_zero_apply, Ordinal.pred_add_one]
      split_ifs
      · simpa using mul_le_mul_right (by norm_num : (1 : O) ≤ 2) (ω ^ γ)
      · simp
    · rcases zero_or_succ_or_isSuccLimit K with rfl | ⟨K₀, hK₀⟩ | hl'
      · exact absurd rfl hK0
      · rw [Order.succ_eq_add_one] at hK₀
        rw [← hK₀, pvW_succK hnl, Function.iterate_one]
        unfold prev; rw [if_neg (add_one_ne_zero'' γ), Ordinal.pred_add_one]
        exact (le_of_lt (lt_add_one _)).trans (right_le_veblen _ _)
      · exact absurd hl' hlK

/-- `prev K (γ + 1) + 1 ≤ pvW K (γ + 1) 0` when `K > 0`. -/
private theorem prev_add_one_le_pvW_succ {K : O} (hK : 0 < K) (γ : O) :
    veblen K γ + 1 ≤ pvW K (γ + 1) 0 := by
  have hnl : ¬ IsSuccLimit (γ + 1) := by
    rw [← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ γ
  by_cases hlK : IsSuccLimit K
  · rw [pvW_limK hlK hnl, if_neg (add_one_ne_zero'' γ), Ordinal.pred_add_one]
    exact right_le_veblen _ _
  · rcases zero_or_succ_or_isSuccLimit K with rfl | ⟨K₀, hK₀⟩ | hl'
    · exact absurd hK (lt_irrefl _)
    · rw [Order.succ_eq_add_one] at hK₀
      rw [← hK₀, pvW_succK hnl, Function.iterate_one]
      unfold prev; rw [if_neg (add_one_ne_zero'' γ), Ordinal.pred_add_one]
      exact right_le_veblen _ _
    · exact absurd hl' hlK

/-- If `ω ^ p = p` and `ζ < p < ζ + ω ^ c`, then `p < ω ^ c`. -/
private theorem lt_opow_of_add_gt_of_opow_eq {p ζ c : O} (hp : ω ^ p = p)
    (hζ : ζ < p) (hgt : p < ζ + ω ^ c) : p < ω ^ c := by
  by_contra hle
  have hle' : ω ^ c ≤ p := not_lt.1 hle
  rcases hle'.lt_or_eq with hlt | heq
  · have := isPrincipal_add_omega0_opow p (hp.symm ▸ hζ) (hp.symm ▸ hlt)
    rw [hp] at this
    exact not_lt.2 this.le hgt
  · have hadd : ζ + p = p := by
      apply le_antisymm
      · apply le_of_forall_lt; intro x hx
        by_cases hζx : x < ζ
        · exact hζx.trans hζ
        · have hsub : ζ + (x - ζ) = x := Ordinal.add_sub_cancel_of_le (not_lt.1 hζx)
          have hlt : x - ζ < p := (add_lt_add_iff_left ζ).1 (hsub.symm ▸ hx)
          rw [← hsub, ← hp]
          exact isPrincipal_add_omega0_opow p (hp.symm ▸ hζ) (hp.symm ▸ hlt)
      · exact le_add_self
    rw [heq, hadd] at hgt
    exact lt_irrefl _ hgt

/-- No fixed point of `veblen K` lies strictly between `veblen K γ` and `veblen K (γ + 1)`. -/
private theorem not_fix_between {K K' β' γ : O} (hKK' : K < K')
    (h1 : veblen K γ < veblen K' β') (h2 : veblen K' β' < veblen K (γ + 1)) : False := by
  have hfix : veblen K (veblen K' β') = veblen K' β' := veblen_veblen_of_lt hKK' β'
  have hgt : γ < veblen K' β' := veblen_lt_veblen_iff_right.1 (h1.trans_eq hfix.symm)
  have hlt : veblen K' β' < γ + 1 := veblen_lt_veblen_iff_right.1 (hfix.trans_lt h2)
  exact not_le.2 hlt (Order.add_one_le_of_lt hgt)

/-- No fixed point of `veblen K` lies strictly below `veblen K 0` when `K < K'`. -/
private theorem not_fix_lt_zero {K K' β' : O} (hKK' : K < K')
    (h : veblen K' β' < veblen K 0) : False := by
  have hge : veblen K 0 ≤ veblen K' β' :=
    (veblen_le_left' hKK'.le 0).trans (veblen_le_veblen_iff_right.2 zero_le)
  exact not_lt.2 hge h

/-- If `p = veblen K γ` (`0 < K`) and `μ < Γ₀` is a limit ordinal with `p < μ < veblen K (γ + 1)`,
then `p + 1 ≤ fsW μ 0`. -/
private theorem prev_add_one_le_fsW {K γ : O} (hK : 0 < K) :
    ∀ μ < Γ₀, IsSuccLimit μ → veblen K γ < μ → μ < veblen K (γ + 1) →
      veblen K γ + 1 ≤ fsW μ 0 := by
  set p := veblen K γ
  have hp_opow : ω ^ p = p := by
    rw [← veblen_zero_apply]; exact veblen_veblen_of_lt hK γ
  intro μ
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
    intro hμΓ hμl hpμ hμ_lt
    obtain ⟨ζ, c, hcan⟩ := exists_canon μ hμl.ne_bot
    have hc0 : c ≠ 0 := canon_ne_zero_of_limit hcan hμl
    rw [fsW_canon hcan hc0 hμΓ 0]
    by_cases hζp : p ≤ ζ
    · have hpos : 0 < prinW c 0 := by
        have hwc_lt : ω ^ c < Γ₀ := (canon_le hcan).trans_lt hμΓ
        have hcan0 : Canon (ω ^ c) 0 c := ⟨by rw [zero_add], dvd_zero _⟩
        have h0 := (lt_strictMono_posW (ω ^ c) hwc_lt (isSuccLimit_opow hc0)).1
        rwa [fsW_canon hcan0 hc0 hwc_lt 0, zero_add] at h0
      exact (add_le_add_left hζp 1).trans (add_le_add_right (Order.one_le_iff_pos.2 hpos) ζ)
    · have hζ_lt : ζ < p := not_le.1 hζp
      have hp_wc : p < ω ^ c := lt_opow_of_add_gt_of_opow_eq hp_opow hζ_lt (hcan.1 ▸ hpμ)
      have hwc_lt : ω ^ c < veblen K (γ + 1) := (canon_le hcan).trans_lt hμ_lt
      set K' := invVeblen₁ c
      set β' := invVeblen₂ c
      have heq : veblen K' β' = ω ^ c := (nf c).1
      have hβ'_lt : β' < ω ^ c := (nf c).2
      rw [heq.symm] at hp_wc hwc_lt
      have hK'_lt_K : K' < K := by
        rcases lt_trichotomy K' K with hlt | rfl | hgt
        · exact hlt
        · have h1 : γ < β' := veblen_lt_veblen_iff_right.1 hp_wc
          have h2 : β' < γ + 1 := veblen_lt_veblen_iff_right.1 hwc_lt
          exact absurd h2 (not_lt.2 (Order.add_one_le_of_lt h1))
        · exact False.elim (not_fix_between hgt hp_wc hwc_lt)
      have hp_fix : veblen K' p = p := veblen_veblen_of_lt hK'_lt_K γ
      have hp_β' : p < β' := veblen_lt_veblen_iff_right.1 (hp_fix.trans_lt hp_wc)
      suffices hs : p + 1 ≤ pvW K' β' 0 by exact hs.trans le_add_self
      by_cases hlβ' : IsSuccLimit β'
      · rw [pvW_limit hlβ']
        have hβ'_lt_μ : β' < μ := hβ'_lt.trans_le (canon_le hcan)
        have hβ'_lt_v : β' < veblen K (γ + 1) := hβ'_lt_μ.trans hμ_lt
        exact (ih β' hβ'_lt_μ (hβ'_lt_μ.trans hμΓ) hlβ' hp_β' hβ'_lt_v).trans (right_le_veblen K' _)
      · rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨δ, hδ⟩ | hl'
        · exact absurd (h0 ▸ hp_β') (not_lt.2 zero_le)
        · rw [Order.succ_eq_add_one] at hδ
          have hp_le_δ : p ≤ δ := Order.lt_add_one_iff.1 (hδ.symm ▸ hp_β')
          by_cases hK'0 : K' = 0
          · rw [hK'0, ← hδ, pvW_zero (by rw [hδ]; exact hlβ'), Ordinal.pred_add_one]
            rcases hp_le_δ.eq_or_lt with rfl | hlt
            · rw [if_pos hp_opow, hp_opow]
              have h2 : (2 : O) = 1 + 1 := by norm_num
              rw [show ((0 : ℕ) : O) + 2 = 2 by norm_num, h2, mul_add, mul_one]
              exact add_le_add_right (Order.one_le_iff_pos.2 (zero_lt_veblen K γ)) p
            · have hpow_gt : p < ω ^ δ := by
                rw [← hp_opow]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hlt
              have hpow_le : ω ^ δ ≤ ω ^ δ * (if ω ^ δ = δ then ((0 : ℕ) : O) + 2 else ((0 : ℕ) : O) + 1) := by
                split_ifs
                · simpa using mul_le_mul_right (by norm_num : (1 : O) ≤ 2) (ω ^ δ)
                · simp
              exact (Order.add_one_le_of_lt hpow_gt).trans hpow_le
          · have hK'pos : 0 < K' := pos_iff_ne_zero.2 hK'0
            rw [← hδ]
            have h1 : p + 1 ≤ veblen K' δ + 1 :=
              add_le_add_left (hp_fix ▸ veblen_le_veblen_iff_right.2 hp_le_δ) 1
            exact h1.trans (prev_add_one_le_pvW_succ hK'pos δ)
        · exact absurd hl' hlβ'

/-- If `Q = veblen K' β'` with `K < K'` and `β₀ < Γ₀` is a limit ordinal with `β₀ < veblen K β₀`
and `Q < β₀`, then `Q < fsW β₀ 0` (so `fsW β₀ n < Q < β₀` is impossible). -/
private theorem lt_fsW_zero_of_fix {K K' β' : O} (hKK' : K < K') :
    ∀ μ < Γ₀, IsSuccLimit μ → μ < veblen K μ → veblen K' β' < μ →
      veblen K' β' < fsW μ 0 := by
  set Q := veblen K' β'
  have hQ_opow : ω ^ Q = Q := by
    rw [← veblen_zero_apply]
    exact veblen_veblen_of_lt (lt_of_le_of_lt zero_le hKK') β'
  intro μ
  induction μ using WellFoundedLT.induction with
  | ind μ ih =>
    intro hμΓ hμl hμ_nf hQμ
    obtain ⟨ζ, c, hcan⟩ := exists_canon μ hμl.ne_bot
    have hc0 : c ≠ 0 := canon_ne_zero_of_limit hcan hμl
    rw [fsW_canon hcan hc0 hμΓ 0]
    by_cases hζQ : Q ≤ ζ
    · have hpos : 0 < prinW c 0 := by
        have hwc_lt : ω ^ c < Γ₀ := (canon_le hcan).trans_lt hμΓ
        have hcan0 : Canon (ω ^ c) 0 c := ⟨by rw [zero_add], dvd_zero _⟩
        have h0 := (lt_strictMono_posW (ω ^ c) hwc_lt (isSuccLimit_opow hc0)).1
        rwa [fsW_canon hcan0 hc0 hwc_lt 0, zero_add] at h0
      exact lt_of_le_of_lt hζQ (lt_add_of_pos_right ζ hpos)
    · have hζ_lt : ζ < Q := not_le.1 hζQ
      have hQ_wc : Q < ω ^ c := lt_opow_of_add_gt_of_opow_eq hQ_opow hζ_lt (hcan.1 ▸ hQμ)
      have hζ0 : ζ = 0 := by
        obtain ⟨q, hq⟩ := hcan.2
        rcases eq_or_lt_of_le (zero_le : 0 ≤ q) with rfl | hqpos
        · rw [hq, mul_zero]
        · have hge : ω ^ c ≤ ζ := by
            rw [hq]; simpa using mul_le_mul_right (Order.one_le_iff_pos.2 hqpos) (ω ^ c)
          exact absurd (hζ_lt.trans hQ_wc) (not_lt.2 hge)
      have hμ_eq : μ = ω ^ c := by rw [hcan.1, hζ0, zero_add]
      set K₁ := invVeblen₁ c
      set β₁ := invVeblen₂ c
      have heq : veblen K₁ β₁ = ω ^ c := (nf c).1
      have hβ₁_lt : β₁ < ω ^ c := (nf c).2
      have hK₁_le_K : K₁ ≤ K := by
        by_contra hgt
        have hfix : veblen K μ = μ := by
          rw [hμ_eq, ← heq]; exact veblen_veblen_of_lt (not_le.1 hgt) β₁
        exact lt_irrefl _ (hfix ▸ hμ_nf)
      have hQ_fix : veblen K₁ Q = Q := veblen_veblen_of_lt (hK₁_le_K.trans_lt hKK') β'
      have hQ_β₁ : Q < β₁ := veblen_lt_veblen_iff_right.1 (hQ_fix.trans_lt (heq.symm ▸ hQ_wc))
      suffices hs : Q < pvW K₁ β₁ 0 by exact lt_of_lt_of_le hs le_add_self
      by_cases hlβ₁ : IsSuccLimit β₁
      · rw [pvW_limit hlβ₁]
        have hβ₁_lt_μ : β₁ < μ := hμ_eq.symm ▸ hβ₁_lt
        have hβ₁_nf : β₁ < veblen K β₁ := by
          by_contra hge
          have hfix : veblen K β₁ = β₁ := le_antisymm (not_lt.1 hge) (right_le_veblen K β₁)
          have hfix1 : veblen K₁ β₁ = β₁ := by
            rcases hK₁_le_K.lt_or_eq with hlt | rfl
            · rw [← hfix, veblen_veblen_of_lt hlt β₁, hfix]
            · exact hfix
          have hlt' : β₁ < veblen K₁ β₁ := heq.symm ▸ hβ₁_lt
          rw [hfix1] at hlt'
          exact lt_irrefl _ hlt'
        exact (ih β₁ hβ₁_lt_μ (hβ₁_lt_μ.trans hμΓ) hlβ₁ hβ₁_nf hQ_β₁).trans_le (right_le_veblen K₁ _)
      · rcases zero_or_succ_or_isSuccLimit β₁ with h0 | ⟨δ, hδ⟩ | hl'
        · exact absurd (h0 ▸ hQ_β₁) (not_lt.2 zero_le)
        · rw [Order.succ_eq_add_one] at hδ
          have hQ_le_δ : Q ≤ δ := Order.lt_add_one_iff.1 (hδ.symm ▸ hQ_β₁)
          by_cases hK₁0 : K₁ = 0
          · rw [hK₁0, ← hδ, pvW_zero (by rw [hδ]; exact hlβ₁), Ordinal.pred_add_one]
            rcases hQ_le_δ.eq_or_lt with rfl | hlt
            · rw [if_pos hQ_opow, hQ_opow]
              have h2 : (2 : O) = 1 + 1 := by norm_num
              rw [show ((0 : ℕ) : O) + 2 = 2 by norm_num, h2, mul_add, mul_one]
              exact lt_add_of_pos_right Q (zero_lt_veblen K' β')
            · have hpow_gt : Q < ω ^ δ := by
                rw [← hQ_opow]; exact (opow_lt_opow_iff_right one_lt_omega0).2 hlt
              have hpow_le : ω ^ δ ≤ ω ^ δ * (if ω ^ δ = δ then ((0 : ℕ) : O) + 2 else ((0 : ℕ) : O) + 1) := by
                split_ifs
                · simpa using mul_le_mul_right (by norm_num : (1 : O) ≤ 2) (ω ^ δ)
                · simp
              exact hpow_gt.trans_le hpow_le
          · have hK₁pos : 0 < K₁ := pos_iff_ne_zero.2 hK₁0
            rw [← hδ]
            have h1 : Q < veblen K₁ δ + 1 :=
              (hQ_fix ▸ veblen_le_veblen_iff_right.2 hQ_le_δ).trans_lt (lt_add_one _)
            exact h1.trans_le (prev_add_one_le_pvW_succ hK₁pos δ)
        · exact absurd hl' hlβ₁

/-- Core strong-Bachmann step for principal ordinals `ω ^ c < Γ₀`. -/
private theorem bach_coreW {c : O} (hc0 : c ≠ 0) (hcΓ : ω ^ c < Γ₀)
    (ihβ : ∀ {n μ}, IsSuccLimit (invVeblen₂ c) → fsW (invVeblen₂ c) n < μ → μ < invVeblen₂ c →
      IsSuccLimit μ → fsW (invVeblen₂ c) n ≤ fsW μ 0)
    (ihK : ∀ {n μ}, IsSuccLimit (invVeblen₁ c) → fsW (invVeblen₁ c) n < μ → μ < invVeblen₁ c →
      IsSuccLimit μ → fsW (invVeblen₁ c) n ≤ fsW μ 0) :
    ∀ n μ, prinW c n < μ → μ < ω ^ c → IsSuccLimit μ → prinW c n ≤ fsW μ 0 := by
  set K := invVeblen₁ c
  set β₀ := invVeblen₂ c
  have hKβ_eq : veblen K β₀ = ω ^ c := (nf c).1
  have hβ₀_lt : β₀ < ω ^ c := (nf c).2
  intro n
  -- Inner strong induction on `n` (needed only for the `K = K₀ + 1` branch)
  induction n using Nat.strong_induction_on with
  | h n ihn =>
    intro μ
    induction μ using WellFoundedLT.induction with
    | ind μ ihμ =>
      intro h1 h2 hμl
      obtain ⟨ζ, c', hcan'⟩ := exists_canon μ hμl.ne_bot
      have hc'0 : c' ≠ 0 := canon_ne_zero_of_limit hcan' hμl
      have hμΓ : μ < Γ₀ := h2.trans hcΓ
      rw [fsW_canon hcan' hc'0 hμΓ 0]
      by_cases hζ : prinW c n ≤ ζ
      · exact hζ.trans le_self_add
      have hζ_lt : ζ < prinW c n := not_le.1 hζ
      -- Helper: if `prinW c n = veblen a b`, then `prinW c n < ω ^ c'`.
      have h_opow_gt : ∀ a b, prinW c n = veblen a b → prinW c n < ω ^ c' := by
        intro a b hab
        obtain ⟨e, he⟩ := veblen_eq_opow a b
        have hle : ω ^ c' ≤ ω ^ e → False := by
          intro hle
          have h1' : ζ < ω ^ e := by rwa [← he, ← hab]
          have h2' : ω ^ e < ζ + ω ^ c' := by rw [← he, ← hab, ← hcan'.1]; exact h1
          rcases hle.lt_or_eq with hlt | heq
          · exact not_lt.2 (isPrincipal_add_omega0_opow e h1' hlt).le h2'
          · obtain ⟨q, hq⟩ := hcan'.2
            rcases eq_or_lt_of_le (zero_le : 0 ≤ q) with rfl | hqpos
            · rw [hq, mul_zero, zero_add, heq] at h2'; exact lt_irrefl _ h2'
            · have hge : ω ^ c' ≤ ζ := by
                rw [hq]; simpa using mul_le_mul_right (Order.one_le_iff_pos.2 hqpos) (ω ^ c')
              exact not_lt.2 hge (heq ▸ h1')
        rw [hab, he]; exact not_le.1 hle
      set K' := invVeblen₁ c'
      set β' := invVeblen₂ c'
      have hQ_eq : veblen K' β' = ω ^ c' := (nf c').1
      have hβ'_lt : β' < ω ^ c' := (nf c').2
      have hQ_lt : veblen K' β' < veblen K β₀ := by
        rw [hQ_eq, hKβ_eq]; exact (canon_le hcan').trans_lt h2
      have hβ'_lt_μ : β' < μ := hβ'_lt.trans_le (canon_le hcan')
      have h_descend : ∀ a b, prinW c n = veblen a b → K' < a → prinW c n < veblen K' β' →
          prinW c n ≤ pvW K' β' 0 := by
        intro a b hab hK'a hltQ
        have hfix : veblen K' (prinW c n) = prinW c n := by
          rw [hab]; exact veblen_veblen_of_lt hK'a b
        have hlt_β' : prinW c n < β' := veblen_lt_veblen_iff_right.1 (hfix.trans_lt hltQ)
        by_cases hlβ' : IsSuccLimit β'
        · rw [pvW_limit hlβ']
          exact (ihμ β' hβ'_lt_μ hlt_β' (hβ'_lt_μ.trans h2) hlβ').trans (right_le_veblen K' _)
        · rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨δ, hδ⟩ | hl'
          · exact absurd (h0 ▸ hlt_β') (not_lt.2 zero_le)
          · rw [Order.succ_eq_add_one] at hδ
            have hle_δ : prinW c n ≤ δ := Order.lt_add_one_iff.1 (hδ.symm ▸ hlt_β')
            rw [← hδ]
            exact (hfix ▸ veblen_le_veblen_iff_right.2 hle_δ).trans (veblen_le_pvW_succ K' δ)
          · exact absurd hl' hlβ'
      by_cases hlβ₀ : IsSuccLimit β₀
      · have hL : prinW c n = veblen K (fsW β₀ n) := by unfold prinW; rw [pvW_limit hlβ₀]
        have hltQ : prinW c n < veblen K' β' := hQ_eq.symm ▸ h_opow_gt K (fsW β₀ n) hL
        suffices hs : prinW c n ≤ pvW K' β' 0 by exact hs.trans le_add_self
        rcases lt_trichotomy K' K with hltK | heqK | hgtK
        · exact h_descend K (fsW β₀ n) hL hltK hltQ
        · rw [hL, heqK] at hltQ ⊢
          rw [heqK] at hQ_lt
          have h1' : fsW β₀ n < β' := veblen_lt_veblen_iff_right.1 hltQ
          have h2' : β' < β₀ := veblen_lt_veblen_iff_right.1 hQ_lt
          by_cases hlβ' : IsSuccLimit β'
          · rw [pvW_limit hlβ']
            exact veblen_le_veblen_iff_right.2 (ihβ hlβ₀ h1' h2' hlβ')
          · rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨δ, hδ⟩ | hl'
            · exact absurd (h0 ▸ h1') (not_lt.2 zero_le)
            · rw [Order.succ_eq_add_one] at hδ
              rw [← hδ]
              exact (veblen_le_veblen_iff_right.2 (Order.lt_add_one_iff.1 (hδ.symm ▸ h1'))).trans
                (veblen_le_pvW_succ K δ)
            · exact absurd hl' hlβ'
        · exfalso
          have hfix : veblen K (veblen K' β') = veblen K' β' := veblen_veblen_of_lt hgtK β'
          have hQ_lt_β₀ : veblen K' β' < β₀ := veblen_lt_veblen_iff_right.1 (hfix.trans_lt hQ_lt)
          have hfs_lt_Q : fsW β₀ n < veblen K' β' :=
            veblen_lt_veblen_iff_right.1 ((hL ▸ hltQ).trans_eq hfix.symm)
          have hβ₀Γ : β₀ < Γ₀ := hβ₀_lt.trans hcΓ
          have hβ₀_nf : β₀ < veblen K β₀ := hKβ_eq.symm ▸ hβ₀_lt
          have hQ_lt_fs0 := lt_fsW_zero_of_fix hgtK β₀ hβ₀Γ hlβ₀ hβ₀_nf hQ_lt_β₀
          have hfs0_le : fsW β₀ 0 ≤ fsW β₀ n :=
            (lt_strictMono_posW β₀ hβ₀Γ hlβ₀).2.1.monotone (Nat.zero_le n)
          exact lt_irrefl _ (hQ_lt_fs0.trans_le (hfs0_le.trans hfs_lt_Q.le))
      · by_cases hlK : IsSuccLimit K
        · set arg := if β₀ = 0 then 0 else veblen K (Ordinal.pred β₀) + 1
          have hL : prinW c n = veblen (fsW K n) arg := by unfold prinW; rw [pvW_limK hlK hlβ₀]
          have hltQ : prinW c n < veblen K' β' := hQ_eq.symm ▸ h_opow_gt (fsW K n) arg hL
          suffices hs : prinW c n ≤ pvW K' β' 0 by exact hs.trans le_add_self
          have harg_le_L : arg ≤ prinW c n := hL ▸ right_le_veblen (fsW K n) arg
          have hK'_lt_K : K' < K := by
            rcases lt_trichotomy K' K with hlt | heqK | hgt
            · exact hlt
            · rw [heqK] at hQ_lt hltQ
              have hβ'_lt_β₀ : β' < β₀ := veblen_lt_veblen_iff_right.1 hQ_lt
              rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | hl'
              · rw [h0] at hβ'_lt_β₀; exact absurd hβ'_lt_β₀ (not_lt.2 zero_le)
              · rw [Order.succ_eq_add_one] at hγ
                have hQ_le : veblen K β' ≤ veblen K γ :=
                  veblen_le_veblen_iff_right.2 (Order.lt_add_one_iff.1 (hγ.symm ▸ hβ'_lt_β₀))
                have harg_gt : veblen K γ < arg := by
                  dsimp [arg]; rw [if_neg (hγ.symm ▸ add_one_ne_zero'' γ), ← hγ, Ordinal.pred_add_one]
                  exact lt_add_one _
                exact absurd ((harg_gt.trans_le harg_le_L).trans hltQ) (not_lt.2 hQ_le)
              · exact absurd hl' hlβ₀
            · rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | hl'
              · exact False.elim (not_fix_lt_zero hgt (h0 ▸ hQ_lt))
              · rw [Order.succ_eq_add_one] at hγ
                have harg_gt : veblen K γ < arg := by
                  dsimp [arg]; rw [if_neg (hγ.symm ▸ add_one_ne_zero'' γ), ← hγ, Ordinal.pred_add_one]
                  exact lt_add_one _
                exact False.elim (not_fix_between hgt ((harg_gt.trans_le harg_le_L).trans hltQ) (hγ.symm ▸ hQ_lt))
              · exact absurd hl' hlβ₀
          rcases lt_trichotomy K' (fsW K n) with hlt | heqK | hgt
          · exact h_descend (fsW K n) arg hL hlt hltQ
          · rw [hL, ← heqK] at hltQ ⊢
            have harg_lt_β' : arg < β' := veblen_lt_veblen_iff_right.1 hltQ
            by_cases hlβ' : IsSuccLimit β'
            · rw [pvW_limit hlβ']
              apply veblen_le_veblen_iff_right.2
              rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | hl'
              · dsimp [arg]; rw [if_pos h0]; exact zero_le
              · rw [Order.succ_eq_add_one] at hγ
                have harg_eq : arg = veblen K γ + 1 := by
                  dsimp [arg]; rw [if_neg (hγ.symm ▸ add_one_ne_zero'' γ), ← hγ, Ordinal.pred_add_one]
                rw [harg_eq] at harg_lt_β' ⊢
                exact prev_add_one_le_fsW (pos_iff_ne_zero.2 hlK.ne_bot) β'
                  (hβ'_lt_μ.trans hμΓ) hlβ' ((lt_add_one _).trans harg_lt_β')
                  (hγ.symm ▸ (hβ'_lt_μ.trans h2 |>.trans_eq hKβ_eq.symm))
              · exact absurd hl' hlβ₀
            · rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨δ, hδ⟩ | hl'
              · exact absurd (h0 ▸ harg_lt_β') (not_lt.2 zero_le)
              · rw [Order.succ_eq_add_one] at hδ
                rw [← hδ]
                exact (veblen_le_veblen_iff_right.2 (Order.lt_add_one_iff.1 (hδ.symm ▸ harg_lt_β'))).trans
                  (veblen_le_pvW_succ K' δ)
              · exact absurd hl' hlβ'
          · have harg_le_β' : ∀ h0 : β' = 0, arg = 0 := by
              intro h0
              rcases zero_or_succ_or_isSuccLimit β₀ with hβ0 | ⟨γ, hγ⟩ | hl'
              · dsimp [arg]; rw [if_pos hβ0]
              · exfalso
                rw [Order.succ_eq_add_one] at hγ
                have harg_gt : veblen K γ < veblen K' 0 := by
                  have : veblen K γ < arg := by
                    dsimp [arg]; rw [if_neg (hγ.symm ▸ add_one_ne_zero'' γ), ← hγ, Ordinal.pred_add_one]
                    exact lt_add_one _
                  exact (this.trans_le harg_le_L).trans (h0 ▸ hltQ)
                have hfix : veblen K' (veblen K γ) = veblen K γ := veblen_veblen_of_lt hK'_lt_K γ
                have hgt0 : veblen K γ < 0 := veblen_lt_veblen_iff_right.1 (hfix.trans_lt harg_gt)
                exact not_lt.2 zero_le hgt0
              · exact absurd hl' hlβ₀
            have harg_le_prev' : ∀ δ, δ + 1 = β' → arg ≤ veblen K' δ + 1 := by
              intro δ hδ
              rcases zero_or_succ_or_isSuccLimit β₀ with hβ0 | ⟨γ, hγ⟩ | hl'
              · dsimp [arg]; rw [if_pos hβ0]; exact zero_le
              · rw [Order.succ_eq_add_one] at hγ
                have harg_eq : arg = veblen K γ + 1 := by
                  dsimp [arg]; rw [if_neg (hγ.symm ▸ add_one_ne_zero'' γ), ← hγ, Ordinal.pred_add_one]
                have hp_lt_Q : veblen K γ < veblen K' (δ + 1) :=
                  ((lt_add_one _).trans_eq harg_eq.symm |>.trans_le harg_le_L).trans (hδ.symm ▸ hltQ)
                have hfix : veblen K' (veblen K γ) = veblen K γ := veblen_veblen_of_lt hK'_lt_K γ
                have hp_le_δ : veblen K γ ≤ δ :=
                  Order.lt_add_one_iff.1 (veblen_lt_veblen_iff_right.1 (hfix.trans_lt hp_lt_Q))
                rw [harg_eq]
                exact add_le_add_left (hfix ▸ veblen_le_veblen_iff_right.2 hp_le_δ) 1
              · exact absurd hl' hlβ₀
            rw [hL]
            by_cases hlβ' : IsSuccLimit β'
            · rw [pvW_limit hlβ']
              have harg_le_fs : arg ≤ fsW β' 0 := by
                rcases zero_or_succ_or_isSuccLimit β₀ with hβ0 | ⟨γ, hγ⟩ | hl'
                · dsimp [arg]; rw [if_pos hβ0]; exact zero_le
                · rw [Order.succ_eq_add_one] at hγ
                  have harg_eq : arg = veblen K γ + 1 := by
                    dsimp [arg]; rw [if_neg (hγ.symm ▸ add_one_ne_zero'' γ), ← hγ, Ordinal.pred_add_one]
                  have hp_lt_Q : veblen K γ < veblen K' β' :=
                    ((lt_add_one _).trans_eq harg_eq.symm |>.trans_le harg_le_L).trans hltQ
                  have hfix : veblen K' (veblen K γ) = veblen K γ := veblen_veblen_of_lt hK'_lt_K γ
                  have hp_lt_β' : veblen K γ < β' := veblen_lt_veblen_iff_right.1 (hfix.trans_lt hp_lt_Q)
                  rw [harg_eq]
                  exact prev_add_one_le_fsW (pos_iff_ne_zero.2 hlK.ne_bot) β'
                    (hβ'_lt_μ.trans hμΓ) hlβ' hp_lt_β'
                    (hγ.symm ▸ (hβ'_lt_μ.trans h2 |>.trans_eq hKβ_eq.symm))
                · exact absurd hl' hlβ₀
              exact (veblen_le_left' hgt.le arg).trans (veblen_le_veblen_iff_right.2 harg_le_fs)
            · rcases zero_or_succ_or_isSuccLimit K' with hK'0 | ⟨K₁, hK₁⟩ | hK'l
              · rw [hK'0] at hgt; exact absurd hgt (not_lt.2 zero_le)
              · rw [Order.succ_eq_add_one] at hK₁
                have hleK : fsW K n ≤ K₁ := Order.lt_add_one_iff.1 (hK₁.symm ▸ hgt)
                rw [← hK₁, pvW_succK hlβ', Function.iterate_one]
                have harg_le : arg ≤ prev (K₁ + 1) β' + 1 := by
                  rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨δ, hδ⟩ | hl'
                  · rw [harg_le_β' h0]; exact zero_le
                  · rw [Order.succ_eq_add_one] at hδ
                    unfold prev; rw [if_neg (hδ.symm ▸ add_one_ne_zero'' δ), ← hδ, Ordinal.pred_add_one, hK₁]
                    exact harg_le_prev' δ hδ
                  · exact absurd hl' hlβ'
                exact (veblen_le_left' hleK arg).trans (veblen_le_veblen_iff_right.2 harg_le)
              · rw [pvW_limK hK'l hlβ']
                have hleK : fsW K n ≤ fsW K' 0 := ihK hlK hgt hK'_lt_K hK'l
                have harg_le : arg ≤ (if β' = 0 then 0 else veblen K' (Ordinal.pred β') + 1) := by
                  rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨δ, hδ⟩ | hl'
                  · rw [if_pos h0, harg_le_β' h0]
                  · rw [Order.succ_eq_add_one] at hδ
                    rw [if_neg (hδ.symm ▸ add_one_ne_zero'' δ), ← hδ, Ordinal.pred_add_one]
                    exact harg_le_prev' δ hδ
                  · exact absurd hl' hlβ'
                exact (veblen_le_left' hleK arg).trans (veblen_le_veblen_iff_right.2 harg_le)
        · by_cases hK0 : K = 0
          · exfalso
            have hβ₀_ne : β₀ ≠ 0 := by
              intro h0; rw [hK0, h0, veblen_zero_apply, opow_zero] at hKβ_eq
              have : (1 : O) < ω ^ c := by
                rw [← opow_zero (a := ω)]
                exact (opow_lt_opow_iff_right one_lt_omega0).2 (pos_iff_ne_zero.2 hc0)
              exact absurd hKβ_eq.symm (ne_of_gt this)
            rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | hl'
            · exact absurd h0 hβ₀_ne
            · rw [Order.succ_eq_add_one] at hγ
              have hwc_eq : ω ^ c = ω ^ (γ + 1) := by rw [← hKβ_eq, hK0, ← hγ, veblen_zero_apply]
              have hc'_le_γ : c' ≤ γ := by
                have hlt : ω ^ c' < ω ^ (γ + 1) := hwc_eq ▸ (canon_le hcan').trans_lt h2
                exact Order.lt_add_one_iff.1 ((opow_lt_opow_iff_right one_lt_omega0).1 hlt)
              have hL : prinW c n = ω ^ γ * (if ω ^ γ = γ then (n : O) + 2 else (n : O) + 1) := by
                unfold prinW
                change pvW K β₀ n = _
                rw [hK0, ← hγ, pvW_zero (by rw [hγ]; exact hlβ₀), Ordinal.pred_add_one]
              set m : ℕ := if ω ^ γ = γ then n + 2 else n + 1
              have hLm : prinW c n = ω ^ γ * (m : O) := by
                rw [hL]; dsimp [m]; split_ifs <;> push_cast <;> rfl
              have hdvd : ω ^ c' ∣ prinW c n := by
                rw [hLm]; exact dvd_mul_of_dvd_left (opow_dvd hc'_le_γ) _
              obtain ⟨q₁, hq₁⟩ := hcan'.2
              obtain ⟨q₂, hq₂⟩ := hdvd
              have hq_lt : q₁ < q₂ := by
                by_contra hge
                exact not_lt.2 (hq₁.symm ▸ hq₂.symm ▸ mul_le_mul_right (not_lt.1 hge) (ω ^ c')) hζ_lt
              have hle : ζ + ω ^ c' ≤ prinW c n := by
                rw [hq₁, hq₂, ← mul_add_one]
                exact mul_le_mul_right (Order.add_one_le_of_lt hq_lt) (ω ^ c')
              exact not_lt.2 hle (hcan'.1 ▸ h1)
            · exact absurd hl' hlβ₀
          · rcases zero_or_succ_or_isSuccLimit K with h0 | ⟨K₀, hK₀⟩ | hl'
            · exact absurd h0 hK0
            · rw [Order.succ_eq_add_one] at hK₀
              set y := (veblen K₀)^[n] (prev (K₀ + 1) β₀ + 1)
              have hL : prinW c n = veblen K₀ y := by
                unfold prinW
                change pvW K β₀ n = veblen K₀ y
                rw [← hK₀, pvW_succK hlβ₀, Function.iterate_succ_apply']
              have hltQ : prinW c n < veblen K' β' := hQ_eq.symm ▸ h_opow_gt K₀ y hL
              suffices hs : prinW c n ≤ pvW K' β' 0 by exact hs.trans le_add_self
              have hy_ge : prev (K₀ + 1) β₀ + 1 ≤ y := by
                dsimp [y]
                clear * -
                induction n with
                | zero => exact le_rfl
                | succ j ihj => rw [Function.iterate_succ_apply']; exact ihj.trans (right_le_veblen _ _)
              have hprev_lt_L : prev (K₀ + 1) β₀ < prinW c n :=
                (lt_add_one _).trans_le (hy_ge.trans (hL ▸ right_le_veblen K₀ y))
              have hK'_le_K₀ : K' ≤ K₀ := by
                by_contra hgt
                have hK_le_K' : K ≤ K' := hK₀ ▸ Order.add_one_le_of_lt (not_le.1 hgt)
                rcases hK_le_K'.eq_or_lt with heqK | hKK'
                · rw [← heqK] at hQ_lt hltQ
                  have hβ'_lt_β₀ : β' < β₀ := veblen_lt_veblen_iff_right.1 hQ_lt
                  rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | hl'
                  · rw [h0] at hβ'_lt_β₀; exact absurd hβ'_lt_β₀ (not_lt.2 zero_le)
                  · rw [Order.succ_eq_add_one] at hγ
                    have hQ_le : veblen K β' ≤ prev (K₀ + 1) β₀ := by
                      unfold prev; rw [if_neg (hγ.symm ▸ add_one_ne_zero'' γ), ← hγ, Ordinal.pred_add_one, hK₀]
                      exact veblen_le_veblen_iff_right.2 (Order.lt_add_one_iff.1 (hγ.symm ▸ hβ'_lt_β₀))
                    exact not_lt.2 hQ_le (hprev_lt_L.trans hltQ)
                  · exact absurd hl' hlβ₀
                · rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | hl'
                  · exact False.elim (not_fix_lt_zero hKK' (h0 ▸ hQ_lt))
                  · rw [Order.succ_eq_add_one] at hγ
                    have hp_eq : prev (K₀ + 1) β₀ = veblen K γ := by
                      unfold prev; rw [if_neg (hγ.symm ▸ add_one_ne_zero'' γ), ← hγ, Ordinal.pred_add_one, hK₀]
                    exact False.elim (not_fix_between hKK' (hp_eq ▸ hprev_lt_L.trans hltQ) (hγ.symm ▸ hQ_lt))
                  · exact absurd hl' hlβ₀
              rcases hK'_le_K₀.lt_or_eq with hltK' | heqK'
              · exact h_descend K₀ y hL hltK' hltQ
              · rw [hL, heqK'] at hltQ ⊢
                have hy_lt_β' : y < β' := veblen_lt_veblen_iff_right.1 hltQ
                by_cases hlβ' : IsSuccLimit β'
                · rw [pvW_limit hlβ']
                  apply veblen_le_veblen_iff_right.2
                  cases n with
                  | zero =>
                    dsimp [y] at hy_lt_β' ⊢
                    rcases zero_or_succ_or_isSuccLimit β₀ with h0 | ⟨γ, hγ⟩ | hl'
                    · unfold prev; rw [if_pos h0, zero_add]
                      exact Order.one_le_iff_pos.2 (lt_strictMono_posW β' (hβ'_lt_μ.trans hμΓ) hlβ').1
                    · rw [Order.succ_eq_add_one] at hγ
                      unfold prev at hy_lt_β' ⊢
                      rw [if_neg (hγ.symm ▸ add_one_ne_zero'' γ), ← hγ, Ordinal.pred_add_one] at hy_lt_β' ⊢
                      exact prev_add_one_le_fsW (pos_iff_ne_zero.2 (add_one_ne_zero'' K₀)) β'
                        (hβ'_lt_μ.trans hμΓ) hlβ' ((lt_add_one _).trans hy_lt_β')
                        (hK₀ ▸ hγ.symm ▸ (hβ'_lt_μ.trans h2 |>.trans_eq hKβ_eq.symm))
                    · exact absurd hl' hlβ₀
                  | succ m =>
                    have hy_eq : y = prinW c m := by
                      dsimp [y]; unfold prinW
                      change (veblen K₀)^[m + 1] (prev (K₀ + 1) β₀ + 1) = pvW K β₀ m
                      rw [← hK₀, pvW_succK hlβ₀]
                    rw [hy_eq] at hy_lt_β' ⊢
                    exact ihn m (Nat.lt_succ_self m) β' hy_lt_β' (hβ'_lt_μ.trans h2) hlβ'
                · rcases zero_or_succ_or_isSuccLimit β' with h0 | ⟨δ, hδ⟩ | hl'
                  · exact absurd (h0 ▸ hy_lt_β') (not_lt.2 zero_le)
                  · rw [Order.succ_eq_add_one] at hδ
                    rw [← hδ]
                    exact (veblen_le_veblen_iff_right.2 (Order.lt_add_one_iff.1 (hδ.symm ▸ hy_lt_β'))).trans
                      (veblen_le_pvW_succ K₀ δ)
                  · exact absurd hl' hlβ'
            · exact absurd hl' hlK

/-- **Strong Bachmann property at `n = 0` for `fsW` on all of `Γ₀`**. -/
theorem bachmannW : ∀ α < Γ₀, IsSuccLimit α → ∀ n β,
    fsW α n < β → β < α → IsSuccLimit β → fsW α n ≤ fsW β 0 := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα hl n β h1 h2 hβ
    obtain ⟨ζ, c, hcan⟩ := exists_canon α hl.ne_bot
    have hc0 := canon_ne_zero_of_limit hcan hl
    have hcα : ω ^ c ≤ α := canon_le hcan
    have hcΓ : ω ^ c < Γ₀ := lt_of_le_of_lt hcα hα
    rw [fsW_canon hcan hc0 hα n] at h1 ⊢
    have hζβ : ζ ≤ β := le_self_add.trans h1.le
    set β' := β - ζ
    have eβ : ζ + β' = β := Ordinal.add_sub_cancel_of_le hζβ
    have hγβ : prinW c n < β' := by rw [← eβ] at h1; exact (add_lt_add_iff_left ζ).1 h1
    have hβc : β' < ω ^ c := by
      rw [← eβ, hcan.1] at h2; exact (add_lt_add_iff_left ζ).1 h2
    have hβl : IsSuccLimit β' :=
      isSuccLimit_sub hβ hζβ (fun h => by rw [h] at h1; exact absurd h1 (not_lt.2 le_self_add))
    obtain ⟨ζ'', c'', hcan''⟩ := exists_canon β' hβl.ne_bot
    have hc''0 := canon_ne_zero_of_limit hcan'' hβl
    have hcanβ := canon_add hcan hβc hcan''
    rw [eβ] at hcanβ
    rw [fsW_canon hcanβ hc''0 (h2.trans hα) 0, add_assoc, ← fsW_canon hcan'' hc''0 (hβc.trans hcΓ) 0]
    have hβ₀α : invVeblen₂ c < α := lt_of_lt_of_le (invVeblen₂_lt c) hcα
    have hKα : invVeblen₁ c < α := lt_of_lt_of_le (invVeblen₁_lt_of_lt_gamma0 hcΓ) hcα
    exact add_le_add_right (bach_coreW hc0 hcΓ
      (fun {m μ'} h => ih _ hβ₀α (hβ₀α.trans hα) h m μ')
      (fun {m μ'} h => ih _ hKα (hKα.trans hα) h m μ')
      n β' hγβ hβc hβl) ζ

/-! ### Additive Normal Form Law & Wilken (2026) Axiom 2 Non-NF Counterexample -/

/-- The additive law `(ξ + η)[n] = ξ + η[n]` holds for `fsW` whenever `ξ + η` is in additive
normal form (i.e., `ω ^ (ex η) ∣ ξ`). -/
theorem fsW_add_of_nf {ξ η : O} (hη0 : η ≠ 0) (hηΓ : ξ + η < Γ₀)
    (hdvd : ω ^ ex η ∣ ξ) (n : ℕ) :
    fsW (ξ + η) n = ξ + fsW η n := by
  have hcanη : Canon η (pre η) (ex η) := canon_pre_ex hη0
  have hcan : Canon (ξ + η) (ξ + pre η) (ex η) := by
    refine ⟨by rw [add_assoc, ← hcanη.1], ?_⟩
    obtain ⟨q1, hq1⟩ := hdvd
    obtain ⟨q2, hq2⟩ := hcanη.2
    exact ⟨q1 + q2, by rw [mul_add, ← hq1, ← hq2]⟩
  by_cases hc : ex η = 0
  · have hη1 : η = pre η + 1 := by
      have := hcanη.1; rwa [hc, opow_zero] at this
    rw [hη1, ← add_assoc, fsW_succ, fsW_succ]
  · rw [fsW_canon hcan hc hηΓ n, fsW_canon hcanη hc (le_add_self.trans_lt hηΓ) n, add_assoc]

private theorem eps0_lt_gamma0 : (veblen 1 0 : O) < Γ₀ :=
  veblen_lt_gamma_zero one_lt_gamma0 zero_lt_gamma0

private theorem omega0_lt_eps0 : (ω : O) < veblen 1 0 := by
  have hlim := isSuccLimit_veblen (K := (1 : O)) (a := 0) (Or.inl one_ne_zero)
  have h1 : (1 : O) < veblen 1 0 := by simpa using hlim.add_one_lt (zero_lt_veblen 1 0)
  have hfix : (ω : O) ^ veblen 1 0 = veblen 1 0 := by
    rw [← veblen_zero_apply]; exact veblen_veblen_of_lt zero_lt_one 0
  rw [← opow_one (ω : O), ← hfix]
  exact (opow_lt_opow_iff_right one_lt_omega0).2 h1

private theorem fsW_omega0_zero : fsW ω 0 = 1 := by
  have hωΓ : ω < Γ₀ := omega0_lt_eps0.trans eps0_lt_gamma0
  have hcan : Canon ω 0 1 := ⟨by rw [zero_add, opow_one], dvd_zero _⟩
  rw [fsW_canon hcan one_ne_zero hωΓ 0, zero_add]
  have hnf : prinW 1 0 = pvW 0 1 0 :=
    prinW_of_nf (by rw [veblen_zero_apply]) (by rw [veblen_zero_apply, opow_one]; exact one_lt_omega0) 0
  have h1eq : (1 : O) = 0 + 1 := by norm_num
  rw [hnf, h1eq, pvW_zero (by rw [← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ 0),
      Ordinal.pred_add_one, opow_zero, if_neg (by norm_num)]
  norm_num

/-- **Wilken (2026) §2 Axiom 2 non-NF counterexample**:
Wilken states `(ξ + η)[n] = ξ + η[n]` for `ξ < τ, η ∈ (0, τ)` without explicitly restricting to
additive normal form. For literal ordinal addition at `ξ = 1, η = ω, n = 0`, we have
`(1 + ω)[0] = ω[0] = 1 ≠ 2 = 1 + ω[0]`. -/
theorem wilken_axiom2_nonNF_counterexample :
    fsW (1 + ω) 0 ≠ 1 + fsW ω 0 := by
  rw [Ordinal.one_add_omega0, fsW_omega0_zero]
  norm_num

/-! ### Instantiation 1: `ε₀` (Wilken 2026 §2 Example 1 + Footnote 2) -/

/-- Master sequence for `ε₀`: `τ_0 = 1`, `τ_{n+1} = ω ^ τ_n`. -/
def masterEps0 : ℕ → O
  | 0 => 1
  | n + 1 => ω ^ masterEps0 n

theorem masterEps0_lt (n : ℕ) : masterEps0 n < veblen 1 0 := by
  induction n with
  | zero =>
    have hlim := isSuccLimit_veblen (K := (1 : O)) (a := 0) (Or.inl one_ne_zero)
    simpa [masterEps0] using hlim.add_one_lt (zero_lt_veblen 1 0)
  | succ n ih =>
    rw [masterEps0]
    have hfix : ω ^ veblen 1 0 = veblen 1 0 := by
      rw [← veblen_zero_apply]; exact veblen_veblen_of_lt zero_lt_one 0
    rw [← hfix]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 ih

theorem masterEps0_strictMono : StrictMono masterEps0 := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  induction n with
  | zero => simp [masterEps0, one_lt_omega0]
  | succ n ih =>
    rw [masterEps0, masterEps0]
    exact (opow_lt_opow_iff_right one_lt_omega0).2 ih

theorem masterEps0_iSup : (⨆ n, masterEps0 n) = veblen 1 0 := by
  apply le_antisymm
  · exact ciSup_le fun n => (masterEps0_lt n).le
  · set s := ⨆ n, masterEps0 n
    have hbd : BddAbove (Set.range masterEps0) :=
      ⟨veblen 1 0, by rintro _ ⟨n, rfl⟩; exact (masterEps0_lt n).le⟩
    have hs_lim : IsSuccLimit s := by
      refine ⟨not_isMin_iff.2 ⟨0, lt_of_lt_of_le zero_lt_one (le_ciSup hbd 0)⟩, fun b hcov => ?_⟩
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hcov.lt
      exact hcov.2 hn ((masterEps0_strictMono (Nat.lt_succ_self n)).trans_le (le_ciSup hbd (n + 1)))
    have hs_opow : ω ^ s ≤ s := by
      refine (Order.isNormal_iff.1 (isNormal_opow one_lt_omega0)).2 s hs_lim s fun b hb => ?_
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hb
      exact ((opow_lt_opow_iff_right one_lt_omega0).2 hn).le.trans (le_ciSup hbd (n + 1))
    exact veblen_one_zero_le_of_opow_le hs_opow

theorem masterEps0_step (n : ℕ) : fsW (masterEps0 (n + 1)) 0 = masterEps0 n := by
  induction n with
  | zero =>
    change fsW (ω ^ (1 : O)) 0 = 1
    rw [opow_one]
    exact fsW_omega0_zero
  | succ n ih =>
    have hlt : masterEps0 (n + 2) < Γ₀ := (masterEps0_lt (n + 2)).trans eps0_lt_gamma0
    have hc0 : masterEps0 (n + 1) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one (masterEps0_strictMono.monotone (Nat.zero_le _)))
    have hcan : Canon (masterEps0 (n + 2)) 0 (masterEps0 (n + 1)) :=
      ⟨by rw [zero_add]; rfl, dvd_zero _⟩
    have hlt_pow : masterEps0 (n + 1) < ω ^ masterEps0 (n + 1) :=
      masterEps0_strictMono (Nat.lt_succ_self (n + 1))
    rw [fsW_canon hcan hc0 hlt 0, zero_add,
        prinW_of_nf (by rw [veblen_zero_apply]) (by rw [veblen_zero_apply]; exact hlt_pow) 0]
    have hlim : IsSuccLimit (masterEps0 (n + 1)) := by
      rw [masterEps0]; exact isSuccLimit_opow (ne_of_gt (lt_of_lt_of_le zero_lt_one
        (masterEps0_strictMono.monotone (Nat.zero_le _))))
    rw [pvW_limit hlim, ih, veblen_zero_apply]
    rfl

/-- **Wilken (2026) §2 Example 1 (`ε₀`)** packaged as a `WilkenGoodsteinSystem`. -/
def eps0Goodstein : WilkenGoodsteinSystem where
  τ := veblen 1 0
  fs := fsW
  master := masterEps0
  fs_zero := fsW_zero
  fs_succ {_} _ := fsW_succ _
  fs_lim_pos hα hl := (lt_strictMono_posW _ (hα.trans eps0_lt_gamma0) hl).1
  fs_lim_strictMono hα hl := (lt_strictMono_posW _ (hα.trans eps0_lt_gamma0) hl).2.1
  fs_lim_lt hα hl := (lt_strictMono_posW _ (hα.trans eps0_lt_gamma0) hl).2.2
  fs_lim_iSup hα hl := iSup_fsW (hα.trans eps0_lt_gamma0) hl
  bachmann hα hl n h1 h2 hβ := bachmannW _ (hα.trans eps0_lt_gamma0) hl n _ h1 h2 hβ
  master_lt := masterEps0_lt
  master_strictMono := masterEps0_strictMono
  master_iSup := masterEps0_iSup
  master_step := masterEps0_step

/-- **Wilken (2026) Footnote 2 (`k = 1` counterexample on `ε₀`)**:
`ω ^ 2 ∈ (ω, ω ^ ω)` and `(ω ^ ω)[0] = ω`, yet `G_1(ω ^ 2) = G_1(ω) = 1` since `(ω ^ 2)[0] = ω`. -/
theorem wilken_footnote2_k1_counterexample :
    ω < ω ^ (2 : O) ∧ ω ^ (2 : O) < ω ^ ω ∧
    eps0Goodstein.fs (ω ^ ω) 0 = ω ∧
    eps0Goodstein.fs (ω ^ (2 : O)) 0 = ω ∧
    eps0Goodstein.G 1 (ω ^ (2 : O)) = 1 ∧
    eps0Goodstein.G 1 ω = 1 := by
  have hω_lt : ω < veblen 1 0 := omega0_lt_eps0
  have hω2_lt : ω ^ (2 : O) < veblen 1 0 := by
    have hlt : ω ^ (2 : O) < ω ^ ω := (opow_lt_opow_iff_right one_lt_omega0).2 (by exact_mod_cast Ordinal.natCast_lt_omega0 2)
    exact hlt.trans (by simpa [masterEps0] using masterEps0_lt 2)
  have hfs_ωω : eps0Goodstein.fs (ω ^ ω) 0 = ω := by
    simpa [eps0Goodstein, masterEps0] using masterEps0_step 1
  have hfs_ω2 : eps0Goodstein.fs (ω ^ (2 : O)) 0 = ω := by
    change fsW (ω ^ (2 : O)) 0 = ω
    have hcan : Canon (ω ^ (2 : O)) 0 2 := ⟨by rw [zero_add], dvd_zero _⟩
    rw [fsW_canon hcan (by norm_num) (hω2_lt.trans eps0_lt_gamma0) 0, zero_add]
    have h2lt : (2 : O) < ω ^ (2 : O) :=
      (by exact_mod_cast Ordinal.natCast_lt_omega0 2 : (2 : O) < ω).trans
        (by conv_lhs => rw [← opow_one ω]
            exact (opow_lt_opow_iff_right one_lt_omega0).2 (by norm_num : (1 : O) < 2))
    rw [prinW_of_nf (by rw [veblen_zero_apply]) (by rw [veblen_zero_apply]; exact h2lt) 0]
    have h2eq : (2 : O) = 1 + 1 := by norm_num
    rw [h2eq, pvW_zero (by rw [← Order.succ_eq_add_one]; exact Order.not_isSuccLimit_succ 1),
        Ordinal.pred_add_one, opow_one, if_neg (ne_of_gt one_lt_omega0)]
    norm_num
  have hGω : eps0Goodstein.G 1 ω = 1 := by
    rw [eps0Goodstein.G_lim 1 hω_lt isSuccLimit_omega0]
    have h0 : eps0Goodstein.fs ω 0 = 1 := by simpa [eps0Goodstein, masterEps0] using masterEps0_step 0
    rw [show 1 - 1 = 0 by omega, h0, show (1 : O) = 0 + 1 by norm_num,
        eps0Goodstein.G_succ, eps0Goodstein.G_zero]
  have hGω2 : eps0Goodstein.G 1 (ω ^ (2 : O)) = 1 := by
    rw [eps0Goodstein.G_lim 1 hω2_lt (isSuccLimit_opow (by norm_num)), show 1 - 1 = 0 by omega,
        hfs_ω2, hGω]
  refine ⟨by conv_lhs => rw [← opow_one ω]
             exact (opow_lt_opow_iff_right one_lt_omega0).2 (by norm_num : (1 : O) < 2),
    (opow_lt_opow_iff_right one_lt_omega0).2 (by exact_mod_cast Ordinal.natCast_lt_omega0 2),
    hfs_ωω, hfs_ω2, hGω2, hGω⟩

/-! ### Instantiation 2: Feferman–Schütte Ordinal `Γ₀` -/

/-- Master sequence for `Γ₀`:
`masterΓ 0 = 1`, `masterΓ 1 = ω`, `masterΓ (n + 2) = veblen (masterΓ n) 0`.
This enumerates `1, ω, ε₀, φ(ω, 0), φ(ε₀, 0), … → Γ₀` with `fsW (masterΓ (n + 1)) 0 = masterΓ n`. -/
def masterΓ : ℕ → O
  | 0 => 1
  | 1 => ω
  | n + 2 => veblen (masterΓ n) 0

theorem masterΓ_lt (n : ℕ) : masterΓ n < Γ₀ := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact one_lt_gamma0
    | 1 => exact omega0_lt_eps0.trans eps0_lt_gamma0
    | k + 2 =>
      rw [masterΓ]
      exact veblen_lt_gamma_zero (ih k (by omega)) zero_lt_gamma0

theorem masterΓ_strictMono : StrictMono masterΓ := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact one_lt_omega0
    | 1 =>
      change ω < veblen 1 0
      simpa [masterEps0] using masterEps0_lt 1
    | k + 2 =>
      change veblen (masterΓ k) 0 < veblen (masterΓ (k + 1)) 0
      exact veblen_lt_left_of_lt (ih k (by omega)) (zero_lt_veblen _ 0)

theorem masterΓ_isSuccLimit (n : ℕ) : IsSuccLimit (masterΓ (n + 1)) := by
  cases n with
  | zero => exact isSuccLimit_omega0
  | succ k =>
    rw [masterΓ]
    exact isSuccLimit_veblen (Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one
      (masterΓ_strictMono.monotone (Nat.zero_le k)))))

theorem masterΓ_step (n : ℕ) : fsW (masterΓ (n + 1)) 0 = masterΓ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simpa [masterΓ, masterEps0] using masterEps0_step 0
    | 1 =>
      change fsW (veblen 1 0) 0 = ω
      rw [fsW_veblen_of_nf (zero_lt_veblen 1 0) eps0_lt_gamma0 (Or.inl one_ne_zero) 0]
      rw [show (1 : O) = 0 + 1 by norm_num, pvW_succK not_isSuccLimit_zero,
          Function.iterate_one]
      unfold prev; rw [if_pos rfl, zero_add, veblen_zero_apply, opow_one]
    | k + 2 =>
      change fsW (veblen (masterΓ (k + 1)) 0) 0 = veblen (masterΓ k) 0
      have hlt : veblen (masterΓ (k + 1)) 0 < Γ₀ := masterΓ_lt (k + 3)
      have hlim : IsSuccLimit (masterΓ (k + 1)) := masterΓ_isSuccLimit k
      rw [fsW_veblen_of_nf (zero_lt_veblen _ 0) hlt (Or.inl hlim.ne_bot) 0,
          pvW_limK hlim not_isSuccLimit_zero, if_pos rfl, ih k (by omega)]

theorem masterΓ_iSup : (⨆ n, masterΓ n) = Γ₀ := by
  apply le_antisymm
  · exact ciSup_le fun n => (masterΓ_lt n).le
  · set s := ⨆ n, masterΓ n
    have hbd : BddAbove (Set.range masterΓ) :=
      ⟨Γ₀, by rintro _ ⟨n, rfl⟩; exact (masterΓ_lt n).le⟩
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_ciSup hbd 0)
    have hs_lim : IsSuccLimit s := by
      refine ⟨not_isMin_iff.2 ⟨0, hs_pos⟩, fun b hcov => ?_⟩
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hcov.lt
      exact hcov.2 hn ((masterΓ_strictMono (Nat.lt_succ_self n)).trans_le (le_ciSup hbd (n + 1)))
    -- Show `∀ a < s, veblen a s = s`, hence `veblen s 0 ≤ s`, hence `Γ₀ ≤ s`.
    have hs_fix : ∀ a < s, veblen a s = s := by
      intro a ha
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 ha
      apply le_antisymm
      · refine (Order.isNormal_iff.1 (isNormal_veblen a)).2 s hs_lim s fun b hb => ?_
        obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hb
        set N := max n m
        have haN : a < masterΓ N := hn.trans_le (masterΓ_strictMono.monotone (le_max_left _ _))
        have hbN : b < masterΓ (N + 2) :=
          hm.trans_le (masterΓ_strictMono.monotone (by omega))
        have hfixN : veblen a (masterΓ (N + 2)) = masterΓ (N + 2) := by
          change veblen a (veblen (masterΓ N) 0) = veblen (masterΓ N) 0
          exact veblen_veblen_of_lt haN 0
        exact ((veblen_lt_veblen_iff_right.2 hbN).trans_eq hfixN).le.trans (le_ciSup hbd (N + 2))
      · exact right_le_veblen a s
    have hvs : veblen s 0 ≤ s := by
      have hK0 : s ≠ 0 := ne_of_gt hs_pos
      have hl : IsLeast {β : O | 0 < veblen s β} 0 :=
        ⟨zero_lt_veblen s 0, fun _ _ => zero_le⟩
      have hG := (LogicUnity.CrossRepo.DeepTermCompare2.least_form hK0
        (LogicUnity.CrossRepo.DeepTermCompare3.G_least s) hl).1
      rw [← hG]
      exact (LogicUnity.CrossRepo.DeepTermCompare3.G_least s 0).2 ⟨hs_pos, hs_fix⟩
    exact gamma_zero_le_of_veblen_le hvs

/-- **Feferman–Schütte (`Γ₀`) Wilken Goodstein System** packaged as a `WilkenGoodsteinSystem`. -/
def gamma0Goodstein : WilkenGoodsteinSystem where
  τ := Γ₀
  fs := fsW
  master := masterΓ
  fs_zero := fsW_zero
  fs_succ {_} _ := fsW_succ _
  fs_lim_pos hα hl := (lt_strictMono_posW _ hα hl).1
  fs_lim_strictMono hα hl := (lt_strictMono_posW _ hα hl).2.1
  fs_lim_lt hα hl := (lt_strictMono_posW _ hα hl).2.2
  fs_lim_iSup hα hl := iSup_fsW hα hl
  bachmann hα hl n h1 h2 hβ := bachmannW _ hα hl n _ h1 h2 hβ
  master_lt := masterΓ_lt
  master_strictMono := masterΓ_strictMono
  master_iSup := masterΓ_iSup
  master_step := masterΓ_step

/-! ## Section 3: Candidate A / Laver-`F` Bridge at `Γ₀` -/

/-- **4-line Hardy comparison**: For every `α < Γ₀` and `k ≥ 1`, the Wilken-Goodstein Hardy
function `hardy fsW α k` is bounded above by the A-R1127 binary-Veblen Hardy function
`hardy fsΓ α (k + 1)`. -/
theorem hardy_fsW_le_fsΓ : ∀ α < Γ₀, ∀ k, 1 ≤ k →
    hardy fsW α k ≤ hardy fsΓ α (k + 1) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα k hk
    rcases zero_or_succ_or_isSuccLimit α with rfl | ⟨β, hβ⟩ | hlim
    · rw [hardy_zero, hardy_zero]; omega
    · rw [Order.succ_eq_add_one] at hβ; subst hβ
      rw [hardy_succ, hardy_succ]
      exact ih β (lt_add_one β) ((lt_add_one β).trans hα) (k + 1) (by omega)
    · have hW_lt : fsW α k < α := (lt_strictMono_posW α hα hlim).2.2 k
      have hΓ_lt : fsΓ α (k + 1) < α := (lt_mono_posΓ α hα hlim (k + 1)).2.1
      have hle : fsW α k ≤ fsΓ α (k + 1) := (fsΓ_le_fsW_le_fsΓ_succ α hα hlim k).2
      have hreach : Reach fsW k (fsΓ α (k + 1)) (fsW α k) :=
        gamma0Goodstein.toFundSys.reach_of_between hα hlim k (fsΓ α (k + 1)) hle hΓ_lt
      have hstep1 : hardy fsW (fsW α k) k ≤ hardy fsW (fsΓ α (k + 1)) k :=
        (gamma0Goodstein.toFundSys.hardy_facts (fsΓ α (k + 1)) (hΓ_lt.trans hα)).2 k (fsW α k) hreach
      have hstep2 : hardy fsW (fsΓ α (k + 1)) k ≤ hardy fsΓ (fsΓ α (k + 1)) (k + 1) :=
        ih (fsΓ α (k + 1)) hΓ_lt (hΓ_lt.trans hα) k hk
      rw [hardy_limit fsW hlim hW_lt, hardy_limit fsΓ hlim hΓ_lt]
      exact hstep1.trans hstep2

/-- **Candidate A Qi-evaluator bridge for `Γ₀`-Goodstein termination lengths**:
For every `InF3` root `t`, every `k ≥ 1`, if Qi's numeric evaluator terminates on `t.rows` at
input `k + 1` with output `v`, then `k + goodsteinLen k (t.eval.val) ≤ v`. -/
theorem goodstein_gamma0_le_qi {t : DeepItems.Roots} (ht : DeepTermCompare3.InF3 t = true)
    {k v : ℕ} (hk : 1 ≤ k) (hc : QiEvaluator.Computes t.rows (k + 1) v) :
    k + gamma0Goodstein.goodsteinLen k (DeepTermCompare3.InF3_lt_gamma0 ht) ≤ v := by
  rw [gamma0Goodstein.cichon_hardy_eq]
  exact (hardy_fsW_le_fsΓ t.eval.val (DeepTermCompare3.InF3_lt_gamma0 ht) k hk).trans
    (hardy_visibility_gamma0 ht (by omega) hc)

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LaverFBridge AppDyadicCritical AppDyadicOutputBound in
/-- **Conditional Laver-`F` bridge for `Γ₀`-Goodstein termination lengths**:
Assuming Laver's `F` is total, for every `α < Γ₀` (and in particular every master ordinal
`masterΓ n`), there exists a valid BLP tape `P` of exact raw rank `α` such that for all `k ≥ 1`,
`2 ^ (k + goodsteinLen k α) ≤ sig (leveled_of_F h) (uL (k + 1 + P.length))`. -/
theorem goodstein_gamma0_le_F (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2 ^ n)
    {α : O} (hα : α < Γ₀) :
    ∃ P : Pat, RawBLPWellFormed.Valid P ∧ HasRankRaw P α ∧
      ∀ k, 1 ≤ k →
        2 ^ (k + gamma0Goodstein.goodsteinLen k hα) ≤
          sig (leveled_of_F h) (uL (k + 1 + P.length)) := by
  obtain ⟨P, hval, hrank, hbound⟩ := hardy_F_of_rank_gamma0 h hα
  refine ⟨P, hval, hrank, fun k hk => ?_⟩
  rw [gamma0Goodstein.cichon_hardy_eq]
  exact (Nat.pow_le_pow_right (by norm_num) (hardy_fsW_le_fsΓ α hα k hk)).trans
    (hbound (k + 1) (by omega))

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LaverFBridge AppDyadicCritical AppDyadicOutputBound in
/-- Numeric `Γ₀`-Goodstein master-sequence corollary under total Laver `F`:
For every `n : ℕ`, there is a valid BLP tape `P` of exact raw rank `masterΓ n` such that for all
starting bases `k ≥ 2`, the numeric `Γ₀`-Goodstein termination length starting from
`N = G_k(masterΓ n)` satisfies
`2 ^ (k + Nat.find (goodsteinSeq_terminates k hk N)) ≤ sig (leveled_of_F h) (uL (k + 1 + P.length))`. -/
theorem goodstein_gamma0_master_le_F (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2 ^ n) (n : ℕ) :
    ∃ P : Pat, RawBLPWellFormed.Valid P ∧ HasRankRaw P (masterΓ n) ∧
      ∀ k (hk : 2 ≤ k),
        2 ^ (k + Nat.find (gamma0Goodstein.goodsteinSeq_terminates k hk
              (gamma0Goodstein.G k (masterΓ n)))) ≤
          sig (leveled_of_F h) (uL (k + 1 + P.length)) := by
  obtain ⟨P, hval, hrank, hbound⟩ := goodstein_gamma0_le_F h (masterΓ_lt n)
  refine ⟨P, hval, hrank, fun k hk => ?_⟩
  have heq : k + Nat.find (gamma0Goodstein.goodsteinSeq_terminates k hk
      (gamma0Goodstein.G k (masterΓ n))) =
      k + gamma0Goodstein.goodsteinLen k (masterΓ_lt n) := by
    rw [gamma0Goodstein.cichon_hardy_eq]
    exact gamma0Goodstein.goodstein_master_eq_hardy k hk n
  rw [heq]
  exact hbound k (by omega)

/-! ## Section 4: `R1Calculator` Grounding Checks Below `ε₀` (`by decide`) -/

section R1CalculatorChecks

open R1Calculator

private def nOne : ONote := .oadd .zero 1 .zero
private def nTwo : ONote := .oadd .zero 2 .zero
private def nOmega : ONote := .oadd nOne 1 .zero
private def nOmegaP1 : ONote := .oadd nOne 1 nOne
private def nOmegaP2 : ONote := .oadd nOne 1 nTwo
private def nOmegaSq : ONote := .oadd nTwo 1 .zero
private def nOmegaSqP2 : ONote := .oadd nTwo 1 nTwo
private def nOmegaSqP3 : ONote := .oadd nTwo 1 (.oadd .zero 3 .zero)
private def nOmegaPowOmega : ONote := .oadd nOmega 1 .zero
private def nOmegaPowOmegaEnd : ONote := .oadd nOmega 1 nOmegaP1
private def nOmegaPowOmegaOver : ONote := .oadd nOmega 1 nOmegaP2
private def nOmegaTower3 : ONote := .oadd nOmegaPowOmega 1 .zero
private def nOmegaTower3End : ONote := .oadd nOmegaPowOmega 1 nOmegaPowOmegaEnd
private def nOmegaTower3Over : ONote := .oadd nOmegaPowOmega 1 nOmegaPowOmegaOver

/-- `lh(ω) = ω + 1` (masterEps0 1 = ω). -/
theorem r1calc_omega :
    endpoint nOmega = nOmegaP1 ∧
    intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaP1, by decide⟩ = true ∧
    intervalCheck ⟨nOmega, by decide⟩ ⟨nOmegaP2, by decide⟩ = false := by decide

/-- `lh(ω²) = ω² + 2` (Footnote 2 witness `ω²`). -/
theorem r1calc_omegaSq :
    endpoint nOmegaSq = nOmegaSqP2 ∧
    intervalCheck ⟨nOmegaSq, by decide⟩ ⟨nOmegaSqP2, by decide⟩ = true ∧
    intervalCheck ⟨nOmegaSq, by decide⟩ ⟨nOmegaSqP3, by decide⟩ = false := by decide

/-- `lh(ω^ω) = ω^ω + ω + 1` (masterEps0 2 = ω^ω). -/
theorem r1calc_omegaPowOmega :
    endpoint nOmegaPowOmega = nOmegaPowOmegaEnd ∧
    intervalCheck ⟨nOmegaPowOmega, by decide⟩ ⟨nOmegaPowOmegaEnd, by decide⟩ = true ∧
    intervalCheck ⟨nOmegaPowOmega, by decide⟩ ⟨nOmegaPowOmegaOver, by decide⟩ = false := by decide

/-- `lh(ω^(ω^ω)) = ω^(ω^ω) + ω^ω + ω + 1` (masterEps0 3 = ω^(ω^ω)). -/
theorem r1calc_omegaTower3 :
    endpoint nOmegaTower3 = nOmegaTower3End ∧
    intervalCheck ⟨nOmegaTower3, by decide⟩ ⟨nOmegaTower3End, by decide⟩ = true ∧
    intervalCheck ⟨nOmegaTower3, by decide⟩ ⟨nOmegaTower3Over, by decide⟩ = false := by decide

end R1CalculatorChecks

end
end LogicUnity.CrossRepo.Wilken2026UniformGoodstein

#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.WilkenGoodsteinSystem.lemma_2_1
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.WilkenGoodsteinSystem.lemma_2_2_step
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.WilkenGoodsteinSystem.lemma_2_3
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.WilkenGoodsteinSystem.lemma_2_4_maximal
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.WilkenGoodsteinSystem.lemma_2_5
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.WilkenGoodsteinSystem.lemma_2_6_2
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.WilkenGoodsteinSystem.lemma_2_10
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.WilkenGoodsteinSystem.GEquiv
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.WilkenGoodsteinSystem.thm_2_11_pred
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.WilkenGoodsteinSystem.goodsteinSeq_terminates
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.WilkenGoodsteinSystem.cichon_hardy_eq
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.WilkenGoodsteinSystem.goodsteinSeq_length_eq_hardy
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.wilken_axiom2_nonNF_counterexample
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.wilken_footnote2_k1_counterexample
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.fsW_eq_fsΓ_below_eps0
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.bachmannW
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.eps0Goodstein
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.gamma0Goodstein
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.hardy_fsW_le_fsΓ
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.goodstein_gamma0_le_qi
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.goodstein_gamma0_le_F
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.goodstein_gamma0_master_le_F
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.r1calc_omega
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.r1calc_omegaSq
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.r1calc_omegaPowOmega
#print axioms LogicUnity.CrossRepo.Wilken2026UniformGoodstein.r1calc_omegaTower3
