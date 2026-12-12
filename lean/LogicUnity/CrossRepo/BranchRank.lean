import LogicUnity.TrackA.RawBLP

/-!
# Branching in the literal rank recursion

A branch may pay for arbitrarily many successor steps after a strict drop in
the ordinal budget. At a limit, branches retaining the full budget must share
a finite bound on those steps. This includes every finite set of exceptions.
The certificate uses only the literal raw operations above terminals of rank
below B. Its exact rank interval also covers B = 0 and successor B.
-/
namespace LogicUnity.CrossRepo

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-- With ordinal budget β and finite allowance n, the rank is bounded by
B + ω·β + n. The boundary rule pays for a successor directly above a terminal
from the initial segment, even if that successor has rank B. -/
inductive BranchRun (B : O) : Pat → O → ℕ → Prop
  | zero {p : Pat} {β : O} {n : ℕ} : Raw.case p = .zero → BranchRun B p β n
  | terminal {p : Pat} {α : O} : HasRankRaw p α → α < B → BranchRun B p 0 0
  | boundary {p : Pat} {α β : O} : Raw.case p = .successor →
      HasRankRaw p.dropLast α → α < B → BranchRun B p β 0
  | del {p : Pat} {β : O} {n : ℕ} : Raw.case p = .del →
      BranchRun B p.dropLast β n → BranchRun B p β n
  | succ {p : Pat} {β : O} {n : ℕ} : Raw.case p = .successor →
      BranchRun B p.dropLast β n → BranchRun B p β (n + 1)
  | trans {p q : Pat} {β : O} {n : ℕ} : Raw.case p = .M → M p = some q →
      BranchRun B q β n → BranchRun B p β n
  | lim {p : Pat} {β : O} {n : ℕ} (q : ℕ → Pat) : Raw.case p = .limit →
      (∀ m, E p (m + 1) = some (q m)) → (∀ m, BranchRun B (q m) β n) →
      BranchRun B p β n
  | reset {p : Pat} {γ β : O} {n : ℕ} : γ < β → BranchRun B p γ n → BranchRun B p β 0
  | pad {p : Pat} {β : O} {k n : ℕ} : k ≤ n → BranchRun B p β k → BranchRun B p β n

/-- Hide the finite allowance. Unary operations preserve the budget. -/
inductive BranchBudget (B : O) (p : Pat) (β : O) : Prop
  | certify {n : ℕ} : BranchRun B p β n → BranchBudget B p β

variable {B β γ α : O} {p q : Pat} {n : ℕ}

private theorem block_lt (B β : O) (n : ℕ) :
    B + ω * β + n < B + ω * (β + 1) := by
  rw [mul_add_one, ← add_assoc]
  exact (add_lt_add_iff_left _).2 (natCast_lt_omega0 n)

theorem BranchRun.bound (h : BranchRun B p β n) :
    ∃ α, HasRankRaw p α ∧ α ≤ B + ω * β + n := by
  induction h with
  | zero hc => exact ⟨_, .zero hc, zero_le⟩
  | terminal hr lt => exact ⟨_, hr, by simpa using lt.le⟩
  | boundary hc hr lt =>
    exact ⟨_, .succ hc hr, (Order.add_one_le_of_lt lt).trans (le_self_add.trans le_self_add)⟩
  | del hc _ ih =>
    obtain ⟨_, hr, le⟩ := ih
    exact ⟨_, .del hc hr, le⟩
  | succ hc _ ih =>
    obtain ⟨_, hr, le⟩ := ih
    exact ⟨_, .succ hc hr, by rw [Nat.cast_succ, ← add_assoc]; exact add_le_add_left le _⟩
  | trans hc hm _ ih =>
    obtain ⟨_, hr, le⟩ := ih
    exact ⟨_, .trans hc hm hr, le⟩
  | lim q hc he _ ih =>
    choose f hr le using ih
    exact ⟨_, .lim f q hc he hr, Ordinal.iSup_le le⟩
  | reset lt _ ih =>
    obtain ⟨_, hr, le⟩ := ih
    refine ⟨_, hr, (le.trans (block_lt _ _ _).le).trans ?_⟩
    rw [Nat.cast_zero, add_zero]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right (Order.add_one_le_of_lt lt) _)
  | pad le _ ih =>
    obtain ⟨_, hr, hle⟩ := ih
    exact ⟨_, hr, hle.trans ((add_le_add_iff_left _).2 (Nat.cast_le.2 le))⟩

theorem BranchBudget.bound (h : BranchBudget B p β) :
    ∃ α, HasRankRaw p α ∧ α < B + ω * (β + 1) := by
  obtain ⟨run⟩ := h
  obtain ⟨_, hr, le⟩ := run.bound
  exact ⟨_, hr, le.trans_lt (block_lt _ _ _)⟩

/-- Exactness with the finite allowance exposed. At zero allowance a
successor outside the terminal segment can only come from a lower block. -/
theorem branchRun_of_rank (hr : HasRankRaw p α) (hle : α ≤ B + ω * β + n) :
    BranchRun B p β n := by
  induction hr generalizing β n with
  | zero hc => exact .zero hc
  | del hc _ ih => exact .del hc (ih hle)
  | trans hc hm _ ih => exact .trans hc hm (ih hle)
  | lim f q hc he _ ih =>
    exact .lim q hc he fun m => ih m ((Ordinal.le_iSup f m).trans hle)
  | @succ p a hc hr ih =>
    cases n with
    | succ k =>
      rw [Nat.cast_succ, ← add_assoc, ← Order.succ_eq_add_one, ← Order.succ_eq_add_one,
        Order.succ_le_succ_iff] at hle
      exact .succ hc (ih hle)
    | zero =>
      rw [Nat.cast_zero, add_zero, ← Order.succ_eq_add_one, Order.succ_le_iff] at hle
      rcases lt_or_ge a B with h | h
      · exact .boundary hc hr h
      obtain ⟨d, hd, r, hr', eq⟩ := Ordinal.lt_mul_iff.1 ((sub_lt_of_le h).2 hle)
      obtain ⟨k, rfl⟩ := lt_omega0.1 hr'
      have e : a = B + ω * d + k := by
        rw [add_assoc, ← eq, Ordinal.add_sub_cancel_of_le h]
      exact .reset hd (.succ hc (ih e.le))

theorem branchBudget_iff : BranchBudget B p β ↔ ∃ α, HasRankRaw p α ∧ α < B + ω * (β + 1) := by
  refine ⟨BranchBudget.bound, ?_⟩
  rintro ⟨α, hr, lt⟩
  rw [mul_add_one, ← add_assoc] at lt
  obtain ⟨r, hr', le⟩ := (Ordinal.lt_add_iff omega0_ne_zero).1 lt
  obtain ⟨n, rfl⟩ := lt_omega0.1 hr'
  exact .certify (branchRun_of_rank hr le)

namespace BranchBudget

theorem zero (hc : Raw.case p = .zero) : BranchBudget B p 0 :=
  .certify (.zero (n := 0) hc)

theorem terminal (hr : HasRankRaw p α) (lt : α < B) : BranchBudget B p 0 :=
  .certify (.terminal hr lt)

theorem mono (h : BranchBudget B p γ) (le : γ ≤ β) : BranchBudget B p β := by
  rcases le.lt_or_eq with lt | rfl
  · obtain ⟨run⟩ := h
    exact .certify (.reset lt run)
  · exact h

theorem del (hc : Raw.case p = .del) (h : BranchBudget B p.dropLast β) :
    BranchBudget B p β := by
  obtain ⟨run⟩ := h
  exact .certify (.del hc run)

theorem succ (hc : Raw.case p = .successor) (h : BranchBudget B p.dropLast β) :
    BranchBudget B p β := by
  obtain ⟨run⟩ := h
  exact .certify (.succ hc run)

theorem trans (hc : Raw.case p = .M) (hm : M p = some q) (h : BranchBudget B q β) :
    BranchBudget B p β := by
  obtain ⟨run⟩ := h
  exact .certify (.trans hc hm run)

/-- A finite initial segment can retain the parent budget, regardless of
the successor counts there. No rank comparisons between children are needed. -/
theorem lim (q : ℕ → Pat) (δ : ℕ → O) (N : ℕ) (hc : Raw.case p = .limit)
    (he : ∀ m, E p (m + 1) = some (q m)) (children : ∀ m, BranchBudget B (q m) (δ m))
    (weak : ∀ m, δ m ≤ β) (strict : ∀ m, N ≤ m → δ m < β) : BranchBudget B p β := by
  have runs : ∀ m, ∃ k, BranchRun B (q m) (δ m) k := by
    intro m
    obtain ⟨run⟩ := children m
    exact ⟨_, run⟩
  choose k run using runs
  refine .certify (.lim (n := (Finset.range N).sup k) q hc he ?_)
  intro m
  rcases (weak m).lt_or_eq with lt | eq
  · exact .pad (Nat.zero_le _) (.reset lt (run m))
  have hm : m < N := lt_of_not_ge fun ge => (strict m ge).ne eq
  exact .pad (Finset.le_sup (f := k) (Finset.mem_range.2 hm)) (eq ▸ run m)

end BranchBudget

/-- A finite path of the literal rank recursion, allowing the empty path. -/
inductive BranchReach : Pat → Pat → Prop
  | refl {p : Pat} : BranchReach p p
  | del {p t : Pat} : Raw.case p = .del → BranchReach p.dropLast t → BranchReach p t
  | succ {p t : Pat} : Raw.case p = .successor → BranchReach p.dropLast t → BranchReach p t
  | trans {p q t : Pat} : Raw.case p = .M → M p = some q → BranchReach q t → BranchReach p t
  | lim {p q t : Pat} {m : ℕ} : Raw.case p = .limit → E p (m + 1) = some q →
      BranchReach q t → BranchReach p t

/-- A reachable limit of exact rank L with all children strictly below L
and every tail cofinal. No monotonicity of the E sequence is assumed. -/
def BranchFrontier (p : Pat) (L : O) : Prop :=
  ∃ (t : Pat) (q : ℕ → Pat) (f : ℕ → O), BranchReach p t ∧ HasRankRaw t L ∧
    Raw.case t = .limit ∧ (∀ m, E t (m + 1) = some (q m)) ∧
    (∀ m, HasRankRaw (q m) (f m) ∧ f m < L) ∧ ∀ a < L, ∀ N : ℕ, ∃ m ≥ N, a < f m

private theorem frontier_lift {L : O} (step : ∀ {t}, BranchReach q t → BranchReach p t)
    (h : BranchFrontier q L) : BranchFrontier p L := by
  obtain ⟨t, u, f, path, rest⟩ := h
  exact ⟨t, u, f, step path, rest⟩

/-- Every nonzero limit at or below a raw rank occurs at a reachable
literal limit with a strictly smaller cofinal family of positive E children. -/
theorem branchFrontier_of_rank {L : O} (hr : HasRankRaw p α) (hl : Order.IsSuccLimit L)
    (le : L ≤ α) : BranchFrontier p L := by
  induction hr with
  | zero _ => exact (hl.ne_bot (le_zero_iff.1 le)).elim
  | del hc _ ih => exact frontier_lift (.del hc ·) (ih le)
  | succ hc _ ih =>
    exact frontier_lift (.succ hc ·) (ih (le_of_not_gt fun h => (hl.add_one_lt h).not_ge le))
  | trans hc hm _ ih => exact frontier_lift (.trans hc hm ·) (ih le)
  | lim f q hc he ranks ih =>
    by_cases large : ∃ m, L ≤ f m
    · obtain ⟨m, h⟩ := large
      exact frontier_lift (.lim hc (he m) ·) (ih m h)
    have small (m : ℕ) : f m < L := lt_of_not_ge fun ge => large ⟨m, ge⟩
    have eq := le.antisymm (Ordinal.iSup_le fun m => (small m).le)
    refine ⟨_, q, f, .refl, eq.symm ▸ HasRankRaw.lim f q hc he ranks, hc, he,
      fun m => ⟨ranks m, small m⟩, ?_⟩
    intro a ha N
    induction N generalizing a with
    | zero =>
      obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 (ha.trans_le le)
      exact ⟨m, Nat.zero_le _, hm⟩
    | succ N ih =>
      obtain ⟨m, hN, hm⟩ := ih _ (max_lt ha (small N))
      obtain ⟨lt, ne⟩ := max_lt_iff.1 hm
      exact ⟨m, Nat.lt_of_le_of_ne hN (fun e => ne.ne (congrArg f e)), lt⟩

/-- Sharp failure of a budget. At a reachable limit every child fits the
budget, while no tail admits any uniform finite allowance. -/
theorem branchBudget_obstruction (hr : HasRankRaw p α) (le : B + ω * (β + 1) ≤ α) :
    ∃ (t : Pat) (q : ℕ → Pat), BranchReach p t ∧ HasRankRaw t (B + ω * (β + 1)) ∧
      Raw.case t = .limit ∧ (∀ m, E t (m + 1) = some (q m)) ∧
      (∀ m, BranchBudget B (q m) β) ∧ ∀ n N : ℕ, ∃ m ≥ N, ¬ BranchRun B (q m) β n := by
  have hl : Order.IsSuccLimit (B + ω * (β + 1)) := by
    rw [mul_add_one, ← add_assoc]
    exact isSuccLimit_add _ isSuccLimit_omega0
  obtain ⟨t, q, f, path, rank, hc, he, children, cofinal⟩ := branchFrontier_of_rank hr hl le
  refine ⟨t, q, path, rank, hc, he, fun m => branchBudget_iff.2 ⟨_, children m⟩, ?_⟩
  intro n N
  obtain ⟨m, ge, lt⟩ := cofinal _ (block_lt B β n) N
  refine ⟨m, ge, fun run => ?_⟩
  obtain ⟨_, hr', hle⟩ := run.bound
  exact lt.not_ge ((hasRankRaw_unique (children m).1 hr').le.trans hle)

/-- Every path in the raw recursion is rank nonincreasing. -/
theorem BranchReach.rank_le {t : Pat} {L : O} (path : BranchReach p t)
    (hr : HasRankRaw p α) (ht : HasRankRaw t L) : L ≤ α := by
  induction path generalizing α with
  | refl => exact (hasRankRaw_unique ht hr).le
  | del hc _ ih =>
    cases hr with
    | del _ h => exact ih h ht
    | _ => grind
  | succ hc _ ih =>
    cases hr with
    | succ _ h => exact (ih h ht).trans le_self_add
    | _ => grind
  | trans hc hm _ ih =>
    cases hr with
    | trans _ hm' h =>
      have eq := Option.some.inj (hm'.symm.trans hm)
      exact ih (eq ▸ h) ht
    | _ => grind
  | @lim p q t m hc he _ ih =>
    cases hr with
    | lim f u _ he' h =>
      have eq := Option.some.inj ((he' m).symm.trans he)
      exact (ih (eq ▸ h m) ht).trans (Ordinal.le_iSup f m)
    | _ => grind

/-- For a ranked root, its reachable cofinal limits are exactly the
nonzero limits up to its rank. -/
theorem branchFrontier_iff {L : O} (hr : HasRankRaw p α) (hl : Order.IsSuccLimit L) :
    BranchFrontier p L ↔ L ≤ α := by
  refine ⟨?_, branchFrontier_of_rank hr hl⟩
  rintro ⟨_, _, _, path, ht, _⟩
  exact path.rank_le hr ht

end LogicUnity.CrossRepo
