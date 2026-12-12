import LogicUnity.CrossRepo.SeedLimit
import Proofs.III25.DyadicRecurrence

/-! Relate the supplier hypothesis of III25 to a critical action on
ordinary natural numbers. Totality is preserved by application as
well as composition, using inflation and the exchange law. -/
namespace LogicUnity.CrossRepo.Seed.Literal
open Proofs.III25

def Total (a : RowLimit) : Prop :=
  ∀ x, x ≠ IndexLimit.top → limitAction.act a x ≠ IndexLimit.top

theorem Total.app {a b : RowLimit} (ha : Total a) (hb : Total b) :
    Total (limitAction.app a b) := by
  intro x hx top
  have h := limit_monotone (limitAction.app a b) (limit_inflationary a x)
  rw [top,limitAction.intertwine] at h
  exact ha _ (hb _ hx) (le_antisymm (IndexLimit.le_top _) h)

theorem Total.comp {a b : RowLimit} (ha : Total a) (hb : Total b) :
    Total (limitAction.comp a b) := by
  intro x hx
  rw [limitAction.act_comp]
  exact ha _ (hb _ hx)

theorem Total.strict {a : RowLimit} (ha : Total a) : StrictMono (limitAction.act a) := by
  intro x y lt
  exact (limit_order a lt).resolve_right
    (ha x (fun eq => lt.not_ge (eq.symm ▸ IndexLimit.le_top y)))

theorem period_at_one (n : ℕ) :
    residueRowPeriod (label (gen n)) n = dyadicPeriod n := by
  have le := Nat.two_pow_pos n
  have eq : label (gen n) = 1 := label_row (by decide) le
  have hit := residueRowPeriod_hit 1 n
  rw [positiveResidue_identity (by decide) le] at hit
  rw [eq]
  exact firstHit_unique hit (dyadicPeriod_hit n)

theorem generator_overflow (i : ℕ) :
    limitAction.act (RowLimit.ofNat 1) (IndexLimit.finite i) = IndexLimit.top ↔
      ∀ n, dyadicPeriod n ∣ 2^i := by
  rw [IndexLimit.eq_top_iff]
  apply forall_congr'
  intro n
  let x := (IndexLimit.finite i).atLevel n
  have le := Nat.le_of_lt_succ (act (gen n) x).isLt
  change (act (gen n) x).val = n ↔ _
  rw [le_antisymm_iff, and_iff_right le,act_iff_period _ _ le_rfl,period_at_one]
  change dyadicPeriod n ∣ 2^(min n i) ↔ _
  rcases le_total i n with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h]
  have d := (topColumn_iff_periods_dvd _).mp (dyadic_top n) _ _ (by decide)
    (Nat.two_pow_pos n) (dyadicPeriod_hit n)
  exact iff_of_true d (d.trans (Nat.pow_dvd_pow 2 h))

/-- No finite critical index overflows under the generator precisely
when the first-row periods are unbounded. -/
theorem generator_total_iff : Total (RowLimit.ofNat 1) ↔ SourceUnbounded := by
  rw [sourceUnbounded_iff_periods_unbounded]
  constructor
  · intro h K
    by_contra! bound
    apply h _ (IndexLimit.finite_ne_top K)
    apply (generator_overflow K).mpr
    intro n
    have d := (topColumn_iff_periods_dvd _).mp (dyadic_top n) _ _ (by decide)
      (Nat.two_pow_pos n) (dyadicPeriod_hit n)
    obtain ⟨j,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
    have b := bound n
    rw [e] at b ⊢
    exact Nat.pow_dvd_pow _ (Nat.lt_two_pow_self.trans_le b).le
  · intro h x hx
    obtain ⟨i,rfl⟩ := (IndexLimit.classify x).resolve_right hx
    obtain ⟨n,lt⟩ := h (2^i)
    intro top
    exact lt.not_ge (Nat.le_of_dvd (Nat.two_pow_pos i) ((generator_overflow i).mp top n))

/-- The full inverse limit includes collapsing rows. Restrict
to the subalgebra generated using both operations. -/
inductive Generated : RowLimit → Prop
  | gen : Generated (RowLimit.ofNat 1)
  | app {a b : RowLimit} : Generated a → Generated b → Generated (limitAction.app a b)
  | comp {a b : RowLimit} : Generated a → Generated b → Generated (limitAction.comp a b)

theorem generated_strict_iff :
    (∀ a, Generated a → StrictMono (limitAction.act a)) ↔ SourceUnbounded := by
  constructor
  · intro h
    apply generator_total_iff.mp
    intro x hx top
    have lt := h _ .gen (lt_of_le_of_ne (IndexLimit.le_top x) hx)
    rw [top] at lt
    exact lt.not_ge (IndexLimit.le_top _)
  · intro hu a g
    suffices Total a from this.strict
    induction g with
    | gen => exact generator_total_iff.mpr hu
    | app _ _ ha hb => exact ha.app hb
    | comp _ _ ha hb => exact ha.comp hb

end LogicUnity.CrossRepo.Seed.Literal
