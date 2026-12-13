import LogicUnity.CrossRepo.BOGainLimit

/-! The ordinary sum of a nondecreasing ordinal sequence
is either its supremum or that supremum times omega.
The decision is whether an actual term doubled reaches
the supremum. Apply this to the literal BO gains. -/
namespace LogicUnity.CrossRepo.BOGainSeriesValue
open Ordinal LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

open BOCutSeries

private theorem term_le_series (f : ℕ→O) (n : ℕ) : f n  ≤  (⨆ k,partialSum f k) :=
  (show f n  ≤  partialSum f (n+1) from le_add_left le_rfl).trans (Ordinal.le_iSup _ (n+1))

private theorem series_le_product (f : ℕ→O) :
    (⨆ n,partialSum f n)  ≤  (⨆ n,f n)*ω := by
  rw [←iSup_mul_natCast]
  exact Ordinal.iSup_le fun n=>(partial_le_mul (fun m=>Ordinal.le_iSup f m) n).trans (Ordinal.le_iSup _ n)

private theorem tail_copies {f : ℕ→O} (mono : Monotone f) (start k : ℕ) :
    f start*(k:O)  ≤  partialSum f (start+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,mul_add_one,Nat.add_succ,partialSum]
    exact add_le_add ih (mono (Nat.le_add_right ..))

private theorem mul_omega_le_series {f : ℕ→O} (mono : Monotone f) (n : ℕ) :
    f n*ω  ≤  (⨆ k,partialSum f k) := by
  rw [←iSup_mul_natCast]
  exact Ordinal.iSup_le fun k=>(tail_copies mono n k).trans (Ordinal.le_iSup _ (n+k))

private theorem choose_above {f : ℕ→O} {x : O} (h : x < (⨆ n,f n)) :
    ∃ n,x<f n := by
  by_contra! no
  exact h.not_ge (Ordinal.iSup_le no)

theorem series_double_test (f : ℕ→O) (mono : Monotone f) (pos : 0<f 0) :
    let ν := ⨆ n,f n
    (⨆ n,partialSum f n) =
      if ∃ n,ν  ≤  f n+f n then ν*ω else ν := by
  classical
  intro ν
  by_cases witness : ∃ n,ν  ≤  f n+f n
  · rw [if_pos witness]
    obtain ⟨n,hit⟩ := witness
    apply le_antisymm (series_le_product f)
    have two : (2:O)*ω=ω := by
      exact Ordinal.natCast_mul_omega0 (n:=2) (by decide)
    calc
      ν*ω  ≤  (f n+f n)*ω := by gcongr
      _ = f n*ω := by
        have dup : f n*((1+1:ℕ):O)=f n+f n := by rw [Nat.cast_add_one,mul_add_one,Nat.cast_one,mul_one]
        change f n*(2:O)=f n+f n at dup
        rw [←dup,mul_assoc,two]
      _  ≤  ⨆ k,partialSum f k := mul_omega_le_series mono n
  · rw [if_neg witness]
    have one (n : ℕ) : f n<ν := (le_self_add : f n  ≤  f n+f n).trans_lt (not_le.mp (fun z=>witness ⟨n,z⟩))
    have hν : Ordinal.IsPrincipal (·+·) ν := by
      intro x y hx hy
      obtain ⟨i,xi⟩ := choose_above hx
      obtain ⟨j,yj⟩ := choose_above hy
      let k := max i j
      have a : x  ≤  f k := xi.le.trans (mono (le_max_left ..))
      have b : y  ≤  f k := yj.le.trans (mono (le_max_right ..))
      exact (add_le_add a b).trans_lt (not_le.mp (fun z=>witness ⟨k,z⟩))
    have all (n : ℕ) : partialSum f n<ν := by
      induction n with
      | zero => exact pos.trans (one 0)
      | succ n ih => exact hν ih (one n)
    exact le_antisymm (Ordinal.iSup_le fun n=>(all n).le) (Ordinal.iSup_le (term_le_series f))

theorem early_lt : gain 0<gain 1 := by
  rw [gain_zero,gain_one,←LogicUnity.Lanes.AstraA6.candidate_eq_smallVeblenOrdinal]
  exact (LogicUnity.Lanes.AstraA3.Domination.small_iff _).1 (by
    simpa using LogicUnity.Lanes.AstraA3.Domination.sm_one.pow.pow)

theorem gain_mono : Monotone gain := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => exact early_lt.le
  | succ n => exact BOGainLimit.positive_gains_mono (Nat.le_succ n)

noncomputable def ν : O := ⨆ n,gain (n+1)

theorem gain_sup : (⨆ n,gain n)=ν := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    exact (gain_mono (Nat.le_succ n)).trans (Ordinal.le_iSup (fun n=>gain (n+1)) n)
  · exact Ordinal.iSup_le fun n=>Ordinal.le_iSup gain (n+1)

theorem compact_rank : HasRankRaw BOGainLimit.gainLimit ν := BOGainLimit.gain_limit_rank

theorem exact_bo_rank :
    HasRankRaw Named.bo (if ∃ n,ν  ≤  gain n+gain n then ν*ω else ν) := by
  classical
  have e := series_double_test gain gain_mono (gain_positive 0)
  dsimp only at e
  rw [gain_sup] at e
  exact e ▸ bo_exact_series

/-- At the requested kind of horizon the product case cannot
land on the horizon from below. The independent extra issue
is whether one actual compact gain already attains it. -/
theorem exact_bo_at_epsilon_iff {μ : O} (eps : ω^μ=μ) :
    HasRankRaw Named.bo μ ↔ HasRankRaw BOGainLimit.gainLimit μ ∧ ∀ n,gain n<μ := by
  constructor
  · intro h
    have cut := (calibration_at_epsilon eps).mp h
    have a : ν  ≤  μ := Ordinal.iSup_le fun n=>(cut.1 (n+1)).le
    have b : μ  ≤  ν := by
      by_contra! lt
      obtain ⟨n,hit⟩ := cut.2 ν lt
      exact hit.not_ge ((gain_mono (Nat.le_succ n)).trans (Ordinal.le_iSup (fun n=>gain (n+1)) n))
    exact ⟨le_antisymm a b ▸ compact_rank,cut.1⟩
  · rintro ⟨r,bd⟩
    have e := hasRankRaw_unique compact_rank r
    apply (calibration_at_epsilon eps).mpr
    refine ⟨bd,?_⟩
    intro x hx
    obtain ⟨n,hit⟩ := choose_above (f:=fun n=>gain (n+1)) (e.symm ▸ hx)
    exact ⟨n+1,hit⟩

#print axioms exact_bo_rank
#print axioms exact_bo_at_epsilon_iff
end LogicUnity.CrossRepo.BOGainSeriesValue
