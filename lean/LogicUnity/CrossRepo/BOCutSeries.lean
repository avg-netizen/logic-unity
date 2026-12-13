import LogicUnity.CrossRepo.RawPrefixRelativeRank
import LogicUnity.CrossRepo.RawRankCutCertificates
import LogicUnity.Lanes.AstraA7.ParamBO
import LogicUnity.Lanes.AstraA6.FiniteVeblenCoordinates
import Mathlib.SetTheory.Ordinal.Principal

/-! The literal BO rank is the ordinal series of independently
stopped single-pair increments. A candidate epsilon horizon
is exact iff these increments are bounded by it and cofinal
in it. No ranks of the older prefixes enter an increment. -/
namespace LogicUnity.CrossRepo.BOCutSeries

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawStableFrontier RawMacroLeaves
open RawLiteralReach RawRankCutCertificates RawStablePrefixAccess RawPrefixRelativeRank
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open scoped Ordinal

private abbrev O := Ordinal.{0}

theorem bare_append (n : ℕ) : Floor.bare (n+1)=Floor.bare n++Named.pair (3+2*n) := by
  simp only [Floor.bare,Named.pairs,List.append_assoc]

private theorem bare_pre (n : ℕ) : Floor.bare n<+:Floor.bare (n+1) := by
  rw [bare_append]
  exact List.prefix_append ..

theorem stage_ranked (n : ℕ) : Ranked (Floor.bare n) := by
  obtain ⟨α,r⟩ := Two.Param.bo_ranked
  have h := (Floor.floor_bo α).mpr r
  exact (under_rank (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide))
    ⟨α,h⟩ (Two.bare_under n).1).2.2

theorem stage_delta_exists (n : ℕ) : ∃ d, Relative (Floor.bare n) (Floor.bare (n+1)) d := by
  obtain ⟨_,r⟩ := stage_ranked (n+1)
  have k := (Two.bare_under (n+1)).2
  exact exists_relative r k.1 k.2 (bare_pre n) ((Two.bare_under n).2.1.base_len)

noncomputable def gain (n : ℕ) : O := Classical.choose (stage_delta_exists n)

theorem gain_literal (n : ℕ) : Relative (Floor.bare n) (Floor.bare (n+1)) (gain n) :=
  Classical.choose_spec (stage_delta_exists n)

theorem gain_unique {d : O} (n : ℕ) (h : Relative (Floor.bare n) (Floor.bare (n+1)) d) :
    d=gain n := by
  obtain ⟨_,r⟩ := stage_ranked n
  exact h.unique r (gain_literal n)

noncomputable def partialSum (f : ℕ→O) : ℕ→O
  | 0 => 0
  | n+1 => partialSum f n+f n

theorem partial_mono (f : ℕ→O) : Monotone (partialSum f) :=
  monotone_nat_of_le_succ (fun _=>le_self_add)

theorem stage_rank (n : ℕ) : HasRankRaw (Floor.bare n) (partialSum gain n) := by
  induction n with
  | zero => exact .zero (by decide)
  | succ n ih => exact (gain_literal n).attach ih

theorem gain_positive (n : ℕ) : 0<gain n := by
  let P := Floor.bare n++[nodeRow 0 (3+2*n)]
  have pre : P<+:Floor.bare (n+1) := by
    rw [bare_append]
    exact ⟨[([2,3+2*n,3+2*n+1,3+2*n+2],1)],by simp [P,Named.pair,List.append_assoc]⟩
  have root : HasRankRaw P (partialSum gain n+1) :=
    .succ (by simpa [P,Floor.bare] using case_node (Named.pairs 3 n) 0 (3+2*n))
      (by simpa [P] using stage_rank n)
  have ends := (Two.bare_under (n+1)).2
  have L : 2≤P.length := by
    have := (Two.bare_under n).2.1.base_len
    simp [P]
    omega
  have reach := complete_prefix_reached ends.1 ends.2 ⟨_,stage_rank (n+1)⟩ L pre.length_le
  have e : (Floor.bare (n+1)).take P.length=P := by
    obtain ⟨D,e⟩ := pre
    rw [←e,List.take_left]
  rw [e] at reach
  have le := (literal_rank_spectrum (stage_rank (n+1))).mp ⟨_,reach,root⟩
  by_contra! zero
  have gz := le_antisymm zero (zero_le : (0:O)≤gain n)
  exact (lt_add_one (partialSum gain n)).not_ge (by simpa [partialSum,gz] using le)

theorem stage_strict : StrictMono (partialSum gain) :=
  strictMono_nat_of_lt_succ (fun n=>by
    simpa only [add_zero,partialSum] using
      (Ordinal.isNormal_add_right (partialSum gain n)).strictMono (gain_positive n))

theorem bo_exact_series : HasRankRaw Named.bo (⨆ n,partialSum gain n) := by
  apply (Floor.floor_bo _).mp
  have e : (⨆ m : ℕ,partialSum gain (2^(m+1)))=(⨆ n,partialSum gain n) := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun m=>Ordinal.le_iSup _ _
    · apply Ordinal.iSup_le
      intro n
      exact ((partial_mono gain) (by have := Nat.lt_two_pow_self (n:=n+1);omega)).trans
        (Ordinal.le_iSup (fun m=>partialSum gain (2^(m+1))) n)
  rw [←e]
  exact .lim _ _ (by decide) (fun m=>Floor.spread (m+1)) (fun m=>stage_rank (2^(m+1)))

theorem gain_lt_bo (n : ℕ) : gain n < (⨆ m,partialSum gain m) := by
  have b : gain n ≤ partialSum gain (n+1) := le_add_left le_rfl
  exact b.trans_lt ((stage_strict (Nat.lt_succ_self (n+1))).trans_le (Ordinal.le_iSup _ (n+2)))

theorem partial_le_mul {f : ℕ→O} {x : O} (bd : ∀ n,f n≤x) (n : ℕ) :
    partialSum f n≤x*(n:O) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    rw [Nat.cast_succ,mul_add_one]
    exact add_le_add ih (bd n)

/-- For an additive horizon closed below itself under multiplication
by ω, no accumulation of *bounded* gains can reach the horizon.
Conversely, unbounded single-pair gains already reach it. -/
theorem calibration_iff {μ : O} (pos : 0<μ) (add : Ordinal.IsPrincipal (·+·) μ)
    (omega : ∀ x<μ,x*ω<μ) :
    HasRankRaw Named.bo μ ↔ (∀ n,gain n<μ) ∧ ∀ x<μ,∃ n,x<gain n := by
  constructor
  · intro r
    have e := hasRankRaw_unique bo_exact_series r
    refine ⟨fun n=>e ▸ gain_lt_bo n,?_⟩
    intro x hx
    by_contra! bd
    have a : (⨆ n,partialSum gain n) ≤ x*ω := by
      rw [←iSup_mul_natCast]
      exact Ordinal.iSup_le fun n=>(partial_le_mul bd n).trans (Ordinal.le_iSup _ n)
    exact (omega x hx).not_ge (e ▸ a)
  · rintro ⟨bd,cof⟩
    have a : ∀ n,partialSum gain n<μ := by
      intro n
      induction n with
      | zero => exact pos
      | succ n ih => exact add ih (bd n)
    have le : (⨆ n,partialSum gain n) ≤ μ := Ordinal.iSup_le fun n=>(a n).le
    have ge : μ ≤ (⨆ n,partialSum gain n) := by
      by_contra! lt
      obtain ⟨n,nlt⟩ := cof _ lt
      exact nlt.not_ge (gain_lt_bo n).le
    exact le_antisymm le ge ▸ bo_exact_series

theorem calibration_at_epsilon {μ : O} (eps : ω^μ=μ) :
    HasRankRaw Named.bo μ ↔ (∀ n,gain n<μ) ∧ ∀ x<μ,∃ n,x<gain n := by
  have pos : 0<μ := eps ▸ (opow_pos μ omega0_pos)
  have lim : IsSuccLimit μ := eps ▸ isSuccLimit_opow_left isSuccLimit_omega0 pos.ne'
  apply calibration_iff pos (eps ▸ isPrincipal_add_omega0_opow μ)
  intro x hx
  obtain ⟨b,hb,xb⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero lim).mp (eps.symm ▸ hx)
  calc
    x*ω ≤ ω^b*ω := by gcongr
    _ = ω^(succ b) := (opow_succ _ _).symm
    _ < ω^μ := (opow_lt_opow_iff_right one_lt_omega0).mpr (lim.isSuccPrelimit.succ_lt hb)
    _ = μ := eps

theorem gain_zero : gain 0=ω^ω := by
  have r : HasRankRaw (Floor.bare 1) (ω^ω) :=
    (Floor.paired_iff 0 _).mp (by exact raw_fourth)
  simpa [partialSum] using hasRankRaw_unique (stage_rank 1) r

theorem gain_one : gain 1=LogicUnity.Lanes.AstraA6.smallVeblenOrdinal := by
  let c := Operators.candidate
  have r : HasRankRaw (Floor.bare 2) c :=
    (Floor.paired_iff 1 _).mp LogicUnity.Lanes.AstraA3.first_pair_rank
  have sum : ω^ω+gain 1=c := by
    simpa only [partialSum,zero_add,gain_zero] using hasRankRaw_unique (stage_rank 2) r
  have small : LogicUnity.Lanes.AstraA3.Domination.Small (ω^ω : O) := by
    simpa using LogicUnity.Lanes.AstraA3.Domination.sm_one.pow.pow
  have lt : ω^ω<c := (LogicUnity.Lanes.AstraA3.Domination.small_iff _).1 small
  have pr : Ordinal.IsPrincipal (·+·) c :=
    by simpa only [c,LogicUnity.Lanes.AstraA3.candidate_epsilon] using isPrincipal_add_omega0_opow c
  exact ((isNormal_add_right (ω^ω)).strictMono.injective
    (sum.trans (pr.add_eq_right lt).symm)).trans LogicUnity.Lanes.AstraA6.candidate_eq_smallVeblenOrdinal

#print axioms gain_literal
#print axioms bo_exact_series
#print axioms calibration_iff
end LogicUnity.CrossRepo.BOCutSeries
