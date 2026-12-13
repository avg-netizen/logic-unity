import LogicUnity.CrossRepo.BOGainMultiplication

/-! Equality of the two limit ranks is pointwise stronger
than a merely cofinal transfer. Earlier BO stage gains are
absorbed by the final gain, so each positive fundamental
child of p_BO and of the compact limit has the same rank. -/
namespace LogicUnity.CrossRepo.BOStageMatchedRanks
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA7 LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo BOCutSeries BOGainLimit BOGainMultiplication
open RawLiteralReach RawRankCutCertificates
open scoped Ordinal

private abbrev O := Ordinal.{0}

private theorem absorbs {α β : O} (h : α*ω≤β) : α+β=β := by
  have left : α+α*ω=α*ω := by
    calc
      α+α*ω=α*1+α*ω := by rw [mul_one]
      _ = α*(1+ω) := (mul_add _ _ _).symm
      _ = α*ω := by rw [Ordinal.one_add_omega0]
  have e := Ordinal.add_sub_cancel_of_le h
  calc
    α+β=α+(α*ω+(β-α*ω)) := by rw [e]
    _=(α+α*ω)+(β-α*ω) := (add_assoc ..).symm
    _=β := by rw [left,e]

theorem stage_sum_is_last (n : ℕ) : partialSum gain (n+3)=gain (n+2) := by
  induction n with
  | zero =>
    have a : partialSum gain 2≤gain 1*(2:O) := by
      have b := BOGainSeriesValue.early_lt.le
      rw [show (2:O)=1+1 by norm_num,mul_add_one,mul_one]
      simpa [partialSum] using add_le_add b (le_rfl : gain 1≤gain 1)
    have two : (2:O)*ω=ω := Ordinal.natCast_mul_omega0 (n:=2) (by decide)
    have mult : partialSum gain 2*ω≤gain 1*ω := by
      calc
        _ ≤ (gain 1*(2:O))*ω := mul_le_mul_left a ω
        _ = gain 1*ω := by rw [mul_assoc,two]
    exact absorbs (mult.trans (gain_mul_omega_le_next 0))
  | succ n ih =>
    rw [show n+1+3=(n+3)+1 by omega,partialSum,ih]
    have bound := gain_mul_omega_le_next (n+1)
    rw [show n+1+2=(n+3) by omega] at bound
    exact absorbs bound

theorem stage_exact (n : ℕ) : HasRankRaw (Floor.bare (n+3)) (gain (n+2)) := by
  rw [←stage_sum_is_last n]
  exact stage_rank (n+3)

/-- The absorption even holds at the first join: gain(1)
is the already identified additive-principal small Veblen
ordinal, and gain(0) lies strictly below it. -/
theorem stage_sum_all (n : ℕ) : partialSum gain (n+1)=gain n := by
  cases n with
  | zero => simp [partialSum]
  | succ n =>
    cases n with
    | zero =>
      have eps : ω^(gain 1)=gain 1 := by
        rw [gain_one,←LogicUnity.Lanes.AstraA6.candidate_eq_smallVeblenOrdinal]
        exact LogicUnity.Lanes.AstraA3.candidate_epsilon
      have pr : Ordinal.IsPrincipal (·+·) (gain 1) :=
        eps ▸ Ordinal.isPrincipal_add_omega0_opow (gain 1)
      simpa only [partialSum,zero_add] using pr.add_eq_right BOGainSeriesValue.early_lt
    | succ n => exact stage_sum_is_last n

theorem every_positive_bare_stage_exact (n : ℕ) :
    HasRankRaw (Floor.bare (n+1)) (gain n) := by
  simpa only [stage_sum_all] using stage_rank (n+1)

theorem positive_child_ranks (m : ℕ) :
    ∃ P Q, E Named.bo (m+1)=some P ∧ E gainLimit (m+1)=some Q ∧
      HasRankRaw P (gain (2^(m+1))) ∧ HasRankRaw Q (gain (2^(m+1))) := by
  let k := 2^(m+1)
  have pos : 0<k := Nat.two_pow_pos _
  have e3 : k-1+1=k := by omega
  refine ⟨paired k,compact k,Named.E_bo (m+1),expand_gain_limit (m+1),?_,?_⟩
  · apply (Floor.paired_iff k (gain k)).mpr
    exact every_positive_bare_stage_exact k
  · simpa only [e3] using BOGainLimit.compact_rank (k-1)

theorem pointwise_child_rank_eq {m : ℕ} {P Q : Pat}
    (p : E Named.bo (m+1)=some P) (q : E gainLimit (m+1)=some Q) (a : O) :
    HasRankRaw P a ↔ HasRankRaw Q a := by
  obtain ⟨P',Q',hp,hq,rp,rq⟩ := positive_child_ranks m
  have eP := Option.some.inj (p.symm.trans hp)
  have eQ := Option.some.inj (q.symm.trans hq)
  subst P'
  subst Q'
  exact ⟨fun hp=>hasRankRaw_unique rp hp ▸ rq,fun hq=>hasRankRaw_unique rq hq ▸ rp⟩

theorem exact_child_spectrum (m : ℕ) {P : Pat} (p : E Named.bo (m+1)=some P) (a : O) :
    (∃ Q,Reaches P Q ∧ HasRankRaw Q a) ↔ a≤gain (2^(m+1)) := by
  obtain ⟨P',Q',hp,_,rp,_⟩ := positive_child_ranks m
  have eP := Option.some.inj (p.symm.trans hp)
  subst P'
  exact literal_rank_spectrum rp

#print axioms stage_sum_is_last
#print axioms every_positive_bare_stage_exact
#print axioms pointwise_child_rank_eq
#print axioms exact_child_spectrum
end LogicUnity.CrossRepo.BOStageMatchedRanks
