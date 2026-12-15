import LogicUnity.CrossRepo.AppTopLimit

/-! The first literal copy limit demands *local* ordinal charts: one
monotone placement of the tape's numerical names across all calls fails.
The displacement needed by any coherent root chart has a sharp lower bound. -/
namespace LogicUnity.CrossRepo.AppTopChart

open Ordinal AppRank AppTopFinite
open LogicUnity.TrackA.Raw RawCallOrder

theorem first_top : topName firstLimit = 5 := by decide

theorem next_top : topName AppTopLimit.afterFirstLimit = 6 := by decide

/-- Materialization increases the raw last name beyond the parent's.
That name therefore cannot be read in a single global ordinal chart. -/
theorem no_global_chart (θ : ℕ → Ordinal.{0}) (mono : Monotone θ)
    (h : ∀ m, θ (topName (succPat (2^(m+1)))) < θ (topName firstLimit)) : False := by
  have e := h 1
  rw [first_top, topName_succPat] at e
  have ge : θ 5 ≤ θ (2^(1+1)+3) := mono (by decide)
  exact (not_lt_of_ge ge) e

/-- Even with separate charts, gluing the parent's final numerical name
forces the wrong inequality on *every* larger copy. The earliest child
can share that name, but the others cannot. -/
theorem wrong_order_if_glued_at_five (parent child : ℕ → Ordinal.{0})
    (mono : StrictMono child) (agree : parent 5 = child 5)
    (m : ℕ) (h : 1 ≤ m) :
    parent (topName firstLimit) < child (topName (succPat (2^(m+1)))) := by
  rw [first_top, agree, topName_succPat]
  apply mono
  have hpow : (2:ℕ)^2 ≤ 2^(m+1) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hpow
  omega

/-- Relative spacing forced by a strictly increasing root chart. -/
theorem chart_grows (θ : ℕ → Ordinal.{0}) (mono : StrictMono θ) (a : ℕ) :
    ∀ k : ℕ, θ a + (k : Ordinal.{0}) ≤ θ (a+k)
  | 0 => by simp
  | k+1 => by
    have h := (chart_grows θ mono a k).trans_lt (mono (show a+k < a+(k+1) by omega))
    simpa [Nat.cast_succ, add_assoc] using Order.add_one_le_of_lt h

/-- The cap must be at least a full ω past the first root's final pin, not
merely past each pin of any one coded copy. No raw ranks enter the proof. -/
theorem cap_lower_bound (θ : ℕ → Ordinal.{0}) (mono : StrictMono θ)
    (cap : Ordinal.{0})
    (h : ∀ m, θ (topName (succPat (2^(m+1)))) < cap) :
    θ 4 + Ordinal.omega0 ≤ cap := by
  have e : (⨆ n : ℕ, θ 4 + (n : Ordinal.{0})) = θ 4 + Ordinal.omega0 := by
    rw [← Ordinal.iSup_natCast.{0}, (Ordinal.isNormal_add_right (θ 4)).map_iSup
      Ordinal.bddAbove_of_small]
  rw [← e]
  apply Ordinal.iSup_le
  intro k
  have hp : k+1 < (2:ℕ)^(k+1) := Nat.lt_two_pow_self
  have hk : 4+k ≤ 2^(k+1)+3 := by omega
  have hh := h k
  rw [topName_succPat] at hh
  exact ((chart_grows θ mono 4 k).trans ((mono.monotone hk).trans hh.le))

/-- The charts retain the literal pins of the first root (through 4),
and move the newly read parent cap to ω. The next cap is ω+1. -/
noncomputable def limitChart (n : ℕ) : Ordinal.{0} :=
  if n ≤ 4 then n else Ordinal.omega0 + ((n-5 : ℕ) : Ordinal.{0})

theorem limitChart_mono : StrictMono limitChart := by
  intro a b h
  change a < b at h
  unfold limitChart
  by_cases ha : a ≤ 4
  · rw [if_pos ha]
    by_cases hb : b ≤ 4
    · rw [if_pos hb]; exact_mod_cast h
    · rw [if_neg hb]
      exact (Ordinal.natCast_lt_omega0 a).trans_le le_self_add
  · have hb : ¬ b ≤ 4 := by omega
    rw [if_neg ha, if_neg hb, add_lt_add_iff_left]
    have hab : a-5 < b-5 := by omega
    exact_mod_cast hab

theorem charts_agree_on_root_pins {n : ℕ} (h : n ≤ 4) :
    limitChart n = (n : Ordinal.{0}) := if_pos h

theorem literal_chart_calls :
    (∀ n, ((topName (succPat n) : ℕ) : Ordinal.{0}) < topName (succPat (n+1)) ∧
      rawStep (succPat (n+1)) 0 = some (succPat n)) ∧
    (∀ m, ((topName (succPat (2^(m+1))) : ℕ) : Ordinal.{0}) < limitChart (topName firstLimit) ∧
      rawStep firstLimit m = some (succPat (2^(m+1)))) ∧
    (limitChart (topName firstLimit) < limitChart (topName AppTopLimit.afterFirstLimit) ∧
      rawStep AppTopLimit.afterFirstLimit 0 = some firstLimit) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    refine ⟨?_, successor_call n⟩
    simp only [topName_succPat]
    exact_mod_cast (show n+3 < n+1+3 by omega)
  · intro m
    refine ⟨?_, firstLimit_child m⟩
    rw [first_top]
    simp [limitChart, Ordinal.natCast_lt_omega0]
  · exact ⟨limitChart_mono (by rw [first_top, next_top]; decide), AppTopLimit.after_limit_call⟩

/-- Sharp for the natural root chart. The next root after the limit does
not require a new chart or a new operation. -/
theorem chart_exact_caps :
    limitChart (topName firstLimit) = Ordinal.omega0 ∧
    limitChart (topName AppTopLimit.afterFirstLimit) = Ordinal.omega0 + 1 := by
  rw [first_top, next_top]
  norm_num [limitChart]

end LogicUnity.CrossRepo.AppTopChart

#print axioms LogicUnity.CrossRepo.AppTopChart.no_global_chart
#print axioms LogicUnity.CrossRepo.AppTopChart.cap_lower_bound
#print axioms LogicUnity.CrossRepo.AppTopChart.limitChart_mono
#print axioms LogicUnity.CrossRepo.AppTopChart.literal_chart_calls
#print axioms LogicUnity.CrossRepo.AppTopChart.chart_exact_caps
#print axioms LogicUnity.CrossRepo.AppTopChart.wrong_order_if_glued_at_five
