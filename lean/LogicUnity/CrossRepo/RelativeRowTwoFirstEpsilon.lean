import LogicUnity.CrossRepo.RelativeRowTwoSmallIntervals
import LogicUnity.CrossRepo.RelativeKappaWallRecurrence

/-! # The row-two skeleton at the first relative epsilon index

For an additively indecomposable `ρ` and the first relative epsilon index `ε` (every `ξ < ε`
satisfies link 2's `BelowRelEps ρ ξ`), link 2 (`RelativeKappaWallRecurrence.master_below_relEps`)
supplies a witnessed point `max₁(κ^ρ_ξ)` for every `ξ < ε`.  These are cofinal below `κ^ρ_ε`, so
Theorem 8.1 holds at `κ^ρ_ε` (`RelativeRowTwoSmallIntervals`) and the component of `κ^ρ_ε` has the
full row-two skeleton of `RelativeRowTwoSkeleton` (`firstRelEps_blockLaws`).

Hypotheses left standing: the reach `L` of `κ^ρ_ε` is bounded, and `κ^ρ_ε + κ^ρ_ε ≤ L`
(Carlson's Corollary 7.4 for an epsilon index above `ρ`; only used for `κ ≤₁ κ + κ`). -/

namespace LogicUnity.CrossRepo.RelativeRowTwoFirstEpsilon

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2)
open RnKappaIndex (Min1 IsLh)
open RnCarlson2016Part1Sec2 (AddIndec)
open LogicUnity.CrossRepo.RelativeKappaWallRecurrence (HasRelKappa relKappa relLh BelowRelEps
  relKappa_min1 hasRelKappa_of_lt relKappa_strictMono relKappa_le_relLh relLh_lt_relKappa_of_lt
  relKappa_limit relKappa_dvd_iff boundedReach_of_lt_hasRelKappa master_below_relEps
  relKappa_zero)
open LogicUnity.CrossRepo.RelativeRowTwoSkeleton (RelBlockLaws)
open LogicUnity.CrossRepo.RelativeRowTwoSmallIntervals (RelWitness blockLaws_of_witnesses)

/-- Below the first relative epsilon index, the reaches `max₁(κ^ρ_ξ)` are witnessed and cofinal
below `κ^ρ_ε`. -/
theorem witnesses_below_first_relEps {ρ ε : O} (hρ : AddIndec ρ) (lim : Order.IsSuccLimit ε)
    (below : ∀ ξ < ε, BelowRelEps ρ ξ) (hk : HasRelKappa ρ ε) :
    ∀ γ < relKappa ρ ε, ∃ w, γ < w ∧ w < relKappa ρ ε ∧ RelWitness ρ w := by
  intro γ hγ
  have hb : ∀ η < ε, HasRelKappa ρ η := fun η h => hasRelKappa_of_lt hk h
  rw [relKappa_limit lim hb] at hγ
  have bdd : BddAbove (Set.range fun η : Set.Iio ε => relKappa ρ η.1) :=
    ⟨relKappa ρ ε, by rintro _ ⟨η, rfl⟩; exact (relKappa_strictMono hk η.2).le⟩
  haveI : Nonempty (Set.Iio ε) := ⟨⟨0, lim.bot_lt⟩⟩
  obtain ⟨⟨η, hη⟩, hγη⟩ := (lt_ciSup_iff bdd).1 hγ
  refine ⟨relLh ρ (relKappa ρ η), ?_, relLh_lt_relKappa_of_lt hρ.1 hk hη, ?_⟩
  · exact hγη.trans_le (relKappa_le_relLh hρ.1 (boundedReach_of_lt_hasRelKappa hk hη))
  · exact (master_below_relEps hρ η (below η hη)).2.2.1

/-- **The row-two skeleton of the first long relative component.**  `κ := κ^ρ_ε` at the first
relative epsilon index `ε` (with `ρ ∣ ε`), reach `L`, `κ + κ ≤ L`: all of
`RelativeRowTwoSkeleton` applies to `[κ, L]`. -/
theorem firstRelEps_blockLaws {ρ ε L : O} (hρ : AddIndec ρ) (lim : Order.IsSuccLimit ε)
    (below : ∀ ξ < ε, BelowRelEps ρ ξ) (εd : ρ ∣ ε) (hk : HasRelKappa ρ ε)
    (R : IsLh (rel1 ρ) (relKappa ρ ε) L) (dbl : relKappa ρ ε + relKappa ρ ε ≤ L) :
    RelBlockLaws ρ (relKappa ρ ε) L := by
  have rk : ρ ∣ relKappa ρ ε := (relKappa_dvd_iff hρ ε hk).2 εd
  have kp : 0 < relKappa ρ ε := by
    have := relKappa_strictMono hk (show (0 : O) < ε from lim.bot_lt)
    rwa [relKappa_zero] at this
  exact blockLaws_of_witnesses hρ.1 rk kp (relKappa_min1 hk) R dbl
    (witnesses_below_first_relEps hρ lim below hk)

end LogicUnity.CrossRepo.RelativeRowTwoFirstEpsilon

#print axioms LogicUnity.CrossRepo.RelativeRowTwoFirstEpsilon.witnesses_below_first_relEps
#print axioms LogicUnity.CrossRepo.RelativeRowTwoFirstEpsilon.firstRelEps_blockLaws
