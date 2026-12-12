import LogicUnity.CrossRepo.DoubleOmegaAnchorFiniteCarry
import LogicUnity.CrossRepo.CompoundOmegaCoefficientRange

/-! Close the increasing family of exact finite powers at the
first omega-exponent tail after the two anchors. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

private noncomputable abbrev seed := twoAnchorSourcesRange 0

private theorem seed_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(seed i)=seed i := (two_anchor_sources_endpoint hR 0).eps i

private theorem seed_base (hR : presents (·≤1) true R) : EpsilonBase seed :=
  ⟨(two_anchor_sources_endpoint hR 0).normal,epsilon_pos (seed_eps hR 0),
    fun i h=>h ▸ seed_eps hR i⟩

private theorem seed_admits (hR : presents (·≤1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopies 2 a) ↔ a∈Set.range seed := by
  simpa [doubleOmegaCopiesSource] using (two_anchor_sources_endpoint hR 0).base ea (epsilon_pos ea)

theorem two_anchor_pure_power_iff (hR : presents (·≤1) true R) {a : O}
    (ea : (ω:O)^a=a) (d : ℕ) :
    R 1 a (doubleOmegaCopies 2 a+nestedPower a d) ↔ Sd d seed a=a := by
  have hs := seed_base hR
  have eps (u i : O) : (ω:O)^(veblenWith seed (0+u) i)=veblenWith seed (0+u) i := by
    rw [zero_add]
    obtain rfl|up := eq_zero_or_pos u
    · rw [veblenWith_zero]
      exact seed_eps hR i
    · have e := veblenWith_veblenWith_of_lt hs.normal up i
      rw [veblenWith_zero] at e
      exact hs.epsilon _ e
  have J := PowerContext.twoAnchorCarry hR d (PowerContext.hole d) hs
    (Or.inl (show (0:O)=0 from rfl)) eps
    (fun {x} ex _=>by
      rw [veblenWith_zero]
      simpa [PowerContext.twoAnchorTop,PowerContext.prefix] using seed_admits hR ex)
    ea (epsilon_pos ea)
  simpa [PowerContext.twoAnchorTop,PowerContext.prefix] using J

noncomputable def twoAnchorOmegaTailRange : O→O := omegaCarryRange seed

theorem two_anchor_omega_tail_iff (hR : presents (·≤1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (doubleOmegaCopies 2 a+a^ω) ↔ a∈Set.range twoAnchorOmegaTailRange := by
  have lo : a≤doubleOmegaCopies 2 a := by
    have A := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) 1
    have E : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
      simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
    rw [E]
    exact A.le.trans le_self_add
  exact (higher_omega_tail_boundary_from_finite hR ea lo
    (two_anchor_pure_power_iff hR ea)).trans (omegaCarryRange_iff (seed_base hR) a).symm

theorem twoAnchorOmegaTailRange_epsilon (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(twoAnchorOmegaTailRange i)=twoAnchorOmegaTailRange i :=
  (omegaCarryRange_epsilonBase (seed_base hR)).2 i

noncomputable def twoAnchorOmegaTailMinimum : O := twoAnchorOmegaTailRange 0

theorem twoAnchorOmegaTailMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (doubleOmegaCopies 2 a+a^ω)}
      twoAnchorOmegaTailMinimum := by
  have ea := twoAnchorOmegaTailRange_epsilon hR 0
  refine ⟨⟨ea,(two_anchor_omega_tail_iff hR ea).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro b ⟨eb,reach⟩
  obtain ⟨i,rfl⟩ := (two_anchor_omega_tail_iff hR eb).mp reach
  exact (omegaCarryRange_epsilonBase (seed_base hR)).1.normal.monotone zero_le

theorem twoAnchorOmegaTailMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    twoAnchorOmegaTailMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ep,b,nb,reach⟩ := h.1 1
  have eb : (ω:O)^b=b := nb.1.1
  have ab : a<b := nb.1.2
  have principal : IsPrincipal (·+·) b := eb ▸ isPrincipal_add_omega0_opow _
  have A : doubleOmegaAnchor a<b :=
    (multipleSuccessorPower_lt_next ep 2 1).trans (omegaMultiplePower_lt_epsilon ep eb ab 3)
  have J : a^ω<b := by
    simpa only [omegaMultiplePower,Nat.cast_one,mul_one] using omegaMultiplePower_lt_epsilon ep eb ab 1
  have E : doubleOmegaCopies 2 a=doubleOmegaAnchor a+doubleOmegaAnchor a := by
    simp only [doubleOmegaCopies,Nat.cast_two,show (2:O)=1+1 by norm_num,mul_add,mul_one]
  have high : doubleOmegaCopies 2 a+a^ω<b := by
    rw [E]
    exact principal (principal A A) J
  have lo : a≤doubleOmegaCopies 2 a+a^ω := by
    rw [E]
    exact (epsilon_lt_multipleSuccessorPower ep (by decide : 0<(2:ℕ)) 1).le.trans
      (le_self_add.trans le_self_add)
  exact (twoAnchorOmegaTailMinimum_least hR).2 ⟨ep,rowOne_between hR le_rfl lo high.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.twoAnchorOmegaTailMinimum_le_of_iv6
