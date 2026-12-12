import LogicUnity.CrossRepo.SuccessorTowerAllFinite

/-! The finite successor exponents above omega times two are
now uniform, so their exact range intersection calibrates
the next whole omega band. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def tripleOmegaRange : O→O := derivFamily finiteSuccessorRanges

theorem triple_omega_range_iff (hR : presents (·≤1) true R) {a : O} :
    a∈Set.range tripleOmegaRange ↔ ∀ i,a∈Set.range (finiteSuccessorRanges i) := by
  rw [tripleOmegaRange,mem_range_derivFamily (fun i=>(finiteSuccessorRanges_base hR i).1.normal)]
  constructor
  · intro H i
    exact ⟨a,H i⟩
  · intro H i
    obtain ⟨k,rfl⟩ := H (i+1)
    exact finite_successor_ranges_next_fixes hR i k

theorem triple_omega_power_iff (hR : presents (·≤1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (a^(ω*3)) ↔ a∈Set.range tripleOmegaRange := by
  rw [triple_omega_range_iff hR]
  let M := (isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).comp
    (isNormal_add_right ((ω:O)*2))
  have eq : (ω:O)*3=ω*2+ω := by rw [show (3:O)=2+1 by norm_num,mul_add,mul_one]
  have span (n : ℕ) : multipleSuccessorPower a 2 (n+2)<a^(ω*3) := by
    have H := M.strictMono (natCast_lt_omega0 (n+2))
    simpa only [multipleSuccessorPower,Nat.cast_two,Function.comp_apply,eq] using H
  constructor
  · intro reach n
    have lo := epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) (n+2)
    exact (every_finite_successor_exponent_iff hR n ea).mp
      (rowOne_between hR le_rfl lo.le (span n).le reach)
  · intro H
    have L := M.map_isSuccLimit isSuccLimit_omega0
    have A : a<a^(ω*3) := by
      simpa only [omegaMultiplePower,Nat.cast_three] using
        omegaMultiplePower_gt_source ea (by decide : 0<(3:ℕ))
    rw [eq]
    apply rowOne_right_at_limit hR le_rfl (show a<a^(ω*2+ω) from eq ▸ A)
      (fun _ t=>L.isSuccPrelimit.lt_iff_exists_lt.mp t)
    intro y ay yu
    obtain ⟨v,vw,yv⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp yu
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp vw
    have N : (n:O)≤((n+2:ℕ):O) := Nat.cast_le.mpr (by omega)
    have Z := yv.le.trans (M.monotone N)
    exact rowOne_between hR le_rfl ay
      (by simpa only [multipleSuccessorPower,Nat.cast_two,Function.comp_apply] using Z)
      ((every_finite_successor_exponent_iff hR n ea).mpr (H n))

noncomputable def tripleOmegaMinimum : O := tripleOmegaRange 0

theorem tripleOmegaRange_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(tripleOmegaRange i)=tripleOmegaRange i := by
  obtain ⟨k,e⟩ := (triple_omega_range_iff hR).mp
    (show tripleOmegaRange i∈Set.range tripleOmegaRange from ⟨i,rfl⟩) 0
  exact e ▸ (finiteSuccessorRanges_base hR 0).2 k

theorem tripleOmegaMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (a^(ω*3))} tripleOmegaMinimum := by
  have ea := tripleOmegaRange_eps hR 0
  refine ⟨⟨ea,(triple_omega_power_iff hR ea).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro b ⟨eb,h⟩
  obtain ⟨i,rfl⟩ := (triple_omega_power_iff hR eb).mp h
  exact (isNormal_derivFamily _).monotone zero_le

theorem finite_successor_minimum_lt_tripleOmega (hR : presents (·≤1) true R) (i : ℕ) :
    finiteSuccessorRanges i 0<tripleOmegaMinimum := by
  have H := (mem_range_derivFamily (fun i=>(finiteSuccessorRanges_base hR i).1.normal)).mp
    (show tripleOmegaMinimum∈Set.range (derivFamily finiteSuccessorRanges) from ⟨0,rfl⟩)
  exact ((finiteSuccessorRanges_base hR i).1.normal.strictMono
    (epsilon_pos (tripleOmegaRange_eps hR 0))).trans_eq (H i)

theorem tripleOmegaMinimum_le_of_iv6 {a : O} (ha : iv6 a) : tripleOmegaMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ea,b,nb,reach⟩ := h.1 1
  have A := omegaMultiplePower_gt_source ea (by decide : 0<(3:ℕ))
  have B := omegaMultiplePower_lt_epsilon ea nb.1.1 nb.1.2 3
  exact (tripleOmegaMinimum_least hR).2 ⟨ea,by
    simpa only [omegaMultiplePower,Nat.cast_three] using
      rowOne_between hR le_rfl A.le B.le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.triple_omega_power_iff
#print axioms LogicUnity.CrossRepo.finite_successor_minimum_lt_tripleOmega
#print axioms LogicUnity.CrossRepo.tripleOmegaMinimum_le_of_iv6
