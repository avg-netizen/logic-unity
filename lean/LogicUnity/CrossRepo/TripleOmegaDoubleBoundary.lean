import LogicUnity.CrossRepo.OmegaMultipleSuccessorTail

/-! After running through every finite double-omega successor behind
the whole third omega band, take the exact common fixed-point range.
The result is two copies of the third omega power, not a new exponent. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows}

noncomputable def omegaMultipleTailLimitRange (f : O→O) : O→O :=
  derivFamily (omegaMultipleSuccessorTailRange f)

theorem omega_multiple_tail_limit_range {f : O→O} (hf : EpsilonBase f) {a : O} :
    a∈Set.range (omegaMultipleTailLimitRange f) ↔ ∀ i,a∈Set.range (omegaMultipleSuccessorTailRange f i) := by
  rw [omegaMultipleTailLimitRange,mem_range_derivFamily (fun i=>(omegaMultipleSuccessorTailRange_base hf i).1.normal)]
  constructor
  · intro H i
    exact ⟨a,H i⟩
  · intro H i
    obtain ⟨j,rfl⟩ := H (i+1)
    exact omegaMultipleSuccessorTailRange_next_fixes hf i j

theorem omega_multiple_plus_triple (hR : presents (·≤1) true R) {k : ℕ} (kp : 3≤k) {q : O} (qp : 0<q)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ j,(ω:O)^(f j)=f j)
    (base : ∀ {x : O}, (ω:O)^x=x → q<x → (R 1 x (omegaMultiplePower x k*q) ↔ x∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (qa : q<a) :
    R 1 a (omegaMultiplePower a k*q+omegaMultiplePower a 3) ↔
      a∈Set.range (omegaMultipleTailLimitRange f) := by
  rw [omega_multiple_tail_limit_range hf]
  let H := omegaMultiplePower a k*q
  let M := (isNormal_add_right H).comp ((isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).comp
    (isNormal_add_right ((ω:O)*2)))
  have eq : (ω:O)*3=ω*2+ω := by rw [show (3:O)=2+1 by norm_num,mul_add,mul_one]
  have L : a<H := (omegaMultiplePower_gt_source ea (by omega : 0<k)).trans_le (scale_multiple_base_le k qp)
  have span (n : ℕ) : H+multipleSuccessorPower a 2 (n+2)<H+omegaMultiplePower a 3 := by
    have H := M.strictMono (natCast_lt_omega0 (n+2))
    simpa only [multipleSuccessorPower,omegaMultiplePower,Nat.cast_two,Nat.cast_ofNat,Function.comp_apply,eq] using H
  constructor
  · intro reach n
    exact (omega_multiple_plus_successor_exponent hR kp qp hf fe base n ea qa).mp
      (rowOne_between hR le_rfl (L.le.trans le_self_add) (span n).le reach)
  · intro all
    have re : H+omegaMultiplePower a 3=H+a^(ω*2+ω) := by
      simp only [omegaMultiplePower,Nat.cast_ofNat,eq]
    change R 1 a (H+omegaMultiplePower a 3)
    rw [re]
    have lim := M.map_isSuccLimit isSuccLimit_omega0
    apply rowOne_right_at_limit hR le_rfl (L.trans_le le_self_add)
      (fun _ t=>lim.isSuccPrelimit.lt_iff_exists_lt.mp t)
    intro y ay yu
    obtain ⟨v,vw,yv⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp yu
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp vw
    have N : (n:O)≤((n+2:ℕ):O) := Nat.cast_le.mpr (by omega)
    have Z := yv.le.trans (M.monotone N)
    exact rowOne_between hR le_rfl ay
      (by simpa only [multipleSuccessorPower,Nat.cast_two,Function.comp_apply] using Z)
      ((omega_multiple_plus_successor_exponent hR kp qp hf fe base n ea qa).mpr (all n))

noncomputable def tripleOmegaDoubleRange : O→O := omegaMultipleTailLimitRange tripleOmegaRange

theorem triple_omega_double_iff (hR : presents (·≤1) true R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (omegaMultiplePower a 3+omegaMultiplePower a 3) ↔ a∈Set.range tripleOmegaDoubleRange :=
  by
    have H := omega_multiple_plus_triple hR (k:=3) (q:=1) (by decide) zero_lt_one
      (tripleOmegaRange_base hR) (tripleOmegaRange_eps hR)
      (fun {_} ex _=>by simpa only [mul_one,omegaMultiplePower,Nat.cast_ofNat] using triple_omega_power_iff hR ex)
      ea (one_lt_omega0.trans (omega_lt_of_epsilon ea))
    simpa only [mul_one,tripleOmegaDoubleRange] using H

theorem tripleOmegaDoubleRange_eps (hR : presents (·≤1) true R) (i : O) :
    (ω:O)^(tripleOmegaDoubleRange i)=tripleOmegaDoubleRange i := by
  obtain ⟨j,e⟩ := (omega_multiple_tail_limit_range (tripleOmegaRange_base hR)).mp
    (show tripleOmegaDoubleRange i∈Set.range (omegaMultipleTailLimitRange tripleOmegaRange) from ⟨i,rfl⟩) 0
  exact e ▸ (omegaMultipleSuccessorTailRange_base (tripleOmegaRange_base hR) 0).2 j

noncomputable def tripleOmegaDoubleMinimum : O := tripleOmegaDoubleRange 0

theorem tripleOmegaDoubleMinimum_least (hR : presents (·≤1) true R) :
    IsLeast {a : O | (ω:O)^a=a ∧ R 1 a (omegaMultiplePower a 3+omegaMultiplePower a 3)}
      tripleOmegaDoubleMinimum := by
  have E := tripleOmegaDoubleRange_eps hR 0
  refine ⟨⟨E,(triple_omega_double_iff hR E).mpr ⟨0,rfl⟩⟩,?_⟩
  rintro a ⟨ea,r⟩
  obtain ⟨i,rfl⟩ := (triple_omega_double_iff hR ea).mp r
  exact (isNormal_derivFamily _).monotone zero_le

theorem tripleOmegaLowerMinimum_lt_double (hR : presents (·≤1) true R) :
    tripleOmegaLowerMinimum<tripleOmegaDoubleMinimum := by
  obtain ⟨i,E⟩ := (omega_multiple_tail_limit_range (tripleOmegaRange_base hR)).mp
    (show tripleOmegaDoubleMinimum∈Set.range (omegaMultipleTailLimitRange tripleOmegaRange) from ⟨0,rfl⟩) 0
  obtain ⟨B,F⟩ := lowerOmegaLimitRange_base (tripleOmegaRange_base hR)
  let g := anchorCountCarry (lowerOmegaLimitRange tripleOmegaRange)
  have H : g (heldScalarDiagonal g i)=heldScalarDiagonal g i :=
    heldScalarDiagonal_diagonal.2 (anchorCountCarry_base_of_base B F).normal
      (anchorCountCarry_base_of_base B F).positive i
  change heldScalarDiagonal g i=tripleOmegaDoubleMinimum at E
  rw [E] at H
  have L := anchorCountCarry_diagonal.2 B.normal B.positive tripleOmegaDoubleMinimum
  change lowerOmegaLimitRange tripleOmegaRange (g tripleOmegaDoubleMinimum)=g tripleOmegaDoubleMinimum at L
  rw [H] at L
  exact (B.normal.strictMono (epsilon_pos (tripleOmegaDoubleRange_eps hR 0))).trans_eq L

theorem tripleOmegaDoubleMinimum_le_of_iv6 {a : O} (ha : iv6 a) :
    tripleOmegaDoubleMinimum≤a := by
  obtain ⟨R,hR,h⟩ := ha
  obtain ⟨ea,b,nb,reach⟩ := h.1 1
  have P : IsPrincipal (·+·) b := nb.1.1 ▸ isPrincipal_add_omega0_opow _
  have B := omegaMultiplePower_lt_epsilon ea nb.1.1 nb.1.2 3
  exact (tripleOmegaDoubleMinimum_least hR).2 ⟨ea,
    rowOne_between hR le_rfl ((omegaMultiplePower_gt_source ea (by decide : 0<(3:ℕ))).le.trans le_self_add)
      (P B B).le reach⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.triple_omega_double_iff
#print axioms LogicUnity.CrossRepo.tripleOmegaLowerMinimum_lt_double
#print axioms LogicUnity.CrossRepo.tripleOmegaDoubleMinimum_le_of_iv6
