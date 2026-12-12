import LogicUnity.CrossRepo.AnchoredUpperBandCarryAbove

/-! The next omega-multiple boundary while holding a calibrated
outer anchor fixed. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4
open scoped Ordinal Classical

private abbrev O := Ordinal.{0}
variable {R : Rows}

theorem anchored_finite_omega_power_above (hR : presents (·≤1) true R)
    {A : O→O} {p : O} (lo : ∀ {a : O}, (ω:O)^a=a → a≤A a)
    (seed : HasAnchoredUpperCarryAbove R A p 0)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i, (ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → p<a → (R 1 a (A a) ↔ a∈Set.range f))
    (n : ℕ) {a : O} (ea : (ω:O)^a=a) (pa : p<a) :
    R 1 a (A a+higherOmegaPower a n) ↔ a∈Set.range (finiteOmegaCarry n f) := by
  have H := anchored_upper_band_carry_above hR lo seed n [] hf fe
    (fun {b} eb fb=>by simpa only [UpperBand.eval_nil,add_zero] using base eb ((le_max_right _ _).trans_lt fb))
    ea (by simpa [UpperBand.floor] using pa)
  simpa only [UpperBand.eval_nil,add_zero] using H

theorem anchored_double_omega_power_above (hR : presents (·≤1) true R)
    {A : O→O} {p : O} (lo : ∀ {a : O}, (ω:O)^a=a → a≤A a)
    (seed : HasAnchoredUpperCarryAbove R A p 0)
    {f : O→O} (hf : EpsilonBase f) (fe : ∀ i, (ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → p<a → (R 1 a (A a) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (pa : p<a) :
    R 1 a (A a+a^(ω*2)) ↔ a∈Set.range (anchoredDoubleOmegaRange f) := by
  let M := (isNormal_add_right (A a)).comp
    ((isNormal_opow (one_lt_omega0.trans (omega_lt_of_epsilon ea))).comp
      (isNormal_add_right (ω:O)))
  have eq : (ω:O)*2=ω+ω := by rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
  rw [eq,anchoredDoubleOmegaRange_iff hf]
  have mon (n : ℕ) : A a+higherOmegaPower a n<A a+a^(ω+ω) := by
    have H := M.strictMono (natCast_lt_omega0 n)
    simpa only [higherOmegaPower,Function.comp_apply] using H
  constructor
  · intro reach n
    exact (anchored_finite_omega_power_above hR lo seed hf fe base n ea pa).mp
      (rowOne_between hR le_rfl ((lo ea).trans le_self_add) (mon n).le reach)
  · intro all
    have above : a<A a+a^(ω+ω) := ((lo ea).trans le_self_add).trans_lt (mon 0)
    have L := M.map_isSuccLimit isSuccLimit_omega0
    apply rowOne_right_at_limit hR le_rfl above (fun _ h=>L.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro x ax xu
    obtain ⟨v,vω,xv⟩ := (M.lt_iff_exists_lt isSuccLimit_omega0).mp xu
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp vω
    exact rowOne_between hR le_rfl ax xv.le
      ((anchored_finite_omega_power_above hR lo seed hf fe base n ea pa).mpr (all n))

/-- A proper coefficient below the base does not disturb the next
double-omega carry; the protected leading power stays fixed. -/
theorem anchored_double_omega_successor_coefficient (hR : presents (·≤1) true R)
    {j : ℕ} (jp : 0<j) {c : O} (cp : 0<c) {f : O→O}
    (hf : EpsilonBase f) (fe : ∀ i, (ω:O)^f i=f i)
    (base : ∀ {a : O}, (ω:O)^a=a → c<a →
      (R 1 a (multipleSuccessorPower a 2 j+a^(ω*2)*c) ↔ a∈Set.range f))
    {a : O} (ea : (ω:O)^a=a) (ca : c<a) :
    R 1 a (multipleSuccessorPower a 2 j+a^(ω*2)*(c+1)) ↔
      a∈Set.range (anchoredDoubleOmegaRange f) := by
  have T (a : O) : omegaMultiplePower a 2=a^(ω*2) := by
    simp [omegaMultiplePower]
  have H := anchored_double_omega_power_above hR
    (A:=fun a=>multipleSuccessorPower a 2 j+omegaMultiplePower a 2*c)
    (fun ea=>(epsilon_lt_multipleSuccessorPower ea (by decide : 0<(2:ℕ)) j).le.trans le_self_add)
    (own_multiple_successor_upper_band_carry hR (by decide) jp cp 0)
    hf fe (fun {b} eb cb=>by simpa only [T] using base eb cb) ea ca
  simpa only [T,mul_add,mul_one,add_assoc] using H

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.anchored_double_omega_successor_coefficient
