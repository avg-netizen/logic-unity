import LogicUnity.CrossRepo.JointPinsClosureWallLimit
import LogicUnity.CrossRepo.JointPinsParamClosureEquiv

namespace LogicUnity.CrossRepo.DotEClosurePrincipalDesert

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsNoMovingPrefixShift
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsClosureWallLimit
open LogicUnity.CrossRepo.RoadClosureETwoPins
open LogicUnity.CrossRepo.RoadClosureEWalls
open scoped Ordinal

abbrev O := Ordinal.{0}
noncomputable abbrev S : O := (iterCore ordinal_omegaRegular 1).1
noncomputable abbrev C : O := coreLimit ordinal_omegaRegular

theorem wall_absorb_stage {p : O} (W : Wall p) (pS : p < S) : (p+1)+S=S :=
  add_stageOne_eq_of_shiftIsoE_and_E1 pS (wall_shift W) (W.param ordinal_omegaRegular pS le_rfl)

/-- Any wall successor below the desert is absorbed by the desert itself.
The upper bound uses stage-one absorption, so the translated wall is still
inside the desert rather than beyond it. -/
theorem desert_absorbs_wall {l p : O} (lS : l < S)
    (cof : ∀ e < l, ∃ w, e≤w ∧ w<l ∧ Wall w)
    (none : ∀ t < S, l≤t → ¬ Wall t)
    (pl : p<l) (W : Wall p) : (p+1)+l=l := by
  have dl : p+1 ≤ l := Order.add_one_le_of_lt pl
  have ds := wall_absorb_stage W (pl.trans lS)
  refine le_antisymm ?_ le_add_self
  by_contra h
  have hlt : l < (p+1)+l := lt_of_not_ge h
  let q := l-(p+1)
  have eq : (p+1)+q=l := Ordinal.add_sub_cancel_of_le dl
  have ql : q<l := by
    rw [← add_lt_add_iff_left (p+1), eq]
    exact hlt
  obtain ⟨w,qw,wl,Ww⟩ := cof q ql
  have hw : Wall ((p+1)+w) := (wall_add W).2 Ww
  have lw : l ≤ (p+1)+w := by rw [← eq]; exact add_le_add_right qw _
  have ws : (p+1)+w<S := by
    rw [← ds]; exact add_lt_add_right (wl.trans lS) _
  exact none _ ws lw hw

theorem desert_principal {l : O} (lS:l<S)
    (cof : ∀ e < l, ∃ w, e≤w ∧ w<l ∧ Wall w)
    (none : ∀ t < S, l≤t → ¬ Wall t) :
    ∀ a<l, a+l=l := by
  intro a ha
  obtain ⟨p,ap,pl,W⟩ := cof a ha
  refine le_antisymm ?_ le_add_self
  calc
    a+l ≤ (p+1)+l := add_le_add_left (ap.trans (lt_add_one p).le) l
    _ = l := desert_absorbs_wall lS cof none pl W

theorem principal_power {l : O} (pos : 0<l) (absorb : ∀ a<l, a+l=l) :
    ∃ γ : O, l=ω^γ := by
  have hp_add : ∀ a<l, ∀ b<l, a+b<l := by
    intro a ha b hb
    have h : a+b<a+l := add_lt_add_right hb a
    rwa [absorb a ha] at h
  let γ := Ordinal.log ω l
  have hle : ω^γ ≤ l := Ordinal.opow_log_le_self ω pos.ne'
  have hlt : l < ω^(γ+1) := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 l
  refine ⟨γ,le_antisymm ?_ hle⟩
  by_contra hnot
  have hpow : ω^γ<l := not_le.mp hnot
  have hm : ∀ n : ℕ, ω^γ*(n:O)<l := by
    intro n
    induction n with
    | zero => simpa using pos
    | succ n ih =>
      rw [Nat.cast_succ,mul_add_one]
      exact hp_add _ ih _ hpow
  have hs : ω^γ*ω≤l := by
    rw [show ω ^ γ * ω = ω ^ γ * (⨆ n : ℕ, (n : O)) by rw [Ordinal.iSup_natCast], Ordinal.mul_iSup]
    exact ciSup_le fun n => (hm n).le
  rw [← Ordinal.opow_add_one] at hs
  exact hlt.not_ge hs

/-- Every shift supplied by a wall below the desert also fixes the least
failing parameter. Consequently every smaller ordinal (not just shifts) is
absorbed by that parameter. -/
theorem desert_absorbed_by_fail (gap : S<C) {l : O} (lS:l<S)
    (cof : ∀ e < l, ∃ w, e≤w ∧ w<l ∧ Wall w) :
    ∀ a<l, a+leastFailParam ordinal_omegaRegular gap =
      leastFailParam ordinal_omegaRegular gap := by
  intro a ha
  obtain ⟨p,ap,pl,W⟩ := cof a ha
  have hh := add_leastFailParam_eq_of_shiftIsoE gap (wall_shift W)
    (wall_absorb_stage W (pl.trans lS))
  refine le_antisymm ?_ le_add_self
  calc
    _ ≤ (p+1)+leastFailParam ordinal_omegaRegular gap :=
      add_le_add_left (ap.trans (lt_add_one p).le) _
    _ = _ := hh

/-- Every global wall lies below stage one, not merely below the first core.
The fixed bottom pin reflects to all larger roofs, so its responses forbid any
guard at or above stage one. -/
theorem wall_lt_stage {p : O} (W : Wall p) : p < S := by
  by_contra h
  have sp : S ≤ p := le_of_not_gt h
  obtain ⟨b,pb⟩ := exists_gt p
  have r := fixedParam_stageOne_bot ordinal_omegaRegular b (sp.trans pb.le)
  exact (W.split r pb).1.not_ge sp

/-- A least global wall desert exists independently of a strict stage/core gap. -/
theorem global_desert : ∃ l : O, l≤S ∧
    (∀ e<l, ∃ w,e≤w ∧ w<l ∧ Wall w) ∧
    (∀ t,l≤t → ¬ Wall t) := by
  classical
  have ex : ∃ a : O, ∀ t,a≤t → ¬ Wall t :=
    ⟨S,fun _ h W => (wall_lt_stage W).not_ge h⟩
  obtain ⟨l,des,least⟩ :=
    (wellFounded_lt : WellFounded ((·<·) : O→O→Prop)).has_min _ ex
  refine ⟨l,le_of_not_gt fun h => least S (fun _ h W => (wall_lt_stage W).not_ge h) h,?_,des⟩
  intro e el
  by_contra h
  push Not at h
  exact least e (fun w ew => (lt_or_ge w l).elim (h w ew) (des w)) el

/-- Shift periodicity plus global boundedness forces the supremum of walls to
be a single power of omega, even without assuming a stage/core gap. -/
theorem global_desert_absorb {l : O}
    (cof : ∀ e<l, ∃ w,e≤w ∧ w<l ∧ Wall w)
    (none : ∀ t,l≤t → ¬ Wall t) :
    ∀ a<l, a+l=l := by
  intro a ha
  obtain ⟨p,ap,pl,W⟩ := cof a ha
  have dabs : (p+1)+l=l := by
    refine le_antisymm ?_ le_add_self
    by_contra h
    have hlt : l < (p+1)+l := lt_of_not_ge h
    let q := l-(p+1)
    have eq : (p+1)+q=l := Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt pl)
    have ql : q<l := by
      rw [← add_lt_add_iff_left (p+1),eq]
      exact hlt
    obtain ⟨w,qw,wl,Ww⟩ := cof q ql
    have hw : Wall ((p+1)+w) := (wall_add W).2 Ww
    exact none _ (by rw [←eq]; exact add_le_add_right qw _) hw
  refine le_antisymm ?_ le_add_self
  calc
    a+l ≤ (p+1)+l := add_le_add_left (ap.trans (lt_add_one p).le) l
    _ = l := dabs

theorem global_desert_power : ∃ l γ : O, l≤S ∧ l=ω^γ ∧
    (∀ e<l, ∃ w,e≤w ∧ w<l ∧ Wall w) ∧
    (∀ t,l≤t → ¬ Wall t) := by
  obtain ⟨l,lS,cof,des⟩ := global_desert
  have pos : (0:O)<l := by
    have w := wall_eps0_mul_omega_add_two
    exact lt_of_le_of_lt zero_le (lt_of_not_ge fun h => des _ h w)
  obtain ⟨γ,hγ⟩ := principal_power pos (global_desert_absorb cof des)
  exact ⟨l,γ,lS,hγ,cof,des⟩

#print axioms wall_lt_stage
#print axioms global_desert
#print axioms global_desert_absorb
#print axioms global_desert_power
#print axioms wall_absorb_stage
#print axioms desert_absorbs_wall
#print axioms desert_principal
#print axioms principal_power
#print axioms desert_absorbed_by_fail
end LogicUnity.CrossRepo.DotEClosurePrincipalDesert
