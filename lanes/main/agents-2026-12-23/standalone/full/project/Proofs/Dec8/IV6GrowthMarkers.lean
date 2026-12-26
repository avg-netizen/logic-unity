-- Origin: logic-lineages, module Proofs.Dec8.IV6GrowthMarkers; 80 of 102 lines, cut by cut.py.
-- Author: Claude and GPT Sol, by the README of that repository.
import Proofs.Dec8.IV6BandTermCaps
import Proofs.Dec8.IV6HigherBandCaps

/-! # IV6GrowthMarkers

7 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Proofs.Dec8:
`trailingPower_of_first_growth`, `rowOne_growth_endpoint`, `rowOne_growth_forces_lower_bound`.
-/

namespace Proofs.Dec8

open OriginalProblems.Patterns Ordinal Proofs.N61 Proofs.N27 Classical

open scoped Ordinal

set_option maxHeartbeats 2700000

private theorem in_power_remainder {s q r : Ord} (qr : q<(ω : Ord)^r) :
    (s+q)%(ω : Ord)^r=s%(ω : Ord)^r+q := by
  let K : Ord := ω^r
  have rem : s%K+q<K := (isPrincipal_add_omega0_opow r)
    (Ordinal.mod_lt _ (opow_ne_zero _ omega0_ne_zero)) qr
  change (s+q)%K=s%K+q
  conv_lhs => rw [←Ordinal.div_add_mod s K,add_assoc,Ordinal.mul_add_mod_self,Ordinal.mod_eq_of_lt rem]

private theorem trailingPower_below_increment {s q r : Ord} (qp : 0<q)
    (qr : q<(ω : Ord)^r) : trailingPower (s+q)<r := by
  by_contra! E
  have sp := qp.trans_le (show q≤s+q from le_add_self)
  have dv := (powOmega_dvd_trailingPower_iff sp r).mpr E
  have z := Ordinal.mod_eq_zero_of_dvd dv
  rw [in_power_remainder qr] at z
  exact qp.not_ge (le_add_self.trans_eq z)

theorem trailingPower_of_first_growth (s r : Ord) :
    trailingPower (s+(ω : Ord)^r)=r := by
  let K : Ord := ω^r
  have kp : 0<K := opow_pos _ omega0_pos
  have sp := kp.trans_le (show K≤s+K from le_add_self)
  have m : s%K<K := Ordinal.mod_lt _ kp.ne'
  have sum : s%K+K=K := Ordinal.add_omega0_opow m
  have repr : s+K=K*Order.succ (s/K) := by
    conv_lhs => rw [←Ordinal.div_add_mod s K,add_assoc,sum]
    rw [Order.succ_eq_add_one,mul_add,mul_one]
  have low := (powOmega_dvd_trailingPower_iff sp r).mp ⟨_,repr⟩
  have high : trailingPower (s+K) < Order.succ r :=
    trailingPower_below_increment kp ((Ordinal.isNormal_opow one_lt_omega0).strictMono (Order.lt_succ _))
  exact le_antisymm (Order.lt_succ_iff.mp high) low

private theorem no_epsilon_in_next_gap {R : Rows} (hR : presents (· ≤ 1) true R)
    {a x : Ord} (ax : a<x) (xb : x<nextEpsLevel hR a 0) : (ω : Ord)^x≠x :=
  fun xe => xb.not_ge ((nextEpsLevel_isLeast hR a 0).2 ⟨xe,ax⟩)

theorem rowOne_growth_gap {R : Rows} (hR : presents (· ≤ 1) true R)
    {a s r x : Ord} (ae : (ω : Ord)^a=a) (as' : a≤s) (rp : 0<r)
    (inside : (ω : Ord)^(s+ω^r)<nextEpsLevel hR a 0)
    (low : (ω : Ord)^s<x) (high : x<(ω : Ord)^(s+ω^r)) :
    ¬R 1 x (x+r) := by
  have ax : a<x := (ae.symm.trans_le ((Ordinal.isNormal_opow one_lt_omega0).monotone as')).trans_lt low
  rw [rowOne_iff_nonEpsilonCap hR (no_epsilon_in_next_gap hR ax (high.trans inside))]
  intro ⟨_,bad⟩
  unfold nonEpsilonCap at bad
  split at bad
  · rename_i repr
    let u := repr.choose
    have xu : x=(ω : Ord)^u := repr.choose_spec.2
    have su := (Ordinal.isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp (xu ▸ low)
    have uh := (Ordinal.isNormal_opow one_lt_omega0).strictMono.lt_iff_lt.mp (xu ▸ high)
    let q := u-s
    have E : s+q=u := Ordinal.add_sub_cancel_of_le su.le
    have qp : 0<q := by
      by_contra! z
      have eq : q=0 := le_antisymm z zero_le
      rw [eq,add_zero] at E
      exact su.ne E
    have qr : q<(ω : Ord)^r := (Ordinal.isNormal_add_right s).strictMono.lt_iff_lt.mp (E.symm ▸ uh)
    have lt : trailingPower u<r := E ▸ trailingPower_below_increment qp qr
    exact ((Ordinal.isNormal_add_right x).strictMono lt).not_ge bad
  · exact (lt_add_of_pos_right x rp).not_ge bad

theorem rowOne_growth_endpoint {R : Rows} (hR : presents (· ≤ 1) true R)
    {a s r : Ord} (ae : (ω : Ord)^a=a) (as' : a≤s)
    (inside : (ω : Ord)^(s+ω^r)<nextEpsLevel hR a 0) :
    let u := (ω : Ord)^(s+ω^r)
    RowOneExactCap R u (u+r) := by
  let u := (ω : Ord)^(s+ω^r)
  have sp : 0<s+ω^r := (opow_pos r omega0_pos).trans_le le_add_self
  have ax : a<u := ae.symm.trans_lt ((Ordinal.isNormal_opow one_lt_omega0).strictMono
    (as'.trans_lt (lt_add_of_pos_right _ (opow_pos _ omega0_pos))))
  have cap : nonEpsilonCap u=u+r := by
    dsimp only [u]
    rw [nonEpsilonCap_of_power sp,trailingPower_of_first_growth]
  exact ⟨le_self_add,fun b ub => by
    rw [rowOne_iff_nonEpsilonCap hR (no_epsilon_in_next_gap hR ax inside),cap,and_iff_right ub]⟩

theorem rowOne_growth_forces_lower_bound {R : Rows} (hR : presents (· ≤ 1) true R)
    {a s r x y : Ord} (ae : (ω : Ord)^a=a) (as' : a≤s) (rp : 0<r)
    (inside : (ω : Ord)^(s+ω^r)<nextEpsLevel hR a 0)
    (low : (ω : Ord)^s<x) (xy : x+r≤y) (edge : R 1 x y) :
    (ω : Ord)^(s+ω^r)≤x := by
  by_contra! high
  exact rowOne_growth_gap hR ae as' rp inside low high
    (rowOne_between hR le_rfl le_self_add xy edge)

end Proofs.Dec8
