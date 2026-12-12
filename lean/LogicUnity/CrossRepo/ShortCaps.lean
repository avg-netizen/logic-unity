import LogicUnity.CrossRepo.ShortArithmetic
import LogicUnity.CrossRepo.ShortStep
import LogicUnity.CrossRepo.HowardThreshold

/-! An intrinsic test for the short epsilon indices. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows} {x a l : O}

theorem ShortAtom.exact (h : ShortAtom l a) (hR : presents (· ≤ 1) true R) (la : l<a) :
    RowOneExactCap R a (a+a+l) := by
  obtain ⟨i,pos,rfl,eq⟩ := h
  have hit := (epsilon_double_short_iff_global hR l i la).mpr
    ⟨(powOmega_dvd_trailingPower_iff pos _).mpr eq.ge,fun _ => pos⟩
  refine ⟨(le_self_add : ε_ i ≤ ε_ i + ε_ i).trans le_self_add,
    fun b ab => ⟨fun reach => ?_,fun ub => rowOne_between hR le_rfl ab ub hit⟩⟩
  by_contra! lt
  have sl := (epsilon_is_limit (omega0_opow_epsilon i)).isSuccPrelimit.succ_lt la
  have ub : ε_ i + ε_ i + succ l ≤ b := by
    simpa only [succ_eq_add_one,add_assoc] using succ_le_of_lt lt
  have bad := rowOne_between hR le_rfl (le_self_add.trans le_self_add) ub reach
  exact (lt_succ _).not_ge (((powOmega_dvd_trailingPower_iff pos _).mp
    ((epsilon_double_short_iff_global hR _ _ sl).mp bad).1).trans_eq eq)

theorem level_one_fixed_index (hR : presents (· ≤ 1) true R) (X : x ∈ level R 1) :
    ε_ x = x := by
  obtain ⟨_,b,B,H⟩ := X
  exact (howard_target_bound hR le_rfl B.1.2 B.1.1 H).1

/-- The complementary case has an ordinary row reaching at least x past the double. -/
theorem short_atom_iff (hR : presents (· ≤ 1) true R) (xe : ε_ x=x)
    (ae : (ω:O)^a=a) (xa : x<a) :
    (∃ l<x, ShortAtom l a) ↔ ¬ R 1 a (a+a+x) := by
  constructor
  · rintro ⟨l,lx,h⟩ H
    exact (add_lt_add_right lx (a+a)).not_ge (((h.exact hR (lx.trans xa)).2 _
      (le_self_add.trans le_self_add)).mp H)
  intro no
  obtain ⟨i,rfl⟩ := epsilon_in_range ae
  have xi := (isNormal_veblen 1).strictMono.lt_iff_lt.mp (xe.trans_lt xa)
  have ip := zero_le.trans_lt xi
  refine ⟨trailingPower i,?_,i,ip,rfl,rfl⟩
  by_contra! le
  exact no ((epsilon_double_short_iff_global hR x i xa).mpr
    ⟨(powOmega_dvd_trailingPower_iff ip x).mpr le,fun _ => ip⟩)

/-- The first new atom that passes the long reach test is exactly ε_(x+x). -/
theorem first_long_atom (hR : presents (· ≤ 1) true R) (xe : ε_ x=x) :
    IsLeast {a : O | x<a ∧ (ω:O)^a=a ∧ R 1 a (a+a+x)} (ε_ (x+x)) := by
  have xp : 0<x := (Ordinal.epsilon_pos x).trans_eq xe
  have ex : (ω:O)^x=x := by simpa only [xe] using omega0_opow_epsilon x
  have lt : x < ε_ (x+x) :=
    xe.symm.trans_lt ((isNormal_veblen 1).strictMono (lt_add_of_pos_right _ xp))
  have dv : (ω:O)^x ∣ x+x := by
    rw [ex]
    exact ⟨1+1,by rw [mul_add,mul_one]⟩
  refine ⟨⟨lt,omega0_opow_epsilon _,(epsilon_double_short_iff_global hR _ _ lt).mpr
    ⟨dv,fun _ => xp.trans_le le_self_add⟩⟩,?_⟩
  rintro a ⟨xa,ae,H⟩
  obtain ⟨i,rfl⟩ := epsilon_in_range ae
  have xi := (isNormal_veblen 1).strictMono.lt_iff_lt.mp (xe.trans_lt xa)
  have le := (powOmega_dvd_trailingPower_iff (zero_le.trans_lt xi) _).mp
    ((epsilon_double_short_iff_global hR x i xa).mp H).1
  apply (isNormal_veblen 1).monotone
  have low : x ≤ (ω:O)^(trailingPower i) :=
    ex.symm.trans_le ((isNormal_opow one_lt_omega0).monotone le)
  exact ((isNormal_add_right x).monotone low).trans (add_power_le_of_trailing xi rfl)

end LogicUnity.CrossRepo
