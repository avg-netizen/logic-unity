import LogicUnity.CrossRepo.DotSecondEpsilonGrid

namespace LogicUnity.CrossRepo.DotSecondEpsilonRail
open Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2 rel1_le rel2_le rel2_le_rel1 rel1_refl rel1_spec rel2_spec)
open RnCarlson2016Part1Sec2 RnKappaIndex DotWilkenHeight RelativeMinShift RelativeRowTwoMSL
open RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeRowTwoSkeleton RelativeRowTwoSmallIntervals
open RelativeRowTwoLaws
open DotRelativeTripleWall DotRelativeSecondEpsilon DotRelativeSecondEpsilonTriple DotSecondEpsilonLong
open DotSecondEpsilonGrid

theorem no_strict_second_to_omega_grid {ρ e t u : O} (p : 0<ρ) (e0 : 0<e)
    (M : Min1 (rel1 ρ) e) (T : RelSmallIntervals ρ e)
    (tD : e∣t) (tω : t≤e*ω) (ut : u<t) : ¬rel2 ρ u t := by
  intro R
  have D := dvd1_of_shift p e0 M T tD (rel2_le_rel1 R)
  have lim := strict_grid_source_limit p e0 M T D ut R
  have q := (Ordinal.lt_mul_iff_div_lt e0.ne').1 (ut.trans_le tω)
  obtain ⟨n,en⟩ := Ordinal.lt_omega0.1 q
  rw [en] at lim
  cases n with
  | zero => exact lim.ne_bot rfl
  | succ n => exact (lt_irrefl _ (by simpa only [Nat.cast_succ] using lim.add_one_lt (by rw [Nat.cast_succ]; exact lt_add_one (n:O))))

/-- Through the limit grid e·ω, the only strict second edges are
internal to the open cells. The cells themselves need not be diagonal. -/
theorem no_cross_finite_grid_to_omega {ρ e t u : O} (p : 0<ρ) (e0 : 0<e)
    (M : Min1 (rel1 ρ) e) (T : RelSmallIntervals ρ e)
    {f : O} (fD : e∣f) (uf : u≤f) (ft : f<t) (tω : t≤e*ω) : ¬rel2 ρ u t := by
  by_cases tD : e∣t
  · exact no_strict_second_to_omega_grid p e0 M T tD tω (uf.trans_lt ft)
  · let v := e*(t/e)
    have vD : e∣v := ⟨_,rfl⟩
    have vt : v<t := (Ordinal.mul_div_le t e).lt_of_ne (fun eq=>tD (eq ▸ vD))
    have tv : t<v+e := by
      conv_lhs => rw [←Ordinal.div_add_mod t e]
      exact (add_lt_add_iff_left _).2 (Ordinal.mod_lt t e0.ne')
    have fv : f≤v := by
      by_contra! vf
      exact ft.not_ge (tv.le.trans (RelativeRowTwoReach.next_multiple_le fD vf))
    exact T.noAcross v vD u (uf.trans fv) t vt tv

theorem secondEps_rail {ρ d e : O} (hρ : AddIndec ρ) (H : NextEps ρ d) (J : NextEps d e) :
    ∀ n : ℕ, 0<n → rel1 ρ (e*(n:O)) (e*ω) := by
  have p := hρ.pos
  have e0 := p.trans (H.1.trans J.1)
  have D := secondEps_divisible hρ H J
  have ⟨M,double⟩ := secondEps_long hρ H J
  have T := secondEps_smallIntervals hρ H J
  have below (n : ℕ) : e*(n:O)<e*ω :=
    ((Ordinal.isNormal_mul_right e0).strictMono.lt_iff_lt).2 (Ordinal.lt_omega0.2 ⟨n,rfl⟩)
  have step (n : ℕ) : rel1 ρ (e*((n:O)+1)) (e*((n:O)+1+1)) := by
    let f := e*(n:O)
    have fD : e∣f := ⟨_,rfl⟩
    have E : f+(e+e)<e*ω := by
      change e*(n:O)+(e+e)<e*ω
      rw [←add_assoc,←mul_add_one,←mul_add_one]
      simpa only [Nat.cast_succ] using below n.succ.succ
    have W : NoAcrossB ρ f (e+e) :=
      fun u uf t ft tv=>no_cross_finite_grid_to_omega p e0 M T fD uf ft (tv.trans E).le
    have R := (na_shiftB p (D.trans fD) W _ _ e0 le_self_add le_rfl).1.2 double
    simpa [f,mul_add,add_assoc] using R
  have reach : ∀ (j k : ℕ),0<j → j≤k → rel1 ρ (e*(j:O)) (e*(k:O)) := by
    intro j k j0 jk
    induction jk with
    | refl => exact rel1_refl _ _
    | @step k jk ih =>
      have kp : 0<k := j0.trans_le jk
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
      exact relative_first_trans p ih (by simpa [Nat.cast_succ] using step n)
  intro n np
  apply relative_first_limit (Ordinal.isSuccLimit_mul_right e0 Ordinal.isSuccLimit_omega0) (below n)
  intro c nc cs
  have q : c/e<ω := (Ordinal.lt_mul_iff_div_lt e0.ne').1 cs
  obtain ⟨k,ke⟩ := Ordinal.lt_omega0.1 q
  have cb : c<e*(Nat.succ k:O) := (Ordinal.lt_mul_iff_div_lt e0.ne').2
    (by rw [ke,Nat.cast_succ]; exact lt_add_one _)
  have B : n≤Nat.succ k := by
    by_contra! bad
    exact cb.not_ge (nc.trans' (mul_le_mul_right (by exact_mod_cast bad.le) e))
  exact relative_first_between nc cb.le (reach n _ np B)

theorem omega_grid_min2 {ρ d e : O} (hρ : AddIndec ρ) (H : NextEps ρ d) (J : NextEps d e) :
    Min2 ρ (e*ω) :=
  fun u ut=>no_strict_second_to_omega_grid hρ.pos (hρ.pos.trans (H.1.trans J.1))
     (secondEps_long hρ H J).1 (secondEps_smallIntervals hρ H J) (dvd_mul_right _ _) le_rfl ut

#print axioms no_cross_finite_grid_to_omega
#print axioms secondEps_rail
#print axioms omega_grid_min2
end LogicUnity.CrossRepo.DotSecondEpsilonRail
