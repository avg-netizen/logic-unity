import LogicUnity.CrossRepo.DotWilkenHeightTerminalRhoBridge

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns Wilken2021
open scoped Ordinal
open DotAnswerCoreWall (A admissible_epsilon native_kappa_gt_one rel1 rel1_le)
open RnKappaRecursion RnCarlsonRow2Recurrence
open RnKappaIndex (Min1)

private abbrev O := Ordinal.{0}

/-- The first Wilken χ=1 shift has a native order-theoretic cause:
the row-one component of α² contains the next α-grid, causing that
grid to keep the same root. Every later point along the finite ray
is minimal and enumeration resumes without another skipped cell. -/
theorem relative_root_rank_first_shift {α : O} (ep : (ω:O)^α=α) (n : ℕ) :
    relativeIndex α (relRoot α (α*(α+(n:O))))=
      Ordinal.lift.{1} (α*(α+(↑n-1))) := by
  have a1 := (admissible_epsilon ep).1
  have p := zero_lt_one.trans a1
  have lim := ep ▸ RnCarlsonRecurrence.isSuccLimit_omega0_opow p
  obtain ⟨M,R,W⟩ := relative_first_crossing_cell lim
  rw [ep] at M R W
  let c := α*α
  let e := c+α
  have C : relRoot α c=c := by
    apply le_antisymm (rel1_le (relRoot_reaches _ _))
    exact not_lt.mp (fun lt=>M _ lt (relRoot_reaches _ _))
  have ic := low_grid_exact_relative_index ep (le_rfl : α≤α)
  have old (x : O) (cx:c<x) (xe:x≤e) : ¬Min1 (rel1 α) x := by
    exact no_old_root_in_component R cx xe
  have new (x : O) (ex:e<x) (xw:x<α*(α+ω)) : Min1 (rel1 α) x := by
    intro z zx Z
    by_cases ze : z≤e
    · exact W z ze x ex Z
    · exact full_last_gap_no_source p (le_self_add.trans_lt (lt_of_not_ge ze)) (zx.trans xw) zx Z
  cases n with
  | zero =>
    simp only [Nat.cast_zero,Ordinal.sub_eq_zero_iff_le.2 zero_le,add_zero]
    rw [C,ic]
  | succ n =>
    have F : ((n+1:ℕ):O)-1=(n:O) := by
      have s : ((n+1:ℕ):O)=1+(n:O) := by exact_mod_cast Nat.add_comm n 1
      rw [s,Ordinal.add_sub_cancel]
    have D : α*(α+((n+1:ℕ):O))=e+α*(n:O) := by
      have s : ((n+1:ℕ):O)=1+(n:O) := by exact_mod_cast Nat.add_comm n 1
      rw [s,←add_assoc,mul_add,mul_add_one]
    rw [show ((n.succ:ℕ):O)=((n+1:ℕ):O) from rfl,F,D]
    rcases Nat.eq_zero_or_pos n with rfl|pos
    · simp only [Nat.cast_zero,mul_zero,add_zero]
      have Et : relRoot α e=c := (relRoot_eq_of_first p R.1).symm.trans C
      rw [Et,ic]
    · let d := α*(n:O)
      have d0 : 0<d := mul_pos p (by exact_mod_cast pos)
      have edw : e+d<α*(α+ω) := by
        rw [←D]
        exact (mul_lt_mul_iff_right₀ p).2 ((add_lt_add_iff_left _).2 (Ordinal.natCast_lt_omega0 _))
      have I := sum_roots_rank d0 (show c≤e from le_self_add) M old
        (fun x ex lx=>new x ex (lx.trans edw))
      have N := new _ (lt_add_of_pos_right _ d0) edw
      have root : relRoot α (e+d)=e+d := by
        apply le_antisymm (rel1_le (relRoot_reaches _ _))
        exact not_lt.mp (fun lt=>N _ lt (relRoot_reaches _ _))
      change relativeIndex α (relRoot α (e+d))=_
      rw [root,I,ic,←Ordinal.lift_add,mul_add]

theorem wilken_rho_first_shift {α ξ : O} (ep : (ω:O)^α=α) (n : ℕ)
    (E : logend ξ=α+(n:O)) : rhoOp (baseΩ α) ξ=α*(α+(↑n-1)) := by
  have a1 := (admissible_epsilon ep).1
  have wa : (ω:O)≤α := (Ordinal.opow_one (ω:O)).symm.trans_le
    (((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone a1.le).trans_eq ep)
  have D : (ω:O)∣α := principal_dvd_of_le isPrincipal_add_omega0 Ordinal.omega0_pos.ne'
    (principal_of_eps ep) (zero_lt_one.trans a1).ne' wa
  have chiA : chi (baseΩ α) α=1 := (baseΩ_zero α) ▸ (chi_Omega0 (Ω:=baseΩ α))
  obtain ⟨L,M⟩ := split_lim_nat n D
  rw [rhoOp,E,L,M,chiA,Nat.cast_one,baseΩ_zero]

theorem native_wilken_rho_agreement_first_shift {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (aa : α<A) (ep : (ω:O)^α=α) (nt : ξ<muVal rows α) (n : ℕ)
    (E : logend ξ=α+(n:O)) :
    let c := lowerChart rows α (nuVal rows α ξ) (lh2 rows (nuVal rows α ξ))
    relativeIndex α (relRoot α c)=Ordinal.lift.{1} (rhoOp (baseΩ α) ξ) := by
  have a0 := zero_lt_one.trans (admissible_epsilon ep).1
  have xp : 0<ξ := by
    by_contra! h
    have z := nonpos_iff_eq_zero.1 h
    rw [z,show logend (0:O)=0 by simp [logend]] at E
    exact (a0.trans_le le_self_add).ne' E.symm
  have W := opow_logend xp.ne'
  have le := tEnd_le xp.ne'
  change (lastSplit ξ).2≤ξ at le
  rw [←W] at le
  have nt' := ((E ▸ le) : (ω:O)^(α+(n:O))≤ξ).trans_lt nt
  have aNt := ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).monotone
    (show α≤α+(n:O) from le_self_add)).trans_lt nt'
  have cap : powerCap rows α (α+(n:O))=α*(α+(n:O)+1) := by
    rw [cap_finite_tail hR aa ep n nt',powerCap_at_base hR aa ep (ep.symm.trans_lt aNt),
      ←mul_add]
    have s : 1+(n:O)=(n:O)+1 := by rw [←Nat.cast_one,←Nat.cast_add,←Nat.cast_add,Nat.add_comm 1 n]
    rw [add_assoc,s,←add_assoc]
  have L := native_lh2_from_powerCap_at_exponent hR aa ep nt xp E cap
  have D : liftChart rows α (nuVal rows α ξ) (α*(α+(n:O)))=lh2 rows (nuVal rows α ξ) := by
    rw [←add_zero (α*(α+(n:O))),lift_mul_add a0,kappaVal_zero hR,add_zero,L,E]
  dsimp only
  rw [←D,chart_inverse hR aa ep,wilken_rho_first_shift ep n E]
  exact relative_root_rank_first_shift ep n

#print axioms relative_root_rank_first_shift
#print axioms native_wilken_rho_agreement_first_shift
end LogicUnity.CrossRepo.DotWilkenHeight
