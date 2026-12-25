import LogicUnity.CrossRepo.RoadWalls3EpsLaw

/-! Uniform base reach at every epsilon-indexed wall whose strictly
earlier walls are canonical values. No assumption that the wall
is a counterexample or that its index is the first epsilon. -/
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open DotWallsPositiveCode RoadWalls3EpsLaw
open Walls3GlobalBoundBarrier Walls3OmegaPowOmegaClosure
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnHardWall (IsLimitOfHardWalls)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
abbrev O := Ordinal.{0}
variable {n:ℕ}
local notation "R" => canon (· ≤ n) false
local notation "C" => coreBoundN n
local notation "I" => thetaB R C
local notation "w" => lhB R C
local notation "k" => kappaB R C
variable {i:O}

theorem eps_pos (e:ω^i=i) : 0 < i :=
  e ▸ Ordinal.opow_pos i Ordinal.omega0_pos

theorem eps_limit (e:ω^i=i) : Order.IsSuccLimit i := by
  have p:=eps_pos e
  exact e ▸ Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 p.ne'

theorem epsilon_limit_walls (hn:2≤n) (hi:i < I) (e:ω^i=i) : IsLimitOfHardWalls R (k i) := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  have lim:=eps_limit e
  have eq:=iSup_lhB_eq_kappaB_limit hR one lim hi
  have pos:0 < k i:=by
    have o:0 < i:=eps_pos e
    have lt:=lhB_lt_kappaB_of_lt hR one o hi
    exact zero_le.trans_lt lt
  refine ⟨pos,fun x hx=>?_⟩
  rw [←eq] at hx
  obtain ⟨j,jx⟩:=Ordinal.lt_iSup_iff.mp hx
  exact ⟨w j.1,jx,lhB_lt_kappaB_of_lt hR one j.2 hi,lhB_wall (j.2.trans hi)⟩

theorem epsilon_cofinal_principal (hn:2≤n) (hi:i < I) (e:ω^i=i)
    (earlier:∀ j < i,w j∈canonicalRange n)
    {b ρ:O} (bk:b < k i) (rk:ρ < k i) :
    ∃ a,b < a∧a+ρ < k i∧Min1 (R 1) a∧R 1 a (a+ρ) := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  have lim:=eps_limit e
  have eq:=iSup_lhB_eq_kappaB_limit hR one lim hi
  rw [←eq] at bk rk
  obtain ⟨j,jb⟩:=Ordinal.lt_iSup_iff.mp bk
  obtain ⟨s,sr⟩:=Ordinal.lt_iSup_iff.mp rk
  let t:=Order.succ (max j.1 s.1)
  have ti:t < i:=lim.succ_lt (max_lt j.2 s.2)
  have jt:j.1 < t:=(le_max_left ..).trans_lt (Order.lt_succ _)
  have st:s.1 < t:=(le_max_right ..).trans_lt (Order.lt_succ _)
  have pi:ω^t < i:=e ▸ (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono ti
  have pp:ω^t < I:=pi.trans hi
  have tp:t≤ω^t:=Ordinal.right_le_opow t Ordinal.one_lt_omega0
  have recu:=secondRecurrenceN_of_mem_canonicalRange_below hn t pp (fun a at' => earlier a (at'.trans_lt ti))
  have spec:=kappaB_spec hR one pp
  refine ⟨k (ω^t),jb.trans (lhB_lt_kappaB_of_lt hR one (jt.trans_le tp) pp),?_,spec.1,?_⟩
  · have r:ρ≤w t:=sr.le.trans (lhB_strictMono st (ti.trans hi)).le
    exact (show k (ω^t)+ρ≤ w (ω^t) from by rw [recu];exact (add_le_add_iff_left _).2 r).trans_lt
      (lhB_lt_kappaB_of_lt hR one pi hi)
  · apply (rowsN_laws1 hR one).between spec.2.1 le_self_add
    rw [recu]
    exact (add_le_add_iff_left _).2 (sr.le.trans (lhB_strictMono st (ti.trans hi)).le)

theorem epsilon_reach_below (hn:2≤n) (hi:i < I) (e:ω^i=i)
    (earlier:∀ j < i,w j∈canonicalRange n) {ρ:O} (rk:ρ < k i) :
    R 1 (k i) (k i+ρ) := by
  exact rows1_limit_of_isLimitOfHardWalls_min1_reach (presents_canon _ _) (by omega)
    (epsilon_limit_walls hn hi e) (fun _ hk=>epsilon_cofinal_principal hn hi e earlier hk rk) _ le_self_add

theorem epsilon_base (hn:2≤n) (hi:i < I) (e:ω^i=i)
    (earlier:∀ j < i,w j∈canonicalRange n) : Base R n (k i) := by
  have hR:presents (· ≤ n) false R:=presents_canon _ _
  have one:1≤n:=by omega
  have lim:=epsilon_limit_walls hn hi e
  refine ⟨hR,hn,(kappaB_spec hR one hi).1,lim.1,?_,fun _ r=>epsilon_reach_below hn hi e earlier r⟩
  intro x xk
  rw [←iSup_lhB_eq_kappaB_limit hR one (eps_limit e) hi] at xk
  obtain ⟨j,xj⟩:=Ordinal.lt_iSup_iff.mp xk
  exact ⟨w j.1,(by rw [posMinSet_eq_canonicalRange one hR];exact earlier _ j.2),xj,
    lhB_lt_kappaB_of_lt hR one j.2 hi⟩

theorem epsilon_roof_lower (hn:2≤n) (hi:i < I) (e:ω^i=i)
    (earlier:∀ j < i,w j∈canonicalRange n) : k i*ω+k i≤w i :=
  (kappaB_spec (presents_canon _ _) (by omega) hi).2.2 (epsilon_base hn hi e earlier).rowOne_top

#print axioms epsilon_limit_walls
#print axioms epsilon_cofinal_principal
#print axioms epsilon_reach_below
#print axioms epsilon_base
#print axioms epsilon_roof_lower
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
