import LogicUnity.CrossRepo.DotWilkenQuartExactCoverage

/-! An exact relative wall evaluator for arbitrary finite, positive-degree
polynomial lists. The value and wall state are folded together. -/
namespace LogicUnity.CrossRepo.DotWilkenPolynomialGrid
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O rel1)
open DotWilkenFiniteDegreeGrid DotWilkenMixedLeadingAppend
open DotWilkenBridgeRelativeWallAdd DotWilkenBridgeRankedCapRaw
open DotWilkenBridgeEpsilonHullOrdinalOps
open RelativeKappaWallRecurrence
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 8500000

abbrev Term := ℕ×O
def polysum (a p : O) : List Term→O
  | []=>p
  | (n,c)::w=>polysum a (p+degreeFactor a n*c) w

def polyResid (a h : O) : List Term→O
  | []=>h
  | (n,c)::w=>polyResid a (if c=0 then h else a*n+logend c) w

def PolyOK (a : O) (N : ℕ) (w : List Term) : Prop :=
  ∀ x∈w,0 < x.1 ∧ x.1 ≤ N ∧ x.2 < a

def GridWall (a p h : O) : Prop :=
  relKappa a (a*p)=a*p ∧ relativeWallIndex a (a*p)=a*p+h ∧ ReachWall (rel1 a) (a*p) (a*p+h)

theorem zero_grid_wall {a : O} (E : IsEps a) : GridWall a 0 0 := by
  have ap := (one_lt_of_eps E).pos
  have L := lt_nextEps a
  have W : relativeWallIndex a (a*0)=a*0+(a*(0:ℕ)+0) := by
    simpa only [mul_zero,Nat.cast_zero,add_zero] using relativeWall_lt_base E ap
  have K : relKappa a 0=0 := relKappa_zero a
  have T : relativeWallIndex a (a*0)-relKappa a (a*0)=a*(0:ℕ)+0 := by
    simp [K,relativeWall_lt_base E ap]
  obtain ⟨J,R⟩ := finite_root_with_length E 0 (show a*0 < nextEps a by rw [mul_zero]; exact ap.trans L) ap W T
  exact ⟨J,by simpa only [Nat.cast_zero,mul_zero,zero_add] using W,
    by simpa only [Nat.cast_zero,mul_zero,zero_add] using R⟩

theorem polynomial_grid_fold {a : O} (E : IsEps a) (N : ℕ)
    (w : List Term) (OK : PolyOK a N w) {p h : O}
    (PN : p < nextEps a) (HN : h ≤ a*(↑(N+1):O)) (HW : GridWall a p h) :
    polysum a p w < nextEps a ∧ polyResid a h w ≤ a*(↑(N+1):O) ∧
      GridWall a (polysum a p w) (polyResid a h w) := by
  induction w generalizing p h with
  | nil => exact ⟨PN,HN,HW⟩
  | cons x w IH =>
    obtain ⟨n,c⟩ := x
    obtain ⟨NP,NB,CA⟩ := OK (n,c) List.mem_cons_self
    have OK' : PolyOK a N w := fun t T=>OK t (List.mem_cons_of_mem _ T)
    rcases eq_zero_or_pos c with rfl|CP
    · simpa only [polysum,polyResid,mul_zero,add_zero,if_pos rfl,if_true] using IH OK' PN HN HW
    · let q := p+degreeFactor a n*c
      have Ap := (one_lt_of_eps E).pos
      have B : h < a*degreeFactor a n := by
        have L : a*(↑(N+1):O) < a*a :=
          (isNormal_mul_right Ap).strictMono ((natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self E))
        exact (HN.trans_lt L).trans_le (mul_le_mul_right (degree_factor_above E NP) a)
      have F : q < nextEps a := by
        have Ra : a*n < nextEps a := (epsMult₁₉ (nextEps_isEps a)).1 (lt_nextEps a)
          ((natCast_lt_omega0 n).trans_le (omega0_le_of_opow_self (nextEps_isEps a)))
        have Q : degreeFactor a n < nextEps a :=
          ((isNormal_opow one_lt_omega0).strictMono Ra).trans_eq (nextEps_isEps a)
        exact (principal_of_eps (nextEps_isEps a)) PN ((epsMult₁₉ (nextEps_isEps a)).1 Q (CA.trans (lt_nextEps a)))
      have G : GridWall a q (a*n+logend c) :=
        raw_shifted_grid E NP CP CA PN HW.2.1.le B
      have R : a*n+logend c ≤ a*(↑(N+1):O) := by
        calc
          _ ≤ a*n+a := (add_le_add_iff_left _).2 ((Wilken2021.logend_le_self c).trans_lt CA).le
          _ = a*(↑(n+1):O) := by rw [Nat.cast_succ,mul_add_one]
          _ ≤ _ := mul_le_mul_right (by exact_mod_cast Nat.succ_le_succ NB) _
      simpa only [polysum,polyResid,if_neg CP.ne'] using IH OK' F R G

theorem polynomial_grid_exact {a : O} (E : IsEps a) {N : ℕ}
    {w : List Term} (OK : PolyOK a N w) :
    GridWall a (polysum a 0 w) (polyResid a 0 w) :=
  (polynomial_grid_fold E N w OK ((one_lt_of_eps E).pos.trans (lt_nextEps a)) zero_le (zero_grid_wall E)).2.2

theorem poly_append_value (a p : O) (u v : List Term) :
    polysum a p (u++v)=polysum a (polysum a p u) v := by
  induction u generalizing p with
  | nil => rfl
  | cons x u IH =>
    obtain ⟨n,c⟩ := x
    exact IH _

theorem poly_append_residue (a r : O) (u v : List Term) :
    polyResid a r (u++v)=polyResid a (polyResid a r u) v := by
  induction u generalizing r with
  | nil => rfl
  | cons x u IH =>
    obtain ⟨n,c⟩ := x
    exact IH _

/-- Every nonzero appended term resets the raw wall excess. Zero
coefficients are true identities, including at a varying final degree. -/
theorem polynomial_last_positive {a : O} (E : IsEps a) {N n : ℕ} {c : O}
    {u : List Term} (OK : PolyOK a N (u++[(n,c)])) (CP : 0 < c) :
    GridWall a (polysum a 0 (u++[(n,c)])) (a*n+logend c) := by
  have H := polynomial_grid_exact E OK
  rwa [poly_append_residue,polyResid,if_neg CP.ne',polyResid] at H

#print axioms polynomial_grid_fold
#print axioms polynomial_last_positive
end
end LogicUnity.CrossRepo.DotWilkenPolynomialGrid
