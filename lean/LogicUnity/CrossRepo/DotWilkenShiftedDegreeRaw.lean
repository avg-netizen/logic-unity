import LogicUnity.CrossRepo.DotWilkenShiftedDegreeBound

namespace LogicUnity.CrossRepo.DotWilkenShiftedDegreeRaw
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1)
open DotWilkenFiniteDegreeGrid DotWilkenMixedLeadingAppend
open DotWilkenPolynomialGrid DotWilkenPolynomialSpan
open DotWilkenDegreeExhaustDigits DotWilkenDegreeExhaustCaps
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenBridgeRankedCapRaw (ReachWall)
open DotWilkenBridgeEpsilonHullOrdinalOps
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 10000000

def shiftedExp (a p : O) (d : ℕ) (c : O) : O := p+degreeFactor a d*c

structure PrefixGrid (a p : O) (N : ℕ) : Prop where
  floor : ackExp a ≤ p
  bounded : p < nextEps a
  aligned : a∣p
  wallData : ∃ n : ℕ,∃ ρ < a,0 < n ∧ n ≤ N ∧ GridWall a p (a*n+ρ)

theorem prefix_wall_bound {a p : O} {N : ℕ} (P : PrefixGrid a p N) :
    ∃ h ≤ a*(↑(N+1):O),GridWall a p h := by
  obtain ⟨n,ρ,RA,NP,NB,G⟩ := P.wallData
  refine ⟨a*n+ρ,?_,G⟩
  calc
    _ ≤ a*n+a := (add_le_add_iff_left _).2 RA.le
    _ = a*(↑(n+1):O) := by rw [Nat.cast_succ,mul_add_one]
    _ ≤ _ := mul_le_mul_right (by exact_mod_cast Nat.succ_le_succ NB) a

theorem factor_dvd_base {a : O} (E : IsEps a) {d : ℕ} (DP : 0 < d) : a∣degreeFactor a d := by
  have B : a ≤ a*d := (mul_one a).symm.trans_le
    (mul_le_mul_right (by exact_mod_cast DP : (1:O) ≤ ↑d) a)
  obtain ⟨t,T⟩ := exists_add_of_le B
  exact ⟨(ω:O)^t,by rw [degreeFactor,T,opow_add,E]⟩

theorem shifted_exp_aligned {a p c : O} (E : IsEps a) {d : ℕ} (DP : 0 < d) (PA : a∣p) :
    a∣shiftedExp a p d c := by
  obtain ⟨i,I⟩ := factor_dvd_base E DP
  exact dvd_add PA ⟨i*c,by rw [I,mul_assoc]⟩

theorem shifted_exp_lt_next {a p c : O} (E : IsEps a) (PN : p < nextEps a) (d : ℕ) (C : c < a) :
    shiftedExp a p d c < nextEps a := by
  have N := nextEps_isEps a
  exact (principal_of_eps N) PN ((epsMult₁₉ N).1 (degree_factor_lt_next E d) (C.trans (lt_nextEps a)))

theorem shifted_grid_wall {a p c : O} (E : IsEps a) {N d : ℕ} (DP : 0 < d)
    (P : PrefixGrid a p N) (CP : 0 < c) (C : c < a) :
    GridWall a (shiftedExp a p d c) (a*d+logend c) := by
  obtain ⟨h,H,HW⟩ := prefix_wall_bound P
  have A := (one_lt_of_eps E).pos
  have L : h < a*degreeFactor a d :=
    (H.trans_lt ((isNormal_mul_right A).strictMono
      ((natCast_lt_omega0 (N+1)).trans_le (omega0_le_of_opow_self E)))).trans_le
      (mul_le_mul_right (degree_factor_above E DP) a)
  exact raw_shifted_grid E DP CP C P.bounded HW.2.1.le L

theorem shifted_prefix {a p c : O} (E : IsEps a) {N d : ℕ} (DP : 0 < d) (DN : d ≤ N)
    (P : PrefixGrid a p N) (C : c < a) : PrefixGrid a (shiftedExp a p d c) N := by
  rcases eq_zero_or_pos c with rfl|CP
  · simpa only [shiftedExp,mul_zero,add_zero] using P
  · exact ⟨P.floor.trans le_self_add,shifted_exp_lt_next E P.bounded d C,
      shifted_exp_aligned E DP P.aligned,⟨d,logend c,(logend_le_self _).trans_lt C,DP,DN,
        shifted_grid_wall E DP P CP C⟩⟩

theorem prefix_small_tail {a p r : O} (E : IsEps a) {N : ℕ}
    (P : PrefixGrid a p N) (RP : 0 < r) (R : r < a) :
    ReachWall (rel1 a) (a*(p+r)) (a*(p+r)+logend r) := by
  obtain ⟨n,ρ,RA,NP,NB,G⟩ := P.wallData
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero NP.ne'
  let T : FiniteCell a (p+r) N :=
    ⟨p,r,m,ρ,rfl,P.floor,P.bounded,polynomial_base_is_limit E P.floor 0 P.aligned,RA,R,NB,G⟩
  exact finite_cell_tail_reach E T RP

theorem last_appended_wall {a p : O} (E : IsEps a) {N M : ℕ} (NM : M ≤ N) (P : PrefixGrid a p N) :
    ∀ {w : List Term},PolyOK a M w→p < polysum a p w→
      ∃ n : ℕ,∃ ρ < a,0 < n ∧ n ≤ M ∧ GridWall a (polysum a p w) (a*n+ρ) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _ H; exact (lt_irrefl _ H).elim
  | append_singleton w t IH =>
    intro OK H
    obtain ⟨d,c⟩ := t
    have W := OK (d,c) (by simp)
    have B : PolyOK a N w := fun t T=>let J := OK t (List.mem_append_left _ T); ⟨J.1,J.2.1.trans NM,J.2.2⟩
    rcases eq_zero_or_pos c with rfl|CP
    · have E0 : polysum a p (w++[(d,0)])=polysum a p w := by
        rw [poly_append_value,polysum,polysum,mul_zero,add_zero]
      rw [E0] at H ⊢
      exact IH (fun t T=>OK t (List.mem_append_left _ T)) H
    · obtain ⟨h,HB,HW⟩ := prefix_wall_bound P
      obtain ⟨RN,HR,G⟩ := polynomial_grid_fold E N w B P.bounded HB HW
      have A := (one_lt_of_eps E).pos
      have L : polyResid a h w < a*degreeFactor a d :=
        (HR.trans_lt ((isNormal_mul_right A).strictMono
          ((natCast_lt_omega0 (N+1)).trans_le (omega0_le_of_opow_self E)))).trans_le
          (mul_le_mul_right (degree_factor_above E W.1) a)
      refine ⟨d,logend c,(logend_le_self _).trans_lt W.2.2,W.1,W.2.1,?_⟩
      rw [poly_append_value,polysum,polysum]
      exact raw_shifted_grid E W.1 CP W.2.2 RN G.2.1.le L

theorem shifted_positive_tail_no_span {a p r : O} (E : IsEps a) {N d : ℕ} (DP : 0 < d) (DN : d ≤ N)
    (P : PrefixGrid a p N) (RP : 0 < r) (R : r < degreeFactor a d) :
    ¬rel1 a (a*(p+r)) (a*(p+r+d)) := by
  intro H
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero DP.ne'
  obtain ⟨w,s,S,OK,_,_,X⟩ := degree_digits E j R
  let u := polysum a 0 w
  let p' := polysum a p w
  have Psum : p'=p+u := by
    simpa only [p',u,add_zero] using polysum_add a p 0 w
  have Eq : p+r=p'+s := by rw [X,←add_assoc,←Psum]
  rcases eq_zero_or_pos u with Z|UP
  · have U : r=s := by rw [X,show polysum a 0 w=u from rfl,Z,zero_add]
    have F := prefix_small_tail E P RP (U.trans_lt S)
    have W : ReachWall (rel1 a) (a*(p+r)) (a*(p+r)+(a*(0:ℕ)+logend r)) := by
      simpa only [Nat.cast_zero,mul_zero,zero_add] using F
    exact Nat.not_succ_le_zero j ((raw_span_iff E ((logend_le_self _).trans_lt (U.trans_lt S)) W).1 H)
  · have F : p < p' := Psum.symm ▸ lt_add_of_pos_right p UP
    have JN : j ≤ N := (Nat.le_succ _).trans DN
    obtain ⟨n,ρ,RA,NP,NB,G⟩ := last_appended_wall E JN P OK F
    have OK' : PolyOK a N w := fun t T=>let J := OK t T; ⟨J.1,J.2.1.trans JN,J.2.2⟩
    have P' : PrefixGrid a p' N := by
      obtain ⟨h,H0,H1⟩ := prefix_wall_bound P
      refine ⟨P.floor.trans F.le,(polynomial_grid_fold E N w OK' P.bounded H0 H1).1,?_,
        ⟨n,ρ,RA,NP,NB.trans JN,G⟩⟩
      rw [Psum]
      exact dvd_add P.aligned (polysum_dvd E w OK)
    rcases eq_zero_or_pos s with Z|SP
    · have U : p+r=p' := Eq.trans (by rw [Z,add_zero])
      have HH : rel1 a (a*p') (a*(p'+↑(j+1))) := by rw [←U]; exact H
      exact (Nat.lt_succ_self j).not_ge (((raw_span_iff E RA G.2.2).1 HH).trans NB)
    · have R0 := prefix_small_tail E P' SP S
      have W : ReachWall (rel1 a) (a*(p+r)) (a*(p+r)+(a*(0:ℕ)+logend s)) := by
        rw [Eq]
        simpa only [Nat.cast_zero,mul_zero,zero_add] using R0
      exact Nat.not_succ_le_zero j ((raw_span_iff E ((logend_le_self _).trans_lt S) W).1 H)

#print axioms shifted_grid_wall
#print axioms shifted_positive_tail_no_span
end
end LogicUnity.CrossRepo.DotWilkenShiftedDegreeRaw
