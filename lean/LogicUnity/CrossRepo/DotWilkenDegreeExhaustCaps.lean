import LogicUnity.CrossRepo.DotWilkenDegreeExhaustDigits

namespace LogicUnity.CrossRepo.DotWilkenDegreeExhaustCaps
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A rel1)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open DotWilkenFiniteDegreeGrid DotWilkenPolynomialGrid DotWilkenPolynomialSpan
open DotWilkenDegreeExhaustDigits DotWilkenMixedLeadingTail DotWilkenMixedLeadingWidth
open DotWilkenBridgePowerCapBaseChange DotWilkenBridgeRelativeWallAdd
open DotWilkenBridgeRankedCapRaw (ReachWall)
open DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenCubeOuterTail (tailGrid tailExp)
open DotWilkenAckermannEndpointRaw (ackExp pre_ack_grid_wall_bound)
open DotWilkenQuinaryVertexRead (factor_two)
open DotWilkenBridgeDiagonalCapRaw (diagonalExp)
open HeightStopsTerminalCaps (nextEps nextEps_isEps lt_nextEps)
noncomputable section
set_option maxHeartbeats 9000000

theorem degree_factor_lt_next {a : O} (E : IsEps a) (n : ℕ) : degreeFactor a n < nextEps a := by
  have N := nextEps_isEps a
  have L := lt_nextEps a
  have U : a*n < nextEps a := (epsMult₁₉ N).1 L
    ((natCast_lt_omega0 n).trans_le (omega0_le_of_opow_self N))
  exact ((isNormal_opow one_lt_omega0).strictMono U).trans_eq N

theorem polynomial_base_is_limit {a p : O} (E : IsEps a)
    (H : ackExp a ≤ p) (d : O) (D : a∣p) : IsSuccLimit p := by
  obtain ⟨q,J⟩ := D
  have A := (one_lt_of_eps E).pos
  have QP : 0 < q := by
    apply pos_iff_ne_zero.2
    intro Z
    rw [J,Z,mul_zero] at H
    exact (mul_pos A A).not_ge H
  exact J.symm ▸ Ordinal.isSuccLimit_mul_left (NativeMuFirstLevel.eps_limit E A) QP

theorem polysum_dvd {a : O} (E : IsEps a) (w : List Term) {N : ℕ} (H : PolyOK a N w) :
    a∣polysum a 0 w := by
  have Aux (p : O) (P : a∣p) : a∣polysum a p w := by
    induction w generalizing p with
    | nil => exact P
    | cons x w IH =>
      obtain ⟨n,c⟩ := x
      have J : a∣degreeFactor a n := by
        have NP := (H _ List.mem_cons_self).1
        have OO : a ≤ a*n := (mul_one a).symm.trans_le
          (mul_le_mul_right (by exact_mod_cast NP : (1:O) ≤ ↑n) a)
        obtain ⟨y,Y⟩ := exists_add_of_le OO
        exact ⟨(ω:O)^y,by rw [degreeFactor,Y,opow_add,E]⟩
      obtain ⟨u,U⟩ := J
      exact IH (fun t T=>H t (List.mem_cons_of_mem _ T)) _ (dvd_add P ⟨u*c,by rw [U,mul_assoc]⟩)
  exact Aux 0 (dvd_zero _)

structure FiniteCell (a e : O) (N : ℕ) where
  p : O
  r : O
  m : ℕ
  ρ : O
  exp_eq : e=p+r
  floor : ackExp a ≤ p
  base_lt : p < nextEps a
  limit : IsSuccLimit p
  residual_lt : ρ < a
  pos_tail_lt : r < a
  degree_le : m+1 ≤ N
  wall : GridWall a p (a*(↑(m+1):O)+ρ)

theorem finite_cell_every_high {a e : O} (E : IsEps a) {N : ℕ}
    (L : ackExp a ≤ e) (U : e < degreeFactor a (N+1)) : Nonempty (FiniteCell a e N) := by
  obtain ⟨w,r,R,OK,_,_,X⟩ := degree_digits E N U
  let p := polysum a 0 w
  have A := (one_lt_of_eps E).pos
  have PA : p ≤ e := le_self_add.trans_eq X.symm
  have W : a < ackExp a := (mul_one a).symm.trans_lt
    ((isNormal_mul_right A).strictMono (one_lt_of_eps E))
  have AP : IsPrincipal (·+·) (ackExp a) := by
    rw [←factor_two E,degreeFactor]; exact isPrincipal_add_omega0_opow _
  have PL : ackExp a ≤ p := le_of_not_gt fun P=>
    (show p+r<ackExp a from AP P (R.trans W)).not_ge (L.trans_eq X)
  obtain ⟨n,c,NP,NB,CP,CA,J⟩ := last_positive_of_nonzero E OK ((A.trans W).trans_le PL)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero NP.ne'
  exact ⟨⟨p,r,m,logend c,X,PL,PA.trans_lt (U.trans (degree_factor_lt_next E _)),
    polynomial_base_is_limit E PL 0 (polysum_dvd E w OK),
    (logend_le_self c).trans_lt CA,R,NB,J⟩⟩

theorem finite_cell_wall_equation {a e : O} {N : ℕ} (T : FiniteCell a e N) :
    relativeWallIndex a (a*T.p)=a*(T.p+↑(T.m+1))+T.ρ := by
  rw [T.wall.2.1,mul_add,add_assoc]

theorem finite_cell_tail_reach {a e : O} (E : IsEps a) {N : ℕ} (T : FiniteCell a e N)
    (RP : 0 < T.r) : ReachWall (rel1 a) (a*e) (a*e+logend T.r) := by
  obtain ⟨v,V⟩ := exists_add_of_le T.floor
  have VN : v < nextEps a := le_add_self.trans_lt (V.symm.trans_lt T.base_lt)
  have B : relativeWallIndex a (tailGrid a v) ≤ tailGrid a v+a*(↑(T.m+2):O) := by
    change relativeWallIndex a (a*(ackExp a+v)) ≤ a*(ackExp a+v)+a*(↑(T.m+2):O)
    have C : (↑(T.m+2):O)=↑(T.m+1)+1 := Nat.cast_succ (T.m+1)
    rw [←V,finite_cell_wall_equation T,C,←mul_add,←add_assoc,mul_add_one]
    exact (add_le_add_iff_left _).2 T.residual_lt.le
  have F := finite_tail_reach E (n:=T.m+2) (by omega) VN B RP T.pos_tail_lt
  simpa only [tailGrid,tailExp,←add_assoc,←V,←T.exp_eq] using F

theorem degree_no_excess_raw {a e : O} (E : IsEps a) {N : ℕ}
    (NP : 1 ≤ N) (L : diagonalExp a ≤ e) (U : e < degreeFactor a (N+1)) :
    ¬rel1 a (a*e) (a*(e+↑(N+1))) := by
  intro H
  rcases lt_or_ge e (ackExp a) with B|B
  · have V := pre_ack_grid_wall_bound E L B _ H
    have K : e+1+1 ≤ e+↑(N+1) := by
      rw [add_assoc,Nat.cast_succ]
      exact (add_le_add_iff_left _).2 (add_le_add_left (by exact_mod_cast NP : (1:O) ≤ ↑N) 1)
    exact V.not_ge (mul_le_mul_right K a)
  obtain ⟨T⟩ := finite_cell_every_high E B U
  rcases eq_zero_or_pos T.r with R0|RP
  · have X : e=T.p := T.exp_eq.trans (by rw [R0,add_zero])
    have N' := (raw_span_iff E T.residual_lt (m:=N+1) T.wall.2.2).1 (X ▸ H)
    exact (Nat.lt_succ_self N).not_ge (N'.trans T.degree_le)
  · have W : ReachWall (rel1 a) (a*e) (a*e+(a*(0:ℕ)+logend T.r)) := by
      simpa only [Nat.cast_zero,mul_zero,zero_add] using finite_cell_tail_reach E T RP
    have J := (raw_span_iff E ((logend_le_self T.r).trans_lt T.pos_tail_lt) (m:=N+1) W).1 H
    exact (Nat.not_succ_le_zero N) J

theorem width_stays_below_cut {a e : O} (E : IsEps a) {N : ℕ}
    (NP : 1 ≤ N) (U : e < degreeFactor a (N+1)) (T : FiniteCell a e N) :
    widthIndex T.p T.m T.ρ T.r+1 < degreeFactor a (N+1) := by
  let b := degreeFactor a (N+1)
  have PB : T.p < b := (le_self_add.trans_eq T.exp_eq.symm).trans_lt U
  have AB : a ≤ b := degree_factor_above E (Nat.succ_pos N)
  have I : IsPrincipal (·+·) b := isPrincipal_add_omega0_opow _
  have W : (if T.r < ω then (T.m:O)+(if 0 < T.ρ then 1 else 0) else 0) < a := by
    have M : ((T.m:O)+1) < a :=
      ((natCast_lt_omega0 (T.m+1)).trans_le (omega0_le_of_opow_self E)).trans_eq' (Nat.cast_succ T.m).symm
    split
    · split
      · exact M
      · rw [add_zero]; exact (lt_add_one (T.m:O)).trans M
    · exact (one_lt_of_eps E).pos
  unfold widthIndex
  exact I (I (I PB (W.trans_le AB)) (T.pos_tail_lt.trans_le AB)) ((one_lt_of_eps E).trans_le AB)

#print axioms finite_cell_every_high
#print axioms degree_no_excess_raw
#print axioms width_stays_below_cut
end
end LogicUnity.CrossRepo.DotWilkenDegreeExhaustCaps
