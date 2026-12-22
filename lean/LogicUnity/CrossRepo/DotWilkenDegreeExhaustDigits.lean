import LogicUnity.CrossRepo.DotWilkenQuinaryVertexAgreement

namespace LogicUnity.CrossRepo.DotWilkenDegreeExhaustDigits
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenFiniteDegreeGrid DotWilkenPolynomialGrid
open DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenQuinaryVertexRead (factor_one factor_two)
noncomputable section
set_option maxHeartbeats 9000000

theorem degree_factor_succ {a : O} (E : IsEps a) (n : ℕ) :
    degreeFactor a (n+1)=degreeFactor a n*a := by
  rw [degreeFactor,Nat.cast_succ,mul_add_one,opow_add,E,degreeFactor]

theorem degree_factor_pos (a : O) (n : ℕ) : 0 < degreeFactor a n := opow_pos _ omega0_pos

theorem degree_factor_mono {a : O} (E : IsEps a) : Monotone (degreeFactor a) := by
  intro n m N
  exact (isNormal_opow one_lt_omega0).monotone (mul_le_mul_right (by exact_mod_cast N) a)

theorem polysum_add (a p q : O) (w : List Term) :
    polysum a (p+q) w=p+polysum a q w := by
  induction w generalizing q with
  | nil => rfl
  | cons x w IH =>
    obtain ⟨n,c⟩ := x
    simp only [polysum,add_assoc]
    exact IH _

/-- Euclidean division by the top unit, repeated at every lower degree.
Zero digits are retained, so the list has exactly N places. -/
theorem degree_digits {a : O} (E : IsEps a) :
    ∀ (N : ℕ) {e : O},e < degreeFactor a (N+1)→
      ∃ w : List Term,∃ r < a,PolyOK a N w ∧ w.length=N ∧
        w.Pairwise (fun x y=>y.1 < x.1) ∧ e=polysum a 0 w+r := by
  intro N
  induction N with
  | zero =>
    intro e U
    rw [factor_one E] at U
    exact ⟨[],e,U,by simp [PolyOK],rfl,List.Pairwise.nil,by simp [polysum]⟩
  | succ N IH =>
    intro e U
    let p := degreeFactor a (N+1)
    let c := e/p
    let q := e%p
    have P := degree_factor_pos a (N+1)
    have X : p*c+q=e := Ordinal.div_add_mod e p
    have U' : e < p*a := by
      have J := degree_factor_succ E (N+1)
      exact U.trans_eq J
    have C : c < a := (mul_lt_mul_iff_right₀ P).1 (le_self_add.trans_lt (X.trans_lt U'))
    have V : q < p := Ordinal.mod_lt e P.ne'
    obtain ⟨w,r,R,G,L,DS,Eq⟩ := IH V
    have W : PolyOK a (N+1) ((N+1,c)::w) := by
      intro t T
      rcases List.mem_cons.1 T with rfl|T
      · exact ⟨Nat.succ_pos N,le_rfl,C⟩
      · have H := G t T
        exact ⟨H.1,H.2.1.trans (Nat.le_succ N),H.2.2⟩
    have D : ((N+1,c)::w).Pairwise (fun x y=>y.1 < x.1) :=
      List.pairwise_cons.2 ⟨fun t T=>Nat.lt_succ_of_le (G t T).2.1,DS⟩
    refine ⟨(N+1,c)::w,r,R,W,by simpa only [List.length_cons] using congrArg (·+1) L,D,?_⟩
    rw [←X,Eq,polysum,zero_add,←add_assoc]
    rw [←show polysum a (p*c) w=p*c+polysum a 0 w by
      simpa only [add_zero] using polysum_add a (p*c) 0 w]

theorem last_positive_of_nonzero {a : O} (E : IsEps a) {N : ℕ} :
    ∀ {w : List Term},PolyOK a N w→0 < polysum a 0 w→
      ∃ n : ℕ,∃ c : O,0 < n ∧ n ≤ N ∧ 0 < c ∧ c < a ∧
        GridWall a (polysum a 0 w) (a*n+logend c) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _ H; exact (lt_irrefl _ H).elim
  | append_singleton w t IH =>
    intro OK P
    obtain ⟨n,c⟩ := t
    have W := OK (n,c) (by simp)
    rcases eq_zero_or_pos c with rfl|CP
    · have E0 : polysum a 0 (w++[(n,0)])=polysum a 0 w := by
        rw [poly_append_value,polysum,polysum,mul_zero,add_zero]
      rw [E0] at P ⊢
      exact IH (fun t T=>OK t (List.mem_append_left _ T)) P
    · exact ⟨n,c,W.1,W.2.1,CP,W.2.2,polynomial_last_positive E OK CP⟩

theorem degree_ge_ack_decomposition {a e : O} (E : IsEps a) {N : ℕ}
    (L : ackExp a ≤ e) (U : e < degreeFactor a (N+1)) :
    ∃ p r : O,∃ n : ℕ,∃ c : O,ackExp a ≤ p ∧ p ≤ e ∧ r < a ∧ e=p+r ∧
      0 < n ∧ n ≤ N ∧ 0 < c ∧ c < a ∧ GridWall a p (a*n+logend c) := by
  obtain ⟨w,r,R,OK,_,_,X⟩ := degree_digits E N U
  let p := polysum a 0 w
  have A := (one_lt_of_eps E).pos
  have W : a < ackExp a := (mul_one a).symm.trans_lt
    ((isNormal_mul_right A).strictMono (one_lt_of_eps E))
  have AP : IsPrincipal (·+·) (ackExp a) := by
    rw [←factor_two E,degreeFactor]
    exact isPrincipal_add_omega0_opow _
  have PL : ackExp a ≤ p := le_of_not_gt fun P=>
    (show p+r<ackExp a from AP P (R.trans W)).not_ge (L.trans_eq X)
  obtain ⟨n,c,NP,NB,CP,CA,J⟩ := last_positive_of_nonzero E OK ((A.trans W).trans_le PL)
  exact ⟨p,r,n,c,PL,le_self_add.trans_eq X.symm,R,X,NP,NB,CP,CA,J⟩

#print axioms degree_digits
#print axioms degree_ge_ack_decomposition
end
end LogicUnity.CrossRepo.DotWilkenDegreeExhaustDigits
