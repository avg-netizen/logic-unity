import LogicUnity.CrossRepo.WilkenIntervalOperand

/-!
# Exact leading argument and degree at any proper finite coordinate
-/

namespace LogicUnity.CrossRepo.WilkenInterval

open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Classical Ordinal
open DotAnswerCoreWall (O admissible_epsilon)
open HeightThetaSvo hiding O
open FiniteArityVeblen (Sec V LexLt V_pad V_normal V_pos V_single base_fixes coord_le)
open HeightStopsTernaryVeblen Wilken2021W22Witness
open WilkenBridgeFiniteArityVeblenMu
open Wilken2021W98RecursiveEmptyScopeKappa (fixedOps trackingPair)
open WilkenLocation (ExactWall Agreement)
open DotWilkenHeight (towerID)

noncomputable section
set_option maxHeartbeats 1700000

variable {l : List O} {t : O}

theorem split_poly (l : List O) (t : O) : poly l t = poly l 0 + t := by
  rw [← polyAt_Omega,polyAt_add_tail,polyAt_Omega]

theorem poly_dom (B : ∀ c ∈ l, c < Ω) (h : t < Ω) :
    poly l t < thetaSup stdΩ 2 1 := by
  have J := (poly_lt_opow_omega B h).trans
    ((isNormal_opow one_lt_Ω₁).strictMono omega0_lt_Ω₁)
  exact J.trans (bigTheta_std_two_three_one ▸ lt_thetaSup (n:=2) (j:=1) stdLadder (by decide) 3)

theorem poly_eval (B : ∀ c ∈ l, c < Ω) (h : t < Ω) :
    thetaLim stdΩ 0 (poly l 0 + t) = theta stdΩ 2 0 (poly l t) := by
  rw [← split_poly,thetaLim_eq stdLadder (by decide) (poly_dom B h)]

theorem sup_poly (B : ∀ c ∈ l, c < Ω) (h : value l t < Ω) (L : IsSuccLimit t) :
    IsSupPt stdΩ (poly l 0) t ↔ value l t = t := by
  have p := ((value_normal l).strictMono.id_le t).trans_lt h
  constructor
  · intro S
    apply le_antisymm _ ((value_normal l).strictMono.id_le _)
    rw [(value_normal l).apply_of_isSuccLimit L]
    apply Ordinal.iSup_le
    intro y
    have F := S _ y.2
    rw [poly_eval B (y.2.trans p)] at F
    exact (V_le_theta_poly B (y.2.trans p)).trans F
  · intro E y g
    rw [poly_eval B (g.trans p)]
    have J := (value_normal l).strictMono (L.add_one_lt g)
    exact (theta_poly_le_V_succ B (g.trans p) (J.trans h)).trans (J.le.trans_eq E)

theorem argument_poly (E : ∀ x, IsEps (value l x)) (H : value l t < Ω)
    (B : ∀ c ∈ l, c < value l t) (p : t < value l t) :
    argD stdΩ (value l t) = poly l 0 ∧ zetaDeg stdΩ (value l t) = logend t := by
  obtain ⟨u,Q,U⟩ := poly_operand E H B p
  have g : u ≤ t := by
    rcases U with rfl|⟨rfl,_⟩
    · exact le_rfl
    exact (lt_add_one _).le
  have h := g.trans_lt (p.trans H)
  have b : ∀ c ∈ l, c < Ω := fun c m => (B c m).trans H
  have d : poly l 0 + u < thetaLimSup stdΩ 1 := by
    rw [← split_poly]
    exact (poly_dom b h).trans_le (Ordinal.le_iSup (fun n => thetaSup stdΩ (n + 2) 1) 0)
  have e := (poly_eval b h).trans Q
  have D : argD stdΩ (value l t) = poly l 0 := by
    rw [← e]
    have M : Ω ∣ poly l 0 := by rw [← polyAt_Omega]; exact polyAt_zero_dvd _ _
    exact theta0_argD stdLadder d M h
  have X : argE stdΩ (value l t) = u := by
    have W := argD_add_argE (Ω := stdΩ) (value l t)
    have Z : arg0 stdΩ (value l t) = poly l 0 + u := by rw [← e]; exact arg0_thetaLim stdLadder d
    rw [D,Z] at W
    exact add_left_cancel W
  refine ⟨D,?_⟩
  unfold zetaDeg
  rw [D,X]
  have A := ((value_normal l).monotone g).trans_lt H
  rcases U with rfl|⟨rfl,F⟩
  · rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨s,rfl⟩|L
    · rw [logend_zero]; split <;> rfl
    · rw [Order.succ_eq_add_one,logend_add_one]; split <;> rfl
    rw [sup_poly b A L,if_neg p.ne']
  rw [logend_add_one]
  rcases Ordinal.zero_or_succ_or_isSuccLimit u with rfl|⟨s,rfl⟩|L
  · rw [logend_zero]; split <;> rfl
  · rw [Order.succ_eq_add_one,logend_add_one]; split <;> rfl
  rw [sup_poly b A L,if_pos (F L)]

#print axioms poly_eval
#print axioms sup_poly
#print axioms argument_poly

end
end LogicUnity.CrossRepo.WilkenInterval
