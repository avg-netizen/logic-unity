import LogicUnity.CrossRepo.BOPathVeblen

/-!
# A family of common fixed points strictly below each relative Wilken bound
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
open Ordinal
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {x y a b : O}

open Wilken2021 Wilken2021W22Witness WilkenBridgeRelativeGammaZero HeightThetaGammaZero
open HeightRelBaseWilkenMuTower (nest_lt_thetaLimSup_of_ladder)
open Notation.Bounds

variable {τ : O}

noncomputable def second (τ y : O) := thetaLim (baseΩ τ) 0
  (baseΩ τ 1 * baseΩ τ 1 + y)

theorem second_dom (t : IsE1 τ) (l : y < infOp τ) :
    baseΩ τ 1 * baseΩ τ 1 + y < thetaLimSup (baseΩ τ) 1 := by
  let Ω := baseΩ τ
  have L : Ladder Ω := baseLadder t
  have hnest : nest Ω 2 1 = thetaLim Ω 1 (Ω 2) := by
    rw [nest, if_pos (by decide : (1 : ℕ) < 2), nest, if_neg (lt_irrefl _), thetaLim_zero L 2]
  have a := Omega1_sq_lt_nest21_of_ladder L
  have b : y < nest Ω 2 1 :=
    (l.trans (oneInf_lt L)).trans ((Ordinal.le_mul_left _ (L.pos 1)).trans_lt a)
  apply lt_trans _ (nest_lt_thetaLimSup_of_ladder L (n:=2) (m:=1) (by omega))
  rw [hnest] at a b ⊢
  exact thetaLim_principal L _ _ a b

theorem second_small (t : IsE1 τ) (l : y < infOp τ) : second τ y < infOp τ := by
  let Ω := baseΩ τ
  have L : Ladder Ω := baseLadder t
  have p : TLim Ω 0 (Ω 1) := by
    rw [← thetaLim_zero L 1]
    exact .high (by decide) (L.pos 3) (.lowΩ (L.pos 0))
  have q : TLim Ω 0 (Ω 1 * Ω 1) := by
    rw [←thetaLim_one_Omega1_of_ladder L]
    exact .high (by decide) ((L.lt_succ 1).trans (L.lt_succ 2)) p
  have r := (TLim_zero_iff_lt_oneInf L (l.trans (oneInf_lt L))).2 l
  exact (theta0_data L (second_dom t l) (.add q r)).2

theorem second_eps (t : IsE1 τ) (l : y < infOp τ) : IsEps (second τ y) :=
  ((thetaLim_epsilon_iff (baseLadder t) (second_dom t l)).2
    ((Ordinal.le_mul_left _ ((baseLadder t).pos 1)).trans le_self_add)).1

theorem second_mono (t : IsE1 τ) (l : y < infOp τ) (p : x < y) :
    second τ x < second τ y :=
  thetaLim_add_lt (baseLadder t) (dvd_mul_right _ _) p
    (l.trans (oneInf_lt (baseLadder t))) (second_dom t l)

theorem second_below (t : IsE1 τ) (l : y < infOp τ)
    (p : a < second τ y) (u : b < second τ y) : B τ a b < second τ y := by
  let Ω := baseΩ τ
  have L : Ladder Ω := baseLadder t
  have h := p.trans (second_small t l)
  have g := u.trans (second_small t l)
  have c : b < Ω 1 := g.trans (oneInf_lt L)
  have q := omega1_mul_tlim_and_starLim t h
  have k : Ω 1 ≤ Ω 1 * Ω 1 := Ordinal.le_mul_left _ (L.pos 1)
  have m : Ω 1 * a + b < Ω 1 * Ω 1 + y :=
    (isPrincipal_add_Omega1_sq L q.2.2.1 (c.trans_le k)).trans_le le_self_add
  have j : starLim Ω 0 (Ω 1 * a + b) < second τ y := by
    refine (starLim_add_le (m:=0) L q.2.1 (.lowΩ c)).trans_lt (max_lt ?_ ?_)
    · exact q.2.2.2.2.trans_lt p
    · exact (starLim_le_self (m:=0) L (.lowΩ c) c).trans_lt u
  exact (thetaLim_lt_thetaLim_iff L (omega1_mul_add_lt_thetaLimSup t h g) (second_dom t l)).2
    (.inl ⟨m,j⟩)


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.second_dom
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.second_small
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.second_eps
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.second_mono
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.second_below
