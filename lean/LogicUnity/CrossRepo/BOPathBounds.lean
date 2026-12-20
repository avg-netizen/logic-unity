import LogicUnity.CrossRepo.BOPathOrder
import LogicUnity.CrossRepo.WilkenBridgeRelativeGammaZero

/-!
# Uniform closure estimates in every relative Wilken chart

To use BO heights in Carlson's calculus we need closure beyond the
small Veblen ordinal. The collapse at Ω₁·x+y is an upper bound even
when its exact binary Veblen formula no longer holds.
-/

namespace LogicUnity.CrossRepo.BOPath.Notation
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open Alexander313.Carlson (coreBound)
open HeightWilkenTrace (rank_coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open Wilken2021 Wilken2021W22Witness WilkenBridgeRelativeGammaZero

namespace Bounds

variable {τ : O}

noncomputable def B (τ γ η : O) := thetaLim (baseΩ τ) 0 (baseΩ τ 1 * γ + η)

theorem small (t : IsE1 τ) (h : x < infOp τ) (l : y < infOp τ) :
    B τ x y < infOp τ := by
  have r := (TLim_zero_iff_lt_oneInf (baseLadder t) (l.trans (oneInf_lt (baseLadder t)))).2 l
  exact (theta0_data (baseLadder t) (omega1_mul_add_lt_thetaLimSup t h l)
    (.add (omega1_mul_tlim_and_starLim t h).1 r)).2

theorem eps (t : IsE1 τ) (p : 0 < x) (h : x < infOp τ) (l : y < infOp τ) :
    IsEps (B τ x y) :=
  ((thetaLim_epsilon_iff (baseLadder t) (omega1_mul_add_lt_thetaLimSup t h l)).2
    ((Ordinal.le_mul_left _ p).trans le_self_add)).1

theorem right (t : IsE1 τ) (h : x < infOp τ) (l : y < infOp τ) (r : a < y) :
    B τ x a < B τ x y :=
  thetaLim_add_lt (baseLadder t) (dvd_mul_right _ _) r
    (l.trans (oneInf_lt (baseLadder t))) (omega1_mul_add_lt_thetaLimSup t h l)

theorem next (t : IsE1 τ) (h : x < infOp τ) (l : y < infOp τ)
    (p : a < x) (u : b < B τ x y) : B τ a b < B τ x y := by
  let Ω := baseΩ τ
  have L := baseLadder t
  have d := omega1_mul_add_lt_thetaLimSup t h l
  have g : b < infOp τ := u.trans (small t h l)
  have c : b < Ω 1 := g.trans (oneInf_lt L)
  have e : Ω 1 * a + b < Ω 1 * x + y := by
    calc
      _ < Ω 1 * a + Ω 1 := (isNormal_add_right _).strictMono c
      _ = Ω 1 * (a+1) := (mul_add_one ..).symm
      _ ≤ Ω 1 * x := mul_le_mul_right (Order.add_one_le_of_lt p) _
      _ ≤ _ := le_self_add
  have q := omega1_mul_tlim_and_starLim t (p.trans h)
  have j : starLim Ω 0 (Ω 1 * a + b) < B τ x y := by
    refine (starLim_add_le (m:=0) L q.2.1 (.lowΩ c)).trans_lt (max_lt ?_ ?_)
    · exact q.2.2.2.2.trans_lt (p.trans
        (gamma_lt_thetaLim_mul_add t ((zero_le : (0:O) ≤ a).trans_lt p) h l))
    · exact (starLim_le_self (m:=0) L (.lowΩ c) c).trans_lt u
  exact (thetaLim_lt_thetaLim_iff L (omega1_mul_add_lt_thetaLimSup t (p.trans h) g) d).2
    (.inl ⟨e,j⟩)

end Bounds

end LogicUnity.CrossRepo.BOPath.Notation

#print axioms LogicUnity.CrossRepo.BOPath.Notation.Bounds.small
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Bounds.eps
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Bounds.right
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Bounds.next
