import LogicUnity.CrossRepo.BOPathVeblen

/-!
# A uniform finite stage for all predicative reductions

Each relative tower stage from the second on is closed under binary
Veblen. In particular the finite stage needed for a new height can be
read off from the first calls in two BO addresses.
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


open Wilken2021 WilkenBridgeRelativeGammaZero HeightRelBaseWilkenMuTower
namespace Bounds

variable {τ : O}

theorem large_nest {Ω : ℕ → O} (L : Ladder Ω) (n : ℕ) :
    Ω 1 * Ω 1 < nest Ω (n+2) 1 := by
  induction n with
  | zero => exact Omega1_sq_lt_nest21_of_ladder L
  | succ n ih =>
    rw [← thetaSup_eq_nest L (by omega : 1 < n+2)] at ih
    rw [← thetaSup_eq_nest L (by omega : 1 < n+1+2)]
    exact ih.trans (thetaSup_lt_succ L (by omega))

theorem below_stage (t : IsE1 τ)
    (h : x < thetaSup (baseΩ τ) (n+2) 0) (l : y < thetaSup (baseΩ τ) (n+2) 0) :
    B τ x y < thetaSup (baseΩ τ) (n+2) 0 := by
  let Ω := baseΩ τ
  have L := baseLadder t
  have w : thetaSup Ω (n+2) 0 < infOp τ := thetaSup_lt_oneInf_of_ladder L (n+1)
  have a := h.trans w
  have b := l.trans w
  have c : y < Ω 1 := b.trans (oneInf_lt L)
  have u := omega1_mul_tlim_and_starLim t a
  have r : Ω 1 * x + y < Ω 1 * Ω 1 :=
    isPrincipal_add_Omega1_sq L u.2.2.1
      (c.trans (by simpa using mul_lt_mul_of_pos_left (L.one_lt 0) (L.pos 1)))
  have v : starLim Ω 0 (Ω 1 * x + y) < thetaSup Ω (n+2) 0 := by
    refine (starLim_add_le (m:=0) L u.2.1 (.lowΩ c)).trans_lt (max_lt ?_ ?_)
    · exact u.2.2.2.2.trans_lt h
    · exact (starLim_le_self (m:=0) L (.lowΩ c) c).trans_lt l
  rw [thetaSup_eq_thetaLim_nest_of_ladder L (n+1)] at v ⊢
  exact (thetaLim_lt_thetaLim_iff L (omega1_mul_add_lt_thetaLimSup t a b)
    (nest_lt_thetaLimSup_of_ladder L (by omega))).2
    (.inl ⟨r.trans (large_nest L n),v⟩)

theorem stage_closed (t : IsE1 τ)
    (h : x < thetaSup (baseΩ τ) (n+2) 0) (l : y < thetaSup (baseΩ τ) (n+2) 0) :
    veblen x y < thetaSup (baseΩ τ) (n+2) 0 := by
  have L := baseLadder t
  rcases eq_or_lt_of_le (zero_le : (0:O) ≤ x) with e|p
  · subst x
    rw [veblen_zero_apply]
    exact ((isNormal_opow one_lt_omega0).strictMono l).trans_eq (isEps_thetaSup_of_ladder L (n+1))
  have w : thetaSup (baseΩ τ) (n+2) 0 < infOp τ := thetaSup_lt_oneInf_of_ladder L (n+1)
  exact (bound t p (h.trans w) (l.trans w)).trans_lt (below_stage t h l)

theorem std_closed (h : x < thetaSup stdΩ (n+2) 0) (l : y < thetaSup stdΩ (n+2) 0) :
    veblen x y < thetaSup stdΩ (n+2) 0 := by
  rw [← baseΩ_one] at h l ⊢
  exact stage_closed (.inl rfl) h l

end Bounds


end LogicUnity.CrossRepo.BOPath.Notation

#print axioms LogicUnity.CrossRepo.BOPath.Notation.Bounds.large_nest
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Bounds.below_stage
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Bounds.stage_closed
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Bounds.std_closed
