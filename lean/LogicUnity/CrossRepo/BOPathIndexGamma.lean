import LogicUnity.CrossRepo.BOPathIndexGammaBounds
import LogicUnity.CrossRepo.BOPathIndexNewLine

/-!
# The BO rank is fixed by the gamma enumerator
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Product
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy
open RawTransientClosure RoadmapCone BOLiteralRankAlternatives BOGainSeriesValue
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}

open BOGainMultiplication (stub)
open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction

variable {T : ℕ → Pat} {F G : O → O}

open Order (IsNormal)

open Wilken2021 Wilken2021W22Witness WilkenBridgeRelativeGammaZero HeightThetaGammaZero
open HeightRelBaseWilkenMuTower (nest_lt_thetaLimSup_of_ladder)
open Notation.Bounds

variable {τ : O}

theorem second_gamma (t : IsE1 τ) (l : y < infOp τ) :
    second τ y ∈ Set.range gamma := by
  have e := second_eps t l
  have p : 0 < second τ y := (isSuccLimit_of_eps e).bot_lt
  rw [mem_range_gamma]
  refine le_antisymm (veblen_zero_le_of_closed p p ?_) (left_le_veblen _ _)
  intro i h j k
  rcases eq_or_lt_of_le (show (0 : O) ≤ i from zero_le) with rfl|a
  · rw [veblen_zero_apply]
    exact ((isNormal_opow one_lt_omega0).strictMono k).trans_eq e
  have u := second_small t l
  exact (Notation.Bounds.bound t a (h.trans u) (k.trans u)).trans_lt (second_below t l h k)

theorem gamma_bound (t : IsE1 τ) (l : y < infOp τ) : Γ_ y ≤ second τ y := by
  induction y using Ordinal.lt_wf.induction with
  | h y ih =>
    rw [←enumOrd_range isNormal_gamma.strictMono]
    refine enumOrd_le_of_forall_lt (second_gamma t l) ?_
    intro x p
    rw [enumOrd_range isNormal_gamma.strictMono]
    exact (ih x p (p.trans l)).trans_lt (second_mono t l p)

theorem gamma_small (l : y < coreBound) : Γ_ y < coreBound := by
  have eq := HeightWilkenTrace.C_eq_W.trans infOp_one.symm
  rw [eq] at l ⊢
  exact (gamma_bound (.inl rfl) l).trans_lt (second_small (.inl rfl) l)

theorem core_gamma : Γ_ coreBound=coreBound := by
  refine le_antisymm ?_ isNormal_gamma.strictMono.le_apply
  have e := hasRankRaw_unique BOCalibrationEndpoint.bo_rank_exact_fundamental_gains
    HeightWilkenTrace.rank_coreBound
  nth_rw 1 [←e]
  rw [isNormal_gamma.map_iSup bddAbove_of_small]
  exact Ordinal.iSup_le fun j=>(gamma_small
    ((Notation.gain_lt j).trans (Notation.window_lt j))).le

def gammaStep := raise epsStep

theorem gamma_step : Advances gammaStep gamma := by
  have s := base_step.raise eps_range
  have w : deriv (line (fun x=>ε_ x))=gamma := by
    rw [show (fun x : O=>ε_ x)=deriv (fun a=>(ω:O)^a) from funext epsilon_eq_deriv]
    exact LogicUnity.Lanes.AstraA6.diagonal_deriv_absorption (isNormal_opow one_lt_omega0)
      (by simp) (fun _ h=>h)
  rw [w] at s
  exact s

theorem gamma_block : Block (factorRows++gammaStep (slot factorRows)) (Γ_ (coreBound+1)) :=
  gamma_step.step (by rw [core_gamma];exact factor_block) (by decide)

theorem gamma_tape : stem++(factorRows++gammaStep (slot factorRows)) =
    BOGainLimit.gainLimit++[([3,4,9,10],1),nodeRow 9 10,([3,4,9,11,12],2),nodeRow 9 12,
      ([3,4,9,11,13,14],3),nodeRow 9 14] := by decide

theorem gamma_rank :
    HasRankRaw (BOGainLimit.gainLimit++[([3,4,9,10],1),nodeRow 9 10,([3,4,9,11,12],2),
      nodeRow 9 12,([3,4,9,11,13,14],3),nodeRow 9 14]) (Γ_ (coreBound+1)) :=
  gamma_tape ▸ gamma_block.rank

theorem gamma_index (h : Block U (Γ_ x)) (l : 0<U.length) (k : Block V y) :
    Block (U++placed gammaStep V (slot U)) (Γ_ (x+y)) :=
  gamma_step.index k h l


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.second_gamma
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.gamma_bound
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.gamma_small
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.core_gamma
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.gamma_step
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.gamma_block
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.gamma_tape
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.gamma_rank
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.gamma_index
