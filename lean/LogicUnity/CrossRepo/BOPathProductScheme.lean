import LogicUnity.CrossRepo.BOPathProductPowers
import LogicUnity.CrossRepo.BOPathSeriesCutoff

/-!
# A second exponent scale over every linked block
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
variable {P Q R U D F : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open LogicUnity.Lanes.AstraA8
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open RawOrderedCopy RawAffineTransient RawCompletionLocality RawCompletionTransport RawAncestrySignatures
variable {V W X Y Z : Pat} {s r t : Row×ℕ} {c d p q : ℕ}


open Alexander313.Carlson (coreBound)
open JointPinsFullDemandReduction


theorem scheme (l : 1 < b) : Scheme 4 (Raised b) (fun x=>b^x) := by
  refine ⟨by decide,fun h=>h.high,fun h=>h.solid,fun h=>h.next l,?_⟩
  intro D U x g h p u t
  have q : point D < point (D++U) := by rw [point_add];omega
  refine h.extend (by omega) q ((t 0).1.trans_le (Ordinal.le_iSup g 0)) ?_
  rw [(isNormal_opow l).map_iSup bddAbove_of_small]
  exact basic.close h.solid (by omega) u (fun m=>(t m).solid)

theorem Block.tower (h : Block U b) (l : 1 < b) (u : 0 < U.length) (n : ℕ) :
    Solid (climb (leaf++U) 4 n) (b^power n) := by
  have z : Raised b (leaf++U) 1 := ⟨zero_lt_one,U,rfl,u,by rwa [opow_one]⟩
  simpa only [one_mul] using (scheme l).climb_rank z n

theorem Block.bound (h : Block U b) (l : 1 < b) (u : 0 < U.length) :
    b^(ε₀ : O) ≤ allRankSup := by
  rw [←sup_power,(isNormal_opow l).map_iSup bddAbove_of_small]
  exact Ordinal.iSup_le fun n=>below_all (h.tower l u n).ok (h.tower l u n).rank

theorem strong : 1 < coreBound :=
  (one_lt_omega0.trans (omega0_lt_epsilon 0)).trans Series.core_large

def tower (n : ℕ) : Pat := base++climb gainBody 4 n
noncomputable def height (n : ℕ) : O := coreBound^power n
noncomputable def ceiling : O := coreBound^(ε₀ : O)

theorem stage (n : ℕ) : Solid (climb gainBody 4 n) (height n) :=
  factor_block.tower strong (by decide) n

theorem top_le : ceiling ≤ allRankSup :=
  factor_block.bound strong (by decide)

theorem above : Above.top < coreBound*coreBound :=
  (isNormal_mul_right gain_pos).strictMono Series.core_large

theorem above_square : coreBound*coreBound < ceiling := by
  have f : (1 : O)+1 < ε₀ := by
    rw [one_add_one_eq_two]
    exact (natCast_lt_omega0 2).trans (omega0_lt_epsilon 0)
  simpa only [opow_add_one,opow_one,ceiling] using
    (isNormal_opow strong).strictMono f


end LogicUnity.CrossRepo.BOPath.Above.Product

#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.scheme
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.tower
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.Block.bound
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.strong
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.stage
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.top_le
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.above
#print axioms LogicUnity.CrossRepo.BOPath.Above.Product.above_square
