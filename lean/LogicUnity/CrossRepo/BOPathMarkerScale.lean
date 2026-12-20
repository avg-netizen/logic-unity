import LogicUnity.CrossRepo.BOPathMarkerRank
import LogicUnity.TrackA.TransferValues

/-!
# Compact multipliers ε₀ and Γ₀, and the finite diagonal scales

The two small programs have three and five rows respectively.
The same earlier block can be used at every scale.
-/

namespace LogicUnity.CrossRepo.BOPath.Above.Marker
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
open LogicUnity.TrackA.U5
variable {z t : U5} {c d p q : ℕ}


def unitAt (l : U5) : U5 := .child .nil (.unit .nil l)

theorem at_unit (h : Solid D a) (w : WfF5 z) (v : op5 z 0 = x) (e : ω^x=x) :
    Solid (join D (unitAt z)) (a*x) := by
  have r := evaluate h (show Kids5 (unitAt z) from .child .nil (.unit .nil w))
  change Solid _ (a * ω^((0:O) + ω^(op5 z 0))) at r
  rwa [zero_add,v,e,e] at r

def epsRows (D : Pat) := join D (unitAt (.child .nil .nil))
def gammaRows (D : Pat) := join D (unitAt (.child pendMarker .nil))

theorem eps (h : Solid D a) : Solid (epsRows D) (a*ε₀) := by
  apply at_unit h (.root .nil .nil) _ (omega0_opow_epsilon 0)
  change Hier (fun b : O => b + ω^b) (ω^(0 : O)) 0 = ε₀
  rw [opow_zero]
  change S 0 0 = veblen 1 0
  simpa using S_zero 0

theorem gamma (h : Solid D a) : Solid (gammaRows D) (a*Γ₀) :=
  at_unit h (.root (.trc .nil .nil) .nil) t5_gammaUnit opow_gam

theorem eps_len (D : Pat) : (epsRows D).length = D.length+3 := by
  rw [epsRows,join_len];rfl

theorem gamma_len (D : Pat) : (gammaRows D).length = D.length+5 := by
  rw [gammaRows,join_len];rfl

def strip (D : Pat) (n : ℕ) := join D (unitAt (markers n))

theorem strip_solid (h : Solid D a) (n : ℕ) (e : 0 < n) :
    Solid (strip D n) (a * action n 0) := by
  apply at_unit h (wf_markers n) (by rw [op_markers])
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.ne'
  rw [action,push_zero (calibrates k)]
  exact rung_eps k

theorem strip_len (D : Pat) (n : ℕ) : (strip D n).length = D.length + (2+2*n) := by
  have z (n : ℕ) : size5 (markers n) = 2*n := by
    induction n <;> simp [LogicUnity.Lanes.AstraA.markers,size5, *]
    omega
  rw [strip,join_len]
  simp only [unitAt,size5,z];omega


end LogicUnity.CrossRepo.BOPath.Above.Marker

#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.at_unit
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.eps
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.gamma
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.eps_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.gamma_len
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.strip_solid
#print axioms LogicUnity.CrossRepo.BOPath.Above.Marker.strip_len
