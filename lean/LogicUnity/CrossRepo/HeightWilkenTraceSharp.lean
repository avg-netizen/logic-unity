import LogicUnity.CrossRepo.HeightWilkenTraceRegular
import LogicUnity.CrossRepo.HeightWilkenPatternLower

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal
open Wilken2021
open ConeWilkenCompare (Frame Param)
open DotBuchholzWilken (Principal)
variable {F : Frame}

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

open Proofs.N61 (canonicalRange)
open RnIndexOmegaOmega (idxBelow idxBelow_le_of idxBelow_eq_valueIndex)
open RnChainVeblenCube (chainValue)
open DotWilkenHeight (nativeChainIndex towerID towerID_eq_thetaSup)

/-!
# Sharp upper bound for ordinal indices read by finite traces

Only a placement theorem is required of an initial segment. When
applied below the first chain with n+2 points, the lower estimate
from the chain itself gives equality at the finite level n.
-/

theorem idxBelow_le_script (hR : presents (· ≤ 2) false R) (v : Script F N 0 t x)
    (ps : IsLeast {z | Play R (fun _ => 0) 0 t 0 z} y)
    (small : ∀ a ∈ canonicalRange 2, a < y → Ended R N a) : idxBelow y ≤ x := by
  induction y using WellFoundedLT.induction generalizing t x with
  | ind y ih =>
    apply idxBelow_le_of
    intro w wy
    obtain ⟨s, vs, p⟩ := small _ w.2 wy
    obtain ⟨b, q⟩ := script_exists F vs
    rw [← idxBelow_eq_valueIndex]
    exact Order.succ_le_of_lt ((ih _ wy q p (fun _ h l => small _ h (l.trans wy))).trans_lt
      ((endpoint_lt_iff hR p ps q v).mp wy))

theorem idxBelow_le_thetaSup (hR : presents (· ≤ 2) false R) (F : Frame) (hN : 0 < N)
    (small : ∀ a ∈ canonicalRange 2, a < y → Ended R N a) :
    idxBelow y ≤ thetaSup F.Ω N 0 := by
  apply idxBelow_le_of
  intro w wy
  obtain ⟨s, vs, p⟩ := small _ w.2 wy
  obtain ⟨b, q⟩ := script_exists F vs
  rw [← idxBelow_eq_valueIndex]
  exact Order.succ_le_of_lt ((idxBelow_le_script hR q p
    (fun _ h l => small _ h (l.trans wy))).trans_lt (q.bound hN))

theorem index_eq_thetaSup (hR : presents (· ≤ 2) false R) (F : Frame)
    (small : ∀ a ∈ canonicalRange 2, a < chainValue (n+2) → Ended R (n+1) a) :
    nativeChainIndex n = thetaSup F.Ω (n+1) 0 := by
  refine le_antisymm ?_ (HeightWilkenPattern.calibrated F n).1
  rw [nativeChainIndex, ← idxBelow_eq_valueIndex]
  exact idxBelow_le_thetaSup hR F (Nat.zero_lt_succ n) small

theorem index_eq_towerID (hR : presents (· ≤ 2) false R)
    (small : ∀ a ∈ canonicalRange 2, a < chainValue (n+2) → Ended R (n+1) a) :
    nativeChainIndex n = towerID n := by
  rw [towerID_eq_thetaSup]
  exact index_eq_thetaSup hR ⟨stdΩ, stdLadder, stdΩ_zero⟩ small

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.idxBelow_le_script
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.idxBelow_le_thetaSup
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.index_eq_thetaSup
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.index_eq_towerID

