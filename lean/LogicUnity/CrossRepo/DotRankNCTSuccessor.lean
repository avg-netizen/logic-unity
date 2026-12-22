import LogicUnity.CrossRepo.DotRankNCTCofinal
import LogicUnity.CrossRepo.DotRankTransientMoveSound

namespace LogicUnity.CrossRepo.DotRankNCTSuccessor

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.BOPath BOPath.Above BOPath.Above.Product
open LogicUnity.CrossRepo.RoadRankA LogicUnity.CrossRepo.RoadRankC
open LogicUnity.CrossRepo.DotRankNCTIterate DotRankNCTCofinal
open LogicUnity.CrossRepo.DotRankTransientMoveJump DotRankTransientMoveSound
open U3
open scoped Ordinal

private abbrev Rk := Ordinal.{0}

/-- The head and shift obligations are independent of the term's case.
A rank-advance proof is the only remaining obligation at a strict limit. -/
theorem sound_iter_of_takes (x : U3) (α : Rk)
    (K : ∀ {T : ℕ → Pat} {G : Rk → Rk}, Jumps T G → Takes (nctRows x T) (iter α G)) :
    (nctOp x (iter α)).Sound := by
  refine ⟨by simp [nctOp],?_,?_,?_,?_⟩
  · intro j q
    have L : (tail j q).length = 6 := rfl
    simp [nctOp,L,length_enc3]
  · intro j q d H J
    change liftAt q d (tail j q ++ enc3 x q 0 0 (q+6)) =
      tail j (q+d) ++ enc3 x (q+d) 0 0 (q+d+6)
    rw [lift_append,tail_lift H J,lift_enc3_root x (by omega) le_rfl (by omega)]
    rw [show q+6+d = q+d+6 by omega]
  · intro T G J
    rw [nct_op]
    refine ⟨nct_segment J x,iter_normal_any _ _,?_,K J⟩
    intro y
    change (ω : Rk) ^ (iter α G y) = iter α G y
    rw [←iter_keeps_base J α y]
    exact J.eps _
  · intro T G J y
    exact iter_keeps_base J α y

theorem nct_nil_sound : (nctOp U3.nil (iter (t3 U3.nil))).Sound := by
  have Z : t3 U3.nil = 0 := rfl
  rw [Z,iter_zero]
  simpa [nctOp,enc3,size3,large] using large_sound

theorem t3_leaf (i : U3) : t3 (U3.child i U3.nil) = t3 i+1 := by
  change t3 i + (ω : Rk) ^ (0 : Rk) = t3 i+1
  rw [opow_zero]

/-- A relocated last top leaf is literally the diagonal tag over the
relocated previous term, independent of the old block and its length. -/
theorem nct_succ_sound {i : U3} (H : (nctOp i (iter (t3 i))).Sound) :
    (nctOp (U3.child i U3.nil) (iter (t3 (U3.child i U3.nil)))).Sound := by
  rw [t3_leaf]
  apply sound_iter_of_takes
  intro T G J
  have E : ((nctOp i (iter (t3 i))).diag).op T = nctRows (.child i .nil) T := by
    funext j
    simp [TailOp.op,TailOp.diag,nctOp,nctRows,enc3,List.append_assoc,Nat.add_assoc]
  rw [←E,iter_succ_general J.normal]
  exact (H.diag.jumps J).step

#print axioms sound_iter_of_takes
#print axioms nct_nil_sound
#print axioms nct_succ_sound
end LogicUnity.CrossRepo.DotRankNCTSuccessor
