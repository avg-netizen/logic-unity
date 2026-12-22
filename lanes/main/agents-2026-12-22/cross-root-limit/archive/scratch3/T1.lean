import LogicUnity.CrossRepo.RoadCrossRootLimitShapes

/-!
# CROSS-ROOT: one twin per class of bases, and the general closing-row program
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X Y B : Pat} {a b z zB zU : O}

/-! ## A single jumping step over any epsilon base -/

/-- **The closing row over a jumping step**, over any epsilon base. -/
theorem jump_close {L : ℕ → Pat} {G : O → O} (j : Jumps L G) (hU : Block U z)
    (e : (ω:O)^z = z) (l : 0 < U.length) :
    Block (closeAt U (L (slot U))) (G (offset G z + ω)) := by
  have adv := tail_advances j e (offset_next j.normal z).symm
  have hU0 : Block U (pre z (fun ξ => G (offset G z + ξ)) 0) := by
    rw [pre_zero]
    exact hU
  have cl := advances_close adv hU0 l
  rw [zero_add,pre_absorb _ _ (Ordinal.one_add_omega0)] at cl
  exact cl

/-- Its finite sequences. -/
theorem jump_seq {L : ℕ → Pat} {G : O → O} (j : Jumps L G) (hU : Block U z)
    (e : (ω:O)^z = z) (l : 0 < U.length) (t : ℕ) :
    Block (Product.sequence U (L (slot U)) (t+1)) (G (offset G z + t)) := by
  have adv := tail_advances j e (offset_next j.normal z).symm
  have hU0 : Block U (pre z (fun ξ => G (offset G z + ξ)) 0) := by
    rw [pre_zero]
    exact hU
  have s := adv.toSegment.repeat_rank adv.step hU0 l (t+1)
  have ct : (0:O) + 1 * ((t+1 : ℕ) : O) = 1 + (t : O) := by
    rw [zero_add,one_mul]
    norm_cast
    omega
  rw [ct,pre_add] at s
  exact s

/-- **The class of a base**: two bases, the second between the first and a finite sequence over
the first, have the same closing rank. -/
theorem class_eq {G : O → O} (nG : IsNormal G) (t : ℕ) (lo : zB ≤ zU)
    (hi : zU < G (offset G zB + t)) : offset G zU + ω = offset G zB + ω := by
  have pB := next_spec nG zB
  have pU := next_spec nG zU
  have c1 : offset G zB ≤ offset G zU := by
    have x : nextOf G zB ≤ nextOf G zU := pB.2 ⟨lo.trans_lt pU.1.1,pU.1.2⟩
    rw [← offset_next nG zB,← offset_next nG zU] at x
    exact nG.strictMono.le_iff_le.mp x
  have c2 : offset G zU ≤ offset G zB + t := by
    have x : nextOf G zU ≤ G (offset G zB + t) := pU.2 ⟨hi,_,rfl⟩
    rw [← offset_next nG zU] at x
    exact nG.strictMono.le_iff_le.mp x
  have small : offset G zU - offset G zB < ω :=
    ((Ordinal.sub_le).mpr c2).trans_lt (Ordinal.natCast_lt_omega0 t)
  conv_lhs => rw [← Ordinal.add_sub_cancel_of_le c1]
  rw [add_assoc,Ordinal.add_omega0 small]

/-- **One twin per class, selected by comparison.** If the rank of the base `U` lies between
the rank of `B` and the rank of some finite sequence over `B`, the closing rows over `U` and
over `B` have the same rank. -/
theorem jump_twin {L : ℕ → Pat} {G : O → O} (j : Jumps L G) (hB : Block B zB)
    (eB : (ω:O)^zB = zB) (lB : 0 < B.length) (hU : Block U zU) (eU : (ω:O)^zU = zU)
    (lU : 0 < U.length) (t : ℕ) {y x : O}
    (hy : HasRankRaw (stem ++ Product.sequence B (L (slot B)) (t+1)) y) (lo : zB ≤ zU)
    (hi : zU < y) (hx : HasRankRaw (stem ++ closeAt B (L (slot B))) x) :
    HasRankRaw (stem ++ closeAt U (L (slot U))) x := by
  obtain rfl := hasRankRaw_unique hy (jump_seq j hB eB lB t).rank
  obtain rfl := hasRankRaw_unique hx (jump_close j hB eB lB).rank
  rw [← class_eq j.normal t lo hi]
  exact (jump_close j hU eU lU).rank

/-- The same for a step that adds β to the index of a normal function, over bases that are
points of the function. -/
theorem acts_twin {T' : ℕ → Pat} {F' : O → O} {β αB αU : O} (sg : Segment T')
    (nF : IsNormal F') (act : Acts T' F' β) (hβ : 0 < β) (hU : Block U (F' αU))
    (lU : 0 < U.length) (t : ℕ) (lo : F' αB ≤ F' αU) (hi : F' αU < F' (αB + β * t)) :
    Block (closeAt U (T' (slot U))) (F' (αB + β * ω)) := by
  have c1 : αB ≤ αU := nF.strictMono.le_iff_le.mp lo
  have c2 : αU < αB + β * t := nF.strictMono.lt_iff_lt.mp hi
  have d : αU - αB < β * t := (Ordinal.sub_lt_of_le c1).mpr c2
  have e : αU + β * ω = αB + β * ω := by
    conv_lhs => rw [← Ordinal.add_sub_cancel_of_le c1]
    rw [add_assoc]
    congr 1
    apply le_antisymm
    · calc αU - αB + β * ω ≤ β * t + β * ω := add_le_add_left d.le _
        _ = β * ω := by rw [← mul_add,Ordinal.natCast_add_omega0]
    · exact le_add_self
  rw [← e]
  exact acts_close sg nF act hβ hU lU

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.jump_close
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.jump_twin
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.acts_twin
