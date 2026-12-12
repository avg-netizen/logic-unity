import LogicUnity.Lanes.AstraA6.FirstLimitCopy

/-! # Copy intervals at the three boundaries of the BO trace induction -/

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.OpusA6
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA.Relocation LogicUnity.Lanes.AstraA2

theorem paired_copyWindow (n : ℕ) : CopyWindow (paired (n+1)) := by
  constructor
  · rw [paired_length]
    omega
  · let j := 5+2*n
    have he : paired (n+1) = (paired n ++ [nodeRow 0 j]) ++ [start j] := by
      simp [paired,Named.pairs,Named.pair,start,j,List.append_assoc]
    rw [he,List.getLastD_concat]
    simp (disch := omega) [start,j,fromEnd,List.pairwise_cons,List.getElem?_cons_zero]
    omega

theorem pair_mid_copyWindow (n : ℕ) :
    CopyWindow (anchor (2*n+5) (PairMoves.history n) ++ [longLast (2*n+5)]) := by
  constructor
  · simp [anchor,owner,base]
  · rw [List.getLastD_concat]
    simp (disch := omega) [longLast,fromEnd,List.pairwise_cons,List.getElem?_cons_zero]

theorem shifted_limit_copyWindow (n : ℕ) :
    CopyWindow (headerShift (2*(n+1)+5) (head (n+1)) (L (n+1))) := by
  let c := 2*(n+1)+5
  let a := (n+1)*(n+1+4)
  obtain ⟨xs,hxs⟩ := L_base_tail n
  rw [lastTwo_eq_tailPair] at hxs
  change L (n+1) = base ++ xs ++ tailPair a at hxs
  constructor
  · simp only [headerShift,List.length_append,head_length]
    omega
  · change (let r := (headerShift c (head (n+1)) (L (n+1))).getLastD ([],0); _)
    have hr : (headerShift c (head (n+1)) (L (n+1))).getLastD ([],0) =
        ([c,c+1,c+2,a+4+c,a+5+c,a+6+c],3) := by
      rw [hxs]
      simp [headerShift,base,tailPair,relRow_false,List.getLast?_cons,Nat.add_comm 1 c,
        Nat.add_comm 2 c]
    rw [hr]
    simp (disch := omega) [fromEnd,List.pairwise_cons,List.getElem?_cons_zero,c]
    omega

end LogicUnity.Lanes.AstraA6
