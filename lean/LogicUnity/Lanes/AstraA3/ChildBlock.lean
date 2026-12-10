import LogicUnity.Lanes.AstraA3.TwoMarkers
import LogicUnity.Lanes.AstraA2.NamedBound

namespace LogicUnity.Lanes.AstraA3
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5 LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators

def flatStart (a : ℕ) : Pat :=
  [nodeRow 0 a,nodeRow a (a+1),([a,a+1,a+2,a+3],1),([a,a+1,a+2,a+3,a+4],2)]

theorem flat_emit (a d : ℕ) : (flatTerm d).word.emit emptyRegs a =
    flatStart a ++ CopyChild.heads [a,a+1,a+2,a+3] 3 (a+4) d := by
  simp [flatTerm,atUnit,Term.word,Word.join,Word.empty,Word.headed,Tag.row,Tag.down,emptyRegs,
    bare_rows,flatStart,Nat.add_assoc]

theorem childBlock_rows (a : ℕ) : childBlock a =
    (flatStart a ++ CopyChild.heads [a,a+1,a+2,a+3] 3 (a+4) 1) ++ [nodeRow (a+4) (a+5)] := by
  simp [childBlock,headBlock,startBlock,AstraA.markers,enc5,size5,CopyChild.heads,flatStart,Nat.add_assoc]

theorem childBlock_E (R : Pat) (a : ℕ) (ha : (base ++ R).length+1 = a) (m : ℕ) :
    E ((base ++ R) ++ childBlock a) m = some ((base ++ R) ++ (flatTerm (2^m)).word.emit emptyRegs a) := by
  rw [childBlock_rows,flat_emit,← List.append_assoc,← List.append_assoc,← List.append_assoc,
    E_concat,fromEnd_nodeRow (by omega)]
  apply Eq.trans (CopyChild.iter_heads (pre := (base ++ R) ++ flatStart a)
    (by simp [flatStart] at ha ⊢; omega) (by omega)
    (by intro v hv; simp at hv; omega) m 1)
  rw [one_mul]

theorem predicted_strict : StrictMono predicted := by
  intro d n h
  exact (isNormal_opow one_lt_omega0).strictMono ((isNormal_opow one_lt_omega0).strictMono
    (strict_B (calibrates 0).expansive 0 h))

theorem dyadic_candidate : (⨆ m : ℕ, predicted (2^(m+1))) = candidate := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => Ordinal.le_iSup predicted _
  · apply Ordinal.iSup_le
    intro n
    exact (predicted_strict.monotone (show n ≤ 2^(n+1) by
      exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ n)))).trans
      (Ordinal.le_iSup (fun m : ℕ => predicted (2^(m+1))) n)

theorem rank_childBlock {R : Pat} {β : O} {a : ℕ} (ha : (base ++ R).length+1 = a)
    (hs : Stable (base ++ R)) (hr : HasRankRaw (base ++ R) β) :
    HasRankRaw ((base ++ R) ++ childBlock a) (β+candidate) := by
  rw [← dyadic_candidate,(isNormal_add_right β).map_iSup Ordinal.bddAbove_of_small]
  apply HasRankRaw.lim _ _ _ (fun m => childBlock_E _ _ ha (m+1))
  · intro m
    let d := 2^(m+1)
    have val : (flatTerm d).eval.val = predicted d :=
      hasRankRaw_unique (flatTerm d).rank (flat_rows d ▸ raw_flat d)
    have H := rank_append hs hr (flatTerm d)
    rw [val,Cursor.read_eq] at H
    simpa only [Cursor.start,Cursor.front,ha] using H
  · rw [childBlock,← List.append_assoc,List.append_assoc base R,case_node,if_neg (by omega)]

theorem first_pair_exact : HasRankRaw (paired 1) (ω^ω+candidate) := by
  apply rank_of_moves first_pair_moves
  exact rank_childBlock (R := [nodeRow 0 3,Named.fourth]) (a := 5) rfl
    (stable_of_local (by decide)) raw_fourth

end LogicUnity.Lanes.AstraA3

#print axioms LogicUnity.Lanes.AstraA3.rank_childBlock
#print axioms LogicUnity.Lanes.AstraA3.first_pair_exact
