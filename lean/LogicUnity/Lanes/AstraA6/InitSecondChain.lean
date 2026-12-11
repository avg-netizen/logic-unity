import LogicUnity.Lanes.AstraA6.InitCrossReturn

/-! The second completion follows the first completed suffix back through
the old prefix. Inserting a stem band does not change the number of
chain entries, even though it increases the chain's starting address. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def core : Pat := firstInitPrefix++initGapTail
private def pivot (p : Pat) (y : ℕ) : ℕ := fromEnd (p.getD (y-1) ([],0)).1 3

private theorem core_len : core.length=132 := by decide

private theorem local_pivots : ∀ i : Fin 132,
    pivot core (i.val+1) < i.val+1 ∧ (i.val+1 < 70 → pivot core (i.val+1) < 70) := by decide

private theorem body_pivot (k y : ℕ) (y0 : 0<y) (y132 : y≤132) (Q : Pat) :
    pivot (initCrossBody k++Q) (sh 70 k y)=sh 70 k (pivot core y) := by
  have L := init_gap_body_length k
  change (initCrossBody k).length=132+k at L
  have shIn : sh 70 k y-1<(initCrossBody k).length := by
    rw [L]
    unfold sh; split <;> omega
  unfold pivot
  rw [List.getD_append _ _ _ _ shIn]
  have R : initCrossBody k=
      (firstInitPrefix++initGapBand k)++initGapTail.map (mapRow (sh 70 k)) := by
    simp [initCrossBody,GapCopy.frame,initGapBand,fixedStemRows_length,firstInitPrefix_length]
  by_cases low : y<70
  · have low' : sh 70 k y=y := if_pos low
    have idx : y-1<firstInitPrefix.length := by rw [firstInitPrefix_length]; omega
    have idx' : y-1<(firstInitPrefix++initGapBand k).length := by simp; omega
    have B := (local_pivots ⟨y-1,by omega⟩).2
    have eq : y-1+1=y := by omega
    rw [eq] at B
    have fix : sh 70 k (pivot core y)=pivot core y := if_pos (B low)
    rw [low',R,List.getD_append _ _ _ _ idx',List.getD_append _ _ _ _ idx]
    change fromEnd (firstInitPrefix.getD (y-1) ([],0)).1 3 = sh 70 k (pivot core y)
    rw [fix]
    exact congrArg (fromEnd · 3) (congrArg Prod.fst
      (List.getD_append firstInitPrefix initGapTail _ _ idx).symm)
  · have low' : sh 70 k y=y+k := if_neg low
    have D : (firstInitPrefix++initGapBand k).length=69+k := by
      simp [firstInitPrefix_length,initGapBand,fixedStemRows_length]
    have idx : firstInitPrefix.length≤y-1 := by rw [firstInitPrefix_length]; omega
    have idx' : (firstInitPrefix++initGapBand k).length≤y+k-1 := by rw [D]; omega
    have ix : y+k-1-(firstInitPrefix++initGapBand k).length=y-1-firstInitPrefix.length := by
      rw [D,firstInitPrefix_length]; omega
    rw [low',R,List.getD_append_right _ _ _ _ idx',ix]
    rw [show core=firstInitPrefix++initGapTail from rfl,List.getD_append_right _ _ _ _ idx]
    change fromEnd ((initGapTail.map (mapRow (sh 70 k))).getD _ (mapRow (sh 70 k) ([],0))).1 3=_
    rw [List.getD_map]
    exact GapCopy.fromEnd_sh (by decide) _ _

private theorem chain_trans (k y f g : ℕ) (y132 : y≤132) (fy : y≤f) (gy : y≤g) (Q : Pat) :
    chainXs (initCrossBody k++Q) 2 g (sh 70 k y)=
      (chainXs core 2 f y).map (sh 70 k) := by
  induction y using Nat.strong_induction_on generalizing f g with
  | h y ih =>
    by_cases hi : 2<y
    · have strip : 2<sh 70 k y := by unfold sh; split <;> omega
      have yp : pivot core y<y := by
        have W := (local_pivots ⟨y-1,by omega⟩).1
        rwa [show y-1+1=y by omega] at W
      cases f with
      | zero => omega
      | succ f =>
        cases g with
        | zero => omega
        | succ g =>
          rw [chainXs,if_pos strip,chainXs,if_pos hi,List.map_cons]
          change sh 70 k y :: chainXs (initCrossBody k++Q) 2 g (pivot (initCrossBody k++Q) (sh 70 k y))=
            sh 70 k y :: (chainXs core 2 f (pivot core y)).map (sh 70 k)
          rw [body_pivot k y (by omega) y132 Q,ih (pivot core y) yp f g (by omega) (by omega) (by omega)]
    · have sh_eq : sh 70 k y=y := if_pos (by omega)
      rw [sh_eq,chainXs_stop _ hi,chainXs_stop _ hi,List.map_singleton,sh_eq]

def initSecondEntries (k : ℕ) : List ℕ :=
  (((chainXs core 2 132 132).map (sh 70 k)).drop 1).dropLast

theorem init_second_completion_chain (k : ℕ) (Q : Pat) :
    ((chainXs (initCrossBody k++Q) 2 (132+k) (132+k)).drop 1).dropLast=initSecondEntries k := by
  have W := chain_trans k 132 132 (132+k) le_rfl le_rfl (by omega) Q
  rw [show sh 70 k 132=132+k from if_neg (by decide)] at W
  rw [W,initSecondEntries]

theorem init_second_entries_length (k : ℕ) : (initSecondEntries k).length=127 := by
  simp only [initSecondEntries,List.length_dropLast,List.length_drop,List.length_map]
  decide

end LogicUnity.Lanes.AstraA6
