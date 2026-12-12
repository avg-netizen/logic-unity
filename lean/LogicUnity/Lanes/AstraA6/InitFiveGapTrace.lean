import LogicUnity.Lanes.AstraA6.InitSixthBand

/-! The move-317 copy yields a fifth independent width cut. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def sixthAnchor : Row × ℕ := ([451,452,453,515,516,517],3)
def sixthSeed : Row × ℕ := ([451,452,453,454,515,516,517,518],4)
def sixthRefStem : Row := [451,452,453,454,515,516]
def sixthRefBand (n : ℕ) : Pat := fixedStemRows sixthRefStem 4 517 n
def sixthRefTail : Pat := fifthFill 0++[sixthAnchor]
def fifthGapRef : Pat := fourthGapRef++sixthRefTail
def fifthGapMap (n : ℕ) : ℕ→ℕ := fourthGapMap n ∘ sh 517 n
def fifthGapFrame (n : ℕ) (X : Pat) : Pat :=
  fourthGapFrame n (sixthRefTail++sixthRefBand n++X.map (mapRow (sh 517 n)))

theorem fifthGapRef_length : fifthGapRef.length=516 := by decide

private theorem sixth_band_shift (n k : ℕ) :
    (sixthRefBand k).map (mapRow (fourthGapMap n))=
      fixedStemRows (sixthCopyHeader n) 4 (517+4*n) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    simp only [sixthRefBand,fixedStemRows,List.map_append,List.map_singleton] at ih ⊢
    rw [ih]
    simp only [sixthRefStem,sixthCopyHeader,sixthDest,mapRow,List.map_append,List.map_cons,List.map_nil]
    have S (x : ℕ) (h : 391≤x) := map_four_full n x h
    simp only [S 451 (by decide),S 452 (by decide),S 453 (by decide),S 454 (by decide),
      S 515 (by decide),S 516 (by decide),S (517+k) (by omega),S (517+k+1) (by omega)]
    simp only [show 517+k+4*n=517+4*n+k by omega,
      show 517+k+1+4*n=517+4*n+k+1 by omega]

private theorem sixth_anchor_shift (n : ℕ) :
    mapRow (fourthGapMap n) sixthAnchor=
      ([451+4*n,452+4*n,453+4*n,515+4*n,sixthDest n,517+4*n],3) := by
  simp only [sixthAnchor,mapRow,List.map_cons,List.map_nil,sixthDest,
    map_four_full n 451 (by decide),map_four_full n 452 (by decide),map_four_full n 453 (by decide),
    map_four_full n 515 (by decide),map_four_full n 516 (by decide),map_four_full n 517 (by decide)]

private theorem sixth_seed_shift (n : ℕ) :
    mapRow (fifthGapMap n) sixthSeed=
      ([451+4*n,452+4*n,453+4*n,454+4*n,515+4*n,sixthDest n,517+4*n+n,517+4*n+n+1],4) := by
  simp only [fifthGapMap,sixthSeed,mapRow,List.map_cons,List.map_nil,Function.comp_apply,sh,
    if_pos (by decide : (451:ℕ)<517),if_pos (by decide : (452:ℕ)<517),
    if_pos (by decide : (453:ℕ)<517),if_pos (by decide : (454:ℕ)<517),
    if_pos (by decide : (515:ℕ)<517),if_pos (by decide : (516:ℕ)<517),
    if_neg (by decide : ¬(517:ℕ)<517),if_neg (by decide : ¬(518:ℕ)<517),
    map_four_full n 451 (by decide),map_four_full n 452 (by decide),map_four_full n 453 (by decide),
    map_four_full n 454 (by decide),map_four_full n 515 (by decide),map_four_full n 516 (by decide),
    map_four_full n (517+n) (by omega),map_four_full n (518+n) (by omega),sixthDest,
    show 517+n+4*n=517+4*n+n by omega,show 518+n+4*n=517+4*n+n+1 by omega]

theorem init_sixth_frame (n : ℕ) :
    initSixthState n=fifthGapFrame n []++[mapRow (fifthGapMap n) sixthSeed] := by
  rw [initSixthState,initSixthBody,initSixthCopy,fifthGapFrame]
  simp only [List.map_nil,List.append_nil]
  rw [fourthGapFrame_rows n (fifthFill 0),
    fourthGapFrame_rows n (sixthRefTail++sixthRefBand n)]
  simp only [sixthRefTail,List.map_append,
    List.map_singleton,sixth_anchor_shift,sixth_band_shift,sixth_seed_shift,fixedStemRows,
    sixthCopyHeader,sixthDest,List.append_assoc]
  rfl

theorem fifth_gap_reference_local : LocallyStable fifthGapRef := by
  unfold fifthGapRef sixthRefTail
  rw [←List.append_assoc]
  exact locals_append_even (locals_append_even fourth_gap_reference_local (fifth_fill_even 0)) (by decide)

private theorem sixth_insert_local (n : ℕ) : LocallyStable (fifthGapRef++sixthRefBand n) :=
  locals_append_even fifth_gap_reference_local (fun z hz=>init_even_band _ _ _ (by rfl) z hz)

theorem init_five_frame_move (n : ℕ) {X : Pat} {t s : Row × ℕ}
    (C : SingletonChart (fifthGapRef++X) t s)
    (safe : ∀ j∈([71,135,263,391,517] : List ℕ), C.Safe j) :
    Raw.case (fifthGapFrame n X++[mapRow (fifthGapMap n) t])=.M ∧
      M (fifthGapFrame n X++[mapRow (fifthGapMap n) t])=
        some (fifthGapFrame n X++[mapRow (fifthGapMap n) s]) := by
  have len : fifthGapRef.length+1=517 := by rw [fifthGapRef_length]
  have two : 2≤fifthGapRef.length := by rw [fifthGapRef_length]; decide
  have B : C.Safe (fifthGapRef.length+1) := by rw [len]; exact safe 517 (by decide)
  let Q := C.insert two B (sixth_insert_local n)
  let Y := sixthRefTail++sixthRefBand n++X.map (mapRow (sh 517 n))
  have e : frame fifthGapRef (sixthRefBand n) X=fourthGapRef++Y := by
    unfold frame
    rw [len]
    simp only [sixthRefBand,fixedStemRows_length,fifthGapRef,Y,List.append_assoc]
  have Qsafe (j : ℕ) (mem : j∈([71,135,263,391] : List ℕ)) : (Q.rebase e).Safe j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    apply (Q.rebase_safe e j).mpr
    apply C.insert_safe_below two B (sixth_insert_local n)
      (by rw [len]; rcases mem with rfl|rfl|rfl|rfl <;> decide)
    exact safe j (by rcases mem with rfl|rfl|rfl|rfl <;> decide)
  have W := init_four_frame_move n (Q.rebase e) Qsafe
  simpa only [fifthGapFrame,fifthGapMap,Y,mapRow,List.map_map,Function.comp_apply,
    sixthRefBand,fixedStemRows_length,len] using W

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_five_frame_move
