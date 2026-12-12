import LogicUnity.Lanes.AstraA6.InitFifthBand

/-! A fourth independent cut above the first three retained width bands. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def fifthAnchor : Row × ℕ := ([323,324,325,389,390,391],3)
def fifthSeed : Row × ℕ := ([323,324,325,326,389,390,391,392],4)
def fifthRefStem : Row := [323,324,325,326,389,390]
def fifthRefBand (n : ℕ) : Pat := fixedStemRows fifthRefStem 4 391 n
def fifthRefTail : Pat := fourthRefTail++[fifthAnchor]
def fourthGapRef : Pat := thirdGapRef++fifthRefTail
def fourthGapMap (n : ℕ) : ℕ→ℕ := thirdGapMap n ∘ sh 391 n
def fourthGapFrame (n : ℕ) (X : Pat) : Pat :=
  thirdGapFrame n (fifthRefTail++fifthRefBand n++X.map (mapRow (sh 391 n)))

theorem fourthGapRef_length : fourthGapRef.length=390 := by decide

private theorem fifth_band_shift (n k : ℕ) :
    (fifthRefBand k).map (mapRow (thirdGapMap n))=
      fixedStemRows (fifthCopyHeader n) 4 (391+3*n) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    simp only [fifthRefBand,fixedStemRows,List.map_append,List.map_singleton] at ih ⊢
    rw [ih]
    simp only [fifthRefStem,fifthCopyHeader,fifthDest, mapRow,List.map_append,List.map_cons,List.map_nil]
    have S (x : ℕ) (h : 263≤x) := map_three_full n x h
    simp only [S 323 (by decide),S 324 (by decide),S 325 (by decide),S 326 (by decide),
      S 389 (by decide), S 390 (by decide),S (391+k) (by omega),S (391+k+1) (by omega)]
    simp only [show 391+k+3*n=391+3*n+k by omega,
      show 391+k+1+3*n=391+3*n+k+1 by omega]

private theorem fifth_anchor_shift (n : ℕ) :
    mapRow (thirdGapMap n) fifthAnchor=
      ([323+3*n,324+3*n,325+3*n,389+3*n,fifthDest n,391+3*n],3) := by
  simp only [fifthAnchor, mapRow,List.map_cons,List.map_nil, fifthDest,
    map_three_full n 323 (by decide),map_three_full n 324 (by decide),map_three_full n 325 (by decide),
    map_three_full n 389 (by decide),map_three_full n 390 (by decide),map_three_full n 391 (by decide)]

private theorem fifth_seed_shift (n : ℕ) :
    mapRow (fourthGapMap n) fifthSeed=
      ([323+3*n,324+3*n,325+3*n,326+3*n,389+3*n,fifthDest n,391+3*n+n,391+3*n+n+1],4) := by
  unfold fourthGapMap
  simp only [fifthSeed,mapRow,List.map_cons,List.map_nil,Function.comp_apply,sh,
    if_pos (by decide : (323:ℕ)<391),if_pos (by decide : (324:ℕ)<391),
    if_pos (by decide : (325:ℕ)<391),if_pos (by decide : (326:ℕ)<391),
    if_pos (by decide : (389:ℕ)<391),if_pos (by decide : (390:ℕ)<391),
    if_neg (by decide : ¬(391:ℕ)<391),if_neg (by decide : ¬(392:ℕ)<391),
    map_three_full n 323 (by decide),map_three_full n 324 (by decide),map_three_full n 325 (by decide),
    map_three_full n 326 (by decide),map_three_full n 389 (by decide),map_three_full n 390 (by decide),
    map_three_full n (391+n) (by omega),map_three_full n (392+n) (by omega),fifthDest,
    show 391+n+3*n=391+3*n+n by omega,show 392+n+3*n=391+3*n+n+1 by omega]

theorem init_fifth_frame (n : ℕ) :
    initFifthState n=fourthGapFrame n []++[mapRow (fourthGapMap n) fifthSeed] := by
  rw [initFifthState,initFifthBody,initFifthCopy,fourthGapFrame]
  simp only [List.map_nil,List.append_nil,thirdGapFrame_rows,fifthRefTail,List.map_append,
    List.map_singleton,fifth_anchor_shift,fifth_band_shift,fifth_seed_shift,fixedStemRows,
    fifthCopyHeader,fifthDest,List.append_assoc]
  rfl

theorem fourth_gap_reference_local : LocallyStable fourthGapRef := by
  rw [fourthGapRef,fifthRefTail,fourthRefTail,←List.append_assoc,←List.append_assoc]
  exact locals_append_even (locals_append_even (locals_append_even
    (by decide : ∀ z∈thirdGapRef, suitable z.1=true → Local thirdGapRef z)
    (third_fill_even 0)) (by decide)) (by decide)

private theorem fifth_insert_local (n : ℕ) : LocallyStable (fourthGapRef++fifthRefBand n) :=
  locals_append_even fourth_gap_reference_local (fun z hz=>init_even_band _ _ _ (by rfl) z hz)

theorem init_four_frame_move (n : ℕ) {X : Pat} {t s : Row × ℕ}
    (C : SingletonChart (fourthGapRef++X) t s)
    (safe : ∀ j∈([71,135,263,391] : List ℕ), C.Safe j) :
    Raw.case (fourthGapFrame n X++[mapRow (fourthGapMap n) t])=.M ∧
      M (fourthGapFrame n X++[mapRow (fourthGapMap n) t])=
        some (fourthGapFrame n X++[mapRow (fourthGapMap n) s]) := by
  have len : fourthGapRef.length+1=391 := by rw [fourthGapRef_length]
  have two : 2≤fourthGapRef.length := by rw [fourthGapRef_length]; decide
  have B : C.Safe (fourthGapRef.length+1) := by rw [len]; exact safe 391 (by decide)
  let Q := C.insert two B (fifth_insert_local n)
  let Y := fifthRefTail++fifthRefBand n++X.map (mapRow (sh 391 n))
  have e : frame fourthGapRef (fifthRefBand n) X=thirdGapRef++Y := by
    unfold frame
    rw [len]
    simp only [fifthRefBand,fixedStemRows_length,fourthGapRef,Y,List.append_assoc]
  have Qsafe (j : ℕ) (mem : j∈([71,135,263] : List ℕ)) : (Q.rebase e).Safe j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    apply (Q.rebase_safe e j).mpr
    apply C.insert_safe_below two B (fifth_insert_local n) (by rw [len]; rcases mem with rfl|rfl|rfl <;> decide)
    exact safe j (by simp; rcases mem with rfl|rfl|rfl <;> simp)
  have W := init_three_frame_move n (Q.rebase e) Qsafe
  simpa only [fourthGapFrame,fourthGapMap,Y,mapRow,List.map_map,Function.comp_apply,
    fifthRefBand,fixedStemRows_length,len] using W

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_four_frame_move
