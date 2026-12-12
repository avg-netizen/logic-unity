import LogicUnity.Lanes.AstraA6.InitEighthBand

/-! The move-622 copy yields a seventh independent width cut. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 3500000

def eighthAnchor : Row × ℕ := ([701,702,703,761,762,763],3)
def eighthSeed : Row × ℕ := ([701,702,703,704,761,762,763,764],4)
def eighthRefStem : Row := [701,702,703,704,761,762]
def eighthRefBand (n : ℕ) : Pat := fixedStemRows eighthRefStem 4 763 n
def eighthRefTail : Pat := seventhFill 0++[eighthAnchor]
def seventhGapRef : Pat := sixthGapRef++eighthRefTail
def seventhGapMap (n : ℕ) : ℕ→ℕ := sixthGapMap n ∘ sh 763 n
def seventhGapFrame (n : ℕ) (X : Pat) : Pat :=
  sixthGapFrame n (eighthRefTail++eighthRefBand n++X.map (mapRow (sh 763 n)))

theorem seventhGapRef_length : seventhGapRef.length=762 := by decide

private theorem eighth_band_shift (n k : ℕ) :
    (eighthRefBand k).map (mapRow (sixthGapMap n))=
      fixedStemRows (eighthCopyHeader n) 4 (763+6*n) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    simp only [eighthRefBand,fixedStemRows,List.map_append,List.map_singleton] at ih ⊢
    rw [ih]
    simp only [eighthRefStem,eighthCopyHeader,eighthDest,mapRow,List.map_append,List.map_cons,List.map_nil]
    have S (x : ℕ) (h : 641≤x) := map_six_full n x h
    simp only [S 701 (by decide),S 702 (by decide),S 703 (by decide),S 704 (by decide),
      S 761 (by decide),S 762 (by decide),S (763+k) (by omega),S (763+k+1) (by omega)]
    simp only [show 763+k+6*n=763+6*n+k by omega,
      show 763+k+1+6*n=763+6*n+k+1 by omega]

private theorem eighth_anchor_shift (n : ℕ) :
    mapRow (sixthGapMap n) eighthAnchor=
      ([701+6*n,702+6*n,703+6*n,761+6*n,eighthDest n,763+6*n],3) := by
  simp only [eighthAnchor,mapRow,List.map_cons,List.map_nil,eighthDest,
    map_six_full n 701 (by decide),map_six_full n 702 (by decide),map_six_full n 703 (by decide),
    map_six_full n 761 (by decide),map_six_full n 762 (by decide),map_six_full n 763 (by decide)]

private theorem eighth_seed_shift (n : ℕ) :
    mapRow (seventhGapMap n) eighthSeed=
      ([701+6*n,702+6*n,703+6*n,704+6*n,761+6*n,eighthDest n,763+6*n+n,763+6*n+n+1],4) := by
  simp only [seventhGapMap,eighthSeed,mapRow,List.map_cons,List.map_nil,Function.comp_apply,sh,
    if_pos (by decide : (701:ℕ)<763),if_pos (by decide : (702:ℕ)<763),
    if_pos (by decide : (703:ℕ)<763),if_pos (by decide : (704:ℕ)<763),
    if_pos (by decide : (761:ℕ)<763),if_pos (by decide : (762:ℕ)<763),
    if_neg (by decide : ¬(763:ℕ)<763),if_neg (by decide : ¬(764:ℕ)<763),
    map_six_full n 701 (by decide),map_six_full n 702 (by decide),map_six_full n 703 (by decide),
    map_six_full n 704 (by decide),map_six_full n 761 (by decide),map_six_full n 762 (by decide),
    map_six_full n (763+n) (by omega),map_six_full n (764+n) (by omega),eighthDest,
    show 763+n+6*n=763+6*n+n by omega,show 764+n+6*n=763+6*n+n+1 by omega]

theorem init_eighth_frame (n : ℕ) :
    initEighthState n=seventhGapFrame n []++[mapRow (seventhGapMap n) eighthSeed] := by
  rw [initEighthState,initEighthBody,initEighthCopy,seventhGapFrame]
  simp only [List.map_nil,List.append_nil]
  rw [sixthGapFrame_rows n (seventhFill 0),
    sixthGapFrame_rows n (eighthRefTail++eighthRefBand n)]
  simp only [eighthRefTail,List.map_append,
    List.map_singleton,eighth_anchor_shift,eighth_band_shift,eighth_seed_shift,fixedStemRows,
    eighthCopyHeader,eighthDest,List.append_assoc]
  rfl

theorem seventh_gap_reference_local : LocallyStable seventhGapRef := by
  unfold seventhGapRef eighthRefTail
  rw [←List.append_assoc]
  exact locals_append_even (locals_append_even sixth_gap_reference_local (seventh_fill_even 0)) (by decide)

private theorem eighth_insert_local (n : ℕ) : LocallyStable (seventhGapRef++eighthRefBand n) :=
  locals_append_even seventh_gap_reference_local (fun z hz=>init_even_band _ _ _ (by rfl) z hz)

theorem init_seven_frame_move (n : ℕ) {X : Pat} {t s : Row × ℕ}
    (C : SingletonChart (seventhGapRef++X) t s)
    (safe : ∀ j∈([71,135,263,391,517,641,763] : List ℕ), C.Safe j) :
    Raw.case (seventhGapFrame n X++[mapRow (seventhGapMap n) t])=.M ∧
      M (seventhGapFrame n X++[mapRow (seventhGapMap n) t])=
        some (seventhGapFrame n X++[mapRow (seventhGapMap n) s]) := by
  have len : seventhGapRef.length+1=763 := by rw [seventhGapRef_length]
  have two : 2≤seventhGapRef.length := by rw [seventhGapRef_length]; decide
  have B : C.Safe (seventhGapRef.length+1) := by rw [len]; exact safe 763 (by decide)
  let Q := C.insert two B (eighth_insert_local n)
  let Y := eighthRefTail++eighthRefBand n++X.map (mapRow (sh 763 n))
  have e : frame seventhGapRef (eighthRefBand n) X=sixthGapRef++Y := by
    unfold frame
    rw [len]
    simp only [eighthRefBand,fixedStemRows_length,seventhGapRef,Y,List.append_assoc]
  have Qsafe (j : ℕ) (mem : j∈([71,135,263,391,517,641] : List ℕ)) : (Q.rebase e).Safe j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    apply (Q.rebase_safe e j).mpr
    apply C.insert_safe_below two B (eighth_insert_local n)
      (by rw [len]; rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
    exact safe j (by rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  have W := init_six_frame_move n (Q.rebase e) Qsafe
  simpa only [seventhGapFrame,seventhGapMap,Y,mapRow,List.map_map,Function.comp_apply,
    eighthRefBand,fixedStemRows_length,len] using W

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_seven_frame_move
