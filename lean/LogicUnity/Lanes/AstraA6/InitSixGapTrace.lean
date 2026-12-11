import LogicUnity.Lanes.AstraA6.InitSeventhBand

/-! The move-493 copy yields a sixth independent width cut. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def seventhAnchor : Row × ℕ := ([577,578,579,639,640,641],3)
def seventhSeed : Row × ℕ := ([577,578,579,580,639,640,641,642],4)
def seventhRefStem : Row := [577,578,579,580,639,640]
def seventhRefBand (n : ℕ) : Pat := fixedStemRows seventhRefStem 4 641 n
def seventhRefTail : Pat := sixthFill 0++[seventhAnchor]
def sixthGapRef : Pat := fifthGapRef++seventhRefTail
def sixthGapMap (n : ℕ) : ℕ→ℕ := fifthGapMap n ∘ sh 641 n
def sixthGapFrame (n : ℕ) (X : Pat) : Pat :=
  fifthGapFrame n (seventhRefTail++seventhRefBand n++X.map (mapRow (sh 641 n)))

theorem sixthGapRef_length : sixthGapRef.length=640 := by decide

private theorem seventh_band_shift (n k : ℕ) :
    (seventhRefBand k).map (mapRow (fifthGapMap n))=
      fixedStemRows (seventhCopyHeader n) 4 (641+5*n) k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    simp only [seventhRefBand,fixedStemRows,List.map_append,List.map_singleton] at ih ⊢
    rw [ih]
    simp only [seventhRefStem,seventhCopyHeader,seventhDest,mapRow,List.map_append,List.map_cons,List.map_nil]
    have S (x : ℕ) (h : 517≤x) := map_five_full n x h
    simp only [S 577 (by decide),S 578 (by decide),S 579 (by decide),S 580 (by decide),
      S 639 (by decide),S 640 (by decide),S (641+k) (by omega),S (641+k+1) (by omega)]
    simp only [show 641+k+5*n=641+5*n+k by omega,
      show 641+k+1+5*n=641+5*n+k+1 by omega]

private theorem seventh_anchor_shift (n : ℕ) :
    mapRow (fifthGapMap n) seventhAnchor=
      ([577+5*n,578+5*n,579+5*n,639+5*n,seventhDest n,641+5*n],3) := by
  simp only [seventhAnchor,mapRow,List.map_cons,List.map_nil,seventhDest,
    map_five_full n 577 (by decide),map_five_full n 578 (by decide),map_five_full n 579 (by decide),
    map_five_full n 639 (by decide),map_five_full n 640 (by decide),map_five_full n 641 (by decide)]

private theorem seventh_seed_shift (n : ℕ) :
    mapRow (sixthGapMap n) seventhSeed=
      ([577+5*n,578+5*n,579+5*n,580+5*n,639+5*n,seventhDest n,641+5*n+n,641+5*n+n+1],4) := by
  simp only [sixthGapMap,seventhSeed,mapRow,List.map_cons,List.map_nil,Function.comp_apply,sh,
    if_pos (by decide : (577:ℕ)<641),if_pos (by decide : (578:ℕ)<641),
    if_pos (by decide : (579:ℕ)<641),if_pos (by decide : (580:ℕ)<641),
    if_pos (by decide : (639:ℕ)<641),if_pos (by decide : (640:ℕ)<641),
    if_neg (by decide : ¬(641:ℕ)<641),if_neg (by decide : ¬(642:ℕ)<641),
    map_five_full n 577 (by decide),map_five_full n 578 (by decide),map_five_full n 579 (by decide),
    map_five_full n 580 (by decide),map_five_full n 639 (by decide),map_five_full n 640 (by decide),
    map_five_full n (641+n) (by omega),map_five_full n (642+n) (by omega),seventhDest,
    show 641+n+5*n=641+5*n+n by omega,show 642+n+5*n=641+5*n+n+1 by omega]

theorem init_seventh_frame (n : ℕ) :
    initSeventhState n=sixthGapFrame n []++[mapRow (sixthGapMap n) seventhSeed] := by
  rw [initSeventhState,initSeventhBody,initSeventhCopy,sixthGapFrame]
  simp only [List.map_nil,List.append_nil]
  rw [fifthGapFrame_rows n (sixthFill 0),
    fifthGapFrame_rows n (seventhRefTail++seventhRefBand n)]
  simp only [seventhRefTail,List.map_append,
    List.map_singleton,seventh_anchor_shift,seventh_band_shift,seventh_seed_shift,fixedStemRows,
    seventhCopyHeader,seventhDest,List.append_assoc]
  rfl

theorem sixth_gap_reference_local : LocallyStable sixthGapRef := by
  unfold sixthGapRef seventhRefTail
  rw [←List.append_assoc]
  exact locals_append_even (locals_append_even fifth_gap_reference_local (sixth_fill_even 0)) (by decide)

private theorem seventh_insert_local (n : ℕ) : LocallyStable (sixthGapRef++seventhRefBand n) :=
  locals_append_even sixth_gap_reference_local (fun z hz=>init_even_band _ _ _ (by rfl) z hz)

theorem init_six_frame_move (n : ℕ) {X : Pat} {t s : Row × ℕ}
    (C : SingletonChart (sixthGapRef++X) t s)
    (safe : ∀ j∈([71,135,263,391,517,641] : List ℕ), C.Safe j) :
    Raw.case (sixthGapFrame n X++[mapRow (sixthGapMap n) t])=.M ∧
      M (sixthGapFrame n X++[mapRow (sixthGapMap n) t])=
        some (sixthGapFrame n X++[mapRow (sixthGapMap n) s]) := by
  have len : sixthGapRef.length+1=641 := by rw [sixthGapRef_length]
  have two : 2≤sixthGapRef.length := by rw [sixthGapRef_length]; decide
  have B : C.Safe (sixthGapRef.length+1) := by rw [len]; exact safe 641 (by decide)
  let Q := C.insert two B (seventh_insert_local n)
  let Y := seventhRefTail++seventhRefBand n++X.map (mapRow (sh 641 n))
  have e : frame sixthGapRef (seventhRefBand n) X=fifthGapRef++Y := by
    unfold frame
    rw [len]
    simp only [seventhRefBand,fixedStemRows_length,sixthGapRef,Y,List.append_assoc]
  have Qsafe (j : ℕ) (mem : j∈([71,135,263,391,517] : List ℕ)) : (Q.rebase e).Safe j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    apply (Q.rebase_safe e j).mpr
    apply C.insert_safe_below two B (seventh_insert_local n)
      (by rw [len]; rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide)
    exact safe j (by rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide)
  have W := init_five_frame_move n (Q.rebase e) Qsafe
  simpa only [sixthGapFrame,sixthGapMap,Y,mapRow,List.map_map,Function.comp_apply,
    seventhRefBand,fixedStemRows_length,len] using W

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_six_frame_move
