import LogicUnity.Lanes.AstraA6.InitFifthFillTrace

/-! The copy at move 317 crosses the first gap and starts a sixth retained width band. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private def refT : Row := (fifthFillTerm 60).1
private def phi (n : ℕ) : ℕ→ℕ := fourthGapMap n
private def sixthT (n : ℕ) : Row := refT.map (phi n)

private theorem phi_mono (n : ℕ) : StrictMono (phi n) := by
  intro x y xy
  unfold phi fourthGapMap thirdGapMap Function.comp sh
  split_ifs <;> omega

private theorem phi_low {n x : ℕ} (hi : x < 71) : phi n x=x := by
  simp [phi,fourthGapMap,thirdGapMap,sh,hi,show x < 135 by omega,show x < 263 by omega,show x < 391 by omega]

private theorem phi_high {n x : ℕ} (hi : 391≤x) : phi n x=x+4*n := map_four_full n x hi

private theorem ref_head : refT.headD 0=0 := by decide

private theorem sixthHead (n : ℕ) : (sixthT n).headD 0=0 := by
  have E : (refT.map (phi n)).headD (phi n 0)=phi n (refT.headD 0) := by
    cases refT <;> rfl
  simpa only [sixthT,ref_head,phi_low (by decide : (0:ℕ)<71)] using E

private theorem sixthFromEnd (n i : ℕ) :
    fromEnd (sixthT n) i=phi n (fromEnd refT i) := by
  unfold sixthT phi fourthGapMap thirdGapMap
  rw [←List.map_map,←List.map_map,←List.map_map,GapCopy.fromEnd_sh (by decide : (0:ℕ)<71),GapCopy.fromEnd_sh (by decide : (0:ℕ)<135), GapCopy.fromEnd_sh (by decide : (0:ℕ)<263),GapCopy.fromEnd_sh (by decide : (0:ℕ)<391)]
  rfl

private theorem sixthBounds (n : ℕ) :
    fromEnd (sixthT n) 71=69 ∧ fromEnd (sixthT n) 70=71+n ∧ fromEnd (sixthT n) 2=516+4*n := by
  rw [sixthFromEnd,sixthFromEnd,sixthFromEnd,
    show fromEnd refT 71=69 from by decide,show fromEnd refT 70=71 from by decide,
    show fromEnd refT 2=516 from by decide,phi_low (by decide : (69:ℕ)<71),
    phi_high (by decide : 391≤(516:ℕ))]
  simp [phi,fourthGapMap,thirdGapMap,sh]

private theorem sixth_idxOf (n x : ℕ) (t : Row) :
    (t.map (phi n)).idxOf (phi n x)=t.idxOf x := by
  induction t with
  | nil => rfl
  | cons b bs ih =>
    by_cases eq : b=x
    · subst b; simp
    · simp only [List.map_cons,List.idxOf_cons_ne _ eq,
        List.idxOf_cons_ne _ ((phi_mono n).injective.ne eq),ih]

private theorem sixth_low_entry (n x y : ℕ) (xl : x < 69) (mem : x∈refT)
    (val : refT.getD (refT.idxOf x+69) 0=y) (yh : 391≤y) :
    apEntry (sixthT n) 69 x=some (y+4*n) := by
  have fix := phi_low (n:=n) (show x < 71 by omega)
  have I : (sixthT n).idxOf x=refT.idxOf x := by
    rw [←fix,sixthT,sixth_idxOf,fix]
  have G : (sixthT n).getD ((sixthT n).idxOf x+69) 0=y+4*n := by
    rw [I]
    have Z : phi n 0=0 := phi_low (by decide)
    change (refT.map (phi n)).getD (refT.idxOf x+69) 0=_
    conv_lhs => rw [←Z]
    rw [List.getD_map,val,phi_high yh]
  have m' : x∈sixthT n := List.mem_map.mpr ⟨x,mem,fix⟩
  have ⟨a,b,j⟩ := sixthBounds n
  simp only [apEntry,show 69+1=70 from rfl,show 69+2=71 from rfl,a,b,sixthHead,
    if_neg (show ¬(71+n<x) by omega),if_neg (show ¬x<0 by omega),if_pos xl,if_pos m',G]

private theorem sixth_high_entry (n x : ℕ) (lo : 69≤x) (hi : x≤71+n) :
    apEntry (sixthT n) 69 x=some (516+4*n+x-69) := by
  have ⟨a,b,j⟩ := sixthBounds n
  simp only [apEntry,show 69+1=70 from rfl,show 69+2=71 from rfl,a,b,j,sixthHead,
    if_neg (not_lt_of_ge hi),if_neg (show ¬x<0 by omega),if_neg (not_lt_of_ge lo)]

def sixthDest (n : ℕ) := 516+4*n

private theorem source69 (n : ℕ) :
    ap [64,65,66,68,69,70] (sixthT n) 69 =
      some ([451+4*n,452+4*n,453+4*n,515+4*n,sixthDest n,517+4*n]) := by
  have len : (sixthT n).length=138 := by simp only [sixthT,List.length_map]; decide
  have ⟨a,_,_⟩ := sixthBounds n
  rw [ap,if_neg (by rw [len,a]; decide)]
  simp only [optMap,sixth_low_entry n 64 451 (by decide) (by decide) (by decide) (by decide),
    sixth_low_entry n 65 452 (by decide) (by decide) (by decide) (by decide),
    sixth_low_entry n 66 453 (by decide) (by decide) (by decide) (by decide),
    sixth_low_entry n 68 515 (by decide) (by decide) (by decide) (by decide),
    sixth_high_entry n 69 (by decide) (by omega),sixth_high_entry n 70 (by decide) (by omega),
    sixthDest,show 516+4*n+69-69=516+4*n by omega,show 516+4*n+70-69=517+4*n by omega]

private theorem sourceBand (n i : ℕ) (hi : i≤n) :
    ap [64,65,66,67,68,69,70+i,70+i+1] (sixthT n) 69 =
      some ([451+4*n,452+4*n,453+4*n,454+4*n,515+4*n,sixthDest n,517+4*n+i,517+4*n+i+1]) := by
  have len : (sixthT n).length=138 := by simp only [sixthT,List.length_map]; decide
  have ⟨a,_,_⟩ := sixthBounds n
  rw [ap,if_neg (by rw [len,a]; decide)]
  simp only [optMap,sixth_low_entry n 64 451 (by decide) (by decide) (by decide) (by decide),
    sixth_low_entry n 65 452 (by decide) (by decide) (by decide) (by decide),
    sixth_low_entry n 66 453 (by decide) (by decide) (by decide) (by decide),
    sixth_low_entry n 67 454 (by decide) (by decide) (by decide) (by decide),
    sixth_low_entry n 68 515 (by decide) (by decide) (by decide) (by decide),
    sixth_high_entry n 69 (by decide) (by omega),sixth_high_entry n (70+i) (by omega) (by omega),
    sixth_high_entry n (70+i+1) (by omega) (by omega),sixthDest,
    show 516+4*n+69-69=516+4*n by omega,
    show 516+4*n+(70+i)-69=517+4*n+i by omega,
    show 516+4*n+(70+i+1)-69=517+4*n+i+1 by omega]


private def sixthTransport (n : ℕ) (z : Row × ℕ) : Option (Row × ℕ) :=
  (ap z.1 (sixthT n) 69).map (fun row=>(row,z.2))

private theorem sixth_append {α β : Type} (g : α→Option β) {A B : List α} {C D : List β}
    (a : optMap g A=some C) (b : optMap g B=some D) :
    optMap g (A++B)=some (C++D) := by
  induction A generalizing C with
  | nil => cases Option.some.inj a; exact b
  | cons x xs ih =>
    simp only [optMap] at a
    cases gx : g x <;> cases G : optMap g xs <;> rw [gx,G] at a
    all_goals try contradiction
    have E := Option.some.inj a
    subst C
    simp only [List.cons_append,optMap,gx,ih G]

def sixthCopyHeader (n : ℕ) : Row := [451+4*n,452+4*n,453+4*n,454+4*n,515+4*n,sixthDest n]

private theorem sixth_band_map (n k : ℕ) (hk : k≤n+1) :
    optMap (sixthTransport n) (initGapBand k)=
      some (fixedStemRows (sixthCopyHeader n) 4 (517+4*n) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [initGapBand,fixedStemRows]
    have R := sourceBand n k (by omega)
    exact sixth_append _ (ih (by omega))
      (by simp only [sixthTransport,List.cons_append,List.nil_append,Prod.fst,Prod.snd,R,sixthCopyHeader,optMap,Option.map_some])


def initSixthBody (n : ℕ) : Pat := fourthGapFrame n (fifthFill 0)

def initSixthCopy (n : ℕ) : Pat :=
  [([451+4*n,452+4*n,453+4*n,515+4*n,sixthDest n,517+4*n],3)]++
    fixedStemRows (sixthCopyHeader n) 4 (517+4*n) (n+1)

def initSixthState (n : ℕ) : Pat := initSixthBody n++initSixthCopy n

theorem init_sixth_body_length (n : ℕ) : (initSixthBody n).length=515+4*n := by
  rw [initSixthBody,fourthGapFrame_rows]
  have L : (fifthFill 0).length=125 := by decide
  have P : (fourthGapFrame n []).length=390+4*n := fifth_completion_prefix_length n
  simp only [List.length_append,List.length_map,L,P]
  omega

private theorem sixth_source_split (n : ℕ) :
    fifthFillState n 60=initSixthBody n++[(sixthT n,69)] := by
  have L : (fifthFillTerm 60).2=69 := by decide
  simp only [fifthFillState,initSixthBody,sixthT,refT,phi,mapRow,L]

theorem init_sixth_band_cross (n : ℕ) :
    Raw.case (fifthFillState n 60)=.M ∧ M (fifthFillState n 60)=some (initSixthState n) := by
  let pre := firstInitPrefix.take 68
  let blk := [([64,65,66,68,69,70],3)]++initGapBand (n+1)
  let upper := twoGapBody++[thirdGapAnchor]++thirdGapBand n++
    (fifthRefTail++fifthRefBand n++(fifthFill 0).map (mapRow (sh 391 n))).map (mapRow (sh 263 n))
  let D := twoGapMiddle++twoGapUpperBand n++upper.map (mapRow (sh 135 n))
  let mid := D.map (mapRow (sh 71 n))
  have preEq : firstInitPrefix=pre++[([64,65,66,68,69,70],3)] := by decide
  have body : initSixthBody n=pre++blk++mid := by
    simp only [initSixthBody,fourthGapFrame,thirdGapFrame,twoGapFrame,GapCopy.frame,twoGapLow_length,twoGapLowerBand,
      mid,D,upper,twoGapLow,blk,init_band_split,List.append_assoc]
    rw [preEq]
    simp only [List.length_append,List.length_singleton,show pre.length=68 by decide,
      fixedStemRows_length,List.append_assoc]
  have mg : optMap (sixthTransport n) blk=some (initSixthCopy n) :=
    sixth_append _ (by simp [optMap,sixthTransport,source69]) (sixth_band_map n (n+1) le_rfl)
  have L : (sixthT n).length=138 := by simp only [sixthT,List.length_map]; decide
  have ⟨a,b,j⟩ := sixthBounds n
  have ne : pre.length+blk.length+mid.length≠1 := by
    rw [←List.length_append,←List.length_append,←body,init_sixth_body_length]
    omega
  have cp : copied (fifthFillState n 60)=some (initSixthState n) := by
    rw [sixth_source_split,initSixthState,body]
    exact copied_block (by omega) (by rw [a]; decide) (by
      simp only [a,b,blk,List.length_append,List.length_singleton,initGapBand,fixedStemRows_length]; omega) ne mg
  constructor
  · rw [Raw.case,if_neg (by rw [sixth_source_split,List.length_append,init_sixth_body_length]; simp; omega),
      cp,if_neg (by simp),sixth_source_split,kind_concat (by rw [init_sixth_body_length]; omega)]
    simp [L]
  · apply M_of_triv cp
    have old : Stable (initSixthBody n) := by
      rw [initSixthBody,fourthGapFrame_rows,shifted_fifth_fill]
      exact stable_of_local (locals_append_even (fifth_completion_prefix_local n) (fifth_fill_even n))
    intro z hz hz'
    rcases List.mem_append.mp hz with h|h
    · exact old _ z h hz'
    · rcases List.mem_append.mp h with h|h
      · obtain rfl := List.mem_singleton.mp h
        simp [suitable] at hz'
      · rw [init_even_band _ _ _ (by rfl) z h] at hz'
        contradiction

theorem init_sixth_state_length (n : ℕ) : (initSixthState n).length=517+5*n := by
  simp only [initSixthState,init_sixth_body_length,initSixthCopy,List.length_append,
    List.length_singleton,fixedStemRows_length]
  omega

theorem init_positive_child_moves_three_one_seven (m : ℕ) :
    moves 317 (firstInitPrefix++initChildRows (m+1))=some (initSixthState (2^(m+1)-2)) := by
  have W := init_sixth_band_cross (2^(m+1)-2)
  refine moves_append_checked (init_positive_child_moves_three_one_six m) (n:=1) ?_
  simp only [moves,W.1,if_true,W.2,Option.bind_some]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_three_one_seven
