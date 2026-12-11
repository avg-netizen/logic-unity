import LogicUnity.Lanes.AstraA6.InitNinthRangeTrace

/-! The copy from move 621 crosses the first gap with all six retained offsets. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

private def refT : Row := (ninthRunTerm 88).1
private def phi (n : ℕ) : ℕ→ℕ := sixthGapMap n
private def eighthT (n : ℕ) : Row := refT.map (phi n)

private theorem phi_mono (n : ℕ) : StrictMono (phi n) := by
  have shift (k : ℕ) : StrictMono (sh k n) := by
    intro x y xy
    unfold sh
    split_ifs <;> omega
  unfold phi sixthGapMap fifthGapMap fourthGapMap thirdGapMap
  exact (((((shift 71).comp ((shift 135).comp (shift 263))).comp (shift 391)).comp
    (shift 517)).comp (shift 641))

private theorem phi_low {n x : ℕ} (hi : x < 71) : phi n x=x := by
  simp [phi,sixthGapMap,fifthGapMap,fourthGapMap,thirdGapMap,sh,hi,show x < 135 by omega,show x < 263 by omega,show x < 391 by omega,show x<517 by omega,show x<641 by omega]

private theorem phi_high {n x : ℕ} (hi : 641≤x) : phi n x=x+6*n := map_six_full n x hi

private theorem ref_head : refT.headD 0=0 := by decide

private theorem eighthHead (n : ℕ) : (eighthT n).headD 0=0 := by
  have E : (refT.map (phi n)).headD (phi n 0)=phi n (refT.headD 0) := by
    cases refT <;> rfl
  simpa only [eighthT,ref_head,phi_low (by decide : (0:ℕ)<71)] using E

private theorem eighthFromEnd (n i : ℕ) :
    fromEnd (eighthT n) i=phi n (fromEnd refT i) := by
  unfold eighthT phi sixthGapMap fifthGapMap fourthGapMap thirdGapMap
  rw [←List.map_map,←List.map_map,←List.map_map,←List.map_map,←List.map_map,GapCopy.fromEnd_sh (by decide : (0:ℕ)<71),GapCopy.fromEnd_sh (by decide : (0:ℕ)<135), GapCopy.fromEnd_sh (by decide : (0:ℕ)<263),GapCopy.fromEnd_sh (by decide : (0:ℕ)<391),GapCopy.fromEnd_sh (by decide : (0:ℕ)<517),GapCopy.fromEnd_sh (by decide : (0:ℕ)<641)]
  rfl

private theorem eighthBounds (n : ℕ) :
    fromEnd (eighthT n) 71=69 ∧ fromEnd (eighthT n) 70=71+n ∧ fromEnd (eighthT n) 2=762+6*n := by
  rw [eighthFromEnd,eighthFromEnd,eighthFromEnd,
    show fromEnd refT 71=69 from by decide,show fromEnd refT 70=71 from by decide,
    show fromEnd refT 2=762 from by decide,phi_low (by decide : (69:ℕ)<71),
    phi_high (by decide : 641≤(762:ℕ))]
  simp [phi,sixthGapMap,fifthGapMap,fourthGapMap,thirdGapMap,sh]

private theorem eighth_idxOf (n x : ℕ) (t : Row) :
    (t.map (phi n)).idxOf (phi n x)=t.idxOf x := by
  induction t with
  | nil => rfl
  | cons b bs ih =>
    by_cases eq : b=x
    · subst b; simp
    · simp only [List.map_cons,List.idxOf_cons_ne _ eq,
        List.idxOf_cons_ne _ ((phi_mono n).injective.ne eq),ih]

private theorem eighth_low_entry (n x y : ℕ) (xl : x < 69) (mem : x∈refT)
    (val : refT.getD (refT.idxOf x+69) 0=y) (yh : 641≤y) :
    apEntry (eighthT n) 69 x=some (y+6*n) := by
  have fix := phi_low (n:=n) (show x < 71 by omega)
  have I : (eighthT n).idxOf x=refT.idxOf x := by
    rw [←fix,eighthT,eighth_idxOf,fix]
  have G : (eighthT n).getD ((eighthT n).idxOf x+69) 0=y+6*n := by
    rw [I]
    have Z : phi n 0=0 := phi_low (by decide)
    change (refT.map (phi n)).getD (refT.idxOf x+69) 0=_
    conv_lhs => rw [←Z]
    rw [List.getD_map,val,phi_high yh]
  have m' : x∈eighthT n := List.mem_map.mpr ⟨x,mem,fix⟩
  have ⟨a,b,j⟩ := eighthBounds n
  simp only [apEntry,show 69+1=70 from rfl,show 69+2=71 from rfl,a,b,eighthHead,
    if_neg (show ¬(71+n<x) by omega),if_neg (show ¬x<0 by omega),if_pos xl,if_pos m',G]

private theorem eighth_high_entry (n x : ℕ) (lo : 69≤x) (hi : x≤71+n) :
    apEntry (eighthT n) 69 x=some (762+6*n+x-69) := by
  have ⟨a,b,j⟩ := eighthBounds n
  simp only [apEntry,show 69+1=70 from rfl,show 69+2=71 from rfl,a,b,j,eighthHead,
    if_neg (not_lt_of_ge hi),if_neg (show ¬x<0 by omega),if_neg (not_lt_of_ge lo)]

def eighthDest (n : ℕ) := 762+6*n

private theorem source69 (n : ℕ) :
    ap [64,65,66,68,69,70] (eighthT n) 69 =
      some ([701+6*n,702+6*n,703+6*n,761+6*n,eighthDest n,763+6*n]) := by
  have len : (eighthT n).length=138 := by simp only [eighthT,List.length_map]; decide
  have ⟨a,_,_⟩ := eighthBounds n
  rw [ap,if_neg (by rw [len,a]; decide)]
  simp only [optMap,eighth_low_entry n 64 701 (by decide) (by decide) (by decide) (by decide),
    eighth_low_entry n 65 702 (by decide) (by decide) (by decide) (by decide),
    eighth_low_entry n 66 703 (by decide) (by decide) (by decide) (by decide),
    eighth_low_entry n 68 761 (by decide) (by decide) (by decide) (by decide),
    eighth_high_entry n 69 (by decide) (by omega),eighth_high_entry n 70 (by decide) (by omega),
    eighthDest,show 762+6*n+69-69=762+6*n by omega,show 762+6*n+70-69=763+6*n by omega]

private theorem sourceBand (n i : ℕ) (hi : i≤n) :
    ap [64,65,66,67,68,69,70+i,70+i+1] (eighthT n) 69 =
      some ([701+6*n,702+6*n,703+6*n,704+6*n,761+6*n,eighthDest n,763+6*n+i,763+6*n+i+1]) := by
  have len : (eighthT n).length=138 := by simp only [eighthT,List.length_map]; decide
  have ⟨a,_,_⟩ := eighthBounds n
  rw [ap,if_neg (by rw [len,a]; decide)]
  simp only [optMap,eighth_low_entry n 64 701 (by decide) (by decide) (by decide) (by decide),
    eighth_low_entry n 65 702 (by decide) (by decide) (by decide) (by decide),
    eighth_low_entry n 66 703 (by decide) (by decide) (by decide) (by decide),
    eighth_low_entry n 67 704 (by decide) (by decide) (by decide) (by decide),
    eighth_low_entry n 68 761 (by decide) (by decide) (by decide) (by decide),
    eighth_high_entry n 69 (by decide) (by omega),eighth_high_entry n (70+i) (by omega) (by omega),
    eighth_high_entry n (70+i+1) (by omega) (by omega),eighthDest,
    show 762+6*n+69-69=762+6*n by omega,
    show 762+6*n+(70+i)-69=763+6*n+i by omega,
    show 762+6*n+(70+i+1)-69=763+6*n+i+1 by omega]


private def eighthTransport (n : ℕ) (z : Row × ℕ) : Option (Row × ℕ) :=
  (ap z.1 (eighthT n) 69).map (fun row=>(row,z.2))

private theorem eighth_append {α β : Type} (g : α→Option β) {A B : List α} {C D : List β}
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

def eighthCopyHeader (n : ℕ) : Row := [701+6*n,702+6*n,703+6*n,704+6*n,761+6*n,eighthDest n]

private theorem eighth_band_map (n k : ℕ) (hk : k≤n+1) :
    optMap (eighthTransport n) (initGapBand k)=
      some (fixedStemRows (eighthCopyHeader n) 4 (763+6*n) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [initGapBand,fixedStemRows]
    have R := sourceBand n k (by omega)
    exact eighth_append _ (ih (by omega))
      (by simp only [eighthTransport,List.cons_append,List.nil_append,Prod.fst,Prod.snd,R,eighthCopyHeader,optMap,Option.map_some])


def initEighthBody (n : ℕ) : Pat := sixthGapFrame n (seventhFill 0)

def initEighthCopy (n : ℕ) : Pat :=
  [([701+6*n,702+6*n,703+6*n,761+6*n,eighthDest n,763+6*n],3)]++
    fixedStemRows (eighthCopyHeader n) 4 (763+6*n) (n+1)

def initEighthState (n : ℕ) : Pat := initEighthBody n++initEighthCopy n

theorem init_eighth_body_length (n : ℕ) : (initEighthBody n).length=761+6*n := by
  have L := init_seventh_completed_size n
  rw [init_seventh_completed_frame,List.length_append,List.length_singleton] at L
  simpa [initEighthBody] using (show (sixthGapFrame n (seventhFill 0)).length=761+6*n by omega)

private theorem eighth_source_split (n : ℕ) :
    ninthRunState n 88=initEighthBody n++[(eighthT n,69)] := by
  have L : (ninthRunTerm 88).2=69 := by decide
  simp only [ninthRunState,initEighthBody,eighthT,refT,phi,mapRow,L]

private def eighthLow : Pat := firstInitPrefix.take 68

private def eighthBand (n : ℕ) : Pat :=
  [([64,65,66,68,69,70],3)]++initGapBand (n+1)

private def eighthMid (n : ℕ) : Pat :=
  let T := seventhRefTail++seventhRefBand n++(seventhFill 0).map (mapRow (sh 641 n))
  let S := sixthRefTail++sixthRefBand n++T.map (mapRow (sh 517 n))
  let U := twoGapBody++[thirdGapAnchor]++thirdGapBand n++
    (fifthRefTail++fifthRefBand n++S.map (mapRow (sh 391 n))).map (mapRow (sh 263 n))
  (twoGapMiddle++twoGapUpperBand n++U.map (mapRow (sh 135 n))).map (mapRow (sh 71 n))

private theorem eighth_body_split (n : ℕ) :
    initEighthBody n=eighthLow++eighthBand n++eighthMid n := by
  have preEq : firstInitPrefix=eighthLow++[([64,65,66,68,69,70],3)] := by decide
  have len : eighthLow.length=68 := by decide
  simp only [initEighthBody,sixthGapFrame,fifthGapFrame,fourthGapFrame,thirdGapFrame,twoGapFrame,GapCopy.frame,
    twoGapLow_length,twoGapLowerBand,eighthMid,twoGapLow,eighthBand,init_band_split,List.append_assoc]
  rw [preEq]
  simp only [List.length_append,List.length_singleton,len,fixedStemRows_length,List.append_assoc]

private theorem eighth_copy_exact (n : ℕ) :
    copied (ninthRunState n 88)=some (initEighthState n) := by
  have mg : optMap (eighthTransport n) (eighthBand n)=some (initEighthCopy n) :=
    eighth_append _ (by simp [eighthBand,optMap,eighthTransport,source69]) (eighth_band_map n (n+1) le_rfl)
  have L : (eighthT n).length=138 := by simp only [eighthT,List.length_map]; decide
  have ⟨a,b,_⟩ := eighthBounds n
  have ne : eighthLow.length+(eighthBand n).length+(eighthMid n).length≠1 := by
    rw [←List.length_append,←List.length_append,←eighth_body_split,init_eighth_body_length]
    omega
  have ok : 69+2≤(eighthT n).length := L.symm ▸ (by decide)
  have la : eighthLow.length+1=fromEnd (eighthT n) (69+2) := by
    rw [a]
    decide
  have lb : (eighthBand n).length=fromEnd (eighthT n) (69+1)-fromEnd (eighthT n) (69+2) := by
    simp only [a,b,eighthBand,List.length_append,List.length_singleton,initGapBand,fixedStemRows_length]
    omega
  have cp := copied_block (pre:=eighthLow) (blk:=eighthBand n) (mid:=eighthMid n)
    (blk':=initEighthCopy n) (t:=eighthT n) (l:=69) ok la lb ne mg
  rwa [eighth_source_split,initEighthState,eighth_body_split]

private theorem eighth_old_stable (n : ℕ) : Stable (initEighthBody n) := by
  rw [initEighthBody,sixthGapFrame_rows,shifted_seventh_fill]
  exact stable_of_local (locals_append_even (seventh_completion_prefix_local n) (seventh_fill_even n))

theorem init_eighth_band_cross (n : ℕ) :
    Raw.case (ninthRunState n 88)=.M ∧ M (ninthRunState n 88)=some (initEighthState n) := by
  have cp := eighth_copy_exact n
  have L : (eighthT n).length=138 := by simp only [eighthT,List.length_map]; decide
  have ne : (ninthRunState n 88).length≠2 := by
    rw [eighth_source_split,List.length_append,init_eighth_body_length,List.length_singleton]
    omega
  constructor
  · rw [Raw.case,if_neg ne,cp,if_neg (by simp),eighth_source_split,
      kind_concat (by rw [init_eighth_body_length]; omega)]
    simp [L]
  · apply M_of_triv cp
    intro z hz hz'
    change z∈(initEighthBody n++initEighthCopy n) at hz
    rcases List.mem_append.mp hz with h|h
    · exact eighth_old_stable n _ z h hz'
    · rcases List.mem_append.mp h with h|h
      · obtain rfl := List.mem_singleton.mp h
        simp [suitable] at hz'
      · rw [init_even_band _ _ _ (by rfl) z h] at hz'
        contradiction

theorem init_eighth_state_length (n : ℕ) : (initEighthState n).length=763+7*n := by
  simp only [initEighthState,init_eighth_body_length,initEighthCopy,List.length_append,
    List.length_singleton,fixedStemRows_length]
  omega

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_eighth_band_cross
