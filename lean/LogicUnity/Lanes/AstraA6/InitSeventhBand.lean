import LogicUnity.Lanes.AstraA6.InitSeventhRunCertificate

/-! The copy from move 492 crosses the first gap with all five retained offsets. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private def refT : Row := (seventhRunTerm 143).1
private def phi (n : ℕ) : ℕ→ℕ := fifthGapMap n
private def seventhT (n : ℕ) : Row := refT.map (phi n)

private theorem phi_mono (n : ℕ) : StrictMono (phi n) := by
  intro x y xy
  unfold phi fifthGapMap fourthGapMap thirdGapMap Function.comp sh
  split_ifs <;> omega

private theorem phi_low {n x : ℕ} (hi : x < 71) : phi n x=x := by
  simp [phi,fifthGapMap,fourthGapMap,thirdGapMap,sh,hi,show x < 135 by omega,show x < 263 by omega,show x < 391 by omega,show x<517 by omega]

private theorem phi_high {n x : ℕ} (hi : 517≤x) : phi n x=x+5*n := map_five_full n x hi

private theorem ref_head : refT.headD 0=0 := by decide

private theorem seventhHead (n : ℕ) : (seventhT n).headD 0=0 := by
  have E : (refT.map (phi n)).headD (phi n 0)=phi n (refT.headD 0) := by
    cases refT <;> rfl
  simpa only [seventhT,ref_head,phi_low (by decide : (0:ℕ)<71)] using E

private theorem seventhFromEnd (n i : ℕ) :
    fromEnd (seventhT n) i=phi n (fromEnd refT i) := by
  unfold seventhT phi fifthGapMap fourthGapMap thirdGapMap
  rw [←List.map_map,←List.map_map,←List.map_map,←List.map_map,GapCopy.fromEnd_sh (by decide : (0:ℕ)<71),GapCopy.fromEnd_sh (by decide : (0:ℕ)<135), GapCopy.fromEnd_sh (by decide : (0:ℕ)<263),GapCopy.fromEnd_sh (by decide : (0:ℕ)<391),GapCopy.fromEnd_sh (by decide : (0:ℕ)<517)]
  rfl

private theorem seventhBounds (n : ℕ) :
    fromEnd (seventhT n) 71=69 ∧ fromEnd (seventhT n) 70=71+n ∧ fromEnd (seventhT n) 2=640+5*n := by
  rw [seventhFromEnd,seventhFromEnd,seventhFromEnd,
    show fromEnd refT 71=69 from by decide,show fromEnd refT 70=71 from by decide,
    show fromEnd refT 2=640 from by decide,phi_low (by decide : (69:ℕ)<71),
    phi_high (by decide : 517≤(640:ℕ))]
  simp [phi,fifthGapMap,fourthGapMap,thirdGapMap,sh]

private theorem seventh_idxOf (n x : ℕ) (t : Row) :
    (t.map (phi n)).idxOf (phi n x)=t.idxOf x := by
  induction t with
  | nil => rfl
  | cons b bs ih =>
    by_cases eq : b=x
    · subst b; simp
    · simp only [List.map_cons,List.idxOf_cons_ne _ eq,
        List.idxOf_cons_ne _ ((phi_mono n).injective.ne eq),ih]

private theorem seventh_low_entry (n x y : ℕ) (xl : x < 69) (mem : x∈refT)
    (val : refT.getD (refT.idxOf x+69) 0=y) (yh : 517≤y) :
    apEntry (seventhT n) 69 x=some (y+5*n) := by
  have fix := phi_low (n:=n) (show x < 71 by omega)
  have I : (seventhT n).idxOf x=refT.idxOf x := by
    rw [←fix,seventhT,seventh_idxOf,fix]
  have G : (seventhT n).getD ((seventhT n).idxOf x+69) 0=y+5*n := by
    rw [I]
    have Z : phi n 0=0 := phi_low (by decide)
    change (refT.map (phi n)).getD (refT.idxOf x+69) 0=_
    conv_lhs => rw [←Z]
    rw [List.getD_map,val,phi_high yh]
  have m' : x∈seventhT n := List.mem_map.mpr ⟨x,mem,fix⟩
  have ⟨a,b,j⟩ := seventhBounds n
  simp only [apEntry,show 69+1=70 from rfl,show 69+2=71 from rfl,a,b,seventhHead,
    if_neg (show ¬(71+n<x) by omega),if_neg (show ¬x<0 by omega),if_pos xl,if_pos m',G]

private theorem seventh_high_entry (n x : ℕ) (lo : 69≤x) (hi : x≤71+n) :
    apEntry (seventhT n) 69 x=some (640+5*n+x-69) := by
  have ⟨a,b,j⟩ := seventhBounds n
  simp only [apEntry,show 69+1=70 from rfl,show 69+2=71 from rfl,a,b,j,seventhHead,
    if_neg (not_lt_of_ge hi),if_neg (show ¬x<0 by omega),if_neg (not_lt_of_ge lo)]

def seventhDest (n : ℕ) := 640+5*n

private theorem source69 (n : ℕ) :
    ap [64,65,66,68,69,70] (seventhT n) 69 =
      some ([577+5*n,578+5*n,579+5*n,639+5*n,seventhDest n,641+5*n]) := by
  have len : (seventhT n).length=138 := by simp only [seventhT,List.length_map]; decide
  have ⟨a,_,_⟩ := seventhBounds n
  rw [ap,if_neg (by rw [len,a]; decide)]
  simp only [optMap,seventh_low_entry n 64 577 (by decide) (by decide) (by decide) (by decide),
    seventh_low_entry n 65 578 (by decide) (by decide) (by decide) (by decide),
    seventh_low_entry n 66 579 (by decide) (by decide) (by decide) (by decide),
    seventh_low_entry n 68 639 (by decide) (by decide) (by decide) (by decide),
    seventh_high_entry n 69 (by decide) (by omega),seventh_high_entry n 70 (by decide) (by omega),
    seventhDest,show 640+5*n+69-69=640+5*n by omega,show 640+5*n+70-69=641+5*n by omega]

private theorem sourceBand (n i : ℕ) (hi : i≤n) :
    ap [64,65,66,67,68,69,70+i,70+i+1] (seventhT n) 69 =
      some ([577+5*n,578+5*n,579+5*n,580+5*n,639+5*n,seventhDest n,641+5*n+i,641+5*n+i+1]) := by
  have len : (seventhT n).length=138 := by simp only [seventhT,List.length_map]; decide
  have ⟨a,_,_⟩ := seventhBounds n
  rw [ap,if_neg (by rw [len,a]; decide)]
  simp only [optMap,seventh_low_entry n 64 577 (by decide) (by decide) (by decide) (by decide),
    seventh_low_entry n 65 578 (by decide) (by decide) (by decide) (by decide),
    seventh_low_entry n 66 579 (by decide) (by decide) (by decide) (by decide),
    seventh_low_entry n 67 580 (by decide) (by decide) (by decide) (by decide),
    seventh_low_entry n 68 639 (by decide) (by decide) (by decide) (by decide),
    seventh_high_entry n 69 (by decide) (by omega),seventh_high_entry n (70+i) (by omega) (by omega),
    seventh_high_entry n (70+i+1) (by omega) (by omega),seventhDest,
    show 640+5*n+69-69=640+5*n by omega,
    show 640+5*n+(70+i)-69=641+5*n+i by omega,
    show 640+5*n+(70+i+1)-69=641+5*n+i+1 by omega]


private def seventhTransport (n : ℕ) (z : Row × ℕ) : Option (Row × ℕ) :=
  (ap z.1 (seventhT n) 69).map (fun row=>(row,z.2))

private theorem seventh_append {α β : Type} (g : α→Option β) {A B : List α} {C D : List β}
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

def seventhCopyHeader (n : ℕ) : Row := [577+5*n,578+5*n,579+5*n,580+5*n,639+5*n,seventhDest n]

private theorem seventh_band_map (n k : ℕ) (hk : k≤n+1) :
    optMap (seventhTransport n) (initGapBand k)=
      some (fixedStemRows (seventhCopyHeader n) 4 (641+5*n) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [initGapBand,fixedStemRows]
    have R := sourceBand n k (by omega)
    exact seventh_append _ (ih (by omega))
      (by simp only [seventhTransport,List.cons_append,List.nil_append,Prod.fst,Prod.snd,R,seventhCopyHeader,optMap,Option.map_some])


def initSeventhBody (n : ℕ) : Pat := fifthGapFrame n (sixthFill 0)

def initSeventhCopy (n : ℕ) : Pat :=
  [([577+5*n,578+5*n,579+5*n,639+5*n,seventhDest n,641+5*n],3)]++
    fixedStemRows (seventhCopyHeader n) 4 (641+5*n) (n+1)

def initSeventhState (n : ℕ) : Pat := initSeventhBody n++initSeventhCopy n

theorem init_seventh_body_length (n : ℕ) : (initSeventhBody n).length=639+5*n := by
  have L := init_sixth_completed_size n
  rw [init_sixth_completed_frame,List.length_append,List.length_singleton] at L
  simpa [initSeventhBody] using (show (fifthGapFrame n (sixthFill 0)).length=639+5*n by omega)

private theorem seventh_source_split (n : ℕ) :
    seventhRunState n 143=initSeventhBody n++[(seventhT n,69)] := by
  have L : (seventhRunTerm 143).2=69 := by decide
  simp only [seventhRunState,initSeventhBody,seventhT,refT,phi,mapRow,L]

theorem init_seventh_band_cross (n : ℕ) :
    Raw.case (seventhRunState n 143)=.M ∧ M (seventhRunState n 143)=some (initSeventhState n) := by
  let pre := firstInitPrefix.take 68
  let blk := [([64,65,66,68,69,70],3)]++initGapBand (n+1)
  let top := sixthRefTail++sixthRefBand n++(sixthFill 0).map (mapRow (sh 517 n))
  let upper := twoGapBody++[thirdGapAnchor]++thirdGapBand n++
    (fifthRefTail++fifthRefBand n++top.map (mapRow (sh 391 n))).map (mapRow (sh 263 n))
  let D := twoGapMiddle++twoGapUpperBand n++upper.map (mapRow (sh 135 n))
  let mid := D.map (mapRow (sh 71 n))
  have preEq : firstInitPrefix=pre++[([64,65,66,68,69,70],3)] := by decide
  have body : initSeventhBody n=pre++blk++mid := by
    simp only [initSeventhBody,fifthGapFrame,fourthGapFrame,thirdGapFrame,twoGapFrame,GapCopy.frame,twoGapLow_length,twoGapLowerBand,
      mid,D,upper,top,twoGapLow,blk,init_band_split,List.append_assoc]
    rw [preEq]
    simp only [List.length_append,List.length_singleton,show pre.length=68 by decide,
      fixedStemRows_length,List.append_assoc]
  have mg : optMap (seventhTransport n) blk=some (initSeventhCopy n) :=
    seventh_append _ (by simp [optMap,seventhTransport,source69]) (seventh_band_map n (n+1) le_rfl)
  have L : (seventhT n).length=138 := by simp only [seventhT,List.length_map]; decide
  have ⟨a,b,j⟩ := seventhBounds n
  have ne : pre.length+blk.length+mid.length≠1 := by
    rw [←List.length_append,←List.length_append,←body,init_seventh_body_length]
    omega
  have cp : copied (seventhRunState n 143)=some (initSeventhState n) := by
    rw [seventh_source_split,initSeventhState,body]
    exact copied_block (by omega) (by rw [a]; decide) (by
      simp only [a,b,blk,List.length_append,List.length_singleton,initGapBand,fixedStemRows_length]; omega) ne mg
  constructor
  · rw [Raw.case,if_neg (by rw [seventh_source_split,List.length_append,init_seventh_body_length]; simp; omega),
      cp,if_neg (by simp),seventh_source_split,kind_concat (by rw [init_seventh_body_length]; omega)]
    simp [L]
  · apply M_of_triv cp
    have old : Stable (initSeventhBody n) := by
      have oldLocal : LocallyStable (sixthCompletionPrefix n) := by
        have E : sixthCompletionPrefix n=initSixthBody n++
            ([sixthAnchor]++sixthRefBand n).map (mapRow (fourthGapMap n)) := by
          unfold sixthCompletionPrefix fifthGapFrame initSixthBody sixthRefTail
          simp only [List.map_nil,List.append_nil]
          rw [fourthGapFrame_rows n (fifthFill 0),
            fourthGapFrame_rows n (fifthFill 0++[sixthAnchor]++sixthRefBand n)]
          simp only [List.map_append,List.append_assoc]
        rw [E,initSixthBody,fourthGapFrame_rows,shifted_fifth_fill]
        apply locals_append_even (locals_append_even (fifth_completion_prefix_local n) (fifth_fill_even n))
        intro z hz
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
        have q : suitable r.1=false := by
          rcases List.mem_append.mp hr with a|b
          · obtain rfl:=List.mem_singleton.mp a
            decide
          · exact init_even_band _ _ _ (by rfl) r b
        simpa only [mapRow,suitable,List.length_map] using q
      rw [initSeventhBody,fifthGapFrame_rows,shifted_sixth_fill]
      exact stable_of_local (locals_append_even oldLocal (sixth_fill_even n))
    intro z hz hz'
    rcases List.mem_append.mp hz with h|h
    · exact old _ z h hz'
    · rcases List.mem_append.mp h with h|h
      · obtain rfl := List.mem_singleton.mp h
        simp [suitable] at hz'
      · rw [init_even_band _ _ _ (by rfl) z h] at hz'
        contradiction

theorem init_seventh_state_length (n : ℕ) : (initSeventhState n).length=641+6*n := by
  simp only [initSeventhState,init_seventh_body_length,initSeventhCopy,List.length_append,
    List.length_singleton,fixedStemRows_length]
  omega

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_seventh_band_cross
