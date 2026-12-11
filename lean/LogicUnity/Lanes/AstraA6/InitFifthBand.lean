import LogicUnity.Lanes.AstraA6.InitFourthRunTrace

/-! The copy after the fourth singleton run crosses the first gap
again and makes a new width band above the entire retained prefix. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

private def refT : Row := (fourthRunTerm 87).1
private def phi (n : ℕ) : ℕ→ℕ := thirdGapMap n
private def fifthT (n : ℕ) : Row := refT.map (phi n)

private theorem phi_mono (n : ℕ) : StrictMono (phi n) := by
  intro x y xy
  unfold phi thirdGapMap Function.comp sh
  split_ifs <;> omega

private theorem phi_low {n x : ℕ} (hi : x < 71) : phi n x=x := by
  simp [phi,thirdGapMap,sh,hi,show x < 135 by omega,show x < 263 by omega]

private theorem phi_high {n x : ℕ} (hi : 263≤x) : phi n x=x+3*n := map_three_full n x hi

private theorem ref_head : refT.headD 0=0 := by decide

private theorem fifthHead (n : ℕ) : (fifthT n).headD 0=0 := by
  have E : (refT.map (phi n)).headD (phi n 0)=phi n (refT.headD 0) := by
    cases refT <;> rfl
  simpa only [fifthT,ref_head,phi_low (by decide : (0:ℕ)<71)] using E

private theorem fifthFromEnd (n i : ℕ) :
    fromEnd (fifthT n) i=phi n (fromEnd refT i) := by
  unfold fifthT phi thirdGapMap
  rw [←List.map_map,←List.map_map,GapCopy.fromEnd_sh (by decide : (0:ℕ)<71),GapCopy.fromEnd_sh (by decide : (0:ℕ)<135), GapCopy.fromEnd_sh (by decide : (0:ℕ)<263)]
  rfl

private theorem fifthBounds (n : ℕ) :
    fromEnd (fifthT n) 71=69 ∧ fromEnd (fifthT n) 70=71+n ∧ fromEnd (fifthT n) 2=390+3*n := by
  rw [fifthFromEnd,fifthFromEnd,fifthFromEnd,
    show fromEnd refT 71=69 from by decide,show fromEnd refT 70=71 from by decide,
    show fromEnd refT 2=390 from by decide,phi_low (by decide : (69:ℕ)<71),
    phi_high (by decide : 263≤(390:ℕ))]
  simp [phi,thirdGapMap,sh]

private theorem fifth_idxOf (n x : ℕ) (t : Row) :
    (t.map (phi n)).idxOf (phi n x)=t.idxOf x := by
  induction t with
  | nil => rfl
  | cons b bs ih =>
    by_cases eq : b=x
    · subst b; simp
    · simp only [List.map_cons,List.idxOf_cons_ne _ eq,
        List.idxOf_cons_ne _ ((phi_mono n).injective.ne eq),ih]

private theorem fifth_low_entry (n x y : ℕ) (xl : x < 69) (mem : x∈refT)
    (val : refT.getD (refT.idxOf x+69) 0=y) (yh : 263≤y) :
    apEntry (fifthT n) 69 x=some (y+3*n) := by
  have fix := phi_low (n:=n) (show x < 71 by omega)
  have I : (fifthT n).idxOf x=refT.idxOf x := by
    rw [←fix,fifthT,fifth_idxOf,fix]
  have G : (fifthT n).getD ((fifthT n).idxOf x+69) 0=y+3*n := by
    rw [I]
    have Z : phi n 0=0 := phi_low (by decide)
    change (refT.map (phi n)).getD (refT.idxOf x+69) 0=_
    conv_lhs => rw [←Z]
    rw [List.getD_map,val,phi_high yh]
  have m' : x∈fifthT n := List.mem_map.mpr ⟨x,mem,fix⟩
  have ⟨a,b,j⟩ := fifthBounds n
  simp only [apEntry,show 69+1=70 from rfl,show 69+2=71 from rfl,a,b,fifthHead,
    if_neg (show ¬(71+n<x) by omega),if_neg (show ¬x<0 by omega),if_pos xl,if_pos m',G]

private theorem fifth_high_entry (n x : ℕ) (lo : 69≤x) (hi : x≤71+n) :
    apEntry (fifthT n) 69 x=some (390+3*n+x-69) := by
  have ⟨a,b,j⟩ := fifthBounds n
  simp only [apEntry,show 69+1=70 from rfl,show 69+2=71 from rfl,a,b,j,fifthHead,
    if_neg (not_lt_of_ge hi),if_neg (show ¬x<0 by omega),if_neg (not_lt_of_ge lo)]

def fifthDest (n : ℕ) := 390+3*n

private theorem source69 (n : ℕ) :
    ap [64,65,66,68,69,70] (fifthT n) 69 =
      some ([323+3*n,324+3*n,325+3*n,389+3*n,fifthDest n,391+3*n]) := by
  have len : (fifthT n).length=138 := by simp only [fifthT,List.length_map]; decide
  have ⟨a,_,_⟩ := fifthBounds n
  rw [ap,if_neg (by rw [len,a]; decide)]
  simp only [optMap,fifth_low_entry n 64 323 (by decide) (by decide) (by decide) (by decide),
    fifth_low_entry n 65 324 (by decide) (by decide) (by decide) (by decide),
    fifth_low_entry n 66 325 (by decide) (by decide) (by decide) (by decide),
    fifth_low_entry n 68 389 (by decide) (by decide) (by decide) (by decide),
    fifth_high_entry n 69 (by decide) (by omega),fifth_high_entry n 70 (by decide) (by omega),
    fifthDest,show 390+3*n+69-69=390+3*n by omega,show 390+3*n+70-69=391+3*n by omega]

private theorem sourceBand (n i : ℕ) (hi : i≤n) :
    ap [64,65,66,67,68,69,70+i,70+i+1] (fifthT n) 69 =
      some ([323+3*n,324+3*n,325+3*n,326+3*n,389+3*n,fifthDest n,391+3*n+i,391+3*n+i+1]) := by
  have len : (fifthT n).length=138 := by simp only [fifthT,List.length_map]; decide
  have ⟨a,_,_⟩ := fifthBounds n
  rw [ap,if_neg (by rw [len,a]; decide)]
  simp only [optMap,fifth_low_entry n 64 323 (by decide) (by decide) (by decide) (by decide),
    fifth_low_entry n 65 324 (by decide) (by decide) (by decide) (by decide),
    fifth_low_entry n 66 325 (by decide) (by decide) (by decide) (by decide),
    fifth_low_entry n 67 326 (by decide) (by decide) (by decide) (by decide),
    fifth_low_entry n 68 389 (by decide) (by decide) (by decide) (by decide),
    fifth_high_entry n 69 (by decide) (by omega),fifth_high_entry n (70+i) (by omega) (by omega),
    fifth_high_entry n (70+i+1) (by omega) (by omega),fifthDest,
    show 390+3*n+69-69=390+3*n by omega,
    show 390+3*n+(70+i)-69=391+3*n+i by omega,
    show 390+3*n+(70+i+1)-69=391+3*n+i+1 by omega]


private def fifthTransport (n : ℕ) (z : Row × ℕ) : Option (Row × ℕ) :=
  (ap z.1 (fifthT n) 69).map (fun row=>(row,z.2))

private theorem fifth_append {α β : Type} (g : α→Option β) {A B : List α} {C D : List β}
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

def fifthCopyHeader (n : ℕ) : Row := [323+3*n,324+3*n,325+3*n,326+3*n,389+3*n,fifthDest n]

private theorem fifth_band_map (n k : ℕ) (hk : k≤n+1) :
    optMap (fifthTransport n) (initGapBand k)=
      some (fixedStemRows (fifthCopyHeader n) 4 (391+3*n) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [initGapBand,fixedStemRows]
    have R := sourceBand n k (by omega)
    exact fifth_append _ (ih (by omega))
      (by simp only [fifthTransport,List.cons_append,List.nil_append,Prod.fst,Prod.snd,R,fifthCopyHeader,optMap,Option.map_some])


def initFifthBody (n : ℕ) : Pat := thirdGapFrame n fourthRefTail

def initFifthCopy (n : ℕ) : Pat :=
  [([323+3*n,324+3*n,325+3*n,389+3*n,fifthDest n,391+3*n],3)]++
    fixedStemRows (fifthCopyHeader n) 4 (391+3*n) (n+1)

def initFifthState (n : ℕ) : Pat := initFifthBody n++initFifthCopy n

theorem init_fifth_body_length (n : ℕ) : (initFifthBody n).length=389+3*n := by
  have L : fourthRefTail.length=127 := by decide
  simp only [initFifthBody,thirdGapFrame_rows,third_gap_body_length,List.length_append,List.length_map,L]
  omega

private theorem fifth_source_split (n : ℕ) :
    fourthRunState n 87=initFifthBody n++[(fifthT n,69)] := by
  have L : (fourthRunTerm 87).2=69 := by decide
  simp only [fourthRunState,initFifthBody,fifthT,refT,phi,mapRow,L]

theorem init_fifth_band_cross (n : ℕ) :
    Raw.case (fourthRunState n 87)=.M ∧ M (fourthRunState n 87)=some (initFifthState n) := by
  let pre := firstInitPrefix.take 68
  let blk := [([64,65,66,68,69,70],3)]++initGapBand (n+1)
  let upper := twoGapBody++[thirdGapAnchor]++thirdGapBand n++fourthRefTail.map (mapRow (sh 263 n))
  let D := twoGapMiddle++twoGapUpperBand n++upper.map (mapRow (sh 135 n))
  let mid := D.map (mapRow (sh 71 n))
  have preEq : firstInitPrefix=pre++[([64,65,66,68,69,70],3)] := by decide
  have body : initFifthBody n=pre++blk++mid := by
    simp only [initFifthBody,thirdGapFrame,twoGapFrame,GapCopy.frame,twoGapLow_length,twoGapLowerBand,
      fixedStemRows_length,mid,D,upper,twoGapLow,blk,init_band_split,List.append_assoc]
    rw [preEq]
    rfl
  have mg : optMap (fifthTransport n) blk=some (initFifthCopy n) :=
    fifth_append _ (by simp [optMap,fifthTransport,source69]) (fifth_band_map n (n+1) le_rfl)
  have L : (fifthT n).length=138 := by simp only [fifthT,List.length_map]; decide
  have ⟨a,b,j⟩ := fifthBounds n
  have ne : pre.length+blk.length+mid.length≠1 := by
    rw [←List.length_append,←List.length_append,←body,init_fifth_body_length]
    omega
  have cp : copied (fourthRunState n 87)=some (initFifthState n) := by
    rw [fifth_source_split,initFifthState,body]
    exact copied_block (by omega) (by rw [a]; decide) (by
      simp only [a,b,blk,List.length_append,List.length_singleton,initGapBand,fixedStemRows_length]; omega) ne mg
  constructor
  · rw [Raw.case,if_neg (by rw [fifth_source_split,List.length_append,init_fifth_body_length]; simp; omega),
      cp,if_neg (by simp),fifth_source_split,kind_concat (by rw [init_fifth_body_length]; omega)]
    simp [L]
  · apply M_of_triv cp
    have old : Stable (initFifthBody n) := by
      rw [initFifthBody,thirdGapFrame_rows,fourthRefTail,List.map_append,←List.append_assoc]
      have F : (thirdFill 0).map (mapRow (thirdGapMap n))=thirdFill n := by
        have T := init_third_completed_frame n
        rw [init_third_completed_rows,thirdGapFrame_rows,shifted_third_terminal] at T
        exact List.append_cancel_left (List.append_cancel_right T).symm
      rw [F]
      apply stable_of_local (locals_append_even (locals_append_even (third_body_local n) (third_fill_even n)) _)
      intro z hz
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
      have R : suitable r.1=false := (by decide : ∀ r∈fourthAddedRows,suitable r.1=false) r hr
      simpa only [mapRow,suitable,List.length_map] using R
    intro z hz hz'
    rcases List.mem_append.mp hz with h|h
    · exact old _ z h hz'
    · rcases List.mem_append.mp h with h|h
      · obtain rfl := List.mem_singleton.mp h
        simp [suitable] at hz'
      · rw [init_even_band _ _ _ (by rfl) z h] at hz'
        contradiction

theorem init_fifth_state_length (n : ℕ) : (initFifthState n).length=391+4*n := by
  simp only [initFifthState,init_fifth_body_length,initFifthCopy,List.length_append,
    List.length_singleton,fixedStemRows_length]
  omega

theorem init_positive_child_moves_two_three_two (m : ℕ) :
    moves 232 (firstInitPrefix++initChildRows (m+1))=some (initFifthState (2^(m+1)-2)) := by
  have W := init_fifth_band_cross (2^(m+1)-2)
  refine moves_append_checked (init_positive_child_moves_two_three_one m) (n:=1) ?_
  simp only [moves,W.1,if_true,W.2,Option.bind_some]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_two_three_two
