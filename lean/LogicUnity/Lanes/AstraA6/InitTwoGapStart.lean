import LogicUnity.Lanes.AstraA6.InitSecondCompletion

/-! The second completed positive child is one fixed chart with two
independent copies of the extra stem width inserted at literal gaps. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

set_option maxRecDepth 100000
set_option maxHeartbeats 300000

def twoGapLow : Pat := firstInitPrefix++[([64,65,66,67,68,69,70,71],4)]

def twoGapMiddle : Pat :=
  initGapTail.map (mapRow (sh 70 1))++[([64,65,66,133,134,135],3)]

def twoGapLowerBand (n : ℕ) : Pat := fixedStemRows [64,65,66,67,68,69] 4 71 n

def twoGapUpperBand (n : ℕ) : Pat := fixedStemRows [64,65,66,67,133,134] 4 135 n

def twoGapRefUpper : Pat := (initSecondState 0).drop 134

def twoGapHighFrame (n : ℕ) (B : Pat) : Pat :=
  GapCopy.frame (twoGapLow++twoGapMiddle) (twoGapUpperBand n) B

def twoGapFrame (n : ℕ) (B : Pat) : Pat :=
  GapCopy.frame twoGapLow (twoGapLowerBand n)
    (twoGapMiddle++twoGapUpperBand n++B.map (mapRow (sh 135 n)))

theorem twoGapLow_length : twoGapLow.length=70 := by decide

theorem twoGapMid_length : (twoGapLow++twoGapMiddle).length=134 := by decide

private theorem init_band_split (n : ℕ) :
    initGapBand (n+1)=[([64,65,66,67,68,69,70,71],4)]++twoGapLowerBand n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change initGapBand (n+1)++[([64,65,66,67,68,69,70+(n+1),70+(n+1)+1],4)]=_
    rw [ih]
    simp only [twoGapLowerBand,fixedStemRows,List.append_assoc]
    have e : 70+(n+1)=71+n := by omega
    simp only [e]
    rfl

private theorem split_ap (n x : ℕ) : sh 71 n (sh 70 1 x)=sh 70 (n+1) x := by
  simp only [sh]
  split_ifs <;> omega

private theorem middle_shift (n : ℕ) :
    twoGapMiddle.map (mapRow (sh 71 n))=
      initGapTail.map (mapRow (sh 70 (n+1)))++
        [([64,65,66,132+(n+1),133+(n+1),134+(n+1)],3)] := by
  have f : (mapRow (sh 71 n)) ∘ (mapRow (sh 70 1))=mapRow (sh 70 (n+1)) := by
    funext r
    simp only [Function.comp_apply,mapRow,List.map_map]
    congr 2
    funext x
    exact split_ap n x
  simp [twoGapMiddle,f,mapRow,sh,Nat.add_right_comm,Nat.add_comm,Nat.add_left_comm]

private theorem upper_shift (n i : ℕ) :
    (twoGapUpperBand i).map (mapRow (sh 71 n))=
      fixedStemRows [64,65,66,67,132+(n+1),133+(n+1)] 4 (134+(n+1)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [twoGapUpperBand,fixedStemRows,List.map_append,List.map_cons,List.map_nil] at ih ⊢
    rw [ih]
    simp only [mapRow,List.map_append,List.map_cons,List.map_nil]
    have A : sh 71 n 133=132+(n+1) := by simp [sh]; omega
    have B : sh 71 n 134=133+(n+1) := by simp [sh]; omega
    have C : sh 71 n (135+i)=134+(n+1)+i := by simp [sh,show ¬(135+i<71) by omega]; omega
    have D : sh 71 n (135+i+1)=134+(n+1)+i+1 := by simp [sh,show ¬(135+i+1<71) by omega]; omega
    simp only [A,B,C,D,show sh 71 n 64=64 from rfl,show sh 71 n 65=65 from rfl,
      show sh 71 n 66=66 from rfl,show sh 71 n 67=67 from rfl]

theorem twoGapFrame_append (n : ℕ) (B C : Pat) :
    twoGapFrame n (B++C)=twoGapFrame n B++
      (C.map (mapRow (sh 135 n))).map (mapRow (sh 71 n)) := by
  simp only [twoGapFrame,List.map_append,GapCopy.frame,twoGapLow_length,twoGapLowerBand,
    fixedStemRows_length,List.append_assoc]

theorem twoGap_precompletion (n : ℕ) :
    initCrossReturnPrefix n=twoGapFrame n [] := by
  simp only [twoGapFrame,List.map_nil,List.append_nil,GapCopy.frame,twoGapLow_length,twoGapLowerBand,
    fixedStemRows_length,List.map_append,middle_shift,upper_shift]
  change _ = _
  unfold initCrossReturnPrefix initCrossBody GapCopy.frame
  simp only [firstInitPrefix_length,initGapBand,fixedStemRows_length] at *
  have split := init_band_split n
  unfold initGapBand at split
  rw [split]
  simp only [twoGapLow,twoGapLowerBand,show (70:ℕ)+1=71 from rfl,show (69:ℕ)+1=70 from rfl,
    middle_shift,upper_shift,List.append_assoc,List.cons_append,List.nil_append]


private def sortedSecond (k : ℕ) : List ℕ :=
  (initSecondEntries k).insertionSort (·≤·)

private theorem sortedSecond_length (k : ℕ) : (sortedSecond k).length=127 := by
  rw [sortedSecond,List.length_insertionSort,init_second_entries_length]

private def tailChart (A B j : ℕ) (C : List ℕ) : Pat :=
  (List.range C.length).map (fun r =>
    ([0,1,2]++C.take (r+1)++[A,B,j]++List.range' (j+1) (r+1),3+r+1))++
  [([0,1,2]++C++[A,B,j]++List.range' (j+1) (C.length+1),3+C.length)]

private def secondTail (k : ℕ) : Pat :=
  tailChart (132+k) (133+k) (133+2*k) (sortedSecond k)

private theorem completion_tailChart (P : Pat) (A B j : ℕ) (T : List ℕ) (pos : T.length≠0)
    (hj : P.length+1=j) :
    comp (P++[([0,1,2,A,B,j,j+1],3)]) (P.length+1) T=
      P++tailChart A B j (T.insertionSort (·≤·)) := by
  let r : Row × ℕ := ([0,1,2,A,B,j,j+1],3)
  have LL : (P++[r]).length=j := by simp [hj]
  change comp (P++[r]) (P.length+1) T=_
  unfold comp
  dsimp only
  rw [List.length_insertionSort,if_neg pos,Nat.add_sub_cancel,
    List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero]
  have empty : (P++[r]).drop j=[] := List.drop_eq_nil_of_le LL.le
  rw [hj,empty,List.map_nil]
  simp only [List.append_nil,List.take_left',r,tailChart,List.append_assoc,List.length_insertionSort]
  rfl

private theorem secondTail_actual (n : ℕ) :
    initSecondState n=initCrossReturnPrefix n++secondTail (n+1) := by
  have LL : (initCrossReturnPrefix n).length+1=133+2*(n+1) := by
    rw [init_cross_return_prefix_length]; omega
  have nz : (initSecondEntries (n+1)).length≠0 := by rw [init_second_entries_length]; decide
  rw [initSecondState_raw,secondTail,sortedSecond,show 134+2*(n+1)=133+2*(n+1)+1 by omega]
  exact completion_tailChart (initCrossReturnPrefix n) (132+(n+1)) (133+(n+1))
    (133+2*(n+1)) (initSecondEntries (n+1)) nz LL

private theorem gap_sort_shift (n : ℕ) :
    (sortedSecond 1).map (sh 71 n)=sortedSecond (n+1) := by
  have ord : StrictMono (sh 71 n) := by
    intro a b ab
    unfold sh
    split_ifs <;> omega
  have sortE := List.map_insertionSort (fun a b : ℕ=>a≤b) (fun a b : ℕ=>a≤b)
    (sh 71 n) (initSecondEntries 1) (fun a _ b _=>ord.le_iff_le.symm)
  rw [sortedSecond,sortE,sortedSecond]
  congr 1
  simp only [initSecondEntries,List.map_dropLast,List.map_drop,List.map_map]
  rw [show sh 71 n ∘ sh 70 1=sh 70 (n+1) by funext x; exact split_ap n x]

private theorem gap_sort_high_fixed (n : ℕ) : (sortedSecond 1).map (sh 135 n)=sortedSecond 1 := by
  have bound : ∀ x∈sortedSecond 1, x<135 := by decide
  conv_rhs => rw [←List.map_id (sortedSecond 1)]
  exact List.map_congr_left (fun x m => if_pos (bound x m))

private theorem gap_range (c d a n : ℕ) (ha : c≤a) :
    (List.range' a n).map (sh c d)=List.range' (a+d) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ,List.range'_succ,List.map_cons,
      ih (a+1) (by omega),show a+1+d=a+d+1 by omega]
    simp [sh,show ¬(a<c) by omega]

private theorem secondTail_shift (n : ℕ) :
    ((secondTail 1).map (mapRow (sh 135 n))).map (mapRow (sh 71 n))=secondTail (n+1) := by
  let f := sh 71 n ∘ sh 135 n
  have compose : mapRow (sh 71 n) ∘ mapRow (sh 135 n)=mapRow f := by
    funext r
    simp only [Function.comp_apply,mapRow,List.map_map]
    rfl
  have F : (sortedSecond 1).map f=sortedSecond (n+1) := by
    rw [←List.map_map,gap_sort_high_fixed,gap_sort_shift]
  have Ftake (r : ℕ) : ((sortedSecond 1).take r).map f=(sortedSecond (n+1)).take r := by
    rw [List.map_take,F]
  have G (r : ℕ) :
      (List.range' 136 r).map f=List.range' (134+2*(n+1)) r := by
    rw [←List.map_map,gap_range 135 n 136 r (by decide),
      gap_range 71 n (136+n) r (by omega),show 136+n+n=134+2*(n+1) by omega]
  have s0 : f 0=0 := rfl
  have s1 : f 1=1 := rfl
  have s2 : f 2=2 := rfl
  have sa : f 133=132+(n+1) := by simp [f,sh]; omega
  have sb : f 134=133+(n+1) := by simp [f,sh]; omega
  have sc : f 135=133+2*(n+1) := by
    simp [f,sh,show ¬(135+n<71) by omega]; omega
  rw [List.map_map,compose]
  simp only [secondTail,tailChart,sortedSecond_length,List.map_append,List.map_cons,List.map_nil,
    mapRow,List.map_map,Function.comp_apply,List.append_assoc,List.cons_append,F,Ftake,s0,s1,s2,sa,sb,sc]
  have base : 133+2*(1:ℕ)+1=136 := rfl
  simp only [base,G,show (132:ℕ)+1=133 from rfl,show (133:ℕ)+1=134 from rfl,
    show (133:ℕ)+2*1=135 from rfl,sa,sb,sc,show 133+2*(n+1)+1=134+2*(n+1) by omega]
  refine congrArg₂ List.append ?_ rfl
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,mapRow,List.map_append,List.map_cons,List.map_nil,Ftake,s0,s1,s2,sa,sb,sc,base,G,
    show (132:ℕ)+1=133 from rfl,show (133:ℕ)+1=134 from rfl,
    show (133:ℕ)+2*1=135 from rfl,show 133+2*(n+1)+1=134+2*(n+1) by omega,List.nil_append]

private theorem twoGapRefUpper_eq : twoGapRefUpper=secondTail 1 := by
  rw [twoGapRefUpper,secondTail_actual]
  have L : (initCrossReturnPrefix 0).length=134 := init_cross_return_prefix_length 0
  rw [←L]
  simp

theorem init_second_two_gap (n : ℕ) : initSecondState n=twoGapFrame n twoGapRefUpper := by
  rw [secondTail_actual,twoGap_precompletion,←List.nil_append twoGapRefUpper,twoGapFrame_append,
    twoGapRefUpper_eq,secondTail_shift]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_second_two_gap
