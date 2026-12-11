import LogicUnity.Lanes.AstraA6.InitTwoGapTrace

/-! The first multirow copy in the two-gap phase creates a third
inserted band. The original width is retained in its cardinality. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def refT : Row := (twoGapTerm 32).1
private def phi (n : ℕ) : ℕ→ℕ := sh 71 n ∘ sh 135 n
private def thirdT (n : ℕ) : Row := refT.map (phi n)

private theorem phi_mono (n : ℕ) : StrictMono (phi n) := by
  intro x y xy
  unfold phi Function.comp sh
  split_ifs <;> omega

private theorem phi_low {n x : ℕ} (hi : x < 71) : phi n x=x := by
  simp [phi,sh,hi,show x < 135 by omega]

private theorem phi_high {n x : ℕ} (hi : 135≤x) : phi n x=x+2*n := by
  simp only [phi,Function.comp_apply,sh,if_neg (show ¬(x<135) by omega),if_neg (show ¬(x+n<71) by omega)]
  omega

private theorem ref_head : refT.headD 0=0 := by decide

private theorem thirdHead (n : ℕ) : (thirdT n).headD 0=0 := by
  have E : (refT.map (phi n)).headD (phi n 0)=phi n (refT.headD 0) := by
    cases refT <;> rfl
  simpa only [thirdT,ref_head,phi_low (by decide : (0:ℕ)<71)] using E

private theorem thirdFromEnd (n i : ℕ) :
    fromEnd (thirdT n) i=phi n (fromEnd refT i) := by
  unfold thirdT phi
  rw [←List.map_map,GapCopy.fromEnd_sh (by decide : (0:ℕ)<71),GapCopy.fromEnd_sh (by decide : (0:ℕ)<135)]
  rfl

private theorem thirdBounds (n : ℕ) :
    fromEnd (thirdT n) 71=69 ∧ fromEnd (thirdT n) 70=71+n ∧ fromEnd (thirdT n) 2=262+2*n := by
  rw [thirdFromEnd,thirdFromEnd,thirdFromEnd,
    show fromEnd refT 71=69 from by decide,show fromEnd refT 70=71 from by decide,
    show fromEnd refT 2=262 from by decide,phi_low (by decide : (69:ℕ)<71),
    phi_high (by decide : 135≤(262:ℕ))]
  simp [phi,sh]

private theorem third_idxOf (n x : ℕ) (t : Row) :
    (t.map (phi n)).idxOf (phi n x)=t.idxOf x := by
  induction t with
  | nil => rfl
  | cons b bs ih =>
    by_cases eq : b=x
    · subst b; simp
    · simp only [List.map_cons,List.idxOf_cons_ne _ eq,
        List.idxOf_cons_ne _ ((phi_mono n).injective.ne eq),ih]

private theorem third_low_entry (n x y : ℕ) (xl : x < 69) (mem : x∈refT)
    (val : refT.getD (refT.idxOf x+69) 0=y) (yh : 135≤y) :
    apEntry (thirdT n) 69 x=some (y+2*n) := by
  have fix := phi_low (n:=n) (show x < 71 by omega)
  have I : (thirdT n).idxOf x=refT.idxOf x := by
    rw [←fix,thirdT,third_idxOf,fix]
  have G : (thirdT n).getD ((thirdT n).idxOf x+69) 0=y+2*n := by
    rw [I]
    have Z : phi n 0=0 := phi_low (by decide)
    change (refT.map (phi n)).getD (refT.idxOf x+69) 0=_
    conv_lhs => rw [←Z]
    rw [List.getD_map,val,phi_high yh]
  have m' : x∈thirdT n := List.mem_map.mpr ⟨x,mem,fix⟩
  have ⟨a,b,j⟩ := thirdBounds n
  simp only [apEntry,show 69+1=70 from rfl,show 69+2=71 from rfl,a,b,thirdHead,
    if_neg (show ¬(71+n<x) by omega),if_neg (show ¬x<0 by omega),if_pos xl,if_pos m',G]

private theorem third_high_entry (n x : ℕ) (lo : 69≤x) (hi : x≤71+n) :
    apEntry (thirdT n) 69 x=some (262+2*n+x-69) := by
  have ⟨a,b,j⟩ := thirdBounds n
  simp only [apEntry,show 69+1=70 from rfl,show 69+2=71 from rfl,a,b,j,thirdHead,
    if_neg (not_lt_of_ge hi),if_neg (show ¬x<0 by omega),if_neg (not_lt_of_ge lo)]

private def thirdDest (n : ℕ) := 262+2*n

private theorem source69 (n : ℕ) :
    ap [64,65,66,68,69,70] (thirdT n) 69 =
      some ([195+2*n,196+2*n,197+2*n,261+2*n,thirdDest n,263+2*n]) := by
  have len : (thirdT n).length=138 := by simp only [thirdT,List.length_map]; decide
  have ⟨a,_,_⟩ := thirdBounds n
  rw [ap,if_neg (by rw [len,a]; decide)]
  simp only [optMap,third_low_entry n 64 195 (by decide) (by decide) (by decide) (by decide),
    third_low_entry n 65 196 (by decide) (by decide) (by decide) (by decide),
    third_low_entry n 66 197 (by decide) (by decide) (by decide) (by decide),
    third_low_entry n 68 261 (by decide) (by decide) (by decide) (by decide),
    third_high_entry n 69 (by decide) (by omega),third_high_entry n 70 (by decide) (by omega),
    thirdDest,show 262+2*n+69-69=262+2*n by omega,show 262+2*n+70-69=263+2*n by omega]

private theorem sourceBand (n i : ℕ) (hi : i≤n) :
    ap [64,65,66,67,68,69,70+i,70+i+1] (thirdT n) 69 =
      some ([195+2*n,196+2*n,197+2*n,198+2*n,261+2*n,thirdDest n,263+2*n+i,263+2*n+i+1]) := by
  have len : (thirdT n).length=138 := by simp only [thirdT,List.length_map]; decide
  have ⟨a,_,_⟩ := thirdBounds n
  rw [ap,if_neg (by rw [len,a]; decide)]
  simp only [optMap,third_low_entry n 64 195 (by decide) (by decide) (by decide) (by decide),
    third_low_entry n 65 196 (by decide) (by decide) (by decide) (by decide),
    third_low_entry n 66 197 (by decide) (by decide) (by decide) (by decide),
    third_low_entry n 67 198 (by decide) (by decide) (by decide) (by decide),
    third_low_entry n 68 261 (by decide) (by decide) (by decide) (by decide),
    third_high_entry n 69 (by decide) (by omega),third_high_entry n (70+i) (by omega) (by omega),
    third_high_entry n (70+i+1) (by omega) (by omega),thirdDest,
    show 262+2*n+69-69=262+2*n by omega,
    show 262+2*n+(70+i)-69=263+2*n+i by omega,
    show 262+2*n+(70+i+1)-69=263+2*n+i+1 by omega]


private def thirdTransport (n : ℕ) (z : Row × ℕ) : Option (Row × ℕ) :=
  (ap z.1 (thirdT n) 69).map (fun row=>(row,z.2))

private theorem third_append {α β : Type} (g : α→Option β) {A B : List α} {C D : List β}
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

private def thirdCopyHeader (n : ℕ) : Row := [195+2*n,196+2*n,197+2*n,198+2*n,261+2*n,thirdDest n]

private theorem third_band_map (n k : ℕ) (hk : k≤n+1) :
    optMap (thirdTransport n) (initGapBand k)=
      some (fixedStemRows (thirdCopyHeader n) 4 (263+2*n) k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [initGapBand,fixedStemRows]
    have R := sourceBand n k (by omega)
    exact third_append _ (ih (by omega))
      (by simp only [thirdTransport,List.cons_append,List.nil_append,Prod.fst,Prod.snd,R,thirdCopyHeader,optMap,Option.map_some])

def initThirdBody (n : ℕ) : Pat := twoGapFrame n twoGapBody

def initThirdCopy (n : ℕ) : Pat :=
  [([195+2*n,196+2*n,197+2*n,261+2*n,thirdDest n,263+2*n],3)]++
    fixedStemRows (thirdCopyHeader n) 4 (263+2*n) (n+1)

def initThirdState (n : ℕ) : Pat := initThirdBody n++initThirdCopy n

theorem init_third_body_length (n : ℕ) : (initThirdBody n).length=261+2*n := by
  have L : twoGapMiddle.length=64 := by decide
  have R : twoGapBody.length=127 := by decide
  simp only [initThirdBody,twoGapFrame,GapCopy.frame_length,twoGapLow_length,L,R,
    twoGapUpperBand,twoGapLowerBand,fixedStemRows_length,List.length_append,List.length_map]
  omega

private theorem third_source_split (n : ℕ) :
    twoGapState n 32=initThirdBody n++[(thirdT n,69)] := by
  rw [twoGapState,twoGapFrame_append]
  have L : (twoGapTerm 32).2=69 := by decide
  simp only [initThirdBody,thirdT,refT,phi,List.map_singleton,mapRow,List.map_map,L]

theorem init_third_band_cross (n : ℕ) :
    Raw.case (twoGapState n 32)=.M ∧ M (twoGapState n 32)=some (initThirdState n) := by
  let pre := firstInitPrefix.take 68
  let blk := [([64,65,66,68,69,70],3)]++initGapBand (n+1)
  let D := twoGapMiddle++twoGapUpperBand n++twoGapBody.map (mapRow (sh 135 n))
  let mid := D.map (mapRow (sh 71 n))
  have preEq : firstInitPrefix=pre++[([64,65,66,68,69,70],3)] := by decide
  have body : initThirdBody n=pre++blk++mid := by
    simp only [initThirdBody,twoGapFrame,GapCopy.frame,twoGapLow_length,twoGapLowerBand,
      fixedStemRows_length,mid,D,twoGapLow,blk,init_band_split,List.append_assoc]
    rw [preEq]
    rfl
  have mg : optMap (thirdTransport n) blk=some (initThirdCopy n) :=
    third_append _ (by simp [optMap,thirdTransport,source69]) (third_band_map n (n+1) le_rfl)
  have L : (thirdT n).length=138 := by simp only [thirdT,List.length_map]; decide
  have ⟨a,b,j⟩ := thirdBounds n
  have ne : pre.length+blk.length+mid.length≠1 := by
    rw [←List.length_append,←List.length_append,←body,init_third_body_length]
    omega
  have cp : copied (twoGapState n 32)=some (initThirdState n) := by
    rw [third_source_split,initThirdState,body]
    exact copied_block (by omega) (by rw [a]; decide) (by
      simp only [a,b,blk,List.length_append,List.length_singleton,initGapBand,fixedStemRows_length]; omega) ne mg
  constructor
  · rw [Raw.case,if_neg (by rw [third_source_split,List.length_append,init_third_body_length]; simp; omega),
      cp,if_neg (by simp),third_source_split,kind_concat (by rw [init_third_body_length]; omega)]
    simp [L]
  · apply M_of_triv cp
    have old : Stable (initThirdBody n) := stable_of_local
      (twoGapFrame_local n twoGapBody (by decide : ∀ z∈twoGapLow++twoGapMiddle++twoGapBody,
        suitable z.1=true → Local (twoGapLow++twoGapMiddle++twoGapBody) z))
    intro z hz hz'
    rcases List.mem_append.mp hz with h|h
    · exact old _ z h hz'
    · rcases List.mem_append.mp h with h|h
      · obtain rfl := List.mem_singleton.mp h
        simp [suitable] at hz'
      · rw [init_even_band _ _ _ (by rfl) z h] at hz'
        contradiction

theorem init_third_state_length (n : ℕ) : (initThirdState n).length=263+3*n := by
  simp only [initThirdState,init_third_body_length,initThirdCopy,List.length_append,
    List.length_singleton,fixedStemRows_length]
  omega

theorem init_positive_child_moves_eightyone (m : ℕ) :
    moves 81 (firstInitPrefix++initChildRows (m+1))=some (initThirdState (2^(m+1)-2)) := by
  have W := init_third_band_cross (2^(m+1)-2)
  refine moves_append_checked (init_positive_child_moves_eighty m) (n:=1) ?_
  simp only [moves,W.1,if_true,W.2,Option.bind_some]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_eightyone
