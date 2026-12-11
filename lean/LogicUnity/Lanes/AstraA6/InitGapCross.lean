import LogicUnity.Lanes.AstraA6.InitGapStart

/-! At the fortieth move the window crosses the inserted gap. It
copies row 69 and every stem row into the new terminal band. -/
namespace LogicUnity.Lanes.AstraA6

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def crossSource (k : ℕ) : Row := [68,69,70+k,132+k,133+k,134+k]

def initCrossBody (k : ℕ) : Pat := GapCopy.frame firstInitPrefix (initGapBand k) initGapTail

def initCrossEven (k : ℕ) : Pat :=
  [([64,65,66,132+k,133+k,134+k],3)]++
    fixedStemRows [64,65,66,67,132+k,133+k] 4 (134+k) k

def initCrossState (k : ℕ) : Pat := initCrossBody k++initCrossEven k

private theorem mapped_append {α β : Type} (f : α → Option β) {s t : List α} {u v : List β}
    (hs : optMap f s=some u) (ht : optMap f t=some v) :
    optMap f (s++t)=some (u++v) := by
  induction s generalizing u with
  | nil => cases Option.some.inj hs; exact ht
  | cons x xs ih =>
    simp only [optMap] at hs
    cases hx : f x <;> cases hxs : optMap f xs <;> rw [hx,hxs] at hs
    all_goals try contradiction
    rename_i b bs
    have e := Option.some.inj hs
    subst u
    simp only [List.cons_append,optMap,hx,ih hxs]

private def transport (k : ℕ) (r : Row × ℕ) : Option (Row × ℕ) :=
  (ap r.1 (crossSource k) 3).map (fun s=>(s,r.2))

private theorem transport69 (k : ℕ) :
    transport k ([64,65,66,68,69,70],3)=some ([64,65,66,132+k,133+k,134+k],3) := by
  simp (disch := omega) [transport,crossSource,ap,apEntry,fromEnd,optMap,List.idxOf,
    List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some,
    show ¬(70+k<64) by omega,show ¬(70+k<65) by omega,show ¬(70+k<66) by omega,
    show ¬(70+k<68) by omega,show ¬(70+k<69) by omega,show 133+k+1=134+k by omega]

private theorem transportStem (k i : ℕ) (hi : i < k) :
    transport k ([64,65,66,67,68,69]++[70+i,70+i+1],4)=
      some ([64,65,66,67,132+k,133+k]++[134+k+i,134+k+i+1],4) := by
  simp (disch := omega) [transport,crossSource,ap,apEntry,fromEnd,optMap,List.idxOf,
    List.findIdx,List.findIdx.go,List.getElem?_cons_zero,Option.getD_some,
    show ¬(70+k<64) by omega,show ¬(70+k<65) by omega,show ¬(70+k<66) by omega,
    show ¬(70+k<67) by omega,show ¬(70+k<68) by omega,show ¬(70+k<69) by omega,
    show ¬(k < i) by omega,show ¬(k ≤ i) by omega,show ¬(70+i<68) by omega,show ¬(70+i<69) by omega,
    show ¬(70+i+1<68) by omega,show ¬(70+i+1<69) by omega,
    show 133+k+(70+i)-69=134+k+i by omega,show 133+k+(70+i+1)-69=134+k+i+1 by omega]

private theorem transportBand (k n : ℕ) (hn : n≤k) :
    optMap (transport k) (initGapBand n)=
      some (fixedStemRows [64,65,66,67,132+k,133+k] 4 (134+k) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [initGapBand,fixedStemRows]
    have T := transportStem k n (by omega)
    change transport k ([64,65,66,67,68,69,70+n,70+n+1],4)=
      some ([64,65,66,67,132+k,133+k,134+k+n,134+k+n+1],4) at T
    exact mapped_append _ (ih (by omega)) (by simp only [List.cons_append,List.nil_append,optMap,T])

theorem init_even_band (r : Row) (a n : ℕ) (rn : r.length=6)
    (z : Row × ℕ) (hz : z∈fixedStemRows r 4 a n) : suitable z.1=false := by
  induction n with
  | zero => simp [fixedStemRows] at hz
  | succ n ih =>
    rw [fixedStemRows] at hz
    rcases List.mem_append.mp hz with h|h
    · exact ih h
    · obtain rfl := List.mem_singleton.mp h
      simp [suitable,rn]

private theorem cross_tail (k : ℕ) :
    initGapState k 31=initCrossBody k++[(crossSource k,3)] := by
  simp [initGapState,GapCopy.frame_append,initGapTerm,initGapTerminals,firstInitPrefix_length,
    mapRow,sh,initGapBand,fixedStemRows_length,initCrossBody,crossSource]

theorem init_gap_cross (k : ℕ) :
    Raw.case (initGapState k 31)=.M ∧ M (initGapState k 31)=some (initCrossState k) := by
  let pre := firstInitPrefix.take 68
  let blk := [([64,65,66,68,69,70],3)]++initGapBand k
  let mid := initGapTail.map (mapRow (sh 70 k))
  have preEq : firstInitPrefix=pre++[([64,65,66,68,69,70],3)] := by decide
  have body : initCrossBody k=pre++blk++mid := by
    simp only [initCrossBody,GapCopy.frame,firstInitPrefix_length,initGapBand,fixedStemRows_length,mid,blk]
    rw [preEq]
    simp only [List.append_assoc]
  have mapping : optMap (transport k) blk=some (initCrossEven k) :=
    mapped_append _ (by simp [optMap,transport69]) (transportBand k k le_rfl)
  have cap : pre.length+blk.length+mid.length≠1 := by
    rw [←List.length_append,←List.length_append,←body,initCrossBody,init_gap_body_length]
    omega
  have cp : copied (initGapState k 31)=some (initCrossState k) := by
    rw [cross_tail,initCrossState,body]
    exact copied_block (by simp [crossSource]) (by simp [pre,firstInitPrefix_length,crossSource,fromEnd])
      (by simp [crossSource,fromEnd,blk,initGapBand,fixedStemRows_length]; omega)
      cap mapping
  constructor
  · rw [Raw.case,if_neg (by rw [cross_tail,List.length_append,initCrossBody,init_gap_body_length]; simp; omega),
      cp,if_neg (by simp),cross_tail,kind_concat (by rw [initCrossBody,init_gap_body_length]; omega)]
    simp [crossSource]
  · apply M_of_triv cp
    intro r hr hs
    rcases List.mem_append.mp hr with h|h
    · exact init_gap_body_stable k _ r h hs
    · rcases List.mem_append.mp h with h|h
      · obtain rfl := List.mem_singleton.mp h
        simp [suitable] at hs
      · rw [init_even_band _ _ _ (by rfl) r h] at hs
        contradiction

theorem init_cross_length (k : ℕ) : (initCrossState k).length=133+2*k := by
  simp only [initCrossState,initCrossEven,initCrossBody,List.length_append,
    List.length_singleton,init_gap_body_length,fixedStemRows_length]
  omega

theorem init_child_moves_forty (m : ℕ) :
    moves 40 (firstInitPrefix++initChildRows m)=some (initCrossState (2^m-1)) := by
  have H := init_child_moves_thirtynine m
  have W := init_gap_cross (2^m-1)
  refine moves_append_checked H (n:=1) ?_
  simp only [moves,W.1,if_true,W.2,Option.bind_some]

/-- This reduces the original rank problem to the literal positive split
endpoints, without assuming that any of them have ranks. -/
theorem init_rank_iff_crossed_children {α : Ordinal.{0}} :
    HasRankRaw Named.init α ↔ ∃ f : ℕ→Ordinal.{0},
      (∀ m, HasRankRaw (initCrossState (2^(m+1)-1)) (f m)) ∧ α=⨆ m, f m := by
  rw [init_rank_iff_stem_children]
  simp only [init_moves_iff (init_child_moves_forty (_+1))]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_gap_cross

#print axioms LogicUnity.Lanes.AstraA6.init_rank_iff_crossed_children
