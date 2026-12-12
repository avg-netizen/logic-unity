import LogicUnity.Lanes.AstraA6.InitThirdBand
import LogicUnity.Lanes.AstraA6.GapSingletonChart

/-! The finite singleton phase immediately after the third band
is inserted. Each inserted band has its own literal header. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification GapCopy

set_option maxRecDepth 100000
set_option maxHeartbeats 30000000

def thirdGapTerms : List (Row × ℕ) := [
  ([195, 196, 197, 198, 261, 262, 263, 264], 4),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 52++List.range' 133 62++[261, 262, 263, 264], 66),
  ([189, 190, 191, 192, 261, 262, 263, 264], 4),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 46++List.range' 133 56++[261, 262, 263, 264], 60),
  ([183, 184, 185, 186, 261, 262, 263, 264], 4),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 40++List.range' 133 50++[261, 262, 263, 264], 54),
  ([175, 176, 177, 178, 261, 262, 263, 264], 4),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 32++List.range' 133 42++[261, 262, 263, 264], 46),
  ([165, 166, 167, 168, 261, 262, 263, 264], 4),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 22++List.range' 133 32++[261, 262, 263, 264], 36),
  ([153, 154, 155, 156, 261, 262, 263, 264], 4),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 10++List.range' 133 20++[261, 262, 263, 264], 24),
  ([141, 142, 143, 144, 261, 262, 263, 264], 4),
  ([0, 1, 2, 3]++List.range' 5 8++List.range' 133 8++[261, 262, 263, 264], 12),
  ([136, 137, 138, 139, 261, 262, 263, 264], 4),
  ([0, 1, 2, 3, 5, 6, 7, 133, 134, 135, 261, 262, 263, 264], 7)]

def thirdGapTerm (i : ℕ) : Row × ℕ := thirdGapTerms.getD i ([],0)

def thirdGapAnchor : Row × ℕ := ([195,196,197,261,262,263],3)

def thirdGapRef : Pat := twoGapLow++twoGapMiddle++twoGapBody++[thirdGapAnchor]

def thirdGapBand (n : ℕ) : Pat := fixedStemRows [195,196,197,198,261,262] 4 263 n

def thirdGapBody (n : ℕ) : Pat :=
  twoGapFrame n (twoGapBody++[thirdGapAnchor]++thirdGapBand n)

def thirdGapMap (n : ℕ) : ℕ→ℕ := sh 71 n ∘ sh 135 n ∘ sh 263 n

def thirdGapState (n i : ℕ) : Pat := thirdGapBody n++[mapRow (thirdGapMap n) (thirdGapTerm i)]

theorem thirdGapRef_len : thirdGapRef.length=262 := by decide

private theorem high_anchor_shift (n : ℕ) :
    mapRow (sh 71 n) (mapRow (sh 135 n) thirdGapAnchor)=
      ([195+2*n,196+2*n,197+2*n,261+2*n,262+2*n,263+2*n],3) := by
  have S (x : ℕ) (hi : 135≤x) : sh 71 n (sh 135 n x)=x+2*n := by
    simp only [sh,if_neg (show ¬(x<135) by omega),if_neg (show ¬(x+n<71) by omega)]
    omega
  simp only [thirdGapAnchor,mapRow,List.map_cons,List.map_nil,S 195 (by decide),S 196 (by decide),S 197 (by decide),
    S 261 (by decide),S 262 (by decide),S 263 (by decide)]

private theorem band_shift_mid (n r : ℕ) :
    ((thirdGapBand r).map (mapRow (sh 135 n))).map (mapRow (sh 71 n))=
      fixedStemRows [195+2*n,196+2*n,197+2*n,198+2*n,261+2*n,262+2*n] 4 (263+2*n) r := by
  have S (x : ℕ) (hi : 135≤x) : sh 71 n (sh 135 n x)=x+2*n := by
    simp only [sh,if_neg (show ¬(x<135) by omega),if_neg (show ¬(x+n<71) by omega)]
    omega
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [thirdGapBand,fixedStemRows,List.map_append,List.map_cons,List.map_nil] at ih ⊢
    simp only [ih,mapRow,List.map_append,List.map_cons,List.map_nil,S _ (by decide : 135≤195),
      S 196 (by decide),S 197 (by decide),S 198 (by decide),S 261 (by decide),S 262 (by decide),
      S (263+r) (by omega),S (263+r+1) (by omega),show 263+r+2*n=263+2*n+r by omega,
      show 263+r+1+2*n=263+2*n+r+1 by omega]

private theorem initial_terminal_shift (n : ℕ) :
    mapRow (thirdGapMap n) (thirdGapTerm 0)=
      ([195+2*n,196+2*n,197+2*n,198+2*n,261+2*n,262+2*n,263+3*n,264+3*n],4) := by
  have E : thirdGapTerm 0=([195,196,197,198,261,262,263,264],4) := by decide
  have S (x : ℕ) (h1 : 135≤x) (h2 : x<263) : thirdGapMap n x=x+2*n := by
    simp only [thirdGapMap,Function.comp_apply,sh,if_pos h2,
      if_neg (show ¬(x<135) by omega),if_neg (show ¬(x+n<71) by omega)]
    omega
  have H (x : ℕ) (hi : 263≤x) : thirdGapMap n x=x+3*n := by
    simp only [thirdGapMap,Function.comp_apply,sh,if_neg (show ¬(x<263) by omega),
      if_neg (show ¬(x+n<135) by omega),if_neg (show ¬(x+n+n<71) by omega)]
    omega
  simp only [E,mapRow,List.map_cons,List.map_nil,S 195 (by decide) (by decide),
    S 196 (by decide) (by decide),S 197 (by decide) (by decide),S 198 (by decide) (by decide),
    S 261 (by decide) (by decide),S 262 (by decide) (by decide),H 263 (by decide),H 264 (by decide)]

theorem init_third_chart_start (n : ℕ) : initThirdState n=thirdGapState n 0 := by
  unfold initThirdState initThirdBody initThirdCopy thirdGapState thirdGapBody
  rw [show twoGapBody++[thirdGapAnchor]++thirdGapBand n=twoGapBody++([thirdGapAnchor]++thirdGapBand n)
      from List.append_assoc _ _ _,twoGapFrame_append,List.map_append,List.map_append,
    List.map_singleton,List.map_singleton,high_anchor_shift,band_shift_mid,initial_terminal_shift]
  simp only [fixedStemRows,List.append_assoc,thirdCopyHeader,thirdDest,
    List.cons_append,List.nil_append,show 263+2*n+n=263+3*n by omega,
    show 263+3*n+1=264+3*n by omega]


private def thirdGapCert (i : ℕ) : Prop :=
  let P := thirdGapRef++[]
  let t := thirdGapTerm i
  let s := thirdGapTerm (i+1)
  let a := fromEnd t.1 (t.2+2)
  let r := P.getD (a-1) ([],0)
  t.2+2≤t.1.length ∧ 0<a ∧ a≤P.length ∧ fromEnd t.1 (t.2+1)=a+1 ∧
  ap r.1 t.1 t.2=some s.1 ∧ s.2=r.2 ∧ Raw.kind (P++[t])=.M ∧
  (∀ z∈P++[s], suitable z.1=true → Local (P++[s]) z) ∧
  (∀ j∈([71,135,263] : List ℕ), j≤fromEnd t.1 2 ∧ a+1≠j ∧ (a<j → ∀ x∈r.1,x<j))

private instance (i : ℕ) : Decidable (thirdGapCert i) := by unfold thirdGapCert; infer_instance

private theorem third_gap_cert : ∀ i : Fin 15, thirdGapCert i.val := by decide

private theorem high_insert_local (n : ℕ) : LocallyStable (thirdGapRef++thirdGapBand n) :=
  locals_append_even
    (by decide : ∀ z∈thirdGapRef, suitable z.1=true → Local thirdGapRef z)
    (fun z hz=>init_even_band _ _ _ (by rfl) z hz)

private theorem middle_insert_local (n : ℕ) :
    LocallyStable ((twoGapLow++twoGapMiddle)++twoGapUpperBand n) :=
  locals_append_even
    (by decide : ∀ z∈twoGapLow++twoGapMiddle, suitable z.1=true → Local (twoGapLow++twoGapMiddle) z)
    (fun z hz=>init_even_band _ _ _ (by rfl) z hz)

private theorem lower_insert_local (n : ℕ) : LocallyStable (twoGapLow++twoGapLowerBand n) :=
  locals_append_even
    (by decide : ∀ z∈twoGapLow, suitable z.1=true → Local twoGapLow z)
    (fun z hz=>init_even_band _ _ _ (by rfl) z hz)

/-- Insert the same extra width at the three fixed cuts, keeping an
arbitrary additional reference chart above the highest cut. -/
def thirdGapFrame (n : ℕ) (X : Pat) : Pat :=
  twoGapFrame n (twoGapBody++[thirdGapAnchor]++thirdGapBand n++X.map (mapRow (sh 263 n)))

@[simp] theorem thirdGapFrame_nil (n : ℕ) : thirdGapFrame n []=thirdGapBody n := by
  simp only [thirdGapFrame,thirdGapBody,List.map_nil,List.append_nil]

theorem thirdGapFrame_rows (n : ℕ) (X : Pat) :
    thirdGapFrame n X=thirdGapBody n++X.map (mapRow (thirdGapMap n)) := by
  rw [thirdGapFrame,twoGapFrame_append,thirdGapBody]
  simp only [List.map_map,mapRow,thirdGapMap]
  congr 2
  funext r
  cases r
  simp only [Function.comp_apply,mapRow,List.map_map,Function.comp_assoc]

/-- Singletons supported by any upper chart are relocated without building
a new symbolic proof for each width. All three cuts are tested separately. -/
theorem init_three_frame_move (n : ℕ) {X : Pat} {t s : Row × ℕ}
    (Q0 : SingletonChart (thirdGapRef++X) t s)
    (safe : ∀ j∈([71,135,263] : List ℕ), Q0.Safe j) :
    Raw.case (thirdGapFrame n X++[mapRow (thirdGapMap n) t])=.M ∧
      M (thirdGapFrame n X++[mapRow (thirdGapMap n) t])=
        some (thirdGapFrame n X++[mapRow (thirdGapMap n) s]) := by
  have l3 : thirdGapRef.length+1=263 := by simp [thirdGapRef_len]
  have p3 : 2≤thirdGapRef.length := by simp [thirdGapRef_len]
  have S3 : Q0.Safe (thirdGapRef.length+1) := by rw [l3]; exact safe 263 (by decide)
  let Q3 := Q0.insert p3 S3 (high_insert_local n)
  let B2 := twoGapBody++[thirdGapAnchor]++thirdGapBand n++X.map (mapRow (sh 263 n))
  have E2 : frame thirdGapRef (thirdGapBand n) X=(twoGapLow++twoGapMiddle)++B2 := by
    unfold frame
    rw [l3]
    simp only [thirdGapBand,fixedStemRows_length,thirdGapRef,B2,List.append_assoc]
  let Q02 := Q3.rebase E2
  have Q2s (j : ℕ) (hj : j≤thirdGapRef.length+1) (mem : j∈([71,135,263] : List ℕ)) :
      Q02.Safe j := (Q3.rebase_safe E2 j).mpr
    (Q0.insert_safe_below p3 S3 (high_insert_local n) hj (safe j mem))
  have l2 : (twoGapLow++twoGapMiddle).length+1=135 := by rw [twoGapMid_length]
  have p2 : 2≤(twoGapLow++twoGapMiddle).length := by rw [twoGapMid_length]; decide
  have S2 : Q02.Safe ((twoGapLow++twoGapMiddle).length+1) := by
    rw [l2]; exact Q2s 135 (by rw [l3]; decide) (by decide)
  let Q2 := Q02.insert p2 S2 (middle_insert_local n)
  let B1 := twoGapMiddle++twoGapUpperBand n++B2.map (mapRow (sh 135 n))
  have E1 : frame (twoGapLow++twoGapMiddle) (twoGapUpperBand n) B2=twoGapLow++B1 := by
    simp only [frame,l2,twoGapUpperBand,fixedStemRows_length,B1,List.append_assoc]
  let Q01 := Q2.rebase E1
  have l1 : twoGapLow.length+1=71 := by simp [twoGapLow_length]
  have p1 : 2≤twoGapLow.length := by simp [twoGapLow_length]
  have S1 : Q01.Safe (twoGapLow.length+1) := by
    rw [l1]
    apply (Q2.rebase_safe E1 71).mpr
    exact Q02.insert_safe_below p2 S2 (middle_insert_local n) (by rw [l2]; decide)
      (Q2s 71 (by rw [l3]; decide) (by decide))
  let Q1 := Q01.insert p1 S1 (lower_insert_local n)
  have len1 : 2≤(frame twoGapLow (twoGapLowerBand n) B1).length := by
    simp only [frame_length,List.length_append]
    omega
  have W := Q1.raw_move len1
  have E : frame twoGapLow (twoGapLowerBand n) B1=thirdGapFrame n X := by
    simp only [thirdGapFrame,twoGapFrame,B1,B2]
  rw [E] at W
  have S (r : Row × ℕ) : mapRow (sh (twoGapLow.length+1) (twoGapLowerBand n).length)
       (mapRow (sh ((twoGapLow++twoGapMiddle).length+1) (twoGapUpperBand n).length)
         (mapRow (sh (thirdGapRef.length+1) (thirdGapBand n).length) r))=
       mapRow (thirdGapMap n) r := by
    simp only [thirdGapMap,l1,l2,l3,twoGapLowerBand,twoGapUpperBand,thirdGapBand,
      fixedStemRows_length,mapRow,List.map_map]
  simpa only [S] using W

theorem init_three_gap_step (n i : ℕ) (hi : i < 15) :
    Raw.case (thirdGapState n i)=.M ∧ M (thirdGapState n i)=some (thirdGapState n (i+1)) := by
  have C := third_gap_cert ⟨i,hi⟩
  unfold thirdGapCert at C
  dsimp only at C
  let t := thirdGapTerm i
  let s := thirdGapTerm (i+1)
  let a := fromEnd t.1 (t.2+2)
  obtain ⟨len,pos,up,adj,app,st,kind,loc,safe⟩ := C
  let Q0 : SingletonChart (thirdGapRef++[]) t s :=
    ⟨a,len,pos,up,rfl,adj,app,st,kind,loc⟩
  have QS (j : ℕ) (hj : j∈([71,135,263] : List ℕ)) : Q0.Safe j :=
    ⟨(safe j hj).1,(safe j hj).2.1,(safe j hj).2.2⟩
  have W := init_three_frame_move n Q0 QS
  simpa only [thirdGapState,thirdGapFrame_nil,t,s] using W

theorem init_three_gap_moves (n i r : ℕ) (b : i+r≤15) :
    moves r (thirdGapState n i)=some (thirdGapState n (i+r)) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    have step := init_three_gap_step n i (by omega)
    have next := ih (i+1) (by omega)
    have eq : i+1+r=i+(r+1) := by omega
    simp only [moves,step.1,if_true,step.2,Option.bind_some,next,eq]

theorem init_positive_child_moves_ninetysix (m : ℕ) :
    moves 96 (firstInitPrefix++initChildRows (m+1))=some (thirdGapState (2^(m+1)-2) 15) := by
  have first := init_positive_child_moves_eightyone m
  rw [init_third_chart_start] at first
  exact moves_append_checked first (init_three_gap_moves _ 0 15 (by decide))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_ninetysix
