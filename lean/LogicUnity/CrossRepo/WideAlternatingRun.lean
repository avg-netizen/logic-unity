import LogicUnity.CrossRepo.WideNormalizationTrace

/-! Closure prerequisites for composing the two alternating windows.
The retained preRows, the older predecessor, and the copy itself
are tracked separately. -/

namespace LogicUnity.CrossRepo.WideAlternatingRun

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionRibbon WideAlternatingSeam
open LogicUnity.CrossRepo.WideNormalizationTrace WideCompletionSecond

theorem low_snoc (w : List ℕ) (p : ℕ) : low (w++[p])=p := by simp [low]

theorem first_predecessor (P D : Pat) (w : List ℕ) (p c : ℕ)
    (pre : P.length+1=c) :
    completionPredecessor (P++ribbon w p c++D) c=p := by
  unfold completionPredecessor
  rw [List.append_assoc P,List.getD_append_right _ _ _ _ (by omega : P.length≤c-1),
    show c-1-P.length=0 by omega]
  simp [ribbon,evenRows,List.range_succ_eq_map,evenRow,head,fromEnd,List.range']

theorem stable_ribbon (P : Pat) (w : List ℕ) (p c : ℕ)
    (st : Stable P) (pre : P.length+1=c)
    (pbound : p<c) (pred : completionPredecessor P p=low w) :
    Stable (P++ribbon w p c) := by
  intro t r hr fit
  rcases List.mem_append.mp hr with old|new
  · simpa only [List.append_assoc] using st (ribbon w p c++t) r old fit
  simp only [ribbon,List.mem_append,List.mem_singleton] at new
  rcases new with even|rfl
  · rw [evenRows_unsuitable _ _ _ _ even] at fit
    cases fit
  change ((chainXs (P++ribbon w p c++t) ((oddRow w p c).1.getD ((oddRow w p c).2-1) 0)
    ((oddRow w p c).1.getD (oddRow w p c).2 0)
    ((oddRow w p c).1.getD (oddRow w p c).2 0)).drop 1 |>.dropLast)=[]
  rw [getD_odd_hi,getD_odd_lo]
  by_cases h : low w<p
  · have q : completionPredecessor (P++ribbon w p c++t) p=low w := by
      rw [List.append_assoc P,predecessor_append _ _ (by omega)]
      exact pred
    have c1 : chainXs (P++ribbon w p c++t) (low w) p p=[p,low w] := by
      conv_lhs => arg 3; rw [show p=p-1+1 by omega]
      rw [chainXs_follow_gap _ h q,chainXs_stop _ (by omega)]
    rw [c1]
    rfl
  · rw [chainXs_stop _ h]
    rfl

theorem readingY_stable {P : Pat} {w : List ℕ} {p b c k : ℕ}
    (st : Stable P) (pre : P.length+1=c) (pb : p<c)
    (pred : completionPredecessor P p=low w) :
    Stable (P++readY w p b c k) := by
  unfold readY
  rw [←List.append_assoc]
  exact stable_even_suffix (stable_ribbon P w p c st pre pb pred)
    (tape_unsuitable p b c (c+w.length+2) k)

theorem readingZ_stable {P : Pat} {w : List ℕ} {p b k : ℕ}
    (st : Stable P) (pre : P.length+1=b) (pos : 0<p) (pb : p<b)
    (pred : completionPredecessor P p=low w) :
    Stable (cutZ P w p b k) := by
  let A := P++[X (low w) p b]
  have stA : Stable A := stable_even_suffix st (by simp [X,suitable])
  have pr : completionPredecessor A p=low w := by
    rw [predecessor_append _ _ (by omega)]; exact pred
  have len : A.length+1=b+1 := by simp [A]; omega
  have rib := stable_ribbon A w p (b+1) stA len (by omega) pr
  have tab := stable_even_suffix rib (tape_unsuitable p b (b+1) (b+1+w.length+2) k)
  simpa only [cutZ,readZ,A,List.append_assoc] using
    stable_even_suffix tab (lastPair_unsuitable p b (b+1) (b+1+w.length+2+3*k))

theorem leading_X_pred (P D : Pat) (p q b : ℕ) (pre : P.length+1=b) :
    completionPredecessor (P++[X q p b]++D) b=p := by
  unfold completionPredecessor
  rw [List.append_assoc P,List.getD_append_right _ _ _ _ (by omega : P.length≤b-1),
    show b-1-P.length=0 by omega]
  rfl

structure Site (k : ℕ) where
  preRows : Pat
  spine : List ℕ
  parent : ℕ
  seam : ℕ
  start : ℕ
  start_at : preRows.length+1=start
  parent_large : 2<parent
  parent_before : parent<seam
  seam_before : seam<start
  older : ∀ a∈spine,a<parent
  small : low spine<parent
  stable : Stable preRows
  pred : completionPredecessor preRows parent=low spine

def Site.cut {k : ℕ} (C : Site k) : Pat :=
  cutY C.preRows C.spine C.parent C.seam C.start k

def Site.pattern {k : ℕ} (C : Site k) : Pat :=
  C.cut++[Y C.parent C.seam C.start (atY C.spine C.start k)]

theorem Site.early_step {k : ℕ} (C : Site k) :
    let L := atY C.spine C.start k
    M C.pattern =
      some (C.cut++ribbon (C.spine++[C.parent]) C.start L++
        tape C.start (L-1) L (L+C.spine.length+3) k) := by
  apply even_window_M _ _ _ _ _ _ C.start_at C.parent_large C.parent_before C.seam_before C.older
  · exact stable_even_suffix
      (readingY_stable C.stable C.start_at (by have := C.parent_before; have := C.seam_before; omega) C.pred)
      (by simp [X,suitable])
  · exact C.small
  · unfold cutY
    rw [List.append_assoc C.preRows,predecessor_append _ _ (by
      have := C.start_at
      have := C.parent_before
      have := C.seam_before
      omega)]
    exact C.pred
  · unfold cutY readY
    rw [←List.append_assoc C.preRows, List.append_assoc (C.preRows++ribbon C.spine C.parent C.start)]
    exact first_predecessor _ _ _ _ _ C.start_at

theorem Site.is_M {k : ℕ} (C : Site k) : case C.pattern=.M := by
  have len := cutY_length C.preRows C.spine C.parent C.seam C.start k C.start_at
  have big := C.parent_large
  have pa := C.parent_before
  have sa := C.seam_before
  have notNone : copied C.pattern≠none := by
    intro bad
    have h := C.early_step
    rw [M,bad] at h
    cases h
  exact Y_case
    (by simp only [List.length_append,List.length_singleton,Site.cut,len]; dsimp [atY]; omega)
    notNone (by omega)

def Site.endY {k : ℕ} (C : Site k) : ℕ := atY C.spine C.start k
def Site.middleRows {k : ℕ} (C : Site k) : Pat :=
  C.preRows++readY C.spine C.parent C.seam C.start k
def Site.middleSpine {k : ℕ} (C : Site k) : List ℕ := C.spine++[C.parent]
def Site.middleSeam {k : ℕ} (C : Site k) : ℕ := C.endY-1

def Site.middleCut {k : ℕ} (C : Site (k+1)) : Pat :=
  cutZ C.middleRows C.middleSpine C.start C.middleSeam k

def Site.endZ {k : ℕ} (C : Site (k+1)) : ℕ := atZ C.middleSpine C.middleSeam k

def Site.middlePattern {k : ℕ} (C : Site (k+1)) : Pat :=
  C.middleCut++[Z C.start C.middleSeam C.endZ]

theorem Site.middle_length {k : ℕ} (C : Site k) : C.middleRows.length+1=C.middleSeam := by
  simp [Site.middleRows,Site.middleSeam,Site.endY,atY,readY,ribbon_length,tape_length]
  have := C.start_at
  omega

theorem Site.parent_large' {k : ℕ} (C : Site k) : 2<C.start := by
  have := C.parent_large; have := C.parent_before; have := C.seam_before; omega

theorem Site.parent_before' {k : ℕ} (C : Site k) : C.start<C.middleSeam := by
  simp [Site.middleSeam,Site.endY,atY]
  omega

theorem Site.middle_older {k : ℕ} (C : Site k) :
    ∀ a∈C.middleSpine,a<C.start := by
  intro a h
  have := C.parent_before
  have := C.seam_before
  rcases List.mem_append.mp h with old|new
  · have := C.older a old
    omega
  · rw [List.mem_singleton.mp new]
    omega

theorem Site.middle_small {k : ℕ} (C : Site k) : low C.middleSpine<C.start := by
  rw [Site.middleSpine,low_snoc]
  have := C.parent_before; have := C.seam_before; omega

theorem Site.middle_stable {k : ℕ} (C : Site k) : Stable C.middleRows :=
  readingY_stable C.stable C.start_at (by
    have := C.parent_before; have := C.seam_before; omega) C.pred

theorem Site.middle_pred {k : ℕ} (C : Site k) :
    completionPredecessor C.middleRows C.start=low C.middleSpine := by
  rw [Site.middleSpine,low_snoc,Site.middleRows,readY,←List.append_assoc C.preRows]
  exact first_predecessor _ _ _ _ _ C.start_at

theorem Site.middleCut_stable {k : ℕ} (C : Site (k+1)) : Stable C.middleCut :=
  readingZ_stable C.middle_stable C.middle_length (by have := C.parent_large'; omega)
    C.parent_before' C.middle_pred

theorem Site.middleCut_pred_parent {k : ℕ} (C : Site (k+1)) :
    completionPredecessor C.middleCut C.start=low C.middleSpine := by
  rw [Site.middleCut,cutZ,predecessor_append _ _ (by
    have := C.middle_length; have := C.parent_before'; have := C.parent_large'; omega)]
  exact C.middle_pred

theorem Site.middleCut_pred_seam {k : ℕ} (C : Site (k+1)) :
    completionPredecessor C.middleCut C.middleSeam=C.start := by
  unfold Site.middleCut cutZ readZ
  let d := C.middleSeam+1+C.middleSpine.length+2
  let R := ribbon C.middleSpine C.start (C.middleSeam+1)++
    tape C.start C.middleSeam (C.middleSeam+1) d k++
    lastPair C.start C.middleSeam (C.middleSeam+1) (d+3*k)
  simpa only [List.append_assoc,R] using leading_X_pred C.middleRows R C.start
    (low C.middleSpine) C.middleSeam C.middle_length

theorem Site.middleCut_length {k : ℕ} (C : Site (k+1)) :
    C.middleCut.length+1=C.endZ :=
  cutZ_length _ _ _ _ _ C.middle_length

theorem Site.reaches_middle {k : ℕ} (C : Site (k+1)) :
    M C.pattern=some C.middlePattern := by
  have result := C.early_step
  rw [result]
  congr 1
  unfold Site.middlePattern Site.middleCut Site.endZ Site.cut cutZ cutY readZ
  change C.middleRows ++ [X C.parent C.start (C.endY-1)] ++
    ribbon C.middleSpine C.start C.endY ++
      tape C.start (C.endY-1) C.endY (C.endY+C.spine.length+3) (k+1)=_
  have E : C.endY-1+1=C.endY := by simp [Site.endY,atY]
  simp only [Site.middleSeam,E,Site.middleSpine,List.length_append,List.length_singleton,low_snoc]
  rw [show C.endY+(C.spine.length+1)+2=C.endY+C.spine.length+3 by omega,
      tape,WideAlternatingSeam.word,lastPair]
  have nt : C.endY+C.spine.length+3+3*k+2 =
      atZ (C.spine++[C.parent]) (C.endY-1) k := by
    simp [atZ]; omega
  rw [←nt]
  simp only [List.append_assoc]
  rfl

theorem Site.mid_is_M {k : ℕ} (C : Site (k+1)) : case C.middlePattern=.M := by
  have eq := odd_window_copy C.middleRows C.middleSpine C.start C.middleSeam k
    C.middle_length C.parent_large' C.parent_before' C.middle_older C.middle_small
  exact Z_case
    (by simp [Site.middleCut_length,Site.endZ,atZ])
    (by change copied C.middlePattern≠none; unfold Site.middlePattern Site.middleCut Site.endZ;
        rw [eq]; exact Option.some_ne_none _)

def Site.next {k : ℕ} (C : Site (k+1)) : Site k where
  preRows := C.middleCut++[X (low C.middleSpine) C.middleSeam C.endZ]
  spine := C.middleSpine++[C.start]
  parent := C.middleSeam
  seam := C.endZ
  start := C.endZ+1
  start_at := by simp [Site.middleCut_length]
  parent_large := by have := C.parent_before'; have := C.parent_large'; omega
  parent_before := by simp [Site.endZ,atZ]; omega
  seam_before := by omega
  older := by
    intro a ha
    have pp := C.parent_before'
    rcases List.mem_append.mp ha with h|h
    · have := C.middle_older _ h
      omega
    · rw [List.mem_singleton.mp h]
      exact pp
  small := by simpa [low_snoc] using C.parent_before'
  stable := stable_even_suffix C.middleCut_stable (by simp [X,suitable])
  pred := by
    rw [low_snoc,predecessor_append _ _ (by
      have := C.middleCut_length
      have B := C.parent_before'
      dsimp [Site.endZ,atZ] at *
      omega)]
    exact C.middleCut_pred_seam

theorem Site.reaches_next {k : ℕ} (C : Site (k+1)) :
    M C.middlePattern=some C.next.pattern := by
  have h := odd_window_M C.middleRows C.middleSpine C.start C.middleSeam k C.middle_length
    C.parent_large' C.parent_before' C.middle_older C.middle_small C.middleCut_stable
    C.middleCut_pred_parent C.middleCut_pred_seam
  change M (cutZ C.middleRows C.middleSpine C.start C.middleSeam k ++
    [Z C.start C.middleSeam (atZ C.middleSpine C.middleSeam k)]) = _
  rw [h]
  congr 1
  unfold Site.pattern Site.cut cutY readY Site.next lastPair
  simp only [List.length_append,List.length_singleton,atY]
  simp only [Site.endZ,Site.middleCut]
  rw [show atZ C.middleSpine C.middleSeam k+1+(C.middleSpine.length+1)+2 =
      atZ C.middleSpine C.middleSeam k+1+C.middleSpine.length+3 by omega]
  simp only [List.append_assoc]
  rfl

def Site.final : (k : ℕ) → Site k → Pat
  | 0, C => C.cut++ribbon (C.spine++[C.parent]) C.start C.endY
  | k+1, C => Site.final k C.next

theorem Site.run : ∀ (k : ℕ) (C : Site k), Replay (2*k+1) C.pattern (C.final k)
  | 0, C => by
    apply Replay.transient C.is_M
    · simpa only [Site.final,tape,List.append_nil] using C.early_step
    · exact .done _
  | k+1, C => by
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega]
    exact .transient C.is_M C.reaches_middle (.transient C.mid_is_M C.reaches_next (Site.run k C.next))

theorem Site.pattern_length {k : ℕ} (C : Site k) :
    C.pattern.length=C.endY := by
  simpa only [Site.pattern,Site.cut,Site.endY,List.length_append,List.length_singleton] using
    cutY_length C.preRows C.spine C.parent C.seam C.start k C.start_at

theorem Site.next_length {k : ℕ} (C : Site (k+1)) :
    C.next.pattern.length=C.pattern.length+2*C.spine.length+6*k+11 := by
  rw [C.next.pattern_length,C.pattern_length]
  simp only [Site.endY,atY,Site.next,Site.endZ,Site.middleSpine,Site.middleSeam,atZ,
    List.length_append,List.length_singleton]
  omega

theorem Site.next_spine {k : ℕ} (C : Site (k+1)) :
    C.next.spine.length=C.spine.length+2 := by
  simp [Site.next,Site.middleSpine]

theorem Site.final_length : ∀ (k : ℕ) (C : Site k),
    (C.final k).length=C.pattern.length+(2*k+1)*C.spine.length+5*k*k+8*k+2
  | 0,C => by
    have L := C.pattern_length
    simp [Site.final,Site.pattern,ribbon_length,Nat.add_assoc]
    omega
  | k+1,C => by
    rw [Site.final,Site.final_length k C.next,C.next_length,C.next_spine]
    ring

theorem Site.rank_iff {k : ℕ} (C : Site k) {α : Ordinal.{0}} :
    HasRankRaw C.pattern α ↔ HasRankRaw (C.final k) α :=
  (Site.run k C).rank_iff

private theorem after_shift {j : ℕ} (hj : 7≤j) {x : ℕ} (hx : 5≤x) :
    liftAfter j x=j+x-1 := by
  simp only [liftAfter,Function.comp_apply,liftFirst,bump]
  split_ifs <;> omega

private theorem lower_after {j : ℕ} (hj : 7≤j) :
    liftAfter j 0=0 ∧ liftAfter j 1=1 ∧ liftAfter j 2=3 ∧
    liftAfter j 3=j ∧ liftAfter j 4=j+2 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals (simp only [liftAfter,Function.comp_apply,liftFirst,bump]; split_ifs <;> omega)

theorem repeat_to_tape {j : ℕ} (hj : 7≤j) (k : ℕ) :
    (repeatWord k).map (mapRow (liftAfter j))=tape 3 j (j+2) (j+4) k := by
  obtain ⟨a,b,c,d,e⟩ := lower_after hj
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [repeatWord_succ,body,List.map_append,List.map_append,ih,tape]
    have h₀ := after_shift hj (x:=5+3*k) (by omega)
    have h₁ := after_shift hj (x:=6+3*k) (by omega)
    have h₂ := after_shift hj (x:=7+3*k) (by omega)
    have h₃ := after_shift hj (x:=7+3*k+1) (by omega)
    rw [show nodeRow 4 (5+3*k)=([0,1,2,4,5+3*k,6+3*k],3) by
      simp [nodeRow]; omega]
    simp only [List.map_cons,List.map_nil,mapRow,wideRequest,WideAlternatingSeam.word,
      X,Y,Z,a,b,c,d,e,h₀,h₁,h₂,h₃]
    rw [show j+(5+3*k)-1=j+4+3*k by omega,
      show j+(6+3*k)-1=j+4+3*k+1 by omega,
      show j+(7+3*k)-1=j+4+3*k+2 by omega,
      show j+(7+3*k+1)-1=j+4+3*k+2+1 by omega,
      show j+4+3*k+1-1=j+4+3*k by omega]
    simp only [List.append_assoc]
    rfl

def firstSite (k : ℕ) : Site k where
  preRows := oldPrefix k
  spine := []
  parent := 3
  seam := 7+3*k
  start := 9+3*k
  start_at := by simp [oldPrefix,header,root3,base,body,repeatWord_length,promoted]; omega
  parent_large := by decide
  parent_before := by omega
  seam_before := by omega
  older := by simp
  small := by decide
  stable := oldPrefix_stable k
  pred := by
    unfold oldPrefix
    have E : root3<+:header++body k++promoted (7+3*k) :=
      ((List.prefix_append root3 [nodeRow 0 4]).trans (List.prefix_append ..)).trans
        (List.prefix_append ..)
    obtain ⟨T,hT⟩ := E
    rw [←hT,predecessor_append _ _ (by decide : 3-1<root3.length)]
    rfl

theorem firstSite_pattern (k : ℕ) : (firstSite k).pattern=phaseOne k := by
  rw [phaseOne_split]
  let j := 7+3*k
  have jmin : 7≤j := by omega
  have cEq : 9+3*k=j+2 := by dsimp [j]; omega
  have L_eq : atY [] (j+2) k=2*j-2 := by simp [atY,j]; omega
  have mid : mapRow (liftAfter j) (nodeRow 4 (5+3*k))=X 3 (j+2) (j+4+3*k) := by
    obtain ⟨a,b,c,_,e⟩ := lower_after jmin
    have d := after_shift jmin (x:=5+3*k) (by omega)
    have f := after_shift jmin (x:=5+3*k+1) (by omega)
    simp [mapRow,nodeRow,X,a,b,c,e,d,f]
    constructor <;> omega
  simp only [Site.pattern,Site.cut,firstSite,L_eq,cutY,readY,cut,readBlock,middle,cEq,
    show (7+3*k)=j by rfl,List.length_nil,Nat.add_zero,repeat_to_tape jmin,mid]
  have R_eq : ribbon [] 3 (j+2)=promoted (j+2) := rfl
  rw [R_eq]
  have yEq : Y 3 j (j+2) (2*j-2)=secondRequest j := by
    simp [Y,secondRequest]
    constructor <;> omega
  rw [yEq]

theorem candidate_early_run (k : ℕ) :
    Replay (2*k+2) (header++repeatWord (k+1)) ((firstSite k).final k) := by
  have run := Site.run k (firstSite k)
  rw [firstSite_pattern] at run
  exact .transient (first_branch_case k) (candidate_first_step k) run

theorem candidate_early_length (k : ℕ) :
    ((firstSite k).final k).length=5*(k+1)*(k+1)+4*(k+1)+5 := by
  rw [Site.final_length,firstSite_pattern,phaseOne_length]
  simp [firstSite]
  ring

end LogicUnity.CrossRepo.WideAlternatingRun

#print axioms LogicUnity.CrossRepo.WideAlternatingRun.candidate_early_run
#print axioms LogicUnity.CrossRepo.WideAlternatingRun.candidate_early_length

#print axioms LogicUnity.CrossRepo.WideAlternatingRun.Site.run
