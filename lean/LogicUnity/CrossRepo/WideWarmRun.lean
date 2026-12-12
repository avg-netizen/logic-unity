import LogicUnity.CrossRepo.WideHeadOdd

/-! Finite alternating replay at a translated head. The state tracks
actual predecessor witnesses and prefix stability through both copies. -/
namespace LogicUnity.CrossRepo.WideWarmRun
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideCompletionWord WideCompletionRibbon WideAlternatingSeam
open LogicUnity.CrossRepo.WideHeadCompletion WideHeadEven WideHeadOdd
open LogicUnity.CrossRepo.WideWarmRibbon WideNormalizationTrace

theorem low_snoc (w : List ℕ) (p : ℕ) : (w++[p]).getLastD 0=p := by simp

theorem readingY_stable {P : Pat} {w : List ℕ} {u v p b c k : ℕ}
    (ne : w≠[]) (st : Stable P) (pre : P.length+1=c) (pb : p<c)
    (pred : completionPredecessor P p=w.getLastD 0) :
    Stable (P++WideHeadEven.readY u v w p b c k) := by
  unfold WideHeadEven.readY
  rw [←List.append_assoc]
  exact stable_even_suffix (stable_head_ribbon P _ w p c rfl ne st pre pb pred)
    (tape_head_unsuitable u v p b c (c+w.length+2) k)

theorem readingZ_stable {P : Pat} {w : List ℕ} {u v p b k : ℕ}
    (ne : w≠[]) (st : Stable P) (pre : P.length+1=b) (pos : 0<p) (pb : p<b)
    (pred : completionPredecessor P p=w.getLastD 0) :
    Stable (WideHeadOdd.cutZ P u v w p b k) := by
  let A := P++[X_head u v (w.getLastD 0) p b]
  have stA : Stable A := stable_even_suffix st (by simp [X_head,suitable])
  have pr : completionPredecessor A p=w.getLastD 0 := by
    rw [predecessor_append _ _ (by omega)]
    exact pred
  have len : A.length+1=b+1 := by simp [A]; omega
  have rib := stable_head_ribbon A [u,v,v+1] w p (b+1) rfl ne stA len (by omega) pr
  have tab := stable_even_suffix rib (tape_head_unsuitable u v p b (b+1) (b+1+w.length+2) k)
  simpa only [WideHeadOdd.cutZ,WideHeadOdd.readZ,A,List.append_assoc] using
    stable_even_suffix tab (pair_unsuitable u v p b (b+1) (b+1+w.length+2+3*k))

theorem leading_X_pred (P D : Pat) (u v p q b : ℕ) (pre : P.length+1=b) :
    completionPredecessor (P++[X_head u v q p b]++D) b=p := by
  unfold completionPredecessor
  rw [List.append_assoc P,List.getD_append_right _ _ _ _ (by omega : P.length≤b-1),
    show b-1-P.length=0 by omega]
  rfl

structure HeadSite (k : ℕ) where
  u : ℕ
  v : ℕ
  head_increases : u<v
  preRows : Pat
  spine : List ℕ
  parent : ℕ
  seam : ℕ
  start : ℕ
  start_at : preRows.length+1=start
  parent_large : v+1<parent
  parent_before : parent<seam
  seam_before : seam<start
  older : ∀ a∈spine,a<parent
  nonempty : spine≠[]
  small : spine.getLastD 0<parent
  stable : Stable preRows
  pred : completionPredecessor preRows parent=spine.getLastD 0

def HeadSite.cut {k : ℕ} (C : HeadSite k) : Pat :=
  WideHeadEven.cutY C.preRows C.u C.v C.spine C.parent C.seam C.start k

def HeadSite.pattern {k : ℕ} (C : HeadSite k) : Pat :=
  C.cut++[Y C.parent C.seam C.start (WideHeadEven.endY C.spine C.start k)]

theorem HeadSite.early_step {k : ℕ} (C : HeadSite k) :
    let L := WideHeadEven.endY C.spine C.start k
    M C.pattern =
      some (C.cut++ribbonHead [C.u,C.v,C.v+1] (C.spine++[C.parent]) C.start L++
        tape_head C.u C.v C.start (L-1) L (L+C.spine.length+3) k) := by
  apply raw_head_Y _ _ _ _ _ _ _ _ C.start_at C.head_increases C.parent_large C.parent_before
    C.seam_before C.older C.nonempty
  · exact stable_even_suffix
      (readingY_stable C.nonempty C.stable C.start_at (by have := C.parent_before; have := C.seam_before; omega) C.pred)
      (by simp [X_head,suitable])
  · exact C.small
  · unfold WideHeadEven.cutY
    rw [List.append_assoc C.preRows,predecessor_append _ _ (by
      have := C.start_at
      have := C.parent_before
      have := C.seam_before
      omega)]
    exact C.pred
  · unfold WideHeadEven.cutY WideHeadEven.readY
    rw [←List.append_assoc C.preRows, List.append_assoc (C.preRows++ribbonHead [C.u,C.v,C.v+1] C.spine C.parent C.start)]
    exact first_head_predecessor _ _ _ _ _ _ C.start_at

theorem HeadSite.is_M {k : ℕ} (C : HeadSite k) : case C.pattern=.M := by
  have len := WideHeadEven.cut_length C.preRows C.u C.v C.spine C.parent C.seam C.start k C.start_at
  have big := C.parent_large
  have pa := C.parent_before
  have sa := C.seam_before
  have notNone : copied C.pattern≠none := by
    intro bad
    have h := C.early_step
    rw [M,bad] at h
    cases h
  exact Y_case
    (by simp only [List.length_append,List.length_singleton,HeadSite.cut,len]; dsimp [WideHeadEven.endY]; omega)
    notNone (by omega)

def HeadSite.endY {k : ℕ} (C : HeadSite k) : ℕ := WideHeadEven.endY C.spine C.start k
def HeadSite.middleRows {k : ℕ} (C : HeadSite k) : Pat :=
  C.preRows++WideHeadEven.readY C.u C.v C.spine C.parent C.seam C.start k
def HeadSite.middleSpine {k : ℕ} (C : HeadSite k) : List ℕ := C.spine++[C.parent]
def HeadSite.middleSeam {k : ℕ} (C : HeadSite k) : ℕ := C.endY-1

def HeadSite.middleCut {k : ℕ} (C : HeadSite (k+1)) : Pat :=
  WideHeadOdd.cutZ C.middleRows C.u C.v C.middleSpine C.start C.middleSeam k

def HeadSite.endZ {k : ℕ} (C : HeadSite (k+1)) : ℕ := atZ C.middleSpine C.middleSeam k

def HeadSite.middlePattern {k : ℕ} (C : HeadSite (k+1)) : Pat :=
  C.middleCut++[Z C.start C.middleSeam C.endZ]

theorem HeadSite.middle_length {k : ℕ} (C : HeadSite k) : C.middleRows.length+1=C.middleSeam := by
  simp [HeadSite.middleRows,HeadSite.middleSeam,HeadSite.endY,WideHeadEven.endY,WideHeadEven.readY,ribbonHead_length,tape_head_length]
  have := C.start_at
  omega

theorem HeadSite.parent_large' {k : ℕ} (C : HeadSite k) : C.v+1<C.start := by
  have := C.parent_large; have := C.parent_before; have := C.seam_before; omega

theorem HeadSite.parent_before' {k : ℕ} (C : HeadSite k) : C.start<C.middleSeam := by
  simp [HeadSite.middleSeam,HeadSite.endY,WideHeadEven.endY]
  omega

theorem HeadSite.middle_older {k : ℕ} (C : HeadSite k) :
    ∀ a∈C.middleSpine,a<C.start := by
  intro a h
  have := C.parent_before
  have := C.seam_before
  rcases List.mem_append.mp h with old|new
  · have := C.older a old
    omega
  · rw [List.mem_singleton.mp new]
    omega

theorem HeadSite.middle_small {k : ℕ} (C : HeadSite k) : C.middleSpine.getLastD 0<C.start := by
  rw [HeadSite.middleSpine,low_snoc]
  have := C.parent_before; have := C.seam_before; omega

theorem HeadSite.middle_stable {k : ℕ} (C : HeadSite k) : Stable C.middleRows :=
  readingY_stable C.nonempty C.stable C.start_at (by
    have := C.parent_before; have := C.seam_before; omega) C.pred

theorem HeadSite.middle_pred {k : ℕ} (C : HeadSite k) :
    completionPredecessor C.middleRows C.start=C.middleSpine.getLastD 0 := by
  rw [HeadSite.middleSpine,low_snoc,HeadSite.middleRows,WideHeadEven.readY,←List.append_assoc C.preRows]
  exact first_head_predecessor _ _ _ _ _ _ C.start_at

theorem HeadSite.middleCut_stable {k : ℕ} (C : HeadSite (k+1)) : Stable C.middleCut :=
  readingZ_stable (by simp [HeadSite.middleSpine]) C.middle_stable C.middle_length
    (by have := C.parent_large'; omega) C.parent_before' C.middle_pred

theorem HeadSite.middleCut_pred_parent {k : ℕ} (C : HeadSite (k+1)) :
    completionPredecessor C.middleCut C.start=C.middleSpine.getLastD 0 := by
  rw [HeadSite.middleCut,WideHeadOdd.cutZ,predecessor_append _ _ (by
    have := C.middle_length; have := C.parent_before'; have := C.parent_large'; omega)]
  exact C.middle_pred

theorem HeadSite.middleCut_pred_seam {k : ℕ} (C : HeadSite (k+1)) :
    completionPredecessor C.middleCut C.middleSeam=C.start := by
  unfold HeadSite.middleCut WideHeadOdd.cutZ WideHeadOdd.readZ
  let d := C.middleSeam+1+C.middleSpine.length+2
  let R := ribbonHead [C.u,C.v,C.v+1] C.middleSpine C.start (C.middleSeam+1)++
    tape_head C.u C.v C.start C.middleSeam (C.middleSeam+1) d k++
    pair_head C.u C.v C.start C.middleSeam (C.middleSeam+1) (d+3*k)
  simpa only [List.append_assoc,R] using leading_X_pred C.middleRows R C.u C.v C.start
    (C.middleSpine.getLastD 0) C.middleSeam C.middle_length

theorem HeadSite.middleCut_length {k : ℕ} (C : HeadSite (k+1)) :
    C.middleCut.length+1=C.endZ :=
  WideHeadOdd.cut_length _ _ _ _ _ _ _ C.middle_length

theorem HeadSite.reaches_middle {k : ℕ} (C : HeadSite (k+1)) :
    M C.pattern=some C.middlePattern := by
  have result := C.early_step
  rw [result]
  congr 1
  unfold HeadSite.middlePattern HeadSite.middleCut HeadSite.endZ HeadSite.cut WideHeadOdd.cutZ WideHeadEven.cutY WideHeadOdd.readZ
  change C.middleRows ++ [X_head C.u C.v C.parent C.start (C.endY-1)] ++
    ribbonHead [C.u,C.v,C.v+1] C.middleSpine C.start C.endY ++
      tape_head C.u C.v C.start (C.endY-1) C.endY (C.endY+C.spine.length+3) (k+1)=_
  have E : C.endY-1+1=C.endY := by simp [HeadSite.endY,WideHeadEven.endY]
  simp only [HeadSite.middleSeam,E,HeadSite.middleSpine,List.length_append,List.length_singleton,low_snoc]
  rw [show C.endY+(C.spine.length+1)+2=C.endY+C.spine.length+3 by omega,
      tape_head,word_head,pair_head]
  have nt : C.endY+C.spine.length+3+3*k+2 =
      atZ (C.spine++[C.parent]) (C.endY-1) k := by
    simp [atZ]; omega
  rw [←nt]
  simp only [List.append_assoc]
  rfl

theorem HeadSite.mid_is_M {k : ℕ} (C : HeadSite (k+1)) : case C.middlePattern=.M := by
  have eq := copy_head_Z C.middleRows C.u C.v C.middleSpine C.start C.middleSeam k
    C.middle_length C.head_increases C.parent_large' C.parent_before' C.middle_older C.middle_small
  exact Z_case
    (by simp [HeadSite.middleCut_length,HeadSite.endZ,atZ])
    (by change copied C.middlePattern≠none; unfold HeadSite.middlePattern HeadSite.middleCut HeadSite.endZ;
        rw [eq]; exact Option.some_ne_none _)

def HeadSite.next {k : ℕ} (C : HeadSite (k+1)) : HeadSite k where
  u := C.u
  v := C.v
  head_increases := C.head_increases
  preRows := C.middleCut++[X_head C.u C.v (C.middleSpine.getLastD 0) C.middleSeam C.endZ]
  spine := C.middleSpine++[C.start]
  parent := C.middleSeam
  seam := C.endZ
  start := C.endZ+1
  start_at := by simp [HeadSite.middleCut_length]
  parent_large := by have := C.parent_before'; have := C.parent_large'; omega
  parent_before := by simp [HeadSite.endZ,atZ]; omega
  seam_before := by omega
  older := by
    intro a ha
    have pp := C.parent_before'
    rcases List.mem_append.mp ha with h|h
    · have := C.middle_older _ h
      omega
    · rw [List.mem_singleton.mp h]
      exact pp
  nonempty := by simp
  small := by simpa [low_snoc] using C.parent_before'
  stable := stable_even_suffix C.middleCut_stable (by simp [X_head,suitable])
  pred := by
    rw [low_snoc,predecessor_append _ _ (by
      have := C.middleCut_length
      have B := C.parent_before'
      dsimp [HeadSite.endZ,atZ] at *
      omega)]
    exact C.middleCut_pred_seam

theorem HeadSite.reaches_next {k : ℕ} (C : HeadSite (k+1)) :
    M C.middlePattern=some C.next.pattern := by
  have h := raw_head_Z C.middleRows C.u C.v C.middleSpine C.start C.middleSeam k C.middle_length
    C.head_increases C.parent_large' C.parent_before' C.middle_older (by simp [HeadSite.middleSpine])
    C.middle_small C.middleCut_stable
    C.middleCut_pred_parent C.middleCut_pred_seam
  change M (WideHeadOdd.cutZ C.middleRows C.u C.v C.middleSpine C.start C.middleSeam k ++
    [Z C.start C.middleSeam (atZ C.middleSpine C.middleSeam k)]) = _
  rw [h]
  congr 1
  unfold HeadSite.pattern HeadSite.cut WideHeadEven.cutY WideHeadEven.readY HeadSite.next pair_head
  simp only [List.length_append,List.length_singleton,WideHeadEven.endY]
  simp only [HeadSite.endZ,HeadSite.middleCut]
  rw [show atZ C.middleSpine C.middleSeam k+1+(C.middleSpine.length+1)+2 =
      atZ C.middleSpine C.middleSeam k+1+C.middleSpine.length+3 by omega]
  simp only [List.append_assoc]
  rfl

def HeadSite.final : (k : ℕ) → HeadSite k → Pat
  | 0, C => C.cut++ribbonHead [C.u,C.v,C.v+1] (C.spine++[C.parent]) C.start C.endY
  | k+1, C => HeadSite.final k C.next

theorem HeadSite.run : ∀ (k : ℕ) (C : HeadSite k), Replay (2*k+1) C.pattern (C.final k)
  | 0, C => by
    apply Replay.transient C.is_M
    · simpa only [HeadSite.final,tape_head,List.append_nil] using C.early_step
    · exact .done _
  | k+1, C => by
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by omega]
    exact .transient C.is_M C.reaches_middle (.transient C.mid_is_M C.reaches_next (HeadSite.run k C.next))

theorem HeadSite.pattern_length {k : ℕ} (C : HeadSite k) :
    C.pattern.length=C.endY := by
  simpa only [HeadSite.pattern,HeadSite.cut,HeadSite.endY,List.length_append,List.length_singleton] using
    WideHeadEven.cut_length C.preRows C.u C.v C.spine C.parent C.seam C.start k C.start_at

theorem HeadSite.next_length {k : ℕ} (C : HeadSite (k+1)) :
    C.next.pattern.length=C.pattern.length+2*C.spine.length+6*k+11 := by
  rw [C.next.pattern_length,C.pattern_length]
  simp only [HeadSite.endY,WideHeadEven.endY,HeadSite.next,HeadSite.endZ,HeadSite.middleSpine,HeadSite.middleSeam,atZ,
    List.length_append,List.length_singleton]
  omega

theorem HeadSite.next_spine {k : ℕ} (C : HeadSite (k+1)) :
    C.next.spine.length=C.spine.length+2 := by
  simp [HeadSite.next,HeadSite.middleSpine]

theorem HeadSite.final_length : ∀ (k : ℕ) (C : HeadSite k),
    (C.final k).length=C.pattern.length+(2*k+1)*C.spine.length+5*k*k+8*k+2
  | 0,C => by
    have L := C.pattern_length
    simp [HeadSite.final,HeadSite.pattern,ribbonHead_length,Nat.add_assoc]
    omega
  | k+1,C => by
    rw [HeadSite.final,HeadSite.final_length k C.next,C.next_length,C.next_spine]
    ring

theorem HeadSite.rank_iff {k : ℕ} (C : HeadSite k) {α : Ordinal.{0}} :
    HasRankRaw C.pattern α ↔ HasRankRaw (C.final k) α :=
  (HeadSite.run k C).rank_iff

/-- The final cut is not just a length: it retains the full earlier
prefix and the last completed odd ribbon. -/
def HeadSite.last : (k : ℕ) → HeadSite k → HeadSite 0
  | 0,C => C
  | k+1,C => HeadSite.last k C.next

theorem HeadSite.final_eq_last : ∀ (k : ℕ) (C : HeadSite k),
    C.final k=(C.last k).cut++ribbonHead [(C.last k).u,(C.last k).v,(C.last k).v+1]
      ((C.last k).spine++[(C.last k).parent]) (C.last k).start (C.last k).endY
  | 0,_ => rfl
  | k+1,C => C.next.final_eq_last k

theorem HeadSite.last_spine : ∀ (k : ℕ) (C : HeadSite k),
    (C.last k).spine.length=C.spine.length+2*k
  | 0,_ => by simp [HeadSite.last]
  | k+1,C => by rw [HeadSite.last,HeadSite.last_spine k C.next,C.next_spine]; omega

open LogicUnity.CrossRepo.WideSiblingDrain WideNextFrame WideWarmReady WideCallerRank WideNextLimit

/-- Start with the actual branch prefix, not an abstract synthetic
window: its retained leading row is even and its predecessor
at v+3 lies in the earlier checked portion. -/
def initialSite (P : Pat) (u v a k : ℕ)
    (pre : P.length+1=a) (uv : u<v) (va : v+3<a) (r : Ready v P) : HeadSite k where
  u := u
  v := v
  head_increases := uv
  preRows := P++[retainedHead u v a]
  spine := [v+2]
  parent := v+3
  seam := a
  start := a+1
  start_at := by simp [pre]
  parent_large := by omega
  parent_before := va
  seam_before := by omega
  older := by simp
  nonempty := by simp
  small := by simp
  stable := stable_even_suffix r.stable (by
    simp [retainedHead,LogicUnity.CrossRepo.WideCleanupMiddle.transferRequest,suitable])
  pred := by
    rw [predecessor_append _ _ (by have := r.covered; omega)]
    exact r.pred

theorem initial_pattern (P : Pat) (u v a k : ℕ)
    (pre : P.length+1=a) (uv : u<v) (va : v+3<a) (r : Ready v P) :
    (initialSite P u v a k pre uv va r).pattern=P++warm u v a k := by
  simp only [initialSite,HeadSite.pattern,HeadSite.cut,WideHeadEven.cutY,WideHeadEven.readY,
    WideHeadEven.endY,List.length_singleton,warm,pair_head,List.append_assoc]
  rw [show a+1+1+2=a+4 by omega]
  rfl

theorem actual_warm_replay (m l : ℕ) (x : Choices (2^(l+1))) :
    let T := drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x
    let k := 2^(m+1)-2
    ∃ C : HeadSite k, C.spine.length=1 ∧ C.pattern=T.pattern ∧
      Replay (2*k+1) T.pattern (C.final k) ∧
      (C.final k).length=T.pattern.length+5*k*k+10*k+3 ∧
      ((C.last k).spine++[(C.last k).parent]).length=2*k+2 := by
  let T := drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x
  let k := 2^(m+1)-2
  obtain ⟨u,v,_,uv,va,W,r⟩ := actual_drained_ready m l x
  let C := initialSite T.older u v T.owner k T.owner_at uv va r
  have eq : C.pattern=T.pattern := by
    rw [initial_pattern,Frame.pattern,WideLimitPair.children,List.append_nil,W]
  have len : C.spine.length=1 := rfl
  refine ⟨C,len,eq,eq ▸ C.run k,?_,?_⟩
  · rw [C.final_length k,eq,len]
    ring
  · rw [List.length_append,List.length_singleton,C.last_spine k,len]
    omega

/-- Exact rank-existence target after exhausting the translated
moving words on all sibling paths. No rank of the final historical
return is assumed. -/
theorem seed_rank_iff_warm_endpoints :
    (∃ α, HasRankRaw seed α) ↔
      ∀ m l : ℕ, ∀ x : Choices (2^(l+1)),
        let T := drain (2^(l+1)) ((nextFrame m).withCount (2^(l+1))) x
        let k := 2^(m+1)-2
        ∀ C : HeadSite k, C.pattern=T.pattern → ∃ α, HasRankRaw (C.final k) α := by
  rw [seed_rank_iff_drained_frames]
  constructor
  · intro all m l x
    dsimp only
    intro C eq
    obtain ⟨a,ha⟩ := all m l x
    exact ⟨a,C.rank_iff.mp (eq.symm ▸ ha)⟩
  · intro all m l x
    obtain ⟨C,_,eq,_,_,_⟩ := actual_warm_replay m l x
    obtain ⟨a,ha⟩ := all m l x C eq
    exact ⟨a,eq ▸ C.rank_iff.mpr ha⟩

end LogicUnity.CrossRepo.WideWarmRun

#print axioms LogicUnity.CrossRepo.WideWarmRun.HeadSite.run
#print axioms LogicUnity.CrossRepo.WideWarmRun.actual_warm_replay
#print axioms LogicUnity.CrossRepo.WideWarmRun.seed_rank_iff_warm_endpoints
