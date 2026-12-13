import LogicUnity.Lanes.AstraA7.OrbitColumnStageShape
import LogicUnity.Lanes.AstraA7.OrbitRootedRead

/-! Close the whole native starter family, not a list of
fixed widths. Zero-relay stages use column reflection;
each extra relay is consumed by the same growth rule. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient RawStableCopy
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.Lanes.AstraA

variable {l o : Site} {L : List ℕ} {S : Pat} {i : ℕ} {f : ℕ→ℕ}

theorem proposedStage_map (a : Across l o f) (t : Tail i f) (L : List ℕ) (q : ℕ) :
    tr f (proposedStage l L i q)=proposedStage o (L.map f) (f i) q := by
  rw [proposedStage,stage_map _ t,stageNames_map a,←headD_relocate a]
  simp [proposedStage]

private theorem stage_support {N : Row} {b i d q : ℕ} {r : R}
    (m : r∈Stages.block N b i d q) :
    ∀ x∈r.1,x∈N ∨ x=b ∨ i ≤ x := by
  simp only [Stages.block,Stages.evens,Stages.pairs,List.mem_append,List.mem_map,List.mem_cons,
    List.mem_range,List.mem_range'] at m
  intro x k
  rcases m with ⟨z,h,rfl⟩|rfl|⟨z,h,rfl⟩
  · simp only [Stages.face,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_range'] at k
    rcases k with (k|rfl)|k
    · exact .inl (List.mem_of_mem_take k)
    · exact .inr (.inl rfl)
    · omega
  · simp only [Stages.cap,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_range'] at k
    rcases k with (k|rfl)|k
    · exact .inl k
    · exact .inr (.inl rfl)
    · omega
  · simp only [Stages.pair,List.mem_cons,List.mem_nil_iff,or_false] at k
    rcases k with rfl|rfl|rfl|rfl
    · tauto
    all_goals omega

private theorem stage_suitable {N : Row} {b i d q : ℕ} {r : R}
    (len : N.length=d+2) (m : r∈Stages.block N b i d q) (s : suitable r.1=true) :
    gapHi r=b := by
  simp only [Stages.block,List.mem_append,List.mem_cons] at m
  rcases m with m|rfl|m
  · rw [Stages.inert_even len b i _ m] at s
    contradiction
  · exact (Stages.gap len b i).2
  · rw [Stages.inert_pair b i _ q _ m] at s
    contradiction

theorem zero_native_ready (w : rooted L.length l L S) (ad : l.c+S.length=i) :
    Ready l (S++proposedStage l L i 0) := by
  cases L with
  | nil =>
    exact (root_sound w.2 ad).ready
  | cons h L =>
    cases L with
    | nil =>
      exact ((rooted_usable 1).rich ((rooted_usable 1).close (rooted_read_cap l 1 h i []) ad w)).get.ready
    | cons j B =>
      let H := (j::B).dropLast
      let a := (j::B).getLast (by simp)
      have old : j::B=H++[a] := (List.dropLast_concat_getLast (l:=j::B) (by simp)).symm
      let X : StackMark := ⟨l,j::B,
        fun x hx=>(rooted_order w).2.2 _ (List.mem_cons_of_mem _ hx),
        (List.pairwise_cons.mp (rooted_order w).2.1).2⟩
      have hh : rootStackWorld.top X < h :=
        (List.pairwise_cons.mp (rooted_order w).2.1).1 j (by simp)
      have hb : h < i := by
        obtain ⟨_,_,A,T,e,pin,_,ok,_⟩ := w
        rw [e,List.length_append] at ad
        have := ok.1
        omega
      let o := Site.up (excessDeck X hh hb)
      have r := excess_ready w ad old
      rw [excess_stage_shape (o:=o) (h:=h) (i:=j) (b:=i) (a:=a) (B:=B) rfl rfl rfl old]
      exact r

theorem zero_native_sound (w : rooted L.length l L S) (ad : l.c+S.length=i) :
    AnchorSound l (S++proposedStage l L i 0) := by
  have rich := (rooted_usable _).rich w
  have hs := rich.get
  have ci : l.c ≤ i := by omega
  have root : l.c ≤ L.headD l.c := by
    cases L with
    | nil => rfl
    | cons x L => exact ((rooted_order w).2.2 _ (by simp)).le
  have br := l.ord.2.1
  refine ⟨hs.anchor.append _,?_,?_,zero_native_ready w ad⟩
  · intro r m
    rcases List.mem_append.mp m with m|m
    · exact hs.safe _ m
    refine ⟨fun x mem=>?_,fun su=>?_⟩
    · rcases stage_support m x mem with q|rfl|q
      · simp only [stageNames,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at q
        rcases q with (rfl|rfl)|q
        · exact .inl le_rfl
        · exact .inr le_rfl
        have cc := List.mem_of_mem_dropLast q
        rcases List.mem_cons.mp cc with rfl|old
        · exact .inr br.le
        · exact .inr (br.le.trans ((rooted_order w).2.2 _ (List.mem_reverse.mp old)).le)
      · exact .inr (br.le.trans root)
      · exact .inr (br.le.trans (ci.trans q))
    · rw [stage_suitable (stageNames_len l L) m su]
      exact br.le.trans root
  · intro r m su
    rcases List.mem_append.mp m with m|m
    · exact hs.high _ m su
    rw [stage_suitable (stageNames_len l L) m su]
    exact root

theorem zero_native_frame (l : Site) (L : List ℕ) (i : ℕ) :
    Allows (rooted L.length) l L i (proposedStage l L i 0) := by
  refine ⟨by simp [proposedStage],fun o f a t _ _ S eq y=>?_⟩
  rw [proposedStage_map a t]
  exact zero_native_sound (by simpa only [List.length_map] using y) eq

/-- Every native stage frame is an actual action in
the rooted interpreter, for all widths and all finite
numbers of remaining relay pairs. -/
theorem all_native_frames (q : ℕ) : ∀ (l : Site) (L : List ℕ) (i : ℕ),
    Allows (rooted L.length) l L i (proposedStage l L i q) := by
  induction q with
  | zero => exact zero_native_frame
  | succ q ih =>
    intro l L i
    exact rooted_stage_growth l L i q (ih l L) (ih l (i::L))

/-- Uniform native family result; not an assertion that
every valid tape is generated by this family. -/
theorem all_start_tapes_ranked (k : ℕ) : Ranked (Stages.startTape k) := by
  have s : rooted 0 .start [] [Stages.pair 0 1 2] := ⟨rfl,(seed .start).anchor⟩
  have a := ((rooted_usable 0).rich ((rooted_usable 0).close (all_native_frames k .start [] 3) rfl s)).get.ready
  have init := (Stages.stages k 0 (by omega)).2
  have eq : Stages.stage k 0=Stages.startTape k := by
    simp [Stages.stage,Stages.history,Stages.block,Stages.evens,Stages.prev,Stages.left,Stages.cap,
      Stages.a,Stages.startTape,nodeRow,List.range'_succ]
  rw [eq] at init
  have goal : Stages.startTape k=firstRow++([Stages.pair 0 1 2]++proposedStage .start [] 3 k) := by
    simp [Stages.startTape,proposedStage,stageNames,Stages.block,Stages.evens,Stages.cap,
      nodeRow,firstRow,base,Site.h,Site.b,Site.c,List.range'_succ,Stages.pair]
  rw [goal] at init ⊢
  exact a init.1 init.2

#print axioms all_native_frames
#print axioms all_start_tapes_ranked
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
