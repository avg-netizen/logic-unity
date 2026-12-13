import LogicUnity.Lanes.AstraA7.ActivationRow

/-! A translated root recalls the four rows of the preceding mixed
cell. After processing its pointer the active frame is again a full
Shape, now with the retained face as its external parameter. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
open Tree
variable {h b c d m n p q i : ℕ} {U V W D E F P : Pat} {w v : Word} {l : L}
open Plan
variable {t u x y : Plan}

variable {A Z : Pat} {j : ℕ}

def sourceBlock (h b : ℕ) := pt h b :: batch h b mixed 1

theorem source_safe (h b) : Safe h b (sourceBlock h b) := by
  intro r hr
  simp [sourceBlock,mixed,batch,cell,rows] at hr
  rcases hr with rfl|rfl|rfl|rfl <;> simp [pt,face,row,suitable,gapHi] <;> omega

theorem source_pre (U h b) : U++sourceBlock h b <+: beforeRow U h b := by
  refine ⟨[face h b (b+4)],?_⟩
  simp [sourceBlock,beforeRow,batch,List.append_assoc]

theorem recall_row (a : Seen ⟨U,h,b,mixed,1⟩) (r : Exposes (beforeRow U h b) h b (b+4) P Z) :
    Branch (exposed Z h b (b+4)) (fun _=>run Z (b+4) (Z.length+1) mixed 0) := by
  have f : Frames.Ready U h b mixed 1 := a.ready
  have br := root_copy (source_safe h b) f.low f.lt f.addr (c:=b+4) rfl
    ((source_pre _ _ _).trans r.1.pre) r.2.1 r.2.2.1
  rw [sourceBlock,image f.low f.lt] at br
  simpa only [exposed,translated,run,List.append_assoc,List.singleton_append] using br

theorem pure_turn (m) : turn [.root] 3 m=roots (count m+1) := by
  rw [count_eq]
  suffices ∀ n,blocks 3 [.root] n=roots n from this _
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [blocks,ih,roots_succ];rfl

def recallOutput (Z : Pat) (b m : ℕ) :=
  Z++fullBlock (b+4) (Z.length+1) (count m) 0

theorem resume_mixed (f : Frames.Ready Z (b+4) (Z.length+1) mixed 0) :
    Branch (run Z (b+4) (Z.length+1) mixed 0) (recallOutput Z b) := by
  have g : Frames.Ready Z (b+4) (Z.length+1) ([.root]++[.ptr 3]) 0 := f
  have z := land g
  have r : Branch (tip Z (b+4) (Z.length+1) [.root] (.ptr 3)) (recallOutput Z b) := by
    apply limit_branch
    intro m
    have e := (point g le_rfl m).1
    rw [pure_turn,full_eq] at e
    exact e
  change Branch (run Z (b+4) (Z.length+1) ([.root]++[.ptr 3]) 0) _
  refine ⟨fun m=>(r.call m).tail ⟨0,?_⟩,Iff.trans ?_ r.iff_rank⟩
  · simp only [rawStep,z.1];exact z.2
  exact exists_congr fun _=>AstraA6.moves_rank_iff (k:=1)
    (by rw [moves,if_pos z.1,z.2];rfl)

theorem recalled (a : Seen ⟨U,h,b,mixed,1⟩) (r : Exposes (beforeRow U h b) h b (b+4) P Z) :
    b+4<Z.length+1 ∧ Branch (exposed Z h b (b+4)) (recallOutput Z b) := by
  have f : Frames.Ready U h b mixed 1 := a.ready
  have lt : b+4<Z.length+1 := by
    have := f.addr
    have l := r.1.pre.length_le
    simp [beforeRow,cell,mixed] at l;omega
  have br := recall_row a r
  obtain ⟨v,s⟩ := br.post r.2.1 r.2.2.1 0
  have g := resume_mixed (b:=b) (Z:=Z)
    ⟨rfl,by omega,lt,f.plain,v,s⟩
  exact ⟨lt,fun m=>(g.call m).trans (br.call 0),br.iff_rank.trans (by simpa using g.iff_rank)⟩

def Source (U : Pat) (h b : ℕ) (Z : Pat) :=
  Seen ⟨U,h,b,mixed,1⟩ ∧ ∃ P W,
    Origin P (b+5) (b+5+1) ∧
    ExitAt P (beforeRow U h b++[translated h b (b+4) (b+5)]) (b+5) (b+5+1) W ∧
    Exposes (beforeRow U h b) h b (b+4) (showAt W (b+5) (W.length+1) []) Z

theorem Source.branch (a : Source U h b Z) :
    b+4<Z.length+1 ∧ Branch (exposed Z h b (b+4)) (recallOutput Z b) := by
  obtain ⟨g,_,_,_,_,r⟩ := a
  exact recalled g r

theorem Source.path (a : Source U h b Z) :
    Archive h b (b+4) (beforeRow U h b) Z ∧
      Calls (exposed Z h b (b+4)) (Stages.startTape 2) := by
  obtain ⟨_,_,W,⟨_,_,_,_,_,_,g,rfl,_⟩,e,r⟩ := a
  exact ⟨r.1,r.2.2.2.trans (e.2.2.2.trans g.bounds.2.2.2.2.2)⟩

theorem Source.output (a : Source U h b Z) (m) :
    let D := fullBlock (b+4) (Z.length+1) (count m) 0
    Shape (group (count m) 0) (b+4) (Z.length+1) (Z.length+1) D ∧
    Valid (Z++D) ∧ Stable (Z++D) ∧ Relation.TransGen (StepR rawStep) (Z++D) (Stages.startTape 2) := by
  have br := a.branch.2
  have z := a.path.2
  obtain ⟨_,_,_,_,_,r⟩ := a
  obtain ⟨v,s⟩ := br.post r.2.1 r.2.2.1 m
  refine ⟨of_group _ _ _ _,v,s,?_⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp z with eq|q
  · rw [eq];exact br.call m
  exact (br.call m).trans q

theorem Source.restore (a : Source U h b Z) (m) :
    (∃ A,Restored Z (b+4) (recallOutput Z b m) A) ∧
    (Ranked (recallOutput Z b m) ↔ ∀ A,Restored Z (b+4) (recallOutput Z b m) A →
      Ranked (showAt A (b+4) (A.length+1) [])) := by
  obtain ⟨r,v,s,_⟩ := a.output m
  exact r.finish (by omega) a.branch.1 rfl v s

def RecallTest := ∀ U h b Z,Source U h b Z → ∀ m,Ranked (recallOutput Z b m)

def FaceHistoryTest := ∀ U h b Z,Source U h b Z → ∀ m A,
  Restored Z (b+4) (recallOutput Z b m) A → Ranked (showAt A (b+4) (A.length+1) [])

theorem stem_recall : StemBareTerminalTest ↔ RecallTest := by
  rw [stem_restoration]
  constructor
  · intro t U h b Z a
    apply a.branch.2.iff_rank.mp
    obtain ⟨_,_,_,p,e,r⟩ := a
    exact RawLiteralReach.Reaches.ranked r.2.2.2 (t _ _ _ _ _ p e)
  intro t P A i d W p e
  obtain ⟨U,h,b,g,rfl,rfl,rfl⟩ := e.1.1.origin
  apply (row_finish g e.2.1 e.2.2.1).2.mpr
  intro Z r
  have a : Source U h b Z := ⟨g,P,W,p,e,r⟩
  exact a.branch.2.iff_rank.mpr (t _ _ _ _ a)

theorem stem_face_history : StemBareTerminalTest ↔ FaceHistoryTest := by
  rw [stem_recall]
  exact forall_congr' fun _=>forall_congr' fun _=>forall_congr' fun _=>forall_congr' fun _=>
    forall_congr' fun a=>forall_congr' fun m=>(a.restore m).2

theorem four_face_history : FourTest ↔ FaceHistoryTest :=
  four_stem_bare_terminal.trans stem_face_history

theorem face_history_bo (t : FaceHistoryTest) : Ranked AstraA.Named.bo :=
  higher_bo (four_higher.mp (four_face_history.mpr t))

theorem source_exists : ∃ U h b Z, Source U h b Z := by
  obtain ⟨P,A,i,d,W,p,e⟩ := release_exists
  obtain ⟨U,h,b,g,rfl,rfl,rfl⟩ := e.1.1.origin
  obtain ⟨Z,r⟩ := (row_finish g e.2.1 e.2.2.1).1
  exact ⟨_,_,_,_,g,P,W,p,e,r⟩

#print axioms source_safe
#print axioms source_pre
#print axioms recall_row
#print axioms pure_turn
#print axioms resume_mixed
#print axioms recalled
#print axioms Source.branch
#print axioms Source.path
#print axioms Source.output
#print axioms Source.restore
#print axioms stem_recall
#print axioms stem_face_history
#print axioms four_face_history
#print axioms face_history_bo
#print axioms source_exists
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
