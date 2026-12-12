import LogicUnity.Lanes.AstraA7.FrameEnd

/-! Accessibility of frame transformations and their exact stopping test. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks)
open RawReplicaSweep


structure State where
  U : Pat
  a : ℕ
  b : ℕ
  w : Word
  k : ℕ

def tape (x : State) := run x.U x.a x.b x.w x.k
def FitsState (x : State) := Ready x.U x.a x.b x.w x.k

def jumpTo (U : Pat) (a b : ℕ) (w : Word) (l : L) (k : ℕ) : State :=
  ⟨nextU U a b w l k,nextA b w l k,nextB b w l k,w++[l],k⟩

def closeTo (U : Pat) (a b k : ℕ) : State :=
  ⟨past U a b (k+1),b,endAt b (k+1),[],k⟩

inductive Down : State → State → Prop
  | jump {U a b w l k} :
    Down (jumpTo U a b w l k) ⟨U,a,b,w++[l],k+1⟩
  | close {U a b k} :
    Down (closeTo U a b k) ⟨U,a,b,[],k+1⟩
  | pop {U a b w} (m) :
    Down ⟨U,a,b,w,count m⟩ ⟨U,a,b,w++[.root],0⟩
  | point {U a b w p} (m) :
    Down ⟨U,a,b,turn w p m,0⟩ ⟨U,a,b,w++[.ptr p],0⟩

variable {a b k p : ℕ} {U : Pat} {w : Word} {l : L} {x y : State}

theorem accessible (g : Acc RawPairWords.StepR w) : Acc Down ⟨U,a,b,w,k⟩ := by
  induction g generalizing U a b k with
  | intro w _ ih =>
    induction k generalizing U a b with
    | zero =>
      refine .intro _ ?_
      intro Y d
      generalize e : State.mk U a b w 0=X at d
      cases d <;> cases e
      · exact ih _ ⟨0,by rw [RawPairWords.step_root,if_pos rfl]⟩
      · exact ih _ ⟨_,by rw [RawPairWords.step_ptr]; rfl⟩
    | succ k rec =>
      refine .intro _ ?_
      intro Y d
      generalize e : State.mk U a b w (k+1)=X at d
      cases d <;> cases e
      · exact rec
      · exact rec

private theorem close_step (h : Ready U a b [] (k+1)) :
    Ready (past U a b (k+1)) b (endAt b (k+1)) [] k := by
  obtain ⟨_,v,s⟩ := close h
  have := h.addr
  have := h.lt
  have := h.low
  exact ⟨by simp [past,endAt];omega,by omega,by unfold endAt;omega,h.plain,v,s⟩

private theorem good_ptr (h : Plain (w++[.ptr p])) : 3≤p := by
  rcases h _ (List.mem_append_right _ (List.mem_singleton_self _)) with e|⟨_,u,e⟩
  · contradiction
  cases e
  exact u

theorem FitsState.step (h : FitsState x) (d : Down y x) : FitsState y := by
  cases d with
  | jump => exact (jump h).2.2
  | close => exact close_step h
  | pop m => exact (pop h m).2
  | point m => exact (point h (good_ptr h.plain) m).2

def boundary (U : Pat) (a b : ℕ) := U++[pt a b,pt b (b+1)]

private theorem mr {P Q : Pat} {j : ℕ} (h : moves j P=some Q) : Ranked P ↔ Ranked Q :=
  exists_congr fun _=>AstraA6.moves_rank_iff h

theorem finish (h : Ready U a b [] 0) :
    Ranked (run U a b [] 0) ↔ Ranked (boundary U a b) := by
  apply mr (j:=2)
  simpa [boundary,past,endAt,batch] using (close h).1

private theorem moveTip (h : Ready U a b (w++[l]) 0) :
    Ranked (run U a b (w++[l]) 0) ↔ Ranked (tip U a b w l) := by
  apply mr (j:=1)
  rw [moves,if_pos (land h).1,(land h).2]; rfl

private theorem lim {T : Pat} {Y : ℕ→Pat}
    (ca : case T=.limit) (e : ∀ m,rawStep T m=some (Y m)) :
    Ranked T ↔ ∀ m,Ranked (Y m) := by
  simp only [rawStep,ca] at e
  constructor
  · rintro ⟨_,a⟩ m
    obtain ⟨β,_,b⟩ := below_E m ca (e m) a
    exact ⟨β,b⟩
  · intro r
    unfold Ranked at r
    choose f hf using r
    exact ⟨_,.lim f Y ca e hf⟩

private theorem root_test (h : Ready U a b (w++[.root]) 0) :
    Ranked (run U a b (w++[.root]) 0) ↔ ∀ m, Ranked (run U a b w (count m)) :=
  (moveTip h).trans (lim (tip_basic h).2.2 (fun m=>(pop h m).1))

private theorem ptr_test (h : Ready U a b (w++[.ptr p]) 0) :
    Ranked (run U a b (w++[.ptr p]) 0) ↔ ∀ m, Ranked (run U a b (turn w p m) 0) :=
  (moveTip h).trans (lim (tip_basic h).2.2 (fun m=>(point h (good_ptr h.plain) m).1))

private theorem jump_test (h : Ready U a b (w++[l]) (k+1)) :
    Ranked (run U a b (w++[l]) (k+1)) ↔ Ranked (tape (jumpTo U a b w l k)) := by
  apply mr (j:=1)
  rw [moves,if_pos (jump h).1,(jump h).2.1]; rfl

theorem forward (h : FitsState x) (d : Down y x) (r : Ranked (tape x)) : Ranked (tape y) := by
  cases d with
  | jump => exact (jump_test h).mp r
  | close => exact (mr (close h).1).mp r
  | pop m => exact (root_test h).mp r m
  | point m => exact (ptr_test h).mp r m

theorem backward (h : FitsState x)
    (stop : x.w=[] → x.k=0 → Ranked (boundary x.U x.a x.b))
    (ih : ∀ y,Down y x → Ranked (tape y)) : Ranked (tape x) := by
  obtain ⟨U,a,b,w,k⟩ := x
  change Ready U a b w k at h
  rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
  · cases k with
    | zero => exact (finish h).mpr (stop rfl rfl)
    | succ k => exact (mr (close h).1).mpr (ih _ .close)
  cases k with
  | succ k => exact (jump_test h).mpr (ih _ .jump)
  | zero =>
    rcases h.plain _ (List.mem_append_right _ (List.mem_singleton_self l)) with rfl|⟨p,_,rfl⟩
    · exact (root_test h).mpr (fun m=>ih _ (.pop m))
    · exact (ptr_test h).mpr (fun m=>ih _ (.point m))

def start : State := ⟨Floor.F++[([0,1,2,3,5,6,7],3)],5,7,[.root,.ptr 3,.ptr 4],0⟩

theorem initial : FitsState start ∧ tape start=real seed := by
  refine ⟨⟨rfl,by decide,by decide,?_,Run.start.good.w,Run.start.good.s⟩,rfl⟩
  intro l hl
  change l∈([.root,.ptr 3,.ptr 4] : Word) at hl
  simp at hl
  rcases hl with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr ⟨_,le_rfl,rfl⟩
  · exact .inr ⟨_,by decide,rfl⟩

def Seen (x : State) := Relation.ReflTransGen Down x start

theorem Seen.ready (e : Seen x) : FitsState x := by
  unfold Seen at e
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl => exact initial.1
  | head d _ ih => exact ih.step d

def Stop : Prop := ∀ U a b, Seen ⟨U,a,b,[],0⟩ → Ranked (boundary U a b)

theorem residual : Ranked (Stages.startTape 2) ↔ Stop := by
  have iso : Ranked (Stages.startTape 2) ↔ Ranked (tape start) := by
    rw [initial.2,k2_iff,realize,fold]
  rw [iso]
  constructor
  · intro r U a b e
    have u : ∀ x, Seen x → Ranked (tape x) := by
      intro x ex
      unfold Seen at ex
      induction ex using Relation.ReflTransGen.head_induction_on with
      | refl => exact r
      | head d ey ih => exact forward (Seen.ready ey) d ih
    exact (finish (Seen.ready e)).mp (u _ e)
  · intro s
    have all : ∀ x, Acc Down x → Seen x → Ranked (tape x) := by
      intro x ax
      induction ax with
      | intro x _ ih =>
        intro e
        apply backward e.ready
        · obtain ⟨U,a,b,w,k⟩ := x
          change w=[] → k=0 → _
          rintro rfl rfl
          exact s _ _ _ e
        · exact fun y d=>ih y d (.head d e)
    exact all start (accessible (RawPairWords.good_accessible _ initial.1.plain.good)) .refl

theorem stop_bo (s : Stop) : Ranked AstraA.Named.bo := bo (k2_iff.mp (residual.mpr s))

#print axioms accessible
#print axioms FitsState.step
#print axioms finish
#print axioms forward
#print axioms backward
#print axioms initial
#print axioms Seen.ready
#print axioms residual
#print axioms stop_bo
end LogicUnity.Lanes.AstraA7.Resumption.Frames
