import LogicUnity.Lanes.AstraA7.SavedEntry
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}

variable {x y : Config}

theorem open_root (t : Fit U h b []) :
    Branch (showAt U h b []) (fun m=>run U h b [] (count m)) := by
  have eq : showAt U h b [] = run U h b [.root] 0 := by
    simp [showAt,chunk,body,arg,run,batch,cell,rows]
  have f : Ready U h b ([]++[.root]) 0 :=
    ⟨t.atU,t.pos,t.lt,by simp [Plain],eq ▸ t.v,eq ▸ t.s⟩
  have z := land f
  simp only [List.nil_append] at z
  have u : Branch (tip U h b [] .root) (fun m=>run U h b [] (count m)) :=
    limit_branch (fun m=>(pop f m).1)
  rw [eq]
  refine ⟨fun m=>(u.call m).tail ⟨0,?_⟩,Iff.trans ?_ u.iff_rank⟩
  · simp only [rawStep,z.1];exact z.2
  exact exists_congr fun _=>AstraA6.moves_rank_iff (k:=1)
    (by rw [moves,if_pos z.1,z.2];rfl)

def resumed (x : Config) (m : ℕ) : Config :=
  ⟨x.U,x.h,x.b,.ptr 4 :: List.replicate (2^(m+1)) (.pair 4 7)⟩

theorem resume_eq (U : Pat) (h b m : ℕ) :
    code (resumed ⟨U,h,b,[key]⟩ m)=run (push U h b []) b (top b []) [] (count m) := by
  have e : arg h b (b+3+1) (List.replicate (2^(m+1)) (.pair 4 7))=
      batch b (b+3) [] (count m+1) := by
    rw [count_eq];exact batch_arg h b 4 7 _
  simp only [code,resumed,showAt,chunk,arg,letter,e,push,run,top,List.length_nil,
    Nat.add_zero,List.append_nil,List.append_assoc,List.singleton_append]
  rfl

theorem resume (t : OK x) (e : x.w=[key]) :
    Branch (code x) (fun m=>code (resumed x m)) ∧ ∀ m, OK (resumed x m) := by
  obtain ⟨U,h,b,w⟩ := x
  change w=_ at e
  subst w
  have z := move_frame (w:=[]) t
  have y : Fit (push U h b []) b (top b []) [] :=
    t.step (Next.apply (w:=[]) 0 (by simp [legal,slot] : legal (.pair 3 4)))
  have r := open_root y
  have a : Branch (code ⟨U,h,b,[key]⟩) (fun m=>code (resumed ⟨U,h,b,[key]⟩ m)) := by
    simp only [resume_eq]
    exact ⟨fun m=>(r.call m).trans (z.call 0),
      (z.iff_rank.trans (by simp)).trans r.iff_rank⟩
  refine ⟨a,fun m=>⟨t.pos,t.lt,t.atU,?_,(a.post t.v t.s m).1,(a.post t.v t.s m).2⟩⟩
  intro l hl
  rcases List.mem_cons.mp hl with rfl|hl
  · exact .inl rfl
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
  exact ⟨.inr (.inl rfl),by decide,.inr le_rfl⟩

def bare (x : Config) (m : ℕ) : Config :=
  ⟨saved x.U x.h x.b [] m,x.h,last x.b [] m,[]⟩

def spill (x : Config) (m k : ℕ) := run (saved x.U x.h x.b [] m) x.h (last x.b [] m) [] (count k)

theorem at_ptr (t : OK x) (e : x.w=[.ptr 4]) :
    Branch (code x) (fun m=>code (bare x m)) ∧ ∀ m, OK (bare x m) := by
  obtain ⟨U,h,b,w⟩ := x
  change w=_ at e
  subst w
  exact ⟨shift_frame (w:=[]) t,fun m=>t.step (.apply (w:=[]) (l:=.ptr 4) m (.inl rfl))⟩

theorem spill_iff (t : OK x) (e : x.w=[.ptr 4]) :
    Ranked (code x) ↔ ∀ m k, Ranked (spill x m k) := by
  obtain ⟨z,s⟩ := at_ptr t e
  exact z.iff_rank.trans (forall_congr' fun m=>(open_root (s m)).iff_rank)

def Entry (x : Config) :=
  ∃ U d a, Seen ⟨U,d,a,[],1⟩ ∧ OK x ∧ (∃ w,x.w=key::w) ∧ Closed x.w ∧ code x=endFour U d a

def First (y : Config) := ∃ x, Entry x ∧ Route y x ∧ y.w=[key]
def Second (z : Config) := ∃ y m, First y ∧ Route z (resumed y m) ∧ z.w=[.ptr 4]
def KeyTest := ∀ y, First y → Ranked (code y)
def PtrTest := ∀ z, Second z → Ranked (code z)
def SpillTest := ∀ z, Second z → ∀ m k, Ranked (spill z m k)

theorem First.ok (e : First y) : OK y := by
  obtain ⟨_,⟨_,_,_,_,f,_⟩,a,_⟩ := e
  exact (along f a).1

theorem Second.ok (e : Second y) : OK y := by
  obtain ⟨x,m,f,a,_⟩ := e
  have r := (resume f.ok (by obtain ⟨_,_,_,r⟩ := f;exact r)).2 m
  exact (along r a).1

theorem key_iff : FourTest ↔ KeyTest := by
  constructor
  · rintro s y ⟨_,⟨U,d,a,e,f,_,_,eq⟩,r,_⟩
    exact (along f r).2 (eq.symm ▸ s U d a e)
  intro s U d a e
  obtain ⟨x,f,⟨w,g⟩,closed,eq⟩ := four_state e
  rw [←eq]
  exact (singleton f g).2.mpr fun y r u=>s y ⟨x,⟨U,d,a,e,f,⟨w,g⟩,closed,eq⟩,r,u⟩

theorem ptr_iff : KeyTest ↔ PtrTest := by
  constructor
  · rintro s z ⟨y,m,e,r,_⟩
    obtain ⟨u,f⟩ := resume e.ok (by obtain ⟨_,_,_,h⟩ := e;exact h)
    exact (along (f m) r).2 (u.iff_rank.mp (s _ e) m)
  intro s y e
  obtain ⟨u,f⟩ := resume e.ok (by obtain ⟨_,_,_,h⟩ := e;exact h)
  exact u.iff_rank.mpr fun m=>(singleton (f m) (l:=.ptr 4) rfl).2.mpr
    fun z r a=>s z ⟨y,m,e,r,a⟩

theorem spill_test : FourTest ↔ SpillTest := by
  rw [key_iff,ptr_iff]
  exact forall_congr' fun z=>forall_congr' fun e=>
    spill_iff (Second.ok e) (by obtain ⟨_,_,_,_,u⟩ := e;exact u)

theorem k2_spill : Ranked (Stages.startTape 2) ↔ SpillTest := four_iff.trans spill_test

theorem spill_bo (s : SpillTest) : Ranked AstraA.Named.bo :=
  stop_bo (residual.mp (k2_spill.mpr s))

#print axioms open_root
#print axioms resume_eq
#print axioms resume
#print axioms at_ptr
#print axioms spill_iff
#print axioms First.ok
#print axioms Second.ok
#print axioms key_iff
#print axioms ptr_iff
#print axioms spill_test
#print axioms k2_spill
#print axioms spill_bo
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
