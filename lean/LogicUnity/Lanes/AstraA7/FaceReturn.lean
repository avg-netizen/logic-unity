import LogicUnity.Lanes.AstraA7.FaceCut
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
variable {h b i j k p q n m d : ℕ} {w v : Word} {l : L} {U Z D E : Pat}
open Tree
variable {t u x y : Tree}

variable {V P : Pat}

/-- c is the address of the third copy of B. -/
def slotB (b : ℕ) := b+5
def prior (U : Pat) (h b : ℕ) := U++[pt h b]++batch h b [.root] 2
def savedB (U : Pat) (h b : ℕ) := prior U h b++[face h b (slotB b)]

def entryWord (m : ℕ) : Word := key :: .ptr 7 :: List.replicate (count m+1) (.pair 7 8)
def enter (U : Pat) (h b m : ℕ) :=
  showAt (savedB U h b) (slotB b) (slotB b+1) (entryWord m)

theorem jump_branch (f : Frames.Ready U h b (w++[l]) (k+1)) :
    Branch (run U h b (w++[l]) (k+1))
      (fun _=>Frames.tape (jumpTo U h b w l k)) := by
  obtain ⟨c,e,_⟩ := jump f
  exact ⟨fun _=>.single ⟨0,by erw [rawStep,c];exact e⟩,
    by simp only [forall_const];exact exists_congr fun _=>AstraA6.moves_rank_iff (k:=1) (by erw [moves,if_pos c,e];rfl)⟩

theorem entry_eq (U h b m) :
    enter U h b m=run (showAt (savedB U h b) (slotB b) (slotB b+1) [key])
      (slotB b+4) (slotB b+5) [] (count m) := by
  have e := batch_arg (slotB b) (slotB b+1) 7 8 (count m+1)
  simp [addr] at e
  simp [enter,entryWord,showAt,chunk,arg,letter,addr,e,run,List.append_assoc]

theorem enter_branch (e : Cut U h b) :
    Branch (run U h b [.root] 2) (enter U h b) ∧
    ∀ m, Fit (savedB U h b) (slotB b) (slotB b+1) (entryWord m) := by
  have f : Frames.Ready U h b ([]++[.root]) (1+1) := Seen.ready e
  have q : nextU U h b [] .root 1=savedB U h b := by
    simp [nextU,before,savedB,prior,rows,source,slotB]
  have br : Branch (run U h b [.root] 2)
      (fun _=>run (savedB U h b) (slotB b) (slotB b+1) [.root] 1) := by
    rw [←q];exact jump_branch f
  have p : Frames.Ready (savedB U h b) (slotB b) (slotB b+1) ([]++[.root]) (0+1) :=
    by rw [←q];exact (jump f).2.2
  have cr := jump_branch p
  let A := showAt (savedB U h b) (slotB b) (slotB b+1) [key]
  have z : Frames.Ready A (slotB b+4) (slotB b+5) [.root] 0 := by
    have g := (jump p).2.2
    simpa [A,nextU,nextA,nextB,before,batch,source,name,cell,rows,showAt,chunk,
      key,letter,arg,addr,body,List.append_assoc] using g
  have base : Fit A (slotB b+4) (slotB b+5) [] := by
    have eq : run A (slotB b+4) (slotB b+5) [.root] 0=showAt A (slotB b+4) (slotB b+5) [] :=
      by simp [run,batch,cell,rows,showAt,chunk,body,arg]
    exact ⟨z.low,z.lt,z.addr,by simp [Legal],eq ▸ z.v,eq ▸ z.s⟩
  have eq : Frames.tape (jumpTo (savedB U h b) (slotB b) (slotB b+1) [] .root 0)=
      showAt A (slotB b+4) (slotB b+5) [] := by
    simp [Frames.tape,jumpTo,A,nextU,nextA,nextB,before,batch,source,name,cell,rows,
      run,showAt,chunk,key,letter,arg,addr,body,List.append_assoc]
  have r : Branch (run U h b [.root] 2) (enter U h b) := by
    have path : Relation.TransGen (StepR rawStep) (showAt A (slotB b+4) (slotB b+5) [])
        (run U h b [.root] 2) := by rw [←eq];exact (cr.call 0).trans (br.call 0)
    refine ⟨fun m=>by rw [entry_eq];exact ((open_root base).call m).trans path,?_⟩
    have j := br.iff_rank
    have u := cr.iff_rank
    simp only [forall_const] at j u
    rw [eq] at u
    erw [j,u,(open_root base).iff_rank];simp only [entry_eq,A]
  refine ⟨r,fun m=>⟨p.low,p.lt,p.addr,?_,(r.post f.v f.s m).1,(r.post f.v f.s m).2⟩⟩
  intro l a
  rcases List.mem_cons.mp a with rfl|a
  · simp [key,legal,slot]
  rcases List.mem_cons.mp a with rfl|a
  · exact .inr le_rfl
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp a
  exact ⟨.inr (.inr le_rfl),by decide,.inr (by decide)⟩

def EnterTest := ∀ U h b,Cut U h b → ∀ m,Ranked (enter U h b m)

def Back (U : Pat) (h b : ℕ) (V : Pat) :=
  Cut U h b ∧ ∃ m, AtRoot (savedB U h b) (slotB b) (enter U h b m) V

def RootTest := ∀ U h b V,Back U h b V → Ranked (showAt V (slotB b) (V.length+1) [])
def OpenTest := ∀ U h b V,Back U h b V → ∀ m,Ranked (run V (slotB b) (V.length+1) [] (count m))

theorem enter_iff : CutTest ↔ EnterTest :=
  forall_congr' fun _=>forall_congr' fun _=>forall_congr' fun _=>forall_congr' fun e=>
    (enter_branch e).1.iff_rank

theorem to_root (e : Cut U h b) (m) :
    (∃ V,Back U h b V) ∧
    (Ranked (enter U h b m) ↔
      ∀ V, AtRoot (savedB U h b) (slotB b) (enter U h b m) V →
        Ranked (showAt V (slotB b) (V.length+1) [])) := by
  have f := (enter_branch e).2 m
  obtain ⟨⟨V,a⟩,r⟩ := finish (.base f.letters) f.pos f.lt f.atU f.v f.s
  exact ⟨⟨V,e,m,a⟩,r⟩

theorem root_iff : EnterTest ↔ RootTest := by
  constructor
  · rintro t U h b V ⟨e,m,z⟩
    exact (to_root e m).2.mp (t _ _ _ e m) _ z
  exact fun t U h b e m=>(to_root e m).2.mpr fun V z=>t _ _ _ _ ⟨e,m,z⟩

theorem Back.fit (a : Back U h b V) : Fit V (slotB b) (V.length+1) [] :=
  a.2.choose_spec.2.1

theorem open_iff : RootTest ↔ OpenTest :=
  forall_congr' fun _=>forall_congr' fun _=>forall_congr' fun _=>forall_congr' fun _=>
    forall_congr' fun a=>(open_root (Back.fit a)).iff_rank

theorem higher_open : HigherTest ↔ OpenTest :=
  k2_higher.symm.trans (cut_iff.trans (enter_iff.trans (root_iff.trans open_iff)))

theorem Back.path (a : Back U h b V) (m) :
    Calls (run V (slotB b) (V.length+1) [] (count m)) (Stages.startTape 2) := by
  obtain ⟨e,j,r⟩ := a
  exact (open_root r.2.1).call m |>.to_reflTransGen.trans
    (r.2.2.trans (((enter_branch e).1.call j).to_reflTransGen.trans (cut_path e)))

theorem Back.split (a : Back U h b V) :
    ∃ T, V=savedB U h b++T ∧ V.drop (slotB b-1)=face h b (slotB b)::T := by
  obtain ⟨T,rfl⟩ := a.2.choose_spec.1.pre
  have ad : U.length+1=b := (Seen.ready a.1).addr
  have q : slotB b-1=(prior U h b).length := by simp [slotB,prior];omega
  exact ⟨T,rfl,by rw [q,savedB,List.append_assoc,List.drop_left];rfl⟩

theorem starts_L (a : Level k h b D) : ∃ T,D=pt h b::T := by
  induction a with
  | leaf => exact ⟨_,rfl⟩
  | child _ _ ih _ | resume _ _ ih =>
    obtain ⟨T,rfl⟩ := ih
    exact ⟨_,rfl⟩

theorem outside_all (a : Back U h b V) (g k : ℕ) :
    ¬Level k g (slotB b) (V.drop (slotB b-1)) := by
  obtain ⟨_,_,e⟩ := a.split
  intro r
  obtain ⟨_,q⟩ := starts_L r
  simp [e,face,pt] at q

theorem escape :
    ∃ U h b V, Back U h b V ∧ (∀ g k,¬Level k g (slotB b) (V.drop (slotB b-1))) ∧
      ∀ m,Calls (run V (slotB b) (V.length+1) [] (count m)) (Stages.startTape 2) := by
  obtain ⟨U,h,b,e⟩ := inhabited_cut
  obtain ⟨V,r⟩ := (to_root e 0).1
  exact ⟨_,_,_,_,r,outside_all r,r.path⟩

#print axioms jump_branch
#print axioms entry_eq
#print axioms enter_branch
#print axioms enter_iff
#print axioms to_root
#print axioms root_iff
#print axioms Back.fit
#print axioms open_iff
#print axioms higher_open
#print axioms Back.path
#print axioms Back.split
#print axioms starts_L
#print axioms outside_all
#print axioms escape
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest
