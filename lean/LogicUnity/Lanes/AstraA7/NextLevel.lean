import LogicUnity.Lanes.AstraA7.Stacks
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}

namespace Tower
variable {D : Pat} {g : ℕ} {x y : State}

theorem up (U b D w l m) : U <+: (go U b D w l m).U := by
  cases l <;> simp only [go] <;> try simp
  split <;> simp [earlier]

theorem save_prefix (e : Route y x) : x.U <+: y.U := by
  induction e using Relation.ReflTransGen.head_induction_on with
  | refl => simp
  | head d _ ih =>
    apply ih.trans
    cases d with
    | step => exact up ..
    | peel => simp

theorem keep (d : ℕ) (w : Word) (q p m) :
    w <+: rep d w p m ∧ w <+: put d w q p := by
  constructor
  · obtain ⟨T,t⟩ := RawPairWords.blocks_head p (w.drop (p-(d+4))) (count m)
    exact ⟨T,by simp only [rep,←count_eq,t,←List.append_assoc,List.take_append_drop]⟩
  unfold put; dsimp only;split <;> simp

theorem opens (f : fits x) (e : x.w=.ptr 4 :: w) :
    ∃ y, Route y x ∧ Exit y ∧ x.U++x.D <+: y.U := by
  induction accessible f generalizing w with
  | intro x _ ih =>
    obtain ⟨U,b,D,v⟩ := x
    change v=_ at e
    subst v
    rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
    · let t := go U b D [] (.ptr 4) 0
      have d : Down t ⟨U,b,D,[.ptr 4]⟩ := .step (w:=[]) (l:=.ptr 4) 0 (.inl rfl)
      obtain ⟨y,r,a⟩ := exists_exit (f.step d)
      have eq : U++D=t.U := by
        change U++D=U++copies b (block b D []) 1
        simp [copies_one,block,arg]
      exact ⟨y,.tail r d,a,eq.symm ▸ save_prefix r⟩
    let W := L.ptr 4::w
    change Ready U b D (W++[l]) at f
    have a := f.letters _ (List.mem_append_right _ (List.mem_singleton_self _))
    let z := go U b D W l 0
    have d : Down z ⟨U,b,D,W++[l]⟩ := .step 0 a
    by_cases h : l=.ptr 4
    · subst l
      obtain ⟨y,r,s⟩ := exists_exit (fits.step (x:=⟨U,b,D,W++[L.ptr 4]⟩) f d)
      refine ⟨y,.tail r d,s,List.IsPrefix.trans ?_ (save_prefix r)⟩
      change U++D <+: U++copies b (block b D W) 1
      rw [copies_one,block,←List.append_assoc];exact List.prefix_append ..
    have e : z.U=U ∧ z.D=D ∧ W <+: z.w := by
      unfold z
      cases l with
      | root => simp [go]
      | ptr p =>
        simp only [go,if_neg (show p≠4 by rintro rfl;contradiction)]
        exact ⟨trivial,trivial,(keep D.length W 0 p 0).1⟩
      | pair q p => exact ⟨rfl,rfl,(keep D.length W q p 0).2⟩
    obtain ⟨u,v,T,t⟩ := e
    obtain ⟨y,r,s,a⟩ := ih _ d (fits.step (x:=⟨U,b,D,W++[l]⟩) f d)
      (w:=w++T) t.symm
    rw [u,v] at a
    exact ⟨y,.tail r d,s,a⟩

namespace Stack
variable {X Y : Point}

theorem finish (f : Fit X) :
    ∃ Y,Relation.ReflTransGen Move Y X ∧ Exit Y ∧ X.U <+: Y.U ∧ Y.g=X.g := by
  induction accessible f with
  | intro X _ ih =>
    by_cases t : Exit X
    · exact ⟨X,.refl,t,by simp,rfl⟩
    have next : ∃ Y,Move Y X ∧ X.U <+: Y.U ∧ Y.g=X.g := by
      obtain ⟨U,g,b,S,w⟩ := X
      rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
      · cases S with
        | nil => exact (t ⟨rfl,rfl⟩).elim
        | cons w S =>
          rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
          · let D := stack g b S
            have s : Good ([]::S) := f.good
            have hd : 3≤D.length := (stack_level g b s.tail).wide
            have eq : stack g b ([]::S)=D++childBody b D := by simp [stack,D,chunk,arg,childBody]
            let y := Point.mk U g b S (give D 0)
            have d : Tower.Down (view y) (view ⟨U,g,b,[]::S,[]⟩) := by
              simp only [view,eq];exact .peel 0 hd
            have t : Fit y := ⟨f.pos,f.lt,s.tail,f.t.step d⟩
            exact ⟨y,.parent t (.inl .pop) d,by simp [y],rfl⟩
          obtain ⟨y,r,_,a,b⟩ := sibling_step f 0
          exact ⟨y,r,by simp [b],a⟩
      obtain ⟨y,r,a,g⟩ := parent_step f 0
      refine ⟨y,r,?_,g⟩
      change U <+: (view y).U
      rw [a];exact up ..
    obtain ⟨y,r,p,q⟩ := next
    obtain ⟨u,d,e,a,b⟩ := ih _ r (post r).1
    exact ⟨u,.tail d r,e,p.trans a,b.trans q⟩
end Stack


/-- In a one-level frame every translated root is anchored at the
outside parameter or at the leading address. -/
theorem low_heads (t : Level k h b D) (hk : k≤1) :
    ∀ r∈D, r.1.length=5 → hd r=h ∨ (k=1 ∧ hd r=b) := by
  have off {w : Word} (s : Legal w) {g b i : ℕ} (r) (hr : r∈arg g b i w)
      (len : r.1.length=5) : False := by
    have z := dry s _ hr
    simp [suitable,len] at z
  induction t with
  | @leaf k h b w s =>
    intro r hr l
    rcases List.mem_append.mp hr with u|u
    · simp [body] at u
      rcases u with rfl|rfl|rfl <;> simp [pt,face,row,hd] at l ⊢
    exact (off s r u l).elim
  | @child k h b D E _ _ ih j =>
    intro r hr l
    rcases List.mem_append.mp hr with u|u
    · exact ih hk _ u l
    rcases j (by omega) _ u l with e|e
    · exact .inr ⟨by omega,e⟩
    omega
  | @resume k h b D w a s ih =>
    intro r hr l
    rcases List.mem_append.mp hr with u|u
    · exact ih hk _ u l
    exact (off (s.legal a.wide) r u l).elim

def High (b : ℕ) (D : Pat) := ∃ r∈D,r.1.length=5 ∧ b<hd r

theorem High.excludes (e : High b D) (hg : g<b) (hk : k≤1) : ¬Level k g b D := by
  obtain ⟨r,hr,l,a⟩ := e
  intro t
  have := low_heads t hk _ hr l
  omega

variable {z : Config}

theorem donor_level (t : Second z) (m) :
    ∃ g,3<g ∧ g<z.h ∧ Level 1 g z.h (donor z m) ∧ ¬ Level 0 g z.h (donor z m) := by
  obtain ⟨g,hg,gb,a⟩ := second_stock t
  rw [join_layer t]
  refine ⟨g,hg,gb,a.level.bare_children _,?_⟩
  have := count_eq m
  have : 2≤2^(m+1) := Nat.le_self_pow (by omega) _
  obtain ⟨k,e⟩ : ∃ k,count m=k+1 := ⟨count m-1,by omega⟩
  rw [e,layer]
  intro u
  let D := layer z.h (z.U.drop (z.h-1)) k
  let c := z.h+D.length
  have r := low_heads u (by decide) (row z.h c (c+1) (c+2) .root)
    (List.mem_append_right _ (by simp [childBody,body,c,D])) rfl
  change z.h=g ∨ 0=1 ∧ z.h=z.h at r
  omega

def End (Y : Stack.Point) :=
  ∃ X, Stack.Start X ∧ Relation.ReflTransGen Stack.Move Y X ∧ Stack.Exit Y

theorem next_parent (t : Second z) :
    ∃ Y,End Y ∧ Y.g<z.h ∧ High Y.g (Y.U.drop (Y.g-1)) := by
  obtain ⟨g,hg,gb,c⟩ := second_stock t
  obtain ⟨a,r,e,p⟩ := opens (initial t 0 0).1 (w:=List.replicate (2^(0+1)) _) rfl
  have f : fits a := by
    clear e p
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact (initial t 0 0).1
    | head d _ ih => exact ih.step d
  obtain ⟨⟨lt,u⟩,_⟩ := core_fixed t 0 0 r e hg gb c
  obtain ⟨S,v,q⟩ := Stack.flatten u
  let X := Stack.Point.mk a.U g a.b S []
  have eq : Stack.view X=a := by simp [Stack.view,X,q,←e.1]
  have init : Stack.Start X :=
    ⟨⟨hg,lt,v,by rw [eq];exact f⟩,rfl,a,⟨z,0,0,t,r,e⟩,by rw [Stack.printAt,eq,exit_eq e]⟩
  obtain ⟨Y,d,s,w,y⟩ := Stack.finish init.1
  change Y.g=g at y
  refine ⟨Y,⟨X,init,d,s⟩,by omega,?_⟩
  have pre : baseOf z 0 <+: Y.U := by
    have q := p.trans w
    simpa [startAt,donor,X] using q
  have form : baseOf z 0=z.U++body z.h z.b := by
    change z.U++copies z.b (chunk z.h z.b []) 1=_
    simp [copies_one,chunk,arg]
  rw [form] at pre
  obtain ⟨T,ht⟩ := pre
  have := t.ok.atU
  have := t.ok.lt
  rw [←ht,List.append_assoc,List.drop_append_of_le_length (by omega)]
  exact ⟨row z.h z.b (z.b+1) (z.b+2) .root,List.mem_append_right _
    (List.mem_append_left _ (by simp [body])),rfl,by change Y.g<z.h;omega⟩


theorem End.ok {Y : Stack.Point} (t : End Y) :
    OK ⟨Y.U,Y.g,Y.b,[key]⟩ := by
  obtain ⟨X,h,r,e⟩ := t
  have f : Stack.Fit Y := by
    clear e
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp r with rfl|r
    · exact h.1
    obtain ⟨_,d,_⟩ := Relation.TransGen.head'_iff.mp r
    exact (Stack.post d).1
  have u := f.t.v
  have v := f.t.s
  have eq : Stack.printAt Y=showAt Y.U Y.g Y.b [key] := by
    simp [Stack.printAt,Stack.view,tape,render,block,e.1,e.2,Stack.stack,arg,showAt]
  change Valid (Stack.printAt Y) at u
  change Stable (Stack.printAt Y) at v
  rw [eq] at u v
  exact ⟨f.pos,f.lt,f.t.atU,by change Legal [key];simp [Legal,key,legal,slot],u,v⟩

def root (Y : Stack.Point) : Config := ⟨Y.U,Y.g,Y.b,[key]⟩

def Again (z : Config) :=
  ∃ Y m,End Y ∧ Saved.Route z (resumed (root Y) m) ∧ z.w=[.ptr 4]

def AgainTest := ∀ z, Again z → ∀ m k, Ranked (spill z m k)

theorem Again.ok (a : Again z) : OK z := by
  obtain ⟨Y,m,t,r,_⟩ := a
  exact (along ((resume (x:=root Y) t.ok rfl).2 m) r).1

theorem again_iff : Stack.ReturnTest ↔ AgainTest := by
  constructor
  · rintro s z ⟨Y,m,t,r,u⟩
    have a : Ranked (code (root Y)) := by
      obtain ⟨X,h,e,z⟩ := t
      exact s X h Y e z
    obtain ⟨b,c⟩ := resume (x:=root Y) t.ok rfl
    obtain ⟨f,g⟩ := along (c m) r
    exact (spill_iff f u).mp (g (b.iff_rank.mp a m))
  intro s X h Y e u
  have t : End Y := ⟨X,h,e,u⟩
  obtain ⟨b,c⟩ := resume (x:=root Y) t.ok rfl
  apply b.iff_rank.mpr
  intro m
  apply (singleton (c m) (l:=.ptr 4) rfl).2.mpr
  intro z r w
  exact (spill_iff (along (c m) r).1 w).mpr (s _ ⟨Y,m,t,r,w⟩)

theorem four_again : FourTest ↔ AgainTest := Stack.four_return.trans again_iff

theorem k2_again : Ranked (Stages.startTape 2) ↔ AgainTest := four_iff.trans four_again

theorem again_bo (a : AgainTest) : Ranked AstraA.Named.bo :=
  Stack.return_bo (again_iff.mpr a)

theorem local_save {x y : Config} (s : Local 3 x.w) (r : Saved.Route y x) :
    x.U <+: y.U ∧ x.h=y.h ∧ Local 3 y.w := by
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨by simp,rfl,s⟩
  | head d _ ih =>
    obtain ⟨p,q,u⟩ := ih
    cases d with
    | @apply U h b w l m t =>
      change Local 3 (w++[l]) at u
      have a := u l (List.mem_append_right _ (List.mem_singleton_self _))
      cases l with
      | root => exact False.elim a
      | ptr j =>
        rcases a with rfl|hj
        · exact ⟨p.trans (List.prefix_append ..),q,u.left⟩
        simp only [child,if_neg (show j≠4 by omega)]
        exact ⟨p,q,u.left.rep_ok hj m⟩
      | pair i j =>
        have hj := a.2.2
        simp only [child,if_neg (show j≠4 by omega)]
        exact ⟨p,q,u.left.put_ok hj a.2.1⟩

theorem deeper (t : Second z) :
    ∃ y,Again y ∧ y.h<z.h ∧ ∀ m,High y.h (donor y m) ∧
      ∀ g k,g<y.h → k≤1 → ¬Level k g y.h (donor y m) := by
  obtain ⟨Y,e,lt,h⟩ := next_parent t
  have f := (resume (x:=root Y) e.ok rfl).2 0
  obtain ⟨y,r,u⟩ := (singleton f (l:=.ptr 4) rfl).1
  have loc : Local 3 (resumed (root Y) 0).w := by
    intro l a
    rcases List.mem_cons.mp a with rfl|a
    · exact .inl rfl
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp a
    exact ⟨.inl rfl,by decide,le_rfl⟩
  obtain ⟨pre,eq,_⟩ := local_save loc r
  change Y.g=y.h at eq
  change Y.U <+: y.U at pre
  refine ⟨y,⟨Y,0,e,r,u⟩,by omega,fun m=>?_⟩
  have h' : High y.h (donor y m) := by
    have p : Y.U <+: baseOf y m := pre.trans (List.prefix_append ..)
    have a := e.ok.atU
    have b := e.ok.lt
    change Y.U.length+1=Y.b at a
    change Y.g<Y.b at b
    obtain ⟨V,q⟩ := p
    obtain ⟨i,hi,l,high⟩ := h
    rw [donor,←q,List.drop_append_of_le_length (by omega),←eq]
    exact ⟨i,List.mem_append_left _ hi,l,high⟩
  exact ⟨h',fun _ _ q u=>h'.excludes q u⟩

theorem hierarchy {a d : ℕ} (e : Seen ⟨U,d,a,[],1⟩) :
    ∃ z y, Second z ∧ Again y ∧ y.h<z.h ∧
      (∀ m, ∃ g,3<g ∧ g<z.h ∧ Level 1 g z.h (donor z m) ∧ ¬Level 0 g z.h (donor z m)) ∧
      (∀ m g k,g<y.h → k≤1 → ¬Level k g y.h (donor y m)) := by
  obtain ⟨z,s,_⟩ := spill_reached e
  obtain ⟨y,t,lt,h⟩ := deeper s
  exact ⟨z,y,s,t,lt,donor_level s,fun m=>(h m).2⟩


theorem again_start (e : Again z) (m k : ℕ) :
    fits (startAt z m k) ∧ tape (startAt z m k)=spill z m k :=
  initial_ptr e.ok (by obtain ⟨_,_,_,_,u⟩ := e;exact u) m k

def HigherTest := ∀ z,Again z → ∀ m k y, Route y (startAt z m k) → Exit y → Ranked (y.U++y.D)

theorem higher_iff : AgainTest ↔ HigherTest := by
  unfold AgainTest HigherTest
  refine forall_congr' fun z=>forall_congr' fun a=>forall_congr' fun m=>forall_congr' fun k=>?_
  obtain ⟨f,h⟩ := again_start a m k
  rw [←h,residual f]
  exact forall_congr' fun _=>forall_congr' fun _=>forall_congr' fun e=>by rw [exit_eq e]

theorem four_higher : FourTest ↔ HigherTest := four_again.trans higher_iff

theorem k2_higher : Ranked (Stages.startTape 2) ↔ HigherTest := four_iff.trans four_higher

theorem higher_bo (t : HigherTest) : Ranked AstraA.Named.bo := again_bo (higher_iff.mpr t)


#print axioms up
#print axioms save_prefix
#print axioms keep
#print axioms opens
#print axioms Stack.finish
#print axioms low_heads
#print axioms High.excludes
#print axioms donor_level
#print axioms next_parent
#print axioms End.ok
#print axioms Again.ok
#print axioms again_iff
#print axioms four_again
#print axioms k2_again
#print axioms again_bo
#print axioms local_save
#print axioms deeper
#print axioms hierarchy
#print axioms again_start
#print axioms higher_iff
#print axioms four_higher
#print axioms k2_higher
#print axioms higher_bo
end Tower
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
