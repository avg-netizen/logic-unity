import LogicUnity.Lanes.AstraA7.Parents
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}

namespace Tower.Stack

abbrev Words := List Word
variable {g : ℕ} {L S : Words}

inductive Less : Words → Words → Prop
  | pop {S : Words} : Less S ([]::S)
  | copies {S : Words} {v w : Word} (k : ℕ) : Short v w →
      Less (List.replicate k v++S) (w::S)

theorem cons_acc (a : Acc Short w) (s : Acc Less S) : Acc Less (w::S) := by
  induction a generalizing S with
  | intro w _ ih =>
    refine .intro _ ?_
    intro T e
    generalize eq : w::S=z at e
    cases e with
    | pop => cases eq;exact s
    | @copies T v u k r =>
      cases eq
      induction k with
      | zero => exact s
      | succ k rec =>
        rw [List.replicate_succ,List.cons_append]
        exact ih _ r rec

def stack (g b : ℕ) : Words → Pat
  | [] => chunk g b [key]
  | w::S => let D := stack g b S; D++chunk b (b+D.length) w

def Good (S : Words) := ∀ w∈S, Local 3 w

theorem Good.tail (s : Good (w::S)) : Good S := fun _ a=>s _ (List.mem_cons_of_mem _ a)

theorem Good.head (s : Good (w::S)) : Local 3 w := s _ (List.mem_cons_self ..)

theorem stack_acc (s : Good S) : Acc Less S := by
  induction S with
  | nil => exact .intro _ fun _ e=>by cases e
  | cons w S ih => exact cons_acc (Saved.accessible (s.head.legal le_rfl)) (ih s.tail)

theorem stack_wide (g b S) : 4≤(stack g b S).length := by
  induction S with
  | nil => simp [stack]
  | cons w S ih => simp only [stack,List.length_append];omega

theorem stack_level (g b) (s : Good S) : Level 1 g b (stack g b S) := by
  induction S with
  | nil => exact .leaf (by simp [Legal,key,legal,slot])
  | cons w S ih => exact .child (ih s.tail) (.leaf (s.head.legal le_rfl))

theorem stack_shift (hg : 3<g) (gb : g<b) (s : Good S) (d : ℕ) :
    (stack g b S).map (mapRow (sh b d))=stack g (b+d) S := by
  have fix (x) (u : x≤3) : sh b d x=x := if_pos (by omega)
  induction S with
  | nil =>
    exact whole (k:=d) (h:=g) (b:=b) (w:=[key]) (by simp [Legal,key,legal,slot])
      fix (show sh b d g=g from if_pos gb) (fun _ hx=>if_neg (not_lt.mpr hx))
  | cons w S ih =>
    have len : (stack g (b+d) S).length=(stack g b S).length := by
      rw [←ih s.tail,List.length_map]
    simp only [stack,List.map_append,ih s.tail,len]
    rw [whole (h:=b) (b:=b+(stack g b S).length) (k:=d) (s.head.legal le_rfl)
      fix (show sh b d b=b+d from if_neg (by omega)) (fun _ hx=>if_neg (by omega)),
      show b+(stack g b S).length+d=b+d+(stack g b S).length by omega]

theorem stack_copies (hb : 3<b) (a : b+(stack g b S).length=h)
    (s : Local 3 w) (k : ℕ) :
    stack g b (List.replicate k w++S)=stack g b S++copies h (chunk b h w) k := by
  have lt : b<h := by have := stack_wide g b S;omega
  induction k with
  | zero => simp [RawTransientClosure.copies]
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,stack,ih,RawTransientClosure.copies,←List.append_assoc]
    rw [whole (h:=b) (b:=h) (f:=sh h ((chunk b h w).length*k)) (k:=(chunk b h w).length*k)
      (s.legal le_rfl) (by intros;unfold sh;split <;> omega)
      (if_pos lt) (fun _ hx=>if_neg (not_lt.mpr hx))]
    simp only [List.length_append,copies_len,←Nat.add_assoc,a]

structure Point where
  U : Pat
  g : ℕ
  b : ℕ
  S : Words
  w : Word

def view (x : Point) : Tower.State := ⟨x.U,x.b,stack x.g x.b x.S,x.w⟩
def printAt (x : Point) := Tower.tape (view x)

structure Fit (x : Point) : Prop where
  pos : 3<x.g
  lt : x.g<x.b
  good : Good x.S
  t : Tower.fits (view x)

variable {x y : Point}

def Falls (y x : Point) :=
  Less y.S x.S ∨ (y.S=x.S ∧ Short (control (view y)) (control (view x)))

inductive Move : Point → Point → Prop
  | parent {x y : Point} : Fit y → Falls y x → Tower.Down (view y) (view x) → Move y x
  | sibling {x y : Point} {i j : Config} : Fit y → Falls y x → OK i → Next j i →
      code i=printAt x → code j=printAt y → Move y x

theorem post (e : Move y x) : Fit y ∧ Falls y x := by
  cases e <;> exact ⟨by assumption,by assumption⟩

theorem forward (f : Fit x) (e : Move y x) (r : Ranked (printAt x)) : Ranked (printAt y) := by
  cases e with
  | parent _ _ d => exact Tower.forward f.t d r
  | sibling _ _ t d a b => rw [←b];exact Saved.forward t d (a.symm ▸ r)

theorem accessible (f : Fit x) : Acc Move x := by
  suffices ∀ S,Acc Less S → ∀ z : Point,z.S=S → Fit z → Acc Move z from
    this _ (stack_acc f.good) x rfl f
  intro S s
  induction s with
  | intro S _ outer =>
    suffices ∀ w,Acc Short w → ∀ z : Point,z.S=S → Fit z → control (view z)=w → Acc Move z from
      fun z e g=>this _ (control_acc g.t) z e g rfl
    intro w a
    induction a with
    | intro w _ ih =>
      rintro z e g rfl
      refine .intro _ fun y r=>?_
      obtain ⟨h,q|⟨q,t⟩⟩ := post r
      · exact outer _ (e ▸ q) _ rfl h
      exact ih _ t _ (q.trans e) h rfl

def here (U : Pat) (g b : ℕ) (S : Words) (w : Word) : Config :=
  ⟨U++stack g b S,b,b+(stack g b S).length,w⟩

theorem here_eq (U g b S w) :
    code (here U g b S w)=printAt ⟨U,g,b,w::S,[]⟩ := by
  simp [code,here,printAt,view,tape,render,block,stack,arg,showAt,List.append_assoc]

theorem here_ok (f : Fit ⟨U,g,b,w::S,[]⟩) : OK (here U g b S w) := by
  have p : 3<g := f.pos
  have l : g<b := f.lt
  have u : U.length+1=b := f.t.atU
  have := stack_wide g b S
  have s : Good (w::S) := f.good
  have eq := here_eq U g b S w
  exact ⟨by change 3<b;omega,by change b<b+_;omega,
    by change (U++stack g b S).length+1=b+_;rw [List.length_append];omega,
    s.head.legal le_rfl,by change Valid (code (here U g b S w));rw [eq];exact f.t.v,
    by change Stable (code (here U g b S w));rw [eq];exact f.t.s⟩


theorem sibling_step (f : Fit ⟨U,g,b,(w++[l])::S,[]⟩) (m : ℕ) :
    let x := here U g b S (w++[l])
    let y := child x.U x.h x.b w l m
    ∃ z,Move z ⟨U,g,b,(w++[l])::S,[]⟩ ∧ code y=printAt z ∧ z.g=g ∧ z.U=U := by
  intro x y
  have hg : 3<g := f.pos
  have gb : g<b := f.lt
  have a : U.length+1=b := f.t.atU
  have s : Good ((w++[l])::S) := f.good
  have u := s.head l (List.mem_append_right _ (List.mem_singleton_self _))
  have fx : OK x := here_ok f
  have nx : Next y x := .apply (w:=w) (l:=l) m
    ((s.head.legal le_rfl) _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have fy := fx.step nx
  have z : Short y.w (w++[l]) := shorter nx
  suffices ∃ k, Local 3 y.w ∧ code y=printAt ⟨U,g,b,List.replicate k y.w++S,[]⟩ by
    obtain ⟨k,t,r⟩ := this
    let Z := Point.mk U g b (List.replicate k y.w++S) []
    have good : Good Z.S := by
      intro i hi
      rcases List.mem_append.mp hi with h|h
      · obtain ⟨_,rfl⟩ := List.mem_replicate.mp h
        exact t
      exact s.tail _ h
    have fit : Fit Z := by
      have v : Valid (printAt Z) := r ▸ (show Valid (code y) from fy.v)
      have w' : Stable (printAt Z) := r ▸ (show Stable (code y) from fy.s)
      exact ⟨hg,gb,good,by
        exact ⟨by change 3<b;omega,(stack_level g b good).wide,a,
          by change Local _ [];simp [Local],v,w'⟩⟩
    exact ⟨Z,.sibling fit (.inl (.copies k z)) fx nx (here_eq ..) r,r,rfl,rfl⟩
  unfold y x
  cases l with
  | root => exact False.elim u
  | pair q p =>
    have hp := u.2.2
    simp only [child,if_neg (show p≠4 by omega)]
    exact ⟨1,s.head.left.put_ok hp u.2.1,here_eq ..⟩
  | ptr p =>
    rcases u with rfl|hp
    · refine ⟨count m+1,s.head.left,?_⟩
      let D := stack g b S
      let c := b+D.length
      change showAt (saved (U++D) b c w m) b (last c w m) w =
        printAt ⟨U,g,b,List.replicate (count m+1) w++S,[]⟩
      rw [List.replicate_succ,List.cons_append,←here_eq]
      simp only [here,code,stack_copies (show 3<b by omega) rfl s.head.left,saved,last,
        List.length_append,copies_len,clen,c,D,List.append_assoc,Nat.add_assoc]
    simp only [child,if_neg (show p≠4 by omega)]
    exact ⟨1,s.head.left.rep_ok hp m,here_eq ..⟩

theorem parent_step (f : Fit ⟨U,g,b,S,w++[l]⟩) (m : ℕ) :
    ∃ y, Move y ⟨U,g,b,S,w++[l]⟩ ∧ view y=go U b (stack g b S) w l m ∧ y.g=g := by
  let D := stack g b S
  let z := go U b D w l m
  have hg : 3<g := f.pos
  have gb : g<b := f.lt
  have a : Tower.Ready U b D (w++[l]) := f.t
  have nx : Tower.Down z ⟨U,b,D,w++[l]⟩ :=
    .step m (a.letters _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have good : Good S := f.good
  have e : z.D=stack g z.b S ∧ g<z.b := by
    unfold z
    cases l with
    | root => exact ⟨rfl,gb⟩
    | pair => exact ⟨rfl,gb⟩
    | ptr p =>
      simp only [go]
      split
      · exact ⟨stack_shift hg gb good _,by dsimp;omega⟩
      exact ⟨rfl,gb⟩
  let y := Point.mk z.U g z.b S z.w
  have eq : view y=z := by simp [view,y,←e.1]
  have r : Tower.Down (view y) (view ⟨U,g,b,S,w++[l]⟩) := eq.symm ▸ nx
  have t : Fit y := ⟨hg,e.2,good,f.t.step r⟩
  have same : z.D.length=D.length := by
    unfold z
    cases l <;> simp only [go]; try rfl
    split <;> simp [later]
  have s := decrease f.t r
  have fall : Falls y ⟨U,g,b,S,w++[l]⟩ := by
    right;refine ⟨rfl,s.resolve_left ?_ |>.2⟩
    rw [eq,same];exact Nat.lt_irrefl _
  exact ⟨y,.parent t fall r,eq,rfl⟩


def Exit (x : Point) := x.S=[] ∧ x.w=[]

theorem backward (f : Fit x) (stop : Exit x → Ranked (printAt x))
    (ih : ∀ y, Move y x → Ranked (printAt y)) : Ranked (printAt x) := by
  obtain ⟨U,g,b,S,w⟩ := x
  rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
  · cases S with
    | nil => exact stop ⟨rfl,rfl⟩
    | cons w S =>
      rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
      · let D := stack g b S
        have s : Good ([]::S) := f.good
        have hd : 3≤D.length := (stack_level g b s.tail).wide
        have eq : stack g b ([]::S)=D++childBody b D := by simp [stack,D,chunk,arg,childBody]
        have p : Tower.Ready U b (D++childBody b D) [] := by rw [←eq];exact f.t
        change Ranked (render U b (stack g b ([]::S)) [])
        rw [eq]
        apply (peel p hd).iff_rank.mpr
        intro m
        let y := Point.mk U g b S (give D m)
        have d : Tower.Down (view y) (view ⟨U,g,b,[]::S,[]⟩) := by
          simp only [view,eq];exact .peel m hd
        have t : Fit y := ⟨f.pos,f.lt,s.tail,f.t.step d⟩
        exact ih _ (.parent t (.inl .pop) d)
      rw [←here_eq]
      apply (reflect (here_ok f) (w:=w) (l:=l)).iff_rank.mpr
      intro m
      obtain ⟨y,r,e,_⟩ := sibling_step f m
      rw [e];exact ih y r
  apply (Tower.step f.t (w:=w) (l:=l)).iff_rank.mpr
  intro m
  obtain ⟨y,r,e,_⟩ := parent_step f m
  erw [←e];exact ih y r

theorem stack_iff (f : Fit x) :
    Ranked (printAt x) ↔ ∀ y,Relation.ReflTransGen Move y x → Exit y →
      Ranked (showAt y.U y.g y.b [key]) := by
  have end_eq (z : Point) (e : Exit z) : printAt z=showAt z.U z.g z.b [key] := by
    simp [printAt,view,tape,render,block,e.1,e.2,stack,arg,showAt]
  constructor
  · intro a y r e
    rw [←end_eq y e]
    clear e
    suffices Fit y ∧ Ranked (printAt y) from this.2
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨f,a⟩
    | head d _ ih => exact ⟨(post d).1,forward ih.1 d ih.2⟩
  intro s
  induction accessible f with
  | intro x _ ih =>
    apply backward f
    · intro e;rw [end_eq x e];exact s _ .refl e
    exact fun y d=>ih _ d (post d).1 (fun z r=>s z (.tail r d))

theorem flatten {D : Pat} (c : Core g b D) :
    ∃ S,Good S ∧ stack g b S=D := by
  induction c with
  | first => exact ⟨[],by simp [Good],rfl⟩
  | @add A w _ s _ ih =>
    obtain ⟨S,t,rfl⟩ := ih
    refine ⟨w::S,?_,rfl⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|u
    · exact s
    exact t _ u

def Start (x : Point) := Fit x ∧ x.w=[] ∧
    ∃ y,Final y ∧ printAt x=y.U++y.D

def ReturnTest := ∀ x,Start x → ∀ y,Relation.ReflTransGen Move y x → Exit y →
    Ranked (showAt y.U y.g y.b [key])

theorem load {X : Tower.State} (r : Final X) : ∃ x,Start x ∧ printAt x=X.U++X.D := by
  have eq := exit_eq r.choose_spec.choose_spec.choose_spec.2.2
  have f : fits X := by
    obtain ⟨z,m,k,t,p,ex⟩ := r
    clear eq ex
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact (initial t m k).1
    | head d _ ih => exact ih.step d
  have z : ∃ g,3<g ∧ g<X.b ∧ Core g X.b X.D := by
    obtain ⟨z,m,k,t,p,e⟩ := r
    exact (core_exit t m k p e).1
  obtain ⟨g,hg,gb,c⟩ := z
  obtain ⟨S,u,a⟩ := flatten c
  let x := Point.mk X.U g X.b S []
  have e : Tower.Exit X := by obtain ⟨_,_,_,_,_,e⟩ := r;exact e
  have q : view x=X := by simp [view,x,a,←e.1]
  have m : printAt x=X.U++X.D := by rw [printAt,q,eq]
  exact ⟨x,⟨⟨hg,gb,u,by rw [q];exact f⟩,rfl,X,r,m⟩,m⟩

theorem return_iff : DonorTest ↔ ReturnTest := by
  constructor
  · rintro h x ⟨f,_,y,r,e⟩
    apply (stack_iff f).mp
    rw [e];exact h y r
  intro s y r
  obtain ⟨x,a,e⟩ := load r
  rw [←e];exact (stack_iff a.1).mpr (s _ a)

theorem four_return : FourTest ↔ ReturnTest := four_donor.trans return_iff

theorem k2_return : Ranked (Stages.startTape 2) ↔ ReturnTest := four_iff.trans four_return

theorem return_bo (t : ReturnTest) : Ranked AstraA.Named.bo := donor_bo (return_iff.mpr t)

#print axioms cons_acc
#print axioms Good.tail
#print axioms Good.head
#print axioms stack_acc
#print axioms stack_wide
#print axioms stack_level
#print axioms stack_shift
#print axioms stack_copies
#print axioms post
#print axioms forward
#print axioms accessible
#print axioms here_eq
#print axioms here_ok
#print axioms sibling_step
#print axioms parent_step
#print axioms backward
#print axioms stack_iff
#print axioms flatten
#print axioms load
#print axioms return_iff
#print axioms four_return
#print axioms k2_return
#print axioms return_bo
end Tower.Stack
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
