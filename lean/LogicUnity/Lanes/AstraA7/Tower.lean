import LogicUnity.Lanes.AstraA7.Donor
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear StepR)
open RawReplicaSweep
variable {h b i j k p q n m : ℕ} {w v : Word} {l : L} {U Z : Pat}

namespace Tower
variable {D : Pat} {d : ℕ}

structure State where
  U : Pat
  b : ℕ
  D : Pat
  w : Word

def tape (x : State) := render x.U x.b x.D x.w
def fits (x : State) := Ready x.U x.b x.D x.w
def control (x : State) := word x.D.length x.w

def go (U : Pat) (b : ℕ) (D : Pat) (w : Word) (l : L) (m : ℕ) : State :=
  match l with
  | .root => ⟨U,b,D,w⟩
  | .ptr p => if p=4 then
      ⟨earlier U b D w m,b+offset D w m,later b D w m,w⟩
    else ⟨U,b,D,rep D.length w p m⟩
  | .pair q p => ⟨U,b,D,put D.length w q p⟩

def give (D : Pat) (m : ℕ) : Word :=
  .ptr 4 :: List.replicate (2^(m+1)) (.pair 4 (D.length+4))

def childBody (b : ℕ) (D : Pat) := body b (b+D.length)

inductive Down : State → State → Prop
  | step {U : Pat} {b : ℕ} {D : Pat} {w : Word} {l : L} (m : ℕ) :
    localL D.length l → Down (go U b D w l m) ⟨U,b,D,w++[l]⟩
  | peel {U : Pat} {b : ℕ} {D : Pat} (m : ℕ) : 3≤D.length →
    Down ⟨U,b,D,give D m⟩ ⟨U,b,D++childBody b D,[]⟩

variable {x y : State}

def Exit (x : State) : Prop :=
  x.w=[] ∧ ¬∃ D : Pat,3≤D.length ∧ x.D=D++childBody x.b D

theorem give_ok (D : Pat) (hd : 3≤D.length) (m) : Local D.length (give D m) := by
  intro l hl
  rcases List.mem_cons.mp hl with rfl|hl
  · exact .inl rfl
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
  exact ⟨.inl rfl,by omega,le_rfl⟩

theorem give_eq (U : Pat) (b : ℕ) (D : Pat) (m : ℕ) :
    render U b D (give D m)=run (U++D) b (b+D.length) [] (count m) := by
  have p : addr 3 b (D.length+4)=b+D.length := by unfold addr;split <;> omega
  have a := batch_arg 3 b 4 (D.length+4) (2^(m+1))
  rw [p] at a
  simp only [render,give,block,arg,letter,a,run,count_eq,List.append_assoc,List.singleton_append]
  rfl

theorem peel (f : Ready U b (D++childBody b D) []) (hd : 3≤D.length) :
    Branch (render U b (D++childBody b D) []) (fun m=>render U b D (give D m)) := by
  have eq : render U b (D++childBody b D) []=showAt (U++D) b (b+D.length) [] := by
    simp [render,block,arg,showAt,chunk,childBody,List.append_assoc]
  have ad := f.atU
  have r : Fit (U++D) b (b+D.length) [] :=
    ⟨f.pos,by omega,by simp;omega,by simp [Legal],eq ▸ f.v,eq ▸ f.s⟩
  simp only [give_eq,eq]
  exact open_root r

theorem step (f : Ready U b D (w++[l])) :
    Branch (render U b D (w++[l])) (fun m=>tape (go U b D w l m)) := by
  have e := f.letters _ (List.mem_append_right _ (List.mem_singleton_self _))
  cases l with
  | root => exact False.elim e
  | ptr p =>
    rcases e with rfl|hp
    · exact external f
    have := f.wide
    simpa only [tape,go,if_neg (show p≠4 by omega)] using internal f hp
  | pair q p => exact pair f e.2.2

theorem fits.step (f : fits x) (r : Down y x) : fits y := by
  cases r with
  | @peel U b D m hd =>
    obtain ⟨v,s⟩ := (peel f hd).post f.v f.s m
    exact ⟨f.pos,hd,f.atU,give_ok _ hd _,v,s⟩
  | @step U b D w l m u =>
    change Ready U b D (w++[l]) at f
    obtain ⟨v,s⟩ := (Tower.step f).post f.v f.s m
    have p := f.pos
    have a := f.atU
    have d := f.wide
    refine ⟨?_,?_,?_,?_,v,s⟩
    · cases l <;> simp only [go] <;> try trivial
      split <;> dsimp <;> omega
    · cases l <;> simp only [go] <;> try trivial
      split <;> simp [later,d]
    · cases l <;> simp only [go] <;> try trivial
      split <;> simp only [earlier,List.length_append,copies_len,block_length,offset] <;> omega
    cases l with
    | root => exact False.elim u
    | ptr p =>
      rcases u with rfl|hp
      · simpa [go,later] using f.letters.left
      simpa only [go,if_neg (show p≠4 by omega)] using f.letters.left.rep_ok hp m
    | pair q p => exact f.letters.left.put_ok u.2.2 u.2.1

theorem decrease (f : fits x) (r : Down y x) :
    y.D.length<x.D.length ∨ (y.D.length=x.D.length ∧ Short (control y) (control x)) := by
  cases r with
  | peel => left;simp [childBody,body]
  | @step U b D w l m u =>
    have d : 3≤D.length := f.wide
    have e : word D.length (w++[l])=word D.length w++[l] := by simp [word]
    right
    simp only [control,e]
    cases l with
    | root => exact False.elim u
    | ptr p =>
      rcases u with rfl|hp
      · simp only [go,if_true,later,List.length_map]
        exact ⟨trivial,pop_short _ _⟩
      simp only [go,if_neg (show p≠4 by omega),rep_eq d hp]
      exact ⟨trivial,repeat_short _ (by omega) _⟩
    | pair q p =>
      have hp := u.2.2
      simp only [go,put_eq d hp]
      exact ⟨trivial,attach_short _ _ (by omega)⟩

theorem control_acc (f : fits x) : Acc Short (control x) := by
  have good : RawPairWords.Good (pad++control x) := by
    apply RawPairWords.good_append.mpr
    refine ⟨by simp [RawPairWords.Good,pad,RawPairWords.GoodL],RawPairWords.good_append.mpr
      ⟨?_,(f.letters.legal f.wide).good⟩⟩
    intro l hl
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hl
    trivial
  suffices ∀ u, Acc StepR u → ∀ v, pad++v <+: u → Acc Short v from
    this _ (RawPairWords.good_accessible _ good) _ (by simp)
  intro u a
  induction a with
  | intro u _ ih =>
    rintro v ⟨t,rfl⟩
    rcases RawPairWords.nil_or_snoc t with rfl|⟨t,l,rfl⟩
    · rw [List.append_nil] at ih
      exact .intro _ fun _ ⟨_,e,p⟩=>ih _ e _ p
    obtain ⟨T,e⟩ := RawPairWords.step_extends (pad++v++t) l
    exact ih _ ⟨0,by rw [←List.append_assoc];exact e⟩ v ⟨t++T,by simp⟩

theorem accessible (f : fits x) : Acc Down x := by
  suffices ∀ n, ∀ z : State,z.D.length=n → fits z → Acc Down z from this _ _ rfl f
  intro n
  induction n using Nat.strong_induction_on with
  | h n outer =>
    suffices ∀ w,Acc Short w → ∀ z : State,z.D.length=n → fits z → control z=w → Acc Down z from
      fun z e g=>this _ (control_acc g) z e g rfl
    intro w a
    induction a with
    | intro w _ ih =>
      rintro z e g rfl
      refine .intro _ fun y r=>?_
      rcases decrease g r with q|⟨q,t⟩
      · exact outer _ (by omega) y rfl (g.step r)
      exact ih _ t y (q.trans e) (g.step r) rfl

theorem forward (f : fits x) (r : Down y x) (a : Ranked (tape x)) : Ranked (tape y) := by
  cases r with
  | step m _ => exact (step f).iff_rank.mp a m
  | peel m d => exact (peel f d).iff_rank.mp a m

theorem backward (f : fits x) (stop : Exit x → Ranked (tape x))
    (ih : ∀ y,Down y x → Ranked (tape y)) : Ranked (tape x) := by
  obtain ⟨U,b,D,w⟩ := x
  change Ready U b D w at f
  rcases RawPairWords.nil_or_snoc w with rfl|⟨w,l,rfl⟩
  · by_cases e : ∃ D' : Pat,3≤D'.length ∧ D=D'++childBody b D'
    · obtain ⟨D',hd,rfl⟩ := e
      exact (peel f hd).iff_rank.mpr fun m=>ih _ (.peel m hd)
    exact stop ⟨rfl,e⟩
  exact (step f).iff_rank.mpr fun m=>ih _ (.step m
    (f.letters _ (List.mem_append_right _ (List.mem_singleton_self _))))

abbrev Route := Relation.ReflTransGen Down

theorem residual (f : fits x) :
    Ranked (tape x) ↔ ∀ y,Route y x → Exit y → Ranked (tape y) := by
  constructor
  · intro a y r ex; clear ex
    suffices fits y ∧ Ranked (tape y) from this.2
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨f,a⟩
    | head d _ ih => exact ⟨ih.1.step d,forward ih.1 d ih.2⟩
  intro stop
  induction accessible f with
  | intro x _ ih =>
    exact backward f (fun h=>stop x .refl h)
      (fun y d=>ih y d (f.step d) (fun z r=>stop z (.tail r d)))

#print axioms give_ok
#print axioms give_eq
#print axioms peel
#print axioms step
#print axioms fits.step
#print axioms decrease
#print axioms control_acc
#print axioms accessible
#print axioms forward
#print axioms backward
#print axioms residual
end Tower
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved
