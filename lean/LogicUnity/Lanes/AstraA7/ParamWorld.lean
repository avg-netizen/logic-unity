import LogicUnity.Lanes.AstraA7.RepeatSeat
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

/-- Saved addresses can move while an interval is in use. The predicate
real describes the available histories at the new addresses. -/
structure World where
  Ctx : Type
  top : Ctx → ℕ
  real : Ctx → Pat → Prop
  mor : Ctx → Ctx → (ℕ → ℕ) → Prop
  high : ∀ x,3≤top x
  fix : ∀ {x f},(∀ u,u≤top x → f u=u) → mor x x f
  comp : ∀ {x y z f g},mor x y f → mor y z g → mor x z (g ∘ f)

variable {w : World} {x y z : w.Ctx}

structure Map (w : World) (x y : w.Ctx) (h b : ℕ) (f : ℕ → ℕ) : Prop extends Move b f where
  rel : w.mor x y f
  pos : w.top y<f h
  lt : f h<f b

theorem Map.comp (a : Map w x y h b f) (r : Map w y z (f h) (f b) g) :
    Map w x z h b (g ∘ f) := ⟨a.toMove.comp r.toMove,w.comp a.rel r.rel,r.pos,r.lt⟩

theorem Map.inner (a : Map w x y h b f) (bc : b<c) : Map w x y b c f :=
  ⟨a.after bc.le,a.rel,a.pos.trans a.lt,
    (At.inner (h:=h) ⟨a.toMove,(w.high _).trans_lt a.pos,a.lt⟩ bc).lt⟩

theorem Map.shift (hh : w.top x<h) (hb : h<b) (d) : Map w x x h b (sh b d) :=
  ⟨Move.shift (by have := w.high x;omega) _,w.fix (by intro u l;exact if_pos (by omega)),
    by simp [sh,hb,hh],by simp [sh,hb];omega⟩

def Clear (h b : ℕ) (D : Pat) :=
  ∀ r∈D, (∀ v∈r.1,v≤h ∨ b≤v) ∧ (suitable r.1=true → b≤gapHi r)

abbrev Check (w : World) := w.Ctx → ℕ → ℕ → Pat → Prop

def Moves (w : World) (A : Check w) (x : w.Ctx) (h b : ℕ) (D : Pat) :=
  0<D.length ∧ ∀ y f,Map w x y h b f →
    Clear (f h) (f b) (tr f D) ∧ A y (f h) (f b) (tr f D)

def Step (w : World) (A : Check w) (x : w.Ctx) (h b : ℕ) (D : Pat) :=
  ∀ U : Pat,w.real x U → U.length+1=b → Valid (U++D) → Stable (U++D) →
    ∃ q, Branch (U++D) q ∧ ∀ m,∃ E n, q m=U++copies b E (n+1) ∧ Moves w A x h b E

def Rules (w : World) (A : Check w) :=
  (∀ x h b,A x h b [pt h b]) ∧ ∀ x h b D,Step w A x h b D → A x h b D

def Red (w : World) (x : w.Ctx) (h b : ℕ) (D : Pat) :=
  ∀ A,Rules w A → A x h b D

abbrev Block (w : World) := Moves w (Red w)

variable {A : Check w}

theorem Red.step (q : Step w (Red w) x h b D) : Red w x h b D := by
  intro R a
  apply a.2
  intro U ctx ad v s
  obtain ⟨p,t,r⟩ := q _ ctx ad v s
  refine ⟨p,t,fun m=>?_⟩
  obtain ⟨E,n,e,l,g⟩ := r m
  exact ⟨E,n,e,l,fun y f z=>⟨(g y f z).1,(g y f z).2 R a⟩⟩

theorem Moves.map (q : Moves w A x h b D) (a : Map w x y h b f) :
    Moves w A y (f h) (f b) (tr f D) :=
  ⟨by simpa using q.1,fun z g k=>by rw [tr_comp];exact q.2 _ _ (a.comp k)⟩

theorem Moves.get (q : Moves w A x h b D) (hh : w.top x<h) (hb : h<b) :
    Clear h b D ∧ A x h b D := by
  have t := q.2 _ _ (Map.shift hh hb 0)
  rw [show sh b 0=id by funext u;simp [sh]] at t
  simpa using t

theorem Moves.slide (q : Moves w A x h b D) (hh : w.top x<h) (hb : h<b) (d) :
    Moves w A x h (b+d) (tr (sh b d) D) :=
  by simpa [sh,hb] using q.map (Map.shift hh hb d)

theorem single (q : ℕ → Pat) (a : Branch (U++D) q)
    (l : ∀ m,∃ E, q m=U++E ∧ Block w x h b E) :
    ∃ q, Branch (U++D) q ∧ ∀ m,∃ E n, q m=U++copies b E (n+1) ∧ Block w x h b E := by
  refine ⟨q,a,fun m=>?_⟩
  obtain ⟨E,e,z⟩ := l m
  exact ⟨E,0,by rw [copies_one,e],z⟩

#print axioms Map.comp
#print axioms Map.inner
#print axioms Map.shift
#print axioms Red.step
#print axioms Moves.map
#print axioms Moves.get
#print axioms Moves.slide
#print axioms single
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param

