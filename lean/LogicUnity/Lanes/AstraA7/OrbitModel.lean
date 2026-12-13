import LogicUnity.Lanes.AstraA7.OrbitView
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

abbrev Index := List (ℕ × ℕ × Pat)

structure Model where
  top : Index → ℕ
  real : Index → Pat → Prop
  mor : Index → Index → (ℕ → ℕ) → Prop
  high : ∀ x,2≤top x
  fix : ∀ {x f},(∀ u,u≤top x → f u=u) → mor x x f
  comp : ∀ {x y z f g},mor x y f → mor y z g → mor x z (g ∘ f)
  per : ∀ x U V,real x U → U <+: V → real x V

def Model.world (m : Model) : World :=
  ⟨Index,m.top,m.real,m.mor,m.high,m.fix,m.comp⟩

variable {w : World} {x : w.Ctx}

def Bad (w : World) (x : w.Ctx) (h b : ℕ) (D : Pat) (y : w.Ctx) :=
  ∃ f, Map w x y h b f ∧ ¬(Clear (f h) (f b) (tr f D) ∧ Red w y (f h) (f b) (tr f D))

open Classical in
noncomputable def pick (w : World) (x : w.Ctx) (h b : ℕ) (D : Pat) :=
  if t : ∃ y,Bad w x h b D y then t.choose else x

noncomputable def visit (w : World) (x : w.Ctx) : Index → w.Ctx
  | [] => x
  | (h,b,D)::p => pick w (visit w x p) h b D

/-- One child for every failed mobility test at a visited context. -/
noncomputable def sample (per : Persistent w) (x : w.Ctx) : Model where
  top p := w.top (visit w x p)
  real p := w.real (visit w x p)
  mor p q := w.mor (visit w x p) (visit w x q)
  high _ := w.high _
  fix := w.fix
  comp := w.comp
  per _ := per _

theorem visit_view (per : Persistent w) (x : w.Ctx) (p : Index) :
    View w (visit w x p) (sample per x).world p := by
  refine ⟨fun y q=>y=visit w x q,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ _ rfl;exact le_rfl
  · rintro _ _ _ rfl h;exact h
  rintro _ _ q _ rfl a;exact ⟨visit w x q,a,rfl⟩

def Original (per : Persistent w) (x : w.Ctx) : Check (sample per x).world :=
  fun p=>Red w (visit w x p)

theorem reflect_moves {per : Persistent w} {p : Index}
    (q : Moves (sample per x).world (Original per x) p h b D) :
    Block w (visit w x p) h b D := by
  refine ⟨q.1,fun y f a=>?_⟩
  by_contra no
  have t : ∃ z,Bad w (visit w x p) h b D z := ⟨y,f,a,no⟩
  have r : Bad w (visit w x p) h b D (visit w x ((h,b,D)::p)) := by
    rw [visit,pick,dif_pos t];exact t.choose_spec
  obtain ⟨g,r,e⟩ := r
  exact e (q.2 ((h,b,D)::p) g ⟨r.toTail,r.rel,r.pos,r.lt⟩)

theorem original_rules (per : Persistent w) (x : w.Ctx) :
    Rules (sample per x).world (Original per x) := by
  constructor
  · exact fun _ _ _ _ r=>r.1 _ _ _
  intro p h b D e
  apply Red.step
  intro U ctx ad l s
  obtain ⟨q,t,k⟩ := e _ ctx ad l s
  refine ⟨_,t,fun m=>?_⟩
  obtain ⟨_,_,r,d⟩ := k m
  exact ⟨_,_,r,reflect_moves d⟩

theorem reflect_red (per : Persistent w) (x : w.Ctx)
    (q : Red (sample per x).world [] h b D) : Red w x h b D :=
  q _ (original_rules per x)

#print axioms visit_view
#print axioms reflect_moves
#print axioms original_rules
#print axioms reflect_red
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
