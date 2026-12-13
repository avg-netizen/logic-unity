import LogicUnity.Lanes.AstraA7.OrbitModel
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {f g : ℕ → ℕ}

structure Deck where
  M : Model
  x : Index
  h : ℕ
  b : ℕ
  c : ℕ
  hh : M.top x<h
  hb : h<b
  bc : b<c

inductive Site
  | start
  | up (d : Deck)

def Site.h : Site → ℕ | .start => 0 | .up d => d.h
def Site.b : Site → ℕ | .start => 1 | .up d => d.b
def Site.c : Site → ℕ | .start => 2 | .up d => d.c
theorem Site.ord (l : Site) : l.h<l.b ∧ l.b<l.c ∧ 2≤l.c := by
  cases l with
  | start => decide
  | up d => exact ⟨d.hb,d.bc,(((d.M.high _).trans_lt d.hh).trans (d.hb.trans d.bc)).le⟩

def Site.real : Site → Pat → Prop
  | .start, _ => True
  | .up d, V => ∃ U D, d.M.real d.x U ∧ U.length+1=d.b ∧ d.b+D.length=d.c ∧
      Block d.M.world d.x d.h d.b D ∧ U++D <+: V

def Prior : Site → Site → (ℕ → ℕ) → Prop
  | .start, _, _ => True
  | .up _, .start, _ => False
  | .up d, .up e, f => ∃ x, d.M.mor d.x x f ∧ View d.M.world x e.M.world e.x

structure Across (l m : Site) (f : ℕ → ℕ) : Prop where
  prev : Prior l m f
  h : f l.h=m.h
  b : f l.b=m.b
  c : f l.c=m.c

variable {l o p' : Site} {d e : Deck}

theorem Across.comp (a : Across l o f) (r : Across o p' g) : Across l p' (g ∘ f) := by
  refine ⟨?_,by simp [a.h,r.h],by simp [a.b,r.b],by simp [a.c,r.c]⟩
  have s := a.prev
  have t := r.prev
  cases l with
  | start => trivial
  | up d =>
    cases o with
    | start => exact False.elim s
    | up e =>
      cases p' with
      | start => exact False.elim t
      | up k =>
        obtain ⟨x,i,j⟩ := s
        obtain ⟨y,u,v⟩ := t
        obtain ⟨z,m,n⟩ := j.back (f:=g) (y':=y) (show e.M.world.mor e.x y g from u)
        exact ⟨z,d.M.comp i m,n.trans v⟩

theorem Across.fixed (l : Site) (t : ∀ x,x≤l.c → f x=x) : Across l l f := by
  obtain ⟨a,b,_⟩ := l.ord
  refine ⟨?_,t _ (by omega),t _ b.le,t _ le_rfl⟩
  cases l with
  | start => trivial
  | up d =>
    exact ⟨d.x,d.M.fix fun _ u=>t _ (u.trans (d.hh.trans (d.hb.trans d.bc)).le),View.refl _ _⟩

def arena : World where
  Ctx := Site
  top := Site.c
  real := Site.real
  mor := Across
  high := fun l=>l.ord.2.2
  fix := Across.fixed _
  comp := Across.comp

theorem arena_per : Persistent arena := by
  intro l U V a p
  change Site at l
  cases l with
  | start => trivial
  | up d =>
    obtain ⟨_,_,r,s,t,u,v⟩ := a
    exact ⟨_,_,r,s,t,u,v.trans p⟩

theorem prior_view (d : Deck) : View d.M.world d.x arena (Site.up d) := by
  let R : Index → Site → Prop := fun x l=>∃ e, l=.up e ∧ View d.M.world x e.M.world e.x
  refine ⟨R,⟨?_,?_,?_⟩,d,rfl,.refl _ _⟩
  · rintro x _ ⟨e,rfl,a⟩
    exact a.size.trans (e.hh.trans (e.hb.trans e.bc)).le
  · rintro x _ U ⟨e,rfl,a⟩ ⟨Y,D,r,_,_,_,p⟩
    exact a.real (e.M.per _ _ _ r ((List.prefix_append ..).trans p))
  rintro x _ l f ⟨e,rfl,a⟩ b
  change Site at l
  have z := (show Across (.up e) l f from b).prev
  cases l with
  | start => exact False.elim z
  | up k =>
    obtain ⟨y,u,t⟩ := z
    obtain ⟨r,i,j⟩ := a.back (y':=y) (f:=f) (show e.M.world.mor e.x y f from u)
    exact ⟨r,i,k,rfl,j.trans t⟩

theorem site_free (l : Site) :
    ∀ a,l.h<a → a<l.b → 2<a ∧ ∀ f : ℕ → ℕ,(∀ u,u≠a → f u=u) → arena.mor l l f := by
  cases l with
  | start => intro a h t; change a<1 at t;change 0<a at h;omega
  | up d =>
    intro a ha ab
    change d.h<a at ha
    change a<d.b at ab
    have := d.hh
    have := d.bc
    refine ⟨(d.M.high _).trans_lt (d.hh.trans ha),fun f t=>
      ⟨⟨d.x,d.M.fix fun _ u=>t _ (by omega),View.refl _ _⟩,?_,?_,?_⟩⟩
    all_goals simp only [Site.h,Site.b,Site.c];exact t _ (by omega)

#print axioms Site.ord
#print axioms Across.comp
#print axioms Across.fixed
#print axioms arena_per
#print axioms prior_view
#print axioms site_free
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
