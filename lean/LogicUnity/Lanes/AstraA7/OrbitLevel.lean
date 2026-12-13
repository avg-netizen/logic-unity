import LogicUnity.Lanes.AstraA7.OrbitFace
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}
variable {w : World} {x : w.Ctx}
/-- New level whose receiver already acts in the preceding world. -/
structure Level (w : World) where
  prev : w.Ctx
  h : ℕ
  b : ℕ
  c : ℕ
  hh : w.top prev<h
  hb : h<b
  bc : b<c

def Level.real (l : Level w) (V : Pat) :=
  ∃ U D, w.real l.prev U ∧ U.length+1=l.b ∧ l.b+D.length=l.c ∧
    Block w l.prev l.h l.b D ∧ U++D <+: V

def World.push (w : World) : World where
  Ctx := Level w
  top l := l.c
  real := Level.real
  mor x y f := w.mor x.prev y.prev f ∧ f x.h=y.h ∧ f x.b=y.b ∧ f x.c=y.c
  high l := by have := w.high l.prev;have := l.hh;have := l.hb;have := l.bc;omega
  fix := by
    intro l f eq
    have := l.hh;have := l.hb;have := l.bc
    exact ⟨w.fix (fun _ u=>eq _ (by omega)),eq _ (by omega),eq _ (by omega),eq _ le_rfl⟩
  comp := by
    rintro l m n f g ⟨r,i,j,k⟩ ⟨s,a,b,c⟩
    exact ⟨w.comp r s,by simp [i,a],by simp [j,b],by simp [k,c]⟩


theorem here (per : Persistent w) (l : Level w) : View w l.prev w.push l := by
  refine ⟨fun x (m : Level w)=>x=m.prev,⟨?_,?_,?_⟩,rfl⟩
  · rintro _ m rfl
    change Level w at m
    exact (m.hh.trans (m.hb.trans m.bc)).le
  · rintro _ _ _ rfl ⟨_,_,r,_,_,_,p⟩
    exact per _ _ _ r ((List.prefix_append ..).trans p)
  rintro _ _ z _ rfl a
  change Level w at z
  exact ⟨z.prev,a.1,rfl⟩

/-- The crossing reads a block in the earlier world. Its answer,
redirected to the interior aim, also acts in the extended world. -/
theorem read_level (per : Persistent w) (l : Level w) (ci : l.c< i) (ij : i<j) :
    Red w.push l i j [pointRow l.h l.b l.c i j] := by
  apply Red.step
  rintro V ⟨U,D,_,ad,eq,q,p⟩ _ v s
  have hh := l.hh
  have hb := l.hb
  have bc := l.bc
  have br := point_copy (q.get hh hb).1 ((w.high _).trans_lt hh) hb ad eq p v s
  have d := (here per l).block (acted q hh hb (by omega) ij)
  exact single _ br fun _=>⟨_,rfl,d⟩

theorem node (per : Persistent w) (l : Level w) (i j) :
    Block w.push l i j [pointRow l.h l.b l.c i j] := by
  refine ⟨by simp,?_⟩
  intro m f a
  change Level w at m
  have u : m.c<f i := a.pos
  have v := a.lt
  have r := a.rel
  change w.mor l.prev m.prev f ∧ f l.h=m.h ∧ f l.b=m.b ∧ f l.c=m.c at r
  rw [show tr f [pointRow l.h l.b l.c i j]=[pointRow m.h m.b m.c (f i) (f j)] by
    simp [tr,pointRow,mapRow,a.add,r.2.1,r.2.2.1,r.2.2.2]]
  have := m.hb;have := m.bc
  exact ⟨by simp [Clear,pointRow,suitable];omega,read_level per m u v⟩

theorem free_level (l : Level w) :
    ∀ a,l.h<a → a<l.b → 2<a ∧ ∀ f : ℕ → ℕ,(∀ u,u≠a → f u=u) → w.push.mor l l f := by
  intro a ha ab
  have := l.bc
  exact ⟨(free_above l.hh _ a ha ab).1,fun f e=>
    ⟨(free_above l.hh _ a ha ab).2 f e,e _ (by omega),e _ (by omega),e _ (by omega)⟩⟩


#print axioms here
#print axioms read_level
#print axioms node
#print axioms free_level
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
