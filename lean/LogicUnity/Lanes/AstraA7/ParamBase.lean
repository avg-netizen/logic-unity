import LogicUnity.Lanes.AstraA7.ParamPairs
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

def ground : World where
  Ctx := Unit
  top _ := 3
  real _ _ := True
  mor _ _ _ := True
  high _ := le_rfl
  fix _ := trivial
  comp _ _ := trivial

theorem ground_persistent : Persistent ground := fun _ _ _ _ _=>trivial

theorem ground_safe {A : Check ground} (q : Moves ground A () h b D)
    (hh : 3<h) (hb : h<b) : Safe h b D := by
  have e : Clear 3 h ([]++D) :=
    q.avoid hh hb (by simp [Clear]) le_rfl (by intro a ha _;exact ⟨ha,fun _ _=>trivial⟩)
  rw [List.nil_append] at e
  intro r m
  have k := (q.get hh hb).1 r m
  exact ⟨fun a ha=>by have := (e r m).1 a ha;have := k.1 a ha;omega,k.2⟩

theorem ground_live (q : Red ground () h b D) : Live h b D := by
  apply q (fun _=>Live)
  constructor
  · exact fun _ _ _=>Live.done _ _
  intro x h b D e
  cases x
  apply Live.step
  intro U ad v s
  obtain ⟨p,u,k⟩ := e U trivial ad v s
  refine ⟨_,u,fun m=>?_⟩
  obtain ⟨E,n,r,y⟩ := k m
  refine ⟨E,n,r,y.1,fun f a=>?_⟩
  have z : Map ground () () h b f := ⟨a.toMove,trivial,a.pos,a.lt⟩
  exact ⟨ground_safe (y.map z) a.pos a.lt,(y.2 _ _ z).2⟩

theorem ground_red (q : Live h b D) : Red ground () h b D := by
  apply q (Red ground ())
  constructor
  · exact fun _ _ _ r=>r.1 _ _ _
  intro h b D e
  apply Red.step
  intro U _ ad v s
  obtain ⟨p,u,k⟩ := e U ad v s
  refine ⟨_,u,fun m=>?_⟩
  obtain ⟨E,n,r,y⟩ := k m
  refine ⟨E,n,r,y.1,fun x f a=>?_⟩
  cases x
  have hi : 3<f h := a.pos
  obtain ⟨t,l⟩ := y.2 f ⟨a.toMove,hi,a.lt⟩
  exact ⟨fun r m=>⟨fun i e=>by have := (t r m).1 i e;omega,(t r m).2⟩,l⟩

theorem ground_block (q : Good h b D) : Block ground () h b D := by
  refine ⟨q.1,fun x f a=>?_⟩
  cases x
  have hi : 3<f h := a.pos
  obtain ⟨t,l⟩ := q.2 f ⟨a.toMove,hi,a.lt⟩
  exact ⟨fun r m=>⟨fun i e=>by have := (t r m).1 i e;omega,(t r m).2⟩,ground_red l⟩

theorem ground_acts (a : Acts ground P) (v : Valid P) : ActsOn P := by
  intro h b c
  refine ⟨(a () h b c).1,fun f r D eq z=>?_⟩
  have m : Over ground () () h b c f := ⟨r.toMove,trivial,r.pos,r.lt,r.bc⟩
  refine ⟨?_,ground_live ((a () h b c).2 () f m D eq (ground_block z)).2⟩
  rw [body_map _ r]
  intro t u
  exact (List.mem_append.mp u).elim ((z.get r.pos r.lt).1 t) (safe_body v r.lt r.bc t)

theorem bare_all (n : ℕ) : ActsOn (Floor.bare n) :=
  ground_acts (bare_acts n ground ground_persistent) (bare_under n).2.1

#print axioms ground_persistent
#print axioms ground_safe
#print axioms ground_live
#print axioms ground_red
#print axioms ground_block
#print axioms ground_acts
#print axioms bare_all
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param

