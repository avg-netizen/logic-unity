import LogicUnity.Lanes.AstraA7.OrbitMark
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {l o : Site} {z : Deck}

variable {x : Mark}

theorem mark_replay (q : Rich x.site S) (hi : x.aim< i) (ij : i<j)
    (z : Block marked x i j D) (cut : j+D.length=k) :
    Block marked x i j (D++tr (substAt x.site i j k) S) := by
  have jk : j<k := by have := z.1;omega
  refine ⟨by simp;have := z.1;omega,fun y f a=>?_⟩
  change Mark at y
  have u : y.aim<f i := a.pos
  have v := a.lt
  have fk : f j<f k := (a.inner jk).lt
  let e : Deck := ⟨sample marked_per y,[],f i,f j,f k,u,v,fk⟩
  have r : Across x.site y.site f := a.rel.1
  have m := save_map r (x.lt.trans hi) ij (y.lt.trans u) v a.toTail jk
  have proj : View arena y.site e.M.world e.x :=
    (mark_view y).trans (visit_view marked_per y [])
  have prev : Prior x.site (.up e) (f ∘ substAt x.site i j k) := by
    generalize x.site=l at r ⊢
    cases l with
    | start => trivial
    | up d =>
      obtain ⟨g,t,b⟩ := (prior_view d).back (y':=y.site) (f:=f) (show arena.mor (Site.up d) y.site f from r)
      have z : d.M.mor d.x d.x (substAt (.up d) i j k) :=
        d.M.fix fun _ h=>if_pos (h.trans_lt d.hh)
      exact ⟨g,d.M.comp z t,b.trans proj⟩
  have p : Sound (.up e) (tr (f ∘ substAt x.site i j k) S) :=
    q _ _ ⟨prev,m.1.h,m.1.b,m.1.c⟩ m.2
  rw [tr_add,tr_comp]
  constructor
  · intro t ht
    exact (List.mem_append.mp ht).elim ((z.2 y f a).1 t) (p.safe t)
  apply reflect_red marked_per y
  exact p.ready _ (show f j+(tr f D).length=f k by rw [tr_len,←a.add,cut])
    ((visit_view marked_per y []).block (z.map a))

theorem mark_face (x : Mark) (i j k) :
    Stem marked x i j k [faceRow x.site x.aim i j k] := by
  refine ⟨by simp,fun y f a D eq z=>?_⟩
  change Mark at y
  have r : Across x.site y.site f := a.rel.1
  have h : f x.aim=y.aim := a.rel.2
  have hi : y.aim<f i := a.pos
  have ij := a.lt
  have jk := a.bc
  have hc := y.lt
  obtain ⟨hb,bc,lo⟩ := y.site.ord
  rw [show tr f [faceRow x.site x.aim i j k]=[faceRow y.site y.aim (f i) (f j) (f k)] by
    simp [tr,faceRow,mapRow,r.h,r.b,r.c,h,a.add]]
  constructor
  · intro t ht
    rcases List.mem_append.mp ht with u|u
    · exact (z.get hi ij).1 t u
    obtain rfl := List.mem_singleton.mp u
    simp [faceRow,suitable];omega
  apply Red.step
  rintro U ⟨V,S,_,ad,len,q,p⟩ sz v s
  rw [←List.append_assoc] at v s
  let t := faceRow y.site y.aim (f i) (f j) (f k)
  have size : 2≤(U++D).length := by rw [List.length_append];omega
  by_cases cp : copied (U++D++[t])=none
  · have ca : Raw.case (U++D++[t])=.del := by
      rw [Raw.case,if_neg (by rw [List.length_append,List.length_singleton];omega),if_pos cp]
    have e : StepR rawStep (U++D) (U++D++[t]) := ⟨0,by rw [rawStep,ca];simp⟩
    apply single (fun _=>U++D) _ (fun _=>⟨_,rfl,z⟩)
    rw [←List.append_assoc]
    refine ⟨fun _=>.single e,?_⟩
    rw [forall_const]
    refine ⟨RawLiteralReach.Reaches.ranked (.single e),?_⟩
    rintro ⟨α,b⟩
    exact ⟨α,.del ca (by simpa using b)⟩
  have w := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) size)
    (List.prefix_append ..)
  have ca := can_move (rowAt_last v) lo w cp
  have a' : Double y.site y.aim (f i) (f j) (f k) t := .inr ⟨hi,rfl⟩
  have ma := a'.call hc ij jk q ad len (p.trans (List.prefix_append ..)) v s ca
  exact single _ ⟨fun _=>.single ⟨0,by erw [←List.append_assoc,rawStep,ca];exact ma⟩,
    by rw [←List.append_assoc,forall_const];exact transRank ca ma⟩ fun _=>⟨_,List.append_assoc ..,mark_replay q hi ij z eq⟩

#print axioms mark_replay
#print axioms mark_face
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
