import LogicUnity.Lanes.AstraA7.OrbitSites
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {l o : Site} {z : Deck}

def firstRow : Pat := [([0,1,2],1)]

def Ready : Site → Pat → Prop
  | .start,S => Valid (firstRow++S) → Stable (firstRow++S) → Ranked (firstRow++S)
  | .up d,S => ∀ D : Pat,d.b+D.length=d.c → Block d.M.world d.x d.h d.b D →
      Red d.M.world d.x d.h d.b (D++S)

structure Sound (l : Site) (S : Pat) : Prop where
  head : [Stages.pair l.h l.b l.c] <+: S
  safe : Clear l.h l.b S
  high : ∀ t∈S,suitable t.1=true → l.c≤gapHi t
  ready : Ready l S

def Rich (l : Site) (S : Pat) :=
  ∀ o f,Across l o f → Tail l.c f → Sound o (tr f S)

theorem Rich.get (q : Rich l S) : Sound l S := by
  simpa using q l id (Across.fixed _ (fun _ _=>rfl)) ⟨le_rfl,by simp⟩

theorem Rich.pos (q : Rich l S) : 0<S.length := q.get.head.length_le

theorem Rich.map (q : Rich l S) (a : Across l o f) (k : Tail l.c f) : Rich o (tr f S) := by
  intro p g r t
  rw [tr_comp]
  rw [←a.c] at t
  exact q _ _ (a.comp r) (k.comp t)

theorem Rich.stem (q : Rich (.up z) S) : Stem z.M.world z.x z.h z.b z.c S := by
  refine ⟨q.pos,fun y f a D eq d=>?_⟩
  let e : Deck := ⟨z.M,y,f z.h,f z.b,f z.c,a.pos,a.lt,a.bc⟩
  have r := q (.up e) f ⟨⟨y,a.rel,View.refl _ _⟩,rfl,rfl,rfl⟩ a.toTail
  refine ⟨?_,r.ready D eq d⟩
  intro t ht
  exact (List.mem_append.mp ht).elim ((d.get a.pos a.lt).1 t) (r.safe t)

/-- Turn an actual branch in any realizing history into one proof at that site. -/
theorem ready_step
    (step : ∀ V : Pat,l.real V → V.length+1=l.c → Valid (V++S) → Stable (V++S) →
      ∃ q,Branch (V++S) q ∧ ∀ m,∃ E,q m=V++E ∧ Rich l E) :
    Ready l S := by
  cases l with
  | start =>
    intro v s
    obtain ⟨_,br,a⟩ := step firstRow trivial rfl v s
    apply br.iff_rank.mpr
    intro m
    obtain ⟨E,e,k⟩ := a m
    obtain ⟨w,t⟩ := br.post v s m
    rw [e] at w t ⊢
    exact k.get.ready w t
  | up z =>
    intro D eq d
    apply Red.step
    intro U ctx ad v s
    rw [←List.append_assoc] at v s
    obtain ⟨_,br,a⟩ := step (U++D) ⟨U,D,ctx,ad,eq,d,List.prefix_refl _⟩
      (by change _=z.c;rw [List.length_append];omega) v s
    apply single _ (by rw [←List.append_assoc];exact br)
    intro m
    obtain ⟨E,e,k⟩ := a m
    exact ⟨_,by rw [e,List.append_assoc],k.stem.get d eq⟩

def rowNode (l : Site) (i j : ℕ) := pointRow l.h l.b l.c i j

theorem rowNode_map (a : Across l o f) (t : Tail j f) :
    tr f [rowNode l i j]=[rowNode o (f i) (f j)] := by
  simp [tr,rowNode,pointRow,mapRow,a.h,a.b,a.c,t.add]

theorem site_node (l : Site) (i j) : Block arena l i j [rowNode l i j] := by
  refine ⟨by simp,fun o f a=>?_⟩
  change Site at o
  have hi : o.c<f i := a.pos
  have lt := a.lt
  obtain ⟨hb,bc,_⟩ := o.ord
  rw [rowNode_map (show Across l o f from a.rel) a.toTail]
  refine ⟨by simp [Clear,rowNode,pointRow,suitable];omega,?_⟩
  cases o with
  | start => exact fun _ r=>r.1 _ _ _
  | up d =>
    apply Red.step
    rintro V ⟨U,D,_,ad,eq,q,p⟩ _ v s
    have br := point_copy (q.get d.hh d.hb).1 ((d.M.high _).trans_lt d.hh) d.hb ad eq p v s
    change d.c<f i at hi
    have k := (prior_view d).block (acted q d.hh d.hb (d.bc.trans hi).le lt)
    exact single _ br fun _=>⟨_,rfl,k⟩

#print axioms Rich.get
#print axioms Rich.pos
#print axioms Rich.map
#print axioms Rich.stem
#print axioms ready_step
#print axioms rowNode_map
#print axioms site_node
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
