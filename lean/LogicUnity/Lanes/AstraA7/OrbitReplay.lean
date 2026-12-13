import LogicUnity.Lanes.AstraA7.OrbitStock
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {l o : Site} {z : Deck}

/-- Save a new receiver over the sample of the current world. -/
noncomputable def save (o : Site) (hi : o.c< i) (ij : i<j) (jk : j<k) : Deck :=
  ⟨sample arena_per o,[],i,j,k,hi,ij,jk⟩

def substAt (l : Site) (i j k u : ℕ) :=
  if u<l.h then u else if u=l.b then j else if u<l.c then i else k+u-l.c

theorem save_map (a : Across l o f) (hi : l.c< i) (ij : i<j) (u : o.c<f i)
    (v : f i<f j) (t : Tail j f) (jk : j<k) :
    let e := save o u v (show f j<f k from by have := t.up k jk.le;have := t.le;omega)
    Across l (.up e) (f ∘ substAt l i j k) ∧ Tail l.c (f ∘ substAt l i j k) := by
  intro e
  obtain ⟨hb,bc,_⟩ := l.ord
  let r := substAt l i j k
  have rc : r l.c=k := by simp [r,substAt,show ¬l.c<l.h by omega,bc.ne']
  have rh : r l.h=i := by simp [r,substAt,hb.ne,hb.trans bc]
  have rb : r l.b=j := by simp [r,substAt,not_lt.mpr hb.le]
  change Across _ _ (f ∘ r) ∧ Tail _ (f ∘ r)
  refine ⟨⟨?_,by rw [Function.comp_apply,rh];rfl,by rw [Function.comp_apply,rb];rfl,
    by rw [Function.comp_apply,rc];rfl⟩,?_⟩
  · have p := a.prev
    cases l with
    | start => trivial
    | up d =>
      cases o with
      | start => exact False.elim p
      | up y =>
        obtain ⟨x,m,q⟩ := p
        have z : d.M.mor d.x d.x (substAt (.up d) i j k) :=
          d.M.fix fun _ b=>if_pos (b.trans_lt d.hh)
        exact ⟨x,d.M.comp z m,(q.trans (prior_view y)).trans
          (visit_view arena_per (Site.up y) [])⟩
  · have tr' : Tail l.c r := by
      refine ⟨by omega,fun x hx=>?_⟩
      rw [rc]
      simp [r,substAt,show ¬x<l.h by omega,show x≠l.b by omega,not_lt.mpr hx];omega
    exact tr'.comp (by rw [rc];exact t.after jk.le)

/-- The second substitution. The old context projects out of the current
site, and the new receiver may itself use that site. -/
theorem Rich.replay (q : Rich l S) (hi : l.c< i) (ij : i<j)
    (z : Block arena l i j D) (cut : j+D.length=k) :
    Block arena l i j (D++tr (substAt l i j k) S) := by
  have jk : j<k := by have := z.1;omega
  refine ⟨by simp;have := z.1;omega,fun o f a=>?_⟩
  change Site at o
  have u : o.c<f i := a.pos
  have v := a.lt
  have fk : f j<f k := (a.inner jk).lt
  let e := save o u v fk
  have m := save_map (show Across l o f from a.rel) hi ij u v a.toTail jk
  have p : Sound (.up e) (tr (f ∘ substAt l i j k) S) := q _ _ m.1 m.2
  rw [tr_add,tr_comp]
  constructor
  · intro t ht
    exact (List.mem_append.mp ht).elim ((z.2 o f a).1 t) (p.safe t)
  apply reflect_red arena_per o
  exact p.ready _ (show f j+(tr f D).length=f k by rw [tr_len,←a.add,cut])
    ((visit_view arena_per o []).block (z.map a))

#print axioms save_map
#print axioms Rich.replay
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
