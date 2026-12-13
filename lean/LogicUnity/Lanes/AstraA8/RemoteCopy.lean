import LogicUnity.Lanes.AstraA8.MovingReplica

/-! Under crossing closure the cropped interval of a distant switch
must actually redirect a name. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}

def Redirects (x : Checked) :=
  ∃ i, i≤x.op.H.length ∧ Uses x i ∧ x.op.f i≠i

theorem Checked.plain (sub : x.input<+:x.op.K) (h : ¬Redirects x) :
    ∃ d, Replica (x.op.H.length+1) x.op.H x.op.K x.arg d ∧
      x.output=placed x.op.K (x.op.H.length+1) d x.arg := by
  let U := x.op.K.drop x.op.H.length
  have k : x.op.H++U=x.op.K := by
    conv_lhs => lhs;rw [List.prefix_iff_eq_take.mp ((List.prefix_append ..).trans sub)]
    exact List.take_append_drop ..
  have pre : x.arg<+:U := by
    change x.op.H++x.arg<+:x.op.K at sub
    rw [←k,List.prefix_append_right_inj] at sub
    exact sub
  have eq : x.output=placed x.op.K (x.op.H.length+1) U.length x.arg := by
    unfold Checked.output Op.out placed
    congr 1
    apply List.map_congr_left
    intro t m
    simp only [mapRow,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro i mi
    rcases le_or_gt i x.op.H.length with l|l
    · rw [sh,if_pos (by omega)]
      exact Classical.byContradiction fun ne=>h ⟨i,l,⟨t,m,mi⟩,ne⟩
    rw [x.test.ren.shift _ l,sh,if_neg (by omega),List.length_drop]
  exact ⟨_,⟨Nat.succ_le_succ x.test.ren.baseLen,rfl,by rw [←List.length_append,k],
    ⟨U,1,le_rfl,pre,by rw [rep_first,k],by omega⟩,
    sub,six_closed.pre x.six (List.prefix_append ..) x.test.right,x.test.start,eq ▸ x.six⟩,eq⟩

theorem Checked.redirect (sub : x.input<+:x.op.K) (bad : ¬A x.output)
    (h : CrossingTest (Below x.output)) : Redirects x := by
  by_contra no
  obtain ⟨d,r,eq⟩ := Checked.plain sub no
  exact bad (eq.symm ▸ (crossing_iff _).mp h _ _ _ _ _ r (by rw [←eq];exact .self))

theorem Switch.copy_caller (e : Switch y x) (move : Redirects y) :
    ∃ q, Below x.output (y.op.K++[q]) ∧ Below (y.op.K++[q]) y.output ∧
      3≤hd q ∧ y.op.f=act q ∧ y.op.H.length+1=cutLo q ∧ y.arg<+:spanRows y.op.K q := by
  obtain ⟨z,path,⟨t,W,q,o,D,Z,l,part,test,go,p,c,_,cases⟩,nd⟩ := e
  obtain ⟨H,K,f,arg,_⟩ := cases.resolve_left (fun h=>nd h.1)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,w,_,d,_⟩ := l
  have reach : Below x.output z.output := by
    clear * - path
    induction path with
    | refl => exact .self
    | tail _ a ih => exact Below.chain a.1.below ih
  cases part with
  | rep lo eq =>
    obtain ⟨i,le,_,ne⟩ := move
    rw [H] at le
    rw [f] at ne
    exact (ne (if_pos (Nat.lt_succ_of_le le))).elim
  | copy hi =>
    have u := rowAt_last w
    have b := cuts u
    have low : 3≤cutLo q := hi.trans (head_le_cut u.increasing u.step_fits)
    have kw : y.op.K=W := K
    rw [kw]
    refine ⟨q,Below.chain reach d,.pre (.step .self go) (c.trans p) y.test.target.starts,
      hi,f,?_,?_⟩
    · rw [H]
      change (W.take _).length+1=_
      rw [List.length_take];omega
    rw [arg,show D=spanRows W q from test.allowed]
    exact List.take_prefix ..

theorem Growth.copy_caller (e : Growth y x) (move : Redirects y) :
    ∃ q, Below x.output (y.op.K++[q]) ∧ Below (y.op.K++[q]) y.output ∧
      3≤hd q ∧ y.op.f=act q ∧ y.op.H.length+1=cutLo q ∧ y.arg<+:spanRows y.op.K q := by
  have path := e.1
  clear e
  induction path with
  | single h => exact h.copy_caller move
  | tail _ d ih =>
    obtain ⟨q,u,v,a⟩ := ih
    exact ⟨q,Below.chain d.below u,v,a⟩

def RemoteCopy (y x : Checked) :=
  Remote y x ∧ Redirects x ∧
  ∃ q, Below x.output (y.op.K++[q]) ∧ Below (y.op.K++[q]) y.output ∧
    Six (y.op.K++[q]) ∧ Raw.case (y.op.K++[q])=.M ∧ ¬Affine (y.op.K++[q]) ∧
    3≤hd q ∧ y.op.f=act q ∧ y.op.H.length+1=cutLo q ∧ y.arg<+:spanRows y.op.K q ∧
    ∃ i, Uses y i ∧ hd q≤ i ∧ i<cutLo q ∧ cutLo q≤y.op.f i ∧ y.op.f i∈q.1

theorem Remote.copy (r : Remote y x) (bad : ¬A y.output)
    (h : CrossingTest (Below x.output)) : RemoteCopy y x := by
  have g := r.1.1
  have n : ¬A x.output := fun ok=>bad (below_rank x.six.1 x.six.2.1 ok g.below).2.2.1
  have move := Checked.redirect g.2.2.1 bad
    (fun _ _ _ _ _ _ _ e b=>h _ _ _ _ _ _ _ e (Below.chain g.below b))
  obtain ⟨q,b,c,hi,f,eq,sub⟩ := g.copy_caller move
  have s := Below.six x.six b
  have no : ¬A (y.op.K++[q]) := fun ok=>bad (below_rank s.1 s.2.1 ok c).2.2.1
  have fit := bad_fit s.1 (s.1.prefix y.test.right (List.prefix_append ..)) y.test.start no hi
  obtain ⟨i,le,u,ne⟩ := move
  rw [f] at ne
  have lo : i<cutLo q := by omega
  have a := rowAt_last s.1
  have head : hd q ≤ i := by
    by_contra! sm
    have := cuts a
    apply ne
    apply act_eq a
    unfold apEntry
    erw [if_neg (show ¬cutHi q < i by omega),if_pos sm]
  obtain ⟨t,m,mi⟩ := u
  have img := act_band a (fit.dom t (sub.subset m) i mi) head
  refine ⟨r,Checked.redirect g.2.1 n h,q,b,c,s,high_case s.1 hi fit,?_,hi,f,eq,sub,
    i,⟨t,m,mi⟩,head,lo,by rw [f];omega,?_⟩
  · intro aff
    have v := ((affine_snoc s.1).mp aff).2 _ (sub.subset m) _ mi
    change i<hd q ∨ cutLo q≤ i at v
    omega
  rw [f]
  exact (act_old a lo (by omega) (by omega)).2

theorem tenth_iff : LateClosure Six ↔ AllCrossings ∧ WellFounded RemoteCopy := by
  rw [crossing_remote]
  refine ⟨fun ⟨h,w⟩=>⟨h,w.mono fun _ _ e=>e.1⟩,?_⟩
  rintro ⟨h,w⟩
  refine ⟨h,?_⟩
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨v,t⟩
  apply (wellFounded_iff_isEmpty_descending_chain.mp w).false
  refine ⟨v,fun j=>(t j).copy ?_ (h.localize _)⟩
  exact Checked.bad_output (not_acc_iff_exists_descending_chain.mpr
    ⟨fun i=>v (j+1+i),rfl,fun i=>(t (j+1+i)).1.1⟩)

#print axioms Checked.plain
#print axioms Checked.redirect
#print axioms Switch.copy_caller
#print axioms Growth.copy_caller
#print axioms Remote.copy
#print axioms tenth_iff
end LogicUnity.Lanes.AstraA8.Transform

