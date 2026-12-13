import LogicUnity.Lanes.AstraA8.CutAlternatives
import LogicUnity.CrossRepo.RawProtectedBoundary

/-! A switch with unchanged context strictly lowers the first live row's
budget on any path to an inaccessible output. Prefix extraction is
allowed even if its source is inaccessible. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open RawBoundaryCore RawBoundaryCompletion RawProtectedBoundary

variable {P Q K : Pat} {x y z : Checked}

theorem Below.six (s : Six P) (d : Below P Q) : Six Q := by
  induction d with
  | self => exact s
  | pre _ e b i => exact six_closed.pre i e b
  | step _ go i => exact six_step i go

theorem Below.live (s : Six P) (p : K<+:P) (a : A K) (d : Below P Q) (n : ¬A Q) :
    Six Q ∧ K<+:Q ∧ K.length<Q.length ∧
    Weak (atBudget Q K.length) (atBudget P K.length) := by
  induction d with
  | self =>
    refine ⟨s,p,lt_of_not_ge (fun h=>n ?_),.inl rfl⟩
    rwa [←p.eq_of_length_le h]
  | @pre U V reach pre b ih =>
    have nu : ¬A U := by
      intro ok
      have su := Below.six s reach
      exact n (acc_pre su.1 su.2.1 ok b pre)
    obtain ⟨u,k,_,w⟩ := ih nu
    have lt : K.length<V.length := by
      by_contra! h
      have vk := List.prefix_of_prefix_length_le pre k h
      have sk := six_closed.pre u k (b.trans vk)
      exact n (acc_pre sk.1 sk.2.1 a b vk)
    exact ⟨six_closed.pre u pre b,List.prefix_of_prefix_length_le k pre lt.le,
      lt,by rw [atBudget_prefix pre lt];exact w⟩
  | @step U V _ go ih =>
    obtain ⟨u,k,lt,w⟩ := ih (fun ok=>n (ok.inv go))
    have keep := stable_step_prefix u.1 (clean_stable u.1 u.2.1) go
    have sub := (List.prefix_of_prefix_length_le k (List.dropLast_prefix U)
      (by rw [List.length_dropLast];omega)).trans keep
    have more : K.length<V.length := by
      by_contra! h
      apply n
      rwa [←sub.eq_of_length_le h]
    have eq : U.take K.length=V.take K.length := by
      obtain ⟨D,rfl⟩ := k
      obtain ⟨E,rfl⟩ := sub
      rw [List.take_left,List.take_left]
    exact ⟨six_step u go,sub,more,(boundary_budget u.1 lt more eq go).1.trans w⟩

noncomputable def Checked.liveBudget (x : Checked) := atBudget x.output x.op.K.length

theorem CutEdge.below (e : CutEdge y x) : Below x.output y.output := by
  obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,d,_⟩,_,_,go,p,c,_⟩ := e
  exact .pre (.step d go) (c.trans p) y.test.target.starts

theorem CutEdge.budget (e : CutEdge y x) (bad : ¬A y.output)
    (le : y.op.K.length≤x.op.K.length) (nd : ¬TransGen (StepR rawStep) y.input x.input) :
    ¬A x.output ∧ Less y.liveBudget x.liveBudget := by
  have same := e.keep.eq_of_length_le le
  obtain ⟨t,W,q,o,D,Z,l,part,test,go,pre,crop,_,cases⟩ := e
  have no : ¬A (o.out D) := fun a=>bad (acc_pre test.target test.pure a y.test.target.starts crop)
  have sub := l.data.1
  have west : W<+:y.op.K := by
    rw [(cases.resolve_left (fun h=>nd h.1)).2.1]
    exact part.extends_context test no
  have eq := sub.eq_of_length_le (west.length_le.trans le)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,d,_⟩ := l
  have nz : ¬A Z := by
    intro ok
    have sr := (Below.six x.six d)
    have sz := six_step sr go
    exact no (acc_pre sz.1 sz.2.1 ok test.target.starts pre)
  have nq : ¬A (W++[q]) := fun a=>nz (a.inv go)
  obtain ⟨s,_,lt,w⟩ := Below.live x.six (List.prefix_append ..) x.test.start d nq
  have tail : x.op.K.length<y.output.length := by
    have keep : y.op.K<+:y.output := List.prefix_append ..
    rw [same]
    by_contra! h
    exact bad (by rw [←keep.eq_of_length_le h];exact y.test.start)
  have big := tail.trans_le (crop.trans pre).length_le
  have tk : (W++[q]).take x.op.K.length=Z.take x.op.K.length := by
    have kz : x.op.K<+:Z := by
      rw [same]
      exact (List.prefix_append ..).trans (crop.trans pre)
    obtain ⟨B,rfl⟩ := kz
    rw [List.take_left,eq,List.take_left]
  have strict := (boundary_budget s.1 lt big tk go).2 (by simp [eq])
  refine ⟨fun ok=>nq (below_rank x.test.target x.test.pure ok d).2.2.1,?_⟩
  rw [Checked.liveBudget,←same,atBudget_prefix (crop.trans pre) tail]
  rcases w with ew|l
  · rw [ew] at strict;exact strict
  exact RawProtectedBoundary.Less.trans strict l

theorem Switch.budget (e : Switch y x) (bad : ¬A y.output)
    (le : y.op.K.length≤x.op.K.length) :
    ¬A x.output ∧ Less y.liveBudget x.liveBudget := by
  obtain ⟨z,path,d,nd⟩ := e
  have pre : x.op.K<+:z.op.K ∧ Below x.output z.output := by
    clear d nd le bad
    induction path using ReflTransGen.head_induction_on with
    | refl => exact ⟨List.prefix_refl _,.self⟩
    | @head a b h _ ih =>
      refine ⟨ih.1.trans h.1.keep,?_⟩
      have aux {U V T : Pat} (g : Below U V) (u : Below V T) : Below U T := by
        induction u with
        | self => exact g
        | pre _ p b i => exact .pre i p b
        | step _ go i => exact .step i go
      exact aux ih.2 h.1.below
  obtain ⟨n,l⟩ := d.budget bad (le.trans pre.1.length_le) nd
  have eq := pre.1.eq_of_length_le (d.keep.length_le.trans le)
  have w := (Below.live x.six (List.prefix_append ..) x.test.start pre.2 n).2.2.2
  refine ⟨fun ok=>n (below_rank x.test.target x.test.pure ok pre.2).2.2.1,?_⟩
  change Weak (atBudget z.output x.op.K.length) x.liveBudget at w
  rw [eq] at w
  change Weak z.liveBudget x.liveBudget at w
  rcases w with e|k
  · rwa [e] at l
  exact RawProtectedBoundary.Less.trans l k

theorem Growth.budget (e : Growth y x) (bad : ¬A y.output)
    (le : y.op.K.length≤x.op.K.length) : Less y.liveBudget x.liveBudget := by
  suffices ∀ a b : Checked, TransGen Switch b a → ¬A b.output →
      b.op.K.length≤a.op.K.length → ¬A a.output ∧ Less b.liveBudget a.liveBudget from
    (this x y e.1 bad le).2
  intro a b path
  induction path with
  | single h => exact h.budget
  | tail path d ih =>
    intro n l
    have k := (switch_path path).1.length_le
    obtain ⟨u,v⟩ := ih n (l.trans d.keep.1.length_le)
    obtain ⟨f,g⟩ := d.budget u (k.trans l)
    exact ⟨f,RawProtectedBoundary.Less.trans v g⟩

theorem Checked.bad_output (bad : ¬Acc Growth x) : ¬A x.output := by
  intro ok
  apply bad
  have s := acc_transGen_iff.mpr (Checked.switch_iff.mpr ok)
  clear bad ok
  induction s with
  | intro a _ ih => exact .intro _ fun _ e=>ih _ e.1

/-- Monotone growth can be sampled with *strict* context growth. -/
theorem Growth.escape (b : ¬Acc Growth x) :
    ∃ y, Growth y x ∧ ¬Acc Growth y ∧ x.op.K.length<y.op.K.length := by
  induction x using (InvImage.wf Checked.liveBudget less_wf).induction with
  | h x ih =>
    have ex : ∃ y, Growth y x ∧ ¬Acc Growth y := by
      by_contra! none
      exact b (.intro _ none)
    obtain ⟨y,e,n⟩ := ex
    rcases lt_or_ge x.op.K.length y.op.K.length with lt|le
    · exact ⟨y,e,n,lt⟩
    obtain ⟨z,p,u,l⟩ := ih y (e.budget (Checked.bad_output n) le) n
    exact ⟨z,p.trans e,u,e.2.2.2.1.length_le.trans_lt l⟩

def Advancing (y x : Checked) := Growth y x ∧ x.op.K.length<y.op.K.length

theorem advancing_iff : LateClosure Six ↔ WellFounded Advancing := by
  rw [growth_iff]
  refine ⟨fun w=>w.mono fun _ _ h=>h.1,fun w=>⟨?_⟩⟩
  intro x
  induction x using w.induction with
  | h x ih =>
    by_contra bad
    obtain ⟨y,e,n,l⟩ := Growth.escape bad
    exact n (ih y ⟨e,l⟩)

#print axioms Below.six
#print axioms Below.live
#print axioms CutEdge.below
#print axioms CutEdge.budget
#print axioms Switch.budget
#print axioms Growth.budget
#print axioms Checked.bad_output
#print axioms Growth.escape
#print axioms advancing_iff
end LogicUnity.Lanes.AstraA8.Transform
