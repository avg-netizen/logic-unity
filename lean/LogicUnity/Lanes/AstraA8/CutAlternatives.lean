import LogicUnity.Lanes.AstraA8.GrowingCuts
import LogicUnity.Lanes.AstraA8.SupplierCut

/-! Compare the beginning of each tested interval with the whole
preceding context. Restrict both tests to actual external suppliers. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {x y z : Checked}

def Exposed (x : Checked) :=
  (∃ t∈x.arg, src t≤x.op.H.length ∧
    ¬LowSource (x.op.f (src t)) (x.op.f (hd t)) t.1.length) ∧
  ∀ p, 4<p → p≤x.op.K.length → Light p x.op.K →
    ∃ t∈x.arg, src t≤x.op.H.length ∧
      ¬SmallExit p (x.op.f (src t)) (x.op.f (hd t)) t.1.length

def FixedCut (y x : Checked) :=
  Growth y x ∧ Exposed x ∧ Exposed y ∧ x.op.H=y.op.H ∧ x.arg<+:y.arg

def FreshCut (y x : Checked) :=
  Growth y x ∧ Exposed x ∧ Exposed y ∧ x.op.K<+:y.op.H ∧ x.op.K.length<y.op.H.length

theorem Growth.trans (d : Growth z y) (e : Growth y x) : Growth z x := by
  obtain ⟨p,_,b,k,h,i,l⟩ := d
  obtain ⟨q,a,_,m,g,j,n⟩ := e
  exact ⟨p.trans q,a,b,m.trans k,g.trans h,j.trans i,n.trans l⟩

theorem Checked.exposed (bad : ¬Acc Growth x) : Exposed x := by
  have no : ¬A x.output := by
    intro ok
    apply bad
    have s := acc_transGen_iff.mpr (Checked.switch_iff.mpr ok)
    clear bad ok
    induction s with
    | intro a _ ih => exact .intro _ fun _ e=>ih _ e.1
  constructor
  · obtain ⟨t,W,q,l,f⟩ := failed_link x.test x.six no
    obtain ⟨_,se,he,n⟩ := l.data
    exact ⟨t,l.1,l.2.1,by rw [←se,←he,←n];exact f.not_low⟩
  intro p lo le g
  by_contra! h
  have s := six_closed.pre x.six (List.prefix_append ..) x.test.right
  exact no ((ranked_iff_acc x.test.target).mp
    (small_exit_rank x.test x.six lo le (g.flex s x.test.start (by omega) le) h))

theorem growth_far (w : WellFounded FixedCut) (n : ℕ) (b : ¬Acc Growth x) :
    ∃ y, Growth y x ∧ ¬Acc Growth y ∧ x.op.H.length+n<y.op.H.length := by
  have move (a : Checked) (bad : ¬Acc Growth a) :
      ∃ y, Growth y a ∧ ¬Acc Growth y ∧ a.op.H.length<y.op.H.length := by
    induction a using w.induction with
    | h a ih =>
      have e : ∃ y, Growth y a ∧ ¬Acc Growth y := by
        by_contra! h
        exact bad (.intro _ h)
      obtain ⟨y,d,g⟩ := e
      rcases lt_or_ge a.op.H.length y.op.H.length with l|l
      · exact ⟨y,d,g,l⟩
      have eq := d.2.2.2.2.1.eq_of_length_le l
      have sub := d.2.2.2.2.2.1
      rw [Checked.input,Checked.input,eq,List.prefix_append_right_inj] at sub
      obtain ⟨z,p,q,k⟩ := ih y ⟨d,Checked.exposed bad,Checked.exposed g,eq,sub⟩ g
      exact ⟨z,p.trans d,q,by rw [eq];exact k⟩
  induction n with
  | zero => exact move x b
  | succ n ih =>
    obtain ⟨y,d,g,l⟩ := ih
    obtain ⟨z,p,q,k⟩ := move y g
    exact ⟨z,p.trans d,q,by omega⟩

theorem alternatives_iff : LateClosure Six ↔ WellFounded FixedCut ∧ WellFounded FreshCut := by
  rw [growth_iff]
  refine ⟨fun w=>⟨w.mono fun _ _ h=>h.1,w.mono fun _ _ h=>h.1⟩,?_⟩
  rintro ⟨fixed,fresh⟩
  constructor
  intro x
  induction x using fresh.induction with
  | h a ih =>
    by_contra b
    obtain ⟨y,d,g,l⟩ := growth_far fixed a.op.K.length b
    have k := d.2.2.2.1
    have h := (List.prefix_append y.op.H y.arg).trans d.2.2.1
    exact g (ih y ⟨d,Checked.exposed b,Checked.exposed g,
      List.prefix_of_prefix_length_le k h (by omega),by omega⟩)

#print axioms Growth.trans
#print axioms Checked.exposed
#print axioms growth_far
#print axioms alternatives_iff
end LogicUnity.Lanes.AstraA8.Transform
