import LogicUnity.Lanes.AstraA8.CutBudget
import LogicUnity.CrossRepo.RawRelativeClosure

/-! Bounded histories close both tests. Call closure of the class does
not bound all the contexts by the history of any one member. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open RawRelativeClosure

variable {P X : Pat} {x y : Checked} {R : Checked → Checked → Prop}

theorem bounded_cuts (sub : ∀ {x y}, R y x → Growth y x) (n : ℕ)
    (cap : ∀ {x y}, R y x → y.op.K.length≤n) : WellFounded R := by
  have good {a : Checked} (ok : A a.output) : Acc R a := by
    have s := acc_transGen_iff.mpr (Checked.switch_iff.mpr ok)
    clear ok
    induction s with
    | intro a _ ih => exact .intro _ fun _ e=>ih _ (sub e).1
  let measure := fun a : Checked => (n-a.op.K.length,a.liveBudget)
  have wf := InvImage.wf measure (Nat.lt_wfRel.wf.prod_lex RawBoundaryCore.less_wf)
  constructor
  intro x
  induction x using wf.induction with
  | h x ih =>
    refine .intro _ ?_
    intro y e
    by_cases ok : A y.output
    · exact good ok
    apply ih y
    apply Prod.lex_def.mpr
    change n-y.op.K.length<n-x.op.K.length ∨
      n-y.op.K.length=n-x.op.K.length ∧ RawBoundaryCore.Less y.liveBudget x.liveBudget
    have l := cap e
    rcases (sub e).2.2.2.1.length_le.eq_or_lt with eq|lt
    · exact .inr ⟨by rw [eq],(sub e).budget ok eq.ge⟩
    exact .inl (by omega)

def Within (X : Pat) (R : Checked → Checked → Prop) (y x : Checked) :=
  R y x ∧ y.op.K<+:X.dropLast ∧ x.op.K<+:X.dropLast

theorem history_cuts (X : Pat) :
    WellFounded (Within X Growth) ∧ WellFounded (Within X FixedCut) ∧
      WellFounded (Within X FreshCut) := by
  have w : WellFounded (Within X Growth) := bounded_cuts (fun h=>h.1) X.dropLast.length
    (fun e=>e.2.1.length_le)
  exact ⟨w,w.mono fun _ _ h=>⟨h.1.1,h.2⟩,w.mono fun _ _ h=>⟨h.1.1,h.2⟩⟩

theorem history_paid (s : Six X) (a : Ranked X.dropLast) (b : base<+:P)
    (h : P<+:X.dropLast) {Y : Pat} (d : Under P Y) : Ranked Y := by
  have u := six_closed.pre s (List.dropLast_prefix X) (b.trans h)
  have below : Below X.dropLast Y := by
    induction d with
    | self => exact .pre .self h b
    | pre _ p k ih => exact .pre ih p k
    | step _ e ih => exact .step ih e
  have v := below_rank u.1 u.2.1 ((ranked_iff_acc u.1).mp a) below
  exact (ranked_iff_acc v.1).mpr v.2.2.1

theorem Checked.history_escape (s : Six X) (a : Ranked X.dropLast)
    (baseX : base<+:X.dropLast) (b : ¬Acc Growth x) : ¬Under X.dropLast x.output := by
  intro d
  exact Checked.bad_output b ((ranked_iff_acc x.test.target).mp
    (history_paid s a baseX (List.prefix_refl _) d))

#print axioms bounded_cuts
#print axioms history_cuts
#print axioms history_paid
#print axioms Checked.history_escape
end LogicUnity.Lanes.AstraA8.Transform
