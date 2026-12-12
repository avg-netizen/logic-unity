import LogicUnity.Lanes.AstraA8.Spill
import LogicUnity.Lanes.AstraA8.Consecutive
import LogicUnity.Lanes.AstraA7.TowerExit

namespace LogicUnity.Lanes.AstraA8.Joint
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open LogicUnity.Lanes.AstraA7.Resumption
variable {P Q : Pat}

open Frames Frames.Saved

namespace Donors
open Tower
variable {x y : Tower.State}

theorem step_path (f : fits x) (d : Tower.Down y x) :
    TransGen (StepR rawStep) (Tower.tape y) (Tower.tape x) := by
  cases d with
  | step m _ => exact (Tower.step f).call m
  | peel m u => exact (Tower.peel f u).call m

theorem path (f : fits x) (e : Tower.Route y x) :
    fits y ∧ (y=x ∨ TransGen (StepR rawStep) (Tower.tape y) (Tower.tape x)) := by
  induction e using ReflTransGen.head_induction_on with
  | refl => exact ⟨f,.inl rfl⟩
  | head d _ ih =>
    refine ⟨ih.1.step d,.inr ?_⟩
    have go := step_path ih.1 d
    rcases ih.2 with rfl|r
    · exact go
    exact go.trans r

/-- A test keeps the input of its parent and reads the entire donor
at every terminal tower state. -/
def ends (x : Tower.State) (f : fits x) (input : Pat) : Program :=
  ⟨Tower.State,⟨fun y=>Tower.Route y x ∧ Tower.Exit y,fun _=>input⟩,
    Tower.tape,fun _ h _=>(path f h.1).1.v⟩

structure View (p : Program) where
  state : p.Index → Tower.State
  ready : ∀ i, p.tests.useAt i → Ranked (p.tests.input i) →
    fits (state i) ∧ Tower.tape (state i)=p.output i ∧ ¬Tower.Exit (state i)

def evaluate {p : Program} (v : View p) : Job where
  run := p
  ask := fun b=>∃ i u a, b=ends (v.state i) (v.ready i u a).1 (p.tests.input i)
  cover := by
    intro ih i u a
    obtain ⟨f,e,_⟩ := v.ready i u a
    rw [←e,Tower.residual f]
    exact fun y r t=>ih _ ⟨i,u,a,rfl⟩ y ⟨r,t⟩ a
  bound := by
    rintro _ _ ⟨i,u,a,rfl⟩
    obtain ⟨f,e,n⟩ := v.ready i u a
    refine ⟨_,⟨i,u,a,rfl⟩,?_⟩
    rintro _ ⟨y,⟨r,t⟩,_,rfl⟩
    change TransGen (StepR rawStep) (Tower.tape y) (p.output i)
    rw [←e]
    exact (path f r).2.resolve_left (fun h=>n (h ▸ t))

theorem replace {p : Program} (v : View p) (j : Job) (h : j.run=p) :
    (∀ a, Request j a ↔ Request (evaluate v) a) ∧
    (Acc Request j ↔ Acc Request (evaluate v)) := by
  constructor
  · intro a;unfold Request;rw [h];rfl
  rw [acc_iff,acc_iff,h];rfl

variable {z : Config}

def viewSpill (t : Second z) (m : ℕ) (f : OK (bare z m)) :
    View (openedRoot (bare z m) f rfl) where
  state := Tower.startAt z m
  ready := by
    intro k _ _
    obtain ⟨u,e⟩ := Tower.initial t m k
    exact ⟨u,e,fun h=>by have := h.1;simp [Tower.startAt,Tower.give] at this⟩

def family (t : Second z) (m k : ℕ) :=
  ends (Tower.startAt z m k) (Tower.initial t m k).1 (control (bare z m).w)

theorem three_requests (t : Second z) (m k : ℕ) (j : Job)
    (same : ∀ P, Produces (family t m k) P ↔ Produces j.run P) :
    ∃ a b, Request a boundaryJob ∧ Request b a ∧ Request j b ∧
      ∀ P, Produces j.run P → TransGen (StepR rawStep) P (spill z m k) ∧
        ∃ y, Tower.Final y ∧ P=y.U++y.D ∧
          y.D.length≤ if 3≤z.b-z.h then z.b-z.h else z.b-z.h+3 := by
  obtain ⟨i,r,f,u⟩ := Flat.linked t m
  let v := viewSpill t m f
  refine ⟨_,evaluate v,r,((replace v _ (show (Flat.continueAt _ f rfl).run=_ from rfl)).1 _).mp u,
    ⟨family t m k,⟨k,trivial,control_rank f,rfl⟩,same⟩,?_⟩
  intro P h
  obtain ⟨y,⟨route,ex⟩,_,rfl⟩ := (same P).mpr h
  change TransGen (StepR rawStep) (Tower.tape y) _ ∧ _
  obtain ⟨g,e⟩ := Tower.initial t m k
  refine ⟨?_,y,⟨z,m,k,t,route,ex⟩,Tower.exit_eq ex,Tower.uniform_width t m k route ex⟩
  rw [←e]
  apply (path g route).2.resolve_left
  intro eq
  have a : y.w=[] := ex.1
  rw [eq] at a
  simp [Tower.startAt,Tower.give] at a

theorem donor_requests :
    FourTest ↔ ∀ z, ∀ t : Second z, ∀ m k, Acc Request (literal (family t m k)) := by
  rw [Tower.four_donor]
  constructor
  · intro all z t m k
    apply acc_iff.mpr
    rintro y ⟨r,e⟩ _
    change Ranked (Tower.tape y)
    rw [Tower.exit_eq e]
    exact all y ⟨z,m,k,t,r,e⟩
  intro acc y a
  obtain ⟨z,m,k,t,r,e⟩ := a
  have f := (at_ptr t.ok (by obtain ⟨_,_,_,_,eq⟩ := t;exact eq)).2 m
  rw [←Tower.exit_eq e]
  exact acc_iff.mp (acc z t m k) y ⟨r,e⟩ (control_rank f)

#print axioms path
#print axioms replace
#print axioms three_requests
#print axioms donor_requests
end Donors
end LogicUnity.Lanes.AstraA8.Joint
