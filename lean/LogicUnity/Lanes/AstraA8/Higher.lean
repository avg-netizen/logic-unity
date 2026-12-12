import LogicUnity.Lanes.AstraA8.Reentry
import LogicUnity.Lanes.AstraA7.NextLevel

namespace LogicUnity.Lanes.AstraA8.Joint
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open LogicUnity.Lanes.AstraA7.Resumption
variable {P Q : Pat}

open Frames Frames.Saved

namespace Higher
variable {z : Config}

def view (t : Tower.Again z) (m : ℕ) (f : OK (bare z m)) :
    Donors.View (openedRoot (bare z m) f rfl) where
  state := Tower.startAt z m
  ready := by
    intro k _ _
    obtain ⟨u,e⟩ := Tower.again_start t m k
    exact ⟨u,e,fun h=>by have := h.1;simp [Tower.startAt,Tower.give] at this⟩

def exits (t : Tower.Again z) (m k : ℕ) :=
  Donors.ends (Tower.startAt z m k) (Tower.again_start t m k).1 (control (bare z m).w)

theorem six_requests (t : Tower.Again z) (m k : ℕ) (j : Job)
    (same : ∀ P, Produces (exits t m k) P ↔ Produces j.run P) :
    ∃ a b c d e, Request a boundaryJob ∧ Request b a ∧ Request c b ∧
      Request d c ∧ Request e d ∧ Request j e ∧
      ∀ P, Produces j.run P → TransGen (StepR rawStep) P (spill z m k) := by
  obtain ⟨y,n,g,r,eq⟩ := id t
  obtain ⟨x,s,p,stop⟩ := id g
  obtain ⟨a,b,c,u,v,w,h,_⟩ := Reentry.four_requests s p stop
  have f := (at_ptr t.ok eq).2 m
  have step : Next (bare z m) z := by
    obtain ⟨U,i,l,word⟩ := z
    change word=_ at eq
    subst word
    exact .apply (w:=[]) (l:=.ptr 4) m (.inl rfl)
  have ok := (resume (x:=Tower.root y) g.ok rfl).2 n
  refine ⟨a,b,c,_,Donors.evaluate (view t m f),u,v,w,h,?_,
    ⟨exits t m k,⟨k,trivial,control_rank f,rfl⟩,same⟩,?_⟩
  · exact ⟨openedRoot _ f rfl,⟨_,_,⟨n,rfl⟩,ok,.head step r,f,rfl,rfl⟩,fun _=>Iff.rfl⟩
  intro P h
  obtain ⟨y,⟨route,ex⟩,_,rfl⟩ := (same P).mpr h
  obtain ⟨fit,e⟩ := Tower.again_start t m k
  change TransGen (StepR rawStep) (Tower.tape y) _
  rw [←e]
  apply (Donors.path fit route).2.resolve_left
  intro eq
  have a := ex.1
  rw [eq] at a
  simp [Tower.startAt,Tower.give] at a

def TestsAtExit := ∀ z, ∀ t : Tower.Again z, ∀ m k, Paid (exits t m k)

theorem exact_test : FourTest ↔ TestsAtExit := by
  rw [Tower.four_higher]
  constructor
  · intro a z t m k
    apply (paid_iff (literal (exits t m k))).mpr
    apply acc_iff.mpr
    rintro y ⟨r,e⟩ _
    change Ranked (Tower.tape y)
    rw [Tower.exit_eq e]
    exact a z t m k y r e
  intro a z t m k y r e
  have f := (at_ptr t.ok (by obtain ⟨_,_,_,_,eq⟩ := t;exact eq)).2 m
  rw [←Tower.exit_eq e]
  exact acc_iff.mp (a z t m k (literal _) (fun _=>Iff.rfl)) y ⟨r,e⟩ (control_rank f)

theorem combined :
    (Transform.FrontsFor (fun a=>Paid (cleanProgram a)) ∧ TestsAtExit) ↔
    (LateClosure Six ∧ FourTest) := by
  rw [←exact_test,Reentry.again_iff,Reentry.sharp,←Reentry.again_iff]

#print axioms six_requests
#print axioms exact_test
#print axioms combined
end Higher
end LogicUnity.Lanes.AstraA8.Joint
