import LogicUnity.Lanes.AstraA8.Interpreted

namespace LogicUnity.Lanes.AstraA8.Joint
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open LogicUnity.Lanes.AstraA7.Resumption
variable {P Q : Pat}

open Frames Frames.Saved
variable {x y z : Config}

def ResumeAt (y x : Config) := ∃ m, x=resumed y m

theorem resume_bound (g : First y) :
    ∃ x, Entry x ∧ OK x ∧ ∀ m, OK (resumed y m) ∧
      TransGen (StepR rawStep) (code (resumed y m)) (code x) := by
  obtain ⟨x,e,r,eq⟩ := g
  obtain ⟨_,_,_,_,f,_⟩ := id e
  obtain ⟨u,v⟩ := resume (along f r).1 eq
  exact ⟨x,e,f,fun m=>⟨v m,prepend (u.call m) (calls f r)⟩⟩

/-- Hand over all indices after reopening the saved frame together. -/
def boundaryJob : Job where
  run := frames Entry
  ask := fun b=>∃ y, First y ∧ b=frames (ResumeAt y)
  cover := by
    intro ih
    apply frame_pass.mpr
    intro x e f
    obtain ⟨_,_,_,_,_,⟨w,h⟩,_⟩ := id e
    apply (singleton f h).2.mpr
    intro y a eq
    have g : First y := ⟨x,e,a,eq⟩
    obtain ⟨u,v⟩ := resume g.ok eq
    apply u.iff_rank.mpr
    intro m
    exact frame_pass.mp (ih _ ⟨y,g,rfl⟩) _ ⟨m,rfl⟩ (v m)
  bound := by
    rintro _ _ ⟨y,g,rfl⟩
    obtain ⟨x,e,f,b⟩ := resume_bound g
    refine ⟨_,⟨x,⟨e,f⟩,control_rank f,rfl⟩,?_⟩
    rintro _ ⟨z,⟨⟨m,rfl⟩,_⟩,_,rfl⟩
    exact (b m).2

theorem resume_request (g : First y) :
    Request (interpret (ResumeAt y)) boundaryJob :=
  ⟨_,⟨y,g,rfl⟩,fun _=>Iff.rfl⟩

theorem spill_request (t : Second z) (m : ℕ) :
    ∃ y, First y ∧ Request (interpret (ResumeAt y)) boundaryJob ∧
      ∃ b, (interpret (ResumeAt y)).ask b ∧
        ∀ P, Produces b P ↔ ∃ k, spill z m k=P := by
  obtain ⟨y,n,g,r,eq⟩ := id t
  obtain ⟨_,_,_,j⟩ := id g
  have a := (resume g.ok j).2 n
  have f := (at_ptr t.ok eq).2 m
  have e : Next (bare z m) z := by
    obtain ⟨U,h,b,w⟩ := z
    change w=_ at eq
    subst w
    exact .apply (w:=[]) (l:=.ptr 4) m (.inl rfl)
  refine ⟨y,g,resume_request g,openedRoot _ f rfl,
    ⟨_,_,⟨n,rfl⟩,a,.head e r,f,rfl,rfl⟩,?_⟩
  intro P
  exact ⟨fun ⟨k,_,_,h⟩=>⟨k,h⟩,fun ⟨k,h⟩=>⟨k,trivial,control_rank f,h⟩⟩

theorem boundary_iff : Acc Request boundaryJob ↔ FourTest :=
  acc_iff.trans ((acc_iff (o:=interpret Entry)).symm.trans four_interpret)

theorem shared {D : Pat→Prop} (cl : Closed D) :
    (Copies D ∧ Acc Request boundaryJob) ↔ (LateClosure D ∧ FourTest) :=
  and_congr (copies_iff cl) boundary_iff

theorem bo_of_acc (a : Acc Request boundaryJob) :
    Ranked LogicUnity.Lanes.AstraA.Named.bo := spill_bo (spill_test.mp (boundary_iff.mp a))

#print axioms resume_request
#print axioms spill_request
#print axioms shared
#print axioms bo_of_acc
end LogicUnity.Lanes.AstraA8.Joint
