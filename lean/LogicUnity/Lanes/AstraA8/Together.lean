import LogicUnity.Lanes.AstraA8.DonorJob
import LogicUnity.Lanes.AstraA8.Fronts

namespace LogicUnity.Lanes.AstraA8.Joint
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open LogicUnity.Lanes.AstraA7.Resumption
variable {P Q : Pat}

open Frames Frames.Saved
open RawPairWords (Word L names ren att blocks Clear)
namespace Flat

def twice (h b : ℕ) : Word :=
  [.ptr h,.pair h b,.ptr b,.ptr h,.pair h (b+3),.ptr (b+3)]

theorem double_stage {U : Pat} {h b : ℕ} (pos : 3<h) (lt : h<b) (eq : U.length+1=b)
    (g : Valid (doubles U h b) ∧ Stable (doubles U h b)) :
    showWord U b (twice h b)=doubles U h b ∧ Stage U h b (twice h b) ∧
      Acc RawPairWords.StepR (padded b (twice h b)) := by
  have same : showWord U b (twice h b)=doubles U h b := by
    simp [showWord,doubles,triple,twice,write,emit,List.append_assoc]
  rw [←same] at g
  refine ⟨same,⟨pos,lt,eq,?_,⟨_,rfl⟩,g.1,g.2⟩,RawPairWords.good_accessible _ ?_⟩
  · simp [localWord,twice,names]
  intro l m
  rcases List.mem_append.mp m with a|a
  · obtain ⟨_,rfl⟩ := List.mem_replicate.mp a
    trivial
  simp [twice] at a
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [RawPairWords.GoodL] <;> omega

theorem accepts_escape {z : Config} (t : Second z) :
    let x := bare z 0
    showWord x.U x.b (twice x.h x.b)=escaped z ∧ Stage x.U x.h x.b (twice x.h x.b) ∧
      Acc RawPairWords.StepR (padded x.b (twice x.h x.b)) := by
  have f := (at_ptr t.ok (by obtain ⟨_,_,_,_,eq⟩ := t;exact eq)).2 0
  have g := (open_root f).post f.v f.s 0
  change Valid (spill z 0 0) ∧ Stable (spill z 0 0) at g
  apply double_stage f.pos f.lt f.atU
  have keep : ∀ P, Calls P (spill z 0 0) → Valid P ∧ Stable P := by
    intro P r
    induction r using ReflTransGen.head_induction_on with
    | refl => exact g
    | head step _ ih => exact ⟨raw_call_valid ih.1 step.choose_spec,raw_stable ih.1 ih.2 step⟩
  exact keep _ (next_escape t).1

end Flat

/-- Every implementation with precisely these eligible outputs is allowed. -/
def Paid (p : Program) :=
  ∀ j : Job, (∀ P, Produces p P ↔ Produces j.run P) → Acc Request j

theorem paid_iff (j : Job) : Paid j.run ↔ Acc Request j := by
  refine ⟨fun h=>h _ (fun _=>Iff.rfl),?_⟩
  intro a b e
  exact acc_iff.mpr (pass_iff.mpr fun P m=>pass_iff.mp (acc_iff.mp a) _ ((e P).mpr m))

def Both :=
  Transform.FrontsFor (fun a=>Paid (cleanProgram a)) ∧
    ∀ z, ∀ t : Second z, ∀ m k, Paid (Donors.family t m k)

theorem together : Both ↔ (LateClosure Six ∧ FourTest) := by
  have eq : (fun a=>Paid (cleanProgram a))=Acc Transform.JumpRequest :=
    funext fun a=>propext ((paid_iff (attachment a)).trans (attachment_iff a))
  rw [Both,eq]
  apply and_congr
  · rw [←clean_iff_lateClosure six_closed]
    exact Transform.fronts_iff.symm.trans
      ⟨fun h P _ _ s=>h P s,fun h P s=>h _ s.1 s.2.1 s⟩
  rw [Donors.donor_requests]
  exact forall_congr' fun z=>forall_congr' fun t=>forall_congr' fun m=>forall_congr'
    fun k=>paid_iff (literal (Donors.family t m k))

theorem consequence (b : Both) :
    (∀ P, Six P → Ranked P) ∧ Ranked LogicUnity.Lanes.AstraA.Named.bo := by
  obtain ⟨s,f⟩ := together.mp b
  exact ⟨fun P h=>(clean_iff_lateClosure six_closed).mpr s P h.1 h.2.1 h,
    bo_of_acc (boundary_iff.mpr f)⟩

#print axioms Flat.accepts_escape
#print axioms together
#print axioms consequence
end LogicUnity.Lanes.AstraA8.Joint
