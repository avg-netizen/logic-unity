import LogicUnity.Lanes.AstraA8.Together
import LogicUnity.Lanes.AstraA7.Stacks

namespace LogicUnity.Lanes.AstraA8.Joint
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open LogicUnity.Lanes.AstraA7.Resumption
variable {P Q : Pat}

open Frames Frames.Saved

namespace Reentry
open Tower.Stack
variable {x y : Point} {z : Config}

def restored (y : Point) : Config := ⟨y.U,y.g,y.b,[key]⟩

theorem decode (f : Tower.Stack.Fit y) (e : Exit y) :
    OK (restored y) ∧ code (restored y)=printAt y := by
  have eq : code (restored y)=printAt y := by
    simp [code,restored,showAt,printAt,view,Tower.tape,Tower.render,Tower.block,e.1,e.2,stack,arg]
  refine ⟨⟨f.pos,f.lt,f.t.atU,?_,?_,?_⟩,eq⟩
  · change Legal [key]
    simp [Legal,key,legal,slot]
  · change Valid (code (restored y));rw [eq];exact f.t.v
  change Stable (code (restored y));rw [eq];exact f.t.s

theorem route (f : Tower.Stack.Fit x) (r : ReflTransGen Move y x) :
    Tower.Stack.Fit y ∧ Calls (printAt y) (printAt x) := by
  induction r using ReflTransGen.head_induction_on with
  | refl => exact ⟨f,.refl⟩
  | head d _ ih =>
    refine ⟨(post d).1,ReflTransGen.trans ?_ ih.2⟩
    cases d with
    | parent _ _ step => exact (Donors.step_path ih.1.t step).to_reflTransGen
    | sibling _ _ t step a b =>
      rw [←a,←b]
      exact calls t (.single step)

/-- A donor can be a singleton already. Resume it before making
the handover so every output still has a strict bound. -/
def unwind (t : Second z) (m k : ℕ) : Job where
  run := Donors.family t m k
  ask := fun p=>∃ x y, Start x ∧ Produces (Donors.family t m k) (printAt x) ∧
    ReflTransGen Move y x ∧ Exit y ∧ p=frames (ResumeAt (restored y))
  cover := by
    intro ih j h a
    obtain ⟨r,e⟩ := h
    have final : Tower.Final j := ⟨z,m,k,t,r,e⟩
    obtain ⟨x,s,u⟩ := Tower.Stack.load final
    rw [←Tower.exit_eq e] at u
    change Ranked (Tower.tape j)
    rw [←u,stack_iff s.1]
    intro y path stop
    have g := (decode (route s.1 path).1 stop).1
    obtain ⟨b,ok⟩ := resume g rfl
    apply b.iff_rank.mpr
    intro i
    exact frame_pass.mp (ih _ ⟨x,y,s,⟨j,⟨r,e⟩,a,u.symm⟩,path,stop,rfl⟩) _
      ⟨i,rfl⟩ (ok i)
  bound := by
    rintro _ _ ⟨x,y,s,h,r,e,rfl⟩
    obtain ⟨f,path⟩ := route s.1 r
    obtain ⟨g,u⟩ := decode f e
    refine ⟨_,h,?_⟩
    rintro _ ⟨_,⟨⟨i,rfl⟩,_⟩,_,rfl⟩
    rw [←u] at path
    exact prepend ((resume g rfl).1.call i) path

theorem four_requests (s : Start x) (r : ReflTransGen Move y x) (e : Exit y) :
    ∃ a b c, Request a boundaryJob ∧ Request b a ∧ Request c b ∧
      Request (interpret (ResumeAt (restored y))) c ∧
      ∀ i, TransGen (StepR rawStep) (code (resumed (restored y) i)) (printAt x) := by
  obtain ⟨_,_,j,⟨z,m,k,t,q,ex⟩,h⟩ := id s
  rw [←Tower.exit_eq ex] at h
  have f := (at_ptr t.ok (by obtain ⟨_,_,_,_,eq⟩ := t;exact eq)).2 m
  have prod : Produces (Donors.family t m k) (printAt x) := ⟨j,⟨q,ex⟩,control_rank f,h.symm⟩
  obtain ⟨a,b,u,v,w,_⟩ := Donors.three_requests t m k (unwind t m k) (fun _=>Iff.rfl)
  refine ⟨a,b,_,u,v,w,⟨_,⟨x,y,s,prod,r,e,rfl⟩,fun _=>Iff.rfl⟩,?_⟩
  obtain ⟨f,p⟩ := route s.1 r
  obtain ⟨g,l⟩ := decode f e
  rw [←l] at p
  exact fun i=>prepend ((resume g rfl).1.call i) p

def Again := ∀ x, Start x → ∀ y, ReflTransGen Move y x → Exit y →
    Paid (frames (ResumeAt (restored y)))

theorem again_iff : FourTest ↔ Again := by
  rw [four_return]
  unfold ReturnTest Again
  apply forall_congr';intro x
  apply forall_congr';intro s
  apply forall_congr';intro y
  apply forall_congr';intro r
  apply forall_congr';intro e
  have g := (decode (route s.1 r).1 e).1
  obtain ⟨b,f⟩ := resume g rfl
  change Ranked (code (restored y)) ↔ Paid (interpret (ResumeAt (restored y))).run
  rw [paid_iff (interpret (ResumeAt (restored y))),acc_iff]
  change Ranked (code (restored y)) ↔ Pass (frames (ResumeAt (restored y)))
  rw [b.iff_rank,frame_pass]
  exact ⟨fun h _ ⟨i,eq⟩ _=>eq.symm ▸ h i,fun h i=>h _ ⟨i,rfl⟩ (f i)⟩

theorem sharp :
    (Transform.FrontsFor (fun a=>Paid (cleanProgram a)) ∧ Again) ↔
    (LateClosure Six ∧ FourTest) := by
  rw [←again_iff,←together,Both]
  apply and_congr_right
  intro _
  rw [Donors.donor_requests]
  exact forall_congr' fun z=>forall_congr' fun t=>forall_congr' fun m=>forall_congr'
    fun k=>(paid_iff (literal (Donors.family t m k))).symm

#print axioms four_requests
#print axioms sharp
end Reentry
end LogicUnity.Lanes.AstraA8.Joint
