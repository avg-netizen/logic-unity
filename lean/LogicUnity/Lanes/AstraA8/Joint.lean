import LogicUnity.Lanes.AstraA8.Descent
import LogicUnity.Lanes.AstraA7.SavedReturn

namespace LogicUnity.Lanes.AstraA8.Joint
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

open LogicUnity.Lanes.AstraA7.Resumption
variable {P Q : Pat}

/-- An environment may include an arbitrary history. Only the input
specified in its tests is required to be ranked. -/
structure Program where
  Index : Type
  tests : Tests Index
  output : Index → Pat
  valid : ∀ i, tests.useAt i → Ranked (tests.input i) → Valid (output i)

def Produces (b : Program) (P : Pat) :=
  ∃ i, b.tests.useAt i ∧ Ranked (b.tests.input i) ∧ b.output i=P

def Pass (b : Program) := Red b.tests b.output

theorem pass_iff {b : Program} : Pass b ↔ ∀ P, Produces b P → A P := by
  constructor
  · rintro r _ ⟨i,u,a,rfl⟩
    exact (ranked_iff_acc (b.valid i u a)).mp (r i u a)
  intro g i u a
  exact (ranked_iff_acc (b.valid i u a)).mpr (g _ ⟨i,u,a,rfl⟩)

/-- Requests are families. Even an infinite family must fit strictly
below a single parent trial. Prefix reasoning may use the parent rank. -/
structure Job where
  run : Program
  ask : Program → Prop
  cover : (∀ b, ask b → Pass b) → Pass run
  bound : Pass run → ∀ b, ask b → ∃ P, Produces run P ∧
    ∀ Q, Produces b Q → TransGen (StepR rawStep) Q P

def Request (a o : Job) :=
  ∃ b, o.ask b ∧ ∀ P, Produces b P ↔ Produces a.run P

variable {a o : Job}

theorem request_bound (e : Request a o) (r : Pass o.run) :
    ∃ P, Produces o.run P ∧ ∀ Q, Produces a.run Q → TransGen (StepR rawStep) Q P := by
  obtain ⟨b,h,eq⟩ := e
  obtain ⟨P,m,g⟩ := o.bound r b h
  exact ⟨P,m,fun Q u=>g Q ((eq Q).mpr u)⟩

def children (P : Pat) (v : Valid P) : Program :=
  ⟨Pat,⟨fun Q=>StepR rawStep Q P,fun _=>base⟩,id,fun _ h _=>raw_call_valid v h.choose_spec⟩

theorem base_rank : Ranked base := RawPairEncoding.pair_patterns_ranked [] (by decide)

/-- A literal implementation is available for every valid program. -/
def literal (b : Program) : Job where
  run := b
  ask := fun a=>∃ P, Produces b P ∧ ∃ v, a=children P v
  cover := by
    intro ih
    apply pass_iff.mpr
    rintro _ ⟨i,u,h,rfl⟩
    refine Acc.intro _ fun Q e=>?_
    exact pass_iff.mp (ih _ ⟨_,⟨i,u,h,rfl⟩,b.valid i u h,rfl⟩) Q ⟨Q,e,base_rank,rfl⟩
  bound := by
    rintro _ _ ⟨P,m,v,rfl⟩
    refine ⟨P,m,?_⟩
    rintro _ ⟨Q,h,_,rfl⟩
    exact .single h

theorem test_exit (n : ¬Pass o.run) :
    ∃ b, o.ask b ∧ ¬Pass b ∧ ∀ a : Job, (∀ P, Produces b P ↔ Produces a.run P) →
      Request a o ∧ ¬Pass a.run := by
  have h := mt o.cover n
  push Not at h
  obtain ⟨b,e,g⟩ := h
  exact ⟨b,e,g,fun a eq=>⟨⟨b,e,eq⟩,fun r=>g (pass_iff.mpr
    (fun P m=>pass_iff.mp r _ ((eq P).mp m)))⟩⟩

theorem acc_iff : Acc Request o ↔ Pass o.run := by
  constructor
  · intro h
    induction h with
    | intro o _ ih =>
      exact o.cover fun b e=>ih (literal b) ⟨b,e,fun _=>Iff.rfl⟩
  intro r
  have aux : ∀ P, Acc (TransGen (StepR rawStep)) P → ∀ a : Job,
      (∀ Q, Produces a.run Q → TransGen (StepR rawStep) Q P) → Acc Request a := by
    intro P h
    induction h with
    | intro P ax ih =>
      intro b lt
      have rb : Pass b.run := pass_iff.mpr fun Q m=>acc_transGen_iff.mp (ax _ (lt Q m))
      refine Acc.intro _ fun a edge=>?_
      obtain ⟨Q,u,l⟩ := request_bound edge rb
      exact ih Q (lt Q u) a l
  refine Acc.intro _ fun a edge=>?_
  obtain ⟨P,u,l⟩ := request_bound edge r
  exact aux _ (acc_transGen_iff.mpr (pass_iff.mp r P u)) a l

def cleanProgram (o : Transform.Op) : Program :=
  ⟨Pat,⟨Transform.Test o,fun V=>o.H++V⟩,o.out,fun _ t _=>t.target⟩

theorem clean_pass (o : Transform.Op) : Pass (cleanProgram o) ↔ Transform.Red o := by
  constructor
  · intro r V v
    exact pass_iff.mp r _ ⟨V,v,(ranked_iff_acc v.valid).mpr v.ranked,rfl⟩
  intro r
  apply pass_iff.mpr
  rintro _ ⟨V,v,_,rfl⟩
  exact r V v

def attachment (o : Transform.Op) : Job where
  run := cleanProgram o
  ask := fun b=>∃ a, Transform.Request a o ∧ b=cleanProgram a
  cover := by
    intro ih
    apply (clean_pass o).mpr
    intro V v
    by_contra bad
    obtain ⟨a,e,n⟩ := Transform.request_failure v bad
    exact n ((clean_pass a).mp (ih _ ⟨a,e,rfl⟩))
  bound := by
    rintro r _ ⟨a,e,rfl⟩
    obtain ⟨V,v,l⟩ := Transform.request_bound e ((clean_pass o).mp r)
    refine ⟨_,⟨V,v,(ranked_iff_acc v.valid).mpr v.ranked,rfl⟩,?_⟩
    rintro _ ⟨U,u,_,rfl⟩
    exact l _ u

theorem attachment_iff (o : Transform.Op) :
    Acc Request (attachment o) ↔ Acc Transform.JumpRequest o :=
  acc_iff.trans ((clean_pass o).trans Transform.jump_iff)

def Copies (D : Pat→Prop) := ∀ Z r, Valid Z → Valid (Z++[r]) → Clean (Z++[r]) →
    D (Z++[r]) → 3≤hd r → Fits r (spanRows Z r) → Ranked Z →
    Acc Request (attachment (Transform.copyOp Z r))

theorem copies_iff {D : Pat→Prop} (cl : Closed D) : Copies D ↔ LateClosure D := by
  constructor
  · intro all Z r vz v c s h go _ a
    have fit := fits_of_copy v h (by
      intro no;unfold Raw.case at go
      rw [if_neg (by simp;have := vz.base_len;omega),if_pos no] at go;contradiction)
    have t := (Transform.copy_test vz v c ((ranked_iff_acc vz).mp a) h fit).1
    have red := (clean_pass _).mp (acc_iff.mp (all Z r vz v c s h fit a))
    apply (ranked_iff_acc v).mpr
    refine Acc.intro _ ?_
    rintro X ⟨i,e⟩
    rw [step_M go (m_run v (clean_pre c (List.prefix_append ..)) h fit) e]
    exact red _ t
  intro late Z r vz v c s h fit a
  apply acc_iff.mpr
  apply (clean_pass _).mpr
  intro V t
  rw [show V=spanRows Z r from t.allowed]
  have az := (ranked_iff_acc vz).mp a
  exact ((ranked_iff_acc v).mp ((clean_iff_lateClosure cl).mpr late _ v c s)).inv
    (Transform.copy_test vz v c az h fit).2

#print axioms acc_iff
#print axioms attachment_iff
#print axioms copies_iff
end LogicUnity.Lanes.AstraA8.Joint
