import LogicUnity.CrossRepo.JointPinsWellorderStart
import LogicUnity.CrossRepo.JointPinsFullLimitSteel
import LogicUnity.CrossRepo.JointPinsFullLimitCanonical
import LogicUnity.CrossRepo.JointPinsWellorderHigh
import LogicUnity.CrossRepo.JointPinsWellorderRise

/-!
# Testing all table positions with a single initial arrow

A root model passes the entry test exactly when each nested sequence
of its own roots, multiplied successively on the right starting at
r(∅), has partial products with cofinal critical points.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeDyadicSlots (level mark start mark_lt level_mark move_mark encode label)
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X]
variable {α : Type v} [LinearOrder α] [WellFoundedLT α]
variable {B : EmbeddingAlgebra.{v,w} α} {r : Finset X → B.A}
variable {F G : Finset X} {p q : State X} {a c : B.A} {b : α}
variable (L : Leveled)
local notation "zₛ" => (gen L)
local notation "Dₛ" => (system L)


def RootChains (B : EmbeddingAlgebra α) (r : Finset X → B.A) : Prop :=
  ∀ (u : ℕ → Finset X) (f : ℕ → B.A), u 0 = ∅ → Monotone u →
    f 0 = r ∅ → (∀ i, f (i+1) = B.app (f i) (r (u (i+1)))) →
      ∀ b, ∃ i, b ≤ B.crit (f i)

variable (v : Roots B r)
include L v

theorem start_iff_chains : Start B r ↔ RootChains B r := by
  constructor
  · intro h u f base m e step b
    by_contra! bounded
    have named (i : ℕ) : ∃ t, f i = term B (r (u i)) t := by
      induction i with
      | zero => exact ⟨.gen,by rw [base,e];rfl⟩
      | succ i ih =>
        obtain ⟨t,k⟩ := name_above L v (m (Nat.le_succ i)) ih
        exact ⟨.dot t .gen,by rw [step,k];rfl⟩
    let w (i : ℕ) := (u i,f i)
    have d (i : ℕ) : RootStep B r b (w (i+1)) (w i) :=
      ⟨m (Nat.le_succ _),named _,bounded _,step _⟩
    exact (not_acc_iff_exists_descending_chain.mpr
      ⟨w,Prod.ext base e,d⟩) (h b)
  intro h b
  by_contra no
  obtain ⟨w,e,d⟩ := not_acc_iff_exists_descending_chain.mp no
  obtain ⟨i,l⟩ := h (fun i => (w i).1) (fun i => (w i).2) (congrArg Prod.fst e)
    (monotone_nat_of_le_succ (fun i => (d i).1)) (congrArg Prod.snd e)
    (fun i => (d i).2.2.2) b
  exact (d i).2.2.1.not_ge l

theorem entries_iff_chains (cof : ∀ x, ∃ i, x < gamma B (r ∅) i) :
    WellFounded (Less (X:=X) (D:=Dₛ) zₛ) ↔ RootChains B r :=
  (entries_iff_start L v cof).trans (start_iff_chains L v)

omit v [LinearOrder X] in
theorem first_chains {r : Finset ℕ → B.A} (v : Roots B r)
    (cof : ∀ x, ∃ i, x < gamma B (r ∅) i) :
    JointPinsWellorder.HighBlock L ↔ RootChains B r :=
  (JointPinsWellorder.high_iff_same L).trans
    ((first_slots L).symm.trans (entries_iff_chains L v cof))

omit L v in
theorem model_invariance {β : Type*} [LinearOrder β] [WellFoundedLT β]
    {B' : EmbeddingAlgebra β} {s : Finset X → B'.A}
    (v : Roots B r) (w : Roots B' s)
    (cof : ∀ x, ∃ i, x < gamma B (r ∅) i)
    (cof' : ∀ x, ∃ i, x < gamma B' (s ∅) i) :
    RootChains B r ↔ RootChains B' s := by
  have t := (le_iff B (r ∅)).mpr (fun _ => cof _)
  exact (entries_iff_chains t v cof).symm.trans (entries_iff_chains t w cof')

def IteratedRoots (X : Type) [LinearOrder X] :=
  ∃ (α : Type) (_ : LinearOrder α) (_ : WellFoundedLT α)
    (B : EmbeddingAlgebra.{0,0} α) (r : Finset X → B.A),
    Roots B r ∧ (∀ x, ∃ i, x < gamma B (r ∅) i) ∧ RootChains B r

omit v in
theorem iterated_iff :
    IteratedRoots X ↔ WellFounded (Less (X:=X) (D:=Dₛ) zₛ) := by
  constructor
  · rintro ⟨α,_,_,B,r,g,c,w⟩
    exact (entries_iff_chains L g c).mpr w
  intro h
  letI := (precise (X:=X) (D:=Dₛ) zₛ).mpr h
  exact ⟨Position (D:=Dₛ) zₛ X,inferInstance,inferInstance,algebra (D:=Dₛ) X zₛ,
    factor (D:=Dₛ) zₛ,factors _,factor_cofinal _ ∅,
    (entries_iff_chains L (factors _) (factor_cofinal _ ∅)).mp h⟩

omit L v in
theorem tables_iff_iterated :
    Tables ↔ ∀ (X : Type) [LinearOrder X] [WellFoundedLT X], IteratedRoots X := by
  constructor
  · rintro ⟨L,h⟩ X _ _
    exact (iterated_iff L).mpr (from_countable _ h _)
  intro h
  obtain ⟨α,_,_,B,r,_,c,_⟩ := h ℕ
  have t := (le_iff B (r ∅)).mpr (fun _ => c _)
  exact ⟨t,fun X _ _ _ => (iterated_iff t).mp (h X)⟩

omit L v in
theorem tables_iff_critical_chains :
    Tables ↔ Critical ∧
      ∀ (X : Type) [LinearOrder X] [WellFoundedLT X] [Countable X]
        (α : Type) [LinearOrder α] [WellFoundedLT α] (B : EmbeddingAlgebra.{0,0} α)
        (r : Finset X → B.A), Roots B r → (∀ x, ∃ i, x < gamma B (r ∅) i) →
          RootChains B r := by
  constructor
  · intro h
    obtain ⟨t,k⟩ := h
    exact ⟨lower ⟨t,k⟩,fun X _ _ _ _ _ _ _ _ u c => (entries_iff_chains t u c).mp (k X)⟩
  rintro ⟨h,p⟩
  have f := critical_iff.mp h
  obtain ⟨t,_⟩ := h
  refine ⟨t,fun X _ _ _ => ?_⟩
  obtain ⟨α,_,_,B,r,u,c⟩ := f X
  exact (entries_iff_chains t u c).mpr (p X α B r u c)

omit L v in
theorem tables_iff_critical_no_rise :
    Tables ↔ Critical ∧ ∀ L : Leveled,
      Enumerated (fun p => ∀ k, ¬ (profiles L p).Rising k) := by
  constructor
  · rintro ⟨L,h⟩
    refine ⟨lower ⟨L,h⟩,fun L' X _ _ e => ?_⟩
    have u := (table_chain L').mp h X e
    exact fun k t => (profiles L' _).rising_forces_failure t (u k)
  rintro ⟨⟨L,h⟩,t⟩
  refine ⟨L,(table_chain L).mpr (fun X _ _ e => ?_)⟩
  haveI : WellFoundedLT (profiles L (order e)).Levels := (critical_chain L).mp h X e
  exact ((profiles L (order e)).steel_iff_no_rise).mpr (t L X e)

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.entries_iff_chains
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.first_chains
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.model_invariance
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.tables_iff_iterated
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.tables_iff_critical_chains
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.tables_iff_critical_no_rise
