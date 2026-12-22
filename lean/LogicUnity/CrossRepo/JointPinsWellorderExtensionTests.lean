import LogicUnity.CrossRepo.JointPinsWellorderExtensionOrder
import LogicUnity.CrossRepo.JointPinsWellorderWindowOrigin
import LogicUnity.CrossRepo.JointPinsWellorderGapStep

/-!
# Countable tests at two arbitrary levels reduce to tests at a common seed
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
open Bounds Windows Terms
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)
local notation "act" => Bounds.actions A z
variable {a b d p q x y : Set.Iio o} {i k n : ℕ}
variable {f g : Set.Iio o → Set.Iio o} {R : Set.Iio o → Set.Iio o → Prop}

variable {P Q : Set.Iio o → Prop}

theorem Seed.not_iff : Seed z p (fun a => ¬P a) ↔ ¬Seed z p P := by
  constructor
  · intro t h
    obtain ⟨_,l,v⟩ := (t.both z h).witness z
    exact l v
  exact fun t => (seed_either z p P).resolve_left t

theorem Seed.and_iff : Seed z p (fun a => P a ∧ Q a) ↔ Seed z p P ∧ Seed z p Q :=
  ⟨fun t => ⟨t.mono z (fun _ h => h.1),t.mono z (fun _ h => h.2)⟩,
   fun t => t.1.both z t.2⟩

theorem Seed.fixed (m : Prop) : Seed z p (fun _ => m) ↔ m :=
  ⟨fun t => (t.witness z).choose_spec,fun t => SeedAll z _ _ (fun _ => t)⟩

theorem Seed.some_iff {ι : Type*} [Countable ι] (F : ι → O → Prop) :
    Seed z p (fun a => ∃ i, F i a) ↔ ∃ i, Seed z p (F i) := by
  refine ⟨Seed.pick z F,?_⟩
  rintro ⟨i,t⟩
  exact t.mono z (fun _ h => ⟨i,h⟩)

theorem Seed.all_iff {ι : Type*} [Countable ι] (F : ι → O → Prop) :
    Seed z p (fun a => ∀ i, F i a) ↔ ∀ i, Seed z p (F i) := by
  refine ⟨fun t i => t.mono z (fun _ h => h i),?_⟩
  intro h
  by_contra e
  have r := (Seed.not_iff z).mpr e
  simp only [not_forall] at r
  obtain ⟨i,t⟩ := (Seed.some_iff z (fun i a => ¬F i a)).mp r
  exact (Seed.not_iff z).mp t (h i)

theorem Seed.imp_fixed (h : Prop) :
    Seed z p (fun a => h → P a) ↔ (h → Seed z p P) :=
  ⟨fun u t => u.mono z (fun _ w => w t),fun u => by
    by_cases t : h
    · exact (u t).mono z fun _ w _ => w
    exact SeedAll z _ _ fun _ l => (t l).elim⟩

theorem LiftRel.put (u : Value z p f x) (v : Value z p g y)
    (t : Seed z p (fun a => R (f a) (g a))) : LiftRel z R x y := by
  have m : Pair z p y (fun a b => R (f a) b) :=
    Pair.mono z (Pair.first z v t) (fun _ _ e => e.2 ▸ e.1)
  exact Pair.compose z (Pair.reverse z u) m fun _ _ _ e l => e ▸ l

theorem LiftRel.read (u : Value z p f x) (v : Value z p g y) :
    LiftRel z R x y ↔ Seed z p (fun a => R (f a) (g a)) := by
  refine ⟨?_,LiftRel.put z u v⟩
  intro h
  by_contra e
  have r := LiftRel.put z (R:=fun a b => ¬R a b) u v ((Seed.not_iff z).mpr e)
  obtain ⟨_,_,w,m⟩ := Pair.witness z (Terms.pair_and z h r)
  exact m w

#print axioms Seed.not_iff
#print axioms Seed.and_iff
#print axioms Seed.fixed
#print axioms Seed.some_iff
#print axioms Seed.all_iff
#print axioms Seed.imp_fixed
#print axioms LiftRel.put
#print axioms LiftRel.read

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
