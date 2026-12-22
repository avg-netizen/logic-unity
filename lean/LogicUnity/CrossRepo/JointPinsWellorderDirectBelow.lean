import LogicUnity.CrossRepo.JointPinsWellorderDirectPad

/-!
# The initial segment below the first threshold tests precisely the earlier stages
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
variable {F G K : Finset X} {a b c : X}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "D" => uWord (universeAlgebra ho) z
local notation "κ" => kappa (universeAlgebra ho) z
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
local notation "Shift" => ordinals z X
variable {i j n : ℕ} {d : Set.Iio o}

abbrev Below (X : Type) [LinearOrder X] := Set.Iio (threshold z X 0)

theorem sound_finite (X : Type) [LinearOrder X] [Finite X] : Sound z X := by
  letI := Fintype.ofFinite X
  rw [sound_height]
  have cover (x : Height z X) : ∃ d, (ordinals z X).put Finset.univ d = x := by
    obtain ⟨F,d,rfl⟩ := (ordinals z X).full x
    exact ⟨_,(ordinals z X).move (Finset.subset_univ _) _⟩
  choose d h using cover
  have w : StrictMono d := fun x y l => (put_lt z Finset.univ _ _).mp (by rwa [h,h])
  exact w.wellFoundedLT

theorem earlier_of_below [NoMaxOrder X] (h : WellFoundedLT (Below z X)) (a : X) :
    Sound z (Set.Iio a) := by
  rw [sound_height]
  constructor
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f,l⟩
  obtain ⟨K,t,m⟩ := pad_below z a (f 0)
  have s := (pad_strict z t).comp_strictAnti (strictAnti_nat_of_succ_lt l)
  exact (wellFounded_iff_isEmpty_descending_chain.mp h.wf).false
    ⟨fun n => ⟨pad z t (f n),(s.antitone (Nat.zero_le n)).trans_lt m⟩,
      fun n => pad_strict z t (l n)⟩

theorem below_of_earlier [NoMaxOrder X] [Nonempty X]
    (t : ∀ a : X, Sound z (Set.Iio a)) : WellFoundedLT (Below z X) := by
  constructor
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f,l⟩
  obtain ⟨a,v⟩ := marker_cofinal z (f 0).val (f 0).prop
  have u (n : ℕ) : (f n).val < marker z a :=
    lt_of_le_of_lt ((strictAnti_nat_of_succ_lt l).antitone (Nat.zero_le n) : f n ≤ f 0) v
  choose g h using fun n => initial z a _ (u n)
  apply (wellFounded_iff_isEmpty_descending_chain.mp ((sound_height z _).mp (t a)).wf).false
  refine ⟨g,fun n => (height_push z (inclusion a)).lt_iff_lt.mp ?_⟩
  rw [h,h]
  exact l n

theorem earlier_iff (X : Type) [LinearOrder X] [Nonempty X] [NoMaxOrder X] :
    WellFoundedLT (Below z X) ↔ ∀ a : X, Sound z (Set.Iio a) :=
  ⟨earlier_of_below z,below_of_earlier z⟩

theorem at_omega : WellFoundedLT (Below z ℕ) :=
  below_of_earlier z (fun _ => sound_finite z _)

theorem first_failure (t : ∀ a : X, Sound z (Set.Iio a))
    [Nonempty X] [NoMaxOrder X] (f : ℕ → Height z X) (l : ∀ n, f (n+1) < f n) (i : ℕ) :
    threshold z X 0 ≤ f i := by
  by_contra! v
  have w := below_of_earlier z t
  apply (wellFounded_iff_isEmpty_descending_chain.mp w.wf).false
  exact ⟨fun k => ⟨f (i+k),((strictAnti_nat_of_succ_lt l).antitone
    (Nat.le_add_right i k)).trans_lt v⟩,fun k => l (i+k)⟩

#print axioms sound_finite
#print axioms earlier_of_below
#print axioms below_of_earlier
#print axioms earlier_iff
#print axioms at_omega
#print axioms first_failure

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
