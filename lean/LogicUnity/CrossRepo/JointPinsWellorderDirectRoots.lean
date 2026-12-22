import LogicUnity.CrossRepo.JointPinsWellorderDirectAlgebra
import LogicUnity.CrossRepo.JointPinsWellorderDirectIteration
import LogicUnity.CrossRepo.JointPinsFullLimitStageModel

/-!
# The unique supported realization of the critical calculus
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
local notation "C" => universeComp ho
local notation "B" => movers z
local notation "R" => Self ho
local notation "jumps" => motions («B»:=universeAlgebra ho) z
open AppDyadicCritical RealizeAbstractTables RealizeLaverLists
open RealizeQiUniversality (initial root)
variable (L : Leveled)
local notation "P₀" => Position («D»:=initial L) (root L)
local notation "A₀" => Stages.Arrow («D»:=initial L) (root L)
local notation "f₀" => Stages.factor («D»:=initial L) (root L)

noncomputable def rootAt (F : Finset X) : Move z X := (B X).put F z

theorem orbit_above (F : Finset X) (x : Height z X) :
    ∃ i, x < (ordinals z X).put F (κ i) := by
  obtain ⟨G,d,rfl⟩ := (ordinals z X).full x
  let K := G ∪ F
  obtain ⟨n,l⟩ := orbit_cofinal z ((ordinals z X).send G K d)
  refine ⟨n,?_⟩
  rw [← (ordinals z X).move (show G ⊆ K from Finset.subset_union_left),
    ← (ordinals z X).move (show F ⊆ K from Finset.subset_union_right),put_lt]
  exact l.trans_le (dominates z F K _)

section
variable [WellFoundedLT (Height z X)]

theorem term_at (F : Finset X) (t : LTerm) :
    term (algebra X z) (rootAt z F) t = (B X).put F (term A z t) := by
  induction t with
  | gen => rfl
  | dot s t hs ht =>
    rw [term,hs,ht]
    exact application_put z F _ _

theorem word_at (F : Finset X) (n : ℕ) :
    uWord (algebra X z) (rootAt z F) n = (B X).put F (D n) := by
  rw [← u_eval,← u_eval,term_at]

theorem roots : Roots (algebra X z) (rootAt z) := by
  intro F a h
  rw [word_at]
  change (B X).put F z = application z _ ((B X).put (insert a F) z)
  rw [application_put]
  exact (jump_put (jumps) h z).symm

theorem critical_orbit (F : Finset X) (n : ℕ) :
    kappa (algebra X z) (rootAt z F) n = (ordinals z X).put F (κ n) := by
  rw [← crit_uWord,word_at]
  exact (critical_put z F _).trans (congrArg _ (crit_uWord A z n))

theorem calculus_unique [WellFoundedLT (P₀ X)] :
    ∃! fg : (A₀ X → Move z X) × (P₀ X → Height z X),
      Agrees (calculus L X) f₀ (composition X z) (rootAt z) fg.1 fg.2 :=
  Stages.unique_map L (roots z) (laver X z)

end

variable {z}

theorem realizes (h : Sound z X) :
    letI : WellFoundedLT (Height z X) := (sound_height z X).mp h
    letI : WellFoundedLT (P₀ X) := (precise _).mpr (h.comparisons L).1
    ∃! fg : (A₀ X → Move z X) × (P₀ X → Height z X),
      Agrees (calculus L X) f₀ (composition X z) (rootAt z) fg.1 fg.2 := by
  letI : WellFoundedLT (Height z X) := (sound_height z X).mp h
  letI : WellFoundedLT (P₀ X) := (precise _).mpr (h.comparisons L).1
  exact calculus_unique z L

#print axioms orbit_above
#print axioms term_at
#print axioms word_at
#print axioms roots
#print axioms critical_orbit
#print axioms calculus_unique
#print axioms realizes

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct
