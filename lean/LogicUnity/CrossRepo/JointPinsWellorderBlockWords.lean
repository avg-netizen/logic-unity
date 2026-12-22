import LogicUnity.CrossRepo.JointPinsWellorderBlockExtension

/-!
# Elementary actions of every finite mixed word on the next block
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions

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
open RealizeAbstractRestriction
variable {n i j k : ℕ}
local notation "Y₀" => X ⊕ₗ ℕ
local notation "W₀" => Stage z (X ⊕ₗ ℕ)
local notation "G₀" => Stage z X

def weight : Code → ℕ
  | .gen => 1
  | .app _ b => weight b
  | .comp a b => weight b + weight a

def degree : Word X → ℕ
  | .atSet _ c => weight c
  | .app _ b => degree b
  | .comp a b => degree b + degree a

noncomputable def read : Word X → Move z X
  | .atSet F c => (B X).put F (RealizeQiSource.eval C z c)
  | .app a b => application z (read a) (read b)
  | .comp a b => compose z (read a) (read b)

theorem code_shift (F : Finset X) (c : Code) :
    Shifts z ((B X).put F (RealizeQiSource.eval C z c)) (weight c) := by
  induction c with
  | gen => exact root_shift z F
  | app a b i j =>
    rw [RealizeQiSource.eval,← application_put]
    exact i.app j
  | comp a b i j =>
    rw [RealizeQiSource.eval,← compose_put]
    exact i.comp j

theorem translates (s : Word X) : Shifts z (read z s) (degree s) := by
  induction s with
  | atSet F c => exact code_shift z F c
  | app a b i j => exact i.app j
  | comp a b i j => exact i.comp j

theorem degree_eq {s t : Word X} (h : read z s = read z t) : degree s = degree t := by
  have e := translates z s
  rw [h] at e
  exact e.unique (translates z t)

noncomputable def realize (s : Word X) :
    Stage z (X ⊕ₗ ℕ) ↪ₑ[membership] Stage z (X ⊕ₗ ℕ) :=
  extend (u:=read z s) ⟨_,translates z s⟩

theorem on_tail (s : Word X) : Follows z (read z s) (degree s) (realize z s) :=
  by_shift _ (translates z s)

theorem on_old (s : Word X) (x : Stage z X) :
    realize z s (block z x) = block z (action z (read z s) x) := (on_tail z s).old x

theorem fixes_head (s : Word X) : realize z s (head z (X ⊕ₗ ℕ)) = head z (X ⊕ₗ ℕ) :=
  (on_tail z s).fixes (translates z s)

theorem same_map (s t : Word X) : realize z s = realize z t ↔ read z s = read z t :=
  ⟨extend_inj _ _,extend_congr _ _⟩

theorem realization_comp (s t : Word X) :
    realize z (.comp s t) = (realize z s).comp (realize z t) :=
  extend_comp (u:=read z s) (v:=read z t) ⟨_,translates z s⟩ ⟨_,translates z t⟩

theorem realization_braid (s t : Word X) :
    (realize z (.app s t)).comp (realize z s) = (realize z s).comp (realize z t) :=
  extend_braid (u:=read z s) (v:=read z t) ⟨_,translates z s⟩ ⟨_,translates z t⟩

#print axioms code_shift
#print axioms translates
#print axioms degree_eq
#print axioms realize
#print axioms on_tail
#print axioms on_old
#print axioms fixes_head
#print axioms same_map
#print axioms realization_comp
#print axioms realization_braid

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Extensions
