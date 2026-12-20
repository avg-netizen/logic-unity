import LogicUnity.CrossRepo.JointPinsWellorderFailureBound

/-!
# The first ordinal whose constant lies outside the well-founded part

Any failure in the countable comparison produces such an ordinal.
The first excluded constant is closed under stable operations,
binary Veblen and suprema indexed below the critical point.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language

universe u

namespace Hierarchy

variable {o : Ordinal.{u}}

open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
namespace OrdinalTest

variable {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
variable (z : (universeAlgebra ho).A)
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "Ar" => Self ho
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)


open Bounds
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
local notation "act" => Bounds.actions A z
variable {R : Bounds.Problem} {x : ℕ → Set.Iio o} {i : ℕ}
local notation "Ref" => Bounds.Problem.Refutation
local notation "Win" => Bounds.Problem.Wins
open Terms
variable {r : ℕ → Set.Iio o → Ordinal.{u+1}} {δ α : Ordinal.{u+1}} {N : ℕ}

def Frontier (δ : Ordinal.{u+1}) := ∀ α, Safe z α ↔ α < δ

theorem frontier_of_not (v : ¬ Safe z α) : ∃ δ ≤ α, Frontier z δ := by
  let S := {a | ¬ Safe z a}
  have u : S.Nonempty := ⟨α,v⟩
  let δ := wellFounded_lt.min S u
  have t : ¬ Safe z δ := wellFounded_lt.min_mem S u
  refine ⟨δ,wellFounded_lt.min_le (show α ∈ S from v),?_⟩
  intro β
  refine ⟨fun w => lt_of_not_ge fun l => t (w.mono z l),?_⟩
  intro l
  by_contra b
  exact l.not_ge (wellFounded_lt.min_le (show β ∈ S from b))

theorem Failure.frontier {a : O} (t : Failure z R i a) :
    ∃ δ ≤ R.rank act i a, Frontier z δ :=
  frontier_of_not z (fun h => (t.safe_lt z h).false)

theorem Frontier.bound (w : Frontier z δ) {a : O} (t : Failure z R i a) :
    δ ≤ R.rank act i a :=
  le_of_not_gt fun l => (t.safe_lt z ((w _).mpr l)).false

theorem Frontier.large (w : Frontier z δ) :
    Ordinal.nfp gamma (succ (typeLT O)) < δ :=
  (w _).mp ((Safe.base z).gamma_next z)

theorem Frontier.stable (w : Frontier z δ) {f : Ordinal.{u+1} → Ordinal.{u+1}}
    (u : Terms.Stable z f) (l : α < δ) : f α < δ :=
  (w _).mp (((w _).mpr l).apply z u)

theorem Frontier.veblen (w : Frontier z δ) {β : Ordinal.{u+1}}
    (a : α < δ) (b : β < δ) : Ordinal.veblen α β < δ :=
  (w _).mp (((w _).mpr a).veblen z ((w _).mpr b))

theorem Frontier.sup (w : Frontier z δ) (e : d < κ 0)
    (f : Set.Iio d → Ordinal.{u+1}) (m : ∀ i, f i < δ) :
    (⨆ i, f i) < δ :=
  (w _).mp (Safe.small_sup z e f fun i => (w _).mpr (m i))

theorem Frontier.countable (w : Frontier z δ) {ι : Type} [Countable ι]
    (f : ι → Ordinal.{u+1}) (m : ∀ i, f i < δ) :
    (⨆ i, f i) < δ :=
  (w _).mp (Safe.countable z f fun i => (w _).mpr (m i))

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Failure.frontier
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.stable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.veblen
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.sup
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Frontier.countable
