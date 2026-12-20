import LogicUnity.CrossRepo.JointPinsWellorderEvaluate
import LogicUnity.CrossRepo.JointPinsWellorderAlong

/-!
# No descending comparison can take all its values in the rank

Realize each unary term by a target ordinal, then read the
comparisons as a literal descending sequence of ordinals.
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
variable {β : Type*} [LinearOrder β] {r : ℕ → Set.Iio o → β}
variable {x : ℕ → Set.Iio o} {p q y w : Set.Iio o}

theorem Pair.reverse {Q : O → O → Prop} (h : Pair z p q Q) :
    Pair z q p (fun a b => Q b a) := by
  obtain ⟨d,h,v,u,l,m,t⟩ := h
  exact ⟨d,h,u,v,m,l,t⟩

theorem Pair.lt (h : Pair z p q (fun a b => b < a)) : q < p := by
  obtain ⟨d,k,v,u,rfl,rfl,t⟩ := h
  letI : Nonempty (Set.Iio ((j) d)) := ⟨v⟩
  exact ((Pres d).lt_iff_ae u v).mpr t

def Preserves (β : Type*) [LT β] :=
  ∀ r : ℕ → O → β, ∀ x, ¬ Descends z r x

theorem preserves_ordinals : Preserves z O := by
  intro g x h
  choose y u using fun n => evaluate z (g n) (x n)
  have m (n : ℕ) : y (n+1) < y n := by
    have w : Pair z (y n) (x (n+1)) (fun a b => g (n+1) b < a) :=
      (u n).reverse z |>.compose z (h n) (fun _ _ _ e t => t.trans_eq e)
    exact Pair.lt z (w.compose z (u (n+1)) (fun _ _ _ l e => e.symm.trans_lt l))
  exact (wellFounded_iff_isEmpty_descending_chain.mp (wellFounded_lt (α:=O))).false ⟨y,m⟩

theorem Preserves.pull {γ : Type*} [LinearOrder γ] (t : Preserves z β) (e : γ ↪o β) :
    Preserves z γ := by
  intro g x h
  apply t (fun n => e ∘ g n) x
  exact fun n => (h n).mono z (fun _ _ m => e.strictMono m)

theorem Preserves.no_rank (t : Preserves z β) (h : Descends z r x) : False := t r x h


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.preserves_ordinals
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Preserves.pull
