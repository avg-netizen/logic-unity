import LogicUnity.CrossRepo.JointPinsWellorderWindowKeys
import LogicUnity.CrossRepo.JointPinsWellorderWindowEnumerate

/-!
# Inserting a countable hierarchy of ties

The same copy of the key order starts at every base. This
preserves strict constraints even at equal arguments, and all
weak constraints whose higher-order tie comparison is satisfied.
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
namespace Windows
variable {a b d e p q u v : Set.Iio o} {k n : ℕ}
variable {S : Set (Set.Iio o)} {x : ℕ → Set.Iio o} {R : Bounds.Problem}
local notation "act" => Bounds.actions A z


local notation "ceil" => upper z
local notation "back" => inverse z
variable {T : Set (Set.Iio o)}
local notation "low" => margin T
local notation "L" => κ (n+1)
local notation "H" => κ (n+2)
variable {f : Set.Iio o → ℕ → Set.Iio o} {i l : ℕ}
variable {P : ℕ → Prop}
local notation "topAt" => fun y => upper z (x y)
local notation "TailAct" => Bounds.tail (Bounds.actions A z)

variable {y g : ℕ → Set.Iio o} {r : ℕ → Ordinal.{0}}

theorem pad (y : ℕ → O) (r : ℕ → Ordinal.{0}) : ∃ g, Padded z y r g := by
  obtain ⟨Y,l,w,c,v,h⟩ := records y r
  choose F t using starts (Y:=Y) z
  refine ⟨fun i => F (base (y i)) (v i),fun _ => (t _).above _,?_,?_,?_⟩
  · intro i d u b
    exact (t _).below u ((base_spec _).1.trans_lt b) _
  · intro i a m e
    rcases split_le m with b|⟨b,d⟩
    · exact ((t _).below (base_remote _) b _).trans_le ((t _).above _)
    rw [b]
    apply (t _).strict
    apply (h a i).mp
    apply keys_lt.mpr
    rcases d with p|p
    · exact .inl p
    exact .inr ⟨congrArg residue p,e p⟩
  intro i k a m e
  have u : base ((U) k (y i)) = (U) k (base (y i)) := base_image (D k) _
  have q : residue ((U) k (y i)) = residue (y i) := residue_image (D k) _
  have f : F ((U) k (base (y i))) (v i) ≤ (U) k (F (base (y i)) (v i)) :=
    (t _).image (D k) (t _) _
  apply le_trans _ f
  rcases split_le m with b|⟨b,d⟩
  · exact ((t _).below (u ▸ base_remote _) (b.trans_eq u) _).le.trans ((t _).above _)
  rw [b.trans u]
  apply (t _).strict.monotone
  apply le_of_not_gt
  intro p
  have j' := keys_lt.mp ((h i a).mpr p)
  rcases d with m|m
  · exact (keys_lt.mpr (Or.inl (m.trans_eq q)) :
      keys y r a < keys y r i).not_ge ((h i a).mpr p).le
  have a' := (congrArg residue m).trans q
  exact j'.elim a'.symm.not_lt (fun k' => (e m).not_gt k'.2)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.pad
