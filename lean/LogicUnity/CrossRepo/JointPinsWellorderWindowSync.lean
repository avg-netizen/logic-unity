import LogicUnity.CrossRepo.JointPinsWellorderWindowExactPlus

/-!
# Synchronizing a cut in every reachable interval

Closing the countable hull under forward and inverse actions
makes the lower endpoints commute exactly with every weak
dependency. The extra generator can be chosen arbitrarily
far up the first interval.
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

variable {s : ℕ} {g : ℕ → ℕ}
local notation "rounded" => round z d ∘ x
local notation "pruned" => filtered z R (round z d ∘ x)

variable {m : ℕ}
local notation "caps" => cap z n ∘ x
local notation "restricted" => filtered z R (cap z n ∘ x)

local notation "links" => Relation.ReflTransGen (Tie z R x P (cap z n ∘ x))
local notation "sameDrop" => EqualDrop z R x P (cap z n ∘ x)

local notation "sumAt" => liftBinary z (plus z)
local notation "len" => liftBinary z length

theorem image_of_sup (x : ℕ → O) (t : ∀ i, (j) (x i) ≤ b) :
    (j) (sup x) ≤ b := by
  have r := common_upper z (p:=b) (f:=fun i _ => x i)
    (fun i => Value.constant z _ _) (Value.constant z _ (sup x)) t
  exact r.1

structure Synced (x : ℕ → O) (T : Set O) : Prop extends Closed z x T where
  forward : ∀ k, ∀ a ∈ T, (U) k a ∈ T

theorem sync (x : ℕ → O) (a : O) : ∃ T, Synced z x T ∧ a ∈ T := by
  let S : RootCover.SmallSet O := ⟨insert a (Set.range ((ceil) ∘ x)),
    (Set.countable_range _).insert _⟩
  let f : ℕ → O → O := fun k => if k%2 = 0 then back (k/2) else (U) (k/2)
  let T := Solvable.close f S
  refine ⟨T.val,⟨⟨T.prop,fun i => Solvable.inside (.inr (Set.mem_range_self i)),?_⟩,?_⟩,
    Solvable.inside (.inl rfl)⟩
  · intro k b h
    have t := Solvable.more (f:=f) («A»:=S) (2*k) h
    simpa only [f,show 2*k%2 = 0 by omega,if_true,show 2*k/2 = k by omega] using t
  intro k b h
  have t := Solvable.more (f:=f) («A»:=S) (2*k+1) h
  simpa only [f,if_neg (show ¬(2*k+1)%2 = 0 by omega),show (2*k+1)/2 = k by omega] using t

theorem Synced.map (h : Synced z x T) (r : a ∈ T) (t : a < d)
    (c : ExactCut z d (some k) b) : (U) k (low d) = low b := by
  refine le_antisymm ?_ (h.toClosed.next z c)
  obtain ⟨f,s⟩ := (h.small.mono (Set.inter_subset_left (t:=Set.Iio d))).exists_eq_range
    ⟨a,r,t⟩
  have u (i) : f i ∈ T ∩ Set.Iio d := s.symm ▸ Set.mem_range_self i
  have v : low d ≤ sup f := by
    apply margin_le
    intro b w l
    have b' : b ∈ T ∩ Set.Iio d := ⟨w,l⟩
    rw [s] at b'
    obtain ⟨i,rfl⟩ := b'
    exact le_sup (a:=d) (fun i => (show f i < d from (u i).2).le) i
  exact (((A).act_strictMono (D k)).monotone v).trans (image_of_sup (D k) f
    (fun i => le_margin (h.forward _ _ (u i).1) ((c.image z).1 _ (u i).2)))

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.image_of_sup
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.sync
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Synced.map
