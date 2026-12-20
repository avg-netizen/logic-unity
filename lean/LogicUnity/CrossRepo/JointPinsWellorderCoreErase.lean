import LogicUnity.CrossRepo.JointPinsWellorderCoreRunGap

/-!
# Removing the least slot from every sufficiently late support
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


variable {i l m r : ℕ}
variable {f g : Set.Iio o → Set.Iio o}
local notation "c₀" => κ 0
local notation "c₁" => κ 1

local notation "CoreOrd" => {a : Set.Iio o // Core z a}

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}

local notation "large" => Seed z (κ 0)
variable {φ ψ : Set.Iio o → Set.Iio o}
variable {G : Set.Iio o → Set.Iio o → Set.Iio o}

open Reindex
variable {σ : ℕ → ℕ}
variable {w : List ℕ}
variable {y : ℕ → Set.Iio o}
local notation "γ" => RealizeAbstractTables.gamma A z

open RootCover (SmallSet)
variable {X : Type} [LinearOrder X] {F G : Finset X} {c d₀ : X}
local notation "CO" => {a : Set.Iio o // Core z a}
local notation "Bag" => SmallSet CO
variable {T : SmallSet {a : Set.Iio o // Core z a}}

variable {B : ℕ → Finset X} {W : ℕ → List ℕ} {I₀ : ℕ → ℕ}
local notation "labelLess" => @Limit.Less X _ (initial L) (root L)
local notation "promote" => @Limit.grow X _ (initial L) (root L)

theorem Insertions.empty (t : Insertions F G w) (h : G = ∅) : w = [] := by
  cases t with
  | nil => rfl
  | next _ _ => exact (Finset.insert_ne_empty _ _ h).elim

theorem Insertions.erase (t : Insertions F G w) (u : c ∈ F) (m : ∀ d ∈ G, c ≤ d) :
    ∃ v, Insertions (F.erase c) (G.erase c) v ∧ w = v.map Nat.succ := by
  induction t with
  | nil => exact ⟨[],.nil,rfl⟩
  | @next G w d h r ih =>
    have l : c < d := lt_of_le_of_ne (m _ (Finset.mem_insert_self ..))
      (fun e => r (e ▸ h.sub u))
    obtain ⟨v,p,e⟩ := ih (fun _ a => m _ (Finset.mem_insert_of_mem a))
    have b : d ∉ G.erase c := fun a => r (Finset.mem_of_mem_erase a)
    have k : Limit.pos G d = Limit.pos (G.erase c) d + 1 := by
      have q := Limit.pos_right (F:=G.erase c) (Finset.notMem_erase c G) l
      rwa [Finset.insert_erase (h.sub u)] at q
    rw [Finset.erase_insert_of_ne l.ne']
    exact ⟨_,p.next b,by rw [e,k,List.map_cons]⟩

theorem supports_mono (p : ∀ n, Insertions (B n) (B (n+1)) (W n)) : Monotone B :=
  monotone_nat_of_le_succ (fun i => (p i).sub)

theorem supports_nonempty (p : ∀ n, Insertions (B n) (B (n+1)) (W n))
    (t : ∀ n, y (n+1) < ground z (W n) (y n)) :
    {c | ∃ i, c ∈ B i}.Nonempty := by
  by_contra q
  have e (i) : B i = ∅ := Finset.not_nonempty_iff_eq_empty.mp (fun u => by
    obtain ⟨x,v⟩ := u
    exact q ⟨x,i,v⟩)
  apply (wellFounded_iff_isEmpty_descending_chain.mp (wellFounded_lt (α:=O))).false
  refine ⟨y,fun n => ?_⟩
  have b := t n
  rw [(p n).empty (e _)] at b
  exact b


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Insertions.erase
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.supports_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.supports_nonempty
