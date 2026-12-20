import LogicUnity.CrossRepo.JointPinsWellorderWindowAdjacent

/-!
# All implications of a family of upper bounds

Every word in the shifted actions supplies a source interval,
and the same word in the ground actions supplies its upper
bound. Taking the least of these bounds yields the greatest
global projection respecting the prescribed family.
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

local notation "PAdd" => Ordinal.IsPrincipal (· + ·)

variable {i l : ℕ} {y : ℕ → Set.Iio o}
variable {F G : ℕ → ℕ → Prop}
local notation "shifted" => Bounds.tail (Bounds.actions A z)

variable {W : Ultrafilter (ℕ × ℕ)}
local notation "Edges" => Set (ℕ × ℕ)

variable {f g : Set.Iio o → Set.Iio o}

variable {w : List ℕ} {B : Set (Set.Iio o × Set.Iio o)}

noncomputable def ground : List ℕ → O → O
  | [], a => a
  | k::w, a => (U) k (ground w a)

theorem Projection.word (h : Projection z f) (w : List ℕ) (a : O) :
    f (product z w a) ≤ ground z w (f a) := by
  induction w with
  | nil => exact le_rfl
  | cons k w ih =>
    exact (h.moves k _).trans (((A).act_strictMono (D k)).monotone ih)

theorem product_orbit (t : κ 1 ≤ p) (n : ℕ) : ∃ w, κ (n+1) ≤ product z w p := by
  induction n with
  | zero => exact ⟨[],t⟩
  | succ n ih =>
    obtain ⟨w,l⟩ := ih
    refine ⟨0::w,?_⟩
    exact (next_critical z (k:=1) (n:=n+1) (by omega)).ge.trans
      (((A).act_strictMono (D 1)).monotone l)

def Spread (B : Set (O × O)) := ∃ p r, (p,r) ∈ B ∧ κ 1 ≤ p

def costs (B : Set (O × O)) (a : O) :=
  {c | ∃ p r, (p,r) ∈ B ∧ ∃ w, a ≤ product z w p ∧ c = ground z w r}

theorem Spread.nonempty (h : Spread z B) (a : O) : (costs z B a).Nonempty := by
  obtain ⟨n,t⟩ := orbit_cofinal z a
  obtain ⟨p,r,m,u⟩ := h
  obtain ⟨w,v⟩ := product_orbit z u n
  exact ⟨_,p,r,m,w,(t.trans_le (kappa_lt_succ A z n).le).le.trans v,rfl⟩

noncomputable def ceilingMap (h : Spread z B) (a : O) :=
  wellFounded_lt.min (costs z B a) (h.nonempty z a)

theorem price (h : Spread z B) (a : O) : ceilingMap z h a ∈ costs z B a :=
  wellFounded_lt.min_mem _ _

theorem ceilingMap_le (h : Spread z B) (r : (p,d) ∈ B) (v : a ≤ product z w p) :
    ceilingMap z h a ≤ ground z w d :=
  wellFounded_lt.min_le (show ground z w d ∈ costs z B a from ⟨p,d,r,w,v,rfl⟩)

theorem ceiling_projection (h : Spread z B) : Projection z (ceilingMap z h) := by
  constructor
  · intro a b t
    obtain ⟨p,d,r,w,v,e⟩ := price z h b
    exact (ceilingMap_le z h r (t.trans v)).trans_eq e.symm
  intro k a
  obtain ⟨p,d,r,w,v,e⟩ := price z h a
  rw [e]
  exact ceilingMap_le z h (w:=k::w) r (((A).act_strictMono (D (k+1))).monotone v)

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Projection.word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.product_orbit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.ceilingMap_le
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.ceiling_projection
