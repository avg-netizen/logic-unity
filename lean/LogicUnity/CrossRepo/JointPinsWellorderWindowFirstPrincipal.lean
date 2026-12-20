import LogicUnity.CrossRepo.JointPinsWellorderWindowFirstReach

/-!
# The least possible nonimage value is itself closed under addition

At any occupied endpoint, removing an arbitrary initial segment
below the first minimum cannot shorten the solution more than
removing some lower image segment. At the global first failure
all these lower image segments are already absorbed.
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

variable {y t : ℕ → Set.Iio o}
local notation "first" => start (ho:=ho) T
local notation "shiftBase" => fun i => (j) (start (ho:=ho) T (upper z (x i)))

local notation "part" => exactEdges z R x P
local notation "rest" => fun l => length ((j) (start (ho:=ho) T (upper z (x l)))) (x l)

local notation "basis" => fun l => margin T (lower z (upper z (x l)))
local notation "res" => fun l => length (margin T (lower z (upper z (x l)))) (x l)

theorem length_antitone (u : a ≤ b) (p : O) : length b p ≤ length a p := by
  apply Ordinal.sub_le.mpr
  exact (Ordinal.le_add_sub p.val a.val).trans
    (add_le_add_left (show a.val ≤ b.val from u) _)

theorem GapMinimum.shortening (h : GapMinimum z p d) (t : a < lower z d) :
    ∃ b < d, length ((j) b) p ≤ length a p := by
  obtain ⟨R,x,i,m,v,rfl⟩ := h.least_solution z
  obtain ⟨c,u⟩ := (seed_below z h.1.top).witness z
  have e := upper_eq z h.1
  subst d
  obtain ⟨T,w,r⟩ := sync z x a
  have q := prior z m v h.1 w r t
  obtain ⟨S,f,l⟩ := sync z x c
  have g : Based z R x (Reach z R x i) S :=
    ⟨region z m h.1 f.toClosed,f,fun _ s => ⟨c,l,u.trans_le (along_upper z s)⟩⟩
  have b := g.minimum z .refl (fun _ u => v _ u i) (q.subtract z)
  exact ⟨_,start_lt z h.1 f.small,b.trans (length_antitone (le_margin r t) _)⟩

theorem Earliest.lower_eq (h : Earliest z p d) : lower z d = p :=
  (lower_le z h.witness).antisymm (h.least _ _ (lower_spec z ⟨_,h.witness⟩))

theorem Earliest.absorbs_all (h : Earliest z p d) (u : a < p) :
    plus z a p = p := by
  obtain ⟨b,t,v⟩ := h.witness.shortening z (u.trans_eq (h.lower_eq z).symm)
  have r : p = length ((j) b) p :=
    (length_plus z _ _).symm.trans (congrArg (length _) (h.absorbs z t))
  have e := (r.trans_le v).antisymm (show length a p ≤ p from Ordinal.sub_le_self ..)
  exact (congrArg (plus z a) e).trans (plus_length z u.le)

theorem Earliest.value_add_closed (h : Earliest z p d) (u : a < p) (v : b < p) :
    plus z a b < p := (plus_strict z _ v).trans_eq (h.absorbs_all z u)

theorem Earliest.wide (h : Earliest z p d) : κ 1 ≤ breadth p :=
  (lower_wide z ⟨_,h.witness⟩).trans_eq (congrArg breadth (h.lower_eq z))

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.GapMinimum.shortening
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Earliest.absorbs_all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Earliest.value_add_closed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Earliest.wide
