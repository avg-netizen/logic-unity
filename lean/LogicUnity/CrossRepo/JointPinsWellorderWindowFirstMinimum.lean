import LogicUnity.CrossRepo.JointPinsWellorderWindowTranslatedMin

/-!
# Normalizing the first nonimage minimum

Choose the least possible value over all countable comparison
graphs. Translation above any lower image point shows that its
upper ground endpoint must be closed under addition.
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

structure Earliest (p d : O) : Prop where
  witness : GapMinimum z p d
  least : ∀ q b, GapMinimum z q b → p ≤ q

theorem GapMinimum.global (h : GapMinimum z p d) :
    ∃ (R : Bounds.Problem) (u : R.Feasible TailAct) (i : ℕ), Bounds.Problem.least u i = p := by
  obtain ⟨_,R,x,i,m,v,rfl⟩ := h
  let u : R.Feasible TailAct := ⟨x,m⟩
  exact ⟨R,u,i,(Bounds.Problem.minimum u m i).antisymm
    (v _ (Bounds.Problem.solves_least u))⟩

theorem earliest_iff : (∃ p d, Earliest z p d) ↔ ¬ Bounds.Solvable act := by
  constructor
  · rintro ⟨p,d,v⟩ b
    obtain ⟨R,u,i,rfl⟩ := v.witness.global z
    exact minimum_no_gap z b u _ ((upper_eq z v.witness.1).symm ▸ v.witness.1)
  intro h
  obtain ⟨R,u,r,_,_,t⟩ := (obstruction_iff z).mpr h
  let S := {q | ∃ b, GapMinimum z q b}
  have v : S.Nonempty := ⟨_,_,((t.next 0).wide z t.solves).2.1,
    R,_,r 1,t.solves,fun _ m => Bounds.Problem.minimum u m _,rfl⟩
  obtain ⟨d,m⟩ := (show ∃ b, GapMinimum z (wellFounded_lt.min S v) b from
    wellFounded_lt.min_mem S v)
  exact ⟨_,d,m,fun _ b w => wellFounded_lt.min_le (show _ ∈ S from ⟨b,w⟩)⟩

theorem Earliest.absorbs (h : Earliest z p d) (u : a < d) : plus z ((j) a) p = p := by
  obtain ⟨b,l,t,m⟩ := h.witness.translate z u
  have v := h.least _ _ m
  have e := v.antisymm (show length ((j) b) p ≤ p from Ordinal.sub_le_self ..)
  refine le_antisymm ?_ (show p.val ≤ _ + p.val from le_add_self)
  have w : plus z ((j) b) p = p :=
    (congrArg (plus z _) e).trans (plus_length z (h.witness.1.bot _ t).le)
  exact (show ((j) a).val + p.val ≤ ((j) b).val + p.val from
    add_le_add_left (show ((j) a).val ≤ ((j) b).val from (Horizon.index_strict z.val l).le) _)
    |>.trans_eq (congrArg Subtype.val w)

theorem Earliest.add_closed (h : Earliest z p d) (u : a < d) (v : b < d) :
    plus z a b < d := by
  apply (Horizon.index_strict z.val).lt_iff_lt.mp
  rw [image_plus]
  exact ((plus_strict z _ (h.witness.1.bot _ v)).trans_eq
    (h.absorbs z u)).trans h.witness.1.top

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.earliest_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Earliest.absorbs
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Earliest.add_closed
