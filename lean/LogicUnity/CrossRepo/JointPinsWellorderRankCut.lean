import LogicUnity.CrossRepo.JointPinsWellorderPlateau

/-!
# Refutation ranks must cross the order type of all levels

More generally the same cut lies above every order whose unary
comparisons admit no sampled descent.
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
variable {p : Set.Iio o} {x : ℕ → Set.Iio o}
variable {r : ℕ → Set.Iio o → Ordinal.{u+1}} {δ : Ordinal.{u+1}}

variable {N : ℕ}

theorem Plateau.lower (h : Plateau z r x δ N) (m : Descends z r x)
    {β : Type (u+1)} [LinearOrder β] [WellFoundedLT β] [Nonempty β]
    (t : Preserves z β) : typeLT β < δ := by
  classical
  by_contra! b
  let f (a : Ordinal.{u+1}) : β :=
    if l : a < typeLT β then Ordinal.enum (α:=β) (· < ·) ⟨a,l⟩ else Classical.arbitrary _
  have v (a) (e : a < δ) : typein (α:=β) (· < ·) (f a) = a := by
    simp only [f,dif_pos (e.trans_le b),typein_enum]
  let g := fun n => N+n
  have s : StrictMono g := strictMono_nat_of_lt_succ fun _ => Nat.lt_succ_self _
  apply t (fun n => f ∘ r (g n)) (x ∘ g)
  intro n
  have w := (m.subseq z s) n
  have l (k : ℕ) : N ≤ g k := Nat.le_add_right ..
  refine ((w.first z (h.below _ (l n))).last z (h.below _ (l (n+1)))).mono z ?_
  rintro a c ⟨⟨i,u⟩,k⟩
  change f (r (g (n+1)) c) < f (r (g n) a)
  rw [←typein_lt_typein (α:=β) (· < ·),v _ k,v _ i]
  exact u

theorem Plateau.large (h : Plateau z r x δ N) (m : Descends z r x) :
    typeLT O < δ := by
  letI : Nonempty O := ⟨x 0⟩
  exact h.lower z m (preserves_ordinals z)

theorem Plateau.force (h : Plateau z r x δ N) (n : ℕ) (q : O) (m : x n ≤ (j) q)
    (v : Monotone (r n)) : δ ≤ r n q := by
  by_contra! l
  have e : Seed z (x n) (fun a => a ≤ q) := seed_bound z m (fun _ => id)
  obtain ⟨a,w,b⟩ := (e.both z (h.above _ l n)).witness z
  exact b.not_ge (v w)

theorem Descends.rank_large (h : Descends z r x) (n : ℕ) (q : O) (m : x n ≤ (j) q)
    (v : Monotone (r n)) : typeLT O < r n q := by
  obtain ⟨_,_,w⟩ := h.plateau z
  exact (w.large z h).trans_le (w.force z n q m v)


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Plateau.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Plateau.large
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Plateau.force
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Descends.rank_large
