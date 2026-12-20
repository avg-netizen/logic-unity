import LogicUnity.CrossRepo.JointPinsWellorderBeforeCritical

/-!
# Escaping the images of all bounded seeds

A descent cannot repeatedly use values of unary functions at seeds
from a fixed bounded set. These function values need not themselves
be bounded. In particular an image constant or an exact shifted
application can never supply a fresh seed.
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

def Generates (p q : O) := ∃ f : O → O, Pair z p q (fun a b => f a = b)

def FromBelow (d q : O) := ∃ p ≤ d, Generates z p q

theorem Generates.refl (p : O) : Generates z p p := by
  obtain ⟨n,u⟩ := orbit_cofinal z p
  let d := κ n
  let v : Set.Iio ((j) d) := ⟨p,u.trans_le (Horizon.index_strict z.val).le_apply⟩
  exact ⟨id,d,⟨⟨p,u⟩⟩,v,v,rfl,rfl,(Main d).large_univ.mono fun _ _ => rfl⟩

theorem Generates.trans (h : Generates z p q) (u : Generates z q y) :
    Generates z p y := by
  obtain ⟨f,a⟩ := h
  obtain ⟨g,b⟩ := u
  exact ⟨g ∘ f,a.compose z b (fun _ _ _ t w => (congrArg g t).trans w)⟩

theorem Generates.constant (p a : O) : Generates z p ((j) a) := by
  obtain ⟨n,u⟩ := orbit_cofinal z (max p a)
  let d := κ n
  let w : Set.Iio d := ⟨a,(le_max_right ..).trans_lt u⟩
  let q := under z.val d w
  let v : Set.Iio ((j) d) := ⟨p,((le_max_left ..).trans_lt u).trans_le
    (Horizon.index_strict z.val).le_apply⟩
  letI : Nonempty (Set.Iio d) := ⟨w⟩
  letI : Nonempty (Set.Iio ((j) d)) := ⟨v⟩
  exact ⟨fun _ => a,d,inferInstance,v,q,rfl,rfl,
    (Strong.constants (a:=z.val) z.prop w).mono fun _ e => (congrArg Subtype.val e).symm⟩

theorem Generates.shift (p : O) (k : ℕ) : Generates z p ((U) (k+1) p) := by
  obtain ⟨n,u⟩ := orbit_cofinal z p
  let d := κ n
  let v : Set.Iio ((j) d) := ⟨p,u.trans_le (Horizon.index_strict z.val).le_apply⟩
  let q : Set.Iio ((j) d) := ⟨(U) (k+1) p,(decreasing z p (Nat.zero_le _)).trans_lt
    (Horizon.index_strict z.val u)⟩
  letI : Nonempty (Set.Iio d) := ⟨⟨p,u⟩⟩
  exact ⟨(U) k,d,inferInstance,v,q,rfl,rfl,shift_large z k v q rfl⟩

theorem Descends.pulled (h : Descends z r x) {u : ℕ → O}
    (t : ∀ n, Generates z (u n) (x n)) : ∃ g : ℕ → O → β, Descends z g u := by
  unfold Generates at t
  choose f m using t
  refine ⟨fun n => r n ∘ f n,?_⟩
  intro n
  have l : Pair z (u n) (x (n+1)) (fun a b => r (n+1) b < r n (f n a)) :=
    (m n).compose z (h n) (fun _ _ _ e k => k.trans_eq (congrArg (r n) e.symm))
  exact l.compose z ((m (n+1)).reverse z)
    (fun _ _ _ k e => (congrArg (r (n+1)) e).trans_lt k)

theorem Descends.independent [WellFoundedLT β] (h : Descends z r x) (d : O) :
    ∃ n, ∀ m ≥ n, ¬ FromBelow z d (x m) := by
  by_contra! t
  unfold FromBelow at t
  choose a e p b w using t
  let g := fun n => Nat.rec (motive:=fun _ => ℕ) 0 (fun _ i => a i + 1) n
  have l : StrictMono (a ∘ g) := strictMono_nat_of_lt_succ fun n => e (a (g n) + 1)
  obtain ⟨_,k⟩ := (h.subseq z l).pulled z (u := p ∘ g) (fun n => w (g n))
  obtain ⟨n,u⟩ := k.unbounded z d
  exact u.not_ge (b (g n))


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Generates.trans
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Generates.constant
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Generates.shift
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Descends.pulled
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Descends.independent
