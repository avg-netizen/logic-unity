import LogicUnity.CrossRepo.JointPinsWellorderSeedPair
import LogicUnity.CrossRepo.JointPinsWellorderDyad

/-!
# Composing comparisons and passing to subsequences

Taking two samples at a common higher cut gives transitivity. A
descent must eventually leave every bounded set of seeds, since
a whole bounded subsequence admits one common sample.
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

theorem Pair.mono {Q T : O → O → Prop} (h : Pair z p q Q) (m : ∀ a b, Q a b → T a b) :
    Pair z p q T := by
  obtain ⟨d,l,v,u,t,e,k⟩ := h
  exact ⟨d,l,v,u,t,e,k.mono fun _ c => m _ _ c⟩

theorem Pair.compose {Q T W : O → O → Prop} (h : Pair z p q Q) (t : Pair z q y T)
    (m : ∀ a b c, Q a b → T b c → W a c) : Pair z p y W := by
  obtain ⟨n,u⟩ := orbit_cofinal z (max p (max q y))
  let d := κ n
  have r : max p (max q y) < (j) d := u.trans_le (Horizon.index_strict z.val).le_apply
  have r' := (le_max_right ..).trans_lt r
  let a : Set.Iio ((j) d) := ⟨p,(le_max_left ..).trans_lt r⟩
  let b : Set.Iio ((j) d) := ⟨q,(le_max_left ..).trans_lt r'⟩
  let c : Set.Iio ((j) d) := ⟨y,(le_max_right ..).trans_lt r'⟩
  letI : Nonempty (Set.Iio d) := ⟨⟨_,u⟩⟩
  exact ⟨d,inferInstance,a,c,rfl,rfl,
    ((pair_at z a b h).inter (pair_at z b c t)).mono fun _ k => m _ _ _ k.1 k.2⟩

theorem Descends.compare (h : Descends z r x) {i k : ℕ} (l : i < k) :
    Pair z (x i) (x k) (fun a b => r k b < r i a) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases (Nat.lt_succ_iff.mp l).eq_or_lt with t|t
    · subst i
      exact h k
    exact (ih t).compose z (h k) (fun _ _ _ v u => u.trans v)

theorem Descends.subseq (h : Descends z r x) {g : ℕ → ℕ} (l : StrictMono g) :
    Descends z (r ∘ g) (x ∘ g) := fun n => h.compare z (l (Nat.lt_succ_self n))

theorem Descends.unbounded [WellFoundedLT β] (h : Descends z r x) (y : O) :
    ∃ n, y < x n := by
  by_contra! b
  obtain ⟨k,t⟩ := orbit_cofinal z y
  let d := κ k
  let g (n : ℕ) : Set.Iio ((j) d) :=
    ⟨x n,((b n).trans_lt t).trans_le (Horizon.index_strict z.val).le_apply⟩
  letI : Nonempty (Set.Iio d) := ⟨⟨_,t⟩⟩
  letI : Nonempty (Set.Iio ((j) d)) := ⟨g 0⟩
  let S := fun n => {s : Set.Iio ((j) d) → Set.Iio d |
    r (n+1) (s (g (n+1))).val < r n (s (g n)).val}
  have m (n : ℕ) : (Main d).Large (S n) :=
    pair_at z (Q := fun a b => r (n+1) b < r n a) (g n) (g (n+1)) (h n)
  obtain ⟨s,u⟩ := (Pres d).fusion S m
  exact (wellFounded_iff_isEmpty_descending_chain.mp (wellFounded_lt (α:=β))).false
    ⟨fun n => r n (s (g n)).val,u⟩

theorem Descends.escapes [WellFoundedLT β] (h : Descends z r x) (y : O) :
    ∃ n, ∀ m ≥ n, y < x m := by
  by_contra! b
  choose a t u using b
  let g := fun n => Nat.rec (motive:=fun _ => ℕ) (a 0) (fun _ i => a (i+1)) n
  have l : StrictMono g := strictMono_nat_of_lt_succ fun n => t (g n + 1)
  obtain ⟨n,m⟩ := (h.subseq z l).unbounded z y
  cases n with
  | zero => exact m.not_ge (u 0)
  | succ n => exact m.not_ge (u (g n + 1))


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Pair.compose
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Descends.compare
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Descends.unbounded
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Descends.escapes
