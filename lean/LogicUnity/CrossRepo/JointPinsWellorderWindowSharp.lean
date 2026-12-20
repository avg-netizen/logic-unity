import LogicUnity.CrossRepo.JointPinsWellorderWindowIncrease

/-!
# Simultaneous realization with strict weak-edge bounds

The same sample preserves weak and strict comparisons to every
labelled image. In particular a tie after sampling is possible
only where the weak inequality was already exact.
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

def Copies (p q a b : O) :=
  (q ≤ p → b ≤ a) ∧ (q < p → b < a)

theorem Copies.reflect (h : Copies p q a b) (t : q ≤ p) (e : b = a) : q = p :=
  t.eq_or_lt.resolve_right (fun l => (h.2 l).ne e)

theorem copy (p q : O) : Pair z p q (Copies p q) := by
  by_cases r : q < p
  · have v : Pair z p q (fun a b => b < a) := pair_permits z (k:=none) r
    exact v.mono z (fun _ _ l => ⟨fun _ => l.le,fun _ => l⟩)
  by_cases t : q ≤ p
  · have v : Pair z p q (fun a b => b ≤ a) := by
      by_contra m
      exact t.not_gt (Pair.lt z (((Terms.pair_not z m).reverse z).mono z
        (fun _ _ b => lt_of_not_ge b)))
    exact v.mono z (fun _ _ l => ⟨fun _ => l,fun w => (r w).elim⟩)
  exact (Terms.pair_all z _ _).mono z (fun _ _ _ =>
    ⟨fun w => (t w).elim,fun w => (r w).elim⟩)

theorem shift_pair (p : O) (k : ℕ) :
    Pair z p ((U) (k+1) p) (fun a b => (U) k a = b) := by
  obtain ⟨n,u⟩ := orbit_cofinal z p
  let d := κ n
  let v : Set.Iio ((j) d) := ⟨p,u.trans_le (Horizon.index_strict z.val).le_apply⟩
  let q : Set.Iio ((j) d) := ⟨(U) (k+1) p,(decreasing z p (Nat.zero_le _)).trans_lt
    (Horizon.index_strict z.val u)⟩
  letI : Nonempty (Set.Iio d) := ⟨⟨p,u⟩⟩
  exact ⟨d,inferInstance,v,q,rfl,rfl,shift_large z k v q rfl⟩

theorem copy_image (p q : O) (k : ℕ) :
    Pair z p q (fun a b => Copies ((U) (k+1) p) q ((U) k a) b) :=
  (shift_pair z p k).compose z (copy z _ _) (fun _ _ _ e w => e.symm ▸ w)

structure Sharp (x y : ℕ → O) (T : Set O) (g : ℕ → O) : Prop where
  realizes : Realizes z x y T g
  ordinary : ∀ i l, Copies (y i) (y l) (g i) (g l)
  shifted : ∀ i k l, Copies ((U) (k+1) (y i)) (y l) ((U) k (g i)) (g l)

theorem realize_sharp (x : ℕ → O) (T : Set O) (t : ∀ i, FromBelow z d (y i)) :
    ∃ g, Sharp z x y T g := by
  let Q := fun i l (k : Option ℕ) a b =>
    Test z (y i) (y l) (margin T (upper z (x i))) (upper z (x i)) k a b ∧
    Copies (y i) (y l) a b ∧ Copies ((U) (k.getD 0+1) (y i)) (y l) ((U) (k.getD 0) a) b
  obtain ⟨g,w⟩ := generated_sample z y t Q (fun _ _ _ =>
    Terms.pair_and z (test z _ _ _ _ _) (Terms.pair_and z (copy z _ _) (copy_image z _ _ _)))
  exact ⟨g,⟨fun i => (w i i none).1.1,fun i => (w i i none).1.2.1,
      fun i l => (w i l none).1.2.2,fun i k l => (w i l (some k)).1.2.2⟩,
    fun i l => (w i l none).2.1,fun i k l => (w i l (some k)).2.2⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.copy_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.realize_sharp
