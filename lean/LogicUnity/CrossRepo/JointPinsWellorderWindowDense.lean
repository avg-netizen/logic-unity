import LogicUnity.CrossRepo.JointPinsWellorderWindowFilter

/-!
# A single seed bound is cofinal inside every reachable gap

Cofinality transfers along an exact weak edge. Thus the image of
the very first ceiling already bounds the seeds needed to round
every reachable value strictly below its own image ceiling.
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

def Dense (a d : O) :=
  ∀ p < (j) d, ∃ q < (j) d, FromBelow z a q ∧ p ≤ q

theorem dense_first (d : O) : Dense z ((j) d) d :=
  fun p t => ⟨p,t,⟨p,t.le,Generates.refl z _⟩,le_rfl⟩

theorem exact_forward (h : ExactCut z d (some k) b) (u : p < (j) d) :
    (U) (k+1) p < (j) b := by
  have m := (shift_pair z p k).first z (seed_below z u)
  exact Seed.lt z <| (m.reverse z).left z (fun _ _ w =>
    w.2.symm.trans_lt ((h.image z).1 _ w.1))

theorem exact_backward (h : ExactCut z d (some k) b) (u : p < (j) b) :
    ∃ q < (j) d, p ≤ (U) (k+1) q := by
  let w (a) := (h.image z).2 a
  have v (a) : ∃ c, a < b → c < d ∧ a ≤ (U) k c := by
    by_cases r : a < b
    · obtain ⟨c,t⟩ := w a r
      exact ⟨c,fun _ => t⟩
    exact ⟨d,fun t => (r t).elim⟩
  choose f t using v
  obtain ⟨q,m⟩ := Value.total z p f
  have s := seed_below z u
  have l := m.comp z (Value.shift z _ k)
  exact ⟨q,(s.push z m (fun _ _ e r => r ▸ (t _ e).1)).lt z,
    ((Value.refl z p).le z l).mpr (s.mono z (fun _ e => (t _ e).2))⟩

theorem Dense.next (t : Dense z a d) (h : ExactCut z d (some k) b) : Dense z a b := by
  intro p u
  obtain ⟨q,l,m⟩ := exact_backward z h u
  obtain ⟨r,e,v,c⟩ := t _ l
  exact ⟨_,exact_forward z h e,v.shift z k,m.trans (((A).act_strictMono (D (k+1))).monotone c)⟩

theorem Step.dense (h : Step z R x i l) (t : Dense z a (ceil (x i))) :
    Dense z a (ceil (x l)) := by
  rcases h with ⟨_,e⟩|⟨k,_,v⟩
  · exact e.symm ▸ t
  exact t.next z v

theorem dense_reach (h : Reach z R x i l) :
    Dense z ((j) (ceil (x i))) (ceil (x l)) := by
  induction h with
  | refl => exact dense_first z _
  | tail _ t ih => exact t.dense z ih

theorem Dense.round_lt (t : Dense z a d) (h : p < (j) d) :
    round z a p < (j) d := by
  obtain ⟨_,m,v,r⟩ := t _ h
  exact (round_le z v r).trans_lt m

theorem Dense.up (t : Dense z a d) (m : a ≤ b) : Dense z b d := by
  intro p u
  obtain ⟨q,l,⟨s,e,v⟩,r⟩ := t _ u
  exact ⟨q,l,⟨s,e.trans m,v⟩,r⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.exact_forward
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.exact_backward
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.dense_reach
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Dense.round_lt
