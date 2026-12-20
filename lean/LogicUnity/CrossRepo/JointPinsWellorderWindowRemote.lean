import LogicUnity.CrossRepo.JointPinsWellorderWindowFiber
import LogicUnity.CrossRepo.JointPinsWellorderTermLeast

/-!
# Large final intervals pass to the image

For a putative countable final interval at the image point,
choose a generator for each of its elements generated from the
lower endpoint. A single diagonal function misses every choice.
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

theorem Remote.avoid (h : Remote d) {ι : Type*} [Countable ι] (f : ι → O → O) :
    ∃ g : O → O, ∀ a < d, a < g a ∧ g a < d ∧ ∀ i, g a ≠ f i a := by
  have u (a) : ∃ b, a < d → a < b ∧ b < d ∧ ∀ i, b ≠ f i a := by
    by_cases p : a < d
    · by_contra! t
      apply h _ p
      refine ((Set.countable_range (fun i => f i a)).insert a).mono ?_
      rintro b ⟨m,l⟩
      rcases m.eq_or_lt with r|r
      · exact .inl r.symm
      obtain ⟨i,w⟩ := (t b).2 r l
      exact .inr ⟨i,w.symm⟩
    exact ⟨a,fun e => (p e).elim⟩
  choose g t using u
  exact ⟨g,t⟩

theorem Remote.image (h : Remote d) : Remote ((j) d) := by
  intro p l w
  let S := Set.Ico p ((j) d)
  letI : Countable S := w.to_subtype
  have m (x : S) : ∃ f : O → O, Generates z p x.val →
      Pair z p x.val (fun a b => f a = b) := by
    by_cases r : Generates z p x.val
    · obtain ⟨f,u⟩ := r
      exact ⟨f,fun _ => u⟩
    exact ⟨id,fun t => (r t).elim⟩
  choose f t using m
  obtain ⟨g,u⟩ := h.avoid f
  obtain ⟨q,v⟩ := evaluate z g p
  have a := v.first z (seed_below z l)
  have b : p < q := Pair.lt z ((a.reverse z).mono z (fun _ _ e => (u _ e.1).1.trans_eq e.2))
  have c : q < (j) d := Seed.lt z <| (a.reverse z).left z
    (fun _ _ e => e.2.symm.trans_lt (u _ e.1).2.1)
  let s : S := ⟨q,b.le,c⟩
  obtain ⟨_,_,⟨i,j'⟩,r⟩ := (Terms.pair_and z a (t s ⟨g,v⟩)).witness z
  exact (u _ i).2.2 s (j'.trans r.symm)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Remote.avoid
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.Remote.image
