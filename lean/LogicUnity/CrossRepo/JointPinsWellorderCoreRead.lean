import LogicUnity.CrossRepo.JointPinsWellorderCore

/-!
# Pulling back countably many levels within the same core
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

def ReadCore (p q : O) (k : Option ℕ) (a b : O) :=
  Core z a ∧ (p < q → a < b) ∧ match k with
    | none => q = (j) p → b = p
    | some i => q = (U) (i+1) p → b = (U) i a

theorem read_core (t : Core z p) (q : O) (k : Option ℕ) :
    Pair z p q (ReadCore z p q k) := by
  have d : Pair z p q (fun a b => p < q → a < b) := by
    by_cases e : p < q
    · exact (Pair.reverse z (pair_permits z (k:=none) e)).mono z (fun _ _ h _ => h)
    exact (Terms.pair_all z _ _).mono z (fun _ _ _ l => (e l).elim)
  apply Pair.first z _ (t.closed z)
  apply Terms.pair_and z d
  cases k with
  | none =>
    by_cases e : q = (j) p
    · exact ((Terms.pair_all z p q).last z (seed_exact z e)).mono z
        (fun _ _ h _ => h.2)
    exact (Terms.pair_all z _ _).mono z (fun _ _ _ l => (e l).elim)
  | some k =>
    by_cases e : q = (U) (k+1) p
    · subst q
      exact (shift_pair z p k).mono z (fun _ _ h _ => h.symm)
    exact (Terms.pair_all z _ _).mono z (fun _ _ _ l => (e l).elim)

noncomputable def within (k : ℕ) (a : CoreOrd) : CoreOrd :=
  ⟨(U) k a.val,a.prop.action z k⟩

theorem read_set (T : Set CoreOrd) (c : T.Countable) :
    ∃ f : CoreOrd → CoreOrd, StrictMonoOn f T ∧
      (∀ a ∈ T, within z 0 a ∈ T → f (within z 0 a) = a) ∧
      (∀ k a, a ∈ T → within z (k+1) a ∈ T → f (within z (k+1) a) = within z k (f a)) := by
  classical
  rcases T.eq_empty_or_nonempty with e|e
  · subst T
    exact ⟨id,by simp [StrictMonoOn]⟩
  letI := c.to_subtype
  letI : Nonempty T := e.to_subtype
  let x := fun a : T => a.val.val
  obtain ⟨g,w⟩ := generated_sample z x (fun a => (a.val.prop.origin z).bound z)
    (fun a b => ReadCore z (x a) (x b)) (fun a b => read_core z a.val.prop _)
  let f := fun a : CoreOrd => if t : a ∈ T then
    (⟨g ⟨a,t⟩,(w ⟨a,t⟩ ⟨a,t⟩ none).1⟩ : CoreOrd) else a
  have y (a) (t : a ∈ T) : (f a).val = g ⟨a,t⟩ := by simp [f,t]
  refine ⟨f,?_,?_,?_⟩
  · intro a l b t u
    change (f a).val < (f b).val
    rw [y a l,y b t]
    exact (w ⟨a,l⟩ ⟨b,t⟩ none).2.1 u
  · intro a l t
    apply Subtype.ext
    rw [y _ t]
    exact (w ⟨a,l⟩ ⟨_,t⟩ none).2.2 rfl
  intro k a l t
  apply Subtype.ext
  change (f _).val = (U) k (f a).val
  rw [y _ t,y _ l]
  exact (w ⟨a,l⟩ ⟨_,t⟩ (some k)).2.2 rfl


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.read_core
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.read_set
