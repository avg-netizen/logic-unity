import LogicUnity.CrossRepo.JointPinsWellorderSupply
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Singleton roots cover every bounded collection of names

A point represented below x has an explicit preimage under the
singleton root at x, obtained by appending x to its support.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

variable [WellFoundedLT α] {B : EmbeddingAlgebra.{v,w} α}
variable {J g : B.A}

variable {r : Finset X → B.A}

theorem Roots.singleton_square (v : Roots B r) (x : X) : B.app (r {x}) (r {x}) = r ∅ := by
  have h := v ∅ x (by simp)
  simpa [pos,uWord] using h.symm

theorem Roots.singleton_word (v : Roots B r) (w : ∀ y ∈ F, y < x) :
    r {x} = uWord B (r (insert x F)) F.card := by
  induction F using Finset.induction_on with
  | empty => rfl
  | insert y F h ih =>
    have l := w _ (Finset.mem_insert_self ..)
    have q : y ∉ insert x F := by simp [l.ne,h]
    rw [ih (fun t ht => w t (Finset.mem_insert_of_mem ht)),
      v _ _ q,←u_eval,term_left,u_eval,pos_left l.le,
      Products.Abstract.jj _ (limit_pos F y),Finset.card_insert_of_notMem h,Finset.insert_comm x y F]

namespace RootCover
variable (z)
variable [WellFoundedLT (Position z X)]

theorem preimage (w : ∀ y ∈ F, y < x) (n : ℕ) :
    (algebra X z).act (factor z {x}) ((levels z X).put (insert x F) n) =
      (levels z X).put F n := by
  rw [(factors z).singleton_word w,word_factor]
  change act z _ _ = _
  rw [act_put,← max_pos w]
  exact jump_put (points z) (max_fresh w) _

theorem ofLimit (bound : ∀ S : Set X, S.Countable → ∃ x, ∀ y ∈ S, y < x) :
    RootCover (algebra X z) (factor z ∅) := by
  intro S small
  haveI : Countable S := small.to_subtype
  choose F n rep using fun a : S => (levels z X).full a.val
  obtain ⟨x,h⟩ := bound (⋃ a : S, (F a : Set X))
    (Set.countable_iUnion (fun a => (F a).countable_toSet))
  refine ⟨factor z {x},(factors z).singleton_square x,?_⟩
  intro a t
  let b : S := ⟨a,t⟩
  have w : ∀ y ∈ F b, y < x :=
    fun y u => h y (Set.mem_iUnion.mpr ⟨b,u⟩)
  exact ⟨_,(preimage z w (n b)).trans (rep b)⟩

open Ordinal

theorem bound (S : Set FirstUncountable) (small : S.Countable) :
    ∃ x, ∀ y ∈ S, y < x := by
  haveI : Countable S := small.to_subtype
  let f : S → Ordinal.{0} := fun y => typein (α:=FirstUncountable) (· < ·) y.val
  have h : ⨆ y, f y < ω₁ := iSup_lt_omega_one (fun y => typein_lt_self y.val)
  have t : (⨆ y, f y) + 1 < typeLT FirstUncountable := by
    exact ((Cardinal.isSuccLimit_omega _).add_one_lt h).trans_eq (type_toType _).symm
  refine ⟨enum (α:=FirstUncountable) (· < ·) ⟨_,t⟩,?_⟩
  intro y u
  rw [← typein_lt_typein (α:=FirstUncountable) (· < ·),typein_enum]
  exact (Ordinal.le_iSup f ⟨y,u⟩).trans_lt (lt_add_one _)

end RootCover

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Roots.singleton_word
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.preimage
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.ofLimit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.RootCover.bound
