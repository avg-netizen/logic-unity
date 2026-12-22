import LogicUnity.CrossRepo.JointPinsWellorderWindowBinaryLift
import LogicUnity.CrossRepo.JointPinsWellorderSafeType
import Mathlib.Order.Extension.Well

/-!
# Preservation of well-orders on the rank levels controls all sampled comparisons
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
open Bounds Windows Terms
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : (universeAlgebra ho).A)
local notation "A" => universeAlgebra ho
local notation "κ" => kappa A z
local notation "D" => uWord A z
local notation "V" => levels o
local notation "O" => Set.Iio o
local notation "j" => Horizon.index (Subtype.val z)
local notation "U" => fun i => EmbeddingAlgebra.act A (D i)
local notation "act" => Bounds.actions A z
variable {a b d p q x y : Set.Iio o} {i k n : ℕ}
variable {f g : Set.Iio o → Set.Iio o} {R : Set.Iio o → Set.Iio o → Prop}

/-- Use the bounded two-coordinate images, allowing the predicate itself
to be unbounded in the rank. -/
def LiftRel (R : O → O → Prop) (x y : O) := Pair z x y R

def PreservesWF :=
  ∀ R : O → O → Prop, WellFounded R → WellFounded (LiftRel z R)

def PreservesWO :=
  ∀ R : O → O → Prop, IsWellOrder O R → WellFounded (LiftRel z R)

theorem PreservesWF.wo (h : PreservesWF z) : PreservesWO z :=
  fun R e => h R e.wf

theorem LiftRel.map (h : LiftRel z R p q) (s : Value z p f x)
    (t : Value z q g y) {T : O → O → Prop}
    (r : ∀ a b, R a b → T (f a) (g b)) : LiftRel z T x y := by
  have v : Pair z x q (fun a b => T a (g b)) :=
    Pair.compose z (Pair.reverse z s) h (fun a b c u m => u ▸ r _ _ m)
  exact v.compose z t (fun _ _ _ l e => e ▸ l)

include z in
theorem countable_tags : Nonempty ((ℕ × O) ↪ O) := by
  letI : Infinite O := Infinite.of_injective _ (kappa_strictMono A z).injective
  change Cardinal.mk (ℕ × O) ≤ Cardinal.mk O
  rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0]
  rw [mul_comm, Cardinal.mul_eq_left (Cardinal.aleph0_le_mk _) (Cardinal.aleph0_le_mk _)
    Cardinal.aleph0_ne_zero]

theorem PreservesWO.wf (h : PreservesWO z) : PreservesWF z := by
  intro R t
  letI : IsWellFounded O R := ⟨t⟩
  obtain ⟨T,l,s⟩ := IsWellFounded.exists_well_order_ge R
  exact (h T s).mono (fun _ _ w => Pair.mono z w (fun _ _ r => l _ _ r))

theorem PreservesWF.preserves (h : PreservesWF z) (β : Type*) [LT β]
    [WellFoundedLT β] : Preserves z β := by
  intro r w s
  obtain ⟨e⟩ := countable_tags z
  letI : Nonempty O := ⟨κ 0⟩
  let v : O → β := Function.uncurry r ∘ Function.invFun e
  have ve (n) (a) : v (e (n,a)) = r n a := by
    simp only [v,Function.comp_apply,Function.leftInverse_invFun e.injective (n,a),
      Function.uncurry_apply_pair]
  let T : O → O → Prop := fun a b => v a < v b
  have t : WellFounded T := InvImage.wf v wellFounded_lt
  choose y u using fun n => Value.total z (w n) (fun b => e (n,b))
  apply (wellFounded_iff_isEmpty_descending_chain.mp (h _ t)).false
  refine ⟨y,fun n => LiftRel.map z (Pair.reverse z (s n)) (u (n+1)) (u n) ?_⟩
  intro a b l
  change v (e (n+1,a)) < v (e (n,b))
  rwa [ve,ve]

theorem all_ranks_iff : PreservesWO z ↔ Preserves z Ordinal.{u+1} := by
  refine ⟨fun h => h.wf z |>.preserves z _,?_⟩
  intro h
  apply PreservesWF.wo
  intro R t
  letI : IsWellFounded O R := ⟨t⟩
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨f,v⟩
  apply h (fun _ => IsWellFounded.rank R) f
  intro n
  exact Pair.mono z (Pair.reverse z (v n)) fun _ _ u => IsWellFounded.rank_lt_of_rel u

theorem all_safe_iff : PreservesWO z ↔ ∀ α, Safe z α := by
  rw [all_ranks_iff]
  constructor
  · rintro h _ _ ⟨f,rfl,t⟩ _
    exact h (Term.val ∘ f) (Term.arg ∘ f) (fun n => Pair.reverse z (t n))
  intro h r f m
  have v := h (⨆ a : O, succ (r 0 a))
  exact v _ (Descending z m 0) (SeedAll z _ _ (fun a =>
    (Order.lt_succ _).trans_le (Ordinal.le_iSup (fun x => succ (r 0 x)) a)))

theorem PreservesWO.solvable (h : PreservesWO z) : Solvable act :=
  (noTrace_iff z).mp fun _ _ _ t => (all_ranks_iff z).mp h _ _ t.down

theorem PreservesWO.tests (h : PreservesWO z) : Critical ∧ Tables :=
  ⟨(h.solvable z).critical,(h.solvable z).tables⟩

#print axioms all_ranks_iff
#print axioms all_safe_iff
#print axioms PreservesWO.solvable
#print axioms PreservesWO.tests
#print axioms PreservesWF.wo
#print axioms LiftRel.map
#print axioms countable_tags
#print axioms PreservesWO.wf
#print axioms PreservesWF.preserves

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
