import LogicUnity.CrossRepo.JointPinsWellorderExtensionDecide

/-!
# The exact ordinal cut for the common comparison test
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
universe v
variable {L : Type v} {B B' : PrefixData (Set.Iio o) L}
variable {T T' : PrefixTree (Set.Iio o) L}

theorem order_safe (r : O → O → Prop) [IsWellOrder O r] :
    WellFounded (LiftRel z r) ↔ Safe z (Ordinal.type r) := by
  classical
  constructor
  · rintro h _ ⟨w,rfl,t⟩ e
    let F := fun (n : ℕ) (a : O) =>
      if m : (w n).val a < Ordinal.type r then Ordinal.enum r ⟨_,m⟩ else κ 0
    have b (n) : Terms.Below z (w n) (Ordinal.type r) := Starts.down z t e n
    have l (n a) (v : (w n).val a < Ordinal.type r) :
        Ordinal.typein r (F n a) = (w n).val a := by
      simp only [F,dif_pos v,Ordinal.typein_enum]
    choose y u using fun n => Value.total z (w n).arg (F n)
    apply (wellFounded_iff_isEmpty_descending_chain.mp h).false
    refine ⟨y,fun n => ?_⟩
    have m := Pair.last z (Pair.first z ((t n).pair z) (b (n+1))) (b n)
    apply LiftRel.map z m (u (n+1)) (u n)
    rintro a c ⟨⟨v,d⟩,p⟩
    rw [←Ordinal.typein_lt_typein r,l _ _ v,l _ _ p]
    exact d
  intro h
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨w,t⟩
  let s := fun n => Term.mk (w n) (Ordinal.typein r)
  have l (n : ℕ) : Terms.Lt z (s (n+1)) (s n) :=
    Pair.mono z (t n) (fun _ _ e => (Ordinal.typein_lt_typein r).mpr e)
  exact h (s 0) ⟨s,rfl,l⟩ (SeedAll z _ _ (fun _ => Ordinal.typein_lt_type r _))

noncomputable def challengeType (B : PrefixData O ComparisonQuery) : Ordinal.{u+1} :=
  @Ordinal.type O (challengeOrder z B) (challenge_wellOrder z B)

theorem challenge_type_iff (B : PrefixData O ComparisonQuery) :
    Safe z (challengeType z B) ↔ Solvable act := by
  letI := challenge_wellOrder z B
  exact (order_safe z (challengeOrder z B)).symm.trans (challenge_iff z B)

theorem challenge_invariant (B E : PrefixData O ComparisonQuery) :
    Safe z (challengeType z B) ↔ Safe z (challengeType z E) :=
  (challenge_type_iff z B).trans (challenge_type_iff z E).symm

theorem failure_below (B : PrefixData O ComparisonQuery) (h : ¬Critical) :
    ∃ x, Terms.Starts z x ∧ Terms.Below z x (challengeType z B) := by
  by_contra! t
  apply h
  exact ((challenge_type_iff z B).mp (fun y e m => t y e m)).critical

#print axioms order_safe
#print axioms challenge_type_iff
#print axioms challenge_invariant
#print axioms failure_below

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest
