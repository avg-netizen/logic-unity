import LogicUnity.CrossRepo.JointPinsWellorderCoreNormal

/-!
# Simultaneous tests on every earlier finite support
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

open AppDyadicCritical
open RealizeQiUniversality (initial root)
variable {L : Leveled}
local notation "stepAt" => @Limit.step (initial L) (root L)

local notation "orbitAt" => kappa (initial L) (root L)
local notation "validAt" => @CountableTest (initial L) (root L)
local notation "belowAt" => @Limit.Less (Set.Iio o) _ (initial L) (root L)
variable {s t : State (Set.Iio o)} {v₀ u₀ : State (Set.Iio o) → Set.Iio o}

local notation "boundedAt" => @Limit.Bounded (Set.Iio o) (initial L) (root L)
local notation "twinAt" => @Limit.Twin (Set.Iio o) _ (initial L) (root L)
local notation "pointAt" => @Limit.single (Set.Iio o) (initial L) (root L)
variable {F G : Finset (Set.Iio o)}

local notation "large" => Seed z (κ 0)
variable {χ τ : Set.Iio o → Set.Iio o}
variable {T : Finset (Set.Iio o) → Set.Iio o → Prop}

variable {Q : (Set.Iio o → Set.Iio o) → Finset (Set.Iio o) → Set.Iio o → Prop}
variable {y : ℕ → Set.Iio o}


def Allows (T : Finset O → O → Prop) (d x : O) := ∀ F, Earlier d F → T F x

theorem many_tests (l : Value z (c₀) f d) (v : d ≤ c₀)
    (h : ∀ F, large (T F)) : large (fun x => Allows T (f x) x) := by
  by_contra b
  let P := fun F x => ¬T F x
  let W := fun (n : ℕ) (x : O) => ∃ F : Finset O, F.card ≤ n ∧ Earlier (f x) F ∧ P F x
  have t : large (fun x => ∃ n, W n x) := by
    refine (large_not z b).mono z ?_
    intro x q
    unfold Allows at q
    push Not at q
    obtain ⟨F,c,s⟩ := q
    exact ⟨F.card,F,le_rfl,c,s⟩
  obtain ⟨n,e⟩ := Seed.pick z W t
  obtain ⟨F,u⟩ := large_finite z (T:=P) l v n e
  obtain ⟨_,k,r⟩ := (u.both z (h F)).witness z
  exact k r

theorem tests_exist (v : d < c₀) (h : ∀ F, large (T F)) :
    ∃ x, Allows T d x := by
  have t := Value.constant z (c₀) d
  rw [show (j) d = d from (A).crit_fix _ _ v] at t
  exact (many_tests z t v.le h).witness z

def LocalTests (Q : (O → O) → Finset O → O → Prop) :=
  (∀ χ F, large (Q χ F)) ∧ ∀ χ τ F, (∀ x ∈ F, χ x = τ x) → Q χ F = Q τ F

theorem LocalTests.choose (h : LocalTests z Q) :
    ∃ χ : O → O, (∀ a < c₀, Allows (Q χ) a (χ a)) ∧ large (fun a => χ a = a) := by
  classical
  let next := fun (a : O) (r : ∀ b : O, b < a → O) =>
    let y := fun b => if t : b < a then r b t else c₀
    if v : a < c₀ then if Allows (Q y) a a then a else
      (tests_exist z v (h.1 y)).choose else a
  let χ := (wellFounded_lt (α:=O)).fix next
  have eq (a : O) (v : a < c₀) :
      Allows (Q χ) a (χ a) ∧ (Allows (Q χ) a a → χ a = a) := by
    let y := fun b => if _ : b < a then χ b else c₀
    have e : Allows (Q y) a = Allows (Q χ) a := by
      funext x
      apply propext
      unfold Allows
      refine forall_congr' fun F => imp_congr_right fun t => ?_
      rw [h.2 y χ F (fun _ k => dif_pos (t _ k))]
    have m : χ a = if Allows (Q y) a a then a else (tests_exist z v (h.1 y)).choose := by
      unfold χ
      rw [WellFounded.fix_eq]
      simp only [next,dif_pos v]
      rfl
    rw [m,←e]
    split
    · exact ⟨‹_›,fun _ => rfl⟩
    exact ⟨(tests_exist z v (h.1 y)).choose_spec,fun t => (‹¬_› t).elim⟩
  have t := many_tests z (Value.refl z (c₀)) le_rfl (h.1 χ)
  exact ⟨χ,fun _ v => (eq _ v).1,((base_seed z).both z t).mono z
    (fun _ w => (eq _ w.1).2 w.2)⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.many_tests
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.LocalTests.choose
