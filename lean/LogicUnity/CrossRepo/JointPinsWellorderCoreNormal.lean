import LogicUnity.CrossRepo.JointPinsWellorderCoreCompression

/-!
# Normality of the first seed on finite initial segments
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


def Earlier (x : O) (F : Finset O) := ∀ y ∈ F, y < x

theorem large_not {P : O → Prop} (h : ¬large P) : large (fun x => ¬P x) := by
  have t : ¬Pair z (c₀) (c₀) (fun a _ => P a) :=
    fun u => h (u.left z (fun _ _ v => v))
  exact (Terms.pair_not z t).left z (fun _ _ v => v)

theorem large_forall {ι : Type*} [Countable ι] (P : ι → O → Prop)
    (h : ∀ i, large (P i)) : large (fun a => ∀ i, P i a) :=
  (Terms.pair_fusion z (fun i a _ => P i a) (fun i => (h i).self z)).left z
    (fun _ _ t => t)

theorem large_pick (t : Value z (c₀) f d) (m : d ≤ c₀) (P : O → O → Prop)
    (h : large (fun x => ∃ i < f x, P i x)) :
    ∃ i < d, large (P i) := by
  classical
  let g := fun x => if w : ∃ i < f x, P i x then w.choose else d
  have w (x) (v : ∃ i < f x, P i x) : g x < f x ∧ P (g x) x := by
    rw [show g x = _ from dif_pos v]
    exact v.choose_spec
  obtain ⟨a,e⟩ := Value.total z (c₀) g
  have r := h.mono z w
  have u : a < d := (e.lt z t).mpr (r.mono z (fun _ q => q.1))
  have b : (j) a = a := (A).crit_fix _ _ (u.trans_le m)
  have k := (e.eq z (Value.constant z (c₀) a)).mp b.symm
  refine ⟨_,u,(r.both z k).mono z ?_⟩
  rintro x ⟨⟨_,v⟩,s⟩
  exact (show g x = a from s) ▸ v

theorem large_finite (t : Value z (c₀) f d) (m : d ≤ c₀) (n : ℕ)
    (h : large (fun x => ∃ F, F.card ≤ n ∧ Earlier (f x) F ∧ T F x)) :
    ∃ F, large (T F) := by
  induction n generalizing T with
  | zero =>
    refine ⟨∅,h.mono z ?_⟩
    rintro x ⟨F,u,_,w⟩
    exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero u) ▸ w
  | succ n ih =>
    by_cases b : large (T ∅)
    · exact ⟨∅,b⟩
    let P := fun i x => ∃ F : Finset O, F.card ≤ n ∧ Earlier (f x) F ∧ T (insert i F) x
    have s : large (fun x => ∃ i < f x, P i x) := by
      refine (h.both z (large_not z b)).mono z ?_
      rintro x ⟨⟨F,u,v,w⟩,q⟩
      obtain ⟨i,y⟩ := Finset.nonempty_iff_ne_empty.mpr
        (show F ≠ ∅ from fun e => q (e ▸ w))
      refine ⟨i,v i y,F.erase i,?_,fun _ p => v _ (Finset.mem_of_mem_erase p),?_⟩
      · rw [Finset.card_erase_of_mem y]
        omega
      rwa [Finset.insert_erase y]
    obtain ⟨i,_,k⟩ := large_pick z t m P s
    obtain ⟨F,r⟩ := ih (T:=fun F => T (insert i F)) k
    exact ⟨_,r⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.large_forall
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.large_pick
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.large_finite
