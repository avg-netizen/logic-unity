import LogicUnity.CrossRepo.JointPinsWellorderWindowCofSample

/-!
# Exactly where an action must be discontinuous

Cofinal maps preserve the shortest list length. A continuous
image must therefore have a fixed shortest length. Conversely
short cofinal lists already witness continuity.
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

theorem ListsBelow.mono (h : ListsBelow a b) (l : a ≤ d) : ListsBelow d b := by
  obtain ⟨f,u⟩ := h
  refine ⟨f,?_⟩
  intro p t
  obtain ⟨i,v,w⟩ := u p t
  exact ⟨i,v.trans_le l,w⟩

theorem breadth_le_iff : breadth b ≤ a ↔ ListsBelow a b :=
  ⟨(breadth_spec _).mono,breadth_le⟩

theorem equal_breadth (h : ExactCut z a (some k) b) : breadth b = breadth a := by
  apply le_antisymm
  · obtain ⟨f,m⟩ := breadth_spec a
    apply breadth_le
    refine ⟨(U) k ∘ f,?_⟩
    intro p t
    obtain ⟨u,v,w⟩ := (h.image z).2 _ t
    obtain ⟨i,c,r,l⟩ := m _ v
    exact ⟨i,c,w.trans (((A).act_strictMono (D k)).monotone r),(h.image z).1 _ l⟩
  obtain ⟨g,m⟩ := breadth_spec b
  have u (i : O) : ∃ s, g i < b → s < a ∧ g i ≤ (U) k s := by
    by_cases c : g i < b
    · obtain ⟨s,v⟩ := (h.image z).2 _ c
      exact ⟨s,fun _ => v⟩
    exact ⟨a,fun t => (c t).elim⟩
  choose f v using u
  apply breadth_le
  refine ⟨f,?_⟩
  intro p t
  obtain ⟨i,c,r,l⟩ := m _ ((h.image z).1 p t)
  exact ⟨i,c,((A).act_strictMono (D k)).le_iff_le.mp (r.trans (v _ l).2),(v _ l).1⟩

theorem fixed_before (h : (j) a = a) : a < (A).crit z := by
  by_contra! t
  obtain ⟨n,u⟩ := orbit_cofinal z a
  apply u.not_ge
  clear u
  induction n with
  | zero => exact t
  | succ n ih => exact ((Horizon.index_strict z.val).monotone ih).trans_eq h

theorem continuous_small (h : derived z k d = (U) k d) : breadth d < κ k := by
  have c : (A).act (D k) (breadth d) = breadth d :=
    (breadth_image (D k) d).symm.trans
      ((congrArg breadth h.symm).trans (equal_breadth z (derived_exact z _ _)))
  exact (fixed_before (D k) c).trans_eq (crit_uWord _ _ _)


theorem short_below (t : breadth d < (A).crit z) (l : q < (j) d) :
    ∃ a < d, q ≤ (j) a := by
  obtain ⟨f,u⟩ := breadth_spec d
  have m (x : O) : ∃ i, x < d → i < breadth d ∧ x ≤ f i ∧ f i < d := by
    by_cases w : x < d
    · obtain ⟨i,c⟩ := u x w
      exact ⟨i,fun _ => c⟩
    exact ⟨d,fun e => (w e).elim⟩
  choose g w using m
  obtain ⟨s,v⟩ := Value.total z q g
  have a := seed_below z l
  have b : s < (j) (breadth d) := Seed.lt z
    (a.push z v (fun _ _ e r => r ▸ (w _ e).1))
  have r : (j) (breadth d) = breadth d := (A).crit_fix _ _ t
  have e : (j) s = s := (A).crit_fix _ _ ((b.trans_eq r).trans t)
  have k := (v.eq z (Value.constant z q s)).mp e.symm
  have c : Seed z q (fun x => x ≤ f s ∧ f s < d) := by
    refine (a.both z k).mono z ?_
    intro x y
    exact y.2 ▸ (w _ y.1).2
  obtain ⟨_,_,h⟩ := c.witness z
  exact ⟨_,h,((Value.refl z _).le z (Value.constant z q _)).mpr
    (c.mono z (fun _ e => e.1))⟩

theorem continuity_iff : derived z k d = (U) k d ↔ breadth d < κ k := by
  refine ⟨continuous_small z,?_⟩
  intro t
  apply le_antisymm (derived_le z (fun _ h => (A).act_strictMono _ h))
  by_contra! l
  obtain ⟨a,r,v⟩ := short_below (D k) (t.trans_eq (crit_uWord _ _ _).symm) l
  exact (lt_derived z (k:=k) r).not_ge v

end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.breadth_le_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.equal_breadth
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.fixed_before
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.continuous_small
