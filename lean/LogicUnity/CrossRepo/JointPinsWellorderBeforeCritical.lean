import LogicUnity.CrossRepo.JointPinsWellorderSeedGap

/-!
# Effective completeness below the critical point

A unary choice of ordinals below a fixed level can be read by
evaluating a single function. Its value is fixed if the level is
below the critical point. Thus the gaps and rank cuts cannot have
cofinal lists indexed by such a level.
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
variable {d b : Set.Iio o}

local notation "Lo" => Set.Iio d
local notation "Hi" => Set.Iio ((j) d)
local notation "Main" => Strong.initial (a := z.val) z.prop
local notation "Pres" => Strong.pres (a := z.val) z.prop
variable {p : Set.Iio o} {x : ℕ → Set.Iio o}
variable {r : ℕ → Set.Iio o → Ordinal.{u+1}} {δ : Ordinal.{u+1}}

theorem Seed.choose_below (m : d < κ 0) (T : O → O → Prop)
    (h : Seed z p (fun a => ∃ i < d, T i a)) :
    ∃ i < d, Seed z p (T i) := by
  classical
  let f (a : O) := if w : ∃ i < d, T i a then w.choose else d
  have r (a : O) (w : ∃ i < d, T i a) : f a < d ∧ T (f a) a := by
    simp only [f,dif_pos w]
    exact w.choose_spec
  obtain ⟨y,v⟩ := evaluate z f p
  have k := Seed.push z h v (W:=fun i => i < d)
    (fun a _ w e => e ▸ (r a w).1)
  have a : (j) d = d := (A).crit_fix z d m
  have l : y < d := (k.lt z).trans_eq a
  have b : (j) y = y := (A).crit_fix z y (l.trans m)
  refine ⟨y,l,(((v.first z h).last z (seed_exact z b.symm))).left z ?_⟩
  rintro x t ⟨⟨w,e⟩,s⟩
  have u : f x = y := e.trans s
  exact u ▸ (r x w).2

theorem Gap.regular (h : Gap z p b) (m : d < κ 0)
    (s : O → O) (u : ∀ i < d, s i < b) : ∃ a < b, ∀ i < d, s i < a := by
  by_contra! t
  have k : Seed z p (fun a => ∃ i < d, a ≤ s i) :=
    (seed_below z h.top).mono z (fun _ l => t _ l)
  obtain ⟨i,l,v⟩ := Seed.choose_below z m (fun i a => a ≤ s i) k
  obtain ⟨_,w,q⟩ := (v.both z (seed_above z (h.bot _ (u i l)))).witness z
  exact q.not_ge w

theorem Plateau.regular {N : ℕ} (h : Plateau z r x δ N) (m : d < κ 0)
    (s : O → Ordinal.{u+1}) (u : ∀ i < d, s i < δ) :
    ∃ a < δ, ∀ i < d, s i < a := by
  by_contra! t
  have k : Seed z (x N) (fun a => ∃ i < d, r N a ≤ s i) :=
    (h.below N le_rfl).mono z (fun _ l => t _ l)
  obtain ⟨i,l,v⟩ := Seed.choose_below z m (fun i a => r N a ≤ s i) k
  obtain ⟨_,w,q⟩ := (v.both z (h.above _ (u i l) N)).witness z
  exact q.not_ge w


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Seed.choose_below
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Gap.regular
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Plateau.regular
