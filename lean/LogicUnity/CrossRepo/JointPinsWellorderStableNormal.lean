import LogicUnity.CrossRepo.JointPinsWellorderStable

/-!
# Reduction of stability for normal functions to zero and successor

A lower term determines its first crossing at a successor. The
predecessor of that crossing is strictly below the input term
whenever the input is positive.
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
variable {p q : Set.Iio o} {α β γ : Ordinal.{u+1}}
namespace Terms

variable {x y v : Term o} {P : Term o → Prop}
variable {f : Ordinal.{u+1} → Ordinal.{u+1}}
variable {ι : Type*} {F : ι → Ordinal.{u+1} → Ordinal.{u+1}}

theorem crossing (h : Order.IsNormal f) :
    ∃ g : Ordinal.{u+1} → Ordinal.{u+1}, (∀ a, a < f (succ (g a))) ∧
      ∀ a b, b ≠ 0 → a < f b → g a < b := by
  let S := fun a => {i | a < f (succ i)}
  have v (a) : (S a).Nonempty := ⟨a,(lt_succ a).trans_le h.strictMono.le_apply⟩
  refine ⟨fun a => wellFounded_lt.min _ (v a),fun a => wellFounded_lt.min_mem (S a) (v a),?_⟩
  intro a b p l
  rcases zero_or_succ_or_isSuccLimit b with rfl|⟨b,rfl⟩|u
  · exact (p rfl).elim
  · exact (wellFounded_lt.min_le (show b ∈ S a from l)).trans_lt (lt_succ b)
  obtain ⟨c,m,r⟩ := (h.lt_iff_exists_lt u).mp l
  exact (wellFounded_lt.min_le (show c ∈ S a from r.trans (h.strictMono (lt_succ c)))).trans_lt m

theorem Stable.normal (h : Order.IsNormal f) (b : Safe z (f 0))
    (s : ∀ t, Good z t → Good z (t.map f) → Good z ((t.map succ).map f)) :
    Stable z f := by
  intro x m t
  let Q := fun y : Term o => Good z y ∧ Starts z (y.map f)
  obtain ⟨v,⟨u,r⟩,a⟩ := Good.pick z (f:=_root_.id)
    (show ∃ y, Q y from ⟨x,m,t⟩) (fun _ e => e.1)
  obtain ⟨w,l,e⟩ := r.prior z
  rcases seed_either z v.arg (fun a => v.val a = 0) with d|d
  · apply b _ e
    exact ((l.pair z).last z d).left z (fun _ _ k => k.1.trans_eq (congrArg f k.2))
  obtain ⟨g,g₁,g₂⟩ := crossing h
  have wv : Lt z (w.map g) v :=
    ((l.pair z).last z d).mono z (fun _ _ k => g₂ _ _ k.2 k.1)
  have c := u.of_lt z wv
  have jv : Good z ((w.map g).map f) := fun y => a _ ⟨c,y⟩ wv
  apply s _ c jv
  apply e.after z
  exact diagonal z (Q:=fun a b => w.val a < f (succ (g (w.val b))))
    (SeedAll z w.arg _ (fun _ => g₁ _))

end Terms

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Terms.Stable.normal
