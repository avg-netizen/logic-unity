import LogicUnity.CrossRepo.JointPinsWellorderUniformStage

/-!
# Consecutive columns of the same problem

The ground and shifted minima fit between the identity and the
first action. Where a strict comparison interval avoids all
generated constants it witnesses a refutation taller than the
entire level order.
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
local notation "act" => Bounds.actions A z
variable {R : Bounds.Problem} {x : ℕ → Set.Iio o} {i : ℕ}
local notation "Ref" => Bounds.Problem.Refutation
local notation "Win" => Bounds.Problem.Wins
local notation "first" => Bounds.Problem.least
variable (t : R.Feasible (Bounds.actions (universeAlgebra ho) z))

theorem transferred {R : Bounds.Problem} (t : R.Feasible act)
    (w : R.Feasible (Bounds.tail act)) (i : ℕ) :
    first t i ≤ first w i ∧ first w i ≤ (j) (first t i) := by
  have m := Bounds.Problem.solves_least w
  have u : R.Solves act (first w) :=
    ⟨m.1,fun k a b r => (m.2 k a b r).trans (decreasing z _ (Nat.le_succ k))⟩
  exact ⟨Bounds.Problem.minimum t u i,
    Bounds.Problem.minimum w (Bounds.push A z (Bounds.Problem.solves_least t)) i⟩

structure Blocking (R : Bounds.Problem) (p q : ℕ → O) (d : O) (a b : ℕ) : Prop where
  edge : R.lt a b
  high : d < q a
  missed : ∀ t, q a ≤ t → t < q b → ¬FromBelow z d t
  cut : q b ≤ (j) (p a)
  strict : q b < (j) (p b)
  failure : Failure z R b (p a)
  tall : typeLT O < R.rank act b (p a)

theorem not_clear {R : Bounds.Problem} (t : R.Feasible act)
    (w : R.Feasible (Bounds.tail act)) (h : ¬Clear z R) (d : O) :
    ∃ a b, Blocking z R (first t) (first w) d a b := by
  have k : ¬Separates z R (first w) d := fun v => h (fun _ => ⟨d,v⟩)
  unfold Separates at k
  push Not at k
  obtain ⟨a,b,r,v⟩ := k
  have u := (Bounds.Problem.solves_least t).1 a b r
  have m := (Bounds.Problem.solves_least w).1 a b r
  have e : d < first w a := lt_of_not_ge fun l =>
    m.not_ge (v _ ⟨_,l,Generates.refl z _⟩ le_rfl)
  have c := v _ (FromBelow.constant z d (first t a)) (transferred z t w a).2
  have f : Failure z R b (first t a) :=
    ⟨⟨_,Bounds.Problem.solves_least w,c⟩,fun v =>
      u.not_ge ((Bounds.Problem.atMost_iff t b _).mp v)⟩
  exact ⟨a,b,r,e,fun _ u l g => l.not_ge (v _ g u),c,
    c.trans_lt ((Horizon.index_strict z.val) u),f,f.rank z⟩

noncomputable def column (t : R.Feasible act) (n : ℕ) :=
  first ((stage_iff z R n).mpr t)

theorem column_next (n : ℕ) :
    column z t (n+1) = first ((higher_iff z R n).mpr t) := by
  have e {f g : ℕ → O → O} (h : f = g) (a : R.Feasible f) (b : R.Feasible g) :
      first a = first b := by subst g; rfl
  exact e (next_actions z n) _ _


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.transferred
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.not_clear
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.column_next
