import LogicUnity.CrossRepo.JointPinsWellorderStableDerivative
import LogicUnity.CrossRepo.JointPinsWellorderRefutationHeight

/-!
# Bounds on the least possible height of a failed refutation

The threshold applies to the height of proofs of upper-bound
infeasibility. It compares the associated unary ranks, without a
claim about the consistency strength of the corresponding axiom.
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
open Terms
variable {r : ℕ → Set.Iio o → Ordinal.{u+1}} {δ α : Ordinal.{u+1}} {N : ℕ}

theorem Plateau.safe_lt (h : Plateau z r x δ N) (m : Descends z r x)
    (t : Safe z α) : α < δ := by
  by_contra! l
  exact t _ (Descending z m N) (Seed.mono z (h.below N le_rfl) (fun _ k => k.trans_le l))

theorem Descends.safe_lt (h : Descends z r x) (n : ℕ) (q : O) (m : x n ≤ (j) q)
    (v : Monotone (r n)) (t : Safe z α) : α < r n q := by
  obtain ⟨_,_,w⟩ := h.plateau z
  exact (w.safe_lt z h t).trans_le (w.force z n q m v)

theorem Failure.safe_lt {a : O} (t : Failure z R i a) (u : Safe z α) :
    α < R.rank act i a := by
  obtain ⟨y,m,l⟩ := t.1
  have w : a < Bounds.Problem.least (feasible z m) i :=
    lt_of_not_ge fun b => t.2 ((Bounds.Problem.atMost_iff (feasible z m) i a).mpr b)
  obtain ⟨v,k,h⟩ := trace_at z m ((loses_iff z (feasible z m)).mpr
    (l.trans_lt ((Horizon.index_strict z.val) w)))
  have r := h.down.safe_lt z 0 a (show (y ∘ v) 0 ≤ (j) a from by simpa [k] using l)
    (R.monotone_rank act (v 0)) u
  simpa only [Function.comp_apply,k] using r

theorem Failure.bound {a : O} (t : Failure z R i a) (d : Ref R act i a)
    (u : Safe z α) : α < d.height :=
  (t.safe_lt z u).trans_le
    (Bounds.Problem.rank_le (fun k => ((A).act_strictMono (D k)).monotone) d)

theorem Failure.gamma_lt {a : O} (t : Failure z R i a) :
    Ordinal.nfp gamma (succ (typeLT O)) < R.rank act i a :=
  t.safe_lt z ((Safe.base z).gamma_next z)

theorem safe_excludes {a : O} (d : Ref R act i a) (t : Safe z d.height) :
    ¬R.AtMost (Bounds.tail act) i ((j) a) := by
  intro v
  have h : Failure z R i a :=
    ⟨v,fun ⟨_,m,l⟩ => d.excludes (fun k => ((A).act_strictMono (D k)).monotone) m l⟩
  exact (h.bound z d t).false

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Plateau.safe_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Failure.safe_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Failure.bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Failure.gamma_lt
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.safe_excludes
