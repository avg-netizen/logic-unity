import LogicUnity.CrossRepo.JointPinsWellorderGuided

/-!
# The gap endpoints evolve by exact suprema

A strict comparison stays in the same gap. At a labelled comparison
the next gap endpoint is exactly the supremum of images below the
current one. In particular a jump at the endpoint is excluded from
this operation.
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
variable {p q : Set.Iio o} {k : Option ℕ} {l : ℕ}
local notation "allows" => Bounds.Problem.Permits
variable {v : ℕ → ℕ} {y : ℕ → Set.Iio o} {c : ℕ → Option ℕ}
variable {δ : Ordinal.{u+1}}

theorem Pair.witness {Q : O → O → Prop} (h : Pair z p q Q) : ∃ a b, Q a b := by
  obtain ⟨d,b,v,w,_,_,k⟩ := h
  letI : Nonempty (Set.Iio ((j) d)) := ⟨v⟩
  obtain ⟨_,r⟩ := Carrier.finite_nonempty z.prop k
  exact ⟨_,_,r⟩

def ExactCut (d : O) (k : Option ℕ) (b : O) :=
  (∀ a < d, ∀ t, allows act a k t → t < b) ∧
    ∀ t < b, ∃ a < d, allows act a k t

theorem Arc.exactCut (h : Arc z R i p k l q)
    (w : Crosses z (R.rank act i) p d δ) (u : Crosses z (R.rank act l) q b δ) :
    ExactCut z d k b := by
  constructor
  · intro a v t r
    obtain ⟨e,⟨win,e₁⟩,e₂⟩ :=
      ((h.wins.both z (seed_below z w.gap.top)).both z (seed_above z (w.gap.bot _ v))).witness z
    have m : allows act e k t := by
      cases k with
      | none => exact (show t < a from r).trans e₂
      | some n =>
        exact (show t ≤ (U) n a from r).trans (((A).act_strictMono (D n)).monotone e₂.le)
    have g : R.rank act l t < δ := (win.2 _ m).2.trans (w.small _ e₁)
    exact lt_of_not_ge fun k => g.not_ge (u.upper.trans (R.monotone_rank act l k))
  intro t v
  obtain ⟨a,e,⟨s,r⟩,m⟩ := (((pair_permits z h.allowed).first z
    (seed_below z w.gap.top)).last z (seed_above z (u.gap.bot _ v))).witness z
  refine ⟨a,s,?_⟩
  cases k with
  | none => exact (show t < e from m).trans r
  | some n => exact (show t < e from m).le.trans r

theorem ExactCut.same (h : ExactCut z d none b) (w : Gap z p d) : d = b := by
  apply le_antisymm
  · by_contra! l
    obtain ⟨a,m,r⟩ := w.big z (fun _ => b) (fun _ => l)
    exact lt_irrefl b (h.1 a m b (r 0))
  by_contra! l
  obtain ⟨a,m,r⟩ := h.2 d l
  exact m.not_ge (show d < a from r).le

theorem ExactCut.image {n : ℕ} (h : ExactCut z d (some n) b) :
    (∀ a < d, (U) n a < b) ∧ ∀ t < b, ∃ a < d, t ≤ (U) n a :=
  ⟨fun a v => h.1 a v _ le_rfl,h.2⟩


end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Arc.exactCut
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.ExactCut.same
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.ExactCut.image
