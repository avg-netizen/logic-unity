import LogicUnity.CrossRepo.JointPinsWellorderWindowTieRank

/-!
# The generated upper endpoint follows every move exactly

At a rounded tie the strict edge omits every representative from
the prescribed bounded seeds. Between such edges the rounded
endpoints evolve by exact finite compositions of the shifted
actions.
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

variable {y g : ℕ → Set.Iio o} {r : ℕ → Ordinal.{0}}

variable {s : ℕ}

noncomputable def product : List ℕ → O → O
  | [], a => a
  | k :: w, a => (U) (k+1) (product w a)

theorem Tie.step (h : Tie z R x P y i l) : Step z R x i l := by
  obtain ⟨_,k,u,w,_⟩ := h
  exact .inr ⟨k,u,w⟩

theorem product_generates (w : List ℕ) (p : O) : Generates z p (product z w p) := by
  induction w with
  | nil => exact Generates.refl z _
  | cons k w ih => exact ih.trans z (Generates.shift z _ _)

theorem EqualDrop.split (h : EqualDrop z R x P y l i) :
    P i ∧ ∃ s, Reach z R x i s ∧ R.lt l s ∧ ceil (x l) = ceil (x s) ∧ y l = y s ∧
      ∃ w, product z w (y i) = y l := by
  obtain ⟨s,b,t,m,v,r⟩ := h
  have u : P s → P i ∧ Reach z R x i s ∧ ∃ w, product z w (y i) = y s := by
    clear t m v r
    induction b with
    | refl => exact fun e => ⟨e,.refl,[],rfl⟩
    | tail _ e ih =>
      intro _
      obtain ⟨a,c,w,u⟩ := ih e.1
      refine ⟨a,c.tail (e.step z),?_⟩
      obtain ⟨_,k,_,_,q⟩ := e
      exact ⟨k::w,(congrArg ((U) (k+1)) u).trans q.symm⟩
  obtain ⟨e,c,w,q⟩ := u t
  exact ⟨e,s,c,m,v,r,w,q.trans r.symm⟩

theorem rounded_miss (e : R.lt l i) (w : ceil (x l) = ceil (x i))
    (r : round z d (x l) = round z d (x i)) : Missing z R x d i l := by
  refine ⟨e,w,?_⟩
  intro a b u
  exact ((round_spec z d (x i)).2.trans_eq r.symm).trans (round_le z b u)

theorem tie_path (m : R.Solves TailAct x) (t : Gap z (x i) (ceil (x i)))
    (u : ∀ v, R.Solves TailAct v → x i ≤ v i) (b : x i ≤ d) :
    ∃ p : ℕ → ℕ, ∀ l, EqualDrop z R x (Reach z R x i) (round z d ∘ x) (p (l+1)) (p l) := by
  obtain ⟨T,w⟩ := close z x
  exact infinite_ties z (round_envelope z m _ d) (region z m t w) u .refl
    (fun l => (round_spec z d _).1)
    ((round_le z ⟨_,b,Generates.refl z _⟩ le_rfl).trans_lt t.top)


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.product_generates
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.EqualDrop.split
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.rounded_miss
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.tie_path
