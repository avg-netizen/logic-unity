import LogicUnity.CrossRepo.JointPinsWellorderWindowRefine

/-!
# Cofinal lists as a rank formula

A list of length a is cofinal in b if every smaller ordinal lies
below a listed value which itself lies in b. No monotonicity or
totality requirement on the displayed code is needed.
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
local notation "H" => κ (n+2)
variable {f : Set.Iio o → ℕ → Set.Iio o} {i l : ℕ}
variable {P : ℕ → Prop}
local notation "topAt" => fun y => upper z (x y)
local notation "TailAct" => Bounds.tail (Bounds.actions A z)

def ListsBelow (a b : O) :=
  ∃ f : O → O, ∀ x < b, ∃ i < a, x ≤ f i ∧ f i < b

def CofCode (L : Universe o) (a b : Space o) :=
  ∃ c, ∀ x, belongs L x → objMem x b → ∃ i, belongs L i ∧ objMem i a ∧
    ∃ y, belongs L y ∧ objMem y b ∧ ¬ objMem y x ∧ read c i = y

theorem cofCode_form {I J : Type} (l : J) (a b : I) :
    Form (o:=o) (fun v L => CofCode (L l) (v a) (v b)) := by
  unfold CofCode
  apply Form.exObj
  apply Form.allObj
  apply Form.imp (Form.hold _ _)
  apply Form.imp (Form.member _ _)
  apply Form.exObj
  apply Form.conj (Form.hold _ _)
  apply Form.conj (Form.member _ _)
  apply Form.exObj
  exact Form.conj (Form.hold _ _) (Form.conj (Form.member _ _)
    (Form.conj (Form.neg (Form.member _ _)) (Form.value _ _ _)))

include ho in
theorem lists_iff (a b : O) :
    ListsBelow a b ↔ CofCode (hierarchy o) (levels o a) (levels o b) := by
  classical
  letI : Nonempty O := ⟨a⟩
  constructor
  · rintro ⟨f,r⟩
    let g := fun t => f (Function.invFun (levels o) t)
    let h := fun t => levels o (if g t < b then g t else b)
    let d : O := ⟨succ b.val,ho.succ_lt b.prop⟩
    have m (t) : objMem (h t) (levels o d) := by
      apply level_lt.mpr
      have u : (if g t < b then g t else b) ≤ b := by split <;> order
      exact u.trans_lt (show b < d from lt_succ b.val)
    obtain ⟨c,w⟩ := graph_code ho a d h (fun t _ => m t)
    refine ⟨c,?_⟩
    intro t u v
    obtain ⟨p,rfl⟩ := in_hierarchy.mp u
    obtain ⟨i,y,s,l⟩ := r p (level_lt.mp v)
    refine ⟨_,in_hierarchy.mpr ⟨i,rfl⟩,level_lt.mpr y,_,in_hierarchy.mpr ⟨f i,rfl⟩,
      level_lt.mpr l,fun e => s.not_gt (level_lt.mp e),?_⟩
    rw [w _ (level_lt.mpr y)]
    have e : g (levels o i) = f i := congrArg f
      (Function.leftInverse_invFun (levels o).injective i)
    simp only [h,e,if_pos l]
  rintro ⟨c,r⟩
  let f := fun i => Function.invFun (levels o) (read c (levels o i))
  refine ⟨f,?_⟩
  intro p t
  obtain ⟨i,u,w,y,v,l,m,z'⟩ := r _ (in_hierarchy.mpr ⟨p,rfl⟩) (level_lt.mpr t)
  obtain ⟨s,rfl⟩ := in_hierarchy.mp u
  obtain ⟨q,rfl⟩ := in_hierarchy.mp v
  have e : f s = q := (congrArg (Function.invFun (levels o)) z').trans
    (Function.leftInverse_invFun (levels o).injective q)
  exact ⟨s,level_lt.mp w,(le_of_not_gt (fun e => m (level_lt.mpr e))).trans_eq e.symm,
    e.trans_lt (level_lt.mp l)⟩


end Windows

end OrdinalTest

end Hierarchy

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.cofCode_form
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.Windows.lists_iff
