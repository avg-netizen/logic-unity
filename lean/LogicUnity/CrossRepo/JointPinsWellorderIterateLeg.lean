import LogicUnity.CrossRepo.JointPinsWellorderIterateValue

/-!
# Cofinality and membership elementarity give the required transport of graphs
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration

open LogicUnity.TrackA ZFSet Ordinal Order
open FirstOrder FirstOrder.Language
open Horizon LaverFBridge RealizeQiSource AppRibbonCopy
universe u v w t
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {M : Type v} {N : Type w} {W : Type t}
variable [membership.Structure M] [membership.Structure N] [membership.Structure W]
variable {I K : Type}
local notation "O" => Set.Iio o
local notation "V" => levels o
local notation "H" => horizon ho
local notation "Ar" => Horizon.Arrow (horizon ho)
variable {B : Model.{u,v} ho} {C : Model.{u,w} ho} {E : Model.{u,t} ho}

def Agree (ho : IsSuccPrelimit o) (d c r : M) :=
  ∀ x, Level ho x → Mem x d → ∀ y b, Run ho c x y → Run ho r x b → y = b

def Rises (ho : IsSuccPrelimit o) (d c : M) :=
  ∀ x y, Level ho x → Level ho y → Mem x d → Mem y d → Mem x y →
    ∀ a b, Run ho c x a → Run ho c y b → Mem a b

theorem Shared.agree (ho : IsSuccPrelimit o) (i k l : I) :
    Shared (fun x : I → M => Agree ho (x i) (x k) (x l))
      (fun x : I → N => Agree ho (x i) (x k) (x l)) := by
  unfold Agree
  apply Shared.all
  apply Shared.imp (Shared.level ho _)
  apply Shared.imp (Shared.member _ _)
  apply Shared.all
  apply Shared.all
  apply Shared.imp (Shared.run ho _ _ _)
  exact Shared.imp (Shared.run ho _ _ _) (Shared.eq _ _)

theorem Shared.rises (ho : IsSuccPrelimit o) (i k : I) :
    Shared (fun x : I → M => Rises ho (x i) (x k))
      (fun x : I → N => Rises ho (x i) (x k)) := by
  unfold Rises
  apply Shared.all
  apply Shared.all
  apply Shared.imp (Shared.level ho _)
  apply Shared.imp (Shared.level ho _)
  apply Shared.imp (Shared.member _ _)
  apply Shared.imp (Shared.member _ _)
  apply Shared.imp (Shared.member _ _)
  apply Shared.all
  apply Shared.all
  apply Shared.imp (Shared.run ho _ _ _)
  exact Shared.imp (Shared.run ho _ _ _) (Shared.member _ _)

variable {d : Set.Iio o} {c r : Space o} {f : Set.Iio o → Set.Iio o}

theorem ground_agree (h : ∀ x < d, read c (V x) = read r (V x)) : Agree ho (V d) c r := by
  intro x s l y b u v
  obtain ⟨i,rfl⟩ := (level_space ho _).mp s
  obtain ⟨z,t,w⟩ := (run_space ho _ _ _).mp u
  exact run_unique ho ((run_space ho r (V i) y).mpr
    ⟨z,(h _ (((H).ordinal ..).mp l)).symm.trans t,w⟩) v

theorem ground_rises (m : StrictMono f) (h : ∀ x < d, read c (V x) = V (f x)) :
    Rises ho (V d) c := by
  intro x y r s v w l a b u t
  obtain ⟨i,rfl⟩ := (level_space ho _).mp r
  obtain ⟨k,rfl⟩ := (level_space ho _).mp s
  rw [run_unique ho u (run_at ho (h i (((H).ordinal ..).mp v))),
    run_unique ho t (run_at ho (h k (((H).ordinal ..).mp w)))]
  exact ((H).ordinal ..).mpr (m (((H).ordinal ..).mp l))

namespace Model

noncomputable def finalLeg (B : Model ho) : LevelLeg ho B.Point where
  point := OrderEmbedding.ofStrictMono _ B.point_strict
  cofinal x := B.cofinal _ x.prop
  run c := B.evaluate (B.leg c)
  value h := B.original h
  agree := by
    intro d c r h x l
    have t : Agree ho (B.point d).val (B.leg c) (B.leg r) :=
      ((Shared.agree ho (0 : Fin 3) 1 2).transfer B.leg ![V d,c,r]).mp (ground_agree h)
    exact Point.ext (t _ x.prop l _ _ (run _ x) (run _ x))
  inc := by
    intro d c f m h x u y v l
    have t : Rises ho (B.point d).val (B.leg c) :=
      ((Shared.rises ho (0 : Fin 2) 1).transfer B.leg ![V d,c]).mp (ground_rises m h)
    exact t _ _ x.prop y.prop u v l _ _ (run _ x) (run _ y)

end Model

#print axioms Shared.agree
#print axioms Shared.rises
#print axioms ground_agree
#print axioms ground_rises
#print axioms Model.finalLeg

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration
