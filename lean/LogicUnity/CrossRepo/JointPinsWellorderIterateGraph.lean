import LogicUnity.CrossRepo.JointPinsWellorderIterateLeg

/-!
# Any two transported pieces of the generator agree on their common domain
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

include ho in
theorem plain_eval (i k l : I) :
    Plain (o:=o) (fun a => read (a i) (a k) = a l) :=
  (Form.value i k l).plain (fun _ : Unit => hierarchy o) (fun _ => named_levels ho)

noncomputable def evalFormula (ho : IsSuccPrelimit o) : membership.Formula (Fin 3) :=
  (plain_eval (ho:=ho) (0 : Fin 3) 1 2).choose

def RawValue (ho : IsSuccPrelimit o) (c x y : M) := (evalFormula ho).Realize ![c,x,y]

theorem raw_space (ho : IsSuccPrelimit o) (c x y : Space o) :
    RawValue ho c x y ↔ read c x = y :=
  (plain_eval (ho:=ho) (0 : Fin 3) 1 2).choose_spec ![c,x,y]

theorem Shared.raw (ho : IsSuccPrelimit o) (i k l : I) :
    Shared (M:=M) (N:=N) (fun x => RawValue ho (x i) (x k) (x l))
      (fun x => RawValue ho (x i) (x k) (x l)) := by
  have t := Shared.read (M:=M) (N:=N) (evalFormula ho) ![i,k,l]
  simp only [tupleThree] at t
  exact t

theorem map_raw (ho : IsSuccPrelimit o) (e : M ↪ₑ[membership] N) (c x y : M) :
    RawValue ho c x y ↔ RawValue ho (e c) (e x) (e y) :=
  (Shared.raw ho (0 : Fin 3) 1 2).transfer e ![c,x,y]

def Overlap (ho : IsSuccPrelimit o) (d r a c : M) :=
  ∀ x, Mem x d → Mem x a → ∀ y b, RawValue ho r x y → RawValue ho c x b → y = b

theorem Shared.overlap (ho : IsSuccPrelimit o) (i k l m : I) :
    Shared (fun x : I → M => Overlap ho (x i) (x k) (x l) (x m))
      (fun x : I → N => Overlap ho (x i) (x k) (x l) (x m)) := by
  unfold Overlap
  apply Shared.all
  apply Shared.imp (Shared.member _ _)
  apply Shared.imp (Shared.member _ _)
  apply Shared.all
  apply Shared.all
  apply Shared.imp (Shared.raw ho _ _ _)
  exact Shared.imp (Shared.raw ho _ _ _) (Shared.eq _ _)

variable {d a : Set.Iio o} {c r : Space o} {u : (horizon ho).Arrow}

theorem Model.overlap (B : Model ho) (h : (H).Represents d r u.val)
    (t : (H).Represents a c u.val) :
    Overlap ho (B.point d).val (B.leg r) (B.point a).val (B.leg c) := by
  apply ((Shared.overlap ho (0 : Fin 4) 1 2 3).transfer B.leg ![V d,r,V a,c]).mp
  intro x v w y b p q
  exact ((raw_space ho _ _ _).mp p).symm.trans
    ((h _ v).trans ((t _ w).symm.trans ((raw_space ho _ _ _).mp q)))

def ReadsLevels (ho : IsSuccPrelimit o) (d c : M) :=
  ∀ x, Level ho x → Mem x d → ∀ y, Run ho c x y → RawValue ho c x y

theorem Shared.readsLevels (ho : IsSuccPrelimit o) (i k : I) :
    Shared (fun x : I → M => ReadsLevels ho (x i) (x k))
      (fun x : I → N => ReadsLevels ho (x i) (x k)) := by
  unfold ReadsLevels
  apply Shared.all
  apply Shared.imp (Shared.level ho _)
  apply Shared.imp (Shared.member _ _)
  apply Shared.all
  exact Shared.imp (Shared.run ho _ _ _) (Shared.raw ho _ _ _)

theorem Model.bounded (B : Model ho) (h : (H).Represents d c u.val)
    {x : B.Point} (e : x < B.point d) : RawValue ho (B.leg c) x.val
      (B.evaluate (B.leg c) x).val := by
  have v : ReadsLevels ho (B.point d).val (B.leg c) := by
    apply ((Shared.readsLevels ho (0 : Fin 2) 1).transfer B.leg ![V d,c]).mp
    intro b l m y r
    obtain ⟨i,rfl⟩ := (level_space ho _).mp l
    have w := code_read h (((H).ordinal ..).mp m)
    exact (raw_space ho _ _ _).mpr (w.trans (run_unique ho (run_at ho w) r))
  exact v _ x.prop e _ (Model.run _ x)

#print axioms raw_space
#print axioms map_raw
#print axioms Model.overlap
#print axioms Model.bounded

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration
