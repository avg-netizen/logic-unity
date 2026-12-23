import LogicUnity.CrossRepo.DotRecoverFullOreActual
import LogicUnity.CrossRepo.DotRecoverFullThresholdMonoid

namespace LogicUnity.CrossRepo.DotRecoverFullActualThreshold
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource
open DotRecoverFullThresholdMonoid DotRecoverFullOreActual
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "Hor" => horizon ho
local notation "V" => levels o
local notation "O" => Set.Iio o

/-- A lower-bound read at an ordinal level, in membership
language. This is used only in a bounded represented map. -/
def Meets {o : Ordinal.{u}} (c t x : Space o) : Prop :=
  ∃ y,Hierarchy.read c x=y∧¬objMem y t

theorem form_meets {o : Ordinal.{u}} {I J : Type} (c t x : I) :
    Form (o:=o) (J:=J) (fun u _=>Meets (u c) (u t) (u x)) := by
  unfold Meets
  apply Form.exObj
  exact Form.conj (Form.value _ _ _) ((Form.member _ _).neg)

def IsThreshold {o : Ordinal.{u}} (L : Universe o) (d c t y : Space o) : Prop :=
  objMem y d ∧ belongs L y ∧ Meets c t y ∧
    ∀ x,belongs L x → objMem x y → ¬Meets c t x

theorem form_threshold {o : Ordinal.{u}} :
    Form (o:=o) (I:=Fin 4) (J:=Unit)
      (fun u v=>IsThreshold (v ()) (u 0) (u 1) (u 2) (u 3)) := by
  unfold IsThreshold
  apply Form.conj (Form.member _ _)
  apply Form.conj (Form.hold () _)
  apply Form.conj (form_meets _ _ _)
  apply Form.allObj
  apply Form.imp (Form.hold () _)
  apply Form.imp (Form.member _ _)
  exact (form_meets _ _ _).neg

theorem meets_iff {c : Space o} {d t x : O} {a : Self ho}
    (R : (Hor).Represents d c a.val.val) (L : x<d) :
    Meets c (V t) (V x) ↔ t≤(A).act a x := by
  have E : Hierarchy.read c (V x)=V ((A).act a x) := by
    have K := R (V x) (level_lt.mpr L)
    change Hierarchy.read c (V x)=a.val.val ((Hor).point x) at K
    rw [←point_index] at K
    exact K
  constructor
  · rintro ⟨y,Y,N⟩
    rw [E] at Y
    subst y
    exact le_of_not_gt (fun F=>N (level_lt.mpr F))
  · intro F
    exact ⟨_,E,fun N=>F.not_gt (level_lt.mp N)⟩

/-- The actual elementary transport of weak inverse thresholds
(Jech's Large Ordinals, Lemma 1.2). Unlike a range-only law,
this also handles nonrange targets and the least overshoot. -/
theorem actual_threshold_transport (a b : Self ho) (t : O) :
    (A).act a (ceiling ((A).act b) (fun _=>((A).act_strictMono b).le_apply) t)=
      ceiling ((A).act ((A).app a b)) (fun _=>((A).act_strictMono ((A).app a b)).le_apply) ((A).act a t) := by
  let y := ceiling ((A).act b) (fun _=>((A).act_strictMono b).le_apply) t
  let d : O := ⟨Order.succ y.val,ho.succ_lt y.prop⟩
  have L : y<d := lt_succ y.val
  obtain ⟨c,R⟩:=Horizon.code b.val d
  have P : IsThreshold (hierarchy o) (V d) c (V t) (V y) := by
    refine ⟨level_lt.mpr L,in_hierarchy.mpr ⟨y,rfl⟩,?_ ,?_⟩
    · apply (meets_iff R L).mpr
      exact ceiling_ge _ _ _
    · intro x X M
      obtain ⟨v,rfl⟩:=in_hierarchy.mp X
      have G : v<y := level_lt.mp M
      intro E
      have B := (meets_iff R (G.trans L)).mp E
      exact G.not_ge ((ceiling_iff _ _ ((A).act_strictMono b).monotone _ _).mpr B)
  have Q := (Strong.form a.prop form_threshold ![V d,c,V t,V y]).mp P
  have D : (Hor).Represents ((A).act a d) (a.val.val c) ((A).app a b).val.val := by
    intro x X
    apply Horizon.represented a.val b.val d c R x
    change (Hor).inside x (V ((A).act a d))
    exact X
  have G : IsThreshold (hierarchy o) (V ((A).act a d)) (a.val.val c) (V ((A).act a t)) (V ((A).act a y)) := by
    change IsThreshold (hierarchy o) (a.val.val (V d)) (a.val.val c) (a.val.val (V t)) (a.val.val (V y)) at Q
    have D₀ : a.val.val (V d)=V ((A).act a d) := (point_index a.val d).symm
    have T₀ : a.val.val (V t)=V ((A).act a t) := (point_index a.val t).symm
    have Y₀ : a.val.val (V y)=V ((A).act a y) := (point_index a.val y).symm
    rw [D₀,T₀,Y₀] at Q
    exact Q
  have B : (A).act a t≤(A).act ((A).app a b) ((A).act a y) :=
    (meets_iff D (((A).act_strictMono a) L)).mp G.2.2.1
  have Lower : ceiling ((A).act ((A).app a b)) (fun _=>((A).act_strictMono ((A).app a b)).le_apply) ((A).act a t)≤(A).act a y :=
    (ceiling_iff _ _ ((A).act_strictMono ((A).app a b)).monotone _ _).mpr B
  apply le_antisymm _ Lower
  by_contra! E
  let q := ceiling ((A).act ((A).app a b)) (fun _=>((A).act_strictMono ((A).app a b)).le_apply) ((A).act a t)
  have N := G.2.2.2 (V q) (in_hierarchy.mpr ⟨q,rfl⟩) (level_lt.mpr E)
  apply N
  apply (meets_iff D (E.trans (((A).act_strictMono a) L))).mpr
  exact ceiling_ge _ _ _

theorem actual_transports (z : Self ho) : TransportsThreshold (actual z) :=
  fun a b t=>actual_threshold_transport (RealizeQiSource.eval (universeComp ho) z a)
    (RealizeQiSource.eval (universeComp ho) z b) t

#print axioms actual_threshold_transport
#print axioms actual_transports
end LogicUnity.CrossRepo.DotRecoverFullActualThreshold
