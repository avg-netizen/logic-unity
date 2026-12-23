import LogicUnity.CrossRepo.DotRecoverFullActualThreshold
import LogicUnity.CrossRepo.DotRecoverFullLowerAction
import LogicUnity.CrossRepo.RoadRecoverApply

namespace LogicUnity.CrossRepo.DotRecoverFullActualLowerTransport
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open DotRecoverFullOreAge DotRecoverFullOreActual DotRecoverFullGapQuotient
open DotRecoverFullActualThreshold DotRecoverFullLowerAction
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
local notation "Hor" => horizon ho
local notation "V" => levels o
local notation "O" => Set.Iio o

def BelowImage {o : Ordinal.{u}} (L : Universe o) (c y t : Space o) : Prop :=
  ∀ x,belongs L x → objMem x y → ∃ v,Hierarchy.read c x=v ∧ objMem v t

theorem form_belowImage {o : Ordinal.{u}} {I : Type} (c y t : I) :
    Form (o:=o) (J:=Unit) (fun u v=>BelowImage (v ()) (u c) (u y) (u t)) := by
  unfold BelowImage
  apply Form.allObj
  apply Form.imp (Form.hold () _)
  apply Form.imp (Form.member _ _)
  apply Form.exObj
  exact Form.conj (Form.value _ _ _) (Form.member _ _)

def LeastImage {o : Ordinal.{u}} (L : Universe o) (c y t : Space o) : Prop :=
  belongs L t ∧ BelowImage L c y t ∧
    ∀ s,belongs L s → objMem s t → ¬BelowImage L c y s

theorem form_leastImage {o : Ordinal.{u}} :
    Form (o:=o) (I:=Fin 3) (J:=Unit) (fun u v=>LeastImage (v ()) (u 0) (u 1) (u 2)) := by
  unfold LeastImage
  apply Form.conj (Form.hold () _)
  apply Form.conj (form_belowImage _ _ _)
  apply Form.allObj
  apply Form.imp (Form.hold () _)
  apply Form.imp (Form.member _ _)
  exact (form_belowImage _ _ _).neg

theorem belowImage_iff {c : Space o} {d y t : O} {a : Self ho}
    (R : (Hor).Represents d c a.val.val) (L : y≤d) :
    BelowImage (hierarchy o) c (V y) (V t) ↔ ∀ x<y,(A).act a x<t := by
  constructor
  · intro H x X
    obtain ⟨v,E,F⟩:=H (V x) (in_hierarchy.mpr ⟨x,rfl⟩) (level_lt.mpr X)
    have K := R (V x) (level_lt.mpr (X.trans_le L))
    change Hierarchy.read c (V x)=a.val.val ((Hor).point x) at K
    rw [←point_index] at K
    rw [K] at E
    subst v
    exact level_lt.mp F
  · intro H x X Y
    obtain ⟨v,rfl⟩:=in_hierarchy.mp X
    have G := level_lt.mp Y
    have K := R (V v) (level_lt.mpr (G.trans_le L))
    change Hierarchy.read c (V v)=a.val.val ((Hor).point v) at K
    rw [←point_index] at K
    exact ⟨_,K,level_lt.mpr (H v G)⟩

/-- Actual elementary transport of lower images (the other
identity of Jech's Lemma 1.2). No cofinality or continuity
assumption is needed. -/
theorem lower_transport (z : Self ho) (a b : Code) (y : O) :
    (actual z).act a (lowerImage (actual z) b y)=
      lowerImage (actual z) (.app a b) ((actual z).act a y) := by
  let g := RealizeQiSource.eval C z a
  let f := RealizeQiSource.eval C z b
  let t := lowerImage (actual z) b y
  let d : O := ⟨Order.succ y.val,ho.succ_lt y.prop⟩
  have L : y≤d := (lt_succ y.val).le
  obtain ⟨c,R⟩:=Horizon.code f.val d
  have P : LeastImage (hierarchy o) c (V y) (V t) := by
    refine ⟨in_hierarchy.mpr ⟨t,rfl⟩,?_ ,?_⟩
    · exact (belowImage_iff R L).mpr ((lower_spec (actual z) b y t).mp le_rfl)
    · intro s S M H'
      obtain ⟨q,rfl⟩:=in_hierarchy.mp S
      have E := (belowImage_iff R L).mp H'
      exact (level_lt.mp M).not_ge ((lower_spec (actual z) b y q).mpr E)
  have Q := (Strong.form g.prop form_leastImage ![c,V y,V t]).mp P
  have D : (Hor).Represents ((A).act g d) (g.val.val c) ((A).app g f).val.val := by
    intro x X
    exact Horizon.represented g.val f.val d c R x X
  have G : LeastImage (hierarchy o) (g.val.val c) (V ((A).act g y)) (V ((A).act g t)) := by
    change LeastImage (hierarchy o) (g.val.val c) (g.val.val (V y)) (g.val.val (V t)) at Q
    have Y₀ : g.val.val (V y)=V ((A).act g y) := (point_index g.val y).symm
    have T₀ : g.val.val (V t)=V ((A).act g t) := (point_index g.val t).symm
    rw [Y₀,T₀] at Q
    exact Q
  have Bound : lowerImage (actual z) (.app a b) ((A).act g y)≤(A).act g t :=
    (lower_spec _ _ _ _).mpr ((belowImage_iff D (((A).act_strictMono g).monotone L)).mp G.2.1)
  apply le_antisymm _ Bound
  by_contra! N
  let s := lowerImage (actual z) (.app a b) ((A).act g y)
  exact G.2.2 (V s) (in_hierarchy.mpr ⟨s,rfl⟩) (level_lt.mpr N)
    ((belowImage_iff D (((A).act_strictMono g).monotone L)).mpr ((lower_spec _ _ _ _).mp le_rfl))

/-- If a code fixes an ordinal and every predecessor, its lower
image also fixes that ordinal. -/
theorem lower_fixed_below (z : Self ho) (w : Code) (x : O)
    (F : x≤(A).crit (RealizeQiSource.eval C z w)) :
    lowerImage (actual z) w x=x := by
  have L : lowerImage (actual z) w x≤x := by
    apply (lower_spec _ _ _ _).mpr
    intro y Y
    rw [show (actual z).act w y=y from (A).crit_fix _ _ (Y.trans_le F)]
    exact Y
  apply le_antisymm L
  by_contra! N
  have K := (lower_spec (actual z) w x _).mp le_rfl _ N
  rw [show (actual z).act w (lowerImage (actual z) w x)=_ from (A).crit_fix _ _ (N.trans_le F)] at K
  exact lt_irrefl _ K

/-- A sufficiently high left factor realizes a lower-action
finite pattern as an actual pattern of its left application.
The proof uses only that the transformed code fixes each
original input, not a cofinality or normality assumption. -/
theorem lower_lift_at (z : Self ho) (a b : Code) (x : O)
    (F : x<(A).crit (RealizeQiSource.eval C z (.app a b))) :
    (actual z).act (.app a b) (lowerImage (actual z) a x)=
      lowerImage (actual z) a (lowerImage (actual z) b x) := by
  have P : (actual z).act (.app a b) x=x := (A).crit_fix _ _ F
  have Q : lowerImage (actual z) (.app a b) x=x := lower_fixed_below z _ x F.le
  rw [lower_transport z (.app a b) a,P]
  have E₁ := lower_braid (actual z) Code.comp (fun a b x=>(C).act_comp _ _ _) (.app a b) a x
  rw [Q] at E₁
  have E₂ := lower_braid (actual z) Code.comp (fun a b x=>(C).act_comp _ _ _) a b x
  exact E₁.trans E₂

#print axioms lower_transport
#print axioms lower_fixed_below
#print axioms lower_lift_at
end LogicUnity.CrossRepo.DotRecoverFullActualLowerTransport
