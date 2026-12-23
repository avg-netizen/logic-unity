import LogicUnity.CrossRepo.DotRecoverFullActualLowerTransport
import LogicUnity.CrossRepo.DotRecoverFullLowerAge
import LogicUnity.CrossRepo.DotRecoverFullPowers
set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

namespace LogicUnity.CrossRepo.DotRecoverFullActualLowerAge
open LogicUnity.TrackA ZFSet Ordinal Order Function
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open DotRecoverFullOreActual DotRecoverFullActualThreshold DotRecoverFullActualLowerTransport
open DotRecoverFullGapQuotient DotRecoverFullLowerAction DotRecoverFullLowerAge
open DotRecoverFullPowers DotRecoverFullGrid
open scoped Classical
universe u
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable (z : Self ho)
local notation "A" => universeAlgebra ho
local notation "C" => universeComp ho
local notation "γ" => gamma A z
local notation "κ" => kappa A z
local notation "O" => Set.Iio o

noncomputable def closed : ClosedAction Code O where
  act := actual z
  comp := Code.comp
  composition a b x := (C).act_comp _ _ _
  transports := actual_transports z
  ld := by
    intro a b c
    funext x
    change (A).act ((A).app _ ((A).app _ _)) x=(A).act ((A).app ((A).app _ _) ((A).app _ _)) x
    rw [(A).ld]

theorem lower_transport_law : TransportsLower (actual z) := lower_transport z

theorem power_at_crit (n : ℕ) :
    (actual z).act (power n) ((A).crit z)=κ (n+1) := by
  rw [show (actual z).act (power n) ((A).crit z)=_ from act_power z n _]
  rw [orbit_eq z]
  have H (k : ℕ) : (system z).f^[k] ((A).crit z)=criticalSeq z.val k := by
    induction k with
    | zero => rfl
    | succ k IH =>
      rw [Function.iterate_succ_apply',IH]
      rfl
  exact H _

/-- One left factor makes all transformed codes fix the
source tuple and all their predecessors. There is no need to
compute actual cofinalities of ordinal images. -/
theorem high_factor {ι : Type} [Finite ι] (x : ι → O) :
    ∃ a : Code,∀ b i, x i<(A).crit (RealizeQiSource.eval C z (.app a b)) := by
  classical
  letI := Fintype.ofFinite ι
  choose n E using fun i=>orbit_cofinal z (x i)
  let N := Finset.univ.sup n
  refine ⟨power N,fun b i=>?_⟩
  have H : (A).crit z≤(A).crit (RealizeQiSource.eval C z b) := by
    rw [RealizeQiUniversality.critical (levelled z) z (universeLaws ho)]
    exact (RealizeAbstractTables.strict A z).monotone (Nat.zero_le _)
  have P : x i<κ (N+1) := (E i).trans_le ((kappa_strictMono A z).monotone
    ((Finset.le_sup (f:=n) (Finset.mem_univ i)).trans (Nat.le_succ _)))
  rw [RealizeQiSource.eval,(A).crit_app]
  exact P.trans_le (by rw [←power_at_crit z];exact ((A).act_strictMono _).monotone H)

/-- Lower-image action observation class on arbitrary ordinal
tuples, using exactly the same code syntax. -/
def LowerObserves {ι : Type*} (W : Set Code) (P : Pattern ι) : Prop :=
  ∃ x : ι → O,(∀ i j,x i<x j↔P.lt i j) ∧
    ∀ w∈W,∀ i j,lowerImage (actual z) w (x i)=x j↔P.move w i j

/-- Both actual and lower-image actions have the SAME complete
finite signed age. The hard direction is the cofinal left
factor construction; the reverse embeds by successors.
Consequently it is legitimate to seek a continuous ordinal
action model for RECOVER without losing observations. -/
theorem lower_observes_iff {ι : Type} [Finite ι] {W : Set Code}
    (F : W.Finite) (P : Pattern ι) : LowerObserves z W P↔Observes C z W P := by
  constructor
  · rintro ⟨x,Ord,E⟩
    obtain ⟨a,T⟩:=high_factor z x
    have H (b : Code) (M : b∈W) (i : ι) (y : O) (L : y≤x i) :
      (actual z).act (.app a b) y=y := (A).crit_fix _ _ (L.trans_lt (T b i))
    obtain ⟨y,Y,G⟩:=lower_to_applied (closed z) (lower_transport_law z) x (fun w=>w∈W) a H
    let g := RealizeQiSource.eval C z a
    have S : Observes C ((A).app g z) W P := by
      refine ⟨y,fun i j=>(Y i j).symm.trans (Ord i j),fun w M i j=>?_⟩
      rw [eval_app C (universeLaws ho)]
      exact (G w M i j).symm.trans (E w M i j)
    exact app_reflects g z F S
  · rintro ⟨x,S⟩
    let next (y : O) : O := ⟨Order.succ y.val,ho.succ_lt y.prop⟩
    have N (a b : O) : a<b↔next a≤b := (Order.succ_le_iff (a:=a.val) (b:=b.val)).symm
    have Rise (a : O) : a<next a := lt_succ a.val
    have Mono : StrictMono next := fun a b L=>show Order.succ a.val<Order.succ b.val from Order.succ_strictMono (show a.val<b.val from L)
    have T := original_to_lower (closed z) next N Rise Mono x
    refine ⟨next∘x,fun i j=>(T.1 i j).symm.trans (S.1 i j),?_⟩
    intro w M i j
    exact (T.2 w i j).symm.trans (S.2 w M i j)

#print axioms high_factor
#print axioms lower_observes_iff
end LogicUnity.CrossRepo.DotRecoverFullActualLowerAge
