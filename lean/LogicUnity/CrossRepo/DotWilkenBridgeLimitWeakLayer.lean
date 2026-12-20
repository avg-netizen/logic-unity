import LogicUnity.CrossRepo.DotWilkenBridgeUniformRestartLimit
import LogicUnity.CrossRepo.DotWilkenBridgeStrictRoomFrameNormal

namespace LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakLayer
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open RnDepthTwo (Ex)
open RnKappaIndex (laws)
open DotWilkenBridgeVariableRoofSyntax DotWilkenBridgeVariableRoofGeometry
open DotWilkenBridgeStackedRoofSyntax
open DotWilkenBridgeFiniteStrictFrame DotWilkenBridgeWideRestartSeed
open DotWilkenBridgeStrictRoomFrame DotWilkenBridgeUniformRestartFan
open DotWilkenBridgeSecondStrictNativeWall
open DotWilkenBridgeNativeCycleLimitRoom
open RnSerialCalibration (rows2_rows1)
noncomputable section
set_option maxHeartbeats 2300000

def Layer (n : ℕ) (P : Option RoofPredicate) (R : Rows) (x e : O) : Prop :=
  match n with
  | 0 => match P with
    | none => RestartPentagon R x e
    | some B => StrictFrame B R x e
  | k+1 => ((∃ d,Layer k P R x d ∧ d<e) ∧ R 1 x e) ∧ R 2 x e

def Payload (P : Option RoofPredicate) (R : Rows) (x y : O) : Prop :=
  match P with
  | none => True
  | some B => BelowHead B R x y

theorem layer_ex {n : ℕ} {P : Option RoofPredicate} {R : Rows}
    (H : ∀ B : RoofPredicate,P=some B→Ex R (Head B R)) : Ex R (Layer n P R) := by
  induction n with
  | zero =>
    cases P with
    | none => exact restart_pentagon_ex R
    | some P => exact strict_frame_ex (H P rfl)
  | succ k I =>
    exact ((I.comp Ex.lt (fun _ _ X=>X.le)).guard (k:=1) (by decide)).guard (k:=2) le_rfl

theorem layer_fan {n : ℕ} {P : Option RoofPredicate} {R : Rows} {x e : O}
    (H : Layer n P R x e) :
    ∃ y z s,GridFan R x y z s n e ∧ Payload P R x y ∧ R 1 x e := by
  induction n generalizing e with
  | zero =>
    cases P with
    | none =>
      obtain ⟨y,z,s,F,X⟩ := (show RestartPentagon R x e from H)
      exact ⟨y,z,s,F,trivial,X⟩
    | some P =>
      have H' : StrictFrame P R x e := H
      obtain ⟨y,z,s,T,Ph,Gap⟩ := H'.1
      exact ⟨y,z,s,⟨T.1.1,T.1.2.1,T.1.2.2.1,T.2.1,T.1.2.2.2.1,
        T.1.2.2.2.2.1,H'.2,T.1.2.2.2.2.2⟩,Ph,T.2.2⟩
  | succ n IH =>
    obtain ⟨⟨⟨d,D,L⟩,R1⟩,R2⟩ := H
    obtain ⟨y,z,s,F,P,_⟩ := IH D
    exact ⟨y,z,s,⟨d,F,L,R2⟩,P,R1⟩

theorem layer_of_fan {n : ℕ} {P : Option RoofPredicate} {R : Rows} {x y z s e : O}
    (hR : presents (·≤2) false R) (F : GridFan R x y z s n e) (H : Payload P R x y) :
    Layer n P R x e := by
  induction n generalizing e with
  | zero =>
    have R1 := rows2_rows1 hR F.last_edge
    cases P with
    | none => exact ⟨y,z,s,F,R1⟩
    | some P =>
      obtain ⟨xy,yz,zs,se,Ry,Rz,Re,Rs⟩ := F
      refine ⟨⟨y,z,s,⟨⟨xy,yz,zs,Ry,Rz,Rs⟩,se,R1⟩,H,?_⟩,Re⟩
      simpa only [Gap,Nat.zero_add,Nat.cast_one] using add_one_le_of_lt se
  | succ n IH =>
    obtain ⟨d,D,L,Rd⟩ := F
    exact ⟨⟨⟨d,IH D,L⟩,rows2_rows1 hR Rd⟩,Rd⟩

theorem layer_bare {n : ℕ} {P : Option RoofPredicate} {R : Rows} {x e : O}
    (H : Layer n P R x e) : WeakBare R x e := by
  obtain ⟨y,z,s,F,_,Re⟩ := layer_fan H
  obtain ⟨d,D,⟨xy,yz,zs,sd,Ry,Rz,_,Rs⟩⟩ := F.core
  exact ⟨y,z,s,⟨xy,yz,zs,Ry,Rz,Rs⟩,sd.le.trans D,Re⟩

theorem layer_moves (n : ℕ) (P : Option RoofPredicate)
    (H : ∀ B : RoofPredicate,P=some B→Transports B)
    (Pr : ∀ B : RoofPredicate,P=some B→∀ R x e,B R x e→x≤e) : Transports (Layer n P) := by
  induction n with
  | zero =>
    cases P with
    | none => exact restart_pentagon_moves
    | some P => exact strict_frame_transports (H P rfl) (Pr P rfl)
  | succ n IH =>
    intro R x e f A L Row
    obtain ⟨⟨⟨d,D,de⟩,R1⟩,R2⟩ := A
    have XD := weak_bare_lt (layer_bare D)
    have XE := XD.trans de
    exact ⟨⟨⟨f d,IH D (fun p q X Y Z=>L p q X Y (Z.trans de.le))
      (fun p q X Y Z=>Row p q X Y (Z.trans de.le)),L d e XD.le de le_rfl⟩,
      (Row x e le_rfl XE.le le_rfl).1 R1⟩,(Row x e le_rfl XE.le le_rfl).2 R2⟩

def LayerDemand (n : ℕ) (P : Option RoofPredicate) (Q : RoofPredicate) (R : Rows) (x e : O) : Prop :=
  (∃ d,Layer n P R x d ∧ Q R d e) ∧ R 1 x e

theorem layer_demand_ex {n : ℕ} {R : Rows} {P : Option RoofPredicate} {Q : RoofPredicate}
    (XP : ∀ B : RoofPredicate,P=some B→Ex R (Head B R)) (XQ : Ex R (Q R))
    (Q0 : ∀ d e,Q R d e→d≤e) : Ex R (LayerDemand n P Q R) :=
  ((layer_ex XP).comp XQ Q0).guard (by decide)

theorem layer_demand_moves {n : ℕ} {P : Option RoofPredicate} {Q : RoofPredicate}
    (TP : ∀ B : RoofPredicate,P=some B→Transports B) (TQ : Transports Q)
    (PP : ∀ B : RoofPredicate,P=some B→∀ R x e,B R x e→x≤e)
    (Q0 : ∀ R x e,Q R x e→x≤e) : Transports (LayerDemand n P Q) := by
  rintro R x e f ⟨⟨d,F,D⟩,Re⟩ L Row
  have xd := weak_bare_lt (layer_bare F)
  have de := Q0 _ _ _ D
  exact ⟨⟨f d,layer_moves n P TP PP F (fun p q X Y Z=>L p q X Y (Z.trans de))
    (fun p q X Y Z=>Row p q X Y (Z.trans de)),TQ D (fun p q X Y Z=>L p q (xd.le.trans X) Y Z)
    (fun p q X Y Z=>Row p q (xd.le.trans X) Y Z)⟩,(Row x e le_rfl (xd.le.trans de) le_rfl).1 Re⟩

theorem layer_demand_bare {n : ℕ} {P : Option RoofPredicate} {Q : RoofPredicate}
    {R : Rows} {x e : O} (Q0 : ∀ d e,Q R d e→d≤e) (H : LayerDemand n P Q R x e) :
    WeakBare R x e := by
  obtain ⟨⟨d,F,D⟩,Re⟩ := H
  obtain ⟨y,z,s,T,S,_⟩ := layer_bare F
  exact ⟨y,z,s,T,S.trans (Q0 _ _ D),Re⟩

#print axioms layer_ex
#print axioms layer_of_fan
#print axioms layer_demand_moves
end
end LogicUnity.CrossRepo.DotWilkenBridgeLimitWeakLayer
