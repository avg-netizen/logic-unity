import LogicUnity.CrossRepo.JointPinsWellorderRegular

/-!
# Exact size of the covering models

The finite test has a countable model. The countable test already
supplies simultaneous covers below every uncountable regular cardinal,
in a faithful model whose point set has exactly that size.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical LaverDoughertyJech
open RealizeAbstractTables RealizeClosedShifts RealizeQiSource
open RealizeQiUniversality (initial root)

universe v w
variable {X : Type} [LinearOrder X] {F G : Finset X} {x y : X}
variable {α : Type v} [LinearOrder α]
variable {D : EmbeddingAlgebra.{0,w} ℕ} {z : D.A}

open Cardinal

namespace Size
variable {κ : Cardinal.{0}} {ι : Type}
variable {A : Type} [LinearOrder A] [WellFoundedLT A]
variable {B : EmbeddingAlgebra.{0,0} A} {J : B.A}

open RealizeLaverLists Ordinal

theorem upper (reg : κ.IsRegular) (z : D.A) : #(Position z κ.ord.ToType) ≤ κ := by
  let X := κ.ord.ToType
  have e : #X = κ := (mk_toType _).trans (card_ord _)
  haveI : Infinite X := aleph0_le_mk_iff.mp (reg.aleph0_le.trans_eq e.symm)
  have h : Function.Surjective (fun p : State X => (levels z X).put p.1 p.2) := by
    intro a
    obtain ⟨F,n,v⟩ := (levels z X).full a
    exact ⟨(F,n),v⟩
  refine (mk_le_of_surjective h).trans_eq ?_
  change #(Finset X × ℕ) = κ
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_finset_of_infinite,e,mk_nat,
    Cardinal.mul_eq_left reg.aleph0_le reg.aleph0_le aleph0_ne_zero]

def Model (κ : Cardinal.{0}) : Prop :=
  ∃ (A : Type) (_ : LinearOrder A) (_ : WellFoundedLT A)
    (B : EmbeddingAlgebra.{0,0} A) (J : B.A), #A = κ ∧ Wide κ B J

def StrongModel (κ : Cardinal.{0}) : Prop :=
  ∃ (A : Type) (_ : LinearOrder A) (_ : WellFoundedLT A)
    (B : EmbeddingAlgebra.{0,0} A) (J : B.A) (C : ComposeLaws B),
    #A = κ ∧ Wide κ B J ∧ Function.Injective B.act ∧ Laver B C

theorem StrongModel.weak (u : StrongModel κ) : Model κ := by
  obtain ⟨A,l,w,B,J,_,s,c,_⟩ := u
  exact ⟨A,l,w,B,J,s,c⟩

theorem Model.test (u : Model κ) (h : ℵ₀ < κ) : Critical := by
  obtain ⟨A,l,w,B,J,_,c⟩ := u
  exact (c.cover h).critical

theorem all_regular (reg : κ.IsRegular) (h : Critical) : StrongModel κ := by
  obtain ⟨L,u⟩ := critical_tables.mp h
  let D := system L
  let j : D.A := gen L
  let X := κ.ord.ToType
  haveI : WellFoundedLT (Position j X) := (precise j).mpr (from_countable _ u X)
  have e : Function.Injective D.act := fun _ _ h => Subtype.ext h
  have l : Laver D (compositions L) := RealizeQiUniversality.laws L
  have c := wide_limit reg j
  exact ⟨Position j X,inferInstance,inferInstance,algebra X j,factor j ∅,
    composition X j l,(upper reg j).antisymm c.lower,c,algebra_faithful X j e,laver X j l⟩

theorem regular_iff (reg : κ.IsRegular) (h : ℵ₀ < κ) : Critical ↔ Model κ :=
  ⟨fun t => (all_regular reg t).weak,fun t => t.test h⟩

theorem strong_iff (reg : κ.IsRegular) (h : ℵ₀ < κ) : Critical ↔ StrongModel κ :=
  ⟨all_regular reg,fun t => t.weak.test h⟩

theorem omega_iff : FirstCritical ↔ Model ℵ₀ := by
  constructor
  · rintro ⟨L,u⟩
    let D := initial L
    let j : D.A := root L
    let X := Cardinal.ord.{0} ℵ₀ |>.ToType
    have p : typeLT X ≤ typeLT ℕ := by
      rw [Ordinal.type_nat_lt]
      exact ((Ordinal.type_toType _).trans ord_aleph0).le
    obtain ⟨r⟩ := Ordinal.type_le_iff'.mp p
    let e := OrderEmbedding.ofStrictMono r (fun _ _ l => r.map_rel_iff.mpr l)
    haveI : WellFoundedLT (Position j X) := (precise j).mpr
      (Subrelation.wf (fun {_ _} t => (less_map j e _ _).mpr t) (InvImage.wf (map e) u))
    have c := wide_limit isRegular_aleph0 j
    exact ⟨Position j X,inferInstance,inferInstance,algebra X j,factor j ∅,
      (upper isRegular_aleph0 j).antisymm c.lower,c⟩
  rintro ⟨A,l,w,B,J,_,c⟩
  exact first_one.mpr ⟨A,l,w,B,J,c.one le_rfl⟩

end Size

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.upper
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.all_regular
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.regular_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.strong_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.omega_iff
