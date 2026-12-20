import LogicUnity.CrossRepo.JointPinsWellorderAxis

/-!
# The critical point is the initial ordinal itself

For an uncountable regular κ, each proper initial segment below the
empty root's critical point has cardinality less than κ. The singleton
roots inject κ into that critical segment.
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

open Ordinal

omit [LinearOrder X] in
theorem little_states (u : ℵ₀ < κ) (s : #X < κ) : #(State X) < κ := by
  rcases finite_or_infinite X with h|h
  · exact mk_le_aleph0.trans_lt u
  have p : ℵ₀ ≤ #X := aleph0_le_mk X
  change #(Finset X × ℕ) < _
  rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_finset_of_infinite,mk_nat,
    Cardinal.mul_eq_left p p aleph0_ne_zero]
  exact s

variable (z)

theorem prior_bound (x : X) :
    #(Set.Iio (singlePoint z x)) ≤ #(State (Set.Iio x)) := by
  let e : Set.Iio x ↪o X := OrderEmbedding.ofStrictMono Subtype.val (fun _ _ l => l)
  let f : State (Set.Iio x) → Position z X :=
    fun p => (levels z X).put (map e p).1 (map e p).2
  have h : Set.Iio (singlePoint z x) ⊆ Set.range f := by
    intro a p
    obtain ⟨F,n,w,rfl⟩ := earlier_points z (x:=x) p
    obtain ⟨b,v⟩ := in_image e (F,n) (fun y t => ⟨⟨y,w y t⟩,rfl⟩)
    exact ⟨b,by simp only [f,v]⟩
  exact (mk_le_mk_of_subset h).trans mk_range_le

theorem room (reg : κ.IsRegular) : CanAppend κ.ord.ToType := by
  intro F
  obtain ⟨x,h⟩ := supports reg (ι:=Unit) (by simpa using one_lt_aleph0.trans_le reg.aleph0_le)
    (fun _ => F)
  exact ⟨x,h ()⟩

theorem little (reg : κ.IsRegular) (u : ℵ₀ < κ)
    {a : Position z κ.ord.ToType}
    (h : a < (levels z κ.ord.ToType).put ∅ (kappa D z 0)) : #(Set.Iio a) < κ := by
  obtain ⟨x,t⟩ := cofinal_points z (room reg) h
  have e : #(Set.Iio x) < κ := Cardinal.lt_ord.mp (typein_lt_self x)
  exact (mk_le_mk_of_subset (Set.Iio_subset_Iio t.le)).trans_lt
    ((prior_bound z x).trans_lt (little_states u e))

theorem rank (reg : κ.IsRegular) (u : ℵ₀ < κ)
    [WellFoundedLT (Position z κ.ord.ToType)] :
    typein (α:=Position z κ.ord.ToType) (· < ·)
      ((levels z κ.ord.ToType).put ∅ (kappa D z 0)) = κ.ord := by
  let b := (levels z κ.ord.ToType).put ∅ (kappa D z 0)
  have d (x : κ.ord.ToType) : singlePoint z x < b := by
    change (levels z _).put {x} (kappa D z 0) < _
    rw [show b = _ from (axis_at z {x} 0).symm,Finset.card_singleton,Nat.add_zero]
    exact level_strict z {x} (kappa_lt_succ D z 0)
  apply le_antisymm
  · by_contra! p
    obtain ⟨a,e⟩ := (typein (α:=Position z κ.ord.ToType) (· < ·)).mem_range_of_rel p
    have l : a < b := (typein_lt_typein _).mp (e.trans_lt p)
    have q := little z reg u l
    have r := congrArg Ordinal.card e
    rw [card_typein,card_ord] at r
    exact q.ne r
  rw [ord_le,card_typein]
  let f : κ.ord.ToType → Set.Iio b := fun x => ⟨_,d x⟩
  have m : StrictMono f := fun _ _ l => points_increasing z l
  exact (mk_ord_toType κ).symm.trans_le (mk_le_of_injective m.injective)

end Size

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.prior_bound
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.little
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.rank
