import LogicUnity.CrossRepo.JointPinsCardinalRoom
import LogicUnity.CrossRepo.JointPinsProductCarrier
import LogicUnity.CrossRepo.JointPinsPairReflect

/-!
# The ordinal positions of the prescribed images

For a hull closed under the original shifts and their partial inverses,
the equation prescribes a cofinal family of positions in the target
suborder. Equality at just these positions determines the isomorphism
between the suborders, including its total order type.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "j" => up M
local notation "k" => kShift M
local notation "D" => Set.Iio (s 1)

open PairSlots (Reflect)
open Products (Carrier)
open Ordinal (typein typein_lt_type typein_surj typein_apply typein_inj typein_lt_typein)
variable {H B : Set (IterUlt M)}

noncomputable def position {X : Type u} [LinearOrder X] [WellFoundedLT X] (x : X) :=
  typein (α:=X) (· < ·) x

theorem position_iso {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    [WellFoundedLT X] [WellFoundedLT Y] (e : X ≃o Y) (x : X) :
    position (e x) = position x :=
  typein_apply e.toRelIsoLT.toInitialSeg _

theorem position_lt {X : Type u} [LinearOrder X] [WellFoundedLT X] {x y : X} :
    position x < position y ↔ x < y :=
  typein_lt_typein _

theorem position_mono {X Y : Type u} [LinearOrder X] [LinearOrder Y]
    [WellFoundedLT X] [WellFoundedLT Y] {f : X → Y} (h : StrictMono f) (x : X) :
    position x ≤ position (f x) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_contra! b
    obtain ⟨z,e⟩ := typein_surj (α:=X) (· < ·)
      (b.trans (typein_lt_type (α:=X) (· < ·) x))
    have l : z < x := position_lt.mp (lt_of_eq_of_lt e b)
    exact (ih z l).not_gt ((position_lt.mpr (h l)).trans_eq e.symm)

def prescribed (M : NormalMeasure Ω) (z : IterUlt M) := kShift M (up M z)

def source (v : Reflect H) (z : H) : H := ⟨k z.val,v.maps skipSecond_strict z.property⟩

def target (v : Set.MapsTo (prescribed M) H B) (z : H) : B := ⟨prescribed M z.val,v z.property⟩

noncomputable def requested (v : Reflect H) (z : H) := position (source v z)
noncomputable def observed (w : Set.MapsTo (prescribed M) H B) (z : H) := position (target w z)

/-- The position vector is indexed by the original suborder H. -/
def positions (H : Set I) (P : Set I → Prop) : Set (H → Ordinal.{u}) :=
  {ρ | ∃ (B : Set I) (w : Set.MapsTo (prescribed M) H B), P B ∧ observed w = ρ}

theorem high_source (v : Reflect H) (x : H) : ∃ z : H, x < source v z := by
  obtain ⟨n,l⟩ := v.cofinal x
  exact ⟨v.point n,lt_of_lt_of_le l (show v.point n ≤ source v (v.point n) from
    (skip_mover M).mono.le_apply)⟩

theorem high_target (v : Reflect H) (w : Set.MapsTo (prescribed M) H B)
    (y : B) : ∃ z : H, y < target w z := by
  have more (p : I) : ∃ n, p < s n :=
    Quotient.inductionOn p fun a => ⟨_,arity_le_lt_seed M a.fn⟩
  obtain ⟨n,l⟩ := more y.val
  have u : s n ≤ j (s n) := up_strict.le_apply
  exact ⟨v.point n,l.trans_le (u.trans (skip_mover M).mono.le_apply)⟩

theorem same_type (v : Reflect H) (w : Set.MapsTo (prescribed M) H B)
    (e : observed w = requested v) : Ordinal.type (α:=H) (· < ·) = Ordinal.type (α:=B) (· < ·) := by
  apply le_antisymm
  · by_contra! l
    obtain ⟨x,h⟩ := typein_surj (α:=H) (· < ·) l
    obtain ⟨z,a⟩ := high_source v x
    have t : position (target w z) = position (source v z) := congrFun e z
    exact (position_lt.mpr a).not_ge
      (t.symm.trans_le ((typein_lt_type _ (target w z)).le.trans_eq h.symm))
  by_contra! l
  obtain ⟨x,h⟩ := typein_surj (α:=B) (· < ·) l
  obtain ⟨z,a⟩ := high_target v w x
  have t : position (target w z) = position (source v z) := congrFun e z
  exact (position_lt.mpr a).not_ge
    (t.trans_le ((typein_lt_type _ (source v z)).le.trans_eq h.symm))

theorem matched_iff (v : Reflect H) (w : Set.MapsTo (prescribed M) H B) :
    observed w = requested v ↔ ∃ e : H ≃o B, ∀ z, e (source v z) = target w z := by
  constructor
  · intro h
    obtain ⟨u⟩ := Ordinal.type_eq.mp (same_type v w h)
    let e := OrderIso.ofRelIsoLT u
    refine ⟨e,fun z => (typein_inj (α:=B) (· < ·)).mp ?_⟩
    exact (position_iso e _).trans (congrFun h z).symm
  rintro ⟨e,u⟩
  funext z
  exact (congrArg position (u z).symm).trans (position_iso e _)

theorem extend_iso (v : Reflect H) (w : Set.MapsTo (prescribed M) H B)
    (e : H ≃o B) (h : ∀ z, e (source v z) = target w z) :
    ∃ r : I → I, (∀ z, r (k z) = prescribed M z) ∧
      (∀ x : H, r x.val = (e x).val) ∧ StrictMonoOn r H := by
  classical
  haveI : Nonempty I := ⟨s 0⟩
  let r (p : I) := if m : p ∈ H then (e ⟨p,m⟩).val else prescribed M (Function.invFun k p)
  have t (x : H) : r x.val = (e x).val := dif_pos x.property
  refine ⟨r,?_,t,?_⟩
  · intro z
    by_cases m : k z ∈ H
    · let y : H := ⟨z,v.reflects skipSecond_strict z m⟩
      exact (t (source v y)).trans (congrArg Subtype.val (h y))
    simp only [r,dif_neg m,Function.leftInverse_invFun (skip_mover M).mono.injective z]
  intro x hx y hy l
  rw [t ⟨x,hx⟩,t ⟨y,hy⟩]
  exact e.strictMono l

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.position_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.same_type
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.matched_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.extend_iso
