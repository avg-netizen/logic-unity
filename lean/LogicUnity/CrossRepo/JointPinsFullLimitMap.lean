import LogicUnity.CrossRepo.JointPinsFullLimitCompare

/-!
# Comparison is invariant under every order embedding

Descending chains only need countably many parameters. This removes
the universe bound on the test as well.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open JointPins ImageMover FactLogic SubtleOmega TriplesMeasureSeeds CompletionLos
open RealizeAbstractTables LaverDoughertyJech AppDyadicCritical RealizeLaverLists
open RealizeClosedShifts RealizeQiSource
namespace Full
set_option linter.unusedSectionVars false
universe u v w
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
variable {H A : Set (IterUlt M)} {p q r : ℕ → ℕ} {i n : ℕ}
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff LocallyFinite)
namespace Limit
variable {X : Type v} [LinearOrder X] {Y : Type*} [LinearOrder Y]
    {D : EmbeddingAlgebra.{0,w} ℕ} (z : D.A)
variable {a b : X} {F G K : Finset X} {j m : ℕ}
local notation "ax" => kappa D z
variable {x y t : State X}


def map (h : X ↪o Y) (x : State X) : State Y := (x.1.map h.toEmbedding,x.2)

theorem pos_map (h : X ↪o Y) (F : Finset X) (a : X) :
    pos (F.map h.toEmbedding) (h a) = pos F a := by
  rw [pos,Finset.filter_map,Finset.card_map,pos]
  congr 1
  ext i
  simp [h.lt_iff_lt]

theorem add_map (h : X ↪o Y) (t : State X) (a : X) :
    add z (map h t) (h a) = map h (add z t a) := by
  rcases t with ⟨F,n⟩
  have k : h a ∈ F.map h.toEmbedding ↔ a ∈ F := by
    simp [Finset.mem_map]
  by_cases u : a ∈ F
  · exact (present z (k.mpr u) n).trans (congrArg (map h) (present z u n).symm)
  change add z (F.map h.toEmbedding,n) (h a) = _
  rw [fresh z (mt k.mp u),fresh z u,pos_map]
  simp only [map,Finset.map_insert]
  rfl

theorem grow_map (h : X ↪o Y) (F : Finset X) (t : State X) :
    grow z (F.map h.toEmbedding) (map h t) = map h (grow z F t) := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F _ ih =>
    rw [Finset.map_insert,insert_any,insert_any,ih]
    exact add_map z h _ _

theorem less_map (h : X ↪o Y) (x y : State X) :
    Less z (map h x) (map h y) ↔ Less z x y := by
  have q : (map h x).1 ∪ (map h y).1 = (x.1 ∪ y.1).map h.toEmbedding :=
    (Finset.map_union ..).symm
  rw [Less,q,grow_map,grow_map]
  rfl

theorem in_image (h : X ↪o Y) (y : State Y) (a : ∀ i ∈ y.1, i ∈ Set.range h) :
    ∃ x, map h x = y := by
  let G := y.1.preimage h h.injective.injOn
  refine ⟨(G,y.2),Prod.ext ?_ rfl⟩
  change G.map h.toEmbedding = _
  ext i
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j,m,rfl⟩
    exact Finset.mem_preimage.mp m
  intro m
  obtain ⟨j,rfl⟩ := a i m
  exact ⟨j,Finset.mem_preimage.mpr m,rfl⟩

def CountableTest (z : D.A) :=
  ∀ (X : Type) [LinearOrder X] [WellFoundedLT X] [Countable X],
    WellFounded (Less (X:=X) z)

theorem from_countable (h : CountableTest z) (X : Type v) [LinearOrder X] [WellFoundedLT X] :
    WellFounded (Less (X:=X) z) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨a,d⟩
  let S := ⋃ n : ℕ, ((a n).1 : Set X)
  have c : S.Countable := Set.countable_iUnion (fun n => (a n).1.countable_toSet)
  haveI : Countable S := c.to_subtype
  let Y := Shrink.{0} S
  let w := (equivShrink.{0} S).symm
  letI : LinearOrder Y := LinearOrder.lift' w w.injective
  haveI : Countable Y := w.injective.countable
  have t : StrictMono (fun y : Y => (w y).val) := fun _ _ l => l
  let u := OrderEmbedding.ofStrictMono _ t
  haveI : WellFoundedLT Y := t.wellFoundedLT
  have k (n) : ∃ b, map u b = a n := by
    refine in_image u _ (fun i m => ?_)
    have g : i ∈ S := Set.mem_iUnion.mpr ⟨n,m⟩
    obtain ⟨y,l⟩ := w.surjective ⟨i,g⟩
    exact ⟨y,congrArg Subtype.val l⟩
  choose b B using k
  have r (n) : Less z (b (n+1)) (b n) := by
    rw [←less_map z u,B,B]
    exact d _
  exact (wellFounded_iff_isEmpty_descending_chain.mp (h Y)).false ⟨b,r⟩

theorem countable_iff : CountableTest z ↔ Sound z :=
  ⟨fun h X _ _ => from_countable z h X,fun h X _ _ _ => h X⟩

end Limit

end Full

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.add_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.grow_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.less_map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.in_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.from_countable
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.countable_iff
