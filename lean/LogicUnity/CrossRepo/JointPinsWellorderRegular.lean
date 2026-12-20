import LogicUnity.CrossRepo.JointPinsWellorderCofinality

/-!
# Simultaneous covers at any infinite regular cardinal

At a regular index length κ, fewer than κ finite supports are bounded.
The same singleton square root therefore covers any two prescribed
families of arrows and points of that size.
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

def Wide (κ : Cardinal.{0}) (B : EmbeddingAlgebra.{0,0} A) (J : B.A) :=
  ∀ ι : Type, #ι < κ → ∀ (a : ι → B.A) (p : ι → A),
    ∃ g, B.app g g = J ∧ (∀ i, a i ∈ Set.range (B.app g)) ∧
      ∀ i, p i ∈ Set.range (B.act g)

theorem supports (reg : κ.IsRegular) (s : #ι < κ)
    (F : ι → Finset κ.ord.ToType) : ∃ x, ∀ i, ∀ y ∈ F i, y < x := by
  open Ordinal in
    let t : κ.ord.ToType → Ordinal.{0} := typein (α:=κ.ord.ToType) (· < ·)
    let f : ι → Ordinal.{0} := fun i => (F i).sup t
    have v (i : ι) : f i < κ.ord :=
      (Finset.sup_lt_iff reg.ord_pos).mpr (fun y _ => typein_lt_self y)
    have h : ⨆ i, f i < κ.ord := iSup_lt_of_lt_cof (s.trans_eq reg.cof_ord.symm) v
    have u : (⨆ i, f i) + 1 < typeLT κ.ord.ToType :=
      ((isSuccLimit_ord reg.aleph0_le).add_one_lt h).trans_eq (type_toType _).symm
    refine ⟨enum (α:=κ.ord.ToType) (· < ·) ⟨_,u⟩,?_⟩
    intro i y l
    rw [← typein_lt_typein (α:=κ.ord.ToType) (· < ·),typein_enum]
    exact (Finset.le_sup (f:=t) l).trans_lt ((Ordinal.le_iSup f i).trans_lt (lt_add_one _))

theorem wide_limit (reg : κ.IsRegular) {D : EmbeddingAlgebra.{0,0} ℕ} (z : D.A)
    [WellFoundedLT (Position z κ.ord.ToType)] :
    Wide κ (algebra κ.ord.ToType z) (factor z ∅) := by
  intro ι s a p
  choose F b u using fun i => (arrows z κ.ord.ToType).full (a i)
  choose G n v using fun i => (levels z κ.ord.ToType).full (p i)
  obtain ⟨x,h⟩ := supports reg s (fun i => F i ∪ G i)
  refine ⟨factor z {x},(factors z).singleton_square x,?_,?_⟩
  · intro i
    have w : ∀ y ∈ F i, y < x := fun y t => h i y (Finset.mem_union_left _ t)
    exact ⟨_,(DividesCountably.preimage z w (b i)).trans (u i)⟩
  intro i
  have w : ∀ y ∈ G i, y < x := fun y t => h i y (Finset.mem_union_right _ t)
  exact ⟨_,(RootCover.preimage z w (n i)).trans (v i)⟩

theorem Wide.lower (h : Wide κ B J) : κ ≤ #A := by
  by_contra! t
  obtain ⟨g,r,_,u⟩ := h A t (fun _ => J) id
  exact lt_irrefl _ (square_gap r (square_moves r) (u (B.crit g)))

theorem Wide.cover (h : Wide κ B J) (u : ℵ₀ < κ) : RootCover B J := by
  intro S s
  haveI : Countable S := s.to_subtype
  obtain ⟨g,r,_,l⟩ := h S (mk_le_aleph0.trans_lt u) (fun _ => J) Subtype.val
  exact ⟨g,r,fun a p => l ⟨a,p⟩⟩

theorem Wide.one (h : Wide κ B J) (u : ℵ₀ ≤ κ) : DividesOne B J := by
  intro a
  obtain ⟨g,r,l,_⟩ := h Unit (by simpa using one_lt_aleph0.trans_le u)
    (fun _ => a) (fun _ => B.crit J)
  obtain ⟨b,t⟩ := l ()
  exact ⟨g,b,r,t⟩

end Size

end LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.supports
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.wide_limit
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.Wide.lower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.Wide.cover
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Size.Wide.one
