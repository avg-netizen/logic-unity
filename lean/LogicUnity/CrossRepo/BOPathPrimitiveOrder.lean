import LogicUnity.CrossRepo.BOPathPrimitiveIndex

/-!
# A primitive recursive well-order on all natural numbers

The order type is the full order-two core bound. There is no
separate domain condition and no extra interval for rejected words.
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


open Notation
open Alexander313.Carlson (coreBound)

def before (i j : ℕ) := ltCode (address i) (address j)

def precedes (i j : ℕ) := before i j = true

instance : DecidableRel precedes := fun i j => inferInstanceAs (Decidable (before i j = true))

theorem before_pr : Primrec₂ before :=
  lt_pr.comp (address_pr.comp fst) (address_pr.comp snd)

theorem precedes_pr : PrimrecRel precedes :=
  Primrec.eq.comp before_pr (const true)

def transport : precedes ≃r ((· < ·) : Code → Code → Prop) where
  toEquiv := codes
  map_rel_iff' := Iff.rfl

instance standard : IsWellOrder ℕ precedes :=
  transport.toRelEmbedding.isWellOrder

theorem wf : WellFounded precedes :=
  transport.toRelEmbedding.wellFounded Code.wf

theorem type_eq : Ordinal.type precedes = coreBound := by
  let f := transport.trans (Code.orderIso.trans Ordinal.ToType.mk).toRelIsoLT
  exact (Ordinal.type_eq.mpr ⟨f⟩).trans (Ordinal.type_toType coreBound)

theorem measure (i : ℕ) : Ordinal.typein precedes i = (code i).val := by
  let f := transport.trans (Code.orderIso.trans Ordinal.ToType.mk).toRelIsoLT
  have e : Ordinal.ToType.mk.symm (f i) = Code.orderIso (code i) :=
    Ordinal.ToType.mk.symm_apply_apply _
  change Ordinal.typein precedes i = (Code.orderIso (code i)).val
  rw [← e]
  exact (Ordinal.typein_apply f.toInitialSeg i).symm


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.before_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.precedes_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.standard
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.wf
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.type_eq
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.measure
