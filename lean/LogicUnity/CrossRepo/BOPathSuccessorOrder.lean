import LogicUnity.CrossRepo.BOPathSuccessorPrimitive

/-!
# Exact rank on the primitive recursive set of canonical codes

There is no size restriction on the rank. Codes form an empty
type for a zero tape.
-/

namespace LogicUnity.CrossRepo.BOPath.Successor
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


abbrev Code (P : Pat) := {n : ℕ // good P n=true}

def precedes (P : Pat) (i j : Code P) := earlierAt P i.val j.val=true

instance (P : Pat) : DecidableRel (precedes P) :=
  fun i j => inferInstanceAs (Decidable (earlierAt P i.val j.val=true))

noncomputable def Ready.val (h : Ready P) (i : Code P) : O :=
  (h.good_iff.mp i.property).choose

theorem Ready.rep (h : Ready P) (i : Code P) : least P i.val (h.val i) :=
  (h.good_iff.mp i.property).choose_spec

theorem Ready.below (h : Ready P) (r : HasRankRaw P a) (i : Code P) : h.val i < a :=
  Names.lt (h.rep i).1 r

theorem Ready.ord (h : Ready P) (i j : Code P) : precedes P i j ↔ h.val i < h.val j :=
  h.lt (h.rep i).1 (h.rep j).1

theorem Ready.inj (h : Ready P) : Function.Injective h.val := by
  intro i j e
  exact Subtype.ext (least_unique (h.rep i) (e.symm ▸ h.rep j))

theorem Ready.onto (h : Ready P) (r : HasRankRaw P a) (l : b<a) : ∃ i,h.val i=b := by
  obtain ⟨n,⟨g,t⟩,_⟩ := (h.exact r).mpr l
  exact ⟨⟨n,g⟩,Names.unique (h.rep _).1 t⟩

noncomputable def Ready.iso (h : Ready P) (r : HasRankRaw P a) :
    precedes P ≃r ((· < ·) : Set.Iio a → _ → Prop) where
  toEquiv := Equiv.ofBijective (fun i=>⟨h.val i,h.below r i⟩) (by
    constructor
    · exact fun _ _ e=>h.inj (congrArg Subtype.val e)
    rintro ⟨b,l⟩
    obtain ⟨n,e⟩ := h.onto r l
    exact ⟨n,Subtype.ext e⟩)
  map_rel_iff' := (h.ord _ _).symm

theorem Ready.well (h : Ready P) : IsWellOrder (Code P) (precedes P) :=
  (h.iso h.ranked.choose_spec).toRelEmbedding.isWellOrder

theorem Ready.exact_type (h : Ready P) (r : HasRankRaw P a) [IsWellOrder (Code P) (precedes P)] :
    Ordinal.type (precedes P)=a := by
  let e := (h.iso r).trans Ordinal.ToType.mk.toRelIsoLT
  exact (Ordinal.type_eq.mpr ⟨e⟩).trans (Ordinal.type_toType _)

theorem Ready.exact_pos (h : Ready P) [IsWellOrder (Code P) (precedes P)] (i : Code P) :
    Ordinal.typein (precedes P) i=h.val i := by
  let t := h.iso h.ranked.choose_spec
  let e := t.trans Ordinal.ToType.mk.toRelIsoLT
  have w : Ordinal.ToType.mk.symm (e i) = t i := Ordinal.ToType.mk.symm_apply_apply _
  change Ordinal.typein (precedes P) i=(t i).val
  rw [←w]
  exact (Ordinal.typein_apply e.toInitialSeg i).symm

end LogicUnity.CrossRepo.BOPath.Successor

#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.inj
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.onto
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.ord
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.iso
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.well
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.exact_type
#print axioms LogicUnity.CrossRepo.BOPath.Successor.Ready.exact_pos
