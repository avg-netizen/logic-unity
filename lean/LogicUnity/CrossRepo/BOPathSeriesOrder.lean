import LogicUnity.CrossRepo.BOPathSeriesIndex

/-!
# One primitive recursive relation on the full natural numbers

A chain of nested roots yields a strict well-order of exactly
the supremum of their ranks.
-/

namespace LogicUnity.CrossRepo.BOPath.Series
open LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach RawRankCutCertificates
open Primrec
open Notation (pathOf number path_number number_path)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j m n k : ℕ} {x y a b : O} {P Q : Pat}
variable {xs ys : List ℕ}

variable {p : ℕ → Pat} {f : ℕ → O}

def precedes (p : ℕ → Pat) (i j : ℕ) := earlierAt p (select p i) (select p j) = true

instance (p : ℕ → Pat) : DecidableRel (precedes p) :=
  fun i j => inferInstanceAs (Decidable (earlierAt p (select p i) (select p j) = true))

theorem Chain.precedes_pr (h : Chain p f) : PrimrecRel (precedes p) :=
  Primrec.eq.comp (h.lt_pr.comp (h.select_pr.comp fst) (h.select_pr.comp snd)) (const true)

noncomputable def Chain.val (h : Chain p f) (i : ℕ) : O :=
  (h.good_iff.mp (h.selected i)).choose

theorem Chain.rep (h : Chain p f) (i : ℕ) : least p (select p i) (h.val i) :=
  (h.good_iff.mp (h.selected i)).choose_spec

theorem Chain.val_lt (h : Chain p f) (n : ℕ) : h.val n < ⨆ j,f j :=
  h.covers.mp ⟨_,(h.rep n).1⟩

theorem Chain.ord (h : Chain p f) : precedes p i j ↔ h.val i < h.val j :=
  h.lt (h.rep i).1 (h.rep j).1

theorem Chain.encoded (h : Chain p f) (t : names p n a) : h.val (encode p n) = a :=
  unique (h.rep _).1 (h.encode_correct t).1

theorem Chain.onto (h : Chain p f) (l : a < ⨆ j,f j) : ∃ n, h.val n = a := by
  obtain ⟨n,t⟩ := h.covers.mpr l
  exact ⟨_,h.encoded t⟩

theorem Chain.inj (h : Chain p f) : Function.Injective h.val := by
  intro i j e
  exact h.mono.injective (least_unique (h.rep i) (e.symm ▸ h.rep j))

noncomputable def Chain.iso (h : Chain p f) :
    precedes p ≃r ((· < ·) : Set.Iio (⨆ j,f j) → _ → Prop) where
  toEquiv := Equiv.ofBijective (fun i => ⟨h.val i,h.val_lt i⟩) (by
    constructor
    · exact fun _ _ e => h.inj (congrArg Subtype.val e)
    rintro ⟨a,l⟩
    obtain ⟨n,e⟩ := h.onto l
    exact ⟨n,Subtype.ext e⟩)
  map_rel_iff' := h.ord.symm

theorem Chain.well (h : Chain p f) : IsWellOrder ℕ (precedes p) :=
  h.iso.toRelEmbedding.isWellOrder

theorem Chain.exact_type (h : Chain p f) [IsWellOrder ℕ (precedes p)] :
    Ordinal.type (precedes p) = ⨆ j,f j := by
  let e := h.iso.trans Ordinal.ToType.mk.toRelIsoLT
  exact (Ordinal.type_eq.mpr ⟨e⟩).trans (Ordinal.type_toType _)

theorem Chain.exact_pos (h : Chain p f) [IsWellOrder ℕ (precedes p)] (i : ℕ) :
    Ordinal.typein (precedes p) i = h.val i := by
  let e := h.iso.trans Ordinal.ToType.mk.toRelIsoLT
  have w : Ordinal.ToType.mk.symm (e i) = h.iso i := Ordinal.ToType.mk.symm_apply_apply _
  change Ordinal.typein (precedes p) i = (h.iso i).val
  rw [← w]
  exact (Ordinal.typein_apply e.toInitialSeg i).symm


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.precedes_pr
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.encoded
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.onto
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.inj
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.well
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.exact_type
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.exact_pos
