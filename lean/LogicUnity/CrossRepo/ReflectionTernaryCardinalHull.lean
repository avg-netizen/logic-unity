import LogicUnity.CrossRepo.ReflectionTernaryTallHull
import LogicUnity.CrossRepo.ReflectionTernaryFixedTails

/-! Cardinal-form tall hull criterion for the canonical clique.
One standard Chang substructure of the countable finitary algebra
supplies the assumptions; that existence is not assumed in ZFC. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation

open Ordinal Cardinal Set

private theorem cardinalInitial {l : Ordinal.{0}} (b : Point l) :
    #(Set.Iio b) = Cardinal.lift.{1} b.val.card := by
  let e : Set.Iio b ≃ Set.Iio b.val := {
    toFun x := ⟨x.val.val,x.prop⟩
    invFun x := ⟨⟨x.val,(show x.val < b.val from x.prop).trans b.prop⟩,x.prop⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  exact (Cardinal.mk_congr e).trans (Cardinal.mk_Iio_ordinal _)

private theorem typeInitial {l : Ordinal.{0}} (b : Point l) :
    Ordinal.type (α := Set.Iio b) LT.lt = Ordinal.lift.{1} b.val := by
  let e : Set.Iio b ≃o Set.Iio b.val := {
    toFun x := ⟨x.val.val,x.prop⟩
    invFun x := ⟨⟨x.val,(show x.val < b.val from x.prop).trans b.prop⟩,x.prop⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl }
  exact e.ordinalType_congr.trans (Ordinal.type_lt_Iio _)

theorem clique_of_cardinal_hull {l : Ordinal.{0}} {d : Cardinal.{0}}
    (inf : ℵ₀≤d) (b : Point l) (bval : b.val=d.ord) (room : d<l.card)
    {A : Set (Point l)} (cl : Closed A) (sam : AllSamples A)
    (size : #A=Cardinal.lift.{1} d) (small : #(↥(A∩Iio b))<Cardinal.lift.{1} d)
    (bA : b∈A) (below : ∃ s : Point l, s∈A ∧ s<b)
    (aboveAll : ∃ z : A,∀ x : A,x≤z)
    (down : ∀ x∈A,x<b → ∀ y<x,y∈A) :
    ∃ X : ℕ → Point l, StrictMono X ∧ (∀ i,X i<b) ∧
      ∀ i j k,i<j → j<k → T (X i) (X j) (X k) := by
  classical
  have lt : Ordinal.type (α := A) LT.lt < Ordinal.lift.{1} l := by
    have h : (Ordinal.type (α := A) LT.lt).card < (Ordinal.lift.{1} l).card := by
      rw [Ordinal.card_type,size,← Ordinal.lift_card,Cardinal.lift_lt]
      exact room
    exact (Cardinal.lt_ord.mpr h).trans_le (Cardinal.ord_card_le _)
  obtain ⟨q,ql,eq⟩ := Ordinal.lt_lift_iff.mp lt
  let Q : Point l := ⟨q,ql⟩
  have etype : Ordinal.type (α := A) LT.lt = Ordinal.type (α := Set.Iio Q) LT.lt :=
    eq.symm.trans (typeInitial Q).symm
  let φ : A ≃o Set.Iio Q := OrderIso.ofRelIsoLT (Ordinal.type_eq.mp etype).some
  have qcard : q.card=d := by
    have h := Cardinal.mk_congr φ.toEquiv
    rw [size,cardinalInitial,Cardinal.lift_inj] at h
    exact h.symm
  have bq : b<Q := by
    have le : b.val≤q := by
      rw [bval]
      exact Cardinal.ord_le.mpr qcard.symm.le
    refine lt_of_le_of_ne le ?_
    intro vEq
    obtain ⟨z,high⟩ := aboveAll
    let w : Set.Iio Q := φ z
    have same : b.val=q := congrArg Subtype.val vEq
    have wz : w.val.val<d.ord := by rw [← bval,same]; exact w.prop
    have nxt : w.val.val+1<q := by
      rw [← same,bval]
      exact (Cardinal.isSuccLimit_ord inf).add_one_lt wz
    let t : Set.Iio Q := ⟨⟨w.val.val+1,nxt.trans ql⟩,nxt⟩
    have wt : w<t := (show w.val.val < w.val.val+1 from lt_add_one _)
    have le' := φ.monotone (high (φ.symm t))
    rw [φ.apply_symm_apply] at le'
    exact (not_lt_of_ge le') wt
  have miss : ∃ x<b,x∉A := by
    by_contra! all
    have eqSets : A∩Iio b=Iio b := inter_eq_right.mpr all
    rw [eqSets,cardinalInitial,bval,Cardinal.card_ord] at small
    exact (lt_irrefl _ small)
  obtain ⟨s,sA,sb⟩ := below
  exact clique_of_gapped_tall_hull cl sam bA bq sA sb φ down miss

end LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples.Condensation.clique_of_cardinal_hull
