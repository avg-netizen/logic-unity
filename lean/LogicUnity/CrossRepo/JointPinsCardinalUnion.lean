import LogicUnity.CrossRepo.JointPinsCardinalInsertion
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Combining signed solutions across the base

One fresh target coordinate assembles local solutions without any
coherence requirements on their overlaps. Hence a failure of the
original equation at a cardinal of cofinality κ already forces a
smaller failure for the equation with just one leading shift.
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

variable {F : Set (IterUlt M)} {c : Cardinal.{u}}

/-- The intermediate equation leaves one target coordinate free. -/
def OneShift (F : Set I) : Prop :=
  ∃ f : I → I, DiagramOn F f ∧ ∀ z, f (k z) = j z

theorem one_of_retraction {g : I → I} (v : Function.LeftInverse g k) (d : DiagramOn F g) :
    OneShift F := by
  have t : DiagramOn Set.univ j := DiagramOn.reindex succ_strict
  exact ⟨j ∘ g,d.comp t (fun _ _ => trivial),fun z => congrArg j (v z)⟩

theorem signed_union (A : Ω → Set I) (w : ∀ a, OneShift (A a))
    (u : ∀ p ∈ F, {a | p ∈ A a} ∈ M.U) : Signed F := by
  classical
  choose G d inv using w
  choose r t using fun p => assemble (fun a => G a p)
  refine ⟨r,(slice_iff G t).mpr ?_,?_⟩
  · intro B h
    have b := all_countable (M:=M) (fun x : B => {a | x.val ∈ A a}) fun x => u _ (h x.property)
    exact Filter.mem_of_superset b fun a ha => (d a).restrict fun p hp => ha ⟨p,hp⟩
  intro z
  rw [k_up_first_square]
  apply slice_eq_iff.mpr
  refine Filter.mem_of_superset (M.U.inter_mem (t (k z)) (slice_up (j z))) ?_
  rintro a ⟨l,b⟩
  exact (Eq.trans l (inv a z)).trans (Eq.symm b)

include M in
theorem base_order_type : (#Ω).ord = Ordinal.type (α:=Ω) (· < ·) := by
  refine le_antisymm (ord_le_type _) (le_of_not_gt fun h => ?_)
  obtain ⟨a,e⟩ := Ordinal.typein_surj (α:=Ω) (· < ·) h
  have v : #(Set.Iio a) = #Ω := by
    change (Ordinal.typein (α:=Ω) (· < ·) a).card = #Ω
    rw [e,card_ord]
  obtain ⟨f⟩ := v.symm.le
  have l : {x | (f x).val < a} ∈ M.U :=
    Filter.mem_of_superset Filter.univ_mem fun x _ => (f x).property
  obtain ⟨_,_,q⟩ := bounded_const M l
  obtain ⟨x,hx⟩ := M.U.nonempty_of_mem q
  obtain ⟨y,hy,i⟩ := M.above q x
  exact i.ne (f.injective (Subtype.ext (Eq.trans hx (Eq.symm hy))))

theorem union_of_cofinality (h : (#F).ord.cof = #Ω) :
    ∃ A : Ω → Set I, (∀ a, A a ⊆ F ∧ #(A a) < #F) ∧
      (∀ x ∈ F, {a | x ∈ A a} ∈ M.U) := by
  classical
  let X := (#F).ord.ToType
  obtain ⟨S,q,b⟩ := Ordinal.exists_ord_cof_eq X
  have t : Ordinal.type (α:=Ω) (· < ·) = Ordinal.type (α:=S) (· < ·) := by
    rw [←base_order_type (M:=M),b]
    exact congrArg Cardinal.ord (h.symm.trans (Ordinal.cof_toType _).symm)
  obtain ⟨g⟩ := Ordinal.type_eq.mp t
  let f : Ω ≃o S := OrderIso.ofRelIsoLT g
  have u : #X = #F := mk_ord_toType _
  obtain ⟨e⟩ := Cardinal.eq.mp u
  let A (a : Ω) := (fun z : X => (e z).val) '' Set.Iio (f a).val
  refine ⟨A,fun a => ⟨?_,?_⟩,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact (e z).property
  · have j' : (#X).ord = Ordinal.type (α:=X) (· < ·) :=
      (congrArg Cardinal.ord u).trans (Ordinal.type_toType _).symm
    exact mk_image_le.trans_lt ((mk_Iio_lt (f a).val j').trans_eq u)
  intro x hx
  obtain ⟨z,p⟩ := e.surjective (⟨x,hx⟩ : F)
  obtain ⟨y,m,l⟩ := q z
  obtain ⟨i,r⟩ := f.surjective ⟨y,m⟩
  refine Filter.mem_of_superset (M.tail i) fun a ha => ⟨z,?_,congrArg Subtype.val p⟩
  have v : (⟨y,m⟩ : S) < f a := lt_of_eq_of_lt r.symm (f.strictMono ha)
  exact l.trans_lt v

theorem smaller_failure (h : (#F).ord.cof = #Ω) (n : ¬ Signed F) :
    ∃ A ⊆ F, #A < #F ∧ ¬ OneShift A := by
  obtain ⟨A,v,u⟩ := union_of_cofinality h
  by_contra! w
  exact n (signed_union A (fun a => w _ (v a).1 (v a).2) u)

theorem selector_strict_of_cof (M : NormalMeasure Ω) (h : (selectorSize M).ord.cof = #Ω) :
    selectorSize M < threshold M := by
  refine lt_of_le_of_ne (selector_le_threshold M) fun e => ?_
  obtain ⟨F,b,n⟩ := (signed_exact M).1
  have i := b.trans e.symm
  obtain ⟨A,_,l,v⟩ := smaller_failure (F:=F) (by rw [i,h]) n
  obtain ⟨g,m,t⟩ := selector_retraction (l.trans_eq i)
  exact v (one_of_retraction m t)

theorem threshold_lower_witness (M : NormalMeasure Ω)
    (h : (threshold M).ord.cof = #Ω) :
    ∃ A : Set (IterUlt M), selectorSize M ≤ #A ∧ #A < threshold M ∧ Signed A ∧
      ¬ OneShift A := by
  obtain ⟨F,b,n⟩ := (signed_exact M).1
  obtain ⟨A,_,l,v⟩ := smaller_failure (F:=F) (by rw [b,h]) n
  have t := l.trans_eq b
  refine ⟨A,le_of_not_gt ?_,t,?_,v⟩
  · intro w
    obtain ⟨g,m,d⟩ := selector_retraction w
    exact v (one_of_retraction m d)
  by_contra w
  exact t.not_ge ((signed_exact M).2 ⟨A,rfl,w⟩)

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.signed_union
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.base_order_type
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.union_of_cofinality
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.smaller_failure
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.selector_strict_of_cof
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.threshold_lower_witness
