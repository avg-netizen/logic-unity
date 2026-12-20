import LogicUnity.CrossRepo.JointPinsCardinalSelector

/-!
# The exact scope of one simultaneous coordinate insertion

The unary selector size is precisely the first size at which a family
of arbitrary measure-one sequence tests defeats insertion of a common
second coordinate. The signed application problem cannot fail earlier.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M
local notation "s" => seed (M:=M)
local notation "k" => kShift M
local notation "D" => Set.Iio (s 1)

variable {F : Set (IterUlt M)} {c : Cardinal.{u}}

/-- The lower bound permits tests of different, unbounded finite arities. -/
theorem selector_insert {α : Type u} (b : #α < selectorSize M)
    (T : α → Set (ℕ → Ω)) (h : ∀ i, AE M (T i)) :
    ∃ f : Ω → Ω, ∀ i, AE M {w | insSecond f w ∈ T i} := by
  choose N hN using h
  let A (i : α) : Set (Fin (N i+2) → Ω) :=
    {xs | ∀ w : ℕ → Ω, (∀ j : Fin (N i+2), w j = xs j) → w ∈ T i}
  have H (i : α) : prodMem M (N i+2) (A i) := raise (by omega) (hN i)
  let Q (i : α) (x y : Ω) := prodMem M (N i) {xs | Fin.cons x (Fin.cons y xs) ∈ A i}
  obtain ⟨f,_,U⟩ := selector_binary b Q H
  refine ⟨f,fun i => ⟨N i+1,?_⟩⟩
  change {x | prodMem M (N i) {xs | ∀ w : ℕ → Ω,
    (∀ j : Fin (N i+1), w j = (Fin.cons (α:=fun _ => Ω) x xs) j) →
      insSecond f w ∈ T i}} ∈ M.U
  refine Filter.mem_of_superset (U i) (fun x hx => prodMem_mono M ?_ hx)
  intro xs good w e
  apply good (insSecond f w)
  intro i'
  refine Fin.cases ?_ (fun k' => ?_) i'
  · exact e 0
  · refine Fin.cases ?_ (fun k' => ?_) k'
    · change f (w 0) = f x
      exact congrArg f (e 0)
    · change w (k'.val+1) = xs k'
      simpa only [Fin.cons_succ,Fin.val_succ] using e k'.succ

theorem selector_insert_iff :
    c < selectorSize M ↔ ∀ (α : Type u), #α ≤ c → ∀ T : α → Set (ℕ → Ω),
      (∀ i, AE M (T i)) → ∃ f : Ω → Ω, ∀ i, AE M {w | insSecond f w ∈ T i} := by
  refine ⟨fun h α b => selector_insert (b.trans_lt h),fun h => selector_binary_iff.mpr ?_⟩
  intro α b Q u
  let T (i : α) := {w : ℕ → Ω | Q i (w 0) (w 1)}
  have good (i) : AE M (T i) := by
    have q : prodMem M 2 {v | Q i (v 0) (v 1)} := u i
    refine ⟨2,prodMem_mono M (fun v e w r => ?_) q⟩
    change Q i (w 0) (w 1)
    rw [show w 0 = v 0 from r 0,show w 1 = v 1 from r 1]
    exact e
  obtain ⟨f,m⟩ := h _ b T good
  refine ⟨f,fun i => Filter.mem_of_superset (uncons (m i)) ?_⟩
  intro a ha
  change AE M _ at ha
  obtain ⟨z,t⟩ := ha.nonempty
  exact t

/-- Almost every one-coordinate return preserves the whole signed
diagram of each finite test. The inverse property holds everywhere. -/
theorem coordinate_returns (M : NormalMeasure Ω) :
    ∃ G : Ω → IterUlt M → IterUlt M, (∀ a, Function.LeftInverse (G a) (up M)) ∧
      ∀ B : Finset (IterUlt M), {a | DiagramOn (B : Set (IterUlt M)) (G a)} ∈ M.U := by
  classical
  let G (a : Ω) (p : IterUlt M) := if h : p ∈ Set.range (up M) then h.choose else slice p a
  have inv (a : Ω) : Function.LeftInverse (G a) (up M) := by
    intro p
    have h : up M p ∈ Set.range (up M) := ⟨p,rfl⟩
    exact (dif_pos h).trans (up_strict.injective h.choose_spec)
  have eq (p : IterUlt M) : {a | slice p a = G a p} ∈ M.U := by
    by_cases h : p ∈ Set.range (up M)
    · obtain ⟨z,rfl⟩ := h
      exact Filter.mem_of_superset (slice_up z) fun a ha => Eq.trans ha (inv a z).symm
    refine Filter.mem_of_superset Filter.univ_mem fun a _ => ?_
    change slice p a = G a p
    simp only [G,dif_neg h]
  have d : DiagramOn (Set.univ : Set (IterUlt M)) id :=
    ⟨fun _ _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  exact ⟨G,inv,fun B => (slice_iff G eq).mp d B (Set.subset_univ _)⟩

theorem selector_retraction (b : #F < selectorSize M) :
    ∃ g : I → I, Function.LeftInverse g k ∧ DiagramOn F g := by
  classical
  rcases le_or_gt (#F) (#Ω) with l|l
  · exact signed_retraction l
  haveI := infinite_base M
  haveI : Infinite F := infinite_iff.mpr ((aleph0_le_mk Ω).trans l.le)
  obtain ⟨G,v,u⟩ := coordinate_returns M
  let T (B : Finset F) (a : Ω) := B.image (fun p => slice p.val a)
  let Q (B : Finset F) (a y : Ω) := DiagramOn (T B a : Set I) (G y)
  have d : #(Finset F) < selectorSize M := (mk_finset_of_infinite _).trans_lt b
  obtain ⟨f,_,h⟩ := selector_binary d Q (fun B =>
    Filter.mem_of_superset Filter.univ_mem fun a _ => u (T B a))
  choose g w using fun p : I => assemble fun a => G (f a) (slice p a)
  refine ⟨g,?_,(slice_iff (fun a p => G (f a) (slice p a)) w).mpr ?_⟩
  · intro z
    apply slice_eq_iff.mpr
    refine Filter.mem_of_superset (M.U.inter_mem (w (k z)) (slice_k z)) ?_
    rintro a ⟨t,e⟩
    exact (Eq.trans t (congrArg (G (f a)) e)).trans (v _ (slice z a))
  intro B m
  let A := B.attach.image (fun p => (⟨p.val,m p.property⟩ : F))
  refine Filter.mem_of_superset (M.U.inter_mem (slice_finite B) (h A)) ?_
  rintro a ⟨q,r⟩
  refine DiagramOn.comp q (show DiagramOn (T A a : Set I) (G (f a)) from r) ?_
  intro p hp
  have i : (⟨p,m hp⟩ : F) ∈ A := Finset.mem_image.mpr
    ⟨⟨p,hp⟩,Finset.mem_attach _ _,rfl⟩
  exact Finset.mem_image.mpr ⟨_,i,rfl⟩

theorem selector_le_threshold (M : NormalMeasure Ω) :
    selectorSize M ≤ threshold M := by
  by_contra! l
  obtain ⟨F,b,n⟩ := (signed_exact M).1
  obtain ⟨g,t,u⟩ := selector_retraction (b.trans_lt l)
  obtain ⟨r,e,d⟩ := application_of_retraction t u
  exact n ⟨r,d,e⟩

theorem threshold_of_selectors (M : NormalMeasure Ω)
    (h : ∀ A : Set (Set Ω), #A < Order.cof (Set.Iio (seed (M:=M) 1)) →
      (∀ T ∈ A, T ∈ M.U) → ∃ f, Selects M A f) :
    threshold M = Order.cof (Set.Iio (seed (M:=M) 1)) := by
  refine le_antisymm (threshold_bounds M).2 (le_of_not_gt fun l => ?_)
  obtain ⟨A,e,u,n⟩ := (selector_exact M).1
  exact n (h A (e.trans_lt ((selector_le_threshold M).trans_lt l)) u)

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.selector_insert_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.coordinate_returns
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.selector_retraction
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.selector_le_threshold
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.threshold_of_selectors
