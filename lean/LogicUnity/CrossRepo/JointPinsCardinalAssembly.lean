import LogicUnity.CrossRepo.JointPinsCardinalSigns

/-!
# Assembling signed maps

The finite diagram of an assembled map can be tested one coordinate
at a time. In particular, one may use a different local retraction
at every first coordinate, provided each input belongs to the prescribed
domain for almost all first coordinates.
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

variable {F : Set (IterUlt M)} {f g : IterUlt M → IterUlt M}

theorem cancel_diagram (w : DiagramOn F (g ∘ f)) (t : DiagramOn (f '' F) g) :
    DiagramOn F f := by
  constructor
  · intro φ x h
    exact (w.formulas φ x h).trans
      (t.formulas φ (f ∘ x) (fun i l => Set.mem_image_of_mem _ (h i l))).symm
  intro n x y h
  exact (w.rows n x y h).trans (t.rows n (f ∘ x) (f ∘ y)
    (fun i l => ⟨Set.mem_image_of_mem _ (h i l).1,Set.mem_image_of_mem _ (h i l).2⟩)).symm

theorem slice_iff (G : Ω → I → I) (H : ∀ p, {a | slice (f p) a = G a p} ∈ M.U) :
    DiagramOn F f ↔ ∀ B : Finset I, (B : Set I) ⊆ F →
      {a | DiagramOn (B : Set I) (G a)} ∈ M.U := by
  classical
  have t (B : Finset I) : {a | DiagramOn (f '' (B : Set I)) (fun p => slice p a) ∧
      ∀ p ∈ B, slice (f p) a = G a p} ∈ M.U := by
    have d := all_countable (M:=M) (fun p : B => {a | slice (f p) a = G a p})
      (fun p => H _)
    refine Filter.mem_of_superset (M.U.inter_mem (slice_finite (B.image f)) d) ?_
    rintro a ⟨u,v⟩
    simp only [Set.mem_setOf_eq,Finset.coe_image] at u
    exact ⟨u,fun p h => v ⟨p,h⟩⟩
  constructor
  · intro w B b
    refine Filter.mem_of_superset (t B) ?_
    rintro a ⟨u,v⟩
    exact diagram_congr ((w.restrict b).comp u (Set.mapsTo_image _ _)) v
  intro w
  apply from_finite
  intro B b
  obtain ⟨a,⟨u,v⟩,q⟩ := M.U.nonempty_of_mem (M.U.inter_mem (t B) (w B b))
  exact cancel_diagram (g:=fun p => slice p a) (diagram_congr q (fun p h => (v p h).symm)) u

theorem glue (A : Ω → Set I) (G : Ω → I → I)
    (d : ∀ a, DiagramOn (A a) (G a)) (e : ∀ a, Function.LeftInverse (G a) j)
    (cover : ∀ p ∈ F, {a | slice p a ∈ A a} ∈ M.U) :
    ∃ g : I → I, Function.LeftInverse g k ∧ DiagramOn F g := by
  classical
  choose g h using fun p : I => assemble fun a => G a (slice p a)
  refine ⟨g,?_,(slice_iff (fun a p => G a (slice p a)) h).mpr ?_⟩
  · intro z
    apply slice_eq_iff.mpr
    refine Filter.mem_of_superset (M.U.inter_mem (h (k z)) (slice_k z)) ?_
    rintro a ⟨w,l⟩
    exact (Eq.trans w (congrArg (G a) l)).trans (e a (slice z a))
  intro B b
  have u := all_countable (M:=M) (fun p : B => {a | slice p a ∈ A a})
    (fun p => cover _ (b p.property))
  refine Filter.mem_of_superset (M.U.inter_mem (slice_finite B) u) ?_
  rintro a ⟨w,l⟩
  exact DiagramOn.comp w (d a) (fun p hp => l ⟨p,hp⟩)

/-- A retraction of the first shift on a bounded family of inputs. -/
theorem first_retraction (Y : Ω → I) (c : Ω) :
    ∃ g, Function.LeftInverse g j ∧ DiagramOn (Y '' Set.Iio c) g := by
  classical
  let ret (a : Ω) (p : I) := if e : p ∈ Set.range j then e.choose else slice p a
  have inv (a : Ω) : Function.LeftInverse (ret a) j := by
    intro p
    have h : j p ∈ Set.range j := ⟨p,rfl⟩
    exact (dif_pos h).trans (up_strict.injective h.choose_spec)
  have eq (p : I) : {a | slice p a = ret a p} ∈ M.U := by
    by_cases h : p ∈ Set.range j
    · obtain ⟨z,rfl⟩ := h
      exact Filter.mem_of_superset (slice_up z) fun a ha => Eq.trans ha (inv a z).symm
    refine Filter.mem_of_superset Filter.univ_mem fun a _ => ?_
    change slice p a = ret a p
    simp only [ret,dif_neg h]
  obtain ⟨a,⟨w,t⟩,l⟩ := M.above (M.U.inter_mem (slice_diagonal Y)
    (M.diag (fun i => {a | slice (Y i) a = ret a (Y i)}) (fun i => eq _))) c
  have u := DiagramOn.restrict w (Set.image_mono (Set.Iio_subset_Iio l.le))
  refine ⟨ret a,inv a,diagram_congr u ?_⟩
  rintro _ ⟨i,m,rfl⟩
  exact t i (lt_trans m l)

def Section (Y : Ω → Ω → I) (c : Ω → Ω) : Set I :=
  {p | {a | slice p a ∈ (Y a '' Set.Iio (c a))} ∈ M.U}

theorem section_retraction (Y : Ω → Ω → I) (c : Ω → Ω) :
    ∃ g : I → I, Function.LeftInverse g k ∧ DiagramOn (Section Y c) g := by
  choose G inv d using fun a => first_retraction (Y a) (c a)
  exact glue (fun a => Y a '' Set.Iio (c a)) G d inv (fun _ h => h)

theorem application_of_retraction (inv : Function.LeftInverse g k) (d : DiagramOn F g) :
    ∃ r : I → I, (∀ z, r (k z) = k (j z)) ∧ DiagramOn F r := by
  have a : DiagramOn Set.univ j := DiagramOn.reindex succ_strict
  have b : DiagramOn Set.univ k := DiagramOn.reindex skipSecond_strict
  refine ⟨k ∘ j ∘ g,fun z => ?_,(d.comp a (fun _ _ => trivial)).comp b (fun _ _ => trivial)⟩
  simp only [Function.comp_apply,inv z]

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.slice_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.glue
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.first_retraction
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.section_retraction
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.application_of_retraction
