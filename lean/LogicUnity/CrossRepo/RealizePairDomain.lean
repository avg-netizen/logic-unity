import LogicUnity.CrossRepo.RealizePairRepresentation

/-!
# The exact old domain of a restricted application

On either representation the third map returns to the old iterate
precisely on range(kMap). The test examines the least finite support
of the actual point, including nonseed points of arbitrary arity.
-/

namespace LogicUnity.CrossRepo.RealizePair
open SubtleOmega FactLogic ImageMover CompletionLos
open TriplesMeasureSeeds
open JointPins (up succ_strict)
open AlgebraBetweenSeedObstruction

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]
  {p j k r : ℕ → ℕ}

local notation "s" => seed (M:=U)

open MixedIter (support uniform prefixIso prefix_shift lift_support lift_range)

noncomputable def slots (x : IterUlt U) := support (uniform U ℕ) (prefixIso U x)

omit [WellFoundedLT Ω] in
theorem slots_shift (m : StrictMono p) (x : IterUlt U) :
    slots (shift U p m x) = (slots x).image p := by
  unfold slots
  rw [prefix_shift,lift_support]
  rfl

omit [WellFoundedLT Ω] in
theorem range_iff (m : StrictMono p) (x : IterUlt U) :
    x ∈ Set.range (shift U p m) ↔ ∀ i ∈ slots x, i ∈ Set.range p := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [slots_shift]
    intro i hi
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp hi
    exact ⟨k,e⟩
  intro h
  obtain ⟨q,hq⟩ := (lift_range U (OrderEmbedding.ofStrictMono p m) (prefixIso U x)).mpr h
  refine ⟨(prefixIso U).symm q,(prefixIso U).injective ?_⟩
  rw [prefix_shift,OrderIso.apply_symm_apply,hq]

omit [WellFoundedLT Ω] in
theorem range_k (x : IterUlt U) : x ∈ Set.range (kMap U) ↔ 1 ∉ slots x := by
  rw [kMap,range_iff]
  constructor
  · intro a h
    obtain ⟨i,e⟩ := a _ h
    unfold kShift at e
    split at e <;> omega
  · intro a i hi
    rcases i with _|_|i
    · exact ⟨0,rfl⟩
    · exact (a hi).elim
    · exact ⟨i+1,rfl⟩

namespace Representation
variable (D : Representation U Y)

theorem old_domain (m : StrictMono p) (a : StrictMono j) (x : IterUlt U) :
    D.push j a (D.includeOld m x) ∈ Set.range (D.includeOld m) ↔
    ∀ i ∈ slots x, j (p i) ∈ Set.range p := by
  rw [includeOld,Function.comp_apply,D.commute,←shift_comp]
  have e (z : IterUlt U) : D.into z ∈ Set.range (D.into ∘ shift U p m) ↔
      z ∈ Set.range (shift U p m) :=
    ⟨by rintro ⟨b,g⟩;exact ⟨b,D.incl.mono.injective g⟩,
      by rintro ⟨b,rfl⟩;exact ⟨b,rfl⟩⟩
  rw [e, range_iff, slots_shift]
  exact ⟨fun h i hi => h _ (Finset.mem_image_of_mem _ hi),
    fun h i hi => by obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi;exact h b hb⟩

theorem maximal (h : Plan p j k r) (x : IterUlt U) :
    D.push r h.strictR (D.includeOld h.mono x) ∈ Set.range (D.includeOld h.mono) ↔
      x ∈ Set.range (kMap U) := by
  constructor
  · intro a
    exact (range_k x).mpr (fun b => h.outside ((D.old_domain _ _ _).mp a 1 b))
  · rintro ⟨y,rfl⟩
    exact ⟨_,((D.realize h).old_square y).symm⟩

theorem graph (h : Plan p j k r) (x y : IterUlt U) :
    D.push r h.strictR (D.includeOld h.mono x) = D.includeOld h.mono y ↔
    ∃ b, x = kMap U b ∧ y = kMap U (up U b) := by
  constructor
  · intro a
    obtain ⟨b,rfl⟩ := (D.maximal h x).mp ⟨y,a.symm⟩
    exact ⟨b,rfl,(D.realize h).incl.mono.injective (a.symm.trans ((D.realize h).old_square b))⟩
  · rintro ⟨b,rfl,rfl⟩
    exact (D.realize h).old_square b

end Representation

end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.slots_shift
#print axioms LogicUnity.CrossRepo.RealizePair.range_iff
#print axioms LogicUnity.CrossRepo.RealizePair.range_k
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.old_domain
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.maximal
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.graph
