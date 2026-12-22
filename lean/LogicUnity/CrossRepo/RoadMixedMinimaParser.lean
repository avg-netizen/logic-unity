import LogicUnity.CrossRepo.RoadMixedMinimaStem
import LogicUnity.CrossRepo.PointerCoverParseTape
import LogicUnity.CrossRepo.BOPathArityDerivative
import LogicUnity.CrossRepo.BOPathProductSquare

/-!
# Least charts of recognized Mixed tapes: the first five addresses

Every legal Mixed position over a supported base compiles to the stem
followed by linked rows. The results on such tapes therefore apply
to every tape accepted by the parser, at every supported base, and
in particular at the epsilon base and to the eight-row gain limit.
-/

namespace LogicUnity.CrossRepo.RoadMixedMinima

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RealizeTapeRecognition RealizeTapePointwise
open AppDyadicCritical (Leveled)
open BOPath.Above.Product PointerCover.Stack

variable {T : ℕ → Pat} {F : K → K} {p : Mixed} {P : Pat} {xs ys : List ℕ} {z t : ℕ}

/-- The shape used by the stem results. -/
theorem mixed_shape (g : Jumps T F) (v : p.legal) :
    Valid (stem ++ p.rows T) ∧ Linked (p.rows T) :=
  ⟨(Mixed.literal g p v).1,(Mixed.exact g p v).block.linked⟩

theorem mixed_prefix (g : Jumps T F) (v : p.legal) (l : xs.length = 5) :
    Project (p.tape T) xs ↔ Admitted stem xs :=
  prefix_iff (mixed_shape g v).1 (mixed_shape g v).2 l

variable (H : Leveled)

include H in
theorem mixed_least (g : Jumps T F) (v : p.legal) (l : Least (p.tape T) ys) :
    ∃ t, ys.take 5 = [0,1,2,4,t] ∧ Triple 2 4 t ∧ 256 ≤ t ∧ t < cap H stem ∧
      (∀ zs, Admitted stem zs → t ≤ RealizeTapeRecognition.read zs 4) ∧
      ∀ z s, 4 ≤ z → Triple 2 z s → t ≤ s := by
  obtain ⟨t,e,h,a,b,m⟩ := linked_least H (mixed_shape g v).1 (mixed_shape g v).2 l
  exact ⟨t,e,h,a,b,m,fun z s hz k => m _ (stem_base_iff.mpr ⟨hz,k⟩)⟩

include H in
/-- A recognized tape with a least chart forces a least chart of the stem. -/
theorem mixed_to_stem (g : Jumps T F) (v : p.legal) (l : Least (p.tape T) ys) :
    Least stem (ys.take 5) :=
  least_prefix H (mixed_shape g v).1 (mixed_shape g v).2 l

/-- The generator orbit is not the least chart of any legal Mixed tape. -/
theorem mixed_not_orbit (g : Jumps T F) (v : p.legal) :
    ¬ Least (p.tape T) (initialChart H (p.tape T)) :=
  linked_not_orbit H (mixed_shape g v).1 (mixed_shape g v).2

include H in
/-- The same for the output of the parser. -/
theorem parsed_least (g : Jumps T F) (h : Mixed.Parse.decode (T 5) P = some p)
    (l : Least P ys) :
    ∃ t, ys.take 5 = [0,1,2,4,t] ∧ Triple 2 4 t ∧ 256 ≤ t ∧ t < cap H stem ∧
      (∀ zs, Admitted stem zs → t ≤ RealizeTapeRecognition.read zs 4) ∧
      ∀ z s, 4 ≤ z → Triple 2 z s → t ≤ s := by
  obtain ⟨v,rfl⟩ := Mixed.Parse.decoded g.toSegment h
  exact mixed_least H g v l

theorem parsed_not_orbit (g : Jumps T F) (h : Mixed.Parse.decode (T 5) P = some p) :
    ¬ Least P (initialChart H P) := by
  obtain ⟨v,rfl⟩ := Mixed.Parse.decoded g.toSegment h
  exact mixed_not_orbit H g v

include H in
/-- At the epsilon base. -/
theorem epsilon_parsed_least (h : Mixed.Parse.decode (epsStep 5) P = some p)
    (l : Least P ys) :
    ∃ t, ys.take 5 = [0,1,2,4,t] ∧ Triple 2 4 t ∧ 256 ≤ t ∧ t < cap H stem ∧
      (∀ zs, Admitted stem zs → t ≤ RealizeTapeRecognition.read zs 4) ∧
      ∀ z s, 4 ≤ z → Triple 2 z s → t ≤ s :=
  parsed_least H epsilon_jump h l

theorem gain_limit_shape : BOGainLimit.gainLimit = stem ++ factorRows := by decide

include H in
/-- The smallest recognized tape. -/
theorem gain_limit_least (l : Least BOGainLimit.gainLimit ys) :
    ∃ t, ys.take 5 = [0,1,2,4,t] ∧ Triple 2 4 t ∧ 256 ≤ t ∧ t < cap H stem ∧
      (∀ zs, Admitted stem zs → t ≤ RealizeTapeRecognition.read zs 4) ∧
      ∀ z s, 4 ≤ z → Triple 2 z s → t ≤ s := by
  rw [gain_limit_shape] at l
  obtain ⟨t,e,h,a,b,m⟩ := linked_least H factor_block.root.valid gain_linked l
  exact ⟨t,e,h,a,b,m,fun z s hz k => m _ (stem_base_iff.mpr ⟨hz,k⟩)⟩

theorem gain_limit_not_orbit :
    ¬ Least BOGainLimit.gainLimit (initialChart H BOGainLimit.gainLimit) := by
  rw [gain_limit_shape]
  exact linked_not_orbit H factor_block.root.valid gain_linked

end LogicUnity.CrossRepo.RoadMixedMinima

#print axioms LogicUnity.CrossRepo.RoadMixedMinima.mixed_prefix
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.mixed_least
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.mixed_to_stem
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.mixed_not_orbit
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.parsed_least
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.parsed_not_orbit
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.epsilon_parsed_least
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.gain_limit_least
#print axioms LogicUnity.CrossRepo.RoadMixedMinima.gain_limit_not_orbit
