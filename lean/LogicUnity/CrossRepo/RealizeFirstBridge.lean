import LogicUnity.CrossRepo.RealizeFirstElementary

/-!
# Comparing the omega seed iterate with the internal action

The comparison is elementary, cofinal and proper. It commutes with
every increasing shift, including those moving slot zero. Its range is
given by the least support in the unrolled fixed point.
-/

namespace LogicUnity.CrossRepo.RealizeFirstAction
open MixedIter SubtleOmega FactLogic Filter ImageMover
open RnDilatorIteratedCollapse
variable {Ω : Type} [LinearOrder Ω] (U : NormalMeasure Ω)

local notation "X" => First U
local notation "D" => uniform U (First U)
local notation "e" => firstRoll U
open TriplesMeasureSeeds (IterUlt shift)

variable [WellFoundedLT Ω]

noncomputable def axis : ℕ ↪o X := OrderEmbedding.ofStrictMono _ (mark_mono U)

noncomputable def bridge : IterUlt U ↪o X :=
  ((prefixIso U).toOrderEmbedding.trans (liftIndex U (axis U))).trans (e).symm.toOrderEmbedding

theorem roll_bridge (x : IterUlt U) :
    e (bridge U x) = liftIndex U (axis U) (prefixIso U x) := (e).apply_symm_apply _

theorem bridge_el : Elementary (bridge U) :=
  (elementary_unroll U).comp
    ((emb_el (uniform U ℕ) D (axis U).strictMono (fun _ => rfl)).comp (prefix_elementary U))

theorem bridge_seed (i : ℕ) :
    bridge U (TriplesMeasureSeeds.seed i) = mark U (i+1) := by
  apply (e).injective
  rw [roll_bridge,prefix_seed,lift_seed,mark_next,next,OrderIso.apply_symm_apply]
  rfl

theorem cofinal (x : X) : ∃ z, x < bridge U z := by
  obtain ⟨i,h⟩ := covers U x
  exact ⟨TriplesMeasureSeeds.seed i,by rw [bridge_seed];exact h.trans (mark_mono U (Nat.lt_succ_self _))⟩

theorem bridge_shift (f : Shift) (x : IterUlt U) :
    act U f (bridge U x) = bridge U (shift U f f.strictMono x) := by
  have h : (axis U).trans (extend U f) = (OrderEmbedding.ofStrictMono _ f.strictMono).trans (axis U) :=
    DFunLike.ext _ _ (extend_mark U f)
  apply (e).injective
  rw [act,roll_lift,roll_bridge,roll_bridge,prefix_shift,←lift_comp,←lift_comp,h]

theorem bridge_range (x : X) :
    x ∈ Set.range (bridge U) ↔ ∀ y ∈ deps U x, y ∈ Set.range (mark U) := by
  change x ∈ Set.range (bridge U) ↔ ∀ y ∈ support D (e x), y ∈ Set.range (axis U)
  rw [←lift_range]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,(roll_bridge U p).symm⟩
  · rintro ⟨p,h⟩
    refine ⟨(prefixIso U).symm p,(e).injective ?_⟩
    rw [roll_bridge,OrderIso.apply_symm_apply,h]

theorem next_in_range (x : X) :
    next U x ∈ Set.range (bridge U) ↔ x ∈ Set.range (mark U) := by
  rw [bridge_range,deps_next]
  simp

theorem unmarked : ∃ x : X, x ∉ Set.range (mark U) := by
  by_contra! h
  have s : Function.Surjective (mark U) := fun x => h x
  exact fixed_no_numbers U (firstRoll U) _ (Function.injective_surjInv s)

theorem proper : ¬Function.Surjective (bridge U) := by
  obtain ⟨x,t⟩ := unmarked U
  exact fun h => t ((next_in_range U x).mp (h _))

theorem not_initial : ∃ y z, y < bridge U z ∧ y ∉ Set.range (bridge U) := by
  obtain ⟨x,t⟩ := unmarked U
  obtain ⟨z,h⟩ := cofinal U (next U x)
  exact ⟨_,z,h,mt (next_in_range U x).mp t⟩

theorem finite_comparison (p : IterUlt U) (F : Finset X) (h : ∀ y ∈ F, y < bridge U p) :
    ∃ r, Elementary.Copy (bridge U) F r ∧ ∀ y ∈ F, r y < p :=
  (bridge_el U).back_below p F h

end LogicUnity.CrossRepo.RealizeFirstAction

#print axioms LogicUnity.CrossRepo.RealizeFirstAction.bridge_el
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.bridge_seed
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.cofinal
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.bridge_shift
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.bridge_range
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.proper
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.not_initial
#print axioms LogicUnity.CrossRepo.RealizeFirstAction.finite_comparison
