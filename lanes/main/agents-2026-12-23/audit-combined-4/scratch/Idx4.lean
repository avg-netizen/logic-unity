import LogicUnity.CrossRepo.RoadCrossRootMainPlainIdxProof
import LogicUnity.CrossRepo.RoadCrossRootMainPlainIter
import LogicUnity.CrossRepo.RoadCrossRootMainPlainJThm
import LogicUnity.CrossRepo.RoadCrossRootMainPlainJJump
import LogicUnity.CrossRepo.RoadCrossRootMainPlainJMeas
/-! Checks on the index maps: `WfOmegaOne` for well-orders of any universe; `NotAll` is not empty if κ has a normal measure on all subsets. Axioms of the main theorems. -/
namespace LogicUnity.CrossRepo.PlainMeas
open Cardinal Ordinal
set_option autoImplicit false
universe u v w w'

/-- If the iterate along ω₁ is well-founded, so are the iterates along all well-orders, of any universe (for example the class of all ordinals). -/
theorem wf_any {κ a δ : Ordinal.{u}} {V : Set ZFSet.{u}} (ha : Order.IsSuccLimit a) (e : δ = ω ^ (ω ^ a)) (h : NormalFor V κ δ) (K : (lev V δ).M) (hK : K.1 = κ.toZFSet)
    (one : ∀ (N : Str.{u+1}) (j : (lev V δ).M → N.M) (k : (ℵ₁ : Cardinal.{u}).ord.ToType → N.M), IsIterateAt K (ℵ₁ : Cardinal.{u}).ord.ToType N j k → WellFounded N.E)
    (W : Type w) [LinearOrder W] [WellFoundedLT W] (N : Str.{u+1}) (j : (lev V δ).M → N.M) (k : W → N.M) (H : IsIterateAt K W N j k) : WellFounded N.E := by
  refine wf_of_countable H fun A hA => ?_
  have := hA.to_subtype
  -- A as an order in the universe u
  let B : Type u := Shrink.{u, w} A
  let eB : A ≃ B := equivShrink.{u, w} A
  letI : LinearOrder B := LinearOrder.lift' eB.symm eB.symm.injective
  let o : A ≃o B := { toEquiv := eB, map_rel_iff' := by intro x y; change eB.symm (eB x) ≤ eB.symm (eB y) ↔ _; simp }
  haveI : WellFoundedLT B := o.symm.toOrderEmbedding.wellFoundedLT
  haveI : Countable B := eB.symm.injective.countable
  obtain ⟨M, l, p, m⟩ := iterate_of ha e h K hK B
  obtain ⟨M1, l1, p1, m1⟩ := iterate_of ha e h K hK (ℵ₁ : Cardinal.{u}).ord.ToType
  obtain ⟨σ, hσ⟩ := into_omega_one B
  exact ⟨M, l, _, m.reindex o, wf_down hσ m m1 (one M1 l1 p1 m1)⟩

/-- If V is normal on all subsets of κ, some formula is not preserved, for a level and an existing iterate, along each nonempty order. -/
theorem not_all_real {κ : Ordinal.{u}} {V : Set ZFSet.{u}} (h : NormalAll V κ) (pos : 0 < κ) : ∃ δ, κ < δ ∧ ω ^ δ = δ ∧ ∃ K : (lev V δ).M, K.1 = κ.toZFSet ∧
    ∀ (W : Type u) [LinearOrder W] [Nonempty W], ∃ (N : Str.{u+1}) (j : (lev V δ).M → N.M) (k : W → N.M), IsIterateAt K W N j k ∧ ¬ Elementary (T := N) j := by
  obtain ⟨δ, l, e, H⟩ := not_all κ pos
  have n := all_levels κ V h δ
  let K : (lev V δ).M := ⟨κ.toZFSet, (kap_mem V κ δ).mpr l⟩
  refine ⟨δ, l, e, K, rfl, fun W _ _ => ?_⟩
  obtain ⟨N, j, k, m⟩ := iterate_of (eps_form e).1 (eps_form e).2 n K rfl W
  obtain ⟨φ, h1, h2⟩ := H V n K rfl W N j k m
  exact ⟨N, j, k, m, fun q => h2 ((q 1 φ fun _ => K).mpr h1)⟩

example : JClauses.{u} := j_clauses
example : LevelsAgree.{u} := levels_agree
example : OneMeasureJ.{u} := one_measure_J
example : CondensationJ.{u} := condensation_J
example : MeasurableIff.{u} := measurable_iff
example : OmegaDiffers.{u} := omega_differs
example : IteratesExistAll.{u} := iterates_exist_all
example : IteratesUniqueAll.{v, w} := iterates_unique_all
example : IteratesAgree.{u} := iterates_agree
example : IterationsExistAll.{u} := iterations_exist_all
example : IterationsUniqueAll.{v, w} := iterations_unique_all
example : IterationsAgree.{u} := iterations_agree
example : ConstantNew.{u, w} := constant_new
example : IndexMaps.{v, w, w'} := index_maps
example : IndexSigma.{u} := index_sigma
example : IndexAll.{u} := index_all
example : NotAll.{u} := not_all
example : RationalShift.{u} := rational_shift
example : CriticalPoint.{u} := critical_point
example : WfOmegaOne.{u} := wf_omega_one
example : ExistFinite.{v} := exist_finite
end LogicUnity.CrossRepo.PlainMeas
open LogicUnity.CrossRepo.PlainMeas
#print axioms wf_any
#print axioms not_all_real
#print axioms j_clauses
#print axioms levels_agree
#print axioms one_measure_J
#print axioms condensation_J
#print axioms measurable_iff
#print axioms iterates_exist_all
#print axioms iterates_unique_all
#print axioms iterates_agree
#print axioms iterations_exist_all
#print axioms iterations_unique_all
#print axioms constant_new
#print axioms index_maps
#print axioms index_sigma
#print axioms index_all
#print axioms not_all
#print axioms rational_shift
#print axioms critical_point
#print axioms wf_omega_one
#print axioms exist_finite
#print axioms levels_differ
#print axioms omega_differs
#print axioms iterations_agree
