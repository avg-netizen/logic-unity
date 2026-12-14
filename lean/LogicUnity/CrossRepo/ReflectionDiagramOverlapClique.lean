import LogicUnity.CrossRepo.ReflectionDiagramSuitableCore
import LogicUnity.CrossRepo.ReflectionTernaryOverlap

/-! The full canonical diagram itself has a step-one triangle ladder
from a single genuine suitable overlap. No conversion to a different
ternary predicate is needed. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

open Clipping RecursiveTriples.TernaryOverlap

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

private def setLowTarget {e u c : Ω} (f : Map Fact e u false) (h : u = c) :
    Map Fact e c false := h ▸ f

@[simp] private theorem setLowTarget_apply {e u c : Ω} (f : Map Fact e u false) (h : u = c)
    (x : Point e) : ((setLowTarget f h).fn x).val = (f.fn x).val := by
  cases h
  rfl

theorem first_stepOne_of_overlap {a e c : Ω} (ae : a < e) (ec : e < c)
    (f : Map Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a,ae.le⟩).val = e) (cap : (f.fn ⟨e,le_rfl⟩).val = c) :
    Fact [a,e,c] 1 := by
  let top : Point e := ⟨e,le_rfl⟩
  let g : Map Fact e c false := setLowTarget (restrictView f top false) cap
  have geq (x : Point e) : (g.fn x).val = (f.fn x).val := by
    rw [show g = setLowTarget (restrictView f top false) cap from rfl,
      setLowTarget_apply,restrictView_apply]
    rfl
  apply (fact_iff_candidate (show ([a,e,c] : List Ω).getLast? = some c from rfl)).2
  change candidate Fact c [a,e,c] 1 false
  refine ⟨⟨by simp [ae,ec,ae.trans ec],by decide,by simp⟩,by simp,a,e,rfl,rfl,ec,g,
    ⟨fun x hx => (geq x).trans (fixed x hx),?_,(geq top).trans cap⟩⟩
  intro i x y hx hy
  have ind := (List.getElem?_eq_some_iff.mp hy).1
  have il : i < 2 := by simp only [List.length_cons,List.length_nil] at ind; omega
  interval_cases i
  · have eqx : x = ⟨a,ae.le⟩ := Subtype.ext (Option.some.inj hx.symm)
    have eqy : e = y := Option.some.inj hy
    change (g.fn x).val = y
    rw [geq,eqx,hit,eqy]
  · have eqx : x = top := Subtype.ext (Option.some.inj hx.symm)
    have eqy : c = y := Option.some.inj hy
    change (g.fn x).val = y
    rw [geq,eqx,cap,eqy]

/-- The exact high overlap already gives all step-one triples on a
common infinite chart, in this same canonical full diagram. -/
theorem stepOne_clique_of_overlap {a e c q : Ω} (qa : q < a) (ae : a < e) (ec : e < c)
    (f : Map Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a,ae.le⟩).val = e) (cap : (f.fn ⟨e,le_rfl⟩).val = c) :
    ∃ X : ℕ → Ω, StrictMono X ∧ (∀ i, X i < a) ∧
      ∀ i j k, i < j → j < k → Fact [X i,X j,X k] 1 := by
  have shape (xs : List Ω) (l : ℕ) (h : Fact xs l) : xs.Pairwise (· < ·) ∧ l < xs.length :=
    ⟨(fact_shape h).1.1,(fact_shape h).1.2.2⟩
  obtain ⟨X,inc,below,_,tri⟩ := BaseLadder.ladder_of_extension system
    (extension_of_stepOne_overlap system ae ec shape
      (first_stepOne_of_overlap ae ec f fixed hit cap) f fixed hit cap)
    (fun _ => q) (fun _ => qa)
  exact ⟨X,inc,fun i => (below i).2.1,tri⟩

/-- A genuine suitable overlap suffices for every Clean forest
in the same canonical diagram, without constructing a separate
triple reflector on another carrier. -/
theorem all_clean_forests_of_overlap {a e c q : Ω} (qa : q < a) (ae : a < e) (ec : e < c)
    (f : Map Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a,ae.le⟩).val = e) (cap : (f.fn ⟨e,le_rfl⟩).val = c)
    (F : LogicUnity.TrackA.F) :
    ∃ X, CleanRows.Cert (⟨Fact,reflect_fact⟩ : CleanRows.Sys Ω) (LogicUnity.TrackA.Raw.pat F) X := by
  obtain ⟨X,inc,_,tri⟩ := stepOne_clique_of_overlap qa ae ec f fixed hit cap
  exact ⟨X,ForestOrbit.cert_of_triangles ⟨Fact,reflect_fact⟩ F X
    (fun i j lt _ => inc lt) (fun i j k ij jk _ => tri i j k ij jk)⟩

/-- On ordinals there is a lower test point automatically. Therefore
one actual suitable fact (regardless of its width) already gives all
the Clean forests in the same canonical diagram. -/
theorem all_clean_forests_of_suitable {xs : List Ordinal.{0}} {l : ℕ}
    (fact : Fact xs l) (sz : xs.length = 2*l+1) (l2 : 2 ≤ l)
    (F : LogicUnity.TrackA.F) :
    ∃ X, CleanRows.Cert (⟨Fact,reflect_fact⟩ : CleanRows.Sys Ordinal.{0})
      (LogicUnity.TrackA.Raw.pat F) X := by
  obtain ⟨c,last⟩ : ∃ c, xs.getLast? = some c := by
    cases eq : xs.getLast? with
    | some c => exact ⟨c,rfl⟩
    | none => simp [List.getLast?_eq_none_iff.mp eq] at sz
  obtain ⟨⟨sorted,pos,fit⟩,_,a,e,first,cut,ec,f,pins⟩ :=
    (fact_iff_candidate last).1 fact
  have il : xs.length-1-l = l := by omega
  rw [il] at cut
  have af : xs[0]? = some a := by rwa [← List.head?_eq_getElem?]
  have i0 : 0 < xs.length := (List.getElem?_eq_some_iff.mp af).1
  have a0 : xs[0] = a := (List.getElem?_eq_some_iff.mp af).2
  have el : xs[l] = e := (List.getElem?_eq_some_iff.mp cut).2
  have ae : a < e := by
    rw [← a0,← el]
    exact List.pairwise_iff_getElem.mp sorted 0 l i0 fit pos
  have high : (l != 1) = true := bne_iff_ne.mpr (by omega)
  revert f pins
  rw [high]
  intro f pins
  have hit := pins.row 0 ⟨a,ae.le⟩ e af (by simpa using cut)
  have qa := positive_first_move f ae.le (hit.symm ▸ ae)
  exact all_clean_forests_of_overlap qa ae ec f pins.fixed hit pins.cap F

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.first_stepOne_of_overlap
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.stepOne_clique_of_overlap

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.all_clean_forests_of_overlap
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.all_clean_forests_of_suitable
