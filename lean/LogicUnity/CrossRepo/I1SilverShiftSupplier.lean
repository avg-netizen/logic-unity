import LogicUnity.CrossRepo.ReflectionDiagramOrbit
import LogicUnity.CrossRepo.ReflectionDiagramVirtualHullExists
import LogicUnity.CrossRepo.QiEvaluatorTotality

namespace LogicUnity.CrossRepo.I1SilverShiftSupplier

open ReflectionCertificates
open DiagramRecursion (Data Point Map TwoStrideOrbit)
open LogicUnity.TrackA.Raw RawBLPWellFormed RawMacroLeaves
open DiagramGame DiagramElementaryGame

def rail (Z : ℕ → X) (L : ℕ) : List X := (List.range (2*L+5)).map Z

@[simp] theorem rail_length (Z : ℕ → X) (L : ℕ) : (rail Z L).length = 2*L+5 := by simp [rail]

theorem rail_get {Z : ℕ → X} {L i : ℕ} (h : i < 2*L+5) :
    (rail Z L)[i]? = some (Z i) := by
  have h' : i < (rail Z L).length := by simpa using h
  refine List.getElem?_eq_some_iff.mpr ⟨h',?_⟩
  simp [rail]

theorem rail_last (Z : ℕ → X) (L : ℕ) : (rail Z L).getLast? = some (Z (2*L+4)) := by
  rw [List.getLast?_eq_getElem?]
  simpa using rail_get (Z := Z) (L := L) (i := 2*L+4) (by omega)

variable {X : Type*} [LinearOrder X] [WellFoundedLT X]

theorem virtual_rail {Z : ℕ → X} {L : ℕ} (inc : StrictMono Z)
    (f : Map DiagramVirtual.Fact (Z (2*L+2)) (Z (2*L+4)) true)
    (fixed : ∀ x : Point (Z (2*L+2)), x.val < Z 0 → (Map.fn f x).val = x.val)
    (moves : ∀ i, ∀ hi : i ≤ 2*L+2, (Map.fn f ⟨Z i,inc.monotone hi⟩).val = Z (i+2)) :
    DiagramVirtual.Fact (rail Z L) 2 := by
  apply (DiagramVirtual.virtual_fact_iff_candidate (rail_last Z L)).2
  change DiagramVirtual.Candidate DiagramVirtual.Fact _ _ 2 true
  have sorted : (rail Z L).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj ij
    simpa [rail] using inc ij
  refine ⟨⟨sorted,by decide,by simp⟩,by simp,Z 0,Z (2*L+2),?_,?_,inc (by omega),?_⟩
  · rw [List.head?_eq_getElem?]
    exact rail_get (by omega)
  · rw [rail_length,show 2*L+5-1-2 = 2*L+2 by omega]
    exact rail_get (by omega)
  · unfold DiagramVirtual.Test DiagramVirtual.request
    letI := DiagramLanguage.structureOf (DiagramRecursion.view DiagramVirtual.Fact (Z (2*L+2)) true)
    letI := DiagramLanguage.structureOf (DiagramRecursion.view DiagramVirtual.Fact (Z (2*L+4)) true)
    refine (not_losing_iff_supported ..).2 ⟨_,support_of_map f ?_,by simp⟩
    intro x
    refine ⟨fixed x,?_,?_⟩
    · intro i y hx hy
      have bd : i+2 < 2*L+5 := by simpa using (List.getElem?_eq_some_iff.mp hy).1
      have eqx : x.val = Z i := Option.some.inj (hx.symm.trans (rail_get (by omega)))
      have eqy : Z (i+2) = y := Option.some.inj ((rail_get bd).symm.trans hy)
      have seq : x = ⟨Z i,inc.monotone (show i≤2*L+2 by omega)⟩ := Subtype.ext eqx
      change (Map.fn f x).val = y
      rw [seq,moves i (by omega)]
      exact eqy
    · intro hx
      change (Map.fn f x).val = Z (2*L+4)
      have eqx : x = ⟨Z (2*L+2),inc.monotone (show 2*L+2≤2*L+2 by omega)⟩ := Subtype.ext hx
      rw [eqx,moves _ (by omega)]

theorem ranked_of_native_rail {P : Pat} (v : Valid P)
    {Z : ℕ → X} (inc : StrictMono Z) (row : DiagramRecursion.Fact (rail Z P.length) 2) : Ranked P := by
  obtain ⟨_,_,a,e,first,cut,_,f,pins⟩ :=
    (DiagramRecursion.fact_iff_candidate (rail_last Z P.length)).mp row
  have az : a = Z 0 := Option.some.inj (first.symm.trans
    (by rw [List.head?_eq_getElem?]; exact rail_get (by omega)))
  rw [rail_length,show 2*P.length+5-1-2 = 2*P.length+2 by omega] at cut
  have ez : e = Z (2*P.length+2) := Option.some.inj (cut.symm.trans (rail_get (by omega)))
  subst a
  subst e
  let O : TwoStrideOrbit Z P.length :=
    { e := Z (2*P.length+2), c := Z (2*P.length+4), map := f,
      ordered := fun _ _ h _ => inc h,
      bounded := fun i hi => inc (by omega),
      fixed := pins.fixed,
      moves := fun i bi h => pins.row i ⟨Z i,h⟩ (Z (i+2)) (rail_get (by omega)) (rail_get (by omega)) }
  exact O.ranked v rfl

theorem ranked_of_virtual_rail {P : Pat} (v : Valid P) {Z : ℕ → Ordinal.{0}}
    (inc : StrictMono Z) (row : DiagramVirtual.Fact (rail Z P.length) 2) : Ranked P := by
  obtain ⟨A,sub,ct,eq⟩ := DiagramVirtual.exists_countable_exact (Set.countable_range Z)
  letI : Countable A := ct
  let Y (i : ℕ) : A := ⟨Z i,sub ⟨i,rfl⟩⟩
  have yinc : StrictMono Y := fun _ _ h => inc h
  apply ranked_of_native_rail v yinc
  rw [← eq]
  simpa [DiagramVirtual.induced,rail,Y,List.map_map,Function.comp_def] using row

theorem ranks_and_Qi_total_of_virtual_rails
    (supply : ∀ L : ℕ, ∃ Z : ℕ → Ordinal.{0}, StrictMono Z ∧ DiagramVirtual.Fact (rail Z L) 2) :
    (∀ P : Pat, Valid P → Ranked P) ∧
      (∀ (P : Pat), Valid P → ∀ m : ℕ, 0<m →
       ∃ v b, QiEvaluator.Computes P m v ∧ ∀ fuel ≥ b, QiEvaluator.eval fuel P m = some v) := by
  have hr (P : Pat) (p : Valid P) : Ranked P := by
    obtain ⟨Z,inc,rail⟩ := supply P.length
    exact ranked_of_virtual_rail p inc rail
  exact ⟨hr,fun P p m hm => QiEvaluator.eval_total_of_general_i1 hr p hm⟩

/-- If all virtual rows lie on one orbit, the exact hull is taken once,
not independently at each length. No coherent family of maps in the
hull is asserted. -/
theorem one_countable_carrier {Z : ℕ → Ordinal.{0}} (inc : StrictMono Z)
    (rows : ∀ L, DiagramVirtual.Fact (rail Z L) 2) :
    ∃ A : Set Ordinal.{0}, A.Countable ∧ ∃ Y : ℕ → A,
      StrictMono Y ∧ (∀ i, (Y i).val = Z i) ∧ ∀ L, DiagramRecursion.Fact (rail Y L) 2 := by
  obtain ⟨A,sub,ct,eq⟩ := DiagramVirtual.exists_countable_exact (Set.countable_range Z)
  letI : Countable A := ct
  let Y (i : ℕ) : A := ⟨Z i,sub ⟨i,rfl⟩⟩
  refine ⟨A,ct,Y,fun _ _ h => inc h,fun _ => rfl,fun L => ?_⟩
  rw [← eq]
  simpa [DiagramVirtual.induced,rail,Y,List.map_map,Function.comp_def] using rows L

end LogicUnity.CrossRepo.I1SilverShiftSupplier

#print axioms LogicUnity.CrossRepo.I1SilverShiftSupplier.virtual_rail
#print axioms LogicUnity.CrossRepo.I1SilverShiftSupplier.ranked_of_native_rail
#print axioms LogicUnity.CrossRepo.I1SilverShiftSupplier.ranked_of_virtual_rail
#print axioms LogicUnity.CrossRepo.I1SilverShiftSupplier.ranks_and_Qi_total_of_virtual_rails
#print axioms LogicUnity.CrossRepo.I1SilverShiftSupplier.one_countable_carrier
