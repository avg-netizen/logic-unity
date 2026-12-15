import LogicUnity.CrossRepo.ReflectionPoweredCuts

/-! A local translation of geometric pairs lifts to an isomorphism of
all signed row arities on an actual open interval. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.NativeOpenTranslation
open Ordinal Order TaggedSumGame AllFiniteScales PoweredCuts
abbrev O := Ordinal.{0}

def IntervalRows (a b : O) (xs : List (Set.Ico a b)) (l : ℕ) : Prop := Fact (xs.map Subtype.val) l

theorem fact_shift_of_pair {d u : O}
    (src : ∀ z<u, UnboundedScaleCore.Exact z)
    (dst : ∀ z, d≤z → z<d+u → UnboundedScaleCore.Exact z)
    (pair : ∀ a c, PairAtSomeScale (d+a) (d+c) ↔ PairAtSomeScale a c)
    (ys : List O) (l : ℕ) (bound : ∀ y∈ys, y<u) :
    Fact ys l ↔ Fact (ys.map (d+·)) l := by
  cases ys with
  | nil => simp [Fact]
  | cons a xs =>
    let ys := a::xs
    have ne : ys ≠ [] := by simp [ys]
    let c := ys.getLast ne
    have lc : ys.getLast?=some c := List.getLast?_eq_some_getLast ne
    have cb : c<u := bound c (List.getLast_mem ne)
    have cb' : d+c<d+u := (isNormal_add_right _).strictMono cb
    have lc' : (ys.map (d+·)).getLast?=some (d+c) := by simp only [List.getLast?_map,lc,Option.map_some]
    change Fact ys l ↔ Fact (ys.map (d+·)) l
    rw [src c cb _ _ lc,dst (d+c) le_self_add cb' _ _ lc']
    have inc : (ys.map (d+·)).Pairwise (· < ·) ↔ ys.Pairwise (· < ·) := by
      rw [List.pairwise_map]
      apply List.Pairwise.iff
      intro x y; exact (isNormal_add_right _).strictMono.lt_iff_lt
    simp only [ShapeAtSomeScale,List.length_map,inc,List.head?_map,List.head?_cons,ys,
      Option.map_some,Option.some.injEq,exists_eq_left']
    rw [pair]

noncomputable def shiftedChart {d u : O}
    (src : ∀ z<u, UnboundedScaleCore.Exact z)
    (dst : ∀ z, d≤z → z<d+u → UnboundedScaleCore.Exact z)
    (pair : ∀ a c, PairAtSomeScale (d+a) (d+c) ↔ PairAtSomeScale a c) :
    RowIso (OpenRows u) (IntervalRows d (d+u)) where
  equiv := TranslatedCells.shiftEquiv d u
  order a b := (TranslatedCells.shift_lt_iff d u a b).symm
  rows xs l := by
    unfold OpenRows IntervalRows
    rw [List.map_map]
    change Fact (xs.map Subtype.val) l ↔ Fact (xs.map (fun x => d+x.val)) l
    simpa only [List.map_map,Function.comp_def] using
      fact_shift_of_pair src dst pair (xs.map Subtype.val) l (by
        intro y hy
        obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
        exact x.prop)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.NativeOpenTranslation

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.NativeOpenTranslation.shiftedChart
