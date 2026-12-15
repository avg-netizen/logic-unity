import LogicUnity.CrossRepo.ReflectionPuncturedGame

/-! Lift a bounded endpoint comparison to a punctured native cell. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PuncturedTranslations

open Ordinal Order TaggedSumGame AllFiniteScales PoweredCuts PuncturedGame
open NativeOpenTranslation (IntervalRows)
abbrev O := Ordinal.{0}

theorem shift_rows {d u : O}
    (src : ∀ z<u, UnboundedScaleCore.Exact z)
    (dst : ∀ z, d<z → z<d+u → UnboundedScaleCore.Exact z)
    (pair : ∀ a c, c<u → (PairAtSomeScale (d+a) (d+c) ↔ PairAtSomeScale a c))
    (ys : List O) (l : ℕ) (bound : ∀ y∈ys, 0<y ∧ y<u) :
    Fact ys l ↔ Fact (ys.map (d+·)) l := by
  cases ys with
  | nil => simp [Fact]
  | cons a xs =>
    let ys := a::xs
    have ne : ys ≠ [] := by simp [ys]
    let c := ys.getLast ne
    have lc : ys.getLast?=some c := List.getLast?_eq_some_getLast ne
    have cb := bound c (List.getLast_mem ne)
    have cb' : d+c<d+u := (isNormal_add_right _).strictMono cb.2
    have lc' : (ys.map (d+·)).getLast?=some (d+c) := by simp only [List.getLast?_map,lc,Option.map_some]
    change Fact ys l ↔ Fact (ys.map (d+·)) l
    rw [src c cb.2 _ _ lc,dst (d+c) (lt_add_of_pos_right _ cb.1) cb' _ _ lc']
    have inc : (ys.map (d+·)).Pairwise (· < ·) ↔ ys.Pairwise (· < ·) := by
      rw [List.pairwise_map]
      apply List.Pairwise.iff
      intro x y; exact (isNormal_add_right _).strictMono.lt_iff_lt
    simp only [ShapeAtSomeScale,List.length_map,inc,List.head?_map,List.head?_cons,ys,
      Option.map_some,Option.some.injEq,exists_eq_left']
    rw [pair _ _ cb.2]

noncomputable def shift_punctured {d u : O}
    (src : ∀ z<u, UnboundedScaleCore.Exact z)
    (dst : ∀ z, d<z → z<d+u → UnboundedScaleCore.Exact z)
    (pair : ∀ a c, c<u → (PairAtSomeScale (d+a) (d+c) ↔ PairAtSomeScale a c)) :
    RowIso (PuncturedRows u) (IntervalRows (d+1) (d+u)) := by
  let f : Set.Ioo (0:O) u → Set.Ico (d+1) (d+u) := fun x =>
    ⟨d+x.val,add_one_le_iff.mpr (lt_add_of_pos_right _ x.prop.1),
      (isNormal_add_right _).strictMono x.prop.2⟩
  have inj : Function.Injective f := by
    intro x y eq
    exact Subtype.ext ((isNormal_add_right d).strictMono.injective (congrArg Subtype.val eq))
  have surj : Function.Surjective f := by
    intro y
    have dy : d<y.val := (lt_add_one _).trans_le y.prop.1
    have e : d+(y.val-d)=y.val := Ordinal.add_sub_cancel_of_le dy.le
    have yl : y.val-d<u := (isNormal_add_right d).strictMono.lt_iff_lt.mp
      (by rw [e]; exact y.prop.2)
    have yp : 0<y.val-d := (isNormal_add_right d).strictMono.lt_iff_lt.mp
      (by rw [add_zero,e]; exact dy)
    exact ⟨⟨y.val-d,yp,yl⟩,Subtype.ext e⟩
  refine ⟨Equiv.ofBijective f ⟨inj,surj⟩,(fun _ _ => (isNormal_add_right d).strictMono.lt_iff_lt.symm),?_⟩
  intro xs l
  unfold PuncturedRows IntervalRows
  rw [List.map_map]
  change Fact (xs.map Subtype.val) l ↔ Fact (xs.map (fun x => d+x.val)) l
  simpa only [List.map_map,Function.comp_def] using
    shift_rows src dst pair (xs.map Subtype.val) l (by
      intro y hy
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
      exact x.prop)

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PuncturedTranslations

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.PuncturedTranslations.shift_punctured
