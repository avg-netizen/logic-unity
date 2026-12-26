-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightUpPrep; 48 of 67 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightExpandAdjoint
import LogicUnity.CrossRepo.DotWilkenHeightRhoGeometry

/-! # DotWilkenHeightUpPrep

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`cover_pin_rem`, `cover_image_fix`, `rel_cover_trans_fixed`, `exists_divisible_chart_separator`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon Cover rel1 rel2)

open RnCarlson2016Part1Sec2

open RnKappaRecursion RnCarlsonIncompressible

theorem cover_pin_rem {ρ : O} (hp : 0<ρ) {r s : DotAnswerCoreWall.BinaryRow}
    {X Y : Finset O} {f : O→O} (C : Cover ρ r s X Y f)
    {z : O} (hz : z∈X∪Y) :
    rhoPin ρ (f z)=f (rhoPin ρ z) ∧ f z%ρ=z%ρ := by
  obtain ⟨e,d⟩ := lemma_2_4_1_imp_2 hp C.1.1 C.1.2.1 (rhoPin ρ z) (z%ρ)
    (dvd_mul_right _ _) (Ordinal.mod_lt z hp.ne') (by rwa [rhoPin_split])
  rw [rhoPin_split] at e
  obtain ⟨q,hq⟩ := d
  have hq' := congrArg (· + z%ρ) hq
  rw [hq'] at e
  obtain ⟨a,b⟩ := div_rem_unique (Ordinal.mod_lt z hp.ne') e
  exact ⟨(congrArg (ρ*·) a.symm).trans hq.symm,b.symm⟩

theorem cover_image_fix {ρ : O} {r s : DotAnswerCoreWall.BinaryRow}
    {X Y : Finset O} {f : O→O} (C : Cover ρ r s X Y f) :
    ↑(X∪Y.image f) = f '' (↑(X∪Y) : Set O) := by
  ext z
  change z∈X∪Y.image f ↔ _
  constructor
  · intro hz
    rcases Finset.mem_union.mp hz with zx|zy
    · exact ⟨z,Finset.mem_union_left _ zx,C.2 _ zx⟩
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp zy
      exact ⟨y,Finset.mem_union_right _ hy,rfl⟩
  · rintro ⟨y,hy,rfl⟩
    change y∈X∪Y at hy
    rcases Finset.mem_union.mp hy with hx|hy
    · rw [C.2 _ hx]
      exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)

theorem rel_cover_trans_fixed {ρ : O} {r s : DotAnswerCoreWall.BinaryRow}
    {X Y : Finset O} {f g : O→O} (F : Cover ρ r s X Y f)
    (G : Cover ρ r s X (Y.image f) g) :
    Cover ρ r s X Y (g ∘ f) := by
  refine ⟨lemma_2_9_1 F.1 (cover_image_fix F ▸ Set.Subset.rfl) G.1,?_⟩
  intro x hx
  show g (f x)=x
  rw [F.2 x hx,G.2 x hx]

theorem exists_divisible_chart_separator {rows : Rows} (hR : presents (·≤2) false rows)
    {α v a b u : O} (aa : α<A) (ep : (ω:O)^α=α) (ab : a<b)
    (r : rel1 α a b) (u_lt : u<liftChart rows α v a) :
    ∃ d<a, α∣d ∧ u<liftChart rows α v d := by
  have ap := zero_lt_one.trans (admissible_epsilon ep).1
  have m := chart_strictMono (v:=v) hR aa ep
  rcases lt_or_ge u v with uv|vu
  · exact ⟨0,strict_rel1_pos ap ab r, dvd_zero _,uv.trans_eq (chart_zero rows hR).symm⟩
  · have lt := (lower_lift_cut hR aa ep vu).2 u_lt
    obtain ⟨d,l,da,div⟩ := rel_strict_mult_cofinal ap ab r _ lt
    exact ⟨d,da,div,(lower_lift_cut hR aa ep vu).1 l⟩

end LogicUnity.CrossRepo.DotWilkenHeight
