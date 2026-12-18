import LogicUnity.CrossRepo.DotAnswerCoreWallFirst
import LogicUnity.CrossRepo.RnKappaIndex

namespace LogicUnity.CrossRepo.DotAnswerCoreWall
open Ordinal
open scoped Ordinal
open RnCarlson2016Part1Sec2 (IsRhoClosed IsRhoCovering lemma_2_9_1 lemma_2_9_3)
open RnKappaIndex (Laws Closed IsLh Min1 Wall)

theorem rel1_trans {ρ a b c : O} (hρ : 0 < ρ) (ab : rel1 ρ a b) (bc : rel1 ρ b c) :
    rel1 ρ a c := by
  classical
  have hAB := rel1_le ab
  have hBC := rel1_le bc
  refine rel1_spec.mpr ⟨hAB.trans hBC,?_⟩
  intro X Y hx hy cl
  let M := X ∪ Y.filter (· < b)
  let N := Y.filter (fun y=> b ≤ y)
  have mn : M ∪ N = X ∪ Y := by
    ext z
    constructor
    · intro h
      simp only [M,N,Finset.mem_union,Finset.mem_filter] at h
      rcases h with (h|h)|h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h.1
      · exact Finset.mem_union_right _ h.1
    · intro h
      rcases Finset.mem_union.mp h with h|h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · rcases lt_or_ge z b with lt|ge
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,lt⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,ge⟩)
  have mb : ∀ z ∈ M, z<b := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact (hx z h).trans_le hAB
    · exact (Finset.mem_filter.mp h).2
  have nc : ∀ z ∈ N, b≤z ∧ z<c := by
    intro z hz
    have hz' := Finset.mem_filter.mp hz
    exact ⟨hz'.2,(hy z hz'.1).2⟩
  obtain ⟨f,hf,_,fN,_⟩ := (rel1_spec.mp bc).2 M N mb nc (mn.symm ▸ cl)
  have fxy : ∀ x∈X, ∀ y∈Y, x < f y := by
    intro x hx' y hy'
    have hxM : x∈M := Finset.mem_union_left _ hx'
    have hyMN : y∈M∪N := mn.symm ▸ Finset.mem_union_right _ hy'
    have hyU : y∈(↑(M∪N):Set O) := hyMN
    have hxU : x∈(↑(M∪N):Set O) := Finset.mem_union_left _ hxM
    have lt := hf.1.2.1.1 hxU hyU ((hx x hx').trans_le (hy y hy').1)
    rwa [hf.2 x hxM] at lt
  have fyb : ∀ y ∈ Y, f y < b := by
    intro y hy'
    have hyMN : y∈M∪N := mn.symm ▸ Finset.mem_union_right _ hy'
    rcases Finset.mem_union.mp hyMN with h|h
    · rw [hf.2 y h]; exact mb y h
    · exact fN y h
  let Mf := X ∪ (Y.image f).filter (· < a)
  let Nf := (Y.image f).filter (fun y=>a≤y)
  have imageEq : f '' (↑(M ∪ N) : Set O) = (↑(Mf ∪ Nf) : Set O) := by
    ext z
    constructor
    · rintro ⟨x,hx',rfl⟩
      have hx' : x ∈ M ∪ N := hx'
      rcases Finset.mem_union.mp (mn ▸ hx') with xx|yy
      · rw [hf.2 x (Finset.mem_union_left _ xx)]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ xx)
      · have him : f x ∈ Y.image f := Finset.mem_image_of_mem f yy
        rcases lt_or_ge (f x) a with h|h
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨him,h⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨him,h⟩)
    · intro hz
      have hz : z∈Mf∪Nf := hz
      have ofY (h : z∈Y.image f) : z∈ f '' (↑(M∪N) : Set O) := by
        obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp h
        exact ⟨y,mn.symm ▸ Finset.mem_union_right _ hy',rfl⟩
      rcases Finset.mem_union.mp hz with hz|hz
      · rcases Finset.mem_union.mp hz with hx|hy
        · exact ⟨z,mn.symm ▸ Finset.mem_union_left _ hx,
            hf.2 z (Finset.mem_union_left _ hx)⟩
        · exact ofY (Finset.mem_filter.mp hy).1
      · exact ofY (Finset.mem_filter.mp hz).1
  have cf : IsRhoClosed ρ (↑(Mf∪Nf) : Set O) := imageEq ▸ lemma_2_9_3 hρ hf.1
  have mfa : ∀ z∈Mf,z<a := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact hx z h
    · exact (Finset.mem_filter.mp h).2
  have nfb : ∀ z∈Nf,a≤z ∧ z<b := by
    intro z hz
    obtain ⟨zi,hr⟩ := Finset.mem_filter.mp hz
    obtain ⟨y,hy',rfl⟩ := Finset.mem_image.mp zi
    exact ⟨hr,fyb y hy'⟩
  obtain ⟨g,hg,gxy,gN,_⟩ := (rel1_spec.mp ab).2 Mf Nf mfa nfb cf
  have cov : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑(M∪N) : Set O) (g ∘ f) :=
    lemma_2_9_1 hf.1 (imageEq.le) hg.1
  refine ⟨g ∘ f,⟨mn ▸ cov,?_⟩,?_,?_,fun _ _=>trivial⟩
  · intro x hx'
    simp only [Function.comp_apply,hf.2 x (Finset.mem_union_left _ hx')]
    exact hg.2 x (Finset.mem_union_left _ hx')
  · intro x hx' y hy'
    change x < g (f y)
    have im : f y∈ Y.image f := Finset.mem_image_of_mem f hy'
    rcases lt_or_ge (f y) a with h|h
    · rw [hg.2 _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨im,h⟩))]
      exact fxy x hx' y hy'
    · exact gxy _ (Finset.mem_union_left _ hx') _ (Finset.mem_filter.mpr ⟨im,h⟩)
  · intro y hy'
    change g (f y) < a
    have im : f y∈ Y.image f := Finset.mem_image_of_mem f hy'
    rcases lt_or_ge (f y) a with h|h
    · rw [hg.2 _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨im,h⟩))]
      exact h
    · exact gN _ (Finset.mem_filter.mpr ⟨im,h⟩)

theorem rel1_laws {ρ : O} (hρ : 0 < ρ) : Laws (rel1 ρ) :=
  ⟨rel1_refl ρ,fun h=>rel1_le h,fun p q=>rel1_trans hρ p q,fun p q r=>rel1_between q r p⟩

theorem rel1_closed (ρ : O) : Closed (rel1 ρ) := by
  classical
  intro k L hkl cofinal
  refine rel1_spec.mpr ⟨hkl,?_⟩
  intro X Y hx hy cl
  by_cases n : Y.Nonempty
  · let m := Y.max' n
    obtain ⟨c,mc,_,kc⟩ := cofinal m (hy m (Finset.max'_mem _ _)).2
    exact (rel1_spec.mp kc).2 X Y hx
      (fun t h => ⟨(hy t h).1,(Finset.le_max' _ _ h).trans_lt mc⟩) cl
  · have e := Finset.not_nonempty_iff_eq_empty.mp n
    subst Y
    exact (rel1_spec.mp (rel1_refl ρ k)).2 X ∅ hx (by simp) cl

theorem first_limit_minimal {ρ : O} (hρ : 0 < ρ) :
    Min1 (rel1 ρ) (ρ * ω) := by
  intro u hu
  exact no_proper_rel1_below_first_limit hρ hu hu

theorem min1_through_first_limit {ρ x : O} (hρ : 0 < ρ) (hx : x ≤ ρ * ω) :
    Min1 (rel1 ρ) x := fun _ hz =>
      no_proper_rel1_below_first_limit hρ (hz.trans_le hx) hz

theorem first_limit_length {ρ : O} (hρ : 1 < ρ) :
    IsLh (rel1 ρ) (ρ * ω) (ρ * ω+1) := by
  refine ⟨first_limit_rel1_succ (zero_lt_one.trans hρ),?_⟩
  intro y hy
  by_contra contra
  have hlt : ρ * ω + 1 < y := lt_of_not_ge contra
  have e : ρ * ω + 2 ≤ y := by
    simpa only [add_assoc,one_add_one_eq_two] using Order.add_one_le_of_lt hlt
  exact first_limit_not_rel1_two hρ (rel1_between le_self_add e hy)

theorem first_limit_wall {ρ : O} (hρ : 1 < ρ) : Wall (rel1 ρ) (ρ*ω+1) :=
  RnKappaIndex.wall_of_isLh (rel1_laws (zero_lt_one.trans hρ)) (first_limit_minimal (zero_lt_one.trans hρ))
    (first_limit_length hρ)

#print axioms rel1_laws
#print axioms rel1_closed
#print axioms first_limit_wall
end LogicUnity.CrossRepo.DotAnswerCoreWall
