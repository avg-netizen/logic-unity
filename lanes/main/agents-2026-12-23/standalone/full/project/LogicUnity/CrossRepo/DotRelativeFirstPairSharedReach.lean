-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeFirstPairSharedReach; 87 of 101 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotRelativeFirstPairBoundary
import LogicUnity.CrossRepo.DotRelativeFirstPairUp

/-! # DotRelativeFirstPairSharedReach

1 of the 1 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeFirstPairSharedReach:
`same_component_reach`.
-/

namespace LogicUnity.CrossRepo.DotRelativeFirstPairSharedReach

open Ordinal Classical

open scoped Ordinal

open DotAnswerCoreWall (O rel1 rel2 rel1_refl rel1_le rel2_le rel1_spec)

open DotRelativeNoCrossShift DotRelativeFirstPairBoundary DotRelativeFirstPairUp

open DotWilkenHeight

open RnCarlson2016Part1Sec2

/-- Carlson I 8.3 specialized to the first limit block, deriving its full
component reach without the global second-row block recurrence. -/
theorem same_component_reach {ρ d : O} (p : 0<ρ) (d0 : 0<d) (D : ρ∣d)
    (diag : ∀ x y,x<y → y≤d*ω → ¬rel2 ρ x y) :
    ∀ b,d*ω≤b → rel1 ρ d b → rel1 ρ (d*ω) b := by
  let S := d*ω
  have S0 : 0<S := mul_pos d0 omega0_pos
  have dS : d≤S := by
    change d≤d*ω
    nth_rw 1 [←mul_one d]
    exact mul_le_mul_right one_lt_omega0.le d
  have sd : ρ∣S := D.trans (dvd_mul_right _ _)
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro Sb db
    rcases Sb.lt_or_eq with Sb|eq
    · refine rel1_spec.2 ⟨Sb.le,?_⟩
      intro X Y hx hy cl
      obtain ⟨C₀,C₁⟩ := relative_split_tail_closed p sd cl
      have E₀ : ((↑(X∪Y):Set O) ∩ Set.Iio S)=(↑X:Set O) := by
        ext z
        simp only [Set.mem_inter_iff,Set.mem_Iio,Finset.mem_coe,Finset.mem_union]
        exact ⟨fun ⟨m,lt⟩=>m.elim id (fun y=>((hy z y).1.not_gt lt).elim),fun m=>⟨Or.inl m,hx z m⟩⟩
      have E₁ : ((↑(X∪Y):Set O) ∩ Set.Ici S)=(↑Y:Set O) := by
        ext z
        simp only [Set.mem_inter_iff,Set.mem_Ici,Finset.mem_coe,Finset.mem_union]
        exact ⟨fun ⟨m,ge⟩=>m.elim (fun x=>((hx z x).not_ge ge).elim) id,fun m=>⟨Or.inr m,(hy z m).1⟩⟩
      have cx : IsRhoClosed ρ (↑X:Set O) := E₀ ▸ C₀
      have cy : IsRhoClosed ρ (↑Y:Set O) := E₁ ▸ C₁
      obtain ⟨g,G,_,gb,_⟩ := (rel1_spec.1 db).2 ∅ Y (by simp)
        (fun y ym=>⟨dS.trans (hy y ym).1,(hy y ym).2⟩) (by simpa using cy)
      have G' : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y:Set O) g := by simpa using G.1
      let W := Y.image g
      have img : (↑W:Set O)=g '' (↑Y:Set O) := by ext z; exact Finset.mem_image
      have wc : IsRhoClosed ρ (↑W:Set O) := by rw [img]; exact lemma_2_9_3 p G'
      have wd : ∀ w∈W,w<d := by
        intro w wm; obtain ⟨y,ym,rfl⟩ := Finset.mem_image.mp wm; exact gb y ym
      let u := X.sup id
      have uS : u<S := (Finset.sup_lt_iff S0).2 hx
      obtain ⟨h,H,hB⟩ := cofinal_shift_priors p d0 D
        (fun x y xy ys=>diag x y xy ys.le) wc wd u uS
      have H' : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑W:Set O) h := by simpa using H.1
      let k := h∘g
      have KK : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y:Set O) k :=
        lemma_2_9_1 G' img.symm.subset H'
      have kb (y : O) (ym : y∈Y) : u<k y ∧ k y<S :=
        hB _ (Finset.mem_image_of_mem g ym)
      let f (z : O) := if z<S then z else k z
      have fx (z : O) (zm : z∈X) : f z=z := if_pos (hx z zm)
      have fy (z : O) (zm : z∈Y) : f z=k z := if_neg (hy z zm).1.not_gt
      have sep (x : O) (xm : x∈X) (y : O) (ym : y∈Y) : x<f y := by
        rw [fy y ym]
        exact (Finset.le_sup (f:=id) xm).trans_lt (kb y ym).1
      have ff (y : O) (ym : y∈Y) : f y<S := by rw [fy y ym]; exact (kb y ym).2
      have mono : StrictMonoOn f (↑(X∪Y):Set O) := by
        intro x xm y ym xy
        rcases Finset.mem_union.mp xm with xm|xm <;> rcases Finset.mem_union.mp ym with ym|ym
        · rwa [fx x xm,fx y ym]
        · rw [fx x xm]; exact sep x xm y ym
        · exact False.elim ((hx y ym).not_ge ((hy x xm).1.trans xy.le))
        · rw [fy x xm,fy y ym]; exact KK.2.1.1 xm ym xy
      have geom : IsRhoEmb ρ (↑(X∪Y):Set O) f := by
        refine lemma_2_4_3_imp_1 p cl mono (lemma_2_4_2_imp_3 p cl ?_)
        intro σ ξ Dσ xip m
        rcases Finset.mem_union.mp m with m|m
        · have sz : σ∈X := (lemma_2_2_3 p).1 cx σ ξ Dσ xip m
          rw [fx _ m,fx _ sz]
          exact ⟨rfl,Dσ⟩
        · have sz : σ∈Y := (lemma_2_2_3 p).1 cy σ ξ Dσ xip m
          rw [fy _ m,fy _ sz]
          exact lemma_2_4_1_imp_2 p cy KK.2.1 σ ξ Dσ xip m
      refine ⟨f,⟨⟨cl,geom,?_⟩,fx⟩,sep,ff,fun _ _=>trivial⟩
      intro x xm y ym
      rcases Finset.mem_union.mp xm with xm|xm <;> rcases Finset.mem_union.mp ym with ym|ym
      · rw [fx x xm,fx y ym]; exact ⟨id,id⟩
      · rw [fx x xm]
        refine ⟨fun R=>relative_first_between (sep x xm y ym).le
          ((ff y ym).le.trans (hy y ym).1) R,?_⟩
        intro R
        have dy := relative_first_between (dS.trans (hy y ym).1) (hy y ym).2.le db
        have Sy := ih y (hy y ym).2 (hy y ym).1 dy
        exact (diag x S (hx x xm) le_rfl (second_interpolates_first p (hx x xm).le Sy R)).elim
      · exact ⟨fun R=>((hx y ym).not_ge ((hy x xm).1.trans (rel1_le R))).elim,
          fun R=>((hx y ym).not_ge ((hy x xm).1.trans (rel2_le R))).elim⟩
      · rw [fy x xm,fy y ym]; exact KK.2.2 x xm y ym
    · subst b; exact rel1_refl _ _

end LogicUnity.CrossRepo.DotRelativeFirstPairSharedReach
