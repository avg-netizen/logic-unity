-- Origin: logic-unity, module LogicUnity.CrossRepo.DotRelativeFirstPair; 30 of 281 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallFirst

/-! # DotRelativeFirstPair

2 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotRelativeFirstPair:
`ProperPair`, `incoming_cofinal`.
-/

namespace LogicUnity.CrossRepo.DotRelativeFirstPair

open Ordinal

open scoped Ordinal

open Classical

open DotAnswerCoreWall (O rel1 rel2 rel1_refl rel1_spec rel1_le rel2_le Pull Cover Up rel2_le_rel1 rel2_spec proper_rel1_dvd)

open RnCarlson2016Part1Sec2

def ProperPair (ρ x y : O) : Prop := x<y ∧ rel2 ρ x y

/-- Carlson I, Lemma 3.6(1), source clause. One bounded finite test,
with a divisible pin above the requested lower bound. -/
theorem incoming_cofinal {ρ a b : O} (p : 0<ρ) (r : ProperPair ρ a b)
    {u : O} (ua : u<a) : ∃ z, u<z ∧ z<a ∧ rel1 ρ z a := by
  obtain ⟨ab,_,down⟩ := rel2_spec.1 r.2
  have div := proper_rel1_dvd p r.1 (rel2_le_rel1 r.2)
  let X : Finset O := {u,fOp ρ 0 u}
  let Y : Finset O := {a}
  have xlt : ∀ x∈X,x<a := by
    intro x h
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact ua
    · exact (fOp_zero_le ρ _).trans_lt ua
  have yy : ∀ y∈Y,a≤y ∧ y<b := by intro y h; simp only [Y,Finset.mem_singleton] at h; subst y; exact ⟨le_rfl,r.1⟩
  have cl : IsRhoClosed ρ (↑(X∪Y):Set O) := by
    apply (lemma_2_2_3_f0 p).2
    intro x hx
    change x∈X∪Y at hx
    change fOp ρ 0 x∈X∪Y
    simp only [X,Y,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hx ⊢
    rcases hx with ((rfl|rfl)|rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inl (Or.inr ((fOp_zero_eq_self_iff_dvd p).2 ⟨u/ρ,(fOp_zero ρ u)⟩))
    · exact Or.inr ((fOp_zero_eq_self_iff_dvd p).2 div)
  obtain ⟨h,_,cross,below,side⟩ := down X Y xlt yy cl
  have au : a∈Y := by simp [Y]
  exact ⟨h a,cross u (by simp [X]) a au,below a au,
    side a au (rel2_le_rel1 r.2)⟩

end LogicUnity.CrossRepo.DotRelativeFirstPair
