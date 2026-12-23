import LogicUnity.CrossRepo.DotRankWidthUpperOperatorBound
import LogicUnity.CrossRepo.RankLinkedSupremum

namespace LogicUnity.CrossRepo.DotRankWidthUpperScalarClosure

open Ordinal
open scoped Ordinal
open PointerCover.Stack Script
open DotRankWidthUpperScriptBounds DotRankWidthUpperOperatorBound
open RankLinked
noncomputable section

/-- An arbitrary composition of finite scalar Flow scripts. Only the
actually used values of the environment must be previously generated.
The seed cap does not depend on the program or tape. -/
inductive Generated (u : K) : K → Prop
  | seed {x : K} : x≤u → Generated u x
  | apply {s : Script} {ρ : ℕ→K} :
      (∀ i,has i s→Generated u (ρ i)) → Generated u (eval ρ s)

theorem script_below_fixed {e : K} (E : ω^e=e) {s : Script} {ρ : ℕ→K}
    (H : ∀ i,has i s→ρ i<e) : eval ρ s<e := by
  have A : IsPrincipal (·+·) e := by
    rw [←E]
    exact isPrincipal_add_omega0_opow e
  have B : IsPrincipal (·*·) e := by
    have M := isPrincipal_mul_omega0_opow_opow e
    rwa [E,E] at M
  have P : (0:K)<e := zero_lt_one.trans ((show (1:K)<ε₀ by
    simpa using iterate_omega0_opow_lt_epsilon_zero 1).trans_le
      (epsilon_zero_le_of_omega0_opow_le E.le))
  induction s with
  | nil => exact P
  | say p => exact H p rfl
  | seq s t IH JH =>
    change eval ρ s+eval ρ t<e
    exact A (IH (fun i I=>H i (.inl I))) (JH (fun i I=>H i (.inr I)))
  | loop s a IH JH =>
    change rep (eval ρ s) (ω^a.size)<e
    rw [rep_ord]
    apply B (IH H)
    rw [←E] -- only the right endpoint matters
    exact (isNormal_opow one_lt_omega0).strictMono
      ((size_eps a).trans_le (epsilon_zero_le_of_omega0_opow_le E.le))

/-- Any number of finite-script substitutions, with arbitrary choice
of script and references at every stage, remains below every epsilon
fixed point above the initial seed cap. -/
theorem generated_below_fixed {u x e : K} (U : u<e) (E : ω^e=e)
    (G : Generated u x) : x<e := by
  induction G with
  | seed H => exact H.trans_lt U
  | apply _ IH => exact script_below_fixed E IH

/-- For every proposed fixed seed bound strictly below the supremum of
ranked width-six linked tapes, a genuine stable width-six tape outruns
ALL scalar outputs obtainable by this arbitrary compositional scheme.
No hypothesis of rank existence for other inputs is needed. -/
theorem scalar_composition_obstruction {u : K} (U : u<linkedSup 6) :
    ∃ e : K, e∈ranks 6 ∧ u<e ∧ ω^e=e ∧ ∀ x, Generated u x→x<e := by
  obtain ⟨e,M,L,E⟩ := below_eps (n:=6) le_rfl U
  exact ⟨e,M,L,E,fun _ G=>generated_below_fixed L E G⟩

open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawAffineProjection
open DotRankWidthUpperRawOperator DotRankWidthUpperCompletionOperator

theorem out_generated {u : K} {a : ℕ} (w : List ℕ)
    (L : ∀ j (J : j<w.length), w[j]<a+j) (ρ : ℕ→K)
    (G : ∀ p<a, Generated u (ρ p)) : Generated u (out ρ a w) := by
  apply Generated.apply
  intro p M
  apply G p
  by_contra! H
  exact read_free L H M

/-- Every actual copied block in the proper predecessor channels
stays in the scalar-generated class whenever its earlier context
was generated. The substitution map is the raw copy map. -/
theorem copied_generated {u : K} {P Q : Pat} {r : Row×ℕ}
    (V : Valid (P++[r])) (C : copied (P++[r])=some Q)
    (ρ : ℕ→K) (G : ∀ p<P.length+1,Generated u (ρ p)) :
    ∃ D,Q=P++D ∧ D.length=(spanRows (P++[r]) r).length ∧
      ∀ k : ℕ→ℕ,
        (∀ j<(spanRows (P++[r]) r).length,
          3≤k j ∧ k j≤((spanRows (P++[r]) r).getD j ([],0)).1.length) →
        Generated u (out ρ (P.length+1) (selectedWord D D.length k)) := by
  have T : RowAt (P.length+1) r := by simpa using V.rows P.length (by simp)
  obtain ⟨D,E,L,B⟩ := copied_operator V C ρ
  refine ⟨D,E,L,fun k K=>?_⟩
  rw [B k (fun j J=>⟨by have H := (K j J).1;omega,(K j J).2⟩)]
  apply out_generated _ (selected_scoped V (copied_cut_positive C) L K) _
  intro p P0
  change Generated u (ρ (actualRename P r p))
  unfold actualRename DotRankWidthUpperOperatorRename.shiftOutside
  rw [if_pos P0]
  exact G _ (external_lt T p P0)

/-- The corresponding actual wet completion also stays within the
generated scalar class; the width of the family is immaterial. -/
theorem completion_generated {u : K} {i : ℕ} {r : Row×ℕ}
    (U : RowAt i r) (A : suitable r.1=true) {T : Row}
    (O : Increasing T) (F : ∀ t∈T,gapLo r<t ∧ t<gapHi r)
    (ρ : ℕ→K) (G : ∀ p < i,Generated u (ρ p)) :
    Generated u (out ρ i ((compBlock r i T).map shadowAddress)) := by
  obtain ⟨p,P,E⟩ := completed_shadow_word U A O F
  rw [E]
  apply out_generated _ _ _ G
  intro j J
  cases j with
  | zero => simpa using P
  | succ j =>
    have H : j<T.length := by simpa using J
    rw [List.getElem_cons_succ,List.getElem_map]
    have L := (F T[j] (List.getElem_mem H)).2.trans (gap_bounds U A).2.1
    unfold gate
    split <;> omega

#print axioms copied_generated
#print axioms completion_generated

#print axioms script_below_fixed
#print axioms generated_below_fixed
#print axioms scalar_composition_obstruction

end
end LogicUnity.CrossRepo.DotRankWidthUpperScalarClosure
