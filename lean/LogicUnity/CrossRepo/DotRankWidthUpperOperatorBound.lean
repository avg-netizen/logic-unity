import LogicUnity.CrossRepo.DotRankWidthUpperRawOperator
import LogicUnity.CrossRepo.DotRankWidthUpperCompletionOperator
import LogicUnity.CrossRepo.DotRankWidthUpperScriptBounds

namespace LogicUnity.CrossRepo.DotRankWidthUpperOperatorBound
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawAffineProjection
open PointerCover.Stack Script Flow
open DotRankWidthUpperScriptBounds DotRankWidthUpperRawOperator
open DotRankWidthUpperCompletionOperator
open Ordinal
open scoped Ordinal
noncomputable section

private theorem erase_bound (i : ℕ) (s : Script) : ¬has i (select i false s) := by
  induction s with
  | nil => exact id
  | say p => by_cases H : p=i <;> simp [select,has,H]
  | seq s t IH JH => exact fun H=>H.elim IH JH
  | loop s a IH JH => exact IH

private theorem process_bound {i j : ℕ} {x s : Script} (X : ¬has j x)
    (S : ¬has j s ∨ j=i) : ¬has j (process i x s) := by
  induction s generalizing x with
  | nil => exact X
  | say p =>
    unfold process
    by_cases E : p=i
    · simp [E,has,X]
    · have H : ¬p=j := by
        rcases S with S|rfl
        · exact S
        · exact E
      simp [E,has,H,X]
  | seq s t IH JH =>
    have A : ¬has j s ∨ j=i := S.elim (fun K=>.inl fun e=>K (.inl e)) Or.inr
    have B : ¬has j t ∨ j=i := S.elim (fun K=>.inl fun e=>K (.inr e)) Or.inr
    exact JH (IH X A) B
  | loop s a IH JH =>
    have A : ¬has j s ∨ j=i := S
    have B : ¬has j (select i false s) := A.elim erase_no_has (fun E=>E.symm ▸ erase_bound i s)
    simp only [process]
    split
    · split <;> exact fun H=>H.elim X B
    · exact IH X A

/-- Well-scoped block scripts have no free variables at or above the
block's first internal slot. Exponents are compile-time constants. -/
theorem read_free {a p : ℕ} {w : List ℕ}
    (L : ∀ j (J : j < w.length), w[j]<a+j) (P : a≤p) :
    ¬has p (read a w) := by
  induction w generalizing a p with
  | nil => exact id
  | cons q w IH =>
    have A : q<a := by exact L 0 (by simp)
    have X : ¬has p (.say q) := by intro E;change q=p at E;omega
    have V : ∀ j (J : j < w.length),w[j]<(a+1)+j := by
      intro j J
      have E := L (j+1) (by simp;omega)
      simpa only [List.getElem_cons_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using E
    change ¬has p (process a (.say q) (read (a+1) w))
    rcases P.eq_or_lt with rfl|G
    · exact process_bound X (.inr rfl)
    · exact process_bound X (.inl (IH V (by omega)))

theorem eval_mono_support {X : Type 1} [PartialOrder X] [Flow X]
    {ρ σ : ℕ→X} {s : Script} (H : ∀ p,has p s→ρ p≤σ p) :
    eval ρ s≤eval σ s := by
  induction s with
  | nil => exact le_rfl
  | say p => exact H p rfl
  | seq s t IH JH =>
    exact mono (IH (fun p A=>H p (.inl A))) (JH (fun p B=>H p (.inr B)))
  | loop s a IH JH =>
    change rep (eval ρ s) (ω^a.size)≤rep (eval σ s) (ω^a.size)
    exact left (IH H) _

theorem eval_const {X : Type 1} [PartialOrder X] [Flow X] (u : X) (s : Script) :
    eval (fun _=>u) s=rep u s.size := by
  induction s with
  | nil => simp [eval,Script.size]
  | say p => simp [eval,Script.size]
  | seq s t IH JH => rw [eval,Script.size,IH,JH]; exact (PointerCover.Stack.rep_add u s.size t.size).symm
  | loop s a IH JH => simp [eval,Script.size,up,IH,rep_mul]

/-- Uniform typed operator upper estimate on an arbitrary well-scoped
block: all earlier environment values can be replaced by one bound,
with an exponent calculated from the source block, not its copied width. -/
theorem operator_bound {X : Type 1} [PartialOrder X] [Flow X] {a : ℕ}
    (w : List ℕ) (L : ∀ j (J : j < w.length),w[j]<a+j)
    (ρ : ℕ→X) (u : X) (H : ∀ p<a,ρ p≤u) :
    out ρ a w≤rep u (read a w).size := by
  unfold out
  rw [←eval_const]
  apply eval_mono_support
  intro p M
  apply H p
  by_contra! P
  exact read_free L P M

private theorem fold_bound {X : Type 1} [PartialOrder X] [Flow X]
    (u : X) (xs : List X) (H : ∀ x∈xs,x≤u) :
    xs.foldl cat e≤rep u (xs.length:K) := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x IH =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,List.length_append,List.length_singleton,
      Nat.cast_add,Nat.cast_one,rep_succ]
    exact mono (IH (fun y Y=>H y (List.mem_append_left _ Y))) (H x (by simp))

/-- Every completed row-family, no matter how wide, is bounded by one
omega-iteration of a bound on its earlier context, in every Flow. -/
theorem completion_bound {X : Type 1} [PartialOrder X] [Flow X]
    {i : ℕ} {r : Row×ℕ} (U : RowAt i r) (A : suitable r.1=true)
    {T : Row} (O : Increasing T) (F : ∀ t∈T,gapLo r<t ∧ t<gapHi r)
    (ρ : ℕ→X) (u : X) (H : ∀ p < i,ρ p≤u) :
    out ρ i ((compBlock r i T).map shadowAddress)≤rep u ω := by
  obtain ⟨p,P,E⟩ := completed_shadow_operator U A O F ρ
  rw [E]
  let xs := ρ p::T.map (ρ ∘ gate)
  have B : ∀ x∈xs,x≤u := by
    intro x M
    rcases List.mem_cons.mp M with rfl|M
    · exact H p P
    · obtain ⟨q,Q,rfl⟩ := List.mem_map.mp M
      change ρ (gate q)≤u
      have L := (F q Q).2.trans (gap_bounds U A).2.1
      apply H
      unfold gate
      split <;> omega
  have G := fold_bound u xs B
  have J : xs.foldl cat e=(T.map (ρ ∘ gate)).foldl cat (ρ p) := by
    simp [xs,List.foldl_cons,start]
  rw [J] at G
  exact G.trans (right u (natCast_lt_omega0 _).le)

/-- The actual copy inherits the finite operator of its source word.
A uniform bound on the lower environment thus bounds it by the
source's unweighted script size, independently of the renaming. -/
theorem copied_block_bound {X : Type 1} [PartialOrder X] [Flow X]
    {P Q : Pat} {r : Row×ℕ} (V : Valid (P++[r])) (C : copied (P++[r])=some Q)
    (ρ : ℕ→X) (u : X) (H : ∀ p<P.length+1,ρ p≤u) :
    ∃ D, Q=P++D ∧ D.length=(spanRows (P++[r]) r).length ∧
      ∀ k : ℕ→ℕ,
        (∀ j<(spanRows (P++[r]) r).length,
          0<k j ∧ k j≤((spanRows (P++[r]) r).getD j ([],0)).1.length) →
        (∀ j (J : j<(selectedWord (spanRows (P++[r]) r) D.length k).length),
          (selectedWord (spanRows (P++[r]) r) D.length k)[j]<cutLo r+j) →
        out ρ (P.length+1) (selectedWord D D.length k) ≤
          rep u (read (cutLo r) (selectedWord (spanRows (P++[r]) r) D.length k)).size := by
  have T : RowAt (P.length+1) r := by simpa using V.rows P.length (by simp)
  obtain ⟨D,E,L,B⟩ := copied_operator V C ρ
  refine ⟨D,E,L,?_⟩
  intro k K J
  rw [B k K]
  apply operator_bound _ J _ _
  intro p P0
  change ρ (actualRename P r p)≤u
  unfold actualRename DotRankWidthUpperOperatorRename.shiftOutside
  rw [if_pos P0]
  exact H _ (external_lt T p P0)

/-- Every finite script has a size strictly below epsilon-zero, irrespective
of its width, free variable names, or selected entry channels. -/
theorem size_eps (s : Script) : s.size < ε₀ := by
  have A : IsPrincipal (·+·) (ε₀ : K) := by
    simpa only [omega0_opow_epsilon] using isPrincipal_add_omega0_opow (ε₀ : K)
  have M : IsPrincipal (·*·) (ε₀ : K) := by
    simpa only [omega0_opow_epsilon] using isPrincipal_mul_omega0_opow_opow (ε₀ : K)
  have O : (1:K)<ε₀ := by
    simpa using iterate_omega0_opow_lt_epsilon_zero 1
  induction s with
  | nil => exact zero_lt_one.trans O
  | say => exact O
  | seq s t IH JH => exact A IH JH
  | loop s a IH JH =>
    apply M IH
    simpa only [omega0_opow_epsilon] using
      (isNormal_opow one_lt_omega0).strictMono JH

/-- One bound covers all finite well-scoped raw block operators, including
all legal predecessor-channel selectors and completion arities. -/
theorem operator_eps_bound {X : Type 1} [PartialOrder X] [Flow X] {a : ℕ}
    (w : List ℕ) (L : ∀ j (J : j<w.length),w[j]<a+j)
    (ρ : ℕ→X) (u : X) (H : ∀ p<a,ρ p≤u) :
    out ρ a w≤rep u ε₀ :=
  (operator_bound w L ρ u H).trans (right u (size_eps _).le)

/-- Actual copy interval starts at a genuine positive row. -/
theorem copied_cut_positive {P Q : Pat} {r : Row×ℕ} (C : copied (P++[r])=some Q) :
    0<cutLo r := by
  have L : P.length≠1 := by intro E; simp [copied,E] at C
  obtain ⟨s,l⟩ := r
  rw [copied_concat L] at C
  change (if s.length<l+2 ∨ cutLo (s,l)<1 then none else
    (optMap (remap (s,l)) (spanRows (P++[(s,l)]) (s,l))).map
      ((P++[(s,l)]).dropLast++·))=some Q at C
  split at C
  · contradiction
  · omega

/-- Any selected proper predecessor channel in a real source interval
is well-scoped, not an independent hypothesis about a chosen shadow. -/
theorem selected_scoped {P : Pat} {r : Row×ℕ} (V : Valid P)
    (A : 0<cutLo r) {k : ℕ→ℕ} {n : ℕ} (N : n=(spanRows P r).length)
    (K : ∀ j<(spanRows P r).length,
      3≤k j ∧ k j≤((spanRows P r).getD j ([],0)).1.length) :
    ∀ j (J : j<(selectedWord (spanRows P r) n k).length),
      (selectedWord (spanRows P r) n k)[j]<cutLo r+j := by
  intro j J
  have H : j<n := by simpa [selectedWord] using J
  have S : j<(spanRows P r).length := N ▸ H
  obtain ⟨B,E⟩ := span_get j S
  have T := V.rows (cutLo r-1+j) B
  have KJ := K j S
  rw [List.getD_eq_getElem _ _ S,E] at KJ
  have L := fromEnd_strict T.increasing (by decide : 0<2)
    (show 2<k j by omega) KJ.2
  rw [T.own] at L
  simpa only [selectedWord,List.getElem_map,List.getElem_range,
    List.getD_eq_getElem _ _ S,E,show cutLo r - 1 + j + 1=cutLo r+j by omega] using L

/-- Same actual copy, all legal proper-predecessor choices, one typed
uniform upper estimate, even when the interval is arbitrarily wide. -/
theorem copied_block_uniform {X : Type 1} [PartialOrder X] [Flow X]
    {P Q : Pat} {r : Row×ℕ} (V : Valid (P++[r])) (C : copied (P++[r])=some Q)
    (ρ : ℕ→X) (u : X) (H : ∀ p<P.length+1,ρ p≤u) :
    ∃ D, Q=P++D ∧ D.length=(spanRows (P++[r]) r).length ∧
      ∀ k : ℕ→ℕ,
        (∀ j<(spanRows (P++[r]) r).length,
          3≤k j ∧ k j≤((spanRows (P++[r]) r).getD j ([],0)).1.length) →
        out ρ (P.length+1) (selectedWord D D.length k)≤rep u ε₀ := by
  obtain ⟨D,E,L,B⟩ := copied_block_bound V C ρ u H
  refine ⟨D,E,L,fun k K=>?_⟩
  have W := B k (fun j J=>⟨by have H:= (K j J).1;omega,(K j J).2⟩)
    (selected_scoped V (copied_cut_positive C) L K)
  exact W.trans (right u (size_eps _).le)

#print axioms selected_scoped
#print axioms copied_block_uniform

#print axioms size_eps
#print axioms operator_eps_bound

#print axioms operator_bound
#print axioms completion_bound
#print axioms copied_block_bound
end
end LogicUnity.CrossRepo.DotRankWidthUpperOperatorBound
