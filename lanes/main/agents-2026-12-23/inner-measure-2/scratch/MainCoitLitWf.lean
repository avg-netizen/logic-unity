import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitSet

/-!
# Well-founded iterates: countable orders are enough

`siter_wf_of_countable`: if the iterates of (L_δ[V], ∈, V) along the countable parts of I are well-founded, so is the iterate along I.
`siter_wf_of_common`: countable completeness is enough. `set_iterate_of_countable`: `set_iterate` under the condition on countable
orders only. `ofZ_iterate`: an example from a normal measure on all subsets of κ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (I : Type u) [LinearOrder I]

/-- **Countable parts are enough.** -/
theorem siter_wf_of_countable (k : ∀ J : Set I, J.Countable → WellFounded (SIter.mem hE H J)) : WellFounded (SIter.mem hE H I) := by
  have hV := ((normalAt_iff hE).mp H).1
  let m := ((normalAt_iff hE).mp H).2
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨g, hg⟩ => ?_⟩
  have step (i : ℕ) : SIter.mem hE H I (g (i+1)) (g i) := hg i
  choose F hF using fun i => Quotient.exists_rep (g i)
  choose n f a hf e using fun i => (F i).2
  let J : Set I := ⋃ i, range (a i)
  have hJ : J.Countable := countable_iUnion fun i => countable_range _
  let a' (i : ℕ) (j : Fin (n i)) : J := ⟨a i j, mem_iUnion.mpr ⟨i, j, rfl⟩⟩
  let G (i : ℕ) : SName c V J := ⟨fun s => f i (s ∘ a' i), n i, f i, a' i, hf i, rfl⟩
  have st : StrictMono (Subtype.val : J → I) := fun _ _ h => h
  have step' (i : ℕ) : SIter.mem hE H J (Quotient.mk _ (G (i+1))) (Quotient.mk _ (G i)) := by
    have h1 : Lg hE H I {s | (F (i+1)).1 s ∈ (F i).1 s} := by
      have := step i
      rw [← hF, ← hF] at this; exact this
    have tm := srel_tame hV hE m (I := J) ![(G (i+1)).1, (G i).1] (Fin.forall_fin_two.mpr ⟨(G (i+1)).2, (G i).2⟩)
      (Q := fun x => x 0 ∈ x 1) fun b => Dl.mem 0 1
    refine ((inner (hE.limC (pos_type c)) m).ae_map_iff st tm).mp ?_
    change Lg hE H I _
    have eq : {s : I → Iio c | (F (i+1)).1 s ∈ (F i).1 s} =
        {s : I → Iio c | s ∘ (Subtype.val : J → I) ∈ {s | ![(G (i+1)).1, (G i).1] 0 s ∈ ![(G (i+1)).1, (G i).1] 1 s}} := by
      rw [e, e]; rfl
    rw [← eq]; exact h1
  exact (wellFounded_iff_isEmpty_descending_chain.mp (k J hJ)).elim ⟨fun i => Quotient.mk _ (G i), step'⟩

/-- **`set_iterate` with the condition on countable orders only**: θ is regular, uncountable and larger than the number of functions
κⁿ → κ, and the iterates along countable sets of ordinals below θ are well-founded. -/
theorem set_iterate_of_countable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (hθ : #(Σ n : ℕ, (Fin n → Iio c) → Iio c) < θ)
    (k : ∀ J : Set (Stage θ), J.Countable → WellFounded (SIter.mem hE H J)) :
    ∃ E : Ordinal.{u}, Ample E ∧ typeLT A ≤ E ∧ ∃ e : SIter hE H (Stage θ) ≃ Lev (clubZ θ) E, IsoLev (Stage θ) θ E e :=
  set_iterate hE H r h hθ (siter_wf_of_countable hE H _ k)

/-- **Countable completeness is enough**: countably many sets of L_δ[V] in V have a common element. -/
theorem siter_wf_of_common [WellFoundedLT I] (hc : Common (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).D) :
    WellFounded (SIter.mem hE H I) := by
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨g, hg⟩ => ?_⟩
  choose F hF using fun i => Quotient.exists_rep (g i)
  have step (i : ℕ) : Lg hE H I {s | (F (i+1)).1 s ∈ (F i).1 s} := by
    have : SIter.mem hE H I (g (i+1)) (g i) := hg i
    rw [← hF, ← hF] at this; exact this
  obtain ⟨s, hs⟩ := fusion (fun _ : I => (inner (hE.limC (pos_type c)) ((normalAt_iff hE).mp H).2).D) (fun _ => hc) _ step
  obtain ⟨x, ⟨i, rfl⟩, h⟩ := WellFounded.has_min ZFSet.mem_wf (range fun i => (F i).1 s) ⟨_, 0, rfl⟩
  exact h _ ⟨i+1, rfl⟩ (hs i)

/-- **Example.** For a normal measure W on all subsets of κ, every ample δ > κ and every regular uncountable θ larger than the number of
functions κⁿ → κ, all hypotheses of `set_iterate` hold for V = W, and so its conclusion. -/
theorem ofZ_iterate (W : SubtleOmega.NormalMeasure (Iio c)) {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)
    (hθ : #(Σ n : ℕ, (Fin n → Iio c) → Iio c) < θ) :
    ∃ E : Ordinal.{u}, Ample E ∧ typeLT A ≤ E ∧
      ∃ e : SIter hE (normalAt_ofZ W (typeLT A)) (Stage θ) ≃ Lev (clubZ θ) E, IsoLev (Stage θ) θ E e := by
  refine set_iterate hE _ r h hθ (siter_wf_of_common hE _ _ fun G hG => ?_)
  choose Y h1 _ h3 using hG
  have : (⋂ n, Y n) ∈ W.U := W.countable Y fun n => (mem_ofZ W (Y n)).mp (h3 n)
  exact (W.U.nonempty_of_mem this).mono (iInter_mono h1)

end LogicUnity.CrossRepo.MainCoitPart
