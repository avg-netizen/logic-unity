import LogicUnity.CrossRepo.RoadMatrixBridge
import LogicUnity.CrossRepo.MatrixTapeOrder
import LogicUnity.CrossRepo.RoadPatMatHunWo

/-! # The ranks of the matrix tapes and the order types of the standard matrices

`MatrixTape.rankWitness K` is a valid tape with `4 * K + 6` rows. `MatrixTapeOrder` compares the ranks of these tapes with the
heights of the seeds, if standard matrices have only finite paths of expansions. Here this hypothesis is proved, and the heights
are order types.

* **`standard_acc`**: no standard matrix has an infinite path of expansions (from `PatMat.lt_wf`, the values of the patterns).
* **`rank_seed`**: the height of the seed with `N + 1` rows is the order type of the standard matrices with `N` rows.
* **`rankWitness_ranked`**: each tape of the family has a rank.
* **`rankWitness_type`**: the rank of `rankWitness (N + 2)` is at least the type for `N` rows and less than that for `N + 2` rows;
  the ranks of the family have the supremum `type HunAll`, the type of all standard matrices together.
-/
namespace LogicUnity.CrossRepo.RoadMatrixTapeTypes
open ParentMatrix RoadMatrixBridge Relation Ordinal
open PatMat (Mx Std StdLt)

variable {N : ℕ}

theorem rank_lt_of_trans {α : Type*} {r : α → α → Prop} {a b : α} (h : TransGen r a b) :
    ∀ hb : Acc r b, (hb.inv_of_transGen h).rank < hb.rank := by
  induction h with
  | single h => exact fun hb => hb.rank_lt_of_rel h
  | tail _ h ih => exact fun hb => (ih (hb.inv h)).trans (hb.rank_lt_of_rel h)

/-- If each step below `a` is followed by a step below `b`, then the rank of `a` is at most that of `b`. -/
theorem rank_le_of_sim {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (F : α → β → Prop)
    (sim : ∀ a b, F a b → ∀ a', R a' a → ∃ b', S b' b ∧ F a' b') {b : β} (hb : Acc S b) :
    ∀ {a : α} (_ : F a b) (ha : Acc R a), ha.rank ≤ hb.rank := by
  induction hb with
  | intro b h ih =>
    intro a f ha
    rw [ha.rank_eq]
    refine Ordinal.iSup_le fun ⟨a', l⟩ => ?_
    obtain ⟨b', l', f'⟩ := sim a b f a' l
    exact Order.succ_le_of_lt ((ih b' l' f' (ha.inv l)).trans_lt (Acc.rank_lt_of_rel (.intro b h) l'))

/-- An expansion of `form B` is the form of an expansion of `B`. -/
theorem red_of_expands {B : Mx N} {Q : Mat} (h : Expands Q (form B)) : ∃ C : Mx N, form C = Q ∧ PatMat.Red C B := by
  obtain ⟨h0, n, rfl⟩ := h
  exact ⟨_, form_expand B n, fun e => h0 (by rw [e]; rfl), n, rfl⟩

theorem acc_form (A : Mx N) : Acc Expands (form A) := by
  induction (PatMat.lt_wf N).apply A with
  | intro B _ ih =>
    refine .intro _ fun Q hQ => ?_
    obtain ⟨C, rfl, l⟩ := red_of_expands hQ
    exact ih C (.single l)

/-- **No standard matrix in parent form has an infinite path of expansions.** -/
theorem standard_acc (P : Mat) (h : Standard P) : Acc Expands P := by
  obtain ⟨N, A, _, rfl⟩ := standard_iff.1 h
  exact acc_form A

/-- The place of a standard matrix in the order is its height under expansion. -/
theorem rank_form (A : {A : Mx N // Std N A}) : (acc_form A.1).rank = typein (StdLt N) A := by
  rw [← IsWellFounded.rank_eq_typein]
  have a := IsWellFounded.apply (StdLt N) A
  change _ = a.rank
  apply le_antisymm
  · refine rank_le_of_sim (fun Q x => form x.1 = Q) ?_ a rfl _
    rintro _ x rfl Q hQ
    obtain ⟨C, e, l⟩ := red_of_expands hQ
    exact ⟨⟨C, x.2.of_le (.single l)⟩, .single l, e⟩
  · have t := (acc_form A.1).transGen
    have le : a.rank ≤ t.rank := by
      refine rank_le_of_sim (fun x Q => form x.1 = Q) ?_ t rfl a
      rintro x _ rfl y hy
      exact ⟨_, form_lt hy, rfl⟩
    refine le.trans ?_
    have key : ∀ P, ∀ h : Acc Expands P, ∀ t : Acc (TransGen Expands) P, t.rank ≤ h.rank := by
      intro P h
      have w := h.transGen
      induction w with
      | intro P _ ih =>
        intro t
        rw [t.rank_eq]
        exact Ordinal.iSup_le fun ⟨Q, l⟩ =>
          Order.succ_le_of_lt ((ih Q l (h.inv_of_transGen l) (t.inv l)).trans_lt (rank_lt_of_trans l h))
    exact key _ _ t

theorem below_seed {A : Mx N} (hA : Std N A) : TransGen Expands (form A) (seed (N + 1)) := by
  induction hA with
  | chain k => exact .single ⟨by simp [seed], k, form_chain N k⟩
  | @expand A n _ ih =>
    by_cases h : A = []
    · subst h; rwa [PatMat.expand_nil]
    · exact .head ⟨form_ne h, n, form_expand A n⟩ ih

/-- **The height of the seed with `N + 1` rows is the order type of the standard matrices with `N` rows.** -/
theorem rank_seed (N : ℕ) (h : Acc Expands (seed (N + 1))) : h.rank = type (StdLt N) := by
  apply le_antisymm
  · rw [h.rank_eq]
    refine Ordinal.iSup_le fun ⟨Q, l⟩ => Order.succ_le_of_lt ?_
    obtain ⟨_, k, rfl⟩ := l
    have e := rank_form (N := N) ⟨_, Std.chain k⟩
    simp only [form_chain] at e
    exact e.trans_lt (typein_lt_type _ _)
  · refine le_of_forall_lt fun o ho => ?_
    obtain ⟨A, rfl⟩ := typein_surj (StdLt N) ho
    rw [← rank_form]
    exact rank_lt_of_trans (below_seed A.2) h

/-- **Each tape of the family has a rank.** -/
theorem rankWitness_ranked {K : ℕ} (hK : 1 ≤ K) : RawMacroLeaves.Ranked (MatrixTape.rankWitness K) :=
  MatrixTape.standard_end_iff_ranked.1 standard_acc K hK

/-- **The ranks of the family and the order types of the standard matrices.** -/
theorem rankWitness_type : ∃ r : ℕ → Ordinal.{0}, (∀ N, TrackA.Raw.HasRankRaw (MatrixTape.rankWitness (N + 2)) (r N)) ∧
    (∀ N, type (StdLt N) ≤ r N ∧ r N < type (StdLt (N + 2))) ∧ ⨆ N, r N = type PatMat.HunAll := by
  obtain ⟨r, h1, h2, _⟩ := MatrixTape.rankWitness_size standard_acc
  have h3 : ∀ N, type (StdLt N) ≤ r (N + 1) ∧ r (N + 1) < type (StdLt (N + 2)) := fun N => by
    have := h2 (N + 1)
    rwa [rank_seed, rank_seed] at this
  refine ⟨fun N => r (N + 1), fun N => h1 (N + 1), h3, ?_⟩
  rw [PatMat.type_all]
  exact le_antisymm (Ordinal.iSup_le fun N => (h3 N).2.le.trans (Ordinal.le_iSup (fun N => type (StdLt N)) (N + 2)))
    (Ordinal.iSup_le fun N => (h3 N).1.trans (Ordinal.le_iSup (fun N => r (N + 1)) N))

#print axioms standard_acc
#print axioms rank_seed
#print axioms rankWitness_ranked
#print axioms rankWitness_type
end LogicUnity.CrossRepo.RoadMatrixTapeTypes
