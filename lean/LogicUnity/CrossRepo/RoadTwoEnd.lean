import LogicUnity.CrossRepo.RoadTwoStd
import LogicUnity.CrossRepo.HeightChainUpperExact
import LogicUnity.CrossRepo.RoadStrengthGap
import LogicUnity.CrossRepo.RoadPatMatAddOne

/-!
# The standard two-row matrices have type κ₂ = 1^∞

* `exists_std`: an ordinal term of Buchholz whose outer subscript is 0 and whose subscripts are at most `n` is, by `encT`, a standard matrix below
  (0,0)(1,1)…(n+1,n+1).
* `level_le`: so the type of the terms below `D₀ D_{n+1} 0` is at most that of the standard matrices with two rows.
* **`type_two`**, `type_two_oneInf`: τ₂ = κ₂ = 1^∞.
* `core_iff`: the core of `≤₁` with addition has this type too if and only if it is not longer (`RoadCompens.Upper 1`, known from the
  literature, not proved here).
* **`first_case_true`**: κ₂ + 1 < τ₃, the first case of the criterion `RoadStrength.answer_eq_iff` for order 3.
-/

namespace LogicUnity.CrossRepo.RoadTwo

open DotBuchholzReferenceSource DotBuchholzReference PatMat Ordinal
open OriginalProblems.Patterns Proofs.N61

theorem pl_succ (k d w : ℕ) : pl (k + 1) d w = pl k d w ++ [co (d + k + 1) (w + k + 1)] := by
  induction k generalizing d w with
  | zero => rfl
  | succ k ih => rw [pl, ih, pl, List.cons_append, show d + 1 + k + 1 = d + (k + 1) + 1 by omega, show w + 1 + k + 1 = w + (k + 1) + 1 by omega]

theorem ls_chain (k : ℕ) : ls (chain 2 k) = pl k 0 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pl_succ, ← ih, ls, ls, chain, chain, List.range_succ (n := k + 1), List.map_append, List.map_append]
    simp

variable (n : ℕ)

theorem hd_lab {d : ℕ} {a : Term} (hs : Term.SubscriptsLt (.fin (n + 1)) a) {c : Col} {T : List Col} (h : encT n d a = c :: T) :
    dp c = d ∧ lb c ≤ n := by
  cases a with
  | nil => rw [encT] at h; cases h
  | cons x xs =>
    cases x with | D v b =>
    rw [encT, encP, pl_eq] at h
    simp only [List.cons_append, List.cons.injEq] at h
    rw [← h.1]; exact ⟨rfl, ix_le n hs.1.1⟩

theorem below_chain {a : Term} (h0 : Term.ord a = .fin 0) (hs : Term.SubscriptsLt (.fin (n + 1)) a) : encT n 0 a ≤ ls (chain 2 (n + 1)) := by
  rw [ls_chain, pl_succ]
  cases a with
  | nil => rw [encT]; cases h : pl n 0 0 ++ _ with
    | nil => exact le_rfl
    | cons c T => exact (List.nil_lt_cons _ _).le
  | cons x xs =>
    cases x with | D v b =>
    have : v = .fin 0 := h0
    subst this
    rw [encT, encP_fin, List.append_assoc]
    refine (app_lt _ ?_).le
    rcases h : encT n (0 + (n - 0) + 1) b ++ encT n 0 xs with _ | ⟨c, T⟩
    · exact List.nil_lt_cons _ _
    refine List.cons_lt_cons_iff.2 (.inl (col_lt.2 ?_))
    have e1 : dp (co (0 + n + 1) (0 + n + 1)) = n + 1 := by show 0 + n + 1 = _; omega
    have e2 : lb (co (0 + n + 1) (0 + n + 1)) = n + 1 := by show 0 + n + 1 = _; omega
    rw [e1, e2]
    rcases hb : encT n (0 + (n - 0) + 1) b with _ | ⟨c', T'⟩
    · rw [hb] at h
      have := hd_lab n hs.2 h; omega
    · rw [hb] at h
      obtain ⟨rfl, -⟩ := List.cons.inj h
      have := hd_lab n hs.1.2 hb; omega

/-- **Such a term is a standard matrix.** -/
theorem exists_std (a : Cut) (h : CutLt a (level n)) : ∃ B, Std 2 B ∧ ls B = encT n 0 a.val := by
  have hs := (ConeBuchholzLevels.cutLt_level_iff_subscriptsLt n a).1 h
  have h0 := ((finite_subscripts_iff a.2.1).1 a.2.2).1
  have ok := ok_encT n _ a.val le_rfl a.2.1 hs 0 [] trivial fun _ _ h => by cases h
  rw [List.append_nil] at ok
  exact std_of_ok ok _ (.chain (n + 1)) (below_chain n h0 hs)

theorem level_le : index (level n) ≤ type (StdLt 2) := by
  choose f f1 f2 using exists_std n
  have e : index (level n) = type (Subrel CutLt {a | CutLt a (level n)}) := (type_subrel CutLt (level n)).symm
  rw [e]
  refine type_le_iff'.2 ⟨RelEmbedding.ofMonotone (fun a => ⟨f a.1 a.2, f1 a.1 a.2⟩) fun a b lt => ?_⟩
  refine lt_of_ls (f1 _ _) (f1 _ _) ?_
  rw [f2, f2]
  have := (cmp n).2 a.1.val b.1.val ((ConeBuchholzLevels.cutLt_level_iff_subscriptsLt n a.1).1 a.2)
    ((ConeBuchholzLevels.cutLt_level_iff_subscriptsLt n b.1).1 b.2) lt 0 [] [] fun _ _ h => by cases h
  simpa using this

/-- **The standard two-row matrices have the type of the values of the patterns of order 2.** -/
theorem type_two : type (StdLt 2) = canonicalAnswer 2 := by
  refine le_antisymm (type_std_le 2) ?_
  rw [show canonicalAnswer 2 = DotBuchholzReference.O from HeightChainUpper.answer_cut, level_sup]
  exact Ordinal.iSup_le level_le

/-- **This type is 1^∞.** -/
theorem type_two_oneInf : type (StdLt 2) = Wilken2021.oneInf Wilken2021.stdΩ := type_two.trans HeightChainUpper.answer

/-- The core of the patterns of order one with addition is at least as long. -/
theorem two_le_core : type (StdLt 2) ≤ canonicalCoreType 1 true := type_two.trans_le RoadPatMatAddOne.lower_one

/-- **It has the same type if and only if the other half of the compensation for `n = 1` holds.** -/
theorem core_iff : canonicalCoreType 1 true = type (StdLt 2) ↔ RoadCompens.Upper 1 :=
  ⟨fun h => (h.trans type_two).le, fun h => le_antisymm (LE.le.trans h type_two.ge) two_le_core⟩

/-- There is no greatest standard matrix. -/
theorem type_succ_lt {N : ℕ} {o : Ordinal.{0}} (h : o < type (StdLt N)) : o + 1 < type (StdLt N) := by
  obtain ⟨M, rfl⟩ := typein_surj (StdLt N) h
  obtain ⟨k, hk⟩ := M.2.le_chain
  have l : Lt (chain N (k + 1)) (chain N (k + 2)) := by
    rcases le_iff.1 (prefix_le (chain_prefix N (show k + 1 ≤ k + 2 by omega))) with e | l
    · have := congrArg List.length e; simp at this
    · exact l
  have l' : StdLt N M ⟨_, .chain (k + 2)⟩ := Relation.TransGen.trans_right hk l
  exact (Order.add_one_le_of_lt ((typein_lt_typein (StdLt N)).2 l')).trans_lt (typein_lt_type _ _)

/-- **κ₂ + 1 < τ₃**: the first case of the criterion for order 3 holds. -/
theorem first_case_true : canonicalAnswer 2 + 1 < type (StdLt 3) := type_succ_lt (type_two ▸ type_mono (by decide))

/-- The number of the value of (0,0,0)(1,1,1) is below the type of the matrices. -/
theorem seed_below : RoadStrength.num ⟨val (chain 3 1), val_mem _⟩ < type (StdLt 3) := by
  rw [RoadStrength.num_seed]; exact first_case_true

#print axioms type_two
#print axioms type_two_oneInf
#print axioms core_iff
#print axioms first_case_true
#print axioms seed_below

end LogicUnity.CrossRepo.RoadTwo
