import LogicUnity.CrossRepo.RoadPatMatAddDiag

/-!
# Copies of finite sets with the relations between sums

Let `a <₁ b`. For finitely many points `u j` in `[a, b)` there are copies `u' j` in `(η, a)`, for every `η < a`, that
keep the order and the relations `T R k`, `k ≤ N` (`copy_one`). Last terms below `a` stay, last terms `≥ a` go above
`η`, and the relations `<` and `<ᵣ`, `2 ≤ r < N`, of points `g i < a` to the last terms are kept. If also `a <₂ c`,
there are such copies in `(η, c)`, for every `η < c` (`copy_two`).

A copy of an additively indecomposable point may be a sum. So the last term is replaced by the first term of its copy
(`copy_of_dg`). This keeps the strict order, since `s + s' = s'` is a part of the diagram for `s < s'`. The copies of
the points that are the left side of `<₁`, or a side of `<ᵣ` with `r ≥ 2`, are indecomposable and do not change.
-/

namespace LogicUnity.CrossRepo.PatMat.Add

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push

variable {R : Rows} {A : ℕ → Prop}

/-- The points of the diagram: `g`, last terms, the parts before them, `u`, and for each pair three differences. -/
abbrev Ix (s t : ℕ) : Type :=
  Fin s ⊕ Fin t ⊕ Fin t ⊕ Fin t ⊕ (Fin t × Fin t) ⊕ (Fin t × Fin t) ⊕ (Fin t × Fin t)

/-- The values of these points; `d j + last (u j) = u j`. -/
noncomputable def pt {s t : ℕ} (g : Fin s → Ord) (u d : Fin t → Ord) : Ix s t → Ord :=
  Sum.elim g (Sum.elim (fun j => last (u j)) (Sum.elim d (Sum.elim u
    (Sum.elim (fun q => last (u q.1) + (u q.2 - u q.1)) (Sum.elim (fun q => u q.2 - u q.1) (fun q => u q.1 - d q.2))))))

/-- The copies `u'` of the points `u`, with the clauses that the step uses. -/
structure Copy (R : Rows) (N : ℕ) (a η L : Ord) {s t : ℕ} (g : Fin s → Ord) (u u' : Fin t → Ord) : Prop where
  mem : ∀ j, η < u' j ∧ u' j < L
  lt : ∀ i j, u i < u j → u' i < u' j
  rel : ∀ k ≤ N, ∀ i j, T R k (u i) (u j) → T R k (u' i) (u' j)
  fix : ∀ j, last (u j) < a → last (u' j) = last (u j)
  above : ∀ j, a ≤ last (u j) → η < last (u' j)
  left_lt : ∀ i j, g i < last (u j) → g i < last (u' j)
  left_row : ∀ r, 2 ≤ r → r < N → ∀ i j, R r (g i) (last (u j)) → R r (g i) (last (u' j))

theorem copy_of_dg (hR : presents A true R) {N K : ℕ} (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k) (hK1 : 1 ≤ K)
    (hK : N ≤ K + 1) {a η L : Ord} (ha : IsPrincipal (· + ·) a) (h0 : 0 < a) {s t : ℕ}
    (g : Fin s → Ord) (u d : Fin t → Ord) (hg : ∀ i, g i < a) (hu : ∀ j, a ≤ u j)
    (hd : ∀ j, d j + last (u j) = u j) {y : Ix s t → Ord} (D : Dg R K a η L (pt g u d) y) :
    Copy R N a η L g u (fun j => y (.inr (.inr (.inl j))) + lead (y (.inr (.inl j)))) := by
  have un : ∀ j, u j ≠ 0 := fun j => (h0.trans_le (hu j)).ne'
  have pS : ∀ j, IsPrincipal (· + ·) (last (u j)) := fun j => last_principal (un j)
  -- names for the points and their copies
  let iG : Fin s → Ix s t := .inl
  let iS : Fin t → Ix s t := fun j => .inr (.inl j)
  let iD : Fin t → Ix s t := fun j => .inr (.inr (.inl j))
  let iU : Fin t → Ix s t := fun j => .inr (.inr (.inr (.inl j)))
  let iV : Fin t → Fin t → Ix s t := fun i j => .inr (.inr (.inr (.inr (.inl (i, j)))))
  let iW : Fin t → Fin t → Ix s t := fun i j => .inr (.inr (.inr (.inr (.inr (.inl (i, j))))))
  let iZ : Fin t → Fin t → Ix s t := fun i j => .inr (.inr (.inr (.inr (.inr (.inr (i, j))))))
  have fG : ∀ i, y (iG i) = g i := fun i => D.fix (iG i) (hg i)
  have fS : ∀ j, last (u j) < a → y (iS j) = last (u j) := fun j => D.fix (iS j)
  have nS : ∀ j, y (iS j) ≠ 0 := fun j => by
    rcases lt_or_ge (last (u j)) a with h | h
    · rw [fS j h]; exact last_ne (un j)
    · exact (bot_le.trans_lt (D.above (iS j) h)).ne'
  have lS : ∀ j, lead (y (iS j)) ≤ y (iS j) := fun j => lead_le (nS j)
  have aU : ∀ j, y (iD j) + y (iS j) = y (iU j) := fun j => D.add (iD j) (iS j) (iU j) (hd j)
  let u' : Fin t → Ord := fun j => y (iD j) + lead (y (iS j))
  have lu : ∀ j, last (u' j) = lead (y (iS j)) := fun j => last_sum _ (lead_pos _).ne' (lead_principal _)
  have uU : ∀ j, u' j ≤ y (iU j) := fun j => (add_le_add_right (lS j) _).trans_eq (aU j)
  have Uu : ∀ i j, u i < u j → y (iU i) < u' j := fun i j h => by
    rcases lt_or_ge (u i) (d j) with h' | h'
    · exact (D.lt (iU i) (iD j) h').trans_le le_self_add
    · have e1 : d j + (u i - d j) = u i := Ordinal.add_sub_cancel_of_le h'
      have e2 : u i - d j < last (u j) := by
        rw [← e1] at h
        conv_rhs at h => rw [← hd j]
        exact lt_of_add_lt_add_left h
      have e3 : y (iZ i j) < lead (y (iS j)) :=
        lt_lead (nS j) (D.add (iZ i j) (iS j) (iS j) ((pS j).add_eq_right e2))
      rw [← D.add (iD j) (iZ i j) (iU i) e1]
      exact (add_lt_add_iff_left _).2 e3
  have ord : ∀ i j, u i < u j → u' i < u' j := fun i j h => (uU i).trans_lt (Uu i j h)
  have ltS : ∀ i j, last (u i) < last (u j) → last (u' i) < last (u' j) := fun i j h => by
    rw [lu, lu]
    exact (lS i).trans_lt (lt_lead (nS j) (D.add (iS i) (iS j) (iS j) ((pS j).add_eq_right h)))
  have upS : ∀ j, a ≤ last (u j) → η < last (u' j) := fun j h => by
    rw [lu]; exact lt_lead (nS j) (D.abs (iS j) h (pS j))
  have fixS : ∀ j, last (u j) < a → last (u' j) = last (u j) := fun j h => by
    rw [lu, fS j h, lead_of_principal (last_ne (un j)) (pS j)]
  -- the left side of `T R 1`
  have one : ∀ i j, T R 1 (u i) (u j) → last (u' i) = y (iS i) ∧ T R 1 (u' i) (u' j) := fun i j h => by
    obtain ⟨hij, hr⟩ := T_one_def.1 h
    have e1 : u i + (u j - u i) = u j := Ordinal.add_sub_cancel_of_le hij.le
    have w0 : 0 < u j - u i := pos_iff_ne_zero.2 fun e => by rw [e, add_zero] at e1; exact hij.ne e1
    have e2 : y (iS i) < y (iV i j) := D.lt (iS i) (iV i j) (lt_add_of_pos_right _ w0)
    have e3 : R 1 (y (iS i)) (y (iV i j)) := D.row 1 le_rfl hK1 (iS i) (iV i j) hr
    have e4 := principal_of_row hR h1 e3 e2
    have e5 : lead (y (iS i)) = y (iS i) := lead_of_principal e4.1 e4.2
    have e6 : last (u' i) = y (iS i) := (lu i).trans e5
    refine ⟨e6, T_one_def.2 ⟨ord i j hij, ?_⟩⟩
    rw [e6]
    refine rowOne_between hR h1 le_self_add ?_ e3
    have e7 : u' i = y (iU i) := by rw [← aU i]; exact congrArg (y (iD i) + ·) e5
    rw [← D.add (iS i) (iW i j) (iV i j) rfl]
    refine add_le_add_right (Ordinal.sub_le.2 ?_) _
    rw [e7, D.add (iU i) (iW i j) (iU j) e1]
    exact uU j
  have two : ∀ i j, T R 2 (u i) (u j) → T R 2 (u' i) (u' j) := fun i j h =>
    T_two_def.2 ⟨(one i j (T_two_def.1 h).1).2, ltS i j (T_two_def.1 h).2⟩
  have tgt : ∀ r, 2 ≤ r → r < N → ∀ q j, pt g u d q < last (u j) → R r (pt g u d q) (last (u j)) →
      R r (y q) (last (u' j)) := fun r r2 rN q j h h' => by
    have e1 : R r (y q) (y (iS j)) := D.row r (by omega) (by omega) q (iS j) h'
    have e2 := target_principal hR h1 r2 (hA r (by omega) rN) e1 (D.lt q (iS j) h)
    rwa [lu, lead_of_principal (nS j) e2]
  refine ⟨fun j => ⟨?_, (uU j).trans_lt (D.top _)⟩, ord, ?_, fixS, upS, fun i j h => ?_, fun r r2 rN i j h => ?_⟩
  · rcases lt_or_ge (last (u j)) a with h | h
    · have : a ≤ d j := not_lt.1 fun h' => (hu j).not_gt ((hd j).symm.trans_lt (ha h' h))
      exact (D.above (iD j) this).trans_le le_self_add
    · exact (upS j h).trans_le ((lu j).trans_le le_add_self)
  · intro k hk i j h
    match k, hk, h with
    | 0, _, h => exact T_zero_def.2 (ord i j (T_zero_def.1 h))
    | 1, _, h => exact (one i j h).2
    | 2, _, h => exact two i j h
    | k + 3, hk, h =>
      obtain ⟨g1, g2⟩ := T_three_def.1 h
      refine T_three_def.2 ⟨two i j g1, ?_⟩
      change R (k + 2) (last (u' i)) (last (u' j))
      rw [(one i j (T_two_def.1 g1).1).1]
      exact tgt (k + 2) (by omega) (by omega) (iS i) j (T_two_def.1 g1).2 g2
  · change g i < last (u' j)
    rw [lu, ← fG i]
    exact lt_lead (nS j) (D.add (iG i) (iS j) (iS j) ((pS j).add_eq_right h))
  · change R r (g i) (last (u' j))
    rcases lt_or_ge (last (u j)) a with h' | h'
    · rwa [fixS j h']
    · rw [← fG i]; exact tgt r r2 rN (iG i) j ((hg i).trans_le h') h

/-- The last term of such a copy, for `copy_of_dg`. -/
theorem last_copy (x y : Ord) : last (x + lead y) = lead y := last_sum _ (lead_pos _).ne' (lead_principal _)

theorem Copy.all {N : ℕ} {a η L : Ord} {s t : ℕ} {g : Fin s → Ord} {u u' : Fin t → Ord} (C : Copy R N a η L g u u') :
    (∀ j, η < u' j ∧ u' j < L) ∧ (∀ i j, u i < u j → u' i < u' j) ∧
      (∀ k ≤ N, ∀ i j, T R k (u i) (u j) → T R k (u' i) (u' j)) ∧
      (∀ j, last (u j) < a → last (u' j) = last (u j)) ∧ (∀ j, a ≤ last (u j) → η < last (u' j)) ∧
      (∀ i j, g i < last (u j) → g i < last (u' j)) ∧
      (∀ q, 2 ≤ q → q < N → ∀ i j, R q (g i) (last (u j)) → R q (g i) (last (u' j))) :=
  ⟨C.mem, C.lt, C.rel, C.fix, C.above, C.left_lt, C.left_row⟩

theorem pt_lt {b : Ord} {s t : ℕ} {g : Fin s → Ord} {u d : Fin t → Ord} (hg : ∀ i, g i < b) (hu0 : ∀ j, u j ≠ 0)
    (hub : ∀ j, u j < b) (hd : ∀ j, d j + last (u j) = u j) (q : Ix s t) : pt g u d q < b := by
  have ls : ∀ j, last (u j) < b := fun j => (last_le (hu0 j)).trans_lt (hub j)
  rcases q with i | j | j | j | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
  · exact hg i
  · exact ls j
  · exact (le_self_add.trans_eq (hd j)).trans_lt (hub j)
  · exact hub j
  · change last (u i) + (u j - u i) < b
    rcases le_total (u i) (u j) with h | h
    · refine lt_of_le_of_lt ?_ (hub j)
      calc last (u i) + (u j - u i) ≤ d i + (last (u i) + (u j - u i)) := le_add_self
        _ = u j := by rw [← add_assoc, hd, Ordinal.add_sub_cancel_of_le h]
    · rw [Ordinal.sub_eq_zero_iff_le.2 h, add_zero]; exact ls i
  · exact (Ordinal.sub_le_self _ _).trans_lt (hub j)
  · exact (Ordinal.sub_le_self _ _).trans_lt (hub i)

theorem rows_max {N : ℕ} (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k) :
    ∀ q, 1 ≤ q → q ≤ max 1 (N - 1) → A q := fun q g1 g2 => by
  rcases Nat.lt_or_ge 1 q with g3 | g3
  · exact hA q g1 (by omega)
  · rwa [show q = 1 by omega]

/-- **Copies below `a`**, from `a <₁ b`. -/
theorem copy_one (hR : presents A true R) {N : ℕ} (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k)
    {a b η : Ord} (hab : a < b) (h : R 1 a b) {s t : ℕ} (g : Fin s → Ord) (u : Fin t → Ord) (hg : ∀ i, g i < a)
    (hu : ∀ j, a ≤ u j) (hub : ∀ j, u j < b) (hη : η < a) :
    ∃ u' : Fin t → Ord, (∀ j, η < u' j ∧ u' j < a) ∧ (∀ i j, u i < u j → u' i < u' j) ∧
      (∀ k ≤ N, ∀ i j, T R k (u i) (u j) → T R k (u' i) (u' j)) ∧
      (∀ j, last (u j) < a → last (u' j) = last (u j)) ∧ (∀ j, a ≤ last (u j) → η < last (u' j)) ∧
      (∀ i j, g i < last (u j) → g i < last (u' j)) ∧
      (∀ q, 2 ≤ q → q < N → ∀ i j, R q (g i) (last (u j)) → R q (g i) (last (u' j))) := by
  have h0 : 0 < a := bot_le.trans_lt hη
  have un : ∀ j, u j ≠ 0 := fun j => (h0.trans_le (hu j)).ne'
  choose d hd using fun j => last_split (un j)
  obtain ⟨y, D⟩ := dg_one hR h1 (rows_max h1 hA) h hη (pt_lt (fun i => (hg i).trans hab) un hub hd)
  exact ⟨_, (copy_of_dg hR h1 hA (le_max_left _ _) (by omega) (row_principal hR h1 hab h) h0 g u d hg hu hd D).all⟩

/-- **Copies below `c`**, from `a <₁ b` and `a <₂ c`. -/
theorem copy_two (hR : presents A true R) {N : ℕ} (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k)
    (h2 : A 2) {a b c η : Ord} (hab : a < b) (h : R 1 a b) (h' : R 2 a c) {s t : ℕ} (g : Fin s → Ord)
    (u : Fin t → Ord) (hg : ∀ i, g i < a) (hu : ∀ j, a ≤ u j) (hub : ∀ j, u j < b) (hη : η < c) :
    ∃ u' : Fin t → Ord, Copy R N a η c g u u' := by
  have pa := principal_of_row hR h1 h hab
  have h0 : 0 < a := pos_iff_ne_zero.2 pa.1
  have un : ∀ j, u j ≠ 0 := fun j => (h0.trans_le (hu j)).ne'
  choose d hd using fun j => last_split (un j)
  obtain ⟨y, D⟩ := dg_two hR h1 h2 (rows_max h1 hA) h0 h h' hη (pt_lt (fun i => (hg i).trans hab) un hub hd)
  exact ⟨_, copy_of_dg hR h1 hA (le_max_left _ _) (by omega) pa.2 h0 g u d hg hu hd D⟩

end LogicUnity.CrossRepo.PatMat.Add
