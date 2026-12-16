import LogicUnity.CrossRepo.Wilken2021TSIsoMono
/-!
# W16 — Prefix persistence under insertion; Lemma 3.22 for `γ ∈ M ∪ [τ, τ^ω]`, any `α`

`tsInsertRev_persist`: when the insertion of Def. 3.20.2.2 runs on `P⌢π⌢v` (`v ≠ ()`) and
the candidate head for the first entry of `v` is `≤ µτ_π`, the insertion index stays inside
`v`, so `P⌢π` survives as a prefix. With it, `tsBase_prefix_of_mu_gen` extends the laminarity
lemma `tsBase_prefix_of_mu` to arbitrary `α ∈ P ∩ (π, µτ_π]`, and `lemma_3_22_gen_left`
gives Lemma 3.22 for every `α < γ` with `γ ∈ M ∪ [τ, τ^ω]`.
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021
variable {t a b g x : TSOrd}

private theorem epsMult₂ (e : IsEps a) : IsMultPrincipal a := by
  have p := isPrincipal_mul_omega0_opow_opow a
  unfold IsEps at e
  rw [e, e] at p
  exact ⟨p, one_lt_of_eps e⟩

private theorem epsP₂ (e : IsEps x) : IsAddPrincipal x :=
  ⟨principal_of_eps e, ne_of_gt (zero_lt_one.trans (one_lt_of_eps e))⟩

private theorem powlog₂ (p : IsAddPrincipal a) : ω ^ log ω a = a := by
  obtain ⟨w, e⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.mp p.1).resolve_left p.2
  rw [← e, log_opow one_lt_omega0]

private theorem tsMult_le (t a : TSOrd) : ∀ y ∈ tsMult t a, y ≤ a := by
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
    rw [tsMult]
    split
    · rename_i k
      intro y hy
      rcases List.mem_append.mp hy with h | h
      · exact (ih _ k.2 y h).trans k.2.le
      · rw [List.mem_singleton.mp h]
    · intro y hy; rw [List.mem_singleton.mp hy]

private theorem tsMult_ne (t a : TSOrd) : tsMult t a ≠ [] := by
  rw [tsMult]; split <;> simp

private theorem cand_ne (y b : TSOrd) : tsCandidate y b ≠ [] := by
  unfold tsCandidate
  split
  · exact tsMult_ne _ _
  · simp

private theorem cand_le {y B b a : TSOrd} (yB : y ≤ B) (E : B * b = a) (ba : b ≤ a) :
    ∀ z ∈ tsCandidate y b, z ≤ a := by
  unfold tsCandidate
  split
  · intro z hz; exact (tsMult_le y b z hz).trans ba
  · intro z hz; rw [List.mem_singleton.mp hz]; exact (mul_le_mul_left yB b).trans E.le

/-- **Prefix persistence** for the insertion of Def. 3.20.2.2 (`tsInsertRev` scans the
reversed sequence). -/
theorem tsInsertRev_persist (b π : TSOrd) (P : List TSOrd) :
    ∀ rv : List TSOrd, rv ≠ [] → (tsCandidate (rv.reverse.headD 0) b).headD 0 ≤ muBase t π →
    ∃ v1 z v2, rv.reverse = v1 ++ z :: v2 ∧
      tsInsertRev t b (rv ++ π :: P.reverse) = P ++ π :: (v1 ++ tsCandidate z b) := by
  intro rv
  induction rv with
  | nil => intro h; exact absurd rfl h
  | cons x rv ih =>
    intro _ c
    cases rv with
    | nil =>
      refine ⟨[], x, [], rfl, ?_⟩
      show tsInsertRev t b (x :: π :: P.reverse) = _
      rw [tsInsertRev.eq_3]
      split
      · simp
      · rename_i h
        exact absurd (by simpa using c) h
    | cons y rv' =>
      have hd : ((y :: rv').reverse).headD 0 = ((x :: y :: rv').reverse).headD 0 := by
        obtain ⟨u, w, hu⟩ : ∃ u w, (y :: rv').reverse = u :: w := by
          cases h : (y :: rv').reverse with
          | nil => simp at h
          | cons u w => exact ⟨u, w, rfl⟩
        rw [show (x :: y :: rv').reverse = (y :: rv').reverse ++ [x] by simp, hu]
        rfl
      show ∃ v1 z v2, _ ∧ tsInsertRev t b (x :: y :: (rv' ++ π :: P.reverse)) = _
      rw [tsInsertRev.eq_3]
      split
      · refine ⟨(y :: rv').reverse, x, [], by simp, ?_⟩
        simp
      · obtain ⟨v1, z, v2, e, E⟩ := ih (by simp) (by rw [hd]; exact c)
        refine ⟨v1, z, v2 ++ [x], ?_, E⟩
        rw [show (x :: y :: rv').reverse = (y :: rv').reverse ++ [x] by simp, e]
        simp

/-- Laminarity for arbitrary `α`: for `π ∈ E ∩ (τ, α)`, `α ∈ P`, `α ≤ µτ_π`, the sequence
`tsτ(π)` is a proper prefix of `tsτ(α)` and the remaining entries are `≤ α`. -/
theorem tsBase_prefix_of_mu_gen (ht : IsE1 t) (e : IsEps x) (l : t < x) :
    ∀ a, x < a → IsAddPrincipal a → a < infOp t → a ≤ muBase t x →
    ∃ v, v ≠ [] ∧ tsBase t a = tsBase t x ++ v ∧ ∀ y ∈ v, y ≤ a := by
  intro a
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
  intro d pa u c
  by_cases ma : IsMultPrincipal a
  · exact tsBase_prefix_of_mu ht e l a d pa ma u c
  have g : 1 ≤ t := ht.elim (fun h => h.ge) (fun h => (one_lt_of_eps h).le)
  have w : t ^ ω < a := (pow_omega_lt_eps ht e l).trans d
  have dt : t < a := l.trans d
  obtain ⟨_, l0, P0, E1, _, _, ba⟩ := tsBase_bar_factor ht pa dt u
  obtain ⟨_, _, _, _, M, Ep, Eb⟩ := bar_mnf_split ht pa ma w u
  have la : log ω a ≠ 0 := by
    intro z
    have Y := powlog₂ pa
    rw [z, opow_zero] at Y
    rw [← Y] at dt
    exact (not_lt.mpr g) dt
  have S := lastSplit_spec la
  have w0 : (lastSplit (log ω a)).1 ≠ 0 := by
    intro z
    rw [z, opow_zero] at Ep
    rw [Ep, Ordinal.div_one] at M
    exact ma M
  have xB : x ≤ bar (baseΩ t) a := by
    by_contra h
    rw [not_le, Ep] at h
    have hx : ω ^ x = x := e
    rw [← hx] at h
    have wl := (opow_lt_opow_iff_right one_lt_omega0).mp h
    have ql : (lastSplit (log ω a)).2 < x := (Ordinal.le_of_dvd w0 S.2.2.2).trans_lt wl
    have sl : log ω a < x := by rw [S.1]; exact principal_of_eps e wl ql
    have k := (opow_lt_opow_iff_right one_lt_omega0).mpr sl
    rw [powlog₂ pa, hx] at k
    exact lt_asymm d k
  have unf : tsBase t a = tsJoin t (a / bar (baseΩ t) a) (tsBase t (bar (baseΩ t) a)) := by
    rw [tsBase, max_eq_left g, tsAt, if_neg u.ne, if_neg (fun h => ma h.1), if_neg w.not_ge,
      dif_pos l0, tsBase, max_eq_left g]
  rw [unf]
  have cB : bar (baseΩ t) a ≤ muBase t x := l0.le.trans c
  have uB : bar (baseΩ t) a < infOp t := l0.trans u
  generalize bar (baseΩ t) a = B at *
  have ub : a / B ≤ muBase t x := ba.trans c
  -- `tsτ(π) = Pπ⌢π` with `Pπ < π`
  obtain ⟨Px, Tx, Bx⟩ : ∃ Px, tsBase t x = Px ++ [x] ∧ ∀ y ∈ Px, y < x := by
    have pxP := epsP₂ e
    obtain ⟨r, z, E, B', _⟩ := tsBase_bounded ht pxP l.le (d.trans u)
    have L1 := (lemma_3_21_1 ht pxP (epsMult₂ e) l.le (d.trans u)).1
    rw [E] at L1
    simp at L1
    subst L1
    exact ⟨r, E, B'⟩
  have hd : Px.reverse.headD t < x := by
    cases h : Px.reverse with
    | nil => exact l
    | cons y r => exact Bx y (List.mem_reverse.mp (by rw [h]; simp))
  rcases xB.eq_or_lt with h | h
  · subst h
    refine ⟨[a / x], by simp, ?_, by simpa using ba⟩
    rw [Tx]
    unfold tsJoin
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [if_pos ⟨e, hd, ub⟩]
  · obtain ⟨v', vn, E', vb⟩ := ih B l0 h P0 uB cB
    rw [E', Tx]
    obtain ⟨v'', z0, hv'⟩ := List.eq_nil_or_concat v' |>.resolve_left vn
    rw [List.concat_eq_append] at hv'
    subst hv'
    have rv : (Px ++ [x] ++ (v'' ++ [z0])).reverse = (z0 :: v''.reverse) ++ x :: Px.reverse := by
      simp
    unfold tsJoin
    rw [rv]
    simp only [List.cons_append]
    split
    · refine ⟨v'' ++ [z0] ++ [a / B], by simp, by simp, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with k | k
      · exact (vb y k).trans l0.le
      · rw [List.mem_singleton.mp k]; exact ba
    · have hv : (z0 :: v''.reverse).reverse = v'' ++ [z0] := by simp
      have y0 : ((z0 :: v''.reverse).reverse.headD 0) ≤ B := by
        rw [hv]
        cases v'' with
        | nil => exact vb z0 (by simp)
        | cons y r => exact vb y (by simp)
      have cond : (tsCandidate ((z0 :: v''.reverse).reverse.headD 0) (a / B)).headD 0 ≤ a := by
        obtain ⟨y, w, hy⟩ : ∃ y w, tsCandidate ((z0 :: v''.reverse).reverse.headD 0) (a / B) =
            y :: w := by
          cases h : tsCandidate ((z0 :: v''.reverse).reverse.headD 0) (a / B) with
          | nil => exact absurd h (cand_ne _ _)
          | cons y w => exact ⟨y, w, rfl⟩
        rw [hy]
        exact cand_le y0 E1 ba y (by rw [hy]; simp)
      obtain ⟨v1, z, v2, ev, EE⟩ :=
        tsInsertRev_persist (t := t) (a / B) x Px (z0 :: v''.reverse) (by simp) (cond.trans c)
      rw [← List.cons_append, EE]
      rw [hv] at ev
      have zB : z ≤ B := vb z (by rw [ev]; simp)
      refine ⟨v1 ++ tsCandidate z (a / B), by simp [cand_ne], by simp, fun y hy => ?_⟩
      rcases List.mem_append.mp hy with k | k
      · exact (vb y (by rw [ev]; simp [k])).trans l0.le
      · exact cand_le zB E1 ba y k

/-- **Lemma 3.22** for every `α < γ` in `[τ, τ^∞) ∩ P` with `γ ∈ M ∪ [τ, τ^ω]`
(`α` arbitrary). -/
theorem lemma_3_22_gen_left (ht : IsE1 t) :
    ∀ g, MultOrSmall t g → g < infOp t → ∀ a, IsAddPrincipal a → t ≤ a → a < g →
    SeqLexLT (tsBase t a) (tsBase t g) := by
  intro g
  induction g using Ordinal.lt_wf.induction with
  | h g ih =>
  intro hg u a pa la d
  have ua := d.trans u
  by_cases m : IsMultPrincipal g ∧ t < g
  · rw [tsBase_mult ht m.1 m.2 u, tsMult]
    by_cases k : tsIndex t g ≠ 0 ∧ loc (baseΩ t) g (tsIndex t g) < g
    · rw [dif_pos k]
      obtain ⟨_, c, lt, e, gt⟩ := tsIndex_parent ht hg.1 m.2 u k.1
      rw [← tsBase_mult ht (epsMult₂ e) gt (lt.trans u)]
      rcases lt_trichotomy a (loc (baseΩ t) g (tsIndex t g)) with h | h | h
      · exact (ih _ lt ⟨epsP₂ e, gt.le, .inl (epsMult₂ e)⟩ (lt.trans u) a pa la h).append_right _
      · rw [← h]; exact SeqLexLT.of_prefix _ (by simp)
      · obtain ⟨v, vn, ve, vb⟩ := tsBase_prefix_of_mu_gen ht e gt a h pa ua (d.le.trans c)
        rw [ve]
        obtain ⟨y, v', rfl⟩ := List.exists_cons_of_ne_nil vn
        exact SeqLexLT.mid _ ((vb y (by simp)).trans_lt d) _ _
    · rw [dif_neg k]
      exact tsBase_lex_below ht pa la ua d []
  · have gs := hg.2.2.resolve_left (fun k => m ⟨k, la.trans_lt d⟩)
    rw [tsBase_small ht gs m]
    exact tsBase_lex_below ht pa la ua d []

#print axioms tsInsertRev_persist
#print axioms tsBase_prefix_of_mu_gen
#print axioms lemma_3_22_gen_left
end LogicUnity.CrossRepo.Wilken2021
