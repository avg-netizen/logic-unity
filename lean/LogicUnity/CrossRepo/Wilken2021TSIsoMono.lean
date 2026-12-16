import LogicUnity.CrossRepo.Wilken2021TSIsoSound
/-!
# W16 — Lemma 3.22 of Wilken 2021 on `M ∪ [τ, τ^ω]`

For `γ ∈ M ∩ (τ, τ^∞)` the tracking sequence is `tsτ(γ) = tsτ(π)⌢(γ)` for its µ-parent `π`
(or `(γ)`). The key fact (`tsBase_prefix_of_mu`) is that for `π ∈ E ∩ (τ, α)` with
`α ∈ M`, `α ≤ µτ_π`, the sequence `tsτ(π)` is a proper prefix of `tsτ(α)`: by W14's
`muEdgeLoc_holds`, `π` sits in the τ-localization of `α`, and the parent pointers of the
localization are laminar. Strong induction on `γ` then gives Lemma 3.22 for all
`α < γ` in `M ∪ [τ, τ^ω]` (`lemma_3_22_multOrSmall`).
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021
variable {t a b g x y : TSOrd} {s u v w : List TSOrd}

/-! ### Lexicographic helpers -/

theorem SeqLexLT.append_right (h : SeqLexLT s u) (v : List TSOrd) : SeqLexLT s (u ++ v) := by
  unfold SeqLexLT at *
  induction h with
  | nil => exact .nil
  | cons _ ih => exact .cons ih
  | rel h => exact .rel h

theorem SeqLexLT.of_prefix (s : List TSOrd) (h : v ≠ []) : SeqLexLT s (s ++ v) := by
  unfold SeqLexLT
  induction s with
  | nil =>
    cases v with
    | nil => exact absurd rfl h
    | cons x v => exact .nil
  | cons a s ih => exact .cons ih

theorem SeqLexLT.mid (s : List TSOrd) (h : x < y) (v w : List TSOrd) :
    SeqLexLT (s ++ x :: v) (s ++ y :: w) := by
  unfold SeqLexLT
  induction s with
  | nil => exact .rel h
  | cons a s ih => exact .cons ih

theorem SeqLexLT.cons_lt (h : x < y) (v w : List TSOrd) : SeqLexLT (x :: v) (y :: w) := .rel h

/-! ### Epsilon facts -/

private theorem epsMult (e : IsEps a) : IsMultPrincipal a := by
  have p := isPrincipal_mul_omega0_opow_opow a
  unfold IsEps at e
  rw [e, e] at p
  exact ⟨p, one_lt_of_eps e⟩

private theorem epsP (e : IsEps x) : IsAddPrincipal x :=
  ⟨principal_of_eps e, ne_of_gt (zero_lt_one.trans (one_lt_of_eps e))⟩

/-- No epsilon number lies in `(τ, τ^ω]`. -/
theorem pow_omega_lt_eps (ht : IsE1 t) (e : IsEps x) (l : t < x) : t ^ ω < x := by
  rcases ht with rfl | h
  · rw [one_opow]; exact one_lt_of_eps e
  · have M := epsMult e
    have wx : ω < x := by
      have k := (opow_lt_opow_iff_right one_lt_omega0).mpr (one_lt_of_eps e)
      rw [opow_one] at k
      unfold IsEps at e
      rwa [e] at k
    have k : t * ω < x := M.1 l wx
    calc t ^ ω = (ω ^ t) ^ ω := by rw [h]
      _ = ω ^ (t * ω) := by rw [← opow_mul]
      _ < ω ^ x := (opow_lt_opow_iff_right one_lt_omega0).mpr k
      _ = x := e

/-! ### The µ-parent of a multiplicative principal -/

/-- The µ-parent `loc_{tsIndex}` of `α ∈ M ∩ (τ, τ^∞)` (when `tsIndex ≠ 0`) is an epsilon
number in `(τ, α)` with `α ≤ µτ` of it. -/
theorem tsIndex_parent (ht : IsE1 t) (pa : IsAddPrincipal a) (l : t < a) (u : a < infOp t)
    (k : tsIndex t a ≠ 0) :
    let p := loc (baseΩ t) a (tsIndex t a)
    tsIndex t a < locLen (baseΩ t) a ∧ a ≤ muBase t p ∧ p < a ∧ IsEps p ∧ t < p := by
  have L := baseLadder ht
  have A := isTheta0_of_lt_oneInf L pa.1 (by rw [baseΩ_zero]; exact l.le) u
  have spec : tsIndex t a = 0 ∨ (tsIndex t a < locLen (baseΩ t) a ∧
      a ≤ muBase t (loc (baseΩ t) a (tsIndex t a))) :=
    Nat.findGreatest_spec (P := fun j => j = 0 ∨ (j < locLen (baseΩ t) a ∧
      a ≤ muBase t (loc (baseΩ t) a j))) (Nat.zero_le _) (.inl rfl)
  obtain ⟨hl, c⟩ := spec.resolve_left k
  have lt := loc_lt_of_lt_locLen L A hl
  have pos1 := Nat.one_le_iff_ne_zero.mpr k
  have dd := lvl_loc_lt L A pos1 hl
  obtain ⟨e', gt⟩ := eps_of_argD_ne_zero L (loc_isTheta0 L A pos1) (ne_of_gt (zero_le.trans_lt dd))
  rw [baseΩ_zero] at gt
  exact ⟨hl, c, lt, e', gt⟩

/-- `M ∩ (τ, τ^ω]` has trivial tracking sequences (it is `{τ^ω}` for `τ ∈ E`, empty for `τ = 1`). -/
theorem tsBase_mult_small (ht : IsE1 t) (pa : IsAddPrincipal a) (ma : IsMultPrincipal a)
    (l : t < a) (k : a ≤ t ^ ω) (u : a < infOp t) : tsBase t a = [a] := by
  rw [tsBase_mult ht ma l u, tsMult, dif_neg]
  rintro ⟨z, _⟩
  obtain ⟨_, _, lt, e, gt⟩ := tsIndex_parent ht pa l u z
  exact lt_asymm (lt.trans_le k) (pow_omega_lt_eps ht e gt)

/-- Laminarity of µ-parents: for `π ∈ E ∩ (τ, α)`, `α ∈ M`, `α ≤ µτ_π`, the sequence
`tsτ(π)` is a proper prefix of `tsτ(α)`, and the remaining entries are `≤ α`. -/
theorem tsBase_prefix_of_mu (ht : IsE1 t) (e : IsEps x) (l : t < x) :
    ∀ a, x < a → IsAddPrincipal a → IsMultPrincipal a → a < infOp t → a ≤ muBase t x →
    ∃ v, v ≠ [] ∧ tsBase t a = tsBase t x ++ v ∧ ∀ y ∈ v, y ≤ a := by
  intro a
  induction a using Ordinal.lt_wf.induction with
  | h a ih =>
  intro d pa ma u c
  have L := baseLadder ht
  have A := isTheta0_of_lt_oneInf L pa.1 (by rw [baseΩ_zero]; exact (l.trans d).le) u
  obtain ⟨i, hi, eq⟩ := List.mem_map.mp (muEdgeLoc_holds ht x a l e d pa u c)
  have hi' := Nat.le_of_lt_succ (List.mem_range.mp hi)
  have ne : i ≠ locLen (baseΩ t) a := by
    intro F; rw [F, loc_locLen L A] at eq; exact d.ne eq.symm
  have hil := hi'.lt_of_ne ne
  have i0 : i ≠ 0 := by intro z; rw [z, loc_zero, baseΩ_zero] at eq; exact l.ne eq
  have le : i ≤ tsIndex t a := by
    unfold tsIndex; exact Nat.le_findGreatest hi' (.inr ⟨hil, by rw [eq]; exact c⟩)
  have pos : tsIndex t a ≠ 0 := by omega
  obtain ⟨hl, _, lt, e', gt⟩ := tsIndex_parent ht pa (l.trans d) u pos
  have E : tsBase t a = tsBase t (loc (baseΩ t) a (tsIndex t a)) ++ [a] := by
    rw [tsBase_mult ht ma (l.trans d) u, tsMult, dif_pos ⟨pos, lt⟩,
      tsBase_mult ht (epsMult e') gt (lt.trans u)]
  rcases le.eq_or_lt with h | h
  · refine ⟨[a], by simp, ?_, by simp⟩
    rw [E, ← h, eq]
  · have xl : x < loc (baseΩ t) a (tsIndex t a) := by
      rw [← eq]; exact loc_strictMono L A h hl.le
    obtain ⟨v, vn, ve, vb⟩ := ih _ lt xl (epsP e') (epsMult e') (lt.trans u) (lt.le.trans c)
    refine ⟨v ++ [a], by simp, by rw [E, ve, List.append_assoc], fun y hy => ?_⟩
    rcases List.mem_append.mp hy with k | k
    · exact (vb y k).trans lt.le
    · rw [List.mem_singleton.mp k]

/-! ### Lemma 3.22 on `M ∪ [τ, τ^ω]` -/

/-- The part of `[τ, τ^∞) ∩ P` covered here: multiplicative principals and `[τ, τ^ω]`. -/
def MultOrSmall (t a : TSOrd) : Prop :=
  IsAddPrincipal a ∧ t ≤ a ∧ (IsMultPrincipal a ∨ a ≤ t ^ ω)

/-- Every `tsτ(α)` is lexicographically below any sequence headed by some `γ > α`. -/
theorem tsBase_lex_below (ht : IsE1 t) (pa : IsAddPrincipal a) (la : t ≤ a) (ua : a < infOp t)
    (d : a < g) (w : List TSOrd) : SeqLexLT (tsBase t a) (g :: w) := by
  obtain ⟨r, z, e, B, zl⟩ := tsBase_bounded ht pa la ua
  rw [e]
  cases r with
  | nil => exact .rel (zl.trans_lt d)
  | cons y r => exact .rel ((B y (by simp)).trans d)

/-- **Lemma 3.22** (3.15 of [17]) for `α < γ` in `M ∪ [τ, τ^ω]`, `γ < τ^∞`:
`tsτ(α) <lex tsτ(γ)`. Proof: strong induction on `γ` through its µ-parent. -/
theorem lemma_3_22_multOrSmall (ht : IsE1 t) :
    ∀ g, MultOrSmall t g → g < infOp t → ∀ a, MultOrSmall t a → a < g →
    SeqLexLT (tsBase t a) (tsBase t g) := by
  intro g
  induction g using Ordinal.lt_wf.induction with
  | h g ih =>
  intro hg u a ha d
  have ua := d.trans u
  by_cases m : IsMultPrincipal g ∧ t < g
  · rw [tsBase_mult ht m.1 m.2 u, tsMult]
    by_cases k : tsIndex t g ≠ 0 ∧ loc (baseΩ t) g (tsIndex t g) < g
    · rw [dif_pos k]
      obtain ⟨_, c, lt, e, gt⟩ := tsIndex_parent ht hg.1 m.2 u k.1
      rw [← tsBase_mult ht (epsMult e) gt (lt.trans u)]
      rcases lt_trichotomy a (loc (baseΩ t) g (tsIndex t g)) with h | h | h
      · exact (ih _ lt ⟨epsP e, gt.le, .inl (epsMult e)⟩ (lt.trans u) a ha h).append_right _
      · rw [← h]; exact SeqLexLT.of_prefix _ (by simp)
      · have am : IsMultPrincipal a :=
          ha.2.2.resolve_right (fun s => lt_asymm (h.trans_le s) (pow_omega_lt_eps ht e gt))
        obtain ⟨v, vn, ve, vb⟩ := tsBase_prefix_of_mu ht e gt a h ha.1 am ua (d.le.trans c)
        rw [ve]
        obtain ⟨y, v', rfl⟩ := List.exists_cons_of_ne_nil vn
        exact SeqLexLT.mid _ ((vb y (by simp)).trans_lt d) _ _
    · rw [dif_neg k]
      exact tsBase_lex_below ht ha.1 ha.2.1 ua d []
  · have gs := hg.2.2.resolve_left (fun k => m ⟨k, ha.2.1.trans_lt d⟩)
    rw [tsBase_small ht gs m]
    exact tsBase_lex_below ht ha.1 ha.2.1 ua d []

/-- Lemma 3.22 restricted to multiplicative principals. -/
theorem lemma_3_22_mult (ht : IsE1 t) (pa : IsAddPrincipal a) (pg : IsAddPrincipal g)
    (ma : IsMultPrincipal a) (mg : IsMultPrincipal g) (la : t ≤ a) (d : a < g)
    (u : g < infOp t) : SeqLexLT (tsBase t a) (tsBase t g) :=
  lemma_3_22_multOrSmall ht g ⟨pg, la.trans d.le, .inl mg⟩ u a ⟨pa, la, .inl ma⟩ d

#print axioms SeqLexLT.append_right
#print axioms SeqLexLT.of_prefix
#print axioms SeqLexLT.mid
#print axioms SeqLexLT.cons_lt
#print axioms pow_omega_lt_eps
#print axioms tsIndex_parent
#print axioms tsBase_lex_below
#print axioms tsBase_mult_small
#print axioms tsBase_prefix_of_mu
#print axioms lemma_3_22_multOrSmall
#print axioms lemma_3_22_mult
end LogicUnity.CrossRepo.Wilken2021
