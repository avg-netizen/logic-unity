import LogicUnity.CrossRepo.Wilken2021Thm336
/-!
# W19 — Skimming (Def. 3.33): the structural facts behind Def. 3.35 case 3

`sk_β(α) = (δ₁,…,δ_{l+1})` with `δ₁ = α` and `δ_{i+1} = µ_{δᵢ}·β` (the MNF of `µ_{δᵢ}` truncated
to factors `≥ β`), continued while `δᵢ ∈ E_{>δᵢ₋₁}` and `β ≤ µ_{δᵢ}`. Here:

* `trunc_*`: for `β ∈ M`, `β ≤ µ` gives `β ≤ µ·β ≤ µ < (µ·β)·β` (the truncation keeps at least
  one factor; the dropped part is `< β`).
* `skAt_induction`: induction along the recursion of W15's `skAt`.
* `skAt_tracking`: appended to a reference chain ending in `α`, `sk_β(α)` gives a tracking
  sequence (Def. 3.18). This is the TS-membership of case 3.
* `skAt_reject`: in the right-to-left scan of Def. 3.20.2.2, every `δ_{j+1}` (`j ≥ 1`) rejects
  `β`, because `δ_{j+1}·β > µ_{δⱼ}` ("`δⱼ·β₂ > µ_{δⱼ₋₁}`" in [59] Thm. 3.20 case 3).
* `skAt_last`: the last two entries `P, L` of `sk_β(α)` satisfy `L = µ_P·β` and
  `¬(L ∈ E_{>P} ∧ β ≤ µ_L)` (maximality of `sk`, which rules out Def. 3.20.2.1).
-/
open Ordinal
open scoped Classical
namespace LogicUnity.CrossRepo.Wilken2021

theorem epsP₁₉ {y : TSOrd} (e : IsEps y) : IsAddPrincipal y :=
  ⟨principal_of_eps e, ne_of_gt (zero_lt_one.trans (one_lt_of_eps e))⟩

theorem epsMult₁₉ {y : TSOrd} (e : IsEps y) : IsMultPrincipal y := by
  have p := isPrincipal_mul_omega0_opow_opow y
  unfold IsEps at e
  rw [e, e] at p
  exact ⟨p, one_lt_of_eps e⟩

theorem muBase_principal (t a : TSOrd) : IsAddPrincipal (muBase t a) :=
  ⟨muOp_isPrincipal, (opow_pos _ omega0_pos).ne'⟩

/-! ### Truncated MNF -/

/-- The factors kept by `truncMNF x b`. -/
noncomputable def truncList (x b : TSOrd) : List TSOrd :=
  (mnfFactors x).takeWhile fun y => decide (b ≤ y)

theorem truncMNF_eq (x b : TSOrd) : truncMNF x b = (truncList x b).prod := rfl

theorem inMNF_sublist {s r : List TSOrd} (h : InMNF s) (sub : r.Sublist s) : InMNF r :=
  ⟨h.1.sublist sub, fun y hy => h.2 y (sub.subset hy)⟩

theorem truncList_mnf (x b : TSOrd) : InMNF (truncList x b) :=
  inMNF_sublist (mnf_normal x) (List.takeWhile_sublist _)

theorem truncList_ge (x b : TSOrd) : ∀ y ∈ truncList x b, b ≤ y := by
  have aux : ∀ (l : List TSOrd) y, y ∈ l.takeWhile (fun z => decide (b ≤ z)) → b ≤ y := by
    intro l
    induction l with
    | nil => intro y hy; simp at hy
    | cons a l ih =>
      intro y hy
      by_cases h : b ≤ a
      · rw [List.takeWhile_cons_of_pos (by simpa using h)] at hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact h
        · exact ih y hy
      · rw [List.takeWhile_cons_of_neg (by simpa using h)] at hy
        simp at hy
  exact aux _

theorem prod_lt_mult {s : List TSOrd} {b : TSOrd} (hb : IsMultPrincipal b)
    (h : ∀ x ∈ s, x < b) : s.prod < b := by
  induction s with
  | nil => exact hb.2
  | cons a s ih =>
    have k : a * s.prod < b := hb.1 (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
    simpa using k

private theorem dropWhile_lt {b : TSOrd} : ∀ l : List TSOrd, l.Pairwise (· ≥ ·) →
    ∀ y ∈ l.dropWhile (fun z => decide (b ≤ z)), y < b := by
  intro l
  induction l with
  | nil => intro _ y hy; simp at hy
  | cons a l ih =>
    intro hp y hy
    by_cases h : b ≤ a
    · rw [List.dropWhile_cons_of_pos (by simpa using h)] at hy
      exact ih (List.pairwise_cons.mp hp).2 y hy
    · rw [List.dropWhile_cons_of_neg (by simpa using h)] at hy
      have ab := lt_of_not_ge h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ab
      · exact ((List.pairwise_cons.mp hp).1 y hy).trans_lt ab

private theorem one_le_prod {s : List TSOrd} (h : InMNF s) : 1 ≤ s.prod :=
  Order.one_le_iff_ne_zero.mpr (mnf_prod_principal h).2

theorem head_le_prod' {a : TSOrd} {s : List TSOrd} (h : InMNF (a :: s)) : a ≤ (a :: s).prod := by
  have hs := one_le_prod (inMNF_sublist h (List.sublist_cons_self a s))
  have k : a * 1 ≤ a * s.prod := mul_le_mul_of_nonneg_left hs zero_le
  simpa using k

/-- `µ = (µ·β)·r` with `r < β`. -/
theorem trunc_split {x b : TSOrd} (hx : IsAddPrincipal x) (hb : IsMultPrincipal b) :
    ∃ r, x = truncMNF x b * r ∧ r < b ∧ 1 ≤ r := by
  have e := List.takeWhile_append_dropWhile (p := fun y => decide (b ≤ y)) (l := mnfFactors x)
  have P := mnf_prod hx
  rw [← e, List.prod_append] at P
  have sub : ((mnfFactors x).dropWhile fun y => decide (b ≤ y)).Sublist (mnfFactors x) :=
    List.dropWhile_sublist _
  refine ⟨_, P.symm, prod_lt_mult hb (dropWhile_lt _ (mnf_normal x).1), ?_⟩
  exact one_le_prod (inMNF_sublist (mnf_normal x) sub)

theorem trunc_le_self {x b : TSOrd} (hx : IsAddPrincipal x) (hb : IsMultPrincipal b) :
    truncMNF x b ≤ x := by
  obtain ⟨r, e, _, r1⟩ := trunc_split hx hb
  have k : truncMNF x b * 1 ≤ truncMNF x b * r := mul_le_mul_of_nonneg_left r1 zero_le
  rw [mul_one, ← e] at k
  exact k

theorem trunc_principal (x b : TSOrd) : IsAddPrincipal (truncMNF x b) :=
  mnf_prod_principal (truncList_mnf x b)

/-- The truncation keeps at least one factor: `β ≤ µ·β`. -/
theorem le_trunc {x b : TSOrd} (hx : IsAddPrincipal x) (hb : IsMultPrincipal b) (h : b ≤ x) :
    b ≤ truncMNF x b := by
  rw [truncMNF_eq]
  cases k : truncList x b with
  | nil =>
    exfalso
    obtain ⟨r, e, rb, _⟩ := trunc_split hx hb
    rw [truncMNF_eq, k, List.prod_nil, one_mul] at e
    exact absurd (h.trans_eq e) (not_le.mpr rb)
  | cons y w =>
    have yb := truncList_ge x b y (by rw [k]; simp)
    have m := truncList_mnf x b
    rw [k] at m
    exact yb.trans (head_le_prod' m)

/-- The dropped part is `< β`: `µ < (µ·β)·β`. -/
theorem lt_trunc_mul {x b : TSOrd} (hx : IsAddPrincipal x) (hb : IsMultPrincipal b) :
    x < truncMNF x b * b := by
  obtain ⟨r, e, rb, _⟩ := trunc_split hx hb
  have t0 : 0 < truncMNF x b := pos_iff_ne_zero.mpr (trunc_principal x b).2
  have k := mul_lt_mul_of_pos_left rb t0
  rw [← e] at k
  exact k

theorem one_lt_trunc {x b : TSOrd} (hx : IsAddPrincipal x) (hb : IsMultPrincipal b) (h : b ≤ x) :
    1 < truncMNF x b := hb.2.trans_le (le_trunc hx hb h)

/-! ### The recursion of `skAt` -/

/-- The guard of W15's `skAt`. -/
def SkGuard (t b a : TSOrd) : Prop :=
  IsE1 t ∧ IsEps a ∧ t < a ∧ a < infOp t ∧ b ≤ muBase t a

variable {t b : TSOrd}

theorem SkGuard.mu_lt {a : TSOrd} (g : SkGuard t b a) : muBase t a < infOp t := by
  have k := (evalMuBounds g.1 g.2.1 g.2.2.1 g.2.2.2.1).2
  rwa [infOp_eq_of_mem_Ico g.1 (.inr g.2.1) g.2.2.1.le g.2.2.2.1] at k

theorem skimNext_le {a : TSOrd} (hb : IsMultPrincipal b) : skimNext t b a ≤ muBase t a :=
  trunc_le_self (muBase_principal t a) hb

theorem skAt_neg {a : TSOrd} (g : ¬ SkGuard t b a) : skAt t b a = [a] := by
  rw [skAt.eq_def]
  exact dif_neg g

theorem skAt_go {a : TSOrd} (g : SkGuard t b a) (k : IsEps (skimNext t b a) ∧ a < skimNext t b a) :
    skAt t b a = a :: skAt t b (skimNext t b a) := by
  unfold SkGuard at g
  rw [skAt.eq_def, dif_pos g]
  dsimp only
  rw [dif_pos k]

theorem skAt_stop {a : TSOrd} (g : SkGuard t b a)
    (k : ¬ (IsEps (skimNext t b a) ∧ a < skimNext t b a)) :
    skAt t b a = [a, skimNext t b a] := by
  unfold SkGuard at g
  rw [skAt.eq_def, dif_pos g]
  dsimp only
  rw [dif_neg k]

/-- Induction along the recursion of `skAt` (measure `arg0`, W15 `evalArgDrop`). -/
theorem skAt_induction (hb : IsMultPrincipal b) (P : TSOrd → Prop)
    (h0 : ∀ a, ¬ SkGuard t b a → P a)
    (h1 : ∀ a, SkGuard t b a → ¬ (IsEps (skimNext t b a) ∧ a < skimNext t b a) → P a)
    (h2 : ∀ a, SkGuard t b a → IsEps (skimNext t b a) → a < skimNext t b a →
      P (skimNext t b a) → P a) : ∀ a, P a := by
  suffices H : ∀ o a, arg0 (baseΩ t) a = o → P a from fun a => H _ a rfl
  intro o
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    intro a ha
    by_cases g : SkGuard t b a
    · by_cases k : IsEps (skimNext t b a) ∧ a < skimNext t b a
      · refine h2 a g k.1 k.2 (ih _ ?_ _ rfl)
        rw [← ha]
        exact evalArgDrop g.1 g.2.1 g.2.2.1 g.2.2.2.1 k.1 k.2 (skimNext_le hb)
      · exact h1 a g k
    · exact h0 a g

/-- One step of `sk`: the facts about `δ_{i+1} = µ_{δᵢ}·β`. -/
theorem skimNext_facts {a : TSOrd} (hb : IsMultPrincipal b) (g : SkGuard t b a) :
    IsAddPrincipal (skimNext t b a) ∧ 1 < skimNext t b a ∧ b ≤ skimNext t b a ∧
    skimNext t b a ≤ muBase t a ∧ skimNext t b a < infOp t ∧
    muBase t a < skimNext t b a * b := by
  have hμ := muBase_principal t a
  refine ⟨trunc_principal _ _, one_lt_trunc hμ hb g.2.2.2.2, le_trunc hμ hb g.2.2.2.2,
    skimNext_le hb, (skimNext_le hb).trans_lt g.mu_lt, lt_trunc_mul hμ hb⟩

/-! ### `sk` produces tracking sequences -/

theorem refEnd_tracking {c : List TSOrd} {a : TSOrd} (R : RefEnd t (c ++ [a]) a) :
    Tracking t (c ++ [a]) := by
  obtain ⟨_, ta, ea, au, _⟩ := R.facts
  rcases List.eq_nil_or_concat c with rfl | ⟨c', y, hc⟩
  · exact .single (epsP₁₉ ea) ta.le au
  · rw [List.concat_eq_append] at hc
    subst hc
    obtain ⟨e, R', _, _, _, ae⟩ := R.snoc_inv (by simp)
    exact .more R' (epsP₁₉ ea) (one_lt_of_eps ea) au ae

/-- **`sk_β(α)` continues a reference chain ending in `α` to a tracking sequence.** -/
theorem skAt_tracking (hb : IsMultPrincipal b) :
    ∀ a c, RefEnd t (c ++ [a]) a → Tracking t (c ++ skAt t b a) := by
  refine skAt_induction (t := t) hb (fun a => ∀ c, RefEnd t (c ++ [a]) a → Tracking t (c ++ skAt t b a))
    ?_ ?_ ?_
  · intro a g c R
    rw [skAt_neg g]
    exact refEnd_tracking R
  · intro a g k c R
    rw [skAt_stop g k]
    obtain ⟨px, x1, _, xm, xu, _⟩ := skimNext_facts hb g
    have T := Tracking.more R px x1 xu xm
    simpa using T
  · intro a g ex ax ih c R
    rw [skAt_go g ⟨ex, ax⟩]
    obtain ⟨_, _, _, xm, xu, _⟩ := skimNext_facts hb g
    have R' := RefEnd.step R ax ex xu xm
    have T := ih (c ++ [a]) R'
    simpa using T

/-! ### `sk` in the scan of Def. 3.20.2.2 -/

theorem tsInsertRev_cons_cons (t b x y : TSOrd) (r : List TSOrd) :
    tsInsertRev t b (x :: y :: r) =
      if (tsCandidate x b).headD 0 ≤ muBase t y then (y :: r).reverse ++ tsCandidate x b
      else tsInsertRev t b (y :: r) := rfl

theorem tsCandidate_ge {x b : TSOrd} (h : b ≤ x) : tsCandidate x b = [x * b] := by
  unfold tsCandidate; rw [if_neg (not_lt.mpr h)]

/-- **Every later entry of `sk_β(α)` rejects `β`** in the scan of Def. 3.20.2.2. -/
theorem skAt_reject (hb : IsMultPrincipal b) :
    ∀ a crev, tsInsertRev t b ((skAt t b a).reverse ++ crev) = tsInsertRev t b (a :: crev) := by
  have rej : ∀ a crev, SkGuard t b a →
      tsInsertRev t b (skimNext t b a :: a :: crev) = tsInsertRev t b (a :: crev) := by
    intro a crev g
    obtain ⟨_, _, bx, _, _, lt⟩ := skimNext_facts hb g
    rw [tsInsertRev_cons_cons, tsCandidate_ge bx, if_neg]
    simpa using lt
  refine skAt_induction (t := t) hb
    (fun a => ∀ crev, tsInsertRev t b ((skAt t b a).reverse ++ crev) =
      tsInsertRev t b (a :: crev)) ?_ ?_ ?_
  · intro a g crev
    rw [skAt_neg g]; rfl
  · intro a g k crev
    rw [skAt_stop g k]
    simpa using rej a crev g
  · intro a g ex ax ih crev
    rw [skAt_go g ⟨ex, ax⟩, List.reverse_cons, List.append_assoc, List.singleton_append,
      ih (a :: crev)]
    exact rej a crev g

/-- **The end of `sk_β(α)`**: its last two entries `P, L` have `L = µ_P·β`, `β ≤ µ_P`, and
`¬(L ∈ E_{>P} ∧ β ≤ µ_L)` — `sk` is maximal. -/
theorem skAt_last (hb : IsMultPrincipal b) : ∀ a, SkGuard t b a →
    ∃ L P r, (skAt t b a).reverse = L :: P :: r ∧ L = skimNext t b P ∧ SkGuard t b P ∧
      ¬ (IsEps L ∧ P < L ∧ b ≤ muBase t L) := by
  refine skAt_induction (t := t) hb (fun a => SkGuard t b a →
    ∃ L P r, (skAt t b a).reverse = L :: P :: r ∧ L = skimNext t b P ∧ SkGuard t b P ∧
      ¬ (IsEps L ∧ P < L ∧ b ≤ muBase t L)) ?_ ?_ ?_
  · intro a g g'; exact absurd g' g
  · intro a g k _
    rw [skAt_stop g k]
    exact ⟨_, a, [], rfl, rfl, g, fun h => k ⟨h.1, h.2.1⟩⟩
  · intro a g ex ax ih _
    rw [skAt_go g ⟨ex, ax⟩]
    by_cases g' : SkGuard t b (skimNext t b a)
    · obtain ⟨L, P, r, e, hL, gP, nm⟩ := ih g'
      exact ⟨L, P, r ++ [a], by rw [List.reverse_cons, e]; rfl, hL, gP, nm⟩
    · rw [skAt_neg g']
      refine ⟨_, a, [], rfl, rfl, g, fun h => g' ⟨g.1, ex, g.2.2.1.trans ax, ?_, h.2.2⟩⟩
      exact (skimNext_facts hb g).2.2.2.2.1

theorem skAt_ne_single {a : TSOrd} (hb : IsMultPrincipal b) (g : SkGuard t b a) :
    ∃ w, skAt t b a = a :: w ∧ w ≠ [] := by
  obtain ⟨w, hw⟩ := skAt_head t b a
  obtain ⟨L, P, r, e, _⟩ := skAt_last hb a g
  refine ⟨w, hw, ?_⟩
  rintro rfl
  rw [hw] at e
  simp at e

#print axioms epsP₁₉
#print axioms epsMult₁₉
#print axioms muBase_principal
#print axioms truncMNF_eq
#print axioms inMNF_sublist
#print axioms truncList_mnf
#print axioms truncList_ge
#print axioms prod_lt_mult
#print axioms head_le_prod'
#print axioms trunc_split
#print axioms trunc_le_self
#print axioms trunc_principal
#print axioms le_trunc
#print axioms lt_trunc_mul
#print axioms one_lt_trunc
#print axioms SkGuard.mu_lt
#print axioms skimNext_le
#print axioms skAt_neg
#print axioms skAt_go
#print axioms skAt_stop
#print axioms skAt_induction
#print axioms skimNext_facts
#print axioms refEnd_tracking
#print axioms skAt_tracking
#print axioms tsInsertRev_cons_cons
#print axioms tsCandidate_ge
#print axioms skAt_reject
#print axioms skAt_last
#print axioms skAt_ne_single
end LogicUnity.CrossRepo.Wilken2021
