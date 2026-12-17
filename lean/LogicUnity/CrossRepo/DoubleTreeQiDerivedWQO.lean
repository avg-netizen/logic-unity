import LogicUnity.CrossRepo.DoubleTreeQiDiagrams
import LogicUnity.CrossRepo.RnRespectingForestWQO
import R1Calculator

/-!
# DOUBLETREE: Unit-Width `Raw.E` Obstruction, Derived Preorder Double-Forests,
and Carlson Covering-WQO Transfer on Actual Qi Computations

Advances `ROADMAP.md` Queue target `DOUBLETREE` (components 5, 8, 10), directly
continuing `DoubleTreeQiDiagrams` (A-R1458).

## Main results (all Lean-checked, zero `sorry`, zero `native_decide`, standard axioms only)

1. **Unit-width obstruction under actual Qi `Raw.E` transitions (Section 1):**
   - `estep_width_doubles`: for every `q : Pat` and anchor `1 ≤ a ≤ q.length`, whenever
     `Raw.Estep a q = some q₁`, the copy width doubles:
     `q₁.length + 1 - a = 2 * (q.length + 1 - a) ≥ 2`.
   - `eiter_width_pow`: by induction on `m`, `Raw.Eiter a m q = some qₘ` has copy width
     `2 ^ m * (q.length + 1 - a)`.
   - `P_lim_valid_limit_E2`: on the minimal valid limit pattern
     `P_lim = [([0,1,2], 1), ([0,1,2,3], 1), ([0,1,2,3,4], 2), ([0,1,2,3,4,5], 3)]`,
     `Raw.case P_lim = .limit`, `Raw.E P_lim 2` succeeds, step 1 has unit width `1`, and
     step 2 has width `2`. Thus **no** fragment containing `P_lim` and closed under
     `Raw.E · 2` can restrict copies to unit width (`no_unitWidth_E_closed_fragment`).

2. **General gap-respecting double-forest construction (Section 2):**
   - For any forest `R₁` (`IsForest R₁`) and any level map `lvl : α → ℕ`, Carlson's gap
     relation `GapRel R₁ lvl x y` (`x = y ∨ (R₁ x y ∧ ∀ z, R₁ x z → R₁ z y → z ≠ x → lvl x < lvl z)`)
     unconditionally satisfies `IsForest`, `GapRel R₁ lvl ⊆ R₁`, and `Respects R₁ (GapRel R₁ lvl)`
     (`gapRel_isForest`, `gapRel_sub`, `gapRel_respects`).
   - Whenever `R₁` on `ℕ` is also `IsIncreasing` and `IsConvex`, `(R₁, GapRel R₁ lvl)`
     satisfies all six laws of `IsOrderedDoubleForest` (`gapRel_isOrderedDoubleForest`).

3. **DFS-preorder derived points for arbitrary multi-pin `CopyHistory` (Section 3):**
   - Given ANY `CopyHistory h` (including multi-pin copies such as `step_cross` from
     `P_cross`), any pin bound `M : ℕ`, and any level tagging `lvl : ℕ → Fin k`,
     `buildForest h M lvl : List (QTree k)` extracts the exact rooted copy-ancestry forest
     on `{0, ..., M}` in DFS preorder.
   - `buildForest_pins_length`, `buildForest_pins_nodup`, `mem_buildForest_pins_iff`:
     the derived preorder list `derivedPins h M lvl` has length `M + 1`, has no duplicates,
     and contains every pin `j ≤ M` exactly once.
   - `derived_isOrderedDoubleForest`: on the derived points `0, ..., M`, the transported
     copy-ancestry relation `DerivedR1 h M lvl` and its gap-respecting refinement
     `DerivedR2 h M lvl` satisfy **all six** laws of `IsOrderedDoubleForest` (including
     `IsIncreasing`, `IsConvex`, and `NonCrossing`, even on `P_cross` where raw pin order
     failed!).

4. **Carlson covering-WQO transfer to derived Qi computation diagrams (Section 4):**
   - `DoubleCover D₁ D₂`: strict order-preserving embedding on derived points preserving
     `DerivedR1`, `DerivedR2`, and transition levels `lvl`.
   - `gForest_emb_implies_doubleCover`: every `List.SublistForall₂ (GEmb Empty.elim)`
     embedding of the forgotten `GTree k Empty` forests induces a `DoubleCover`.
   - `derivedQi_wqo`: for every `k : ℕ`, ALL derived Qi computation double-forests
     `DerivedQiDiagram k` (arbitrary multi-pin `CopyHistory` + `Fin k` level tags, in
     particular `E`/`M`-tagged histories at `k = 2`) are **well-quasi-ordered** under
     `DoubleCover`, transferred directly from `RnRespectingForestWQO.gForest_wqo`.

5. **Concrete instantiation on `P_cross` (`E`/`M`-tagged history) and `< ε₀` `R1Calculator`
   checks (`by decide`) (Section 5).**
-/

namespace LogicUnity.CrossRepo.DoubleTreeQiDerivedWQO

open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.DoubleTreeQiDiagrams
open LogicUnity.CrossRepo.RnRespectingForestWQO
open LogicUnity.CrossRepo.RnKruskalCover

/-! ### 1. Exact Unit-Width Obstruction under Actual Qi `Raw.E` Computation -/

private theorem optMap_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : optMap f xs = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp [optMap] at h
    subst h; rfl
  | cons x xs ih =>
    simp only [optMap] at h
    cases hx : f x <;> cases hxs : optMap f xs <;> simp [hx, hxs] at h
    subst h
    simp [ih hxs]

/-- Exact length growth of one `Raw.Estep a q` transition when `1 ≤ a ≤ q.length` and `2 ≤ q.length`:
the copy width is `w = q.length + 1 - a`, and the resulting pattern has length `q.length + w`. -/
theorem estep_length {q q₁ : Pat} {a : ℕ} (hq : 2 ≤ q.length) (ha1 : 1 ≤ a) (ha2 : a ≤ q.length)
    (hstep : Estep a q = some q₁) :
    q₁.length = q.length + (q.length + 1 - a) := by
  unfold Estep copied copiedWith at hstep
  have hlen_ne : (q ++ [([a, q.length + 1, q.length + 2], 1)]).length ≠ 2 := by
    simp; omega
  have hlast : (q ++ [([a, q.length + 1, q.length + 2], 1)]).getLast? =
      some ([a, q.length + 1, q.length + 2], 1) := by
    simp
  rw [if_neg hlen_ne, hlast] at hstep
  dsimp only at hstep
  have hfe3 : fromEnd [a, q.length + 1, q.length + 2] (1 + 2) = a := by
    simp [fromEnd]
  have hfe2 : fromEnd [a, q.length + 1, q.length + 2] (1 + 1) = q.length + 1 := by
    simp [fromEnd]
  have hcond : ¬ (([a, q.length + 1, q.length + 2] : Row).length < 1 + 2 ∨
      fromEnd [a, q.length + 1, q.length + 2] (1 + 2) < 1) := by
    rw [hfe3]; simp; omega
  rw [if_neg hcond, hfe3, hfe2] at hstep
  cases hopt : optMap (fun r : Row × ℕ =>
      (ap r.1 [a, q.length + 1, q.length + 2] 1).map (fun s => (s, r.2)))
      (((q ++ [([a, q.length + 1, q.length + 2], 1)]).drop (a - 1)).take (q.length + 1 - a)) with
  | none => rw [hopt] at hstep; simp at hstep
  | some ys =>
    rw [hopt] at hstep
    simp only [Option.map_some, Option.some.injEq] at hstep
    subst hstep
    have hys := optMap_length hopt
    have hdrop : (q ++ [([a, q.length + 1, q.length + 2], 1)]).dropLast = q := by
      simp [List.dropLast_append_of_ne_nil]
    rw [hdrop, List.length_append, hys, List.length_take, List.length_drop,
      List.length_append, List.length_singleton]
    omega

/-- **Width-doubling law for `Raw.Estep`:** every successful `Estep a q` (with `2 ≤ q.length`
and `1 ≤ a ≤ q.length`) doubles the copy width `q.length + 1 - a`. In particular, the next
`Estep` always has width `≥ 2` and is NEVER unit-width. -/
theorem estep_width_doubles {q q₁ : Pat} {a : ℕ} (hq : 2 ≤ q.length) (ha1 : 1 ≤ a) (ha2 : a ≤ q.length)
    (hstep : Estep a q = some q₁) :
    q₁.length + 1 - a = 2 * (q.length + 1 - a) ∧ 2 ≤ q₁.length + 1 - a := by
  have hlen := estep_length hq ha1 ha2 hstep
  omega

/-- Exact exponential width law for `Raw.Eiter a m q`: after `m` steps of `Estep`,
the copy width is `2 ^ m * (q.length + 1 - a)`. -/
theorem eiter_width_pow {a : ℕ} (ha1 : 1 ≤ a) :
    ∀ (m : ℕ) {q qₘ : Pat}, 2 ≤ q.length → a ≤ q.length → Eiter a m q = some qₘ →
      qₘ.length + 1 - a = 2 ^ m * (q.length + 1 - a) := by
  intro m
  induction m with
  | zero =>
    intro q q₀ _ _ h
    simp [Eiter] at h
    subst h; simp
  | succ m ih =>
    intro q qₘ hq ha2 h
    simp only [Eiter] at h
    cases h1 : Estep a q with
    | none => rw [h1] at h; simp at h
    | some q₁ =>
      rw [h1] at h
      simp only [Option.bind_some] at h
      have hlen1 := estep_length hq ha1 ha2 h1
      have hq1 : 2 ≤ q₁.length := by omega
      have ha1' : a ≤ q₁.length := by omega
      have hrec := ih hq1 ha1' h
      rw [hrec, hlen1, pow_succ]
      have hdbl : q.length + (q.length + 1 - a) + 1 - a = 2 * (q.length + 1 - a) := by omega
      rw [hdbl, Nat.mul_assoc]

/-- Minimal valid limit pattern `P_lim` (length 4, `fromEnd t 3 = 3 = P_lim.dropLast.length`). -/
def P_lim : Pat :=
  [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3)]

theorem P_lim_case_limit : LogicUnity.TrackA.Raw.case P_lim = Case.limit := by decide

theorem P_lim_E_two_exists : ∃ q₂ : Pat, LogicUnity.TrackA.Raw.E P_lim 2 = some q₂ ∧ q₂.length = 6 := by
  refine ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
    ([0, 1, 2, 4, 5], 2), ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 6, 7], 2)], ?_, rfl⟩
  decide

/-- **No non-trivial `Raw.E`-closed fragment has unit-width copies:** on `P_lim`,
step 1 of `Raw.E P_lim 2` has unit width `1`, while step 2 has width `2` (non-unit). -/
theorem no_unitWidth_E_closed_fragment :
    ∃ (q₀ q₁ q₂ : Pat),
      q₀ = P_lim.dropLast ∧
      Estep 3 q₀ = some q₁ ∧
      Estep 3 q₁ = some q₂ ∧
      q₀.length + 1 - 3 = 1 ∧
      q₁.length + 1 - 3 = 2 := by
  have h1 : ∃ q₁, Estep 3 P_lim.dropLast = some q₁ := by
    refine ⟨[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 4, 5], 2)], ?_⟩
    decide
  obtain ⟨q₁, hq1⟩ := h1
  have h2 : ∃ q₂, Estep 3 q₁ = some q₂ := by
    obtain ⟨q₂, hE2, _⟩ := P_lim_E_two_exists
    simp only [LogicUnity.TrackA.Raw.E, P_lim, List.getLast?_cons,
      fromEnd, Eiter, Option.bind] at hE2
    change (match Estep 3 P_lim.dropLast with | none => none | some x => Estep 3 x) = some q₂ at hE2
    rw [hq1] at hE2
    exact ⟨q₂, hE2⟩
  obtain ⟨q₂, hq2⟩ := h2
  have hlen0 : P_lim.dropLast.length = 3 := by decide
  have hdbl := estep_width_doubles (a := 3) (by omega) (by decide) (by omega) hq1
  exact ⟨P_lim.dropLast, q₁, q₂, rfl, hq1, hq2, by omega, by omega⟩

/-! ### 2. General Gap-Respecting Double-Forest Construction -/

/-- Carlson's gap-condition refinement of a forest `R₁` with respect to a level function `lvl`:
`x` is `R₂`-below `y` iff `x = y`, or `R₁ x y` and every `z ≠ x` on the `R₁`-chain from `x` to `y`
has strictly higher level than `x`. -/
def GapRel {α : Type*} (R₁ : α → α → Prop) (lvl : α → ℕ) (x y : α) : Prop :=
  x = y ∨ (R₁ x y ∧ ∀ z, R₁ x z → R₁ z y → z ≠ x → lvl x < lvl z)

theorem gapRel_sub {α : Type*} {R₁ : α → α → Prop} (hf : IsForest R₁) {lvl : α → ℕ}
    {x y : α} (h : GapRel R₁ lvl x y) : R₁ x y := by
  rcases h with rfl | ⟨hxy, _⟩
  · exact hf.refl x
  · exact hxy

theorem gapRel_respects {α : Type*} {R₁ : α → α → Prop} (hf : IsForest R₁) {lvl : α → ℕ} :
    Respects R₁ (GapRel R₁ lvl) := by
  intro a b c hab hbc hac
  by_cases heq : a = b
  · exact Or.inl heq
  · rcases hac with rfl | ⟨_, hgap⟩
    · exact Or.inl (hf.antisymm hab hbc)
    · refine Or.inr ⟨hab, fun z haz hzb hza => ?_⟩
      exact hgap z haz (hf.trans hzb hbc) hza

theorem gapRel_isForest {α : Type*} {R₁ : α → α → Prop} (hf : IsForest R₁) (lvl : α → ℕ) :
    IsForest (GapRel R₁ lvl) where
  refl x := Or.inl rfl
  trans := by
    intro a b c hab hbc
    rcases hab with rfl | ⟨hab1, hgap1⟩
    · exact hbc
    · rcases hbc with rfl | ⟨hbc1, hgap2⟩
      · exact Or.inr ⟨hab1, hgap1⟩
      · refine Or.inr ⟨hf.trans hab1 hbc1, fun z haz hzc hza => ?_⟩
        by_cases hba : b = a
        · subst hba; exact hgap2 z haz hzc hza
        · rcases hf.bwd_linear hbc1 hzc with hbz | hzb
          · by_cases hzb' : z = b
            · subst hzb'; exact hgap1 z hab1 (hf.refl z) hba
            · exact lt_trans (hgap1 b hab1 (hf.refl b) hba) (hgap2 z hbz hzc hzb')
          · exact hgap1 z haz hzb hza
  antisymm := by
    intro a b hab hba
    exact hf.antisymm (gapRel_sub hf hab) (gapRel_sub hf hba)
  bwd_linear := by
    intro a b c hac hbc
    rcases hf.bwd_linear (gapRel_sub hf hac) (gapRel_sub hf hbc) with hab | hba
    · exact Or.inl (gapRel_respects hf hab (gapRel_sub hf hbc) hac)
    · exact Or.inr (gapRel_respects hf hba (gapRel_sub hf hac) hbc)

/-- Any increasing, convex forest `R₁` on `ℕ` paired with `GapRel R₁ lvl` satisfies all six
laws of `IsOrderedDoubleForest`. -/
theorem gapRel_isOrderedDoubleForest {R₁ : ℕ → ℕ → Prop} (hf : IsForest R₁)
    (hinc : IsIncreasing R₁) (hconv : IsConvex R₁) (lvl : ℕ → ℕ) :
    IsOrderedDoubleForest R₁ (GapRel R₁ lvl) where
  forest₁ := hf
  forest₂ := gapRel_isForest hf lvl
  sub := fun h => gapRel_sub hf h
  respects := gapRel_respects hf
  inc₁ := hinc
  convex₁ := hconv

/-! ### 3. DFS-Preorder Derived Points for Arbitrary Multi-Pin `CopyHistory` -/

/-- A rooted tree whose nodes carry an original Qi pin index and a transition level in `Fin k`. -/
inductive QTree (k : ℕ) where
  | node (pin : ℕ) (lvl : Fin k) (cs : List (QTree k))

/-- Preorder list of original pins in a `QTree`. -/
def QTree.pins {k : ℕ} : QTree k → List ℕ
  | .node p _ cs => p :: (cs.map QTree.pins).flatten

/-- Preorder list of level tags in a `QTree`. -/
def QTree.lvls {k : ℕ} : QTree k → List (Fin k)
  | .node _ l cs => l :: (cs.map QTree.lvls).flatten

/-- Forget original pin numbers to obtain a `GTree k Empty` for Carlson's Kruskal WQO. -/
def QTree.toGTree {k : ℕ} : QTree k → GTree k Empty
  | .node _ l cs => .node l (cs.map QTree.toGTree)

/-- Preorder pin list of a forest of `QTree`s. -/
def qForestPins {k : ℕ} (F : List (QTree k)) : List ℕ :=
  (F.map QTree.pins).flatten

@[simp] theorem qForestPins_nil {k : ℕ} : qForestPins ([] : List (QTree k)) = [] := rfl
@[simp] theorem qForestPins_cons {k : ℕ} (t : QTree k) (ts : List (QTree k)) :
    qForestPins (t :: ts) = t.pins ++ qForestPins ts := rfl

@[simp] private theorem qTree_pins_length {k : ℕ} (r : ℕ) (l : Fin k) (cs : List (QTree k)) :
    (QTree.node r l cs).pins.length = (qForestPins cs).length + 1 := by
  simp [QTree.pins, qForestPins]

@[simp] private theorem qTree_pins_zero {k : ℕ} (r : ℕ) (l : Fin k) (cs : List (QTree k))
    (h : 0 < (QTree.node r l cs).pins.length) :
    (QTree.node r l cs).pins[0] = r := by
  simp [QTree.pins]

@[simp] private theorem qTree_pins_succ {k : ℕ} (r : ℕ) (l : Fin k) (cs : List (QTree k))
    (i : ℕ) (h : i + 1 < (QTree.node r l cs).pins.length) :
    (QTree.node r l cs).pins[i + 1] = (qForestPins cs)[i]'(by simp at h; omega) := by
  simp [QTree.pins, qForestPins]

/-- Forget original pin numbers on a forest to obtain a `List (GTree k Empty)`. -/
def qForestToGForest {k : ℕ} (F : List (QTree k)) : List (GTree k Empty) :=
  F.map QTree.toGTree

private theorem map_attach_val {α β : Type*} (l : List α) (f : α → β) :
    l.attach.map (fun x => f x.1) = l.map f := by
  induction l with
  | nil => rfl
  | cons a as ih => simp

/-- Immediate children of pin `r` in `{0, ..., M}` under `histParent h`. -/
def childrenOf (h : CopyHistory) (M r : ℕ) : List ℕ :=
  (List.range (M + 1)).filter (fun j => histParent h j == some r)

/-- Roots in `{0, ..., M}` under `histParent h` (pins with no copy-parent). -/
def rootsOf (h : CopyHistory) (M : ℕ) : List ℕ :=
  (List.range (M + 1)).filter (fun j => (histParent h j).isNone)

theorem mem_childrenOf_iff {h : CopyHistory} {M r j : ℕ} :
    j ∈ childrenOf h M r ↔ j ≤ M ∧ histParent h j = some r := by
  simp [childrenOf]

theorem mem_rootsOf_iff {h : CopyHistory} {M r : ℕ} :
    r ∈ rootsOf h M ↔ r ≤ M ∧ histParent h r = none := by
  simp [rootsOf, Option.isNone_iff_eq_none]

theorem childrenOf_gt {h : CopyHistory} {M r j : ℕ} (hj : j ∈ childrenOf h M r) :
    r < j ∧ j ≤ M := by
  obtain ⟨hM, hp⟩ := mem_childrenOf_iff.mp hj
  exact ⟨histParent_lt hp, hM⟩

/-- Well-founded construction of the `CopyAnc h` subtree rooted at `r` inside `{0, ..., M}`. -/
def buildTree (h : CopyHistory) (M : ℕ) {k : ℕ} (lvl : ℕ → Fin k) (r : ℕ) : QTree k :=
  .node r (lvl r)
    ((childrenOf h M r).attach.map fun ⟨c, hc⟩ =>
      have : M - c < M - r := by
        have ⟨hrc, hcM⟩ := childrenOf_gt hc
        omega
      buildTree h M lvl c)
termination_by M - r

/-- The full DFS-preorder copy-ancestry forest on `{0, ..., M}` for any `CopyHistory h`. -/
def buildForest (h : CopyHistory) (M : ℕ) {k : ℕ} (lvl : ℕ → Fin k) : List (QTree k) :=
  (rootsOf h M).map (buildTree h M lvl)

/-- Unfolding equation for `(buildTree h M lvl r).pins`. -/
theorem buildTree_pins (h : CopyHistory) (M : ℕ) {k : ℕ} (lvl : ℕ → Fin k) (r : ℕ) :
    (buildTree h M lvl r).pins =
      r :: ((childrenOf h M r).map fun c => (buildTree h M lvl c).pins).flatten := by
  rw [buildTree]
  simp only [QTree.pins, List.map_map]
  congr 2
  exact map_attach_val (childrenOf h M r) (fun c => (buildTree h M lvl c).pins)

/-- Every pin `j` in `(buildTree h M lvl r).pins` satisfies `j ≤ M ∧ CopyAnc h r j` (when `r ≤ M`),
and conversely. -/
theorem mem_buildTree_pins_iff {h : CopyHistory} {M k : ℕ} {lvl : ℕ → Fin k} :
    ∀ {r : ℕ}, r ≤ M → ∀ {j : ℕ}, j ∈ (buildTree h M lvl r).pins ↔ j ≤ M ∧ CopyAnc h r j := by
  intro r
  induction hr_wf : M - r using Nat.strong_induction_on generalizing r with
  | h d ih =>
    intro hrM j
    rw [buildTree_pins, List.mem_cons, List.mem_flatten]
    constructor
    · rintro (rfl | ⟨xs, hxs, hj⟩)
      · exact ⟨hrM, Relation.ReflTransGen.refl⟩
      · rw [List.mem_map] at hxs
        obtain ⟨c, hc, rfl⟩ := hxs
        have ⟨hrc, hcM⟩ := childrenOf_gt hc
        have ⟨hjM, hcj⟩ := (ih (M - c) (by omega) rfl hcM).mp hj
        have hpar : histParent h c = some r := (mem_childrenOf_iff.mp hc).2
        exact ⟨hjM, Relation.ReflTransGen.head hpar hcj⟩
    · rintro ⟨hjM, hanc⟩
      cases hanc.cases_head with
      | inl hreq => exact Or.inl hreq.symm
      | inr hstep =>
        obtain ⟨c, hrc, hcj⟩ := hstep
        have hcM : c ≤ M := le_trans (copyAnc_isIncreasing h hcj) hjM
        have hc_mem : c ∈ childrenOf h M r := mem_childrenOf_iff.mpr ⟨hcM, hrc⟩
        have hlt : r < c := histParent_lt hrc
        right
        refine ⟨(buildTree h M lvl c).pins, List.mem_map.mpr ⟨c, hc_mem, rfl⟩, ?_⟩
        exact (ih (M - c) (by omega) rfl hcM).mpr ⟨hjM, hcj⟩

/-- Every pin `j` has a root ancestor `r ≤ j` with `histParent h r = none` and `CopyAnc h r j`. -/
theorem exists_root_ancestor (h : CopyHistory) :
    ∀ j : ℕ, ∃ r : ℕ, histParent h r = none ∧ CopyAnc h r j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases hp : histParent h j with
    | none => exact ⟨j, hp, Relation.ReflTransGen.refl⟩
    | some p =>
      obtain ⟨r, hr, hrp⟩ := ih p (histParent_lt hp)
      exact ⟨r, hr, Relation.ReflTransGen.tail hrp hp⟩

/-- The root ancestor of `j` is unique. -/
theorem root_ancestor_unique {h : CopyHistory} {r₁ r₂ j : ℕ}
    (h1 : histParent h r₁ = none) (h2 : histParent h r₂ = none)
    (ha1 : CopyAnc h r₁ j) (ha2 : CopyAnc h r₂ j) : r₁ = r₂ := by
  rcases (copyAnc_isForest h).bwd_linear ha1 ha2 with h12 | h21
  · cases h12.cases_tail with
    | inl heq => exact heq.symm
    | inr hstep => obtain ⟨_, _, hp⟩ := hstep; rw [h2] at hp; cases hp
  · cases h21.cases_tail with
    | inl heq => exact heq
    | inr hstep => obtain ⟨_, _, hp⟩ := hstep; rw [h1] at hp; cases hp

/-- Distinct children of `r` have no `CopyAnc h` edges between their subtrees. -/
theorem children_disjoint_copyAnc {h : CopyHistory} {r c₁ c₂ x y : ℕ}
    (h1 : histParent h c₁ = some r) (h2 : histParent h c₂ = some r) (hne : c₁ ≠ c₂)
    (hx : CopyAnc h c₁ x) (hy : CopyAnc h c₂ y) : ¬ CopyAnc h x y := by
  intro hxy
  have hc1y : CopyAnc h c₁ y := (copyAnc_isForest h).trans hx hxy
  rcases (copyAnc_isForest h).bwd_linear hc1y hy with h12 | h21
  · cases h12.cases_tail with
    | inl heq => exact hne heq.symm
    | inr hstep =>
      obtain ⟨z, hc1z, hzc2⟩ := hstep
      rw [h2] at hzc2
      injection hzc2 with hzr
      subst hzr
      have hrc1 : r < c₁ := histParent_lt h1
      have hc1r : c₁ ≤ r := copyAnc_isIncreasing h hc1z
      omega
  · cases h21.cases_tail with
    | inl heq => exact hne heq
    | inr hstep =>
      obtain ⟨z, hc2z, hzc1⟩ := hstep
      rw [h1] at hzc1
      injection hzc1 with hzr
      subst hzr
      have hrc2 : r < c₂ := histParent_lt h2
      have hc2r : c₂ ≤ r := copyAnc_isIncreasing h hc2z
      omega

/-- Distinct roots have no `CopyAnc h` edges between their subtrees. -/
theorem roots_disjoint_copyAnc {h : CopyHistory} {r₁ r₂ x y : ℕ}
    (h1 : histParent h r₁ = none) (h2 : histParent h r₂ = none) (hne : r₁ ≠ r₂)
    (hx : CopyAnc h r₁ x) (hy : CopyAnc h r₂ y) : ¬ CopyAnc h x y := by
  intro hxy
  exact hne (root_ancestor_unique h1 h2 ((copyAnc_isForest h).trans hx hxy) hy)

/-- `Nodup` helper for flattening pairwise disjoint nodup lists. -/
private theorem nodup_flatten_of_pairwise {α : Type*} {L : List (List α)}
    (hnd : ∀ l ∈ L, l.Nodup)
    (hpw : L.Pairwise (fun l₁ l₂ => ∀ x ∈ l₁, x ∉ l₂)) : L.flatten.Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons l ls ih =>
    rw [List.flatten_cons, List.nodup_append]
    rw [List.pairwise_cons] at hpw
    refine ⟨hnd l (by simp), ih (fun a ha => hnd a (by simp [ha])) hpw.2, ?_⟩
    intro x hxl y hyfl hxy
    subst hxy
    rw [List.mem_flatten] at hyfl
    obtain ⟨m, hm, hxm⟩ := hyfl
    exact hpw.1 m hm x hxl hxm

theorem buildTree_pins_nodup {h : CopyHistory} {M k : ℕ} {lvl : ℕ → Fin k} :
    ∀ {r : ℕ}, r ≤ M → (buildTree h M lvl r).pins.Nodup := by
  intro r
  induction hr_wf : M - r using Nat.strong_induction_on generalizing r with
  | h d ih =>
    intro hrM
    rw [buildTree_pins, List.nodup_cons]
    constructor
    · intro hmem
      rw [List.mem_flatten] at hmem
      obtain ⟨xs, hxs, hrxs⟩ := hmem
      rw [List.mem_map] at hxs
      obtain ⟨c, hc, rfl⟩ := hxs
      have ⟨hrc, hcM⟩ := childrenOf_gt hc
      have hcr : CopyAnc h c r := ((mem_buildTree_pins_iff hcM).mp hrxs).2
      have := copyAnc_isIncreasing h hcr
      omega
    · apply nodup_flatten_of_pairwise
      · intro xs hxs
        rw [List.mem_map] at hxs
        obtain ⟨c, hc, rfl⟩ := hxs
        have ⟨hrc, hcM⟩ := childrenOf_gt hc
        exact ih (M - c) (by omega) rfl hcM
      · have hnd_ch : (childrenOf h M r).Nodup :=
          (List.nodup_range).filter _
        rw [List.pairwise_map]
        exact hnd_ch.pairwise_of_forall_ne (fun c₁ hc₁ c₂ hc₂ hne x hx₁ hx₂ => by
          have ⟨_, hc1M⟩ := childrenOf_gt hc₁
          have ⟨_, hc2M⟩ := childrenOf_gt hc₂
          have h1 := ((mem_buildTree_pins_iff hc1M).mp hx₁).2
          have h2 := ((mem_buildTree_pins_iff hc2M).mp hx₂).2
          exact children_disjoint_copyAnc (mem_childrenOf_iff.mp hc₁).2
            (mem_childrenOf_iff.mp hc₂).2 hne h1 h2 Relation.ReflTransGen.refl)

/-- Derived preorder pin list for `CopyHistory h` on `{0, ..., M}`. -/
def derivedPins (h : CopyHistory) (M : ℕ) {k : ℕ} (lvl : ℕ → Fin k) : List ℕ :=
  qForestPins (buildForest h M lvl)

/-- Every pin `j` appears in `derivedPins h M lvl` iff `j ≤ M`. -/
theorem mem_derivedPins_iff {h : CopyHistory} {M k : ℕ} {lvl : ℕ → Fin k} {j : ℕ} :
    j ∈ derivedPins h M lvl ↔ j ≤ M := by
  unfold derivedPins qForestPins buildForest
  rw [List.mem_flatten]
  constructor
  · rintro ⟨xs, hxs, hj⟩
    rw [List.mem_map] at hxs
    obtain ⟨t, ht, rfl⟩ := hxs
    rw [List.mem_map] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    exact ((mem_buildTree_pins_iff (mem_rootsOf_iff.mp hr).1).mp hj).1
  · intro hjM
    obtain ⟨r, hr_none, hrj⟩ := exists_root_ancestor h j
    have hrM : r ≤ M := le_trans (copyAnc_isIncreasing h hrj) hjM
    have hr_mem : r ∈ rootsOf h M := mem_rootsOf_iff.mpr ⟨hrM, hr_none⟩
    refine ⟨(buildTree h M lvl r).pins, ?_, (mem_buildTree_pins_iff hrM).mpr ⟨hjM, hrj⟩⟩
    rw [List.mem_map]
    exact ⟨buildTree h M lvl r, List.mem_map.mpr ⟨r, hr_mem, rfl⟩, rfl⟩

/-- `derivedPins h M lvl` has no duplicates. -/
theorem derivedPins_nodup (h : CopyHistory) (M : ℕ) {k : ℕ} (lvl : ℕ → Fin k) :
    (derivedPins h M lvl).Nodup := by
  unfold derivedPins qForestPins buildForest
  rw [List.map_map]
  apply nodup_flatten_of_pairwise
  · intro xs hxs
    rw [List.mem_map] at hxs
    obtain ⟨r, hr, rfl⟩ := hxs
    exact buildTree_pins_nodup (mem_rootsOf_iff.mp hr).1
  · have hnd_rt : (rootsOf h M).Nodup := (List.nodup_range).filter _
    rw [List.pairwise_map]
    exact hnd_rt.pairwise_of_forall_ne (fun r₁ hr₁ r₂ hr₂ hne x hx₁ hx₂ => by
      have h1 := ((mem_buildTree_pins_iff (mem_rootsOf_iff.mp hr₁).1).mp hx₁).2
      have h2 := ((mem_buildTree_pins_iff (mem_rootsOf_iff.mp hr₂).1).mp hx₂).2
      exact roots_disjoint_copyAnc (mem_rootsOf_iff.mp hr₁).2
        (mem_rootsOf_iff.mp hr₂).2 hne h1 h2 Relation.ReflTransGen.refl)

/-- `derivedPins h M lvl` has length `M + 1` (a permutation of `0, ..., M`). -/
theorem derivedPins_length (h : CopyHistory) (M : ℕ) {k : ℕ} (lvl : ℕ → Fin k) :
    (derivedPins h M lvl).length = M + 1 := by
  have hperm : (derivedPins h M lvl).Perm (List.range (M + 1)) := by
    refine (List.perm_ext_iff_of_nodup (derivedPins_nodup h M lvl) List.nodup_range).mpr ?_
    intro j
    rw [mem_derivedPins_iff, List.mem_range, Nat.lt_succ_iff]
  rw [hperm.length_eq, List.length_range]

/-- Helper: indexing into `L.flatten` splits into a unique block `l ∈ L`. -/
private theorem flatten_getElem_decomp {α : Type*} {L : List (List α)} {i : ℕ}
    (hi : i < L.flatten.length) :
    ∃ (b : ℕ) (hb : b < L.length) (off : ℕ) (hoff : off < L[b].length),
      i = ((L.take b).map List.length).sum + off ∧ L.flatten[i] = L[b][off] := by
  induction L generalizing i with
  | nil => simp at hi
  | cons l ls ih =>
    by_cases hil : i < l.length
    · refine ⟨0, by simp, i, hil, by simp, ?_⟩
      simp [List.getElem_append_left hil]
    · have hi' : i - l.length < ls.flatten.length := by
        simp only [List.flatten_cons, List.length_append] at hi; omega
      obtain ⟨b, hb, off, hoff, heq, hget⟩ := ih hi'
      refine ⟨b + 1, by simp [hb], off, hoff, ?_, ?_⟩
      · simp only [List.take_succ_cons, List.map_cons, List.sum_cons]; omega
      · simp only [List.flatten_cons, List.getElem_append_right (Nat.le_of_not_lt hil)]
        exact hget

/-- Helper: within `L.flatten`, if `L[b₁]` and `L[b₂]` are at block indices `b₁ < b₂`,
then every index in block `b₁` is strictly less than every index in block `b₂`. -/
private theorem flatten_block_lt {α : Type*} {L : List (List α)} {b₁ b₂ off₁ off₂ : ℕ}
    (hb₁ : b₁ < L.length) (hb₂ : b₂ < L.length) (h12 : b₁ < b₂)
    (ho₁ : off₁ < L[b₁].length) :
    ((L.take b₁).map List.length).sum + off₁ < ((L.take b₂).map List.length).sum + off₂ := by
  induction L generalizing b₁ b₂ with
  | nil => simp at hb₁
  | cons l ls ih =>
    cases b₁ with
    | zero =>
      cases b₂ with
      | zero => omega
      | succ b₂' =>
        simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add,
          List.take_succ_cons, List.map_cons, List.sum_cons]
        simp at ho₁
        omega
    | succ b₁' =>
      cases b₂ with
      | zero => omega
      | succ b₂' =>
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
        have := ih (by simp at hb₁; omega) (by simp at hb₂; omega) (by omega) ho₁
        omega

/-- Core preorder property for a list of pairwise `CopyAnc`-disjoint subtrees. -/
private theorem flatten_inc_and_convex {h : CopyHistory} {L : List (List ℕ)}
    (hdisj : L.Pairwise (fun l₁ l₂ => ∀ x ∈ l₁, ∀ y ∈ l₂, ¬ CopyAnc h x y ∧ ¬ CopyAnc h y x))
    (hsub : ∀ l ∈ L, ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      CopyAnc h l[i] l[j] →
        i ≤ j ∧ ∀ m, i ≤ m → m ≤ j → (hm : m < l.length) → CopyAnc h l[i] l[m]) :
    ∀ {i j : ℕ} (hi : i < L.flatten.length) (hj : j < L.flatten.length),
      CopyAnc h L.flatten[i] L.flatten[j] →
        i ≤ j ∧ ∀ m, i ≤ m → m ≤ j → (hm : m < L.flatten.length) →
          CopyAnc h L.flatten[i] L.flatten[m] := by
  intro i j hi hj hanc
  obtain ⟨b₁, hb₁, o₁, ho₁, rfl, heq₁⟩ := flatten_getElem_decomp hi
  obtain ⟨b₂, hb₂, o₂, ho₂, rfl, heq₂⟩ := flatten_getElem_decomp hj
  rw [heq₁, heq₂] at hanc
  have hb_eq : b₁ = b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (List.pairwise_iff_getElem.mp hdisj b₁ b₂ hb₁ hb₂ hlt _ (List.getElem_mem ho₁)
        _ (List.getElem_mem ho₂)).1 hanc
    · exact (List.pairwise_iff_getElem.mp hdisj b₂ b₁ hb₂ hb₁ hgt _ (List.getElem_mem ho₂)
        _ (List.getElem_mem ho₁)).2 hanc
  subst hb_eq
  obtain ⟨ho_le, hconv⟩ := hsub L[b₁] (List.getElem_mem hb₁) ho₁ ho₂ hanc
  refine ⟨Nat.add_le_add_left ho_le _, fun m him hmj hm => ?_⟩
  obtain ⟨bm, hbm, om, hom, rfl, heqm⟩ := flatten_getElem_decomp hm
  have hbm_eq : bm = b₁ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := flatten_block_lt hbm hb₁ hlt hom (off₂ := o₁)
      omega
    · have := flatten_block_lt hb₁ hbm hgt ho₂ (off₂ := om)
      omega
  subst hbm_eq
  rw [heq₁, heqm]
  exact hconv om (by omega) (by omega) hom

/-- Preorder increasing + interval-convexity for `buildTree h M lvl r`. -/
theorem buildTree_inc_and_convex {h : CopyHistory} {M k : ℕ} {lvl : ℕ → Fin k} :
    ∀ {r : ℕ}, r ≤ M →
      ∀ {i j : ℕ} (hi : i < (buildTree h M lvl r).pins.length)
        (hj : j < (buildTree h M lvl r).pins.length),
        CopyAnc h (buildTree h M lvl r).pins[i] (buildTree h M lvl r).pins[j] →
          i ≤ j ∧ ∀ m, i ≤ m → m ≤ j → (hm : m < (buildTree h M lvl r).pins.length) →
            CopyAnc h (buildTree h M lvl r).pins[i] (buildTree h M lvl r).pins[m] := by
  intro r
  induction hr_wf : M - r using Nat.strong_induction_on generalizing r with
  | h d ih =>
    intro hrM i j hi hj hanc
    have hpins := buildTree_pins h M lvl r
    set L := (childrenOf h M r).map (fun c => (buildTree h M lvl c).pins)
    have hget : ∀ (n : ℕ) (hn : n < (buildTree h M lvl r).pins.length),
        (buildTree h M lvl r).pins[n] = (r :: L.flatten)[n]'(hpins ▸ hn) := by
      intro n hn; congr 1
    rw [hget i hi, hget j hj] at hanc
    cases i with
    | zero =>
      refine ⟨Nat.zero_le j, fun m _ _ hm => ?_⟩
      rw [hget 0 hi]
      exact ((mem_buildTree_pins_iff hrM).mp (List.getElem_mem hm)).2
    | succ i' =>
      cases j with
      | zero =>
        have hlen : (buildTree h M lvl r).pins.length = L.flatten.length + 1 := by
          rw [hpins, List.length_cons]
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hanc
        have hmem_fl : L.flatten[i']'(by omega) ∈ L.flatten :=
          List.getElem_mem _
        rw [List.mem_flatten] at hmem_fl
        obtain ⟨xs, hxs, hxin⟩ := hmem_fl
        rw [List.mem_map] at hxs
        obtain ⟨c, hc, rfl⟩ := hxs
        have ⟨hrc, hcM⟩ := childrenOf_gt hc
        have hcx : CopyAnc h c (L.flatten[i']'(by omega)) :=
          ((mem_buildTree_pins_iff hcM).mp hxin).2
        have hcr : CopyAnc h c r := (copyAnc_isForest h).trans hcx hanc
        have := copyAnc_isIncreasing h hcr
        omega
      | succ j' =>
        have hlen : (buildTree h M lvl r).pins.length = L.flatten.length + 1 := by
          rw [hpins, List.length_cons]
        simp only [List.getElem_cons_succ] at hanc
        have hi' : i' < L.flatten.length := by omega
        have hj' : j' < L.flatten.length := by omega
        have hdisj : L.Pairwise (fun l₁ l₂ => ∀ x ∈ l₁, ∀ y ∈ l₂,
            ¬ CopyAnc h x y ∧ ¬ CopyAnc h y x) := by
          have hnd_ch : (childrenOf h M r).Nodup := (List.nodup_range).filter _
          rw [List.pairwise_map]
          exact hnd_ch.pairwise_of_forall_ne (fun c₁ hc₁ c₂ hc₂ hne x hx₁ y hy₂ => by
            have ⟨_, hc1M⟩ := childrenOf_gt hc₁
            have ⟨_, hc2M⟩ := childrenOf_gt hc₂
            have h1 := ((mem_buildTree_pins_iff hc1M).mp hx₁).2
            have h2 := ((mem_buildTree_pins_iff hc2M).mp hy₂).2
            exact ⟨children_disjoint_copyAnc (mem_childrenOf_iff.mp hc₁).2
                (mem_childrenOf_iff.mp hc₂).2 hne h1 h2,
              children_disjoint_copyAnc (mem_childrenOf_iff.mp hc₂).2
                (mem_childrenOf_iff.mp hc₁).2 hne.symm h2 h1⟩)
        have hsub : ∀ l ∈ L, ∀ {a b : ℕ} (ha : a < l.length) (hb : b < l.length),
            CopyAnc h l[a] l[b] →
              a ≤ b ∧ ∀ m, a ≤ m → m ≤ b → (hm : m < l.length) → CopyAnc h l[a] l[m] := by
          intro l hl
          rw [List.mem_map] at hl
          obtain ⟨c, hc, rfl⟩ := hl
          have ⟨hrc, hcM⟩ := childrenOf_gt hc
          exact fun {a b} => ih (M - c) (by omega) rfl hcM
        obtain ⟨hle, hconv⟩ := flatten_inc_and_convex hdisj hsub hi' hj' hanc
        refine ⟨Nat.succ_le_succ hle, fun m him hmj hm => ?_⟩
        cases m with
        | zero => omega
        | succ m' =>
          rw [hget (i' + 1) hi, hget (m' + 1) hm]
          exact hconv m' (by omega) (by omega) (by omega)

/-- Preorder increasing + interval-convexity for the full derived forest `derivedPins h M lvl`. -/
theorem derivedPins_inc_and_convex {h : CopyHistory} {M k : ℕ} {lvl : ℕ → Fin k}
    {i j : ℕ} (hi : i < (derivedPins h M lvl).length) (hj : j < (derivedPins h M lvl).length)
    (hanc : CopyAnc h (derivedPins h M lvl)[i] (derivedPins h M lvl)[j]) :
    i ≤ j ∧ ∀ m, i ≤ m → m ≤ j → (hm : m < (derivedPins h M lvl).length) →
      CopyAnc h (derivedPins h M lvl)[i] (derivedPins h M lvl)[m] := by
  unfold derivedPins qForestPins buildForest at *
  refine flatten_inc_and_convex ?_ ?_ hi hj hanc
  · rw [List.map_map]
    have hnd_rt : (rootsOf h M).Nodup := (List.nodup_range).filter _
    rw [List.pairwise_map]
    exact hnd_rt.pairwise_of_forall_ne (fun r₁ hr₁ r₂ hr₂ hne x hx₁ y hy₂ => by
      have h1 := ((mem_buildTree_pins_iff (mem_rootsOf_iff.mp hr₁).1).mp hx₁).2
      have h2 := ((mem_buildTree_pins_iff (mem_rootsOf_iff.mp hr₂).1).mp hy₂).2
      exact ⟨roots_disjoint_copyAnc (mem_rootsOf_iff.mp hr₁).2
          (mem_rootsOf_iff.mp hr₂).2 hne h1 h2,
        roots_disjoint_copyAnc (mem_rootsOf_iff.mp hr₂).2
          (mem_rootsOf_iff.mp hr₁).2 hne.symm h2 h1⟩)
  · intro l hl
    rw [List.mem_map] at hl
    obtain ⟨t, ht, rfl⟩ := hl
    rw [List.mem_map] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    exact buildTree_inc_and_convex (mem_rootsOf_iff.mp hr).1

/-- Derived first relation `R₁` on preorder indices `ℕ` for `(h, M, lvl)`. -/
def DerivedR1 (h : CopyHistory) (M : ℕ) {k : ℕ} (lvl : ℕ → Fin k) (i j : ℕ) : Prop :=
  i = j ∨ ∃ (hi : i < (derivedPins h M lvl).length) (hj : j < (derivedPins h M lvl).length),
    CopyAnc h (derivedPins h M lvl)[i] (derivedPins h M lvl)[j]

/-- Derived level function on preorder indices `ℕ`. -/
def DerivedLvl (h : CopyHistory) (M : ℕ) {k : ℕ} (lvl : ℕ → Fin k) (i : ℕ) : ℕ :=
  if hi : i < (derivedPins h M lvl).length then (lvl (derivedPins h M lvl)[i]).val else 0

/-- Derived second relation `R₂` on preorder indices `ℕ` (Carlson's gap relation along `DerivedR1`). -/
def DerivedR2 (h : CopyHistory) (M : ℕ) {k : ℕ} (lvl : ℕ → Fin k) : ℕ → ℕ → Prop :=
  GapRel (DerivedR1 h M lvl) (DerivedLvl h M lvl)

/-- **MAIN STRUCTURAL THEOREM:** For EVERY `CopyHistory h` (including arbitrary multi-pin
copies!), EVERY pin bound `M`, and EVERY level tagging `lvl : ℕ → Fin k`, the derived
preorder double-forest `(DerivedR1 h M lvl, DerivedR2 h M lvl)` satisfies ALL SIX laws of
`IsOrderedDoubleForest` (and therefore `NonCrossing` as well). -/
theorem derived_isOrderedDoubleForest (h : CopyHistory) (M : ℕ) {k : ℕ} (lvl : ℕ → Fin k) :
    IsOrderedDoubleForest (DerivedR1 h M lvl) (DerivedR2 h M lvl) := by
  have hnd := derivedPins_nodup h M lvl
  have hf1 : IsForest (DerivedR1 h M lvl) :=
    { refl := fun i => Or.inl rfl
      trans := by
        rintro a b c (rfl | ⟨ha, hb, hab⟩) (rfl | ⟨hb', hc, hbc⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hb', hc, hbc⟩
        · exact Or.inr ⟨ha, hb, hab⟩
        · exact Or.inr ⟨ha, hc, (copyAnc_isForest h).trans hab hbc⟩
      antisymm := by
        rintro a b (rfl | ⟨ha, hb, hab⟩) (hba | ⟨_, _, hba⟩)
        · rfl
        · rfl
        · exact hba.symm
        · have heq := (copyAnc_isForest h).antisymm hab hba
          exact (List.Nodup.getElem_inj_iff hnd).mp heq
      bwd_linear := by
        rintro a b c (rfl | ⟨ha, hc, hac⟩) (hbc | ⟨hb, hc', hbc⟩)
        · exact Or.inl (Or.inl hbc.symm)
        · exact Or.inr (Or.inr ⟨hb, hc', hbc⟩)
        · subst hbc; exact Or.inl (Or.inr ⟨ha, hc, hac⟩)
        · rcases (copyAnc_isForest h).bwd_linear hac hbc with hab | hba
          · exact Or.inl (Or.inr ⟨ha, hb, hab⟩)
          · exact Or.inr (Or.inr ⟨hb, ha, hba⟩) }
  have hinc1 : IsIncreasing (DerivedR1 h M lvl) := by
    rintro a b (rfl | ⟨ha, hb, hab⟩)
    · exact le_rfl
    · exact (derivedPins_inc_and_convex ha hb hab).1
  have hconv1 : IsConvex (DerivedR1 h M lvl) := by
    rintro a b c hab hbc (rfl | ⟨ha, hc, hac⟩)
    · exact Or.inl (le_antisymm hab hbc)
    · have hb : b < (derivedPins h M lvl).length := lt_of_le_of_lt hbc hc
      exact Or.inr ⟨ha, hb, (derivedPins_inc_and_convex ha hc hac).2 b hab hbc hb⟩
  exact gapRel_isOrderedDoubleForest hf1 hinc1 hconv1 (DerivedLvl h M lvl)

theorem derived_nonCrossing (h : CopyHistory) (M : ℕ) {k : ℕ} (lvl : ℕ → Fin k) :
    NonCrossing (DerivedR1 h M lvl) :=
  convex_implies_nonCrossing (derived_isOrderedDoubleForest h M lvl).convex₁

/-! ### 4. Carlson's Covering Principle & WQO Transfer to Derived Qi Computation Diagrams -/

/-- A derived Qi computation diagram of level bound `k`: a `CopyHistory`, a pin bound `M`,
and a transition level tagging `lvl : ℕ → Fin k`. -/
structure DerivedQiDiagram (k : ℕ) where
  hist : CopyHistory
  M : ℕ
  lvl : ℕ → Fin k

/-- Carlson double-forest covering between two derived Qi computation diagrams:
a strictly order-preserving map on derived preorder indices `0 .. M` that preserves
`DerivedR1` (copy ancestry), `DerivedR2` (gap-respecting second relation), and transition levels. -/
def DoubleCover {k : ℕ} (D₁ D₂ : DerivedQiDiagram k) : Prop :=
  ∃ f : Fin (D₁.M + 1) → Fin (D₂.M + 1),
    StrictMono f ∧
    (∀ i j : Fin (D₁.M + 1),
      DerivedR1 D₁.hist D₁.M D₁.lvl i.1 j.1 → DerivedR1 D₂.hist D₂.M D₂.lvl (f i).1 (f j).1) ∧
    (∀ i j : Fin (D₁.M + 1),
      DerivedR2 D₁.hist D₁.M D₁.lvl i.1 j.1 → DerivedR2 D₂.hist D₂.M D₂.lvl (f i).1 (f j).1) ∧
    (∀ i : Fin (D₁.M + 1),
      DerivedLvl D₁.hist D₁.M D₁.lvl i.1 = DerivedLvl D₂.hist D₂.M D₂.lvl (f i).1)

/-- Structural invariant of a `QTree` built from `CopyAnc h` and `lvl`. -/
inductive ValidQTree (h : CopyHistory) {k : ℕ} (lvl : ℕ → Fin k) : QTree k → Prop
  | node {r : ℕ} {cs : List (QTree k)}
      (hnd : (QTree.node r (lvl r) cs).pins.Nodup)
      (hanc : ∀ x ∈ (QTree.node r (lvl r) cs).pins, CopyAnc h r x)
      (hdisj : (cs.map QTree.pins).Pairwise
        (fun l₁ l₂ => ∀ x ∈ l₁, ∀ y ∈ l₂, ¬ CopyAnc h x y ∧ ¬ CopyAnc h y x))
      (hcs : ∀ c ∈ cs, ValidQTree h lvl c) :
      ValidQTree h lvl (.node r (lvl r) cs)

/-- Structural invariant of a forest of `QTree`s built from `CopyAnc h` and `lvl`. -/
structure ValidQForest (h : CopyHistory) {k : ℕ} (lvl : ℕ → Fin k) (F : List (QTree k)) : Prop where
  nd : (qForestPins F).Nodup
  disj : (F.map QTree.pins).Pairwise
    (fun l₁ l₂ => ∀ x ∈ l₁, ∀ y ∈ l₂, ¬ CopyAnc h x y ∧ ¬ CopyAnc h y x)
  trees : ∀ t ∈ F, ValidQTree h lvl t

theorem buildTree_valid {h : CopyHistory} {M k : ℕ} {lvl : ℕ → Fin k} :
    ∀ {r : ℕ}, r ≤ M → ValidQTree h lvl (buildTree h M lvl r) := by
  intro r
  induction hr_wf : M - r using Nat.strong_induction_on generalizing r with
  | h d ih =>
    intro hrM
    rw [buildTree]
    refine ValidQTree.node ?_ ?_ ?_ ?_
    · rw [← buildTree]; exact buildTree_pins_nodup hrM
    · intro x hx
      rw [← buildTree] at hx
      exact ((mem_buildTree_pins_iff hrM).mp hx).2
    · have hnd_ch : (childrenOf h M r).Nodup := (List.nodup_range).filter _
      rw [List.map_map]
      have hmap : (List.map (QTree.pins ∘ fun x : { c // c ∈ childrenOf h M r } =>
            buildTree h M lvl x.1) (childrenOf h M r).attach) =
          (childrenOf h M r).map (fun c => (buildTree h M lvl c).pins) :=
        map_attach_val (childrenOf h M r) (fun c => (buildTree h M lvl c).pins)
      rw [hmap, List.pairwise_map]
      exact hnd_ch.pairwise_of_forall_ne (fun c₁ hc₁ c₂ hc₂ hne x hx₁ y hy₂ => by
        have ⟨_, hc1M⟩ := childrenOf_gt hc₁
        have ⟨_, hc2M⟩ := childrenOf_gt hc₂
        have h1 := ((mem_buildTree_pins_iff hc1M).mp hx₁).2
        have h2 := ((mem_buildTree_pins_iff hc2M).mp hy₂).2
        exact ⟨children_disjoint_copyAnc (mem_childrenOf_iff.mp hc₁).2
            (mem_childrenOf_iff.mp hc₂).2 hne h1 h2,
          children_disjoint_copyAnc (mem_childrenOf_iff.mp hc₂).2
            (mem_childrenOf_iff.mp hc₁).2 hne.symm h2 h1⟩)
    · intro c hc
      rw [List.mem_map] at hc
      obtain ⟨⟨x, hx⟩, _, rfl⟩ := hc
      have ⟨hrx, hxM⟩ := childrenOf_gt hx
      exact ih (M - x) (by omega) rfl hxM

theorem buildForest_valid (h : CopyHistory) (M : ℕ) {k : ℕ} (lvl : ℕ → Fin k) :
    ValidQForest h lvl (buildForest h M lvl) where
  nd := derivedPins_nodup h M lvl
  disj := by
    unfold buildForest
    rw [List.map_map]
    have hnd_rt : (rootsOf h M).Nodup := (List.nodup_range).filter _
    rw [List.pairwise_map]
    exact hnd_rt.pairwise_of_forall_ne (fun r₁ hr₁ r₂ hr₂ hne x hx₁ y hy₂ => by
      have h1 := ((mem_buildTree_pins_iff (mem_rootsOf_iff.mp hr₁).1).mp hx₁).2
      have h2 := ((mem_buildTree_pins_iff (mem_rootsOf_iff.mp hr₂).1).mp hy₂).2
      exact ⟨roots_disjoint_copyAnc (mem_rootsOf_iff.mp hr₁).2
          (mem_rootsOf_iff.mp hr₂).2 hne h1 h2,
        roots_disjoint_copyAnc (mem_rootsOf_iff.mp hr₂).2
          (mem_rootsOf_iff.mp hr₁).2 hne.symm h2 h1⟩)
  trees := by
    intro t ht
    unfold buildForest at ht
    rw [List.mem_map] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    exact buildTree_valid (mem_rootsOf_iff.mp hr).1

/-- Tree-level covering witness carrying the root-gap and internal-gap invariants. -/
private structure TreeCover {k : ℕ} (h₁ : CopyHistory) (lvl₁ : ℕ → Fin k) (t₁ : QTree k)
    (h₂ : CopyHistory) (lvl₂ : ℕ → Fin k) (t₂ : QTree k) where
  f : Fin t₁.pins.length → Fin t₂.pins.length
  strictMono : StrictMono f
  lvl_eq : ∀ i, lvl₁ t₁.pins[i.1] = lvl₂ t₂.pins[(f i).1]
  pres1 : ∀ i j, CopyAnc h₁ t₁.pins[i.1] t₁.pins[j.1] →
    CopyAnc h₂ t₂.pins[(f i).1] t₂.pins[(f j).1]
  root_gap : ∀ (h0 : 0 < t₁.pins.length) (v : Fin t₂.pins.length),
    CopyAnc h₂ t₂.pins[v.1] t₂.pins[(f ⟨0, h0⟩).1] → v ≠ f ⟨0, h0⟩ →
      (lvl₁ t₁.pins[0]).val ≤ (lvl₂ t₂.pins[v.1]).val
  inner_gap : ∀ i j, i ≠ j → CopyAnc h₁ t₁.pins[i.1] t₁.pins[j.1] →
    ∀ v : Fin t₂.pins.length,
      CopyAnc h₂ t₂.pins[(f i).1] t₂.pins[v.1] →
      CopyAnc h₂ t₂.pins[v.1] t₂.pins[(f j).1] →
      v ≠ f i →
      ∃ z : Fin t₁.pins.length, z ≠ i ∧
        CopyAnc h₁ t₁.pins[i.1] t₁.pins[z.1] ∧
        CopyAnc h₁ t₁.pins[z.1] t₁.pins[j.1] ∧
        (lvl₁ t₁.pins[z.1]).val ≤ (lvl₂ t₂.pins[v.1]).val

/-- Forest-level covering witness. -/
private structure ForestCover {k : ℕ} (h₁ : CopyHistory) (lvl₁ : ℕ → Fin k) (F₁ : List (QTree k))
    (h₂ : CopyHistory) (lvl₂ : ℕ → Fin k) (F₂ : List (QTree k)) where
  f : Fin (qForestPins F₁).length → Fin (qForestPins F₂).length
  strictMono : StrictMono f
  lvl_eq : ∀ i, lvl₁ (qForestPins F₁)[i.1] = lvl₂ (qForestPins F₂)[(f i).1]
  pres1 : ∀ i j, CopyAnc h₁ (qForestPins F₁)[i.1] (qForestPins F₁)[j.1] →
    CopyAnc h₂ (qForestPins F₂)[(f i).1] (qForestPins F₂)[(f j).1]
  inner_gap : ∀ i j, i ≠ j → CopyAnc h₁ (qForestPins F₁)[i.1] (qForestPins F₁)[j.1] →
    ∀ v : Fin (qForestPins F₂).length,
      CopyAnc h₂ (qForestPins F₂)[(f i).1] (qForestPins F₂)[v.1] →
      CopyAnc h₂ (qForestPins F₂)[v.1] (qForestPins F₂)[(f j).1] →
      v ≠ f i →
      ∃ z : Fin (qForestPins F₁).length, z ≠ i ∧
        CopyAnc h₁ (qForestPins F₁)[i.1] (qForestPins F₁)[z.1] ∧
        CopyAnc h₁ (qForestPins F₁)[z.1] (qForestPins F₁)[j.1] ∧
        (lvl₁ (qForestPins F₁)[z.1]).val ≤ (lvl₂ (qForestPins F₂)[v.1]).val

/-- Helper: every `ValidQTree` has root at index `0` and all pins are descendants of the root. -/
private theorem validQTree_root_anc {h : CopyHistory} {k : ℕ} {lvl : ℕ → Fin k}
    {r : ℕ} {cs : List (QTree k)} (hv : ValidQTree h lvl (.node r (lvl r) cs))
    {i : ℕ} (hi : i < (QTree.node r (lvl r) cs).pins.length) :
    CopyAnc h r (QTree.node r (lvl r) cs).pins[i] := by
  cases hv with
  | node _ hanc _ _ => exact hanc _ (List.getElem_mem hi)

/-- Helper: in a `ValidQTree`, no non-root pin can be an ancestor of the root. -/
private theorem validQTree_not_anc_root {h : CopyHistory} {k : ℕ} {lvl : ℕ → Fin k}
    {r : ℕ} {cs : List (QTree k)} (hv : ValidQTree h lvl (.node r (lvl r) cs))
    {i : ℕ} (hi : i < (QTree.node r (lvl r) cs).pins.length) (hne : i ≠ 0) :
    ¬ CopyAnc h (QTree.node r (lvl r) cs).pins[i] r := by
  intro hanc
  have hr := validQTree_root_anc hv hi
  have heq := (copyAnc_isForest h).antisymm hanc hr
  cases hv with
  | node hnd _ _ _ =>
    have h0 : (QTree.node r (lvl r) cs).pins[0]'(by simp [QTree.pins]) = r := by
      simp [QTree.pins]
    exact hne ((List.Nodup.getElem_inj_iff hnd).mp (heq.trans h0.symm))

/-- Helper: shift a `TreeCover` into a child `c` occurring in a list of pairwise disjoint trees `cs`. -/
private theorem shift_treeCover_into_forest {k : ℕ}
    {h₁ h₂ : CopyHistory} {lvl₁ lvl₂ : ℕ → Fin k} {t₁ c : QTree k} {cs : List (QTree k)}
    (hc_mem : c ∈ cs)
    (hdisj : (cs.map QTree.pins).Pairwise
      (fun l₁ l₂ => ∀ x ∈ l₁, ∀ y ∈ l₂, ¬ CopyAnc h₂ x y ∧ ¬ CopyAnc h₂ y x))
    (cov : TreeCover h₁ lvl₁ t₁ h₂ lvl₂ c) :
    ∃ (f : Fin t₁.pins.length → Fin (qForestPins cs).length),
      StrictMono f ∧
      (∀ i, lvl₁ t₁.pins[i.1] = lvl₂ (qForestPins cs)[(f i).1]) ∧
      (∀ i j, CopyAnc h₁ t₁.pins[i.1] t₁.pins[j.1] →
        CopyAnc h₂ (qForestPins cs)[(f i).1] (qForestPins cs)[(f j).1]) ∧
      (∀ (h0 : 0 < t₁.pins.length) (v : Fin (qForestPins cs).length),
        CopyAnc h₂ (qForestPins cs)[v.1] (qForestPins cs)[(f ⟨0, h0⟩).1] → v ≠ f ⟨0, h0⟩ →
          (lvl₁ t₁.pins[0]).val ≤ (lvl₂ (qForestPins cs)[v.1]).val) ∧
      (∀ i j, i ≠ j → CopyAnc h₁ t₁.pins[i.1] t₁.pins[j.1] →
        ∀ v : Fin (qForestPins cs).length,
          CopyAnc h₂ (qForestPins cs)[(f i).1] (qForestPins cs)[v.1] →
          CopyAnc h₂ (qForestPins cs)[v.1] (qForestPins cs)[(f j).1] →
          v ≠ f i →
          ∃ z : Fin t₁.pins.length, z ≠ i ∧
            CopyAnc h₁ t₁.pins[i.1] t₁.pins[z.1] ∧
            CopyAnc h₁ t₁.pins[z.1] t₁.pins[j.1] ∧
            (lvl₁ t₁.pins[z.1]).val ≤ (lvl₂ (qForestPins cs)[v.1]).val) := by
  induction cs with
  | nil => cases hc_mem
  | cons a as ih =>
    rw [List.mem_cons] at hc_mem
    simp only [List.map_cons, List.pairwise_cons] at hdisj
    rcases hc_mem with rfl | hmem_as
    · -- `c = a`: embed at offset 0 in `a.pins ++ qForestPins as`
      let f : Fin t₁.pins.length → Fin (qForestPins (c :: as)).length :=
        fun i => ⟨(cov.f i).1, by
          simp only [qForestPins, List.map_cons, List.flatten_cons, List.length_append]
          exact Nat.lt_of_lt_of_le (cov.f i).2 (Nat.le_add_right _ _)⟩
      have hget : ∀ i : Fin t₁.pins.length,
          (qForestPins (c :: as))[(f i).1] = c.pins[(cov.f i).1] := by
        intro i
        simp only [f, qForestPins, List.map_cons, List.flatten_cons]
        exact List.getElem_append_left (cov.f i).2
      have hvin : ∀ (v : Fin (qForestPins (c :: as)).length) (i : Fin t₁.pins.length),
          CopyAnc h₂ (qForestPins (c :: as))[v.1] (qForestPins (c :: as))[(f i).1] →
          v.1 < c.pins.length := by
        intro v i hvanc
        by_contra hge
        have hlt : c.pins.length ≤ v.1 := Nat.le_of_not_lt hge
        rw [hget i] at hvanc
        have hmem_as : (qForestPins (c :: as))[v.1] ∈ qForestPins as := by
          simp only [qForestPins, List.map_cons, List.flatten_cons] at hvanc ⊢
          rw [List.getElem_append_right hlt]
          exact List.getElem_mem _
        rw [qForestPins, List.mem_flatten] at hmem_as
        obtain ⟨l, hl, hvl⟩ := hmem_as
        exact (hdisj.1 l hl _ (List.getElem_mem (cov.f i).2) _ hvl).2 hvanc
      refine ⟨f, fun i j hij => cov.strictMono hij, ?_, ?_, ?_, ?_⟩
      · intro i; rw [hget i]; exact cov.lvl_eq i
      · intro i j hij; rw [hget i, hget j]; exact cov.pres1 i j hij
      · intro h0 v hvanc hvne
        have hvlt := hvin v ⟨0, h0⟩ hvanc
        have hvget : (qForestPins (c :: as))[v.1] = c.pins[v.1] := by
          simp only [qForestPins, List.map_cons, List.flatten_cons]
          exact List.getElem_append_left hvlt
        rw [hvget, hget ⟨0, h0⟩] at hvanc
        rw [hvget]
        exact cov.root_gap h0 ⟨v.1, hvlt⟩ hvanc (fun heq => hvne (Fin.ext (by
          simp only [f]; exact congrArg Fin.val heq)))
      · intro i j hij hanc v h1 h2 hvne
        have hvlt := hvin v j h2
        have hvget : (qForestPins (c :: as))[v.1] = c.pins[v.1] := by
          simp only [qForestPins, List.map_cons, List.flatten_cons]
          exact List.getElem_append_left hvlt
        rw [hvget, hget i] at h1
        rw [hvget, hget j] at h2
        rw [hvget]
        exact cov.inner_gap i j hij hanc ⟨v.1, hvlt⟩ h1 h2 (fun heq => hvne (Fin.ext (by
          simp only [f]; exact congrArg Fin.val heq)))
    · -- `c ∈ as`: shift by `a.pins.length`
      obtain ⟨f₀, hsm, hlvl, hp1, hrg, hig⟩ := ih hmem_as hdisj.2
      let f : Fin t₁.pins.length → Fin (qForestPins (a :: as)).length :=
        fun i => ⟨a.pins.length + (f₀ i).1, by
          simp only [qForestPins_cons, List.length_append]
          exact Nat.add_lt_add_left (f₀ i).2 _⟩
      have hget : ∀ i : Fin t₁.pins.length,
          (qForestPins (a :: as))[(f i).1] = (qForestPins as)[(f₀ i).1] := by
        intro i
        simp only [f, qForestPins_cons]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      have hvge : ∀ (v : Fin (qForestPins (a :: as)).length) (i : Fin t₁.pins.length),
          CopyAnc h₂ (qForestPins (a :: as))[v.1] (qForestPins (a :: as))[(f i).1] →
          a.pins.length ≤ v.1 := by
        intro v i hvanc
        by_contra hlt
        have hvlt : v.1 < a.pins.length := Nat.lt_of_not_le hlt
        rw [hget i] at hvanc
        have hmem_a : (qForestPins (a :: as))[v.1] ∈ a.pins := by
          simp only [qForestPins_cons]
          rw [List.getElem_append_left hvlt]
          exact List.getElem_mem _
        have hmem_as : (qForestPins as)[(f₀ i).1] ∈ qForestPins as := List.getElem_mem _
        unfold qForestPins at hmem_as
        rw [List.mem_flatten] at hmem_as
        obtain ⟨l, hl, hfl⟩ := hmem_as
        exact (hdisj.1 l hl _ hmem_a _ hfl).1 hvanc
      refine ⟨f, fun i j hij => Nat.add_lt_add_left (hsm hij) _, ?_, ?_, ?_, ?_⟩
      · intro i; rw [hget i]; exact hlvl i
      · intro i j hij; rw [hget i, hget j]; exact hp1 i j hij
      · intro h0 v hvanc hvne
        have hv_ge := hvge v ⟨0, h0⟩ hvanc
        have hv' : v.1 - a.pins.length < (qForestPins as).length := by
          have := v.2
          simp only [qForestPins_cons, List.length_append] at this
          omega
        have hvget : (qForestPins (a :: as))[v.1] = (qForestPins as)[v.1 - a.pins.length] := by
          simp only [qForestPins_cons]
          exact List.getElem_append_right hv_ge
        rw [hvget, hget ⟨0, h0⟩] at hvanc
        rw [hvget]
        exact hrg h0 ⟨v.1 - a.pins.length, hv'⟩ hvanc (fun heq => by
          apply hvne; apply Fin.ext; simp only [f]; have := congrArg Fin.val heq; dsimp at this; omega)
      · intro i j hij hanc v h1 h2 hvne
        have hv_ge := hvge v j h2
        have hv' : v.1 - a.pins.length < (qForestPins as).length := by
          have := v.2
          simp only [qForestPins_cons, List.length_append] at this
          omega
        have hvget : (qForestPins (a :: as))[v.1] = (qForestPins as)[v.1 - a.pins.length] := by
          simp only [qForestPins_cons]
          exact List.getElem_append_right hv_ge
        rw [hvget, hget i] at h1
        rw [hvget, hget j] at h2
        rw [hvget]
        exact hig i j hij hanc ⟨v.1 - a.pins.length, hv'⟩ h1 h2 (fun heq => by
          apply hvne; apply Fin.ext; simp only [f]; have := congrArg Fin.val heq; dsimp at this; omega)

/-- Combine a `TreeCover` for `t₁ → t₂` with a `ForestCover` for `F₁ → F₂` (prepending `t₁` and `t₂`). -/
private def forestCover_cons {k : ℕ}
    {h₁ h₂ : CopyHistory} {lvl₁ lvl₂ : ℕ → Fin k}
    {t₁ t₂ : QTree k} {F₁ F₂ : List (QTree k)}
    (hd₁ : ∀ l ∈ F₁.map QTree.pins, ∀ x ∈ t₁.pins, ∀ y ∈ l, ¬ CopyAnc h₁ x y ∧ ¬ CopyAnc h₁ y x)
    (hd₂ : ∀ l ∈ F₂.map QTree.pins, ∀ x ∈ t₂.pins, ∀ y ∈ l, ¬ CopyAnc h₂ x y ∧ ¬ CopyAnc h₂ y x)
    (tc : TreeCover h₁ lvl₁ t₁ h₂ lvl₂ t₂)
    (fc : ForestCover h₁ lvl₁ F₁ h₂ lvl₂ F₂) :
    ForestCover h₁ lvl₁ (t₁ :: F₁) h₂ lvl₂ (t₂ :: F₂) := by
  let f : Fin (qForestPins (t₁ :: F₁)).length → Fin (qForestPins (t₂ :: F₂)).length := fun i =>
    if hi : i.1 < t₁.pins.length then
      ⟨(tc.f ⟨i.1, hi⟩).1, by
        simp only [qForestPins_cons, List.length_append]
        exact Nat.lt_of_lt_of_le (tc.f ⟨i.1, hi⟩).2 (Nat.le_add_right _ _)⟩
    else
      ⟨t₂.pins.length + (fc.f ⟨i.1 - t₁.pins.length, by
        have := i.2
        simp only [qForestPins_cons, List.length_append] at this
        omega⟩).1, by
        simp only [qForestPins_cons, List.length_append]
        exact Nat.add_lt_add_left (fc.f _).2 _⟩
  have hgetL₁ : ∀ (i : Fin (qForestPins (t₁ :: F₁)).length) (hi : i.1 < t₁.pins.length),
      (qForestPins (t₁ :: F₁))[i.1] = t₁.pins[i.1] := fun i hi => by
    simp only [qForestPins_cons]
    exact List.getElem_append_left hi
  have hgetR₁ : ∀ (i : Fin (qForestPins (t₁ :: F₁)).length) (hi : ¬ i.1 < t₁.pins.length),
      (qForestPins (t₁ :: F₁))[i.1] = (qForestPins F₁)[i.1 - t₁.pins.length]'(by
        have := i.2
        simp only [qForestPins_cons, List.length_append] at this
        omega) := fun i hi => by
    simp only [qForestPins_cons]
    exact List.getElem_append_right (Nat.le_of_not_lt hi)
  have hgetL₂ : ∀ (i : Fin (qForestPins (t₁ :: F₁)).length) (hi : i.1 < t₁.pins.length),
      (qForestPins (t₂ :: F₂))[(f i).1] = t₂.pins[(tc.f ⟨i.1, hi⟩).1] := fun i hi => by
    simp only [f, dif_pos hi, qForestPins_cons]
    exact List.getElem_append_left (tc.f ⟨i.1, hi⟩).2
  have hgetR₂ : ∀ (i : Fin (qForestPins (t₁ :: F₁)).length) (hi : ¬ i.1 < t₁.pins.length),
      (qForestPins (t₂ :: F₂))[(f i).1] = (qForestPins F₂)[(fc.f ⟨i.1 - t₁.pins.length, by
        have := i.2
        simp only [qForestPins_cons, List.length_append] at this
        omega⟩).1] := fun i hi => by
    simp only [f, dif_neg hi, qForestPins_cons]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i.1 < t₁.pins.length <;> by_cases hj : j.1 < t₁.pins.length
    · simp only [f, dif_pos hi, dif_pos hj]
      exact tc.strictMono (show (⟨i.1, hi⟩ : Fin t₁.pins.length) < ⟨j.1, hj⟩ from hij)
    · simp only [f, dif_pos hi, dif_neg hj]
      exact Nat.lt_of_lt_of_le (tc.f ⟨i.1, hi⟩).2 (Nat.le_add_right _ _)
    · exact absurd hij (by omega)
    · simp only [f, dif_neg hi, dif_neg hj]
      exact Nat.add_lt_add_left (fc.strictMono (show (⟨i.1 - t₁.pins.length, _⟩ : Fin _) <
        ⟨j.1 - t₁.pins.length, _⟩ from by show i.1 - t₁.pins.length < j.1 - t₁.pins.length; omega)) _
  · intro i
    by_cases hi : i.1 < t₁.pins.length
    · rw [hgetL₁ i hi, hgetL₂ i hi]; exact tc.lvl_eq ⟨i.1, hi⟩
    · rw [hgetR₁ i hi, hgetR₂ i hi]; exact fc.lvl_eq ⟨i.1 - t₁.pins.length, by
        have := i.2; simp only [qForestPins_cons, List.length_append] at this; omega⟩
  · intro i j hanc
    by_cases hi : i.1 < t₁.pins.length <;> by_cases hj : j.1 < t₁.pins.length
    · rw [hgetL₁ i hi, hgetL₁ j hj] at hanc
      rw [hgetL₂ i hi, hgetL₂ j hj]
      exact tc.pres1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hanc
    · rw [hgetL₁ i hi, hgetR₁ j hj] at hanc
      have hm : (qForestPins F₁)[j.1 - t₁.pins.length]'(by
          have := j.2; simp only [qForestPins_cons, List.length_append] at this; omega) ∈
        qForestPins F₁ := List.getElem_mem _
      unfold qForestPins at hm; rw [List.mem_flatten] at hm
      obtain ⟨l, hl, hyl⟩ := hm
      exact absurd hanc (hd₁ l hl _ (List.getElem_mem hi) _ hyl).1
    · rw [hgetR₁ i hi, hgetL₁ j hj] at hanc
      have hm : (qForestPins F₁)[i.1 - t₁.pins.length]'(by
          have := i.2; simp only [qForestPins_cons, List.length_append] at this; omega) ∈
        qForestPins F₁ := List.getElem_mem _
      unfold qForestPins at hm; rw [List.mem_flatten] at hm
      obtain ⟨l, hl, hxl⟩ := hm
      exact absurd hanc (hd₁ l hl _ (List.getElem_mem hj) _ hxl).2
    · rw [hgetR₁ i hi, hgetR₁ j hj] at hanc
      rw [hgetR₂ i hi, hgetR₂ j hj]
      exact fc.pres1 _ _ hanc
  · intro i j hij hanc v hv1 hv2 hvne
    by_cases hi : i.1 < t₁.pins.length <;> by_cases hj : j.1 < t₁.pins.length
    · rw [hgetL₁ i hi, hgetL₁ j hj] at hanc
      rw [hgetL₂ i hi] at hv1
      rw [hgetL₂ j hj] at hv2
      have hvlt : v.1 < t₂.pins.length := by
        by_contra hge
        have hmem_F₂ : (qForestPins (t₂ :: F₂))[v.1] ∈ qForestPins F₂ := by
          simp only [qForestPins_cons]
          rw [List.getElem_append_right (Nat.le_of_not_lt hge)]
          exact List.getElem_mem _
        unfold qForestPins at hmem_F₂; rw [List.mem_flatten] at hmem_F₂
        obtain ⟨l, hl, hvl⟩ := hmem_F₂
        exact (hd₂ l hl _ (List.getElem_mem (tc.f ⟨i.1, hi⟩).2) _ hvl).1 hv1
      have hvget : (qForestPins (t₂ :: F₂))[v.1] = t₂.pins[v.1] := by
        simp only [qForestPins_cons]
        exact List.getElem_append_left hvlt
      rw [hvget] at hv1 hv2 ⊢
      obtain ⟨z, hzi, hiz, hzj, hlvlz⟩ := tc.inner_gap ⟨i.1, hi⟩ ⟨j.1, hj⟩
        (fun heq => hij (Fin.ext (Fin.mk.inj heq))) hanc ⟨v.1, hvlt⟩ hv1 hv2
        (fun heq => hvne (Fin.ext (by simp only [f, dif_pos hi]; exact congrArg Fin.val heq)))
      let z' : Fin (qForestPins (t₁ :: F₁)).length := ⟨z.1, by
        simp only [qForestPins_cons, List.length_append]
        exact Nat.lt_of_lt_of_le z.2 (Nat.le_add_right _ _)⟩
      refine ⟨z', fun heq => hzi (Fin.ext (show z.1 = i.1 from congrArg Fin.val heq)), ?_, ?_, ?_⟩
      · rw [hgetL₁ i hi, hgetL₁ z' z.2]; exact hiz
      · rw [hgetL₁ z' z.2, hgetL₁ j hj]; exact hzj
      · rw [hgetL₁ z' z.2]; exact hlvlz
    · rw [hgetL₁ i hi, hgetR₁ j hj] at hanc
      have hm : (qForestPins F₁)[j.1 - t₁.pins.length]'(by
          have := j.2; simp only [qForestPins_cons, List.length_append] at this; omega) ∈
        qForestPins F₁ := List.getElem_mem _
      unfold qForestPins at hm; rw [List.mem_flatten] at hm
      obtain ⟨l, hl, hyl⟩ := hm
      exact absurd hanc (hd₁ l hl _ (List.getElem_mem hi) _ hyl).1
    · rw [hgetR₁ i hi, hgetL₁ j hj] at hanc
      have hm : (qForestPins F₁)[i.1 - t₁.pins.length]'(by
          have := i.2; simp only [qForestPins_cons, List.length_append] at this; omega) ∈
        qForestPins F₁ := List.getElem_mem _
      unfold qForestPins at hm; rw [List.mem_flatten] at hm
      obtain ⟨l, hl, hxl⟩ := hm
      exact absurd hanc (hd₁ l hl _ (List.getElem_mem hj) _ hxl).2
    · rw [hgetR₁ i hi, hgetR₁ j hj] at hanc
      rw [hgetR₂ i hi] at hv1
      rw [hgetR₂ j hj] at hv2
      have hvge : t₂.pins.length ≤ v.1 := by
        by_contra hlt
        have hvlt := Nat.lt_of_not_le hlt
        have hmem_t₂ : (qForestPins (t₂ :: F₂))[v.1] ∈ t₂.pins := by
          simp only [qForestPins_cons]
          rw [List.getElem_append_left hvlt]
          exact List.getElem_mem _
        have hi' : i.1 - t₁.pins.length < (qForestPins F₁).length := by
          have := i.2; simp only [qForestPins_cons, List.length_append] at this; omega
        have hmem_F₂ : (qForestPins F₂)[(fc.f ⟨i.1 - t₁.pins.length, hi'⟩).1] ∈ qForestPins F₂ := List.getElem_mem _
        unfold qForestPins at hmem_F₂; rw [List.mem_flatten] at hmem_F₂
        obtain ⟨l, hl, hfl⟩ := hmem_F₂
        exact (hd₂ l hl _ hmem_t₂ _ hfl).2 hv1
      have hv' : v.1 - t₂.pins.length < (qForestPins F₂).length := by
        have := v.2
        simp only [qForestPins_cons, List.length_append] at this
        omega
      have hvget : (qForestPins (t₂ :: F₂))[v.1] = (qForestPins F₂)[v.1 - t₂.pins.length] := by
        simp only [qForestPins_cons]
        exact List.getElem_append_right hvge
      rw [hvget] at hv1 hv2 ⊢
      obtain ⟨z, hzi, hiz, hzj, hlvlz⟩ := fc.inner_gap _ _
        (fun heq => hij (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)))
        hanc ⟨v.1 - t₂.pins.length, hv'⟩ hv1 hv2
        (fun heq => hvne (Fin.ext (by
          simp only [f, dif_neg hi]; have := congrArg Fin.val heq; dsimp at this; omega)))
      let z' : Fin (qForestPins (t₁ :: F₁)).length := ⟨t₁.pins.length + z.1, by
        simp only [qForestPins_cons, List.length_append]
        exact Nat.add_lt_add_left z.2 _⟩
      have hz'_not : ¬ z'.1 < t₁.pins.length := by simp only [z']; omega
      refine ⟨z', fun heq => hzi (Fin.ext (by
          have hval : t₁.pins.length + z.1 = i.1 := congrArg Fin.val heq
          show z.1 = i.1 - t₁.pins.length
          omega)), ?_, ?_, ?_⟩
      · rw [hgetR₁ i hi, hgetR₁ z' hz'_not]; simpa only [z', Nat.add_sub_cancel_left] using hiz
      · rw [hgetR₁ z' hz'_not, hgetR₁ j hj]; simpa only [z', Nat.add_sub_cancel_left] using hzj
      · rw [hgetR₁ z' hz'_not]; simpa only [z', Nat.add_sub_cancel_left] using hlvlz

/-- Shift a `ForestCover` to skip a leading tree `t₂` in `t₂ :: F₂`. -/
private def forestCover_cons_right {k : ℕ}
    {h₁ h₂ : CopyHistory} {lvl₁ lvl₂ : ℕ → Fin k}
    {t₂ : QTree k} {F₁ F₂ : List (QTree k)}
    (hd₂ : ∀ l ∈ F₂.map QTree.pins, ∀ x ∈ t₂.pins, ∀ y ∈ l, ¬ CopyAnc h₂ x y ∧ ¬ CopyAnc h₂ y x)
    (fc : ForestCover h₁ lvl₁ F₁ h₂ lvl₂ F₂) :
    ForestCover h₁ lvl₁ F₁ h₂ lvl₂ (t₂ :: F₂) := by
  let f : Fin (qForestPins F₁).length → Fin (qForestPins (t₂ :: F₂)).length :=
    fun i => ⟨t₂.pins.length + (fc.f i).1, by
      simp only [qForestPins_cons, List.length_append]
      exact Nat.add_lt_add_left (fc.f i).2 _⟩
  have hget : ∀ i : Fin (qForestPins F₁).length,
      (qForestPins (t₂ :: F₂))[(f i).1] = (qForestPins F₂)[(fc.f i).1] := fun i => by
    simp only [f, qForestPins_cons]
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp
  refine ⟨f, fun i j hij => Nat.add_lt_add_left (fc.strictMono hij) _, ?_, ?_, ?_⟩
  · intro i; rw [hget i]; exact fc.lvl_eq i
  · intro i j hij; rw [hget i, hget j]; exact fc.pres1 i j hij
  · intro i j hij hanc v hv1 hv2 hvne
    rw [hget i] at hv1
    rw [hget j] at hv2
    have hvge : t₂.pins.length ≤ v.1 := by
      by_contra hlt
      have hvlt := Nat.lt_of_not_le hlt
      have hmem_t₂ : (qForestPins (t₂ :: F₂))[v.1] ∈ t₂.pins := by
        simp only [qForestPins_cons]
        rw [List.getElem_append_left hvlt]
        exact List.getElem_mem _
      have hmem_F₂ : (qForestPins F₂)[(fc.f i).1] ∈ qForestPins F₂ := List.getElem_mem _
      unfold qForestPins at hmem_F₂; rw [List.mem_flatten] at hmem_F₂
      obtain ⟨l, hl, hfl⟩ := hmem_F₂
      exact (hd₂ l hl _ hmem_t₂ _ hfl).2 hv1
    have hv' : v.1 - t₂.pins.length < (qForestPins F₂).length := by
      have := v.2
      simp only [qForestPins_cons, List.length_append] at this
      omega
    have hvget : (qForestPins (t₂ :: F₂))[v.1] = (qForestPins F₂)[v.1 - t₂.pins.length] := by
      simp only [qForestPins_cons]
      exact List.getElem_append_right hvge
    rw [hvget] at hv1 hv2 ⊢
    exact fc.inner_gap i j hij hanc ⟨v.1 - t₂.pins.length, hv'⟩ hv1 hv2 (fun heq =>
      hvne (Fin.ext (by simp only [f]; have := congrArg Fin.val heq; dsimp at this; omega)))

private theorem mem_pins_length_le_qForestPins {k : ℕ} {c : QTree k} {cs : List (QTree k)}
    (hc : c ∈ cs) : c.pins.length ≤ (qForestPins cs).length := by
  induction cs with
  | nil => cases hc
  | cons a as ih =>
    simp only [qForestPins_cons, List.length_append]
    rcases List.mem_cons.mp hc with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Auxiliary: `TreeCover` for `t₁ → t₂` from `GEmb Empty.elim t₁.toGTree t₂.toGTree`,
proved by strong induction on `t₂.pins.length`. -/
private theorem gEmb_implies_treeCover {k : ℕ}
    {h₁ h₂ : CopyHistory} {lvl₁ lvl₂ : ℕ → Fin k} :
    ∀ (n : ℕ) {t₁ t₂ : QTree k}, t₂.pins.length ≤ n →
      ValidQTree h₁ lvl₁ t₁ → ValidQTree h₂ lvl₂ t₂ →
      GEmb Empty.elim t₁.toGTree t₂.toGTree →
      Nonempty (TreeCover h₁ lvl₁ t₁ h₂ lvl₂ t₂) := by
  intro n
  induction n with
  | zero =>
    intro t₁ t₂ hn _ _ _
    cases t₂ with
    | node _ _ _ => simp [QTree.pins] at hn
  | succ n ih =>
    intro t₁ t₂ hn hv₁ hv₂ hemb
    cases hv₁ with
    | @node r₁ cs₁ hnd₁ hanc₁ hdisj₁ hcs₁ =>
    cases hv₂ with
    | @node r₂ cs₂ hnd₂ hanc₂ hdisj₂ hcs₂ =>
    generalize hgt₁ : (QTree.node r₁ (lvl₁ r₁) cs₁).toGTree = gt₁ at hemb
    generalize hgt₂ : (QTree.node r₂ (lvl₂ r₂) cs₂).toGTree = gt₂ at hemb
    cases hemb with
    | leaf => simp [QTree.toGTree] at hgt₁
    | diveLeaf => simp [QTree.toGTree] at hgt₁
    | diveNode hll hc₂_mem hsub =>
      simp only [QTree.toGTree] at hgt₁ hgt₂
      injection hgt₁ with hl1 hcs1_eq
      injection hgt₂ with hl2 hcs2_eq
      subst hl1; subst hl2; subst hcs1_eq; subst hcs2_eq
      rw [List.mem_map] at hc₂_mem
      obtain ⟨c₂, hc₂, rfl⟩ := hc₂_mem
      have hc₂_len : c₂.pins.length ≤ n := by
        have hmem_len := mem_pins_length_le_qForestPins hc₂
        rw [qTree_pins_length] at hn
        omega
      have hsub' : GEmb Empty.elim (QTree.node r₁ (lvl₁ r₁) cs₁).toGTree c₂.toGTree := by
        simpa only [QTree.toGTree] using hsub
      obtain ⟨tc⟩ := ih hc₂_len (ValidQTree.node hnd₁ hanc₁ hdisj₁ hcs₁) (hcs₂ c₂ hc₂) hsub'
      obtain ⟨f₀, hsm, hlvl, hp1, hrg, hig⟩ := shift_treeCover_into_forest hc₂ hdisj₂ tc
      let t₁' := QTree.node r₁ (lvl₁ r₁) cs₁
      let t₂' := QTree.node r₂ (lvl₂ r₂) cs₂
      let f : Fin t₁'.pins.length → Fin t₂'.pins.length :=
        fun i => ⟨(f₀ i).1 + 1, by simp only [t₂', qTree_pins_length]; exact Nat.succ_lt_succ (f₀ i).2⟩
      have hget : ∀ i : Fin t₁'.pins.length, t₂'.pins[(f i).1] = (qForestPins cs₂)[(f₀ i).1] :=
        fun _ => by simp only [t₂', f, qTree_pins_succ]
      refine ⟨⟨f, fun i j hij => Nat.succ_lt_succ (hsm hij), ?_, ?_, ?_, ?_⟩⟩
      · intro i; rw [hget i]; exact hlvl i
      · intro i j hij; rw [hget i, hget j]; exact hp1 i j hij
      · intro h0 v hvanc hvne
        rcases v with ⟨v_val, hv_lt⟩
        cases v_val with
        | zero =>
          simp only [qTree_pins_zero]
          exact hll
        | succ v' =>
          have hv'_lt : v' < (qForestPins cs₂).length := by rw [qTree_pins_length] at hv_lt; omega
          have hvget : t₂'.pins[v' + 1]'hv_lt = (qForestPins cs₂)[v'] := by simp only [t₂', qTree_pins_succ]
          rw [hvget, hget ⟨0, h0⟩] at hvanc
          rw [hvget]
          exact hrg h0 ⟨v', hv'_lt⟩ hvanc (fun heq => hvne (Fin.ext (by
            simp only [f]; have := congrArg Fin.val heq; dsimp at this; omega)))
      · intro i j hij hanc v hv1 hv2 hvne
        rcases v with ⟨v_val, hv_lt⟩
        cases v_val with
        | zero =>
          have h0 : t₂'.pins[0]'hv_lt = r₂ := by simp only [t₂', qTree_pins_zero]
          rw [h0] at hv1
          exact absurd hv1 (validQTree_not_anc_root (ValidQTree.node hnd₂ hanc₂ hdisj₂ hcs₂)
            (f i).2 (by simp [f]))
        | succ v' =>
          have hv'_lt : v' < (qForestPins cs₂).length := by rw [qTree_pins_length] at hv_lt; omega
          have hvget : t₂'.pins[v' + 1]'hv_lt = (qForestPins cs₂)[v'] := by simp only [t₂', qTree_pins_succ]
          rw [hvget, hget i] at hv1
          rw [hvget, hget j] at hv2
          rw [hvget]
          exact hig i j hij hanc ⟨v', hv'_lt⟩ hv1 hv2 (fun heq => hvne (Fin.ext (by
            simp only [f]; have := congrArg Fin.val heq; dsimp at this; omega)))
    | matchNode hsub =>
      simp only [QTree.toGTree] at hgt₁ hgt₂
      injection hgt₁ with hl1 hcs1_eq
      injection hgt₂ with hl2 hcs2_eq
      have hl_eq : lvl₁ r₁ = lvl₂ r₂ := hl1.trans hl2.symm
      rw [← hcs1_eq, ← hcs2_eq] at hsub
      -- Build a `ForestCover` from `cs₁` to `cs₂` AND also track child-root gap via `SublistForall₂`
      have hcs₂_len : ∀ c ∈ cs₂, c.pins.length ≤ n := by
        intro c hc
        have hmem_len := mem_pins_length_le_qForestPins hc
        rw [qTree_pins_length] at hn
        omega
      -- Strengthened induction on `SublistForall₂` for children: gives `ForestCover` PLUS
      -- for any `j` in `cs₁` and `v` in `cs₂` with `CopyAnc h₂ v (f j)`, either `v` is above
      -- the image of `j`'s child root (so child root level ≤ lvl v) or inside `j`'s child!
      have hchildren : ∀ {A B : List (QTree k)},
          (∀ c ∈ A, ValidQTree h₁ lvl₁ c) →
          (∀ c ∈ B, ValidQTree h₂ lvl₂ c) →
          (∀ c ∈ B, c.pins.length ≤ n) →
          (A.map QTree.pins).Pairwise
            (fun l₁ l₂ => ∀ x ∈ l₁, ∀ y ∈ l₂, ¬ CopyAnc h₁ x y ∧ ¬ CopyAnc h₁ y x) →
          (B.map QTree.pins).Pairwise
            (fun l₁ l₂ => ∀ x ∈ l₁, ∀ y ∈ l₂, ¬ CopyAnc h₂ x y ∧ ¬ CopyAnc h₂ y x) →
          List.SublistForall₂ (GEmb Empty.elim) (A.map QTree.toGTree) (B.map QTree.toGTree) →
          ∃ fc : ForestCover h₁ lvl₁ A h₂ lvl₂ B,
            ∀ (j : Fin (qForestPins A).length) (v : Fin (qForestPins B).length),
              CopyAnc h₂ (qForestPins B)[v.1] (qForestPins B)[(fc.f j).1] →
              ∃ z : Fin (qForestPins A).length,
                CopyAnc h₁ (qForestPins A)[z.1] (qForestPins A)[j.1] ∧
                (lvl₁ (qForestPins A)[z.1]).val ≤ (lvl₂ (qForestPins B)[v.1]).val := by
        intro A B
        induction A generalizing B with
        | nil =>
          intro _ _ _ _ _ _
          exact ⟨⟨fun i => Fin.elim0 (by simpa [qForestPins] using i),
            fun i => Fin.elim0 (by simpa [qForestPins] using i),
            fun i => Fin.elim0 (by simpa [qForestPins] using i),
            fun i => Fin.elim0 (by simpa [qForestPins] using i),
            fun i => Fin.elim0 (by simpa [qForestPins] using i)⟩,
            fun j => Fin.elim0 (by simpa [qForestPins] using j)⟩
        | cons a as ihA =>
          intro hA hB hBlen hdA hdB hsf
          induction B with
          | nil => cases hsf
          | cons b bs ihB =>
            simp only [List.map_cons] at hdA hdB hsf
            rw [List.pairwise_cons] at hdA hdB
            cases hsf with
            | cons hab htl =>
              obtain ⟨tc⟩ := ih (hBlen b (by simp)) (hA a (by simp)) (hB b (by simp)) hab
              obtain ⟨fc, htop⟩ := ihA (fun c hc => hA c (by simp [hc]))
                (fun c hc => hB c (by simp [hc])) (fun c hc => hBlen c (by simp [hc]))
                hdA.2 hdB.2 htl
              refine ⟨forestCover_cons hdA.1 hdB.1 tc fc, ?_⟩
              intro j v hvanc
              by_cases hj : j.1 < a.pins.length
              · have hget_fj : (qForestPins (b :: bs))[((forestCover_cons hdA.1 hdB.1 tc fc).f j).1] =
                    b.pins[(tc.f ⟨j.1, hj⟩).1] := by
                  have hval : ((forestCover_cons hdA.1 hdB.1 tc fc).f j).1 = (tc.f ⟨j.1, hj⟩).1 := by
                    simp only [forestCover_cons, dif_pos hj]
                  simp only [qForestPins_cons, hval]
                  exact List.getElem_append_left (tc.f ⟨j.1, hj⟩).2
                rw [hget_fj] at hvanc
                have hvlt : v.1 < b.pins.length := by
                  by_contra hge
                  have hmem_bs : (qForestPins (b :: bs))[v.1] ∈ qForestPins bs := by
                    simp only [qForestPins_cons]
                    rw [List.getElem_append_right (Nat.le_of_not_lt hge)]
                    exact List.getElem_mem _
                  unfold qForestPins at hmem_bs; rw [List.mem_flatten] at hmem_bs
                  obtain ⟨l, hl, hvl⟩ := hmem_bs
                  exact (hdB.1 l hl _ (List.getElem_mem (tc.f ⟨j.1, hj⟩).2) _ hvl).2 hvanc
                have hvget : (qForestPins (b :: bs))[v.1] = b.pins[v.1] := by
                  simp only [qForestPins_cons]
                  exact List.getElem_append_left hvlt
                rw [hvget] at hvanc ⊢
                have ha0 : 0 < a.pins.length := by cases a; simp [QTree.pins]
                have hanc_a0 : CopyAnc h₁ a.pins[0] a.pins[j.1] := by
                  cases hA a (by simp) with
                  | node _ hanc_a _ _ =>
                    simpa [QTree.pins] using hanc_a _ (List.getElem_mem hj)
                have hanc_f0 : CopyAnc h₂ b.pins[(tc.f ⟨0, ha0⟩).1] b.pins[(tc.f ⟨j.1, hj⟩).1] :=
                  tc.pres1 ⟨0, ha0⟩ ⟨j.1, hj⟩ hanc_a0
                rcases (copyAnc_isForest h₂).bwd_linear hanc_f0 hvanc with hf0v | hvf0
                · by_cases hveq : (⟨v.1, hvlt⟩ : Fin b.pins.length) = tc.f ⟨0, ha0⟩
                  · refine ⟨⟨0, by simp only [qForestPins_cons, List.length_append]; omega⟩, ?_, ?_⟩
                    · simp only [qForestPins_cons,
                        List.getElem_append_left ha0, List.getElem_append_left hj]
                      exact hanc_a0
                    · simp only [qForestPins_cons, List.getElem_append_left ha0]
                      have hveq_val : v.1 = (tc.f ⟨0, ha0⟩).1 := congrArg Fin.val hveq
                      have hlvl0 := tc.lvl_eq ⟨0, ha0⟩
                      have hpin_eq : b.pins[(tc.f ⟨0, ha0⟩).1] = b.pins[v.1] := by
                        congr 1; exact hveq_val.symm
                      rw [hpin_eq] at hlvl0
                      exact le_of_eq (congrArg Fin.val hlvl0)
                  · by_cases hj0 : (⟨0, ha0⟩ : Fin a.pins.length) = ⟨j.1, hj⟩
                    · have hfj_eq : b.pins[(tc.f ⟨j.1, hj⟩).1] = b.pins[(tc.f ⟨0, ha0⟩).1] := by
                        congr 1; exact congrArg (fun x => (tc.f x).1) hj0.symm
                      rw [hfj_eq] at hvanc
                      exact absurd (Fin.ext ((List.Nodup.getElem_inj_iff (by
                        cases hB b (by simp); assumption)).mp
                        ((copyAnc_isForest h₂).antisymm hf0v hvanc)).symm) hveq
                    · obtain ⟨z, _, _, hzj, hlvlz⟩ := tc.inner_gap ⟨0, ha0⟩ ⟨j.1, hj⟩ hj0 hanc_a0
                        ⟨v.1, hvlt⟩ hf0v hvanc hveq
                      refine ⟨⟨z.1, by simp only [qForestPins_cons, List.length_append]; exact Nat.lt_of_lt_of_le z.2 (Nat.le_add_right _ _)⟩, ?_, ?_⟩
                      · simp only [qForestPins_cons,
                          List.getElem_append_left z.2, List.getElem_append_left hj]
                        exact hzj
                      · simp only [qForestPins_cons, List.getElem_append_left z.2]
                        exact hlvlz
                · by_cases hveq : (⟨v.1, hvlt⟩ : Fin b.pins.length) = tc.f ⟨0, ha0⟩
                  · refine ⟨⟨0, by simp only [qForestPins_cons, List.length_append]; omega⟩, ?_, ?_⟩
                    · simp only [qForestPins_cons,
                        List.getElem_append_left ha0, List.getElem_append_left hj]
                      exact hanc_a0
                    · simp only [qForestPins_cons, List.getElem_append_left ha0]
                      have hveq_val : v.1 = (tc.f ⟨0, ha0⟩).1 := congrArg Fin.val hveq
                      have hlvl0 := tc.lvl_eq ⟨0, ha0⟩
                      have hpin_eq : b.pins[(tc.f ⟨0, ha0⟩).1] = b.pins[v.1] := by
                        congr 1; exact hveq_val.symm
                      rw [hpin_eq] at hlvl0
                      exact le_of_eq (congrArg Fin.val hlvl0)
                  · refine ⟨⟨0, by simp only [qForestPins_cons, List.length_append]; omega⟩, ?_, ?_⟩
                    · simp only [qForestPins_cons,
                        List.getElem_append_left ha0, List.getElem_append_left hj]
                      exact hanc_a0
                    · simp only [qForestPins_cons, List.getElem_append_left ha0]
                      exact tc.root_gap ha0 ⟨v.1, hvlt⟩ hvf0 hveq
              · have hj' : j.1 - a.pins.length < (qForestPins as).length := by
                  have := j.2
                  simp only [qForestPins_cons, List.length_append] at this
                  omega
                have hget_fj : (qForestPins (b :: bs))[((forestCover_cons hdA.1 hdB.1 tc fc).f j).1] =
                    (qForestPins bs)[(fc.f ⟨j.1 - a.pins.length, hj'⟩).1] := by
                  have hval : ((forestCover_cons hdA.1 hdB.1 tc fc).f j).1 =
                      b.pins.length + (fc.f ⟨j.1 - a.pins.length, hj'⟩).1 := by
                    simp only [forestCover_cons, dif_neg hj]
                  simp only [qForestPins_cons, hval]
                  rw [List.getElem_append_right (Nat.le_add_right _ _)]
                  simp
                rw [hget_fj] at hvanc
                have hvge : b.pins.length ≤ v.1 := by
                  by_contra hlt
                  have hvlt := Nat.lt_of_not_le hlt
                  have hmem_b : (qForestPins (b :: bs))[v.1] ∈ b.pins := by
                    simp only [qForestPins_cons]
                    rw [List.getElem_append_left hvlt]
                    exact List.getElem_mem _
                  have hmem_bs : (qForestPins bs)[(fc.f ⟨j.1 - a.pins.length, hj'⟩).1] ∈ qForestPins bs :=
                    List.getElem_mem _
                  unfold qForestPins at hmem_bs; rw [List.mem_flatten] at hmem_bs
                  obtain ⟨l, hl, hfl⟩ := hmem_bs
                  exact (hdB.1 l hl _ hmem_b _ hfl).1 hvanc
                have hv' : v.1 - b.pins.length < (qForestPins bs).length := by
                  have := v.2
                  simp only [qForestPins_cons, List.length_append] at this
                  omega
                have hvget : (qForestPins (b :: bs))[v.1] = (qForestPins bs)[v.1 - b.pins.length] := by
                  simp only [qForestPins_cons]
                  exact List.getElem_append_right hvge
                rw [hvget] at hvanc ⊢
                obtain ⟨z, hzj, hlvlz⟩ := htop ⟨j.1 - a.pins.length, hj'⟩ ⟨v.1 - b.pins.length, hv'⟩ hvanc
                refine ⟨⟨a.pins.length + z.1, by simp only [qForestPins_cons, List.length_append]; exact Nat.add_lt_add_left z.2 _⟩, ?_, ?_⟩
                · simp only [qForestPins_cons]
                  rw [List.getElem_append_right (Nat.le_add_right _ _),
                    List.getElem_append_right (Nat.le_of_not_lt hj)]
                  simpa only [Nat.add_sub_cancel_left] using hzj
                · simp only [qForestPins_cons]
                  rw [List.getElem_append_right (Nat.le_add_right _ _)]
                  simpa only [Nat.add_sub_cancel_left] using hlvlz
            | cons_right htl =>
              obtain ⟨fc, htop⟩ := ihB (fun c hc => hB c (by simp [hc]))
                (fun c hc => hBlen c (by simp [hc])) hdB.2 htl
              refine ⟨forestCover_cons_right hdB.1 fc, ?_⟩
              intro j v hvanc
              have hget_fj : (qForestPins (b :: bs))[((forestCover_cons_right hdB.1 fc).f j).1] =
                  (qForestPins bs)[(fc.f j).1] := by
                simp only [forestCover_cons_right, qForestPins_cons]
                rw [List.getElem_append_right (Nat.le_add_right _ _)]
                simp
              rw [hget_fj] at hvanc
              have hvge : b.pins.length ≤ v.1 := by
                by_contra hlt
                have hvlt := Nat.lt_of_not_le hlt
                have hmem_b : (qForestPins (b :: bs))[v.1] ∈ b.pins := by
                  simp only [qForestPins_cons]
                  rw [List.getElem_append_left hvlt]
                  exact List.getElem_mem _
                have hmem_bs : (qForestPins bs)[(fc.f j).1] ∈ qForestPins bs := List.getElem_mem _
                unfold qForestPins at hmem_bs; rw [List.mem_flatten] at hmem_bs
                obtain ⟨l, hl, hfl⟩ := hmem_bs
                exact (hdB.1 l hl _ hmem_b _ hfl).1 hvanc
              have hv' : v.1 - b.pins.length < (qForestPins bs).length := by
                have := v.2
                simp only [qForestPins_cons, List.length_append] at this
                omega
              have hvget : (qForestPins (b :: bs))[v.1] = (qForestPins bs)[v.1 - b.pins.length] := by
                simp only [qForestPins_cons]
                exact List.getElem_append_right hvge
              rw [hvget] at hvanc ⊢
              exact htop j ⟨v.1 - b.pins.length, hv'⟩ hvanc
      obtain ⟨fc, htop⟩ := hchildren hcs₁ hcs₂ hcs₂_len hdisj₁ hdisj₂ hsub
      let t₁' := QTree.node r₁ (lvl₁ r₁) cs₁
      let t₂' := QTree.node r₂ (lvl₂ r₂) cs₂
      let f : Fin t₁'.pins.length → Fin t₂'.pins.length := fun i =>
        match hi : i.1 with
        | 0 => ⟨0, by simp [t₂']⟩
        | i' + 1 =>
          ⟨(fc.f ⟨i', by have := i.2; simp only [t₁', qTree_pins_length] at this; omega⟩).1 + 1,
           by simp only [t₂', qTree_pins_length]; exact Nat.succ_lt_succ (fc.f _).2⟩
      refine ⟨⟨f, ?_, ?_, ?_, ?_, ?_⟩⟩
      · intro i j hij
        rcases i with ⟨i_val, hi_lt⟩
        rcases j with ⟨j_val, hj_lt⟩
        cases i_val with
        | zero =>
          cases j_val with
          | zero => exact absurd hij (Nat.lt_irrefl 0)
          | succ j' => exact Nat.zero_lt_succ _
        | succ i' =>
          cases j_val with
          | zero => exact absurd hij (Nat.not_lt_zero _)
          | succ j' =>
            have hi'_lt : i' < (qForestPins cs₁).length := by rw [qTree_pins_length] at hi_lt; omega
            have hj'_lt : j' < (qForestPins cs₁).length := by rw [qTree_pins_length] at hj_lt; omega
            exact Nat.succ_lt_succ (fc.strictMono (show (⟨i', hi'_lt⟩ : Fin _) < ⟨j', hj'_lt⟩ from by
              show i' < j'; exact Nat.lt_of_succ_lt_succ hij))
      · intro i
        rcases i with ⟨i_val, hi_lt⟩
        cases i_val with
        | zero => simp only [f, qTree_pins_zero]; exact hl_eq
        | succ i' =>
          have hi'_lt : i' < (qForestPins cs₁).length := by rw [qTree_pins_length] at hi_lt; omega
          simp only [f, qTree_pins_succ]
          exact fc.lvl_eq ⟨i', hi'_lt⟩
      · intro i j hanc
        rcases i with ⟨i_val, hi_lt⟩
        cases i_val with
        | zero =>
          simp only [f, qTree_pins_zero]
          exact validQTree_root_anc (ValidQTree.node hnd₂ hanc₂ hdisj₂ hcs₂) (f j).2
        | succ i' =>
          rcases j with ⟨j_val, hj_lt⟩
          cases j_val with
          | zero =>
            simp only [qTree_pins_zero] at hanc
            exact absurd hanc (validQTree_not_anc_root (ValidQTree.node hnd₁ hanc₁ hdisj₁ hcs₁)
              hi_lt (by omega))
          | succ j' =>
            have hi'_lt : i' < (qForestPins cs₁).length := by rw [qTree_pins_length] at hi_lt; omega
            have hj'_lt : j' < (qForestPins cs₁).length := by rw [qTree_pins_length] at hj_lt; omega
            simp only [qTree_pins_succ] at hanc
            simp only [f, qTree_pins_succ]
            exact fc.pres1 ⟨i', hi'_lt⟩ ⟨j', hj'_lt⟩ hanc
      · intro h0 v hvanc hvne
        have hf0 : (f ⟨0, h0⟩).1 = 0 := rfl
        have h0' : t₂'.pins[(f ⟨0, h0⟩).1] = r₂ := by simp only [t₂', f, qTree_pins_zero]
        rw [h0'] at hvanc
        have hv0 : v.1 = 0 := by
          by_contra hne
          exact validQTree_not_anc_root (ValidQTree.node hnd₂ hanc₂ hdisj₂ hcs₂) v.2 hne hvanc
        exact absurd (Fin.ext (hv0.trans hf0.symm)) hvne
      · intro i j hij hanc v hv1 hv2 hvne
        rcases v with ⟨v_val, hv_lt⟩
        cases v_val with
        | zero =>
          rcases i with ⟨i_val, hi_lt⟩
          cases i_val with
          | zero => exact absurd (Fin.ext rfl) hvne
          | succ i' =>
            simp only [qTree_pins_zero] at hv1
            exact absurd hv1 (validQTree_not_anc_root (ValidQTree.node hnd₂ hanc₂ hdisj₂ hcs₂)
              (f ⟨i' + 1, hi_lt⟩).2 (by simp [f]))
        | succ v' =>
          have hv'_lt : v' < (qForestPins cs₂).length := by rw [qTree_pins_length] at hv_lt; omega
          rcases i with ⟨i_val, hi_lt⟩
          cases i_val with
          | zero =>
            rcases j with ⟨j_val, hj_lt⟩
            cases j_val with
            | zero => exact absurd (Fin.ext rfl) hij
            | succ j' =>
              have hj'_lt : j' < (qForestPins cs₁).length := by rw [qTree_pins_length] at hj_lt; omega
              simp only [f, qTree_pins_succ] at hv2
              obtain ⟨z, hzj, hlvlz⟩ := htop ⟨j', hj'_lt⟩ ⟨v', hv'_lt⟩ hv2
              let z' : Fin t₁'.pins.length := ⟨z.1 + 1, by
                simp only [t₁', qTree_pins_length]; exact Nat.succ_lt_succ z.2⟩
              refine ⟨z', fun heq => by have := congrArg Fin.val heq; simp only [z'] at this; omega,
                ?_, ?_, ?_⟩
              · simp only [qTree_pins_zero]
                exact validQTree_root_anc (ValidQTree.node hnd₁ hanc₁ hdisj₁ hcs₁) z'.2
              · simp only [z', qTree_pins_succ]; exact hzj
              · simp only [z', qTree_pins_succ]; exact hlvlz
          | succ i' =>
            rcases j with ⟨j_val, hj_lt⟩
            cases j_val with
            | zero =>
              simp only [qTree_pins_zero] at hanc
              exact absurd hanc (validQTree_not_anc_root (ValidQTree.node hnd₁ hanc₁ hdisj₁ hcs₁)
                hi_lt (by omega))
            | succ j' =>
              have hi'_lt : i' < (qForestPins cs₁).length := by rw [qTree_pins_length] at hi_lt; omega
              have hj'_lt : j' < (qForestPins cs₁).length := by rw [qTree_pins_length] at hj_lt; omega
              simp only [qTree_pins_succ] at hanc
              simp only [f, qTree_pins_succ] at hv1 hv2
              obtain ⟨z, hzi, hiz, hzj, hlvlz⟩ := fc.inner_gap ⟨i', hi'_lt⟩ ⟨j', hj'_lt⟩
                (fun heq => hij (Fin.ext (congrArg (· + 1) (Fin.mk.inj heq))))
                hanc ⟨v', hv'_lt⟩ hv1 hv2
                (fun heq => hvne (Fin.ext (by simp only [f]; exact congrArg (· + 1) (congrArg Fin.val heq))))
              let z' : Fin t₁'.pins.length := ⟨z.1 + 1, by
                simp only [t₁', qTree_pins_length]; exact Nat.succ_lt_succ z.2⟩
              refine ⟨z', fun heq => hzi (Fin.ext (Nat.succ.inj (show z.1 + 1 = i' + 1 from Fin.mk.inj heq))),
                ?_, ?_, ?_⟩
              · simp only [z', qTree_pins_succ]; exact hiz
              · simp only [z', qTree_pins_succ]; exact hzj
              · simp only [z', qTree_pins_succ]; exact hlvlz

/-- Forest-level covering extraction from `List.SublistForall₂ (GEmb Empty.elim)`. -/
private theorem gForest_emb_implies_forestCover {k : ℕ}
    {h₁ h₂ : CopyHistory} {lvl₁ lvl₂ : ℕ → Fin k} {F₁ F₂ : List (QTree k)}
    (hv₁ : ValidQForest h₁ lvl₁ F₁) (hv₂ : ValidQForest h₂ lvl₂ F₂)
    (hemb : List.SublistForall₂ (GEmb Empty.elim) (qForestToGForest F₁) (qForestToGForest F₂)) :
    Nonempty (ForestCover h₁ lvl₁ F₁ h₂ lvl₂ F₂) := by
  induction F₁ generalizing F₂ with
  | nil =>
    exact ⟨⟨fun i => Fin.elim0 (by simpa [qForestPins] using i),
      fun i => Fin.elim0 (by simpa [qForestPins] using i),
      fun i => Fin.elim0 (by simpa [qForestPins] using i),
      fun i => Fin.elim0 (by simpa [qForestPins] using i),
      fun i => Fin.elim0 (by simpa [qForestPins] using i)⟩⟩
  | cons t₁ ts₁ ih₁ =>
    induction F₂ with
    | nil => cases hemb
    | cons t₂ ts₂ ih₂ =>
      have hd₁ := hv₁.disj
      have hd₂ := hv₂.disj
      simp only [List.map_cons, List.pairwise_cons] at hd₁ hd₂
      simp only [qForestToGForest, List.map_cons] at hemb
      cases hemb with
      | cons ht htl =>
        obtain ⟨tc⟩ := gEmb_implies_treeCover t₂.pins.length le_rfl
          (hv₁.trees t₁ (by simp)) (hv₂.trees t₂ (by simp)) ht
        have hv₁' : ValidQForest h₁ lvl₁ ts₁ :=
          ⟨(List.nodup_append.mp (by simpa [qForestPins] using hv₁.nd)).2.1,
           hd₁.2, fun t h => hv₁.trees t (by simp [h])⟩
        have hv₂' : ValidQForest h₂ lvl₂ ts₂ :=
          ⟨(List.nodup_append.mp (by simpa [qForestPins] using hv₂.nd)).2.1,
           hd₂.2, fun t h => hv₂.trees t (by simp [h])⟩
        obtain ⟨fc⟩ := ih₁ hv₁' hv₂' htl
        exact ⟨forestCover_cons hd₁.1 hd₂.1 tc fc⟩
      | cons_right htl =>
        have hv₂' : ValidQForest h₂ lvl₂ ts₂ :=
          ⟨(List.nodup_append.mp (by simpa [qForestPins] using hv₂.nd)).2.1,
           hd₂.2, fun t h => hv₂.trees t (by simp [h])⟩
        obtain ⟨fc⟩ := ih₂ hv₂' htl
        exact ⟨forestCover_cons_right hd₂.1 fc⟩

/-- **COVERING TRANSFER THEOREM:** Any `GEmb` forest embedding between the forgotten
`GTree k Empty` forests of two derived Qi computation diagrams induces a full `DoubleCover`
(strictly order-preserving on derived points, preserving `DerivedR1`, `DerivedR2`, and levels). -/
theorem gForest_emb_implies_doubleCover {k : ℕ} (D₁ D₂ : DerivedQiDiagram k)
    (hemb : List.SublistForall₂ (GEmb Empty.elim)
      (qForestToGForest (buildForest D₁.hist D₁.M D₁.lvl))
      (qForestToGForest (buildForest D₂.hist D₂.M D₂.lvl))) :
    DoubleCover D₁ D₂ := by
  obtain ⟨fc⟩ := gForest_emb_implies_forestCover
    (buildForest_valid D₁.hist D₁.M D₁.lvl) (buildForest_valid D₂.hist D₂.M D₂.lvl) hemb
  have hlen₁ : (derivedPins D₁.hist D₁.M D₁.lvl).length = D₁.M + 1 :=
    derivedPins_length D₁.hist D₁.M D₁.lvl
  have hlen₂ : (derivedPins D₂.hist D₂.M D₂.lvl).length = D₂.M + 1 :=
    derivedPins_length D₂.hist D₂.M D₂.lvl
  let cast₁ : Fin (D₁.M + 1) → Fin (qForestPins (buildForest D₁.hist D₁.M D₁.lvl)).length :=
    fun i => ⟨i.1, hlen₁.symm ▸ i.2⟩
  let cast₂ : Fin (qForestPins (buildForest D₂.hist D₂.M D₂.lvl)).length → Fin (D₂.M + 1) :=
    fun i => ⟨i.1, hlen₂ ▸ i.2⟩
  let f : Fin (D₁.M + 1) → Fin (D₂.M + 1) := fun i => cast₂ (fc.f (cast₁ i))
  have hf_sm : StrictMono f := fun i j hij => fc.strictMono hij
  have hf_r1 : ∀ i j : Fin (D₁.M + 1),
      DerivedR1 D₁.hist D₁.M D₁.lvl i.1 j.1 →
      DerivedR1 D₂.hist D₂.M D₂.lvl (f i).1 (f j).1 := by
    intro i j hr
    rcases hr with heq | ⟨hi, hj, hanc⟩
    · have : i = j := Fin.ext heq; subst this; exact Or.inl rfl
    · exact Or.inr ⟨(fc.f (cast₁ i)).2, (fc.f (cast₁ j)).2, fc.pres1 (cast₁ i) (cast₁ j) hanc⟩
  have hf_lvl : ∀ i : Fin (D₁.M + 1),
      DerivedLvl D₁.hist D₁.M D₁.lvl i.1 = DerivedLvl D₂.hist D₂.M D₂.lvl (f i).1 := by
    intro i
    unfold DerivedLvl derivedPins
    rw [dif_pos (cast₁ i).2, dif_pos (fc.f (cast₁ i)).2]
    exact congrArg Fin.val (fc.lvl_eq (cast₁ i))
  refine ⟨f, hf_sm, hf_r1, ?_, hf_lvl⟩
  intro i j hr2
  rcases hr2 with heq | ⟨hr1, hgap⟩
  · have : i = j := Fin.ext heq; subst this; exact Or.inl rfl
  · by_cases hij : i = j
    · subst hij; exact Or.inl rfl
    · refine Or.inr ⟨hf_r1 i j hr1, fun v hv1 hv2 hvne => ?_⟩
      rcases hr1 with heq | ⟨hi₁, hj₁, hanc₁⟩
      · exact absurd (Fin.ext heq) hij
      rcases hv1 with hveq | ⟨_, hv₂, hanc_iv⟩
      · exact absurd hveq.symm hvne
      rcases hv2 with hveq2 | ⟨_, hj₂, hanc_vj⟩
      · -- `v = (f j).1`, so `z = j` works directly!
        have hlt := hgap j.1 (Or.inr ⟨hi₁, hj₁, hanc₁⟩) (Or.inl rfl)
          (fun h => hij (Fin.ext h.symm))
        rw [hf_lvl i, hf_lvl j] at hlt
        rwa [← hveq2] at hlt
      · obtain ⟨z, hzi, hiz, hzj, hlvlz⟩ := fc.inner_gap (cast₁ i) (cast₁ j)
          (fun h => hij (Fin.ext (Fin.mk.inj h))) hanc₁ ⟨v, hv₂⟩ hanc_iv hanc_vj
          (fun h => hvne (congrArg Fin.val h))
        have hlt := hgap z.1 (Or.inr ⟨hi₁, z.2, hiz⟩) (Or.inr ⟨z.2, hj₁, hzj⟩)
          (fun h => hzi (Fin.ext h))
        have hi_eq : DerivedLvl D₁.hist D₁.M D₁.lvl i.1 = DerivedLvl D₂.hist D₂.M D₂.lvl (f i).1 :=
          hf_lvl i
        rw [hi_eq] at hlt
        unfold DerivedLvl derivedPins at hlt ⊢
        rw [dif_pos z.2] at hlt
        have hv₂' : v < (qForestPins (buildForest D₂.hist D₂.M D₂.lvl)).length := hv₂
        rw [dif_pos hv₂']
        exact lt_of_lt_of_le hlt hlvlz

/-- **MAIN WQO TRANSFER THEOREM (`DOUBLETREE`):**
For every finite level bound `k : ℕ`, the class of ALL derived Qi computation double-forests
`DerivedQiDiagram k` (arbitrary multi-pin `CopyHistory`s with `Fin k` transition tags) is
**well-quasi-ordered under Carlson's double-forest covering `DoubleCover`**. -/
theorem derivedQi_wqo (k : ℕ) : WellQuasiOrdered (DoubleCover (k := k)) := by
  intro seq
  let gseq : ℕ → List (GTree k Empty) :=
    fun n => qForestToGForest (buildForest (seq n).hist (seq n).M (seq n).lvl)
  obtain ⟨i, j, hij, hemb⟩ := gForest_wqo k gseq
  exact ⟨i, j, hij, gForest_emb_implies_doubleCover (seq i) (seq j) hemb⟩

/-! ### 5. Concrete Instantiation (`E`/`M`-Tagged Histories, `P_cross`) & `R1Calculator` Checks -/

/-- A Qi copy step tagged with its transition kind (e.g. `k = 2`: `0` = `E`/base, `1` = `M`). -/
structure TaggedStep (k : ℕ) where
  step : CopyStep
  tag : Fin k

/-- Transition level assigned to each pin by a tagged Qi copy history (newest matching step wins;
base pins receive `0` when `0 < k`). -/
def taggedLevel {k : ℕ} (hk : 0 < k) : List (TaggedStep k) → ℕ → Fin k
  | [], _ => ⟨0, hk⟩
  | ts :: rest, j =>
    match ts.step.parent j with
    | some _ => ts.tag
    | none => taggedLevel hk rest j

/-- Convert a tagged Qi history into a `DerivedQiDiagram k`. -/
def ofTaggedHistory {k : ℕ} (hk : 0 < k) (th : List (TaggedStep k)) (M : ℕ) :
    DerivedQiDiagram k :=
  ⟨th.map TaggedStep.step, M, taggedLevel hk th⟩

/-- `E`/`M`-tagged derived Qi diagrams (`k = 2`) are unconditionally WQO under `DoubleCover`. -/
theorem emTaggedQi_wqo :
    WellQuasiOrdered (fun (D₁ D₂ : List (TaggedStep 2) × ℕ) =>
      DoubleCover (ofTaggedHistory (by decide) D₁.1 D₁.2)
                  (ofTaggedHistory (by decide) D₂.1 D₂.2)) := by
  intro seq
  obtain ⟨i, j, hij, hcov⟩ := derivedQi_wqo 2 (fun n => ofTaggedHistory (by decide) (seq n).1 (seq n).2)
  exact ⟨i, j, hij, hcov⟩

/-- On `P_cross`'s multi-pin copy step `step_cross = ⟨1, 3⟩` (which BROKE `IsConvex` and
`NonCrossing` on raw pin indices in `DoubleTreeQiDiagrams`), the derived preorder double-forest
satisfies ALL SIX laws of `IsOrderedDoubleForest` and `NonCrossing`. -/
theorem P_cross_derived_isOrderedDoubleForest :
    let D := ofTaggedHistory (k := 2) (by decide) [⟨step_cross, ⟨1, by decide⟩⟩] 5
    IsOrderedDoubleForest (DerivedR1 D.hist D.M D.lvl) (DerivedR2 D.hist D.M D.lvl) ∧
    NonCrossing (DerivedR1 D.hist D.M D.lvl) :=
  ⟨derived_isOrderedDoubleForest _ _ _, derived_nonCrossing _ _ _⟩

/-! ### Concrete `< ε₀` Corroboration via `R1Calculator` (`by decide`) -/

private def nZero : ONote := ONote.zero
private def nOne : ONote := ONote.oadd ONote.zero 1 ONote.zero
private def nOmega : ONote := ONote.oadd nOne 1 ONote.zero
private def nOmegaPlus1 : ONote := ONote.oadd nOne 1 nOne
private def nOmegaSq : ONote := ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1 ONote.zero
private def nOmegaSqPlus2 : ONote := ONote.oadd (ONote.oadd ONote.zero 2 ONote.zero) 1
  (ONote.oadd ONote.zero 2 ONote.zero)

theorem r1calc_doubletree_derived_checks :
    R1Calculator.endpoint nZero = nZero ∧
    R1Calculator.endpoint nOne = nOne ∧
    R1Calculator.endpoint nOmega = nOmegaPlus1 ∧
    R1Calculator.endpoint nOmegaSq = nOmegaSqPlus2 := by
  decide

/-! ### Axiom Audits -/

#print axioms estep_length
#print axioms estep_width_doubles
#print axioms eiter_width_pow
#print axioms P_lim_case_limit
#print axioms P_lim_E_two_exists
#print axioms no_unitWidth_E_closed_fragment
#print axioms gapRel_isForest
#print axioms gapRel_isOrderedDoubleForest
#print axioms mem_derivedPins_iff
#print axioms derivedPins_nodup
#print axioms derivedPins_length
#print axioms derived_isOrderedDoubleForest
#print axioms derived_nonCrossing
#print axioms gForest_emb_implies_doubleCover
#print axioms derivedQi_wqo
#print axioms emTaggedQi_wqo
#print axioms P_cross_derived_isOrderedDoubleForest
#print axioms r1calc_doubletree_derived_checks

end LogicUnity.CrossRepo.DoubleTreeQiDerivedWQO
