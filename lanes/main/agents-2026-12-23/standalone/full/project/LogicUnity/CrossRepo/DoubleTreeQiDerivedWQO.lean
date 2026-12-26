-- Origin: logic-unity, module LogicUnity.CrossRepo.DoubleTreeQiDerivedWQO; 520 of 1875 lines, cut by cut.py.
-- Author: Gemini Web (producer in our notes).
import LogicUnity.CrossRepo.DoubleTreeQiDiagrams
import LogicUnity.TrackA.RawBLP

/-! # DoubleTreeQiDerivedWQO

40 of the 84 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DoubleTreeQiDerivedWQO:
`derivedPins`, `mem_derivedPins_iff`, `derivedPins_nodup`, `derivedPins_length`, `DerivedR1`, `DerivedR2`,
`derived_isOrderedDoubleForest`, `DerivedQiDiagram`.
-/

namespace LogicUnity.CrossRepo.DoubleTreeQiDerivedWQO

open LogicUnity.TrackA.Raw

open LogicUnity.CrossRepo.DoubleTreeQiDiagrams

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

/-- A rooted tree whose nodes carry an original Qi pin index and a transition level in `Fin k`. -/
inductive QTree (k : ℕ) where
  | node (pin : ℕ) (lvl : Fin k) (cs : List (QTree k))

/-- Preorder list of original pins in a `QTree`. -/
def QTree.pins {k : ℕ} : QTree k → List ℕ
  | .node p _ cs => p :: (cs.map QTree.pins).flatten

/-- Preorder pin list of a forest of `QTree`s. -/
def qForestPins {k : ℕ} (F : List (QTree k)) : List ℕ :=
  (F.map QTree.pins).flatten

@[simp] theorem qForestPins_nil {k : ℕ} : qForestPins ([] : List (QTree k)) = [] := rfl

@[simp] theorem qForestPins_cons {k : ℕ} (t : QTree k) (ts : List (QTree k)) :
    qForestPins (t :: ts) = t.pins ++ qForestPins ts := rfl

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

/-- A derived Qi computation diagram of level bound `k`: a `CopyHistory`, a pin bound `M`,
and a transition level tagging `lvl : ℕ → Fin k`. -/
structure DerivedQiDiagram (k : ℕ) where
  hist : CopyHistory
  M : ℕ
  lvl : ℕ → Fin k

end LogicUnity.CrossRepo.DoubleTreeQiDerivedWQO
