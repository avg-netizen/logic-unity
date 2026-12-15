import LogicUnity.CrossRepo.RnTopTargetMinima

/-!
# Anchored minima and serial composition of positive diagrams

An anchor is a strict lower bound for every point. Common-top diagrams have
pointwise least covers above any anchor whenever such a cover exists. The
anchor is retained as a parameter in finite-diagram reflection. Serial sums
then compose least covers by minimizing the right block above the left top.
These are positive-cover statements; absent requirements are not negations.
-/

namespace LogicUnity.CrossRepo.RnSerialMinima

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap
open LogicUnity.CrossRepo.RnExtentSuccessor
open LogicUnity.CrossRepo.RnExtentGap
open LogicUnity.CrossRepo.RnWrappingMinima
open LogicUnity.CrossRepo.RnTopTargetMinima
open LogicUnity.CrossRepo.RnFiniteDiagramCap
open LogicUnity.CrossRepo.RnUnitWrapping
open Proofs.N61

/-- A positive cover strictly above an ordinal anchor. -/
def CovAbove (rows : Rows) (P : Pat2) (a : Ord) (f : Fin P.n → Ord) : Prop :=
  Cov rows P f ∧ ∀ i, a < f i

/-- Independently minimized coordinates, with the anchor retained. -/
noncomputable def minimumAbove (rows : Rows) (P : Pat2) (a : Ord) : Fin P.n → Ord :=
  fun i => sInf {x | ∃ f, CovAbove rows P a f ∧ f i = x}

theorem minimumAbove_attained {rows : Rows} {P : Pat2} {a : Ord}
    (hne : ∃ f, CovAbove rows P a f) (i : Fin P.n) :
    ∃ f, CovAbove rows P a f ∧ f i = minimumAbove rows P a i := by
  obtain ⟨f, hf⟩ := hne
  exact csInf_mem (s := {x | ∃ g, CovAbove rows P a g ∧ g i = x})
    ⟨f i, f, hf, rfl⟩

theorem minimumAbove_le {rows : Rows} {P : Pat2} {a : Ord}
    {f : Fin P.n → Ord} (hf : CovAbove rows P a f) : minimumAbove rows P a ≤ f :=
  fun _ => csInf_le' ⟨f, hf, rfl⟩

theorem anchor_lt_minimumAbove {rows : Rows} {P : Pat2} {a : Ord}
    (hne : ∃ f, CovAbove rows P a f) (i : Fin P.n) :
    a < minimumAbove rows P a i := by
  obtain ⟨f, hf, hfi⟩ := minimumAbove_attained hne i
  exact (hf.2 i).trans_eq hfi

theorem minimumAbove_strictMono {rows : Rows} {P : Pat2} {a : Ord}
    (hne : ∃ f, CovAbove rows P a f) : StrictMono (minimumAbove rows P a) := by
  intro i j hij
  obtain ⟨f, hf, hfj⟩ := minimumAbove_attained hne j
  exact (minimumAbove_le hf i).trans_lt ((hf.1.1 hij).trans_eq hfj)

theorem minimumAbove_mono {rows : Rows} {P : Pat2} {a b : Ord}
    (hab : a ≤ b) (hne : ∃ f, CovAbove rows P b f) :
    minimumAbove rows P a ≤ minimumAbove rows P b := by
  intro i
  obtain ⟨f, hf, hfi⟩ := minimumAbove_attained hne i
  exact (minimumAbove_le ⟨hf.1, fun j => hab.trans_lt (hf.2 j)⟩ i).trans_eq hfi

/-- Reflection preserves the anchor by treating it as a named parameter. -/
theorem coverAbove_reflect_below
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {k : ℕ} (hk : 0 < k) (hK : allowed k)
    {a b c : Ord} (hab : rows k a b) (hca : c < a)
    {P : Pat2} {g : Fin P.n → Ord}
    (hg : CovAbove rows P c g) (hgb : ∀ i, g i < b) :
    ∃ f, CovAbove rows P c f ∧ ∀ i, f i < a := by
  classical
  let v : ℕ → Ord := fun _ => c
  let w : ℕ → Ord := assign g v
  let D : Matrix := andMatrix ((atomList 2 (P.n + 1)).map
    (signedLit rows allowed additive w))
  have hD : D.inScope (P.n + 1) := by
    apply andMatrix_scope (Nat.zero_lt_succ P.n)
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact signedLit_scope rows allowed additive w (atomList_scope hq)
  have hself : D.eval rows allowed additive (assign g v) := by
    dsimp [D]
    rw [andMatrix_eval]
    intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact (signedLit_eval rows allowed additive w w q).2 Iff.rfl
  obtain ⟨f, hfa, hDf⟩ :=
    (finite_diagram_iff hR hk hK hab P.n 1 D hD v
      (fun _ _ => hca)).2 ⟨g, hgb, hself⟩
  have hagree (p : Matrix) (hp : p ∈ atomList 2 (P.n + 1)) :
      p.eval rows allowed additive (assign g v) ↔
        p.eval rows allowed additive (assign f v) := by
    have hmem : signedLit rows allowed additive w p ∈
        (atomList 2 (P.n + 1)).map (signedLit rows allowed additive w) :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    exact (signedLit_eval rows allowed additive w (assign f v) p).1
      ((andMatrix_eval rows allowed additive (assign f v) _).1 hDf _ hmem)
  have hi (i : Fin P.n) : i.val < P.n + 1 := Nat.lt_succ_of_lt i.isLt
  refine ⟨f, ⟨⟨?_, ?_⟩, ?_⟩, hfa⟩
  · intro i j hij
    have hh := (hagree (.le j.val i.val) (mem_atomList_le (hi j) (hi i))).not
    have hgnot : ¬ (Matrix.le j.val i.val).eval rows allowed additive (assign g v) := by
      simpa only [Matrix.eval, assign, dif_pos i.isLt, dif_pos j.isLt]
        using (hg.1.1 hij).not_ge
    have hfnot := hh.1 hgnot
    simpa only [Matrix.eval, assign, dif_pos i.isLt, dif_pos j.isLt, not_le] using hfnot
  · intro r hr i j hij
    have hr2 : r ≤ 2 := by rcases hr with rfl | rfl <;> decide
    have hrA : allowed r := by rcases hr with rfl | rfl <;> assumption
    have hgrel : (.row r i.val j.val : Matrix).eval rows allowed additive (assign g v) := by
      simpa only [Matrix.eval, assign, dif_pos i.isLt, dif_pos j.isLt] using
        And.intro hrA (hg.1.2 r hr i j hij)
    have hfrel := (hagree (.row r i.val j.val)
      (mem_atomList_row hr2 (hi i) (hi j))).1 hgrel
    simpa only [Matrix.eval, assign, dif_pos i.isLt, dif_pos j.isLt, hrA, true_and]
      using hfrel
  · intro i
    have hh := (hagree (.le i.val P.n)
      (mem_atomList_le (hi i) (Nat.lt_succ_self P.n))).not
    have hgnot : ¬ (Matrix.le i.val P.n).eval rows allowed additive (assign g v) := by
      simpa [Matrix.eval, assign, i.isLt, v] using (hg.2 i).not_ge
    have hfnot := hh.1 hgnot
    simpa [Matrix.eval, assign, i.isLt, v] using hfnot

theorem minimumAbove_preserves_first
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f)
    {i j : Fin P.n} (hij : P.rel 1 i j) :
    rows 1 (minimumAbove rows P a i) (minimumAbove rows P a j) := by
  obtain ⟨f, hf, hfi⟩ := minimumAbove_attained hne i
  have hreach : rows 1 (minimumAbove rows P a i) (f j) := by
    rw [← hfi]
    exact hf.1.2 1 (Or.inl rfl) i j hij
  exact rowOne_between hR h1
    ((minimumAbove_strictMono hne).monotone (first_index_le hR h1 ⟨f, hf.1⟩ hij))
    (minimumAbove_le hf j) hreach

theorem minimumAbove_row_cap
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {k : ℕ} (hk : 0 < k) (hK : allowed k)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (i : Fin P.n)
    {b : Ord} (hreach : rows k (minimumAbove rows P a i) b) :
    b ≤ minimumAbove rows P a d := by
  by_contra hnot
  obtain ⟨g, hg, hgd⟩ := minimumAbove_attained hne d
  have hgb : ∀ j, g j < b := fun j =>
    ((hg.1.1.monotone (hd j)).trans_eq hgd).trans_lt (lt_of_not_ge hnot)
  obtain ⟨f, hf, hfa⟩ := coverAbove_reflect_below hR h1 h2 hk hK hreach
    (anchor_lt_minimumAbove hne i) hg hgb
  exact (hfa i).not_ge (minimumAbove_le hf i)

/-- Relative common-top minimum theorem. All row-one constraints are arbitrary. -/
theorem minimumAbove_cov_of_secondTargetsTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (ht : SecondTargetsTop P d) :
    CovAbove rows P a (minimumAbove rows P a) := by
  refine ⟨⟨minimumAbove_strictMono hne, ?_⟩, anchor_lt_minimumAbove hne⟩
  intro k hk i j hij
  rcases hk with rfl | rfl
  · exact minimumAbove_preserves_first hR h1 hne hij
  · have hplain : ∃ g, Cov rows P g := by
      obtain ⟨g, hg⟩ := hne
      exact ⟨g, hg.1⟩
    rcases eq_or_lt_of_le (second_index_le hR h2 hplain hij) with rfl | hlt
    · exact second_refl_of_presents hR h2 _
    · have hj : j = d := ht i j hlt hij
      subst j
      obtain ⟨f, hf, hfi⟩ := minimumAbove_attained hne i
      have hpair := hf.1.2 2 (Or.inr rfl) i d hij
      have hreach : rows 1 (minimumAbove rows P a i) (f d) := by
        rw [← hfi]
        exact first_of_second hR h1 h2 hpair
      have hfd : f d = minimumAbove rows P a d :=
        le_antisymm (minimumAbove_row_cap hR h1 h2 Nat.one_pos h1 hne d hd i hreach)
          (minimumAbove_le hf d)
      simpa only [hfi, hfd] using hpair

theorem isLeastAbove_of_secondTargetsTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} {a : Ord} (hne : ∃ f, CovAbove rows P a f)
    (d : Fin P.n) (hd : ∀ j, j ≤ d) (ht : SecondTargetsTop P d) :
    IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a) :=
  ⟨minimumAbove_cov_of_secondTargetsTop hR h1 h2 hne d hd ht,
    fun _ hf => minimumAbove_le hf⟩

/-- Ordered sum: retain each block's positive relations, with no cross-block
requirements. The carrier contains every point of both blocks. -/
def sumPat (P Q : Pat2) : Pat2 where
  n := P.n + Q.n
  rel k i j :=
    (∃ a b : Fin P.n, i = a.castAdd Q.n ∧ j = b.castAdd Q.n ∧ P.rel k a b) ∨
    (∃ a b : Fin Q.n, i = a.natAdd P.n ∧ j = b.natAdd P.n ∧ Q.rel k a b)

/-- Concatenation of the two label vectors. -/
def joinMap {m n : ℕ} (f : Fin m → Ord) (g : Fin n → Ord)
    (i : Fin (m + n)) : Ord :=
  if hi : i.val < m then f ⟨i.val, hi⟩
  else g ⟨i.val - m, by have := i.isLt; omega⟩

@[simp] theorem joinMap_left {m n : ℕ} (f : Fin m → Ord) (g : Fin n → Ord)
    (i : Fin m) : joinMap f g (i.castAdd n) = f i := by
  simp [joinMap, i.isLt]

@[simp] theorem joinMap_right {m n : ℕ} (f : Fin m → Ord) (g : Fin n → Ord)
    (i : Fin n) : joinMap f g (i.natAdd m) = g i := by
  simp [joinMap]

theorem sumPat_left (P Q : Pat2) : PCov P (sumPat P Q) (Fin.castAdd Q.n) := by
  refine ⟨fun _ _ h => h, ?_⟩
  intro k _ i j hij
  exact Or.inl ⟨i, j, rfl, rfl, hij⟩

theorem sumPat_right (P Q : Pat2) : PCov Q (sumPat P Q) (Fin.natAdd P.n) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    change P.n + i.val < P.n + j.val
    exact Nat.add_lt_add_left hij P.n
  · intro k _ i j hij
    exact Or.inr ⟨i, j, rfl, rfl, hij⟩

theorem joinMap_strictMono {m n : ℕ} {f : Fin m → Ord} {g : Fin n → Ord}
    (hf : StrictMono f) (hg : StrictMono g) (hsep : ∀ i j, f i < g j) :
    StrictMono (joinMap f g) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · simp only [joinMap, dif_pos hi, dif_pos hj]
      exact hf hij'
    · simp only [joinMap, dif_pos hi, dif_neg hj]
      exact hsep _ _
  · have hj : ¬ j.val < m := by omega
    simp only [joinMap, dif_neg hi, dif_neg hj]
    apply hg
    change i.val - m < j.val - m
    omega

theorem cov_joinMap {rows : Rows} {P Q : Pat2}
    {f : Fin P.n → Ord} {g : Fin Q.n → Ord}
    (hf : Cov rows P f) (hg : Cov rows Q g) (hsep : ∀ i j, f i < g j) :
    Cov rows (sumPat P Q) (joinMap f g) := by
  refine ⟨joinMap_strictMono hf.1 hg.1 hsep, ?_⟩
  intro k hk i j hij
  rcases hij with ⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩
  · simpa using hf.2 k hk a b hab
  · simpa using hg.2 k hk a b hab

theorem cov_sum_left {rows : Rows} {P Q : Pat2}
    {f : Fin (sumPat P Q).n → Ord} (hf : Cov rows (sumPat P Q) f) :
    Cov rows P (f ∘ Fin.castAdd Q.n) := Cov.comp (sumPat_left P Q) hf

theorem cov_sum_right {rows : Rows} {P Q : Pat2}
    {f : Fin (sumPat P Q).n → Ord} (hf : Cov rows (sumPat P Q) f) :
    Cov rows Q (f ∘ Fin.natAdd P.n) := Cov.comp (sumPat_right P Q) hf

theorem cov_sum_separated {rows : Rows} {P Q : Pat2}
    {f : Fin (sumPat P Q).n → Ord} (hf : Cov rows (sumPat P Q) f)
    (i : Fin P.n) (j : Fin Q.n) : f (i.castAdd Q.n) < f (j.natAdd P.n) := by
  apply hf.1
  change i.val < P.n + j.val
  exact i.isLt.trans_le (Nat.le_add_right _ _)

theorem joinMap_le {m n : ℕ} {f : Fin m → Ord} {g : Fin n → Ord}
    {h : Fin (m + n) → Ord}
    (hf : ∀ i, f i ≤ h (i.castAdd n)) (hg : ∀ j, g j ≤ h (j.natAdd m)) :
    joinMap f g ≤ h := by
  intro i
  by_cases hi : i.val < m
  · simp only [joinMap, dif_pos hi]
    have heq : (⟨i.val, hi⟩ : Fin m).castAdd n = i := Fin.ext rfl
    exact (hf ⟨i.val, hi⟩).trans_eq (congrArg h heq)
  · simp only [joinMap, dif_neg hi]
    have hj : i.val - m < n := by have := i.isLt; omega
    have heq : (⟨i.val - m, hj⟩ : Fin n).natAdd m = i := by
      apply Fin.ext
      change m + (i.val - m) = i.val
      omega
    exact (hg ⟨i.val - m, hj⟩).trans_eq (congrArg h heq)

/-- A least left block and a least right block above its top compose. -/
theorem isLeast_sum_of_isLeastAbove {rows : Rows} {P Q : Pat2}
    (d : Fin P.n) (hd : ∀ i, i ≤ d)
    {f : Fin P.n → Ord} {g : Fin Q.n → Ord}
    (hf : IsLeast {f | Cov rows P f} f)
    (hg : IsLeast {g | CovAbove rows Q (f d) g} g) :
    IsLeast {h | Cov rows (sumPat P Q) h} (joinMap f g) := by
  refine ⟨cov_joinMap hf.1 hg.1.1
    (fun i j => (hf.1.1.monotone (hd i)).trans_lt (hg.1.2 j)), ?_⟩
  intro h hh
  have hleft := hf.2 (cov_sum_left hh)
  have hright : CovAbove rows Q (f d) (h ∘ Fin.natAdd P.n) :=
    ⟨cov_sum_right hh, fun j => (hleft d).trans_lt (cov_sum_separated hh d j)⟩
  exact joinMap_le hleft (hg.2 hright)

/-- The same constructor works above an inherited anchor. -/
theorem isLeastAbove_sum_of_isLeastAbove {rows : Rows} {P Q : Pat2} {a : Ord}
    (d : Fin P.n) (hd : ∀ i, i ≤ d)
    {f : Fin P.n → Ord} {g : Fin Q.n → Ord}
    (hf : IsLeast {f | CovAbove rows P a f} f)
    (hg : IsLeast {g | CovAbove rows Q (f d) g} g) :
    IsLeast {h | CovAbove rows (sumPat P Q) a h} (joinMap f g) := by
  have hcov := cov_joinMap hf.1.1 hg.1.1
    (fun i j => (hf.1.1.1.monotone (hd i)).trans_lt (hg.1.2 j))
  refine ⟨⟨hcov, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i.val < P.n
    · simp only [joinMap, dif_pos hi]
      exact hf.1.2 _
    · simp only [joinMap, dif_neg hi]
      exact (hf.1.2 d).trans (hg.1.2 _)
  · intro h hh
    have hleft := hf.2 ⟨cov_sum_left hh.1, fun i => hh.2 _⟩
    have hright : CovAbove rows Q (f d) (h ∘ Fin.natAdd P.n) :=
      ⟨cov_sum_right hh.1, fun j => (hleft d).trans_lt (cov_sum_separated hh.1 d j)⟩
    exact joinMap_le hleft (hg.2 hright)

/-- Serial composition with a common-top right block needs only coverability
of the whole sum. The left block may already be a serial composite. -/
theorem isLeast_sum_commonTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P Q : Pat2} (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (e : Fin Q.n) (he : ∀ j, j ≤ e) (ht : SecondTargetsTop Q e)
    {f : Fin P.n → Ord} (hf : IsLeast {f | Cov rows P f} f)
    (hne : ∃ h, Cov rows (sumPat P Q) h) :
    IsLeast {h | Cov rows (sumPat P Q) h}
      (joinMap f (minimumAbove rows Q (f d))) := by
  have hright : ∃ g, CovAbove rows Q (f d) g := by
    obtain ⟨h, hh⟩ := hne
    exact ⟨h ∘ Fin.natAdd P.n, cov_sum_right hh,
      fun j => (hf.2 (cov_sum_left hh) d).trans_lt (cov_sum_separated hh d j)⟩
  exact isLeast_sum_of_isLeastAbove d hd hf
    (isLeastAbove_of_secondTargetsTop hR h1 h2 hright e he ht)

/-- Every coordinate of the constructed sum is the global coordinate minimum. -/
theorem minimumMap_sum_commonTop
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P Q : Pat2} (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (e : Fin Q.n) (he : ∀ j, j ≤ e) (ht : SecondTargetsTop Q e)
    {f : Fin P.n → Ord} (hf : IsLeast {f | Cov rows P f} f)
    (hne : ∃ h, Cov rows (sumPat P Q) h) :
    minimumMap rows (sumPat P Q) = joinMap f (minimumAbove rows Q (f d)) := by
  have hleast := isLeast_sum_commonTop hR h1 h2 d hd e he ht hf hne
  apply le_antisymm (minimumMap_le hleast.1)
  intro i
  obtain ⟨g, hg, hgi⟩ := leastVal_attained i hne
  exact (hleast.2 hg i).trans_eq hgi

/-- Finite nonempty serial compositions of nonempty common-top blocks.
Blocks may have arbitrary row-one constraints and distinct row-two targets. -/
inductive Serial : Pat2 → Prop where
  | block {P : Pat2} (d : Fin P.n) (hd : ∀ i, i ≤ d)
      (ht : SecondTargetsTop P d) : Serial P
  | sum {P Q : Pat2} (hp : Serial P) (hq : Serial Q) : Serial (sumPat P Q)

theorem Serial.nonempty {P : Pat2} (h : Serial P) : 0 < P.n := by
  induction h with
  | block d _ _ => exact (Nat.zero_le d.val).trans_lt d.isLt
  | sum _ _ ih _ => exact ih.trans_le (Nat.le_add_right _ _)

theorem Serial.greatest {P : Pat2} (h : Serial P) : ∃ d : Fin P.n, ∀ i, i ≤ d := by
  have hp := h.nonempty
  refine ⟨⟨P.n - 1, by omega⟩, ?_⟩
  intro i
  have hi := i.isLt
  change i.val ≤ P.n - 1
  omega

/-- Relative pointwise leastness is closed under every finite serial composition. -/
theorem serial_exists_isLeastAbove
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hS : Serial P) {a : Ord}
    (hne : ∃ f, CovAbove rows P a f) :
    ∃ f, IsLeast {f | CovAbove rows P a f} f := by
  induction hS generalizing a with
  | block d hd ht =>
    exact ⟨_, isLeastAbove_of_secondTargetsTop hR h1 h2 hne d hd ht⟩
  | @sum P Q hP hQ ihP ihQ =>
    obtain ⟨h, hh⟩ := hne
    obtain ⟨f, hf⟩ := ihP ⟨h ∘ Fin.castAdd Q.n, cov_sum_left hh.1, fun i => hh.2 _⟩
    obtain ⟨d, hd⟩ := hP.greatest
    have hright : ∃ g, CovAbove rows Q (f d) g :=
      ⟨h ∘ Fin.natAdd P.n, cov_sum_right hh.1,
        fun j => (hf.2 ⟨cov_sum_left hh.1, fun i => hh.2 _⟩ d).trans_lt
          (cov_sum_separated hh.1 d j)⟩
    obtain ⟨g, hg⟩ := ihQ hright
    exact ⟨_, isLeastAbove_sum_of_isLeastAbove d hd hf hg⟩

/-- Coordinate minima are attained simultaneously for every coverable serial
composition, without an independent minimum or comparison supplier. -/
theorem serial_exists_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hS : Serial P) (hne : ∃ f, Cov rows P f) :
    ∃ f, IsLeast {f | Cov rows P f} f := by
  induction hS with
  | block d hd ht =>
    exact ⟨_, isLeast_of_secondTargetsTop hR h1 h2 hne d hd ht⟩
  | @sum P Q hP hQ ihP _ =>
    obtain ⟨h, hh⟩ := hne
    obtain ⟨f, hf⟩ := ihP ⟨_, cov_sum_left hh⟩
    obtain ⟨d, hd⟩ := hP.greatest
    have hright : ∃ g, CovAbove rows Q (f d) g :=
      ⟨h ∘ Fin.natAdd P.n, cov_sum_right hh,
        fun j => (hf.2 (cov_sum_left hh) d).trans_lt (cov_sum_separated hh d j)⟩
    obtain ⟨g, hg⟩ := serial_exists_isLeastAbove hR h1 h2 hQ hright
    exact ⟨_, isLeast_sum_of_isLeastAbove d hd hf hg⟩

theorem serial_minimumAbove_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hS : Serial P) {a : Ord} (hne : ∃ f, CovAbove rows P a f) :
    IsLeast {f | CovAbove rows P a f} (minimumAbove rows P a) := by
  obtain ⟨f, hf⟩ := serial_exists_isLeastAbove hR h1 h2 hS hne
  have heq : minimumAbove rows P a = f := by
    apply le_antisymm (minimumAbove_le hf.1)
    intro i
    obtain ⟨g, hg, hgi⟩ := minimumAbove_attained hne i
    exact (hf.2 hg i).trans_eq hgi
  rw [heq]
  exact hf

theorem serial_minimumMap_isLeast
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P : Pat2} (hS : Serial P) (hne : ∃ f, Cov rows P f) :
    IsLeast {f | Cov rows P f} (minimumMap rows P) := by
  obtain ⟨f, hf⟩ := serial_exists_isLeast hR h1 h2 hS hne
  have heq : minimumMap rows P = f := by
    apply le_antisymm (minimumMap_le hf.1)
    intro i
    obtain ⟨g, hg, hgi⟩ := leastVal_attained i hne
    exact (hf.2 hg i).trans_eq hgi
  rw [heq]
  exact hf

/-- Constructor formula for two arbitrary serial composites. -/
theorem serial_minimumMap_sum
    {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2)
    {P Q : Pat2} (hP : Serial P) (hQ : Serial Q)
    (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (hne : ∃ h, Cov rows (sumPat P Q) h) :
    minimumMap rows (sumPat P Q) =
      joinMap (minimumMap rows P) (minimumAbove rows Q (minimumMap rows P d)) := by
  have hpne : ∃ f, Cov rows P f := by
    obtain ⟨h, hh⟩ := hne
    exact ⟨_, cov_sum_left hh⟩
  have hf := serial_minimumMap_isLeast hR h1 h2 hP hpne
  have hqne : ∃ g, CovAbove rows Q (minimumMap rows P d) g := by
    obtain ⟨h, hh⟩ := hne
    exact ⟨h ∘ Fin.natAdd P.n, cov_sum_right hh,
      fun j => (hf.2 (cov_sum_left hh) d).trans_lt (cov_sum_separated hh d j)⟩
  exact (serial_minimumMap_isLeast hR h1 h2 (.sum hP hQ) hne).unique
    (isLeast_sum_of_isLeastAbove d hd hf (serial_minimumAbove_isLeast hR h1 h2 hQ hqne))

end LogicUnity.CrossRepo.RnSerialMinima

#print axioms LogicUnity.CrossRepo.RnSerialMinima.coverAbove_reflect_below
#print axioms LogicUnity.CrossRepo.RnSerialMinima.isLeastAbove_of_secondTargetsTop
#print axioms LogicUnity.CrossRepo.RnSerialMinima.serial_minimumMap_isLeast
#print axioms LogicUnity.CrossRepo.RnSerialMinima.serial_minimumMap_sum
