import LogicUnity.CrossRepo.RnCorrespondenceCap

/-!
# Positive-diagram extents and isolated successor points

The `Pat2`/`Cov` objects are the finite positive diagrams of A-R1004, interpreted
in arbitrary ordinal rows (in particular in any presentation of `R_n`, `n ≥ 2`).
An absent edge is not a negative assertion. No isominimal-cover theorem is used.

The least value at a designated point is attained whenever a cover exists.
Appending an isolated greatest point preserves every old least coordinate and
increases the least top coordinate by exactly one. Qi's literal root append has
the same successor action on rank. This is a conditional extension of a seed
calibration; it does not construct an `R₂` image of a unit or a limit operation.
-/

namespace LogicUnity.CrossRepo.RnExtentSuccessor

open OriginalProblems.Patterns Ordinal
open LogicUnity.CrossRepo.RnCorrespondenceCap

/-- The infimum used for a least coordinate is realized by some cover. This does
not assert that all coordinatewise infima occur in one common cover. -/
theorem leastVal_attained {rows : Rows} {P : Pat2} (d : Fin P.n)
    (hne : ∃ f, Cov rows P f) :
    ∃ f, Cov rows P f ∧ f d = leastVal rows P d := by
  obtain ⟨f, hf⟩ := hne
  exact csInf_mem (s := {x | ∃ g, Cov rows P g ∧ g d = x}) ⟨f d, f, hf, rfl⟩

theorem leastVal_le {rows : Rows} {P : Pat2} (d : Fin P.n)
    {f : Fin P.n → Ord} (hf : Cov rows P f) : leastVal rows P d ≤ f d :=
  csInf_le' ⟨f, hf, rfl⟩

/-- A designated greatest index reads the least attainable maximum, which is the
extent convention, independently of any pointwise-minimal-cover property. -/
theorem leastVal_isLeast_extent {rows : Rows} {P : Pat2} (d : Fin P.n)
    (hd : ∀ i, i ≤ d) (hne : ∃ f, Cov rows P f) :
    IsLeast {x | ∃ f, Cov rows P f ∧ IsGreatest (Set.range f) x}
      (leastVal rows P d) := by
  obtain ⟨f, hf, hfd⟩ := leastVal_attained d hne
  constructor
  · refine ⟨f, hf, ?_⟩
    rw [← hfd]
    refine ⟨⟨d, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hf.1.monotone (hd i)
  · rintro x ⟨g, hg, hx⟩
    exact (leastVal_le d hg).trans (hx.2 ⟨d, rfl⟩)

/-- Retain all positive requirements on the old points and add one new greatest
point with no new positive resemblance requirements. -/
def appendIsolated (P : Pat2) : Pat2 where
  n := P.n + 1
  rel k i j := ∃ a b : Fin P.n,
    i = a.castSucc ∧ j = b.castSucc ∧ P.rel k a b

/-- The old points embed into their isolated-top extension. -/
theorem appendIsolated_pcov (P : Pat2) : PCov P (appendIsolated P) Fin.castSucc := by
  refine ⟨fun _ _ h => h, ?_⟩
  intro k hk i j hij
  exact ⟨i, j, rfl, rfl, hij⟩

/-- Extend a labeling by the prescribed value of the new last point. -/
def appendMap {n : ℕ} (f : Fin n → Ord) (top : Ord) (i : Fin (n + 1)) : Ord :=
  if hi : i.val < n then f ⟨i.val, hi⟩ else top

@[simp] theorem appendMap_castSucc {n : ℕ} (f : Fin n → Ord) (top : Ord) (i : Fin n) :
    appendMap f top i.castSucc = f i := by
  simp [appendMap, i.isLt]

@[simp] theorem appendMap_last {n : ℕ} (f : Fin n → Ord) (top : Ord) :
    appendMap f top (Fin.last n) = top := by
  simp [appendMap]

theorem appendMap_strictMono {n : ℕ} {f : Fin n → Ord} (hf : StrictMono f)
    {top : Ord} (htop : ∀ i, f i < top) : StrictMono (appendMap f top) := by
  intro i j hij
  have hij' : i.val < j.val := hij
  by_cases hi : i.val < n
  · by_cases hj : j.val < n
    · simp only [appendMap, dif_pos hi, dif_pos hj]
      exact hf hij
    · simp only [appendMap, dif_pos hi, dif_neg hj]
      exact htop _
  · have hji := j.isLt
    omega

theorem cov_appendMap {rows : Rows} {P : Pat2} {f : Fin P.n → Ord}
    (hf : Cov rows P f) {top : Ord} (htop : ∀ i, f i < top) :
    Cov rows (appendIsolated P) (appendMap f top) := by
  refine ⟨appendMap_strictMono hf.1 htop, ?_⟩
  intro k hk i j hij
  obtain ⟨a, b, rfl, rfl, hab⟩ := hij
  simpa using hf.2 k hk a b hab

/-- Any cover extends by putting a new point immediately above its old maximum. -/
theorem cov_appendMap_succ {rows : Rows} {P : Pat2} (d : Fin P.n)
    (hd : ∀ i, i ≤ d) {f : Fin P.n → Ord} (hf : Cov rows P f) :
    Cov rows (appendIsolated P) (appendMap f (f d + 1)) :=
  cov_appendMap hf (fun i => (hf.1.monotone (hd i)).trans_lt (lt_add_one _))

theorem appendIsolated_has_cover {rows : Rows} {P : Pat2} (d : Fin P.n)
    (hd : ∀ i, i ≤ d) (hne : ∃ f, Cov rows P f) :
    ∃ f, Cov rows (appendIsolated P) f := by
  obtain ⟨f, hf⟩ := hne
  exact ⟨appendMap f (f d + 1), cov_appendMap_succ d hd hf⟩

/-- The new isolated top does not alter any old coordinate's least value. The
minimizing cover can depend on the chosen old coordinate. -/
theorem leastVal_append_old {rows : Rows} {P : Pat2} (d : Fin P.n)
    (hd : ∀ i, i ≤ d) (hne : ∃ f, Cov rows P f) (i : Fin P.n) :
    leastVal rows (appendIsolated P) i.castSucc = leastVal rows P i := by
  apply le_antisymm
  · obtain ⟨f, hf, hfi⟩ := leastVal_attained i hne
    have h := leastVal_le i.castSucc (cov_appendMap_succ d hd hf)
    simpa only [appendMap_castSucc, hfi] using h
  · exact leastVal_mono (appendIsolated_pcov P) i (appendIsolated_has_cover d hd hne)

/-- **Exact successor law for extents.** Appending an isolated greatest point
increases the least attainable maximum by exactly one. -/
theorem leastVal_append_top {rows : Rows} {P : Pat2} (d : Fin P.n)
    (hd : ∀ i, i ≤ d) (hne : ∃ f, Cov rows P f) :
    leastVal rows (appendIsolated P) (Fin.last P.n) = leastVal rows P d + 1 := by
  apply le_antisymm
  · obtain ⟨f, hf, hfd⟩ := leastVal_attained d hne
    have h := leastVal_le (Fin.last P.n) (cov_appendMap_succ d hd hf)
    simpa only [appendMap_last, hfd] using h
  · obtain ⟨g, hg, hgl⟩ := leastVal_attained (Fin.last P.n)
      (appendIsolated_has_cover d hd hne)
    have hold : Cov rows P (g ∘ Fin.castSucc) :=
      Cov.comp (appendIsolated_pcov P) hg
    have hmin : leastVal rows P d ≤ g d.castSucc := leastVal_le d hold
    have hlt : d.castSucc < Fin.last P.n := by
      change d.val < P.n
      exact d.isLt
    have h := Order.add_one_le_of_lt (hmin.trans_lt (hg.1 hlt))
    simpa only [hgl] using h

open LogicUnity.TrackA.Raw

/-- A raw root append has the same successor action, over every prefix beginning
with `base`. This proves `HasRankRaw` for arbitrary `j`; it does not prove
`Valid` for the appended tape or justify the chosen row index. -/
theorem raw_root_successor {X : Pat} {α : Ord} (hX : HasRankRaw (base ++ X) α) (j : ℕ) :
    HasRankRaw (base ++ X ++ [nodeRow 0 j]) (α + 1) := by
  apply HasRankRaw.succ
  · simpa using case_node X 0 j
  · simpa using hX

/-- A seed calibration extends through a Qi root append and an isolated target
point. This only supplies the successor step, not a seed or limit correspondence. -/
theorem root_append_calibration {rows : Rows} {P : Pat2} (d : Fin P.n)
    (hd : ∀ i, i ≤ d) (hne : ∃ f, Cov rows P f)
    {X : Pat} {α β : Ord} (hX : HasRankRaw (base ++ X) α)
    (hvalue : leastVal rows P d = β) (j : ℕ) :
    HasRankRaw (base ++ X ++ [nodeRow 0 j]) (α + 1) ∧
      leastVal rows (appendIsolated P) (Fin.last P.n) = β + 1 := by
  exact ⟨raw_root_successor hX j, by rw [leastVal_append_top d hd hne, hvalue]⟩

end LogicUnity.CrossRepo.RnExtentSuccessor

#print axioms LogicUnity.CrossRepo.RnExtentSuccessor.leastVal_attained
#print axioms LogicUnity.CrossRepo.RnExtentSuccessor.leastVal_isLeast_extent
#print axioms LogicUnity.CrossRepo.RnExtentSuccessor.leastVal_append_old
#print axioms LogicUnity.CrossRepo.RnExtentSuccessor.leastVal_append_top
#print axioms LogicUnity.CrossRepo.RnExtentSuccessor.root_append_calibration
