import LogicUnity.CrossRepo.RnCorrespondenceCap

/-!
# RnExtentGap

A gap in *least maximum* values of finite positive order-2 diagrams.
This concerns the unmarked extent, not a coordinate inside an isominimal cover.

The general theorem uses two explicit semantic inputs:
* every strict row-2 pair has target at least `T`;
* every coverable diagram with only diagonal row-2 constraints has a cover below `C`.

Then every least maximum is either below `C` or at least `T`.
For pure R₂ the literature supplies `C = ε₀`, `T = ε₀·(ω+1)`.
Those literature inputs are not asserted as Lean theorems here.

See `tracks/A-reflection-algebra/notes/I1-RN-EXTENT-GAP.md`.
-/

namespace LogicUnity.CrossRepo.RnExtentGap

open Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnCorrespondenceCap

/-- All positive row-2 constraints are reflexive. -/
def DiagonalSecond (P : Pat2) : Prop :=
  ∀ i j, P.rel 2 i j → i = j

/-- A coverable diagram with no proper row-2 constraint can be realized below `C`. -/
def LowWithoutSecond (rows : Rows) (C : Ord) : Prop :=
  ∀ P : Pat2, (∃ f, Cov rows P f) → DiagonalSecond P →
    ∃ f, Cov rows P f ∧ ∀ i, f i < C

/-- Order-respecting semantic relations 1 and 2. -/
def OrderedRows (rows : Rows) : Prop :=
  ∀ k, (k = 1 ∨ k = 2) → ∀ a b, rows k a b → a ≤ b

/-- Arbitrarily long finite row-1 chains below `C` suffice for positive diagrams.
This is deliberately weaker than a complete pure-R₁ realization theorem. -/
def LowFirstChains (rows : Rows) (C : Ord) : Prop :=
  ∀ n : ℕ, ∃ f : Fin n → Ord,
    StrictMono f ∧ (∀ i, f i < C) ∧ ∀ i j, i ≤ j → rows 1 (f i) (f j)

/-- A cover orients every positive constraint forward. Finite low chains therefore
realize every diagram whose row-2 constraints are diagonal. -/
theorem lowWithoutSecond_of_chains {rows : Rows} {C : Ord}
    (hord : OrderedRows rows) (hrefl : ∀ a, rows 2 a a)
    (hchain : LowFirstChains rows C) : LowWithoutSecond rows C := by
  intro P hP hdiag
  obtain ⟨g, hg⟩ := hP
  obtain ⟨f, hfm, hfC, hf1⟩ := hchain P.n
  refine ⟨f, ⟨hfm, ?_⟩, hfC⟩
  intro k hk i j hij
  rcases hk with rfl | rfl
  · have hle : g i ≤ g j := hord 1 (Or.inl rfl) _ _ (hg.2 1 (Or.inl rfl) i j hij)
    have hij' : i ≤ j := le_of_not_gt (fun hji => (hg.1 hji).not_ge hle)
    exact hf1 i j hij'
  · have heq := hdiag i j hij
    subst j
    exact hrefl _

theorem orderedRows_of_presents {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h1 : allowed 1) (h2 : allowed 2) :
    OrderedRows rows := by
  intro k hk a b hab
  rcases hk with rfl | rfl
  · exact ((hR.2 1 one_pos h1 a b).1 hab).1
  · exact ((hR.2 2 (by decide) h2 a b).1 hab).1

theorem second_refl_of_presents {rows : Rows} {allowed : ℕ → Prop} {additive : Bool}
    (hR : presents allowed additive rows) (h2 : allowed 2) (a : Ord) : rows 2 a a :=
  (hR.2 2 (by decide) h2 a a).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem leastVal_le_of_cov {rows : Rows} {P : Pat2} {f : Fin P.n → Ord}
    (hf : Cov rows P f) (d : Fin P.n) : leastVal rows P d ≤ f d := by
  exact csInf_le' ⟨f, hf, rfl⟩

/-- If a positive row-2 edge occurs, any designated point at or above its target
has least value at least the first possible row-2 target. -/
theorem pairTarget_le_leastVal {rows : Rows} {T : Ord} {P : Pat2}
    (hT : PairTargetsAbove rows T) (hP : ∃ f, Cov rows P f)
    {i j d : Fin P.n} (hij : i < j) (hrel : P.rel 2 i j) (hjd : j ≤ d) :
    T ≤ leastVal rows P d := by
  obtain ⟨f₀, hf₀⟩ := hP
  unfold leastVal
  refine le_csInf ⟨f₀ d, f₀, hf₀, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact (hT (f i) (f j) (hf.1 hij) (hf.2 2 (Or.inr rfl) i j hrel)).trans
    (hf.1.monotone hjd)

/-- **Least-extent gap.** The designated point is required to be the largest
point. The conclusion does not apply to arbitrary coordinates of a cover. -/
theorem leastExtent_gap {rows : Rows} {C T : Ord} {P : Pat2}
    (hord2 : ∀ a b, rows 2 a b → a ≤ b)
    (hT : PairTargetsAbove rows T) (hlow : LowWithoutSecond rows C)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < C ∨ T ≤ leastVal rows P d := by
  classical
  by_cases hedge : ∃ i j : Fin P.n, i < j ∧ P.rel 2 i j
  · obtain ⟨i, j, hij, hrel⟩ := hedge
    exact Or.inr (pairTarget_le_leastVal hT hP hij hrel (hd j))
  · have hdiag : DiagonalSecond P := by
      obtain ⟨f₀, hf₀⟩ := hP
      intro i j hrel
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact hedge ⟨i, j, hij, hrel⟩
      · exact (hf₀.1 hji).not_ge
          (hord2 _ _ (hf₀.2 2 (Or.inr rfl) i j hrel))
    obtain ⟨f, hf, hfC⟩ := hlow P hP hdiag
    exact Or.inl ((leastVal_le_of_cov hf d).trans_lt (hfC d))

/-- No least maximum falls in the half-open interval `[C,T)`. -/
theorem leastExtent_ne_of_mem_gap {rows : Rows} {C T α : Ord} {P : Pat2}
    (hord2 : ∀ a b, rows 2 a b → a ≤ b)
    (hT : PairTargetsAbove rows T) (hlow : LowWithoutSecond rows C)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (hC : C ≤ α) (hα : α < T) : leastVal rows P d ≠ α := by
  intro heq
  rcases leastExtent_gap hord2 hT hlow hP d hd with h | h
  · rw [heq] at h
    exact h.not_ge hC
  · rw [heq] at h
    exact hα.not_ge h

/-- A sequence whose supremum is the lower endpoint of a nonempty extent gap
cannot be a cofinal sequence for the least maximum of any image diagram. -/
theorem no_extent_at_gap_sup {rows : Rows} {C T : Ord} {P : Pat2}
    (hord2 : ∀ a b, rows 2 a b → a ≤ b)
    (hT : PairTargetsAbove rows T) (hlow : LowWithoutSecond rows C)
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d)
    (hCT : C < T) (v : ℕ → Ord) (hlim : (⨆ n, v n) = C) :
    leastVal rows P d ≠ ⨆ n, v n := by
  rw [hlim]
  exact leastExtent_ne_of_mem_gap hord2 hT hlow hP d hd le_rfl hCT

/-- Pure-R₂ specialization, with both semantic literature inputs explicit.
The bound applies to all finite positive diagrams, without assuming a particular
translation from Qi's syntax. -/
theorem epsilon_extent_gap {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hT : PairTargetsAbove rows (veblen 1 0 * (ω + 1)))
    (hlow : LowWithoutSecond rows (veblen 1 0))
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d < veblen 1 0 ∨
      veblen 1 0 * (ω + 1) ≤ leastVal rows P d :=
  leastExtent_gap
    (fun a b hab => ((hR.2 2 (by decide) (by decide) a b).1 hab).1)
    hT hlow hP d hd

theorem epsilon_lt_mul_omega : (veblen 1 0 : Ord) < veblen 1 0 * ω := by
  have h : (veblen 1 0 : Ord) * 1 < veblen 1 0 * ω := (mul_lt_mul_iff_right₀ (veblen_pos (o := 1) (a := 0))).2 one_lt_omega0
  simpa using h

theorem epsilon_mul_omega_lt_pairTarget :
    (veblen 1 0 : Ord) * ω < veblen 1 0 * (ω + 1) := by
  simpa only [eps0_opow_succ] using eps0_opow_succ_lt

theorem epsilon_succ_lt_pairTarget :
    (veblen 1 0 : Ord) + 1 < veblen 1 0 * (ω + 1) := by
  have he : (1 : Ord) < veblen 1 0 := one_lt_omega0.trans (omega0_lt_epsilon 0)
  calc
    veblen 1 0 + 1 < veblen 1 0 + veblen 1 0 :=
      (isNormal_add_right (veblen 1 0)).strictMono he
    _ = veblen 1 0 * 2 := (Ordinal.mul_two _).symm
    _ < veblen 1 0 * ω :=
      (mul_lt_mul_iff_right₀ (veblen_pos (o := 1) (a := 0))).2
        (by exact natCast_lt_omega0 2)
    _ < veblen 1 0 * (ω + 1) := epsilon_mul_omega_lt_pairTarget

/-- Both proposed identity-calibrated extent probes are impossible:
the values `ε₀+1` and `ε₀·ω` lie inside the first least-maximum gap.
The semantic pure-R₂ inputs remain explicit. -/
theorem epsilon_probe_extents_excluded {rows : Rows} {P : Pat2}
    (hR : presents (· ≤ 2) false rows)
    (hT : PairTargetsAbove rows (veblen 1 0 * (ω + 1)))
    (hlow : LowWithoutSecond rows (veblen 1 0))
    (hP : ∃ f, Cov rows P f) (d : Fin P.n) (hd : ∀ i, i ≤ d) :
    leastVal rows P d ≠ veblen 1 0 + 1 ∧
      leastVal rows P d ≠ veblen 1 0 * ω := by
  have hord : ∀ a b, rows 2 a b → a ≤ b :=
    fun a b hab => ((hR.2 2 (by decide) (by decide) a b).1 hab).1
  exact ⟨leastExtent_ne_of_mem_gap hord hT hlow hP d hd
      (le_add_right le_rfl) epsilon_succ_lt_pairTarget,
    leastExtent_ne_of_mem_gap hord hT hlow hP d hd
      epsilon_lt_mul_omega.le epsilon_mul_omega_lt_pairTarget⟩

end LogicUnity.CrossRepo.RnExtentGap

#print axioms LogicUnity.CrossRepo.RnExtentGap.lowWithoutSecond_of_chains
#print axioms LogicUnity.CrossRepo.RnExtentGap.leastExtent_gap
#print axioms LogicUnity.CrossRepo.RnExtentGap.leastExtent_ne_of_mem_gap
#print axioms LogicUnity.CrossRepo.RnExtentGap.no_extent_at_gap_sup
#print axioms LogicUnity.CrossRepo.RnExtentGap.epsilon_extent_gap

#print axioms LogicUnity.CrossRepo.RnExtentGap.epsilon_probe_extents_excluded
