import LogicUnity.CrossRepo.RoadPatMatAddCore

/-!
# Chains and the core of the additive patterns, for every reading of "core"

A chain of order `n` is a sequence `g 0 < g 1 < … < g L` with `g i ≤ₖ g j` for all `i < j` and `1 ≤ k ≤ n`. In the
relations with addition, the points of a chain before the last one realize every matrix with at most `n+1` rows and
at most `L` columns (`rz_of_chain`). So the value of each such matrix is at most `g (L-1)`.

Hence, if a set `C` of ordinals contains a chain of each finite length and lies below `Λ`, then the standard matrices
with `n+1` rows have order type at most `Λ` (`type_std_le_of_chains`). It does not matter how `C` is defined: minimal
or least copies, among all finite sets or only among those closed under summands. `openCore` is the core with
minimal copies among all finite sets, `sourceCore` the one with closed sets; both contain the chains.
-/

namespace LogicUnity.CrossRepo.PatMat.Add

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 hiding push

variable {R : Rows} {A : ℕ → Prop} {N n L : ℕ}

/-- A chain with `L+1` points for the relations `≤₁, …, ≤ₙ`. -/
def Chain (R : Rows) (n L : ℕ) (g : ℕ → Ord) : Prop :=
  ∀ i j, i < j → j ≤ L → g i < g j ∧ ∀ k, 1 ≤ k → k ≤ n → R k (g i) (g j)

/-- **A chain realizes every matrix.** -/
theorem rz_of_chain (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) (hN : N ≤ n + 1) {g : ℕ → Ord} (hg : Chain R n L g)
    (a : ℕ → ℕ → ℕ) : Rz R N a L g := by
  have pr : ∀ i < L, g i ≠ 0 ∧ IsPrincipal (· + ·) (g i) := fun i hi =>
    let h := hg i (i + 1) (Nat.lt_succ_self i) hi
    principal_of_row hR h1 (h.2 1 le_rfl h1) h.1
  have la : ∀ i < L, last (g i) = g i := fun i hi => last_of_principal (pr i hi).1 (pr i hi).2
  refine ⟨fun i hi => (pr i hi).1, fun i j h hj => (hg i j h hj.le).1, fun k k1 k2 i j hj h => ?_⟩
  have hi : i < L := h.lt.trans hj
  obtain ⟨lt, row⟩ := hg i j h.lt hj.le
  refine T_intro k1 ⟨lt, ?_⟩ (fun _ => ?_) fun h3 => ?_
  · rw [la i hi, Ordinal.add_sub_cancel_of_le lt.le]; exact row 1 le_rfl h1
  · rw [la i hi, la j hj]; exact lt
  · rw [la i hi, la j hj]; exact row _ (by omega) (by omega)

/-- The value of a matrix with `L ≥ 1` columns is at most the last but one point of each chain with `L+1` points. -/
theorem addVal_le_chain (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) {g : ℕ → Ord} (M : Mx (n + 1)) (hM : M ≠ [])
    (hg : Chain R n M.length g) : addVal R M ≤ g (M.length - 1) :=
  addVal_le M hM (rz_of_chain hR h1 le_rfl hg _)

/-- **A bound for every set of ordinals that contains a chain of each finite length.** -/
theorem type_std_le_of_chains (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) {C : Set Ord} {Λ : Ord}
    (hC : ∀ L, ∃ g, Chain R n L g ∧ ∀ i ≤ L, g i ∈ C) (hΛ : ∀ x ∈ C, x < Λ) :
    Ordinal.type (StdLt (n + 1)) ≤ Λ := by
  have lt : ∀ M : Mx (n + 1), addVal R M < Λ := fun M => by
    obtain ⟨g, hg, hm⟩ := hC M.length
    by_cases hM : M = []
    · rw [addVal, if_pos hM]; exact zero_le.trans_lt (hΛ _ (hm 0 (Nat.zero_le _)))
    · exact (addVal_le_chain hR h1 M hM hg).trans_lt (hΛ _ (hm _ (Nat.sub_le _ _)))
  rw [← Ordinal.type_toType Λ]
  refine Ordinal.type_le_iff'.2 ⟨RelEmbedding.ofMonotone (fun M => Ordinal.ToType.mk ⟨addVal R M.1, lt M.1⟩) ?_⟩
  intro M M' h
  exact Ordinal.ToType.mk.strictMono (addVal_lt hR h1 (fun k _ h => Nat.le_of_lt_succ h) h)

/-! ### Chains exist, and every copy of a chain is a chain -/

theorem exists_chain (hR : presents (· ≤ n) true R) (L : ℕ) : ∃ g, Chain R n L g := by
  choose u u1 u2 using exists_reflecting_above R (· ≤ n) true
  let e : ℕ → Ord := fun i => Nat.rec (u 0) (fun _ x => u x) i
  have lt : StrictMono e := strictMono_nat_of_lt_succ fun i => u1 (e i)
  have cl : ∀ i, WitnessClosed R (· ≤ n) true (e i) := fun i => by cases i <;> exact u2 _
  exact ⟨e, fun i j h _ => ⟨lt h, fun k hk hA => presenting_row_of_closed hR (lt h).le (cl i) (cl j) hk hA⟩⟩

/-- A set that contains a strictly increasing image, with at least the relations, of each finite set of ordinals
contains the chains. -/
theorem chains_of_copies (hR : presents (· ≤ n) true R) {C : Set Ord}
    (hC : ∀ (m : ℕ) (f : Fin m → Ord), StrictMono f → AddClosed (Set.range f) →
      ∃ g : Fin m → Ord, StrictMono g ∧ (∀ k ≤ n, ∀ i j, R k (f i) (f j) → R k (g i) (g j)) ∧ ∀ i, g i ∈ C)
    (L : ℕ) : ∃ g, Chain R n L g ∧ ∀ i ≤ L, g i ∈ C := by
  obtain ⟨e, he⟩ := exists_chain hR (L + 1)
  have dec : ∀ i ≤ L, 1 ≤ n → IsPrincipal (· + ·) (e i) := fun i hi h1 =>
    let h := he i (i + 1) (Nat.lt_succ_self i) (by omega)
    (principal_of_row hR h1 (h.2 1 le_rfl h1) h.1).2
  rcases Nat.eq_zero_or_pos n with h0 | h1
  · -- order 0: any `L+1` numbers; the empty condition on rows
    subst h0
    obtain ⟨g, g1, -, g3⟩ := hC (L + 1) (fun i => ((i : ℕ) : Ord)) (fun i j h => Nat.cast_lt.2 (Fin.lt_def.1 h)) (by
      rintro _ ⟨i, rfl⟩ ⟨a, b, ha, hb, h⟩
      obtain ⟨p, rfl⟩ := Ordinal.lt_omega0.1 (ha.trans (Ordinal.natCast_lt_omega0 _))
      obtain ⟨q, rfl⟩ := Ordinal.lt_omega0.1 (hb.trans (Ordinal.natCast_lt_omega0 _))
      have hp : p < (i : ℕ) := Nat.cast_lt.1 ha
      have hq : q < (i : ℕ) := Nat.cast_lt.1 hb
      exact ⟨_, ⟨⟨p, by omega⟩, rfl⟩, _, ⟨⟨q, by omega⟩, rfl⟩, ha, hb, h⟩)
    refine ⟨fun i => if h : i < L + 1 then g ⟨i, h⟩ else 0, fun i j h hj => ⟨?_, fun k k1 k2 => by omega⟩, fun i hi => ?_⟩
    · simp only [dif_pos (show i < L + 1 by omega), dif_pos (show j < L + 1 by omega)]; exact g1 h
    · simp only [dif_pos (show i < L + 1 by omega)]; exact g3 _
  · obtain ⟨g, g1, g2, g3⟩ := hC (L + 1) (fun i => e i) (fun i j h => (he i j h (by omega)).1) (by
      rintro _ ⟨i, rfl⟩ ⟨a, b, ha, hb, h⟩
      exact absurd h (dec i (by omega) h1 ha hb).ne)
    refine ⟨fun i => if h : i < L + 1 then g ⟨i, h⟩ else 0, fun i j h hj => ?_, fun i hi => ?_⟩
    · simp only [dif_pos (show i < L + 1 by omega), dif_pos (show j < L + 1 by omega)]
      exact ⟨g1 h, fun k _ k2 => g2 k k2 _ _ ((he i j h (by omega)).2 k (by omega) k2)⟩
    · simp only [dif_pos (show i < L + 1 by omega)]; exact g3 _

/-! ### The two cores -/

/-- The core with minimal copies among **all** finite sets, not only among those closed under summands. -/
def openCore (n : ℕ) (R : Rows) : Set Ord :=
  {x | ∃ m : ℕ, ∃ f : Fin m → Ord, StrictMono f ∧
    (∀ g : Fin m → Ord, StrictMono g → signedDiagram R n true g = signedDiagram R n true f → g ≤ f → g = f) ∧
    x ∈ Set.range f}

theorem exists_open_minimal {m : ℕ} {f : Fin m → Ord} (hf : StrictMono f) :
    ∃ g : Fin m → Ord, StrictMono g ∧ signedDiagram R n true g = signedDiagram R n true f ∧ ∀ i, g i ∈ openCore n R := by
  let S : Set (Fin m → Ord) := {g | StrictMono g ∧ signedDiagram R n true g = signedDiagram R n true f}
  haveI : WellFoundedLT (Fin m → Ord) := WellQuasiOrderedLE.to_wellFoundedLT
  obtain ⟨g, hg, hm⟩ := wellFounded_lt.has_min S ⟨f, hf, rfl⟩
  refine ⟨g, hg.1, hg.2, fun i => ⟨m, g, hg.1, fun h h1 h2 h3 => ?_, i, rfl⟩⟩
  by_contra hh
  exact hm h ⟨h1, h2.trans hg.2⟩ (lt_of_le_of_ne h3 hh)

theorem openCore_chains (hR : presents (· ≤ n) true R) (L : ℕ) : ∃ g, Chain R n L g ∧ ∀ i ≤ L, g i ∈ openCore n R :=
  chains_of_copies hR (fun m f hf _ => by
    obtain ⟨g, g1, g2, g3⟩ := exists_open_minimal (R := R) (n := n) hf
    exact ⟨g, g1, fun k hk i j h => ((signedDiagram_exact.1 g2).1 ⟨k, Nat.lt_succ_of_le hk⟩ i j).2 h, g3⟩) L

theorem sourceCore_chains (hR : presents (· ≤ n) true R) (L : ℕ) :
    ∃ g, Chain R n L g ∧ ∀ i ≤ L, g i ∈ sourceCore n true R :=
  chains_of_copies hR (fun m f hf hc => by
    obtain ⟨g, g1, -⟩ := exists_signed_minimal_below (R := R) (n := n) (additive := true) ⟨hf, fun _ => hc, rfl⟩
    exact ⟨g, g1.1.1, fun k hk i j h => ((signedDiagram_exact.1 g1.1.2.2).1 ⟨k, Nat.lt_succ_of_le hk⟩ i j).2 h,
      fun i => ⟨_, _, g, g1, i, rfl⟩⟩) L

/-- **If the core lies below `Λ`, the standard matrices with `n+1` rows are at most as long as `Λ`**: with minimal
copies among closed finite sets, and among all finite sets. -/
theorem type_std_le_of_core_below (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) {Λ : Ord}
    (h : (∀ x ∈ sourceCore n true R, x < Λ) ∨ ∀ x ∈ openCore n R, x < Λ) : Ordinal.type (StdLt (n + 1)) ≤ Λ :=
  h.elim (type_std_le_of_chains hR h1 (sourceCore_chains hR)) (type_std_le_of_chains hR h1 (openCore_chains hR))

/-- The same for any set that contains a covering of each finite set closed under summands. -/
theorem type_std_le_of_copies (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) {C : Set Ord} {Λ : Ord}
    (hC : ∀ (m : ℕ) (f : Fin m → Ord), StrictMono f → AddClosed (Set.range f) →
      ∃ g : Fin m → Ord, StrictMono g ∧ (∀ k ≤ n, ∀ i j, R k (f i) (f j) → R k (g i) (g j)) ∧ ∀ i, g i ∈ C)
    (hΛ : ∀ x ∈ C, x < Λ) : Ordinal.type (StdLt (n + 1)) ≤ Λ :=
  type_std_le_of_chains hR h1 (chains_of_copies hR hC) hΛ

#print axioms type_std_le_of_chains
#print axioms type_std_le_of_core_below
#print axioms type_std_le_of_copies

end LogicUnity.CrossRepo.PatMat.Add
