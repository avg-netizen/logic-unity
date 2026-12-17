import LogicUnity.CrossRepo.RnCarlsonRecurrence
import LogicUnity.CrossRepo.RnGeneralCoreHierarchy
import LogicUnity.CrossRepo.RnRowKComponents
import R1Calculator.Correctness

/-!
# General Pure-`R_n` (`n ≥ 2`) Carlson Structural Properties:
# Main Structural Lemma, Hard-Wall & `Min1` Shift Isomorphisms, Recurrence Theorems,
# `canonicalRange n` Additive Closure, and `coreBoundN n` / `canonicalAnswer n` Indecomposability

Generalizes Carlson (2016) *Structural Properties of `R₂`, Part I* (§§4, 5, 7, 8)
unconditionally from pure `R₂` (`RnCarlsonRecurrence`, A-R1147) to arbitrary pure `R_n`
(`presents (· ≤ n) false rows`, for all `n ≥ 2`), and establishes additive closure of
`canonicalRange n` and additive indecomposability of `coreBoundN n` and `canonicalAnswer n`
for all `n ≥ 1`, with zero `sorry`, zero `native_decide`, and standard axioms
`[propext, Classical.choice, Quot.sound]`:

1. **General `n`-Row Atomic Types, `definableN`, and `Σ_k` Boolean Closure (`sigma_and_or`,
   `sigma_disj_list`, `attachOrL`, `attachAndL`):**
   For every `n : ℕ` and every `L > 0`, `Σ_k` formulas in `OriginalProblems.Patterns.sigma`
   (arbitrary `blocks : List ℕ` of length `k`) are closed under finite conjunctions and
   finite disjunctions preserving `blocks.length`.
2. **General `n`-Row Main Structural Lemma (`mainStructuralLemmaN`), Hard-Wall Shift
   (`hardWall_shiftN`), and `Min1` Shift (`min1_shiftN_iff`):**
   For any `presents (· ≤ n) false rows` (`2 ≤ n`), if `NoRow2Across rows α γ`, then
   `ξ ↦ α + ξ` is a full `{≤, rows 1, ..., rows n}`-isomorphism `[1, γ] ≅ [α + 1, α + γ]`.
   Consequently, every `Wall (rows 1) H` gives a global `{≤, rows 1, ..., rows n}`-isomorphism
   `[0, ∞) ≅ [H, ∞)`, and every `Min1 (rows 1) κ` gives a global `{≤, rows 1, ..., rows n}`-isomorphism
   `[1, ∞) ≅ [κ + 1, ∞)`.
3. **Global Hard-Wall Laws & Carlson §§5, 7 Recurrence on `W_B = {H < B | Wall (rows 1) H}`:**
   - `wall_add`: hard walls are closed under `+` for all `n ≥ 2`.
   - `not_wall_of_limitOfWallsN`: no limit of hard walls is a hard wall (`rows 1 L (L + 1)`).
   - `wall_sub_of_isLh_noRow2AcrossN` & `wall_sub_of_min1_isLhN`: Carlson Lemma 7.1 globally
     (no `coreBound` or `BoundedReach` hypothesis needed).
   - For any additively indecomposable `B` (in particular `B = coreBoundN n`), on the
     `κ`-enumeration `(kappaB, lhB)` of `W_B` (order type `thetaB`):
     - **First Recurrence (`firstRecurrenceN_iso`):** `ξ ↦ lhB α + ξ` is a full `n`-row
       isomorphism `I_β ≅ I_{α + β}`.
     - **Additive Indecomposability (`kappaB_add_indecomp_iff`):**
       `AddIndecomp (kappaB α) ↔ AddIndecomp α`.
     - **Second Recurrence Step A & Lower Bound (`lhB_sub_kappaB_strictMono_of_addIndecomp`,
       `kappaB_add_lhB_le_lhB_opow`):** `kappaB (ω^β) + lhB β ≤ lhB (ω^β)` unconditionally.
4. **Unconditional `canonicalRange n` Hard-Wall & Additive-Closure Laws (`n ≥ 1`):**
   - `canonicalValue_hardWall`: every `v ∈ canonicalRange n` is a hard wall in `canon (· ≤ n) false`.
   - `canonicalRange_add_closed`: `canonicalRange n` is closed under `+` for all `n ≥ 1`.
   - `coreBoundN_add_indecomp` and `canonicalAnswer_add_indecomp` for all `n ≥ 1`.
5. **Exact Second Recurrence & Epsilon Law Bridge (`exists_smaller_component_ge_canonicalN`,
   `secondRecurrenceN_of_mem_canonicalRange`, `secondRecurrenceN_of_wallEqCanonical`,
   `canonicalAnswerN_epsilon_of_wallEqCanonical`):**
   - Unconditional exact `lhB (ω^β) = kappaB (ω^β) + lhB β` whenever `lhB β ∈ canonicalRange n`.
   - Pinpoints `WallBoundEqCanonical n` (`∀ H < coreBoundN n, Wall → H ∈ canonicalRange n`)
     as the single hypothesis upgrading all of Carlson §7 (including `ω ^ (canonicalAnswer n) = canonicalAnswer n`)
     to all `n ≥ 2` (discharged at `n = 2` by `RnUnmarkedCore313`).
6. **`R1Calculator` `< ε₀` Verification (`by decide`)** for concrete `R_n` (`n ≥ 1`) core values.
-/

namespace LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence

open Classical OriginalProblems.Patterns Ordinal Proofs.N27
open Proofs.N61 (canonicalAnswer canonicalRange canonicalAnswer_iso)
open Order (IsSuccLimit)
open LogicUnity.CrossRepo.RnSerialCalibration
  (Mx tt ff conjL disjL lit pairsN mem_pairsN decide_eq_iff
   push_lt push_ge lt_add_pos sub_lt_of_lt_add')
open LogicUnity.CrossRepo.RnFirstPairWitness (push)
open LogicUnity.CrossRepo.RnKappaIndex
  (Laws Closed Wall Min1 IsLh BoundedReach root LimitOfWalls
   root_mem root_le_of root_le root_min wall_of_isLh wall_iff
   lh_lt_of_lt lh_lt_iff exists_isLh root_eq_of_isLh boundedReach_of_wall_ge
   limit_min1)
open LogicUnity.CrossRepo.RnCarlsonWilkenTracking (not_rowTwo_of_min1)
open LogicUnity.CrossRepo.RnRowKComponents (rowOne_closed_right)
open LogicUnity.CrossRepo.RnCarlsonRecurrence
  (NoRow2Across AddIndecomp addIndecomp_add_lt addIndecomp_opow_omega
   addIndecomp_iff_exists_opow isSuccLimit_omega0_opow exists_add_opow_last)
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnGeneralCoreHierarchy
  (coreBoundN coreBoundN_one_eq_eps0 coreBoundN_two_eq_coreBound
   canonicalAnswer_one_eq_eps0 canonicalValue_lt_coreBoundN
   canon_all_agree_m_below_coreBoundN pattern_rel_le)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. General `n`-Row Language, Atomic Types, `definableN`, and `Σ_k` Boolean Closure -/

section GeneralLanguage

variable (n : ℕ) (rows : Rows)

/-- Evaluation in the pure-`R_n` language (`A := (· ≤ n)`, `b := false`). -/
abbrev evN (p : Mx) (v : ℕ → O) : Prop := p.eval rows (· ≤ n) false v

/-- Equal atomic `{≤, rows 1, ..., rows n}`-types on the first `N` slots. -/
def SameTypeN (N : ℕ) (u w : ℕ → O) : Prop :=
  ∀ i < N, ∀ j < N, (u i ≤ u j ↔ w i ≤ w j) ∧
    ∀ k, 1 ≤ k → k ≤ n → (rows k (u i) (u j) ↔ rows k (w i) (w j))

variable {n rows}

theorem SameTypeN.mono {N M : ℕ} {u w : ℕ → O} (h : SameTypeN n rows N u w) (hM : M ≤ N) :
    SameTypeN n rows M u w :=
  fun i hi j hj => h i (hi.trans_le hM) j (hj.trans_le hM)

theorem sameTypeN_of_eq {N : ℕ} {u w : ℕ → O} (h : ∀ i < N, u i = w i) :
    SameTypeN n rows N u w := by
  intro i hi j hj
  rw [h i hi, h j hj]
  exact ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩

theorem evalN_congr (hR : presents (· ≤ n) false rows) :
    ∀ (p : Mx) (m : ℕ) (u w : ℕ → O), p.inScope m → SameTypeN n rows m u w →
      (evN n rows p u ↔ evN n rows p w)
  | .eqn i j, _, u, w, hs, h => by
      simp only [evN, OriginalProblems.Patterns.Matrix.eval]
      rw [le_antisymm_iff, le_antisymm_iff, (h i hs.1 j hs.2).1, (h j hs.2 i hs.1).1]
  | .le i j, _, _, _, hs, h => (h i hs.1 j hs.2).1
  | .row k i j, _, u, w, hs, h => by
      simp only [evN, OriginalProblems.Patterns.Matrix.eval]
      by_cases hk0 : k = 0
      · subst hk0
        rw [hR.1, hR.1]
        exact and_congr_right fun _ => (h i hs.1 j hs.2).1
      · by_cases hkn : k ≤ n
        · exact and_congr_right fun _ => (h i hs.1 j hs.2).2 k (by omega) hkn
        · exact iff_of_false (fun h' => hkn h'.1) (fun h' => hkn h'.1)
  | .add _ _ _, _, _, _, _, _ => by
      simp only [evN, OriginalProblems.Patterns.Matrix.eval]
      exact iff_of_false (fun h' => Bool.false_ne_true h'.1)
        (fun h' => Bool.false_ne_true h'.1)
  | .neg p, m, u, w, hs, h => not_congr (evalN_congr hR p m u w hs h)
  | .conj p q, m, u, w, hs, h =>
      and_congr (evalN_congr hR p m u w hs.1 h) (evalN_congr hR q m u w hs.2 h)

theorem evalN_congr_eq (hR : presents (· ≤ n) false rows) (p : Mx) {m : ℕ} {u w : ℕ → O}
    (hs : p.inScope m) (h : ∀ i < m, u i = w i) : evN n rows p u ↔ evN n rows p w :=
  evalN_congr hR p m u w hs (sameTypeN_of_eq h)

theorem evN_tt (v : ℕ → O) : evN n rows tt v := le_refl (v 0)

theorem evN_conjL (v : ℕ → O) : ∀ l : List Mx, evN n rows (conjL l) v ↔ ∀ p ∈ l, evN n rows p v
  | [] => iff_of_true (evN_tt v) (fun _ h => absurd h List.not_mem_nil)
  | p :: ps => by
      change evN n rows p v ∧ evN n rows (conjL ps) v ↔ _
      rw [evN_conjL v ps, List.forall_mem_cons]

theorem evN_disjL (v : ℕ → O) : ∀ l : List Mx, evN n rows (disjL l) v ↔ ∃ p ∈ l, evN n rows p v
  | [] => iff_of_false (fun h => h (evN_tt v)) (fun ⟨_, h, _⟩ => absurd h List.not_mem_nil)
  | p :: ps => by
      change ¬ (¬ evN n rows p v ∧ ¬ evN n rows (disjL ps) v) ↔ _
      rw [evN_disjL v ps, List.exists_mem_cons_iff, not_and_or, not_not, not_not]

theorem evN_lit (b : Bool) (p : Mx) (v : ℕ → O) :
    evN n rows (lit b p) v ↔ (evN n rows p v ↔ b = true) := by
  cases b <;> simp [lit, evN, OriginalProblems.Patterns.Matrix.eval]

theorem inScope_mono : ∀ (p : Mx) {m r : ℕ}, p.inScope m → m ≤ r → p.inScope r
  | .eqn _ _, _, _, ⟨h1, h2⟩, hmr => ⟨h1.trans_le hmr, h2.trans_le hmr⟩
  | .le _ _, _, _, ⟨h1, h2⟩, hmr => ⟨h1.trans_le hmr, h2.trans_le hmr⟩
  | .row _ _ _, _, _, ⟨h1, h2⟩, hmr => ⟨h1.trans_le hmr, h2.trans_le hmr⟩
  | .add _ _ _, _, _, ⟨h1, h2, h3⟩, hmr => ⟨h1.trans_le hmr, h2.trans_le hmr, h3.trans_le hmr⟩
  | .neg p, _, _, h, hmr => inScope_mono p h hmr
  | .conj p q, _, _, ⟨h1, h2⟩, hmr => ⟨inScope_mono p h1 hmr, inScope_mono q h2 hmr⟩

theorem conjL_scope {N : ℕ} (hN : 0 < N) : ∀ l : List Mx, (∀ p ∈ l, p.inScope N) →
    (conjL l).inScope N
  | [], _ => ⟨hN, hN⟩
  | p :: ps, h => ⟨h p (List.mem_cons_self ..),
      conjL_scope hN ps (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

theorem disjL_scope {N : ℕ} (hN : 0 < N) : ∀ l : List Mx, (∀ p ∈ l, p.inScope N) →
    (disjL l).inScope N
  | [], _ => ⟨hN, hN⟩
  | p :: ps, h => ⟨h p (List.mem_cons_self ..),
      disjL_scope hN ps (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩

theorem lit_scope {N : ℕ} (b : Bool) {p : Mx} (h : p.inScope N) : (lit b p).inScope N := by
  cases b <;> simpa [lit, OriginalProblems.Patterns.Matrix.inScope] using h

/-- Atomic `{≤, rows 1, ..., rows n}`-tables on `N` slots. -/
abbrev TblN (n N : ℕ) := Fin N → Fin N → Bool × (Fin n → Bool)

variable (n rows) in
noncomputable def tblN (N : ℕ) (u : ℕ → O) : TblN n N := fun i j =>
  (decide (u i ≤ u j), fun k => decide (rows (k.val + 1) (u i) (u j)))

def cellN (n i j : ℕ) (b : Bool × (Fin n → Bool)) : Mx :=
  .conj (lit b.1 (.le i j))
    (conjL ((List.finRange n).map fun k => lit (b.2 k) (.row (k.val + 1) i j)))

def diagN {n N : ℕ} (T : TblN n N) : Mx :=
  conjL ((pairsN N).map fun ij => cellN n ij.1 ij.2 (T ij.1 ij.2))

theorem cellN_scope {n N i j : ℕ} (hN : 0 < N) (hi : i < N) (hj : j < N)
    (b : Bool × (Fin n → Bool)) : (cellN n i j b).inScope N := by
  refine ⟨lit_scope _ ⟨hi, hj⟩, conjL_scope hN _ fun p hp => ?_⟩
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp
  exact lit_scope _ ⟨hi, hj⟩

theorem diagN_scope {n N : ℕ} (hN : 0 < N) (T : TblN n N) : (diagN T).inScope N := by
  apply conjL_scope hN
  intro p hp
  obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.1 hp
  exact cellN_scope hN i.isLt j.isLt _

theorem evN_cellN (i j : ℕ) (b : Bool × (Fin n → Bool)) (u : ℕ → O) :
    evN n rows (cellN n i j b) u ↔
      ((u i ≤ u j ↔ b.1 = true) ∧
        ∀ k : Fin n, rows (k.val + 1) (u i) (u j) ↔ b.2 k = true) := by
  change evN n rows (lit b.1 (.le i j)) u ∧
    evN n rows (conjL ((List.finRange n).map fun k => lit (b.2 k) (.row (k.val + 1) i j))) u ↔ _
  rw [evN_lit, evN_conjL]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa [evN, OriginalProblems.Patterns.Matrix.eval] using h1, fun k => ?_⟩
    have hk := h2 _ (List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩)
    rw [evN_lit] at hk
    have hkn : k.val + 1 ≤ n := k.isLt
    simpa [evN, OriginalProblems.Patterns.Matrix.eval, hkn] using hk
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa [evN, OriginalProblems.Patterns.Matrix.eval] using h1, fun p hp => ?_⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hp
    rw [evN_lit]
    have hkn : k.val + 1 ≤ n := k.isLt
    simpa [evN, OriginalProblems.Patterns.Matrix.eval, hkn] using h2 k

theorem evN_diagN {N : ℕ} (T : TblN n N) (u : ℕ → O) :
    evN n rows (diagN T) u ↔ tblN n rows N u = T := by
  rw [diagN, evN_conjL]
  constructor
  · intro h
    funext i j
    have hc := (evN_cellN (n := n) (rows := rows) i j (T i j) u).1
      (h _ (List.mem_map.2 ⟨(i, j), mem_pairsN i j, rfl⟩))
    apply Prod.ext
    · exact (decide_eq_iff _ _).2 hc.1
    · funext k
      exact (decide_eq_iff _ _).2 (hc.2 k)
  · intro h p hp
    obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.1 hp
    rw [evN_cellN]
    have hij := congr_fun (congr_fun h i) j
    refine ⟨(decide_eq_iff _ _).1 (congr_arg Prod.fst hij), fun k => ?_⟩
    exact (decide_eq_iff _ _).1 (congr_fun (congr_arg Prod.snd hij) k)

theorem sameTypeN_of_tblN {N : ℕ} {u w : ℕ → O} (h : tblN n rows N u = tblN n rows N w) :
    SameTypeN n rows N u w := by
  intro i hi j hj
  have hij := congr_fun (congr_fun h ⟨i, hi⟩) ⟨j, hj⟩
  have hle : decide (u i ≤ u j) = decide (w i ≤ w j) := congr_arg Prod.fst hij
  refine ⟨by simpa using congr_arg (· = true) hle, fun k hk1 hkn => ?_⟩
  have hk := congr_fun (congr_arg Prod.snd hij) ⟨k - 1, by omega⟩
  have heq : k - 1 + 1 = k := by omega
  simp only [tblN, heq] at hk
  simpa using congr_arg (· = true) hk

theorem tblN_eq_of_sameTypeN {N : ℕ} {u w : ℕ → O} (h : SameTypeN n rows N u w) :
    tblN n rows N u = tblN n rows N w := by
  funext i j
  apply Prod.ext
  · exact decide_eq_decide.2 (h i.val i.isLt j.val j.isLt).1
  · funext k
    exact decide_eq_decide.2 ((h i.val i.isLt j.val j.isLt).2 (k.val + 1) (by omega) k.isLt)

/-- **General `n`-row type-definability (`definableN`):**
Every predicate on `D` invariant under `SameTypeN n rows N` is defined on `D` by a single
matrix `χ` (`disjL` of complete atomic diagrams) from the fixed finite family `diagFamily n N`. -/
noncomputable def diagSubset {n N : ℕ} (S : Finset (TblN n N)) : Mx :=
  disjL (S.toList.map diagN)

theorem diagSubset_scope {n N : ℕ} (hN : 0 < N) (S : Finset (TblN n N)) :
    (diagSubset S).inScope N := by
  apply disjL_scope hN
  intro p hp
  obtain ⟨T, _, rfl⟩ := List.mem_map.1 hp
  exact diagN_scope hN T

theorem evN_diagSubset {N : ℕ} (S : Finset (TblN n N)) (u : ℕ → O) :
    evN n rows (diagSubset S) u ↔ tblN n rows N u ∈ S := by
  rw [diagSubset, evN_disjL]
  constructor
  · rintro ⟨p, hp, hev⟩
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hp
    rw [evN_diagN] at hev
    rw [hev]
    exact Finset.mem_toList.1 hT
  · intro h
    exact ⟨diagN (tblN n rows N u),
      List.mem_map.2 ⟨tblN n rows N u, Finset.mem_toList.2 h, rfl⟩,
      (evN_diagN _ _).2 rfl⟩

theorem definableN {N : ℕ} (hN : 0 < N) (D : Set (ℕ → O)) (P : (ℕ → O) → Prop)
    (hinv : ∀ u ∈ D, ∀ w ∈ D, SameTypeN n rows N u w → (P u ↔ P w)) :
    ∃ S : Finset (TblN n N), (diagSubset S).inScope N ∧
      ∀ u ∈ D, evN n rows (diagSubset S) u ↔ P u := by
  let S : Finset (TblN n N) :=
    Finset.univ.filter (fun T => ∃ w ∈ D, tblN n rows N w = T ∧ P w)
  refine ⟨S, diagSubset_scope hN S, fun u hu => ?_⟩
  rw [evN_diagSubset]
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨w, hw, htbl, hPw⟩
    exact (hinv u hu w hw (sameTypeN_of_tblN htbl.symm)).2 hPw
  · intro hPu
    exact ⟨u, hu, rfl, hPu⟩

end GeneralLanguage

/-! ### 1b. Variable Renaming, Quantifier-Free Guards, and `Σ_k` Boolean Closure -/

section SigmaBooleanClosure

def renameMat (f : ℕ → ℕ) : Mx → Mx
  | .eqn i j => .eqn (f i) (f j)
  | .le i j => .le (f i) (f j)
  | .add i j k => .add (f i) (f j) (f k)
  | .row r i j => .row r (f i) (f j)
  | .neg p => .neg (renameMat f p)
  | .conj p q => .conj (renameMat f p) (renameMat f q)

theorem renameMat_inScope (f : ℕ → ℕ) :
    ∀ (p : Mx) {N M : ℕ}, p.inScope N → (∀ i < N, f i < M) → (renameMat f p).inScope M
  | .eqn _ _, _, _, ⟨h1, h2⟩, hf => ⟨hf _ h1, hf _ h2⟩
  | .le _ _, _, _, ⟨h1, h2⟩, hf => ⟨hf _ h1, hf _ h2⟩
  | .add _ _ _, _, _, ⟨h1, h2, h3⟩, hf => ⟨hf _ h1, hf _ h2, hf _ h3⟩
  | .row _ _ _, _, _, ⟨h1, h2⟩, hf => ⟨hf _ h1, hf _ h2⟩
  | .neg p, _, _, h, hf => renameMat_inScope f p h hf
  | .conj p q, _, _, ⟨h1, h2⟩, hf =>
      ⟨renameMat_inScope f p h1 hf, renameMat_inScope f q h2 hf⟩

theorem eval_renameMat {R : Rows} {A : ℕ → Prop} {b : Bool} (f : ℕ → ℕ) :
    ∀ (p : Mx) (v : ℕ → O), (renameMat f p).eval R A b v ↔ p.eval R A b (v ∘ f)
  | .eqn _ _, _ => Iff.rfl
  | .le _ _, _ => Iff.rfl
  | .add _ _ _, _ => Iff.rfl
  | .row _ _ _, _ => Iff.rfl
  | .neg p, v => not_congr (eval_renameMat f p v)
  | .conj p q, v => and_congr (eval_renameMat f p v) (eval_renameMat f q v)

def liftRen (d : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < d then i else d + f (i - d)

theorem liftRen_inScope (d : ℕ) (f : ℕ → ℕ) {N M : ℕ} (hf : ∀ i < N, f i < M) :
    ∀ i < d + N, liftRen d f i < d + M := by
  intro i hi
  unfold liftRen
  split_ifs with h
  · omega
  · have := hf (i - d) (by omega); omega

theorem push_comp_liftRen (k : ℕ) (a : Fin k → O) (v : ℕ → O) (f : ℕ → ℕ) :
    push k a (v ∘ f) = (push k a v) ∘ (liftRen k f) := by
  funext i
  simp only [Function.comp_apply, liftRen]
  by_cases hi : i < k
  · simp [hi, push_lt a _ hi]
  · have hge : k ≤ i := by omega
    simp only [hi, ite_false]
    rw [push_ge a _ hge, push_ge a _ (by omega)]
    simp

theorem sigma_cons {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} (p : Mx) (m : ℕ) (bs : List ℕ)
    (v : ℕ → O) :
    sigma R A b L p (m :: bs) v ↔
      ∃ a : Fin m → O, (∀ i, a i < L) ∧ ¬ sigma R A b L p bs (push m a v) := Iff.rfl

theorem sigma_rename_lift {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} :
    ∀ (bs : List ℕ) (p : Mx) (f : ℕ → ℕ) (v : ℕ → O),
      sigma R A b L (renameMat (liftRen bs.sum f) p) bs v ↔ sigma R A b L p bs (v ∘ f)
  | [], p, f, v => by
      simp only [List.sum_nil, sigma]
      have hlift : liftRen 0 f = f := by funext i; simp [liftRen]
      rw [hlift, eval_renameMat]
  | k :: ks, p, f, v => by
      rw [sigma_cons, sigma_cons]
      refine exists_congr fun a => and_congr_right fun _ => not_congr ?_
      have hcomp : liftRen (k :: ks).sum f = liftRen ks.sum (liftRen k f) := by
        funext i
        simp only [List.sum_cons, liftRen]
        by_cases h1 : i < ks.sum
        · have h2 : i < k + ks.sum := by omega
          simp [h1, h2]
        · by_cases h2 : i < k + ks.sum
          · have h3 : i - ks.sum < k := by omega
            simp only [h1, h2, h3, ite_false, ite_true]
            omega
          · have h3 : ¬ i - ks.sum < k := by omega
            have h4 : i - ks.sum - k = i - (k + ks.sum) := by omega
            simp only [h1, h2, h3, ite_false, h4]
            omega
      rw [hcomp, sigma_rename_lift ks p (liftRen k f) (push k a v), push_comp_liftRen]

theorem sigma_congr_eq {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} :
    ∀ (bs : List ℕ) (r : ℕ) (p : Mx), p.inScope (bs.sum + r) →
      ∀ {u w : ℕ → O}, (∀ i < r, u i = w i) →
        (sigma R A b L p bs u ↔ sigma R A b L p bs w)
  | [], r, p, hs, u, w, heq => by
      simp only [List.sum_nil, zero_add] at hs
      simp only [sigma]
      exact eval_eq_of_eq p hs heq
  | k :: ks, r, p, hs, u, w, heq => by
      rw [sigma_cons, sigma_cons]
      refine exists_congr fun a => and_congr_right fun _ => not_congr ?_
      have hs' : p.inScope (ks.sum + (k + r)) := by
        simp only [List.sum_cons] at hs; exact inScope_mono p hs (by omega)
      refine sigma_congr_eq ks (k + r) p hs' fun i hi => ?_
      by_cases hik : i < k
      · rw [push_lt a u hik, push_lt a w hik]
      · rw [push_ge a u (by omega), push_ge a w (by omega)]
        exact heq (i - k) (by omega)
where
  eval_eq_of_eq : ∀ (p : Mx) {m : ℕ}, p.inScope m → ∀ {u w : ℕ → O}, (∀ i < m, u i = w i) →
      (p.eval R A b u ↔ p.eval R A b w)
    | .eqn i j, _, ⟨h1, h2⟩, _, _, h => by simp [OriginalProblems.Patterns.Matrix.eval, h i h1, h j h2]
    | .le i j, _, ⟨h1, h2⟩, _, _, h => by simp [OriginalProblems.Patterns.Matrix.eval, h i h1, h j h2]
    | .add i j k, _, ⟨h1, h2, h3⟩, _, _, h => by
        simp [OriginalProblems.Patterns.Matrix.eval, h i h1, h j h2, h k h3]
    | .row r i j, _, ⟨h1, h2⟩, _, _, h => by
        simp [OriginalProblems.Patterns.Matrix.eval, h i h1, h j h2]
    | .neg p, _, hs, _, _, h => not_congr (eval_eq_of_eq p hs h)
    | .conj p q, _, ⟨h1, h2⟩, _, _, h =>
        and_congr (eval_eq_of_eq p h1 h) (eval_eq_of_eq q h2 h)

/-- Disjunction of two matrices. -/
def matOr (p q : Mx) : Mx := .neg (.conj (.neg p) (.neg q))

theorem matOr_inScope {p q : Mx} {N : ℕ} (hp : p.inScope N) (hq : q.inScope N) :
    (matOr p q).inScope N := ⟨hp, hq⟩

theorem eval_matOr {R : Rows} {A : ℕ → Prop} {b : Bool} (p q : Mx) (v : ℕ → O) :
    (matOr p q).eval R A b v ↔ p.eval R A b v ∨ q.eval R A b v := by
  simp only [matOr, OriginalProblems.Patterns.Matrix.eval]; tauto

mutual
  /-- Factor a quantifier-free side condition `q` (inScope `r`) as `∨ q` out of `sigma _ bs`. -/
  def attachOrL : List ℕ → Mx → Mx → Mx
    | [], p, q => matOr p q
    | m :: bs, p, q => attachAndL bs p (.neg (renameMat (· + m) q))

  /-- Factor a quantifier-free side condition `q` (inScope `r`) as `∧ q` out of `sigma _ bs`. -/
  def attachAndL : List ℕ → Mx → Mx → Mx
    | [], p, q => .conj p q
    | m :: bs, p, q => attachOrL bs p (.neg (renameMat (· + m) q))
end

theorem attachOrL_andL_inScope :
    ∀ (bs : List ℕ) (r : ℕ) (p q : Mx), p.inScope (bs.sum + r) → q.inScope r →
      (attachOrL bs p q).inScope (bs.sum + r) ∧ (attachAndL bs p q).inScope (bs.sum + r)
  | [], r, p, q, hp, hq => by
      simp only [List.sum_nil, zero_add] at hp ⊢
      exact ⟨matOr_inScope hp hq, ⟨hp, hq⟩⟩
  | m :: bs, r, p, q, hp, hq => by
      have hp' : p.inScope (bs.sum + (m + r)) := by
        simp only [List.sum_cons] at hp; exact inScope_mono p hp (by omega)
      have hq' : (OriginalProblems.Patterns.Matrix.neg (renameMat (· + m) q)).inScope (m + r) :=
        renameMat_inScope (· + m) q hq (fun i hi => by omega)
      have ih := attachOrL_andL_inScope bs (m + r) p (.neg (renameMat (· + m) q)) hp' hq'
      have heq : bs.sum + (m + r) = (m :: bs).sum + r := by simp [List.sum_cons]; omega
      rw [heq] at ih
      exact ⟨ih.2, ih.1⟩

theorem eval_shift_push {R : Rows} {A : ℕ → Prop} {b : Bool} (m : ℕ) (a : Fin m → O)
    (q : Mx) (v : ℕ → O) :
    (renameMat (· + m) q).eval R A b (push m a v) ↔ q.eval R A b v := by
  rw [eval_renameMat]
  have hfun : (push m a v) ∘ (· + m) = v := by
    funext i
    simp only [Function.comp_apply]
    rw [push_ge a v (by omega)]
    simp
  rw [hfun]

theorem sigma_attachOrL_andL {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} (hL : 0 < L) :
    ∀ (bs : List ℕ) (p q : Mx) (v : ℕ → O),
      (sigma R A b L (attachOrL bs p q) bs v ↔ sigma R A b L p bs v ∨ q.eval R A b v) ∧
      (sigma R A b L (attachAndL bs p q) bs v ↔ sigma R A b L p bs v ∧ q.eval R A b v)
  | [], p, q, v => by
      simp [attachOrL, attachAndL, sigma, eval_matOr, OriginalProblems.Patterns.Matrix.eval]
  | m :: bs, p, q, v => by
      constructor
      · simp only [attachOrL]
        rw [sigma_cons, sigma_cons]
        constructor
        · rintro ⟨a, ha, h⟩
          rw [(sigma_attachOrL_andL hL bs p (.neg (renameMat (· + m) q)) (push m a v)).2] at h
          simp only [OriginalProblems.Patterns.Matrix.eval, eval_shift_push, not_and, not_not] at h
          by_cases hq : q.eval R A b v
          · exact Or.inr hq
          · exact Or.inl ⟨a, ha, fun hs => hq (h hs)⟩
        · rintro (⟨a, ha, h⟩ | hq)
          · refine ⟨a, ha, ?_⟩
            rw [(sigma_attachOrL_andL hL bs p (.neg (renameMat (· + m) q)) (push m a v)).2]
            exact fun ⟨hs, _⟩ => h hs
          · refine ⟨fun _ => 0, fun _ => hL, ?_⟩
            rw [(sigma_attachOrL_andL hL bs p (.neg (renameMat (· + m) q)) _).2]
            simp [OriginalProblems.Patterns.Matrix.eval, eval_shift_push, hq]
      · simp only [attachAndL]
        rw [sigma_cons, sigma_cons]
        constructor
        · rintro ⟨a, ha, h⟩
          rw [(sigma_attachOrL_andL hL bs p (.neg (renameMat (· + m) q)) (push m a v)).1] at h
          simp only [OriginalProblems.Patterns.Matrix.eval, eval_shift_push, not_or, not_not] at h
          exact ⟨⟨a, ha, h.1⟩, h.2⟩
        · rintro ⟨⟨a, ha, h⟩, hq⟩
          refine ⟨a, ha, ?_⟩
          rw [(sigma_attachOrL_andL hL bs p (.neg (renameMat (· + m) q)) (push m a v)).1]
          simp [OriginalProblems.Patterns.Matrix.eval, eval_shift_push, h, hq]

/-- **Binary `Σ_k` closure under `∧` and `∨` (preserving `blocks.length`):**
For any two `sigma` formulas with `bs₁.length = bs₂.length`, there exist matrices `p_and` and
`p_or` over `bs = List.zipWith (· + ·) bs₁ bs₂` expressing their conjunction and disjunction
uniformly for all `L > 0` and all `v : ℕ → O`. -/
theorem sigma_and_or {R : Rows} {A : ℕ → Prop} {b : Bool} :
    ∀ (bs₁ bs₂ : List ℕ), bs₁.length = bs₂.length →
      ∀ (r : ℕ) (p₁ p₂ : Mx), p₁.inScope (bs₁.sum + r) → p₂.inScope (bs₂.sum + r) →
        ∃ p_and p_or : Mx,
          p_and.inScope ((List.zipWith (· + ·) bs₁ bs₂).sum + r) ∧
          p_or.inScope ((List.zipWith (· + ·) bs₁ bs₂).sum + r) ∧
          ∀ {L : O}, 0 < L → ∀ v : ℕ → O,
            (sigma R A b L p_and (List.zipWith (· + ·) bs₁ bs₂) v ↔
              sigma R A b L p₁ bs₁ v ∧ sigma R A b L p₂ bs₂ v) ∧
            (sigma R A b L p_or (List.zipWith (· + ·) bs₁ bs₂) v ↔
              sigma R A b L p₁ bs₁ v ∨ sigma R A b L p₂ bs₂ v)
  | [], [], _, r, p₁, p₂, h1, h2 => by
      simp only [List.zipWith_nil_left, List.sum_nil, zero_add] at h1 h2 ⊢
      refine ⟨.conj p₁ p₂, matOr p₁ p₂, ⟨h1, h2⟩, matOr_inScope h1 h2, fun _ v => ?_⟩
      simp [sigma, eval_matOr, OriginalProblems.Patterns.Matrix.eval]
  | _ :: _, [], h, _, _, _, _, _ => by simp at h
  | [], _ :: _, h, _, _, _, _, _ => by simp at h
  | m₁ :: ts₁, m₂ :: ts₂, hlen, r, p₁, p₂, h1, h2 => by
      have hts : ts₁.length = ts₂.length := by simpa using hlen
      let f₁ : ℕ → ℕ := fun i => if i < m₁ then i else m₂ + i
      let f₂ : ℕ → ℕ := fun i => m₁ + i
      let q₁ : Mx := renameMat (liftRen ts₁.sum f₁) p₁
      let q₂ : Mx := renameMat (liftRen ts₂.sum f₂) p₂
      have hq₁ : q₁.inScope (ts₁.sum + (m₁ + m₂ + r)) := by
        have h1' : p₁.inScope (ts₁.sum + (m₁ + r)) := by
          simp only [List.sum_cons] at h1; exact inScope_mono p₁ h1 (by omega)
        exact renameMat_inScope _ p₁ h1'
          (liftRen_inScope ts₁.sum f₁ (N := m₁ + r) (M := m₁ + m₂ + r)
            (fun i hi => by dsimp [f₁]; split_ifs <;> omega))
      have hq₂ : q₂.inScope (ts₂.sum + (m₁ + m₂ + r)) := by
        have h2' : p₂.inScope (ts₂.sum + (m₂ + r)) := by
          simp only [List.sum_cons] at h2; exact inScope_mono p₂ h2 (by omega)
        exact renameMat_inScope _ p₂ h2'
          (liftRen_inScope ts₂.sum f₂ (N := m₂ + r) (M := m₁ + m₂ + r)
            (fun i hi => by dsimp [f₂]; omega))
      obtain ⟨q_and, q_or, hqa, hqo, hsem⟩ :=
        sigma_and_or (R := R) (A := A) (b := b) ts₁ ts₂ hts (m₁ + m₂ + r) q₁ q₂ hq₁ hq₂
      have hsum : (List.zipWith (· + ·) ts₁ ts₂).sum + (m₁ + m₂ + r) =
          (List.zipWith (· + ·) (m₁ :: ts₁) (m₂ :: ts₂)).sum + r := by
        simp [List.zipWith_cons_cons, List.sum_cons]; omega
      refine ⟨q_or, q_and, hsum ▸ hqo, hsum ▸ hqa, fun {L} hL v => ?_⟩
      have hsplit : ∀ (a : Fin (m₁ + m₂) → O),
          (push (m₁ + m₂) a v) ∘ f₁ = push m₁ (fun i => a ⟨i.val, by omega⟩) v ∧
          (push (m₁ + m₂) a v) ∘ f₂ = push m₂ (fun i => a ⟨m₁ + i.val, by omega⟩) v := by
        intro a
        constructor
        · funext i
          simp only [Function.comp_apply, f₁]
          by_cases hi : i < m₁
          · simp only [hi, ite_true]
            rw [push_lt a v (by omega), push_lt _ v hi]
          · simp only [hi, ite_false]
            rw [push_ge a v (by omega), push_ge _ v (by omega)]
            congr 1; omega
        · funext i
          simp only [Function.comp_apply, f₂]
          by_cases hi : i < m₂
          · rw [push_lt a v (by omega), push_lt _ v hi]
          · rw [push_ge a v (by omega), push_ge _ v (by omega)]
            congr 1; omega
      have hcomb : ∀ (a₁ : Fin m₁ → O) (a₂ : Fin m₂ → O),
          ∃ a : Fin (m₁ + m₂) → O,
            (∀ t, a t < L ↔ (if h : t.val < m₁ then a₁ ⟨t.val, h⟩ < L else a₂ ⟨t.val - m₁, by omega⟩ < L)) ∧
            (push (m₁ + m₂) a v) ∘ f₁ = push m₁ a₁ v ∧
            (push (m₁ + m₂) a v) ∘ f₂ = push m₂ a₂ v := by
        intro a₁ a₂
        let a : Fin (m₁ + m₂) → O := fun t =>
          if h : t.val < m₁ then a₁ ⟨t.val, h⟩ else a₂ ⟨t.val - m₁, by omega⟩
        refine ⟨a, fun t => by dsimp [a]; split_ifs <;> exact Iff.rfl, ?_, ?_⟩
        · have hs := (hsplit a).1
          rw [hs]; congr 1; funext i; simp [a, i.isLt]
        · have hs := (hsplit a).2
          rw [hs]; congr 1; funext i
          have hnot : ¬ m₁ + i.val < m₁ := by omega
          simp [a, hnot]
      constructor
      · -- `q_or` gives conjunction
        simp only [List.zipWith_cons_cons]
        rw [sigma_cons, sigma_cons, sigma_cons]
        constructor
        · rintro ⟨a, ha, h⟩
          rw [(hsem hL (push (m₁ + m₂) a v)).2,
            sigma_rename_lift ts₁ p₁ f₁, sigma_rename_lift ts₂ p₂ f₂,
            (hsplit a).1, (hsplit a).2, not_or] at h
          exact ⟨⟨fun i => a ⟨i.val, by omega⟩, fun i => ha _, h.1⟩,
            ⟨fun i => a ⟨m₁ + i.val, by omega⟩, fun i => ha _, h.2⟩⟩
        · rintro ⟨⟨a₁, ha₁, h1'⟩, ⟨a₂, ha₂, h2'⟩⟩
          obtain ⟨a, ha_iff, hf1, hf2⟩ := hcomb a₁ a₂
          refine ⟨a, fun t => (ha_iff t).2 (by split_ifs <;> [exact ha₁ _; exact ha₂ _]), ?_⟩
          rw [(hsem hL (push (m₁ + m₂) a v)).2,
            sigma_rename_lift ts₁ p₁ f₁, sigma_rename_lift ts₂ p₂ f₂, hf1, hf2, not_or]
          exact ⟨h1', h2'⟩
      · -- `q_and` gives disjunction
        simp only [List.zipWith_cons_cons]
        rw [sigma_cons, sigma_cons, sigma_cons]
        constructor
        · rintro ⟨a, ha, h⟩
          rw [(hsem hL (push (m₁ + m₂) a v)).1,
            sigma_rename_lift ts₁ p₁ f₁, sigma_rename_lift ts₂ p₂ f₂,
            (hsplit a).1, (hsplit a).2, not_and_or] at h
          rcases h with h1' | h2'
          · exact Or.inl ⟨fun i => a ⟨i.val, by omega⟩, fun i => ha _, h1'⟩
          · exact Or.inr ⟨fun i => a ⟨m₁ + i.val, by omega⟩, fun i => ha _, h2'⟩
        · rintro (⟨a₁, ha₁, h1'⟩ | ⟨a₂, ha₂, h2'⟩)
          · obtain ⟨a, ha_iff, hf1, _⟩ := hcomb a₁ (fun _ => 0)
            refine ⟨a, fun t => (ha_iff t).2 (by split_ifs <;> [exact ha₁ _; exact hL]), ?_⟩
            rw [(hsem hL (push (m₁ + m₂) a v)).1,
              sigma_rename_lift ts₁ p₁ f₁, hf1, not_and_or]
            exact Or.inl h1'
          · obtain ⟨a, ha_iff, _, hf2⟩ := hcomb (fun _ => 0) a₂
            refine ⟨a, fun t => (ha_iff t).2 (by split_ifs <;> [exact hL; exact ha₂ _]), ?_⟩
            rw [(hsem hL (push (m₁ + m₂) a v)).1,
              sigma_rename_lift ts₂ p₂ f₂, hf2, not_and_or]
            exact Or.inr h2'

/-- Constant-false `sigma` formula of exact length `k` (`r > 0`). -/
private def falseSigmaMat (k : ℕ) : Mx := if k % 2 = 0 then ff else tt

private theorem falseSigmaMat_inScope (k : ℕ) {r : ℕ} (hr : 0 < r) :
    (falseSigmaMat k).inScope ((List.replicate k 0).sum + r) := by
  have hsum : (List.replicate k 0).sum = 0 := by simp
  rw [hsum, zero_add]
  unfold falseSigmaMat
  split_ifs <;> exact ⟨hr, hr⟩

private theorem sigma_falseSigmaMat {R : Rows} {A : ℕ → Prop} {b : Bool} {L : O} :
    ∀ (k : ℕ) (v : ℕ → O), ¬ sigma R A b L (falseSigmaMat k) (List.replicate k 0) v := by
  intro k
  suffices ∀ (j : ℕ) (v : ℕ → O),
      (sigma R A b L ff (List.replicate j 0) v ↔ j % 2 = 1) ∧
      (sigma R A b L tt (List.replicate j 0) v ↔ j % 2 = 0) by
    intro v
    unfold falseSigmaMat
    split_ifs with h
    · rw [(this k v).1]; omega
    · rw [(this k v).2]; exact h
  intro j
  induction j with
  | zero =>
      intro v
      simp [sigma, ff, tt, OriginalProblems.Patterns.Matrix.eval]
  | succ j ih =>
      intro v
      simp only [List.replicate_succ]
      rw [sigma_cons, sigma_cons]
      have hpush : ∀ a : Fin 0 → O, push 0 a v = v := fun a => by
        funext i; rw [push_ge a v (Nat.zero_le i)]; simp
      constructor
      · constructor
        · rintro ⟨a, _, h⟩
          rw [hpush a, (ih v).1] at h; omega
        · intro hmod
          refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
          rw [hpush, (ih v).1]; omega
      · constructor
        · rintro ⟨a, _, h⟩
          rw [hpush a, (ih v).2] at h; omega
        · intro hmod
          refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
          rw [hpush, (ih v).2]; omega

/-- **Finite `Σ_k` disjunction:** any finite list of `(p, bs)` with `bs.length = k` and
`p.inScope (bs.sum + r)` (`r > 0`) collapses to a single `(p', bs')` with `bs'.length = k`. -/
theorem sigma_disj_list {R : Rows} {A : ℕ → Prop} {b : Bool} (k r : ℕ) (hr : 0 < r) :
    ∀ (xs : List (Mx × List ℕ)),
      (∀ x ∈ xs, x.2.length = k ∧ x.1.inScope (x.2.sum + r)) →
      ∃ p : Mx, ∃ bs : List ℕ, bs.length = k ∧ p.inScope (bs.sum + r) ∧
        ∀ {L : O}, 0 < L → ∀ v : ℕ → O,
          sigma R A b L p bs v ↔ ∃ x ∈ xs, sigma R A b L x.1 x.2 v
  | [], _ =>
      ⟨falseSigmaMat k, List.replicate k 0, List.length_replicate, falseSigmaMat_inScope k hr,
        fun _ v => iff_of_false (sigma_falseSigmaMat k v) (fun ⟨_, h, _⟩ => absurd h List.not_mem_nil)⟩
  | x :: xs, hxs => by
      have hx := hxs x (List.mem_cons_self ..)
      obtain ⟨p', bs', hlen', hsc', hsem'⟩ :=
        sigma_disj_list k r hr xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
      obtain ⟨_, p_or, _, hsc_or, hsem_or⟩ :=
        sigma_and_or (R := R) (A := A) (b := b) x.2 bs' (hx.1.trans hlen'.symm) r x.1 p' hx.2 hsc'
      refine ⟨p_or, List.zipWith (· + ·) x.2 bs', ?_, hsc_or, fun hL v => ?_⟩
      · simp [List.length_zipWith, hx.1, hlen']
      · rw [(hsem_or hL v).2, hsem' hL v, List.exists_mem_cons_iff]

end SigmaBooleanClosure

/-! ### 1c. Basic General-`n` Row Laws (`Laws (rows 1)`, `Closed (rows 1)`, `rowsN_mono`) -/

section BasicRowLawsN

variable {n : ℕ} {rows : Rows}

theorem rowsN_le (hR : presents (· ≤ n) false rows) {k : ℕ} (hk : k ≤ n) {a b : O}
    (h : rows k a b) : a ≤ b := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact (hR.1 a b).1 h
  · exact ((hR.2 k hpos hk a b).1 h).1

theorem rowsN_refl (hR : presents (· ≤ n) false rows) {k : ℕ} (hk : k ≤ n) (a : O) :
    rows k a a := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · exact (hR.1 a a).2 le_rfl
  · exact (hR.2 k hpos hk a a).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩

theorem rowsN_mono (hR : presents (· ≤ n) false rows) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k)
    (hkn : k ≤ n) {a b : O} (h : rows k a b) : rows j a b := by
  rw [hR.2 j hj (hjk.trans hkn)]
  have hk := (hR.2 k (hj.trans hjk) hkn a b).1 h
  exact ⟨hk.1, fun blocks hlen r p hs v hv => hk.2 blocks (hlen.trans hjk) r p hs v hv⟩

theorem rowsN_trans (hR : presents (· ≤ n) false rows) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {a b c : O} (hab : rows k a b) (hbc : rows k b c) : rows k a c := by
  rw [hR.2 k hk1 hkn] at hab hbc ⊢
  refine ⟨hab.1.trans hbc.1, fun blocks hlen r p hs v hv => ?_⟩
  exact (hab.2 blocks hlen r p hs v hv).trans
    (hbc.2 blocks hlen r p hs v (fun i hi => (hv i hi).trans_le hab.1))

theorem rowsN_laws1 (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) : Laws (rows 1) where
  refl := rowsN_refl hR hn
  le := rowsN_le hR hn
  trans := rowsN_trans hR le_rfl hn
  between := fun {a b c} hac hab hbc => by
    rw [hR.2 1 one_pos hn] at hac ⊢
    refine ⟨hab, fun blocks hlen r p hs v hv => ?_⟩
    rcases blocks with _ | ⟨m, bs⟩
    · exact Iff.rfl
    · have hbs : bs = [] := by cases bs with | nil => rfl | cons _ _ => simp at hlen
      subst hbs
      constructor
      · rw [sigma_cons, sigma_cons]
        rintro ⟨x, hx, hev⟩
        exact ⟨x, fun t => (hx t).trans_le hab, hev⟩
      · intro hsb
        have hsc : sigma rows (· ≤ n) false c p [m] v := by
          rw [sigma_cons] at hsb ⊢
          rcases hsb with ⟨x, hx, hev⟩
          exact ⟨x, fun t => (hx t).trans_le hbc, hev⟩
        exact (hac.2 [m] le_rfl r p hs v hv).2 hsc

theorem rowsN_closed1 (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) : Closed (rows 1) := by
  intro κ L hκL hlim
  rcases hκL.eq_or_lt with rfl | hlt
  · exact rowsN_refl hR hn κ
  · let S : Set O := {y | y < L ∧ rows 1 κ y}
    have hS : S.Nonempty := ⟨κ, hlt, rowsN_refl hR hn κ⟩
    have hbdd : BddAbove S := ⟨L, fun y hy => hy.1.le⟩
    have hsup : sSup S = L := by
      refine le_antisymm (csSup_le hS fun y hy => hy.1.le) (le_of_forall_lt fun α hα => ?_)
      obtain ⟨y, hαy, hyL, hκy⟩ := hlim α hα
      exact hαy.trans_le (le_csSup hbdd ⟨hyL, hκy⟩)
    rw [← hsup]
    exact rowOne_closed_right hR hn hS hbdd (fun y hy => hy.2)

theorem hardWallN_zero (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) : Wall (rows 1) 0 := by
  intro u hu y hy h1
  have hu0 : u = 0 := nonpos_iff_eq_zero.1 hu
  subst hu0
  have key := ((hR.2 1 one_pos hn 0 y).1 h1).2 [1] le_rfl 0 ff
    (by simp [ff, tt, OriginalProblems.Patterns.Matrix.inScope])
    (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero _))
  have hy_sig : sigma rows (· ≤ n) false y ff [1] (fun _ => 0) :=
    ⟨fun _ => 0, fun _ => hy, by simp [sigma, ff, tt, OriginalProblems.Patterns.Matrix.eval]⟩
  obtain ⟨a, ha, _⟩ := key.2 hy_sig
  exact (ha 0).not_ge (bot_le : (0 : O) ≤ a 0)

theorem wall_not_rowsN {H : O} (hW : Wall (rows 1) H) (hR : presents (· ≤ n) false rows)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {u y : O} (hu : u ≤ H) (hy : H < y) :
    ¬ rows k u y :=
  fun h => hW u hu y hy (rowsN_mono hR le_rfl hk1 hkn h)

end BasicRowLawsN

/-! ### 2. General `n`-Row Main Structural Lemma (`mainStructuralLemmaN`), Hard-Wall & `Min1` Shift -/

section MainStructuralLemmaN

variable {n : ℕ} {rows : Rows}

/-- The shift `ξ ↦ α + ξ` is a full `{rows 1, ..., rows n}`-isomorphism on `[1, γ)`. -/
def ShiftBelowN (n : ℕ) (rows : Rows) (α γ : O) : Prop :=
  ∀ a b, 0 < a → a ≤ b → b < γ →
    ∀ k, 1 ≤ k → k ≤ n → (rows k (α + a) (α + b) ↔ rows k a b)

private theorem rowOne_across_constN (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α a γ : O} (hS : ShiftBelowN n rows α γ) (ha : 0 < a) (h1 : rows 1 a γ)
    {u y : O} (hu : u ≤ α) (hay : α + a ≤ y) (hyγ : y < α + γ) :
    rows 1 u y ↔ rows 1 u (α + a) := by
  have hL := rowsN_laws1 hR hn
  constructor
  · intro huy
    exact hL.between huy (hu.trans le_self_add) hay
  · intro hua
    by_contra hnuy
    have hbdd : BoundedReach (rows 1) u := ⟨y, hu.trans_lt (lt_add_pos α ha |>.trans_le hay), hnuy⟩
    obtain ⟨H, hH⟩ := exists_isLh hL (rowsN_closed1 hR hn) hbdd
    have haH : α + a ≤ H := hH.2 hua
    have hHy : H < y := by
      by_contra hge
      exact hnuy (hL.between hH.1 (hu.trans (le_self_add.trans hay)) (not_lt.1 hge))
    have hH1y : H + 1 ≤ y := Order.add_one_le_of_lt hHy
    have hαH : α ≤ H := le_self_add.trans haH
    set h := H - α with hh_def
    have hαh : α + h = H := Ordinal.add_sub_cancel_of_le hαH
    have hah : a ≤ h := (add_le_add_iff_left α).1 (by rwa [hαh])
    have hh1γ : h + 1 < γ := by
      apply (add_lt_add_iff_left α).1
      rw [← add_assoc, hαh]
      exact hH1y.trans_lt hyγ
    have hnot : ¬ rows 1 (α + a) (α + (h + 1)) := by
      intro hr
      rw [← add_assoc, hαh] at hr
      exact (lt_add_one H).not_ge (hH.2 (hL.trans hua hr))
    have hnot' : ¬ rows 1 a (h + 1) :=
      fun hr => hnot ((hS a (h + 1) ha (hah.trans le_self_add) hh1γ 1 le_rfl hn).2 hr)
    exact hnot' (hL.between h1 (hah.trans le_self_add) hh1γ.le)

private theorem exists_pseudoWallN (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α a : O} (ha : 0 < a) :
    ∃ m₀ < a,
      (∀ u ≤ α, ¬ rows 1 u (α + a) → ∀ z, α + m₀ < z → ¬ rows 1 u z) ∧
      (∀ w, α < w → w ≤ α + m₀ → ∀ z, α + m₀ < z → ¬ rows 1 w z) := by
  have hL := rowsN_laws1 hR hn
  let U : Set O := {u | u ≤ α ∧ ¬ rows 1 u (α + a) ∧ ∃ z, α < z ∧ rows 1 u z}
  by_cases hU : U.Nonempty
  · let u₀ := sInf U
    have hu₀ : u₀ ∈ U := csInf_mem hU
    have hbdd : BoundedReach (rows 1) u₀ :=
      ⟨α + a, hu₀.1.trans_lt (lt_add_pos α ha), hu₀.2.1⟩
    obtain ⟨M, hM⟩ := exists_isLh hL (rowsN_closed1 hR hn) hbdd
    have hαM : α < M := by
      obtain ⟨z, hαz, huz⟩ := hu₀.2.2
      exact hαz.trans_le (hM.2 huz)
    have hMa : M < α + a := by
      by_contra hge
      exact hu₀.2.1 (hL.between hM.1 (hu₀.1.trans le_self_add) (not_lt.1 hge))
    refine ⟨M - α, sub_lt_of_lt_add' hαM.le hMa, ?_, ?_⟩
    · rw [Ordinal.add_sub_cancel_of_le hαM.le]
      intro u hu hnu z hMz huz
      have huU : u ∈ U := ⟨hu, hnu, z, hαM.trans hMz, huz⟩
      have hu₀u : u₀ ≤ u := csInf_le (OrderBot.bddBelow U) huU
      exact hMz.not_ge (hM.2 (hL.trans (hL.between hM.1 hu₀u (hu.trans hαM.le)) huz))
    · rw [Ordinal.add_sub_cancel_of_le hαM.le]
      intro w hαw hwM z hMz hwz
      exact hMz.not_ge (hM.2 (hL.trans (hL.between hM.1 (hu₀.1.trans hαw.le) hwM) hwz))
  · refine ⟨0, ha, ?_, ?_⟩
    · rw [add_zero]
      intro u hu hnu z hαz huz
      exact hU ⟨u, hu, hnu, z, hαz, huz⟩
    · rw [add_zero]
      intro w hαw hwα
      exact (hαw.not_ge hwα).elim

private theorem sameTypeN_shift_pseudoWall (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {α a γ m₀ : O} (hN2 : NoRow2Across rows α γ) (hS : ShiftBelowN n rows α γ)
    (ha : 0 < a) (h1 : rows 1 a γ)
    (hPW1 : ∀ u ≤ α, ¬ rows 1 u (α + a) → ∀ z, α + m₀ < z → ¬ rows 1 u z)
    (hPW2 : ∀ w, α < w → w ≤ α + m₀ → ∀ z, α + m₀ < z → ¬ rows 1 w z)
    {N : ℕ} {E E' w w' : ℕ → O} (Mask : ℕ → Prop)
    (hE : ∀ i < N, (Mask i → E i = E' i ∧ E i ≤ α + m₀) ∧
      (¬ Mask i → E i = α + w i ∧ E' i = α + w' i))
    (hw : ∀ i < N, ¬ Mask i → m₀ < w i ∧ w i < γ)
    (hw' : ∀ i < N, ¬ Mask i → m₀ < w' i ∧ w' i < γ)
    (hT : SameTypeN n rows N w w') :
    SameTypeN n rows N E E' := by
  have hn1 : 1 ≤ n := by omega
  have hL := rowsN_laws1 hR hn1
  have h1_const : ∀ u ≤ α + m₀, ∀ z, α + m₀ < z → z < α + γ →
      (rows 1 u z ↔ (u ≤ α ∧ rows 1 u (α + a))) := by
    intro u huM z hMz hzγ
    rcases le_or_gt u α with huα | hαu
    · simp only [huα, true_and]
      by_cases hua : rows 1 u (α + a)
      · refine iff_of_true ?_ hua
        rcases le_or_gt z (α + a) with hza | haz
        · exact hL.between hua (huα.trans (le_self_add.trans hMz.le)) hza
        · exact (rowOne_across_constN hR hn1 hS ha h1 huα haz.le hzγ).2 hua
      · exact iff_of_false (hPW1 u huα hua z hMz) hua
    · exact iff_of_false (hPW2 u hαu huM z hMz) (fun h => hαu.not_ge h.1)
  have hk_false : ∀ k, 2 ≤ k → k ≤ n → ∀ u ≤ α + m₀, ∀ z, α + m₀ < z → z < α + γ → ¬ rows k u z := by
    intro k hk2 hkn u huM z hMz hzγ hk
    have h2 : rows 2 u z := rowsN_mono hR (by decide) hk2 hkn hk
    rcases le_or_gt u α with huα | hαu
    · exact hN2 u huα z (le_self_add.trans_lt hMz) hzγ h2
    · exact hPW2 u hαu huM z hMz (rowsN_mono hR le_rfl (by decide) hn h2)
  intro i hi j hj
  by_cases hMi : Mask i <;> by_cases hMj : Mask j
  · obtain ⟨ei, -⟩ := (hE i hi).1 hMi
    obtain ⟨ej, -⟩ := (hE j hj).1 hMj
    rw [ei, ej]
    exact ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩
  · obtain ⟨ei, hiM⟩ := (hE i hi).1 hMi
    obtain ⟨ej, ej'⟩ := (hE j hj).2 hMj
    obtain ⟨hwj1, hwj2⟩ := hw j hj hMj
    obtain ⟨hwj1', hwj2'⟩ := hw' j hj hMj
    have hlt : α + m₀ < E j := by rw [ej]; exact (add_lt_add_iff_left α).2 hwj1
    have hlt' : α + m₀ < E' j := by rw [ej']; exact (add_lt_add_iff_left α).2 hwj1'
    have hγj : E j < α + γ := by rw [ej]; exact (add_lt_add_iff_left α).2 hwj2
    have hγj' : E' j < α + γ := by rw [ej']; exact (add_lt_add_iff_left α).2 hwj2'
    have hiM' : E' i ≤ α + m₀ := ei ▸ hiM
    refine ⟨iff_of_true (hiM.trans hlt.le) (hiM'.trans hlt'.le), fun k hk1 hkn => ?_⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [h1_const _ hiM _ hlt hγj, h1_const _ hiM' _ hlt' hγj', ei]
    · exact iff_of_false (hk_false k hk2 hkn _ hiM _ hlt hγj)
        (hk_false k hk2 hkn _ hiM' _ hlt' hγj')
  · obtain ⟨ei, ei'⟩ := (hE i hi).2 hMi
    obtain ⟨ej, hjM⟩ := (hE j hj).1 hMj
    obtain ⟨hwi1, _⟩ := hw i hi hMi
    obtain ⟨hwi1', _⟩ := hw' i hi hMi
    have hlt : E j < E i := hjM.trans_lt (by rw [ei]; exact (add_lt_add_iff_left α).2 hwi1)
    have hlt' : E' j < E' i :=
      (ej ▸ hjM).trans_lt (by rw [ei']; exact (add_lt_add_iff_left α).2 hwi1')
    refine ⟨iff_of_false (not_le.2 hlt) (not_le.2 hlt'), fun k _ hkn => ?_⟩
    exact iff_of_false (fun h => not_le.2 hlt (rowsN_le hR hkn h))
      (fun h => not_le.2 hlt' (rowsN_le hR hkn h))
  · obtain ⟨ei, ei'⟩ := (hE i hi).2 hMi
    obtain ⟨ej, ej'⟩ := (hE j hj).2 hMj
    obtain ⟨hwi1, hwi2⟩ := hw i hi hMi
    obtain ⟨hwi1', hwi2'⟩ := hw' i hi hMi
    obtain ⟨hwj1, hwj2⟩ := hw j hj hMj
    obtain ⟨hwj1', hwj2'⟩ := hw' j hj hMj
    rw [ei, ei', ej, ej', add_le_add_iff_left, add_le_add_iff_left]
    refine ⟨(hT i hi j hj).1, fun k hk1 hkn => ?_⟩
    by_cases hle : w i ≤ w j
    · have hle' : w' i ≤ w' j := (hT i hi j hj).1.1 hle
      rw [hS (w i) (w j) (zero_le.trans_lt hwi1) hle hwj2 k hk1 hkn,
        hS (w' i) (w' j) (zero_le.trans_lt hwi1') hle' hwj2' k hk1 hkn]
      exact (hT i hi j hj).2 k hk1 hkn
    · have hle' : ¬ w' i ≤ w' j := fun h => hle ((hT i hi j hj).1.2 h)
      exact iff_of_false
        (fun h => hle ((add_le_add_iff_left α).1 (rowsN_le hR hkn h)))
        (fun h => hle' ((add_le_add_iff_left α).1 (rowsN_le hR hkn h)))

private theorem sameTypeN_unshift (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α γ : O} (hS : ShiftBelowN n rows α γ) {N : ℕ} {E E' : ℕ → O}
    (hE : ∀ i < N, α ≤ E i ∧ E i < α + γ) (hE' : ∀ i < N, α ≤ E' i ∧ E' i < α + γ)
    (hz : ∀ i < N, E i = α ↔ E' i = α)
    (hT : SameTypeN n rows N E E') :
    SameTypeN n rows N (fun i => E i - α) (fun i => E' i - α) := by
  have hrec : ∀ {F : ℕ → O}, (∀ i < N, α ≤ F i ∧ F i < α + γ) → ∀ i < N,
      α + (F i - α) = F i ∧ F i - α < γ := fun hF i hi =>
    ⟨Ordinal.add_sub_cancel_of_le (hF i hi).1, sub_lt_of_lt_add' (hF i hi).1 (hF i hi).2⟩
  have hzero_iff : ∀ {F : ℕ → O}, (∀ i < N, α ≤ F i ∧ F i < α + γ) → ∀ i < N,
      F i - α = 0 ↔ F i = α := fun hF i hi => by
    constructor
    · intro h0; have := (hrec hF i hi).1; rw [h0, add_zero] at this; exact this.symm
    · intro hα; rw [hα, Ordinal.sub_self]
  intro i hi j hj
  obtain ⟨ei, bi⟩ := hrec hE i hi
  obtain ⟨ej, bj⟩ := hrec hE j hj
  obtain ⟨ei', bi'⟩ := hrec hE' i hi
  obtain ⟨ej', bj'⟩ := hrec hE' j hj
  have hle_iff : E i - α ≤ E j - α ↔ E' i - α ≤ E' j - α :=
    calc E i - α ≤ E j - α ↔ α + (E i - α) ≤ α + (E j - α) := (add_le_add_iff_left α).symm
      _ ↔ E i ≤ E j := by rw [ei, ej]
      _ ↔ E' i ≤ E' j := (hT i hi j hj).1
      _ ↔ α + (E' i - α) ≤ α + (E' j - α) := by rw [ei', ej']
      _ ↔ E' i - α ≤ E' j - α := add_le_add_iff_left α
  refine ⟨hle_iff, fun k hk1 hkn => ?_⟩
  dsimp only
  by_cases h0i : E i - α = 0
  · have h0i' : E' i - α = 0 := (hzero_iff hE' i hi).2 ((hz i hi).1 ((hzero_iff hE i hi).1 h0i))
    by_cases h0j : E j - α = 0
    · have h0j' : E' j - α = 0 := (hzero_iff hE' j hj).2 ((hz j hj).1 ((hzero_iff hE j hj).1 h0j))
      rw [h0i, h0j, h0i', h0j']
    · have h0j' : E' j - α ≠ 0 := fun h =>
        h0j ((hzero_iff hE j hj).2 ((hz j hj).2 ((hzero_iff hE' j hj).1 h)))
      rw [h0i, h0i']
      exact iff_of_false
        (wall_not_rowsN (hardWallN_zero hR hn) hR hk1 hkn le_rfl (pos_iff_ne_zero.2 h0j))
        (wall_not_rowsN (hardWallN_zero hR hn) hR hk1 hkn le_rfl (pos_iff_ne_zero.2 h0j'))
  · have h0i' : E' i - α ≠ 0 := fun h =>
      h0i ((hzero_iff hE i hi).2 ((hz i hi).2 ((hzero_iff hE' i hi).1 h)))
    by_cases hle : E i - α ≤ E j - α
    · rw [← hS (E i - α) (E j - α) (pos_iff_ne_zero.2 h0i) hle bj k hk1 hkn,
        ← hS (E' i - α) (E' j - α) (pos_iff_ne_zero.2 h0i') (hle_iff.1 hle) bj' k hk1 hkn,
        ei, ej, ei', ej']
      exact (hT i hi j hj).2 k hk1 hkn
    · exact iff_of_false (fun h => hle (rowsN_le hR hkn h))
        (fun h => hle (hle_iff.2 (rowsN_le hR hkn h)))

/-- **General `n`-row lower relativization (arbitrary `blocks : List ℕ`):**
Given `χ` with `χ.inScope (blocks.sum + r)`, constructs a single matrix `p` (with one extra
parameter for `α`) such that for all `0 < L ≤ γ` and all `u < L`,
`sigma (α + L) p blocks (α + u, α) ↔ sigma L χ blocks u`. -/
private theorem exists_lower_matrixN (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {α γ : O} (hS : ShiftBelowN n rows α γ) :
    ∀ (blocks : List ℕ) (r : ℕ) (χ : Mx), χ.inScope (blocks.sum + r) →
      ∃ p : Mx, p.inScope (blocks.sum + (r + 1)) ∧
        ∀ {L : O}, 0 < L → L ≤ γ → ∀ u : ℕ → O, (∀ i < r, u i < L) →
          (sigma rows (· ≤ n) false (α + L) p blocks (fun i => if i < r then α + u i else α) ↔
            sigma rows (· ≤ n) false L χ blocks u)
  | [], r, χ, hχ => by
      simp only [List.sum_nil, zero_add] at hχ ⊢
      let D : Set (ℕ → O) := {E | (∀ i < r + 1, E i < α + γ) ∧ E r = α}
      let Pr : (ℕ → O) → Prop := fun E => (∀ i < r, α ≤ E i) → evN n rows χ (fun i => E i - α)
      have hinv : ∀ E ∈ D, ∀ E' ∈ D, SameTypeN n rows (r + 1) E E' → (Pr E ↔ Pr E') := by
        intro E hE E' hE' hT'
        have hz : E r = α := hE.2
        have hz' : E' r = α := hE'.2
        have hguard : ∀ i < r, (α ≤ E i ↔ α ≤ E' i) := fun i hi => by
          have h := (hT' r (by omega) i (by omega)).1
          rwa [hz, hz'] at h
        have heq_α : ∀ i < r, (E i = α ↔ E' i = α) := fun i hi => by
          have h1 := (hT' i (by omega) r (by omega)).1
          have h2 := (hT' r (by omega) i (by omega)).1
          rw [hz, hz'] at h1 h2
          rw [le_antisymm_iff, le_antisymm_iff, h1, h2]
        have hg : (∀ i < r, α ≤ E i) ↔ (∀ i < r, α ≤ E' i) :=
          forall_congr' fun i => forall_congr' fun hi => hguard i hi
        change (_ → _) ↔ (_ → _)
        rw [← hg]
        refine imp_congr_right fun hall_g => ?_
        have hall_g' : ∀ i < r, α ≤ E' i := fun i hi => (hguard i hi).1 (hall_g i hi)
        exact evalN_congr hR χ r _ _ hχ
          (sameTypeN_unshift hR hn hS (fun i hi => ⟨hall_g i hi, hE.1 i (by omega)⟩)
            (fun i hi => ⟨hall_g' i hi, hE'.1 i (by omega)⟩) heq_α (hT'.mono (by omega)))
      obtain ⟨S, hSs, hSsem⟩ := definableN (n := n) (rows := rows) (Nat.succ_pos r) D Pr hinv
      refine ⟨diagSubset S, hSs, fun {L} hL hLγ u hu => ?_⟩
      simp only [sigma]
      let vα : ℕ → O := fun i => if i < r then α + u i else α
      have hvD : vα ∈ D := by
        refine ⟨fun i hi => ?_, by simp [vα]⟩
        dsimp [vα]
        split_ifs with hir
        · exact (add_lt_add_iff_left α).2 ((hu i hir).trans_le hLγ)
        · exact lt_add_pos α (hL.trans_le hLγ)
      change evN n rows (diagSubset S) vα ↔ evN n rows χ u
      rw [hSsem vα hvD]
      have hge : ∀ i < r, α ≤ vα i := fun i hi => by simp [vα, hi]
      refine ⟨fun h => ?_, fun h _ => ?_⟩
      · exact (evalN_congr_eq hR χ hχ fun i hi => by simp [vα, hi]).1 (h hge)
      · exact (evalN_congr_eq hR χ hχ fun i hi => by simp [vα, hi]).2 h
  | m :: bs, r, χ, hχ => by
      have hχ' : χ.inScope (bs.sum + (m + r)) := by
        simp only [List.sum_cons] at hχ; exact inScope_mono χ hχ (by omega)
      obtain ⟨p', hp's, hp'sem⟩ := exists_lower_matrixN hR hn hS bs (m + r) χ hχ'
      -- Guard `∀ t : Fin m, α ≤ x t` in environment `push m x vα` (where `α` sits at index `m + r`).
      let g : Mx := conjL ((List.finRange m).map fun t => .le (m + r) t.val)
      have hg_scope : g.inScope (m + r + 1) := by
        apply conjL_scope (by omega)
        intro q hq
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hq
        exact ⟨by omega, by omega⟩
      let p : Mx := attachOrL bs p' (.neg g)
      have hp_scope : p.inScope ((m :: bs).sum + (r + 1)) := by
        have h1 := (attachOrL_andL_inScope bs (m + r + 1) p' (.neg g) hp's hg_scope).1
        have heq : bs.sum + (m + r + 1) = (m :: bs).sum + (r + 1) := by
          simp [List.sum_cons]; omega
        rwa [heq] at h1
      refine ⟨p, hp_scope, fun {L} hL hLγ u hu => ?_⟩
      have hαL_pos : 0 < α + L := (bot_le : (0 : O) ≤ α).trans_lt (lt_add_pos α hL)
      let vα : ℕ → O := fun i => if i < r then α + u i else α
      have hpush_eq : ∀ (X : Fin m → O), ∀ i < m + r + 1,
          push m (fun t => α + X t) vα i =
            (if i < m + r then α + push m X u i else α) := by
        intro X i hi
        by_cases him : i < m
        · rw [push_lt _ _ him, push_lt _ _ him, if_pos (by omega)]
        · have hge : m ≤ i := by omega
          rw [push_ge _ _ hge, push_ge _ _ hge]
          by_cases hir : i < m + r
          · simp [vα, hir, show i - m < r by omega]
          · have hi_eq : i = m + r := by omega
            subst hi_eq
            simp [vα]
      have hg_eval : ∀ (x : Fin m → O),
          evN n rows g (push m x vα) ↔ ∀ t : Fin m, α ≤ x t := by
        intro x
        rw [evN_conjL]
        constructor
        · intro h t
          have ht := h (.le (m + r) t.val) (List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
          change push m x vα (m + r) ≤ push m x vα t.val at ht
          rw [push_ge x vα (by omega), show m + r - m = r by omega, push_lt x vα t.isLt] at ht
          simpa [vα] using ht
        · intro h q hq
          obtain ⟨t, _, rfl⟩ := List.mem_map.1 hq
          change push m x vα (m + r) ≤ push m x vα t.val
          rw [push_ge x vα (by omega), show m + r - m = r by omega, push_lt x vα t.isLt]
          simpa [vα] using h t
      rw [sigma_cons, sigma_cons]
      constructor
      · rintro ⟨x, hx, hnot⟩
        dsimp only [p] at hnot
        rw [(sigma_attachOrL_andL hαL_pos bs p' (.neg g) (push m x vα)).1] at hnot
        simp only [OriginalProblems.Patterns.Matrix.eval, not_or, not_not] at hnot
        have hge : ∀ t : Fin m, α ≤ x t := (hg_eval x).1 hnot.2
        let X : Fin m → O := fun t => x t - α
        have hXlt : ∀ t, X t < L := fun t => sub_lt_of_lt_add' (hge t) (hx t)
        have hx_eq : (fun t => α + X t) = x := funext fun t => Ordinal.add_sub_cancel_of_le (hge t)
        refine ⟨X, hXlt, ?_⟩
        rw [← hp'sem hL hLγ (push m X u) (fun i hi => by
          by_cases him : i < m
          · rw [push_lt X u him]; exact hXlt _
          · rw [push_ge X u (by omega)]; exact hu _ (by omega))]
        rw [← sigma_congr_eq bs (m + r + 1) p' hp's (hpush_eq X), hx_eq]
        exact hnot.1
      · rintro ⟨X, hXlt, hnot⟩
        refine ⟨fun t => α + X t, fun t => (add_lt_add_iff_left α).2 (hXlt t), ?_⟩
        dsimp only [p]
        rw [(sigma_attachOrL_andL hαL_pos bs p' (.neg g) _).1]
        simp only [OriginalProblems.Patterns.Matrix.eval, not_or, not_not]
        refine ⟨?_, (hg_eval _).2 fun t => le_self_add⟩
        rw [sigma_congr_eq bs (m + r + 1) p' hp's (hpush_eq X)]
        rw [hp'sem hL hLγ (push m X u) (fun i hi => by
          by_cases him : i < m
          · rw [push_lt X u him]; exact hXlt _
          · rw [push_ge X u (by omega)]; exact hu _ (by omega))]
        exact hnot

/-- Helper combining low values (`Mask i = true`) and shifted offsets (`Mask i = false`). -/
private def combineN (α : O) (r : ℕ) (Mask : Fin r → Bool) (low : Fin r → O)
    (off : ℕ → O) : ℕ → O :=
  fun i => if h : i < r then (if Mask ⟨i, h⟩ then low ⟨i, h⟩ else α + off i) else 0

/-- Validity of an offset tuple `off` for `(Mask, L)` relative to `m₀`. -/
private def offValidN (m₀ : O) (r : ℕ) (Mask : Fin r → Bool) (L : O) (off : ℕ → O) : Prop :=
  off r = m₀ ∧ ∀ i : Fin r, Mask i = false → m₀ < off i.val ∧ off i.val < L

private def appendMask {m r : ℕ} (Sx : Fin m → Bool) (Mask : Fin r → Bool) : Fin (m + r) → Bool :=
  fun i => if h : i.val < m then Sx ⟨i.val, h⟩ else Mask ⟨i.val - m, by omega⟩

private def appendLow {m r : ℕ} (xl : Fin m → O) (low : Fin r → O) : Fin (m + r) → O :=
  fun i => if h : i.val < m then xl ⟨i.val, h⟩ else low ⟨i.val - m, by omega⟩

/-- **General `n`-row finite-basis lifting across a pseudo-hard-wall (arbitrary `blocks : List ℕ`):**
For any `p` with `p.inScope (blocks.sum + r)`, there is a **finite** set `ℱ` of pairs `(χ, bs')`
with `bs'.length = blocks.length` and `χ.inScope (bs'.sum + (r + 1))` such that for every
`(Mask, low)` bounded by `α + m₀`, some `(χ, bs') ∈ ℱ` represents
`sigma (α + L) p blocks (combineN α r Mask low off)` uniformly for all `L ∈ [a, γ]` and all
valid offset tuples `off`. -/
private theorem exists_finite_lift_basisN (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {α a γ m₀ : O} (hN2 : NoRow2Across rows α γ) (hS : ShiftBelowN n rows α γ)
    (ha : 0 < a) (h1 : rows 1 a γ) (hm₀ : m₀ < a)
    (hPW1 : ∀ u ≤ α, ¬ rows 1 u (α + a) → ∀ z, α + m₀ < z → ¬ rows 1 u z)
    (hPW2 : ∀ w, α < w → w ≤ α + m₀ → ∀ z, α + m₀ < z → ¬ rows 1 w z) :
    ∀ (blocks : List ℕ) (r : ℕ) (p : Mx), p.inScope (blocks.sum + r) →
      ∃ ℱ : Finset (Mx × List ℕ),
        (∀ x ∈ ℱ, x.2.length = blocks.length ∧ x.1.inScope (x.2.sum + (r + 1))) ∧
        ∀ (Mask : Fin r → Bool) (low : Fin r → O),
          (∀ i, Mask i = true → low i ≤ α + m₀) →
          ∃ x ∈ ℱ, ∀ {L : O}, a ≤ L → L ≤ γ → ∀ off : ℕ → O,
            offValidN m₀ r Mask L off →
            (sigma rows (· ≤ n) false (α + L) p blocks (combineN α r Mask low off) ↔
              sigma rows (· ≤ n) false L x.1 x.2 off)
  | [], r, p, hp => by
      simp only [List.sum_nil, zero_add] at hp
      let ℱ : Finset (Mx × List ℕ) :=
        (Finset.univ : Finset (Finset (TblN n (r + 1)))).image (fun S => (diagSubset S, []))
      refine ⟨ℱ, ?_, ?_⟩
      · intro x hx
        obtain ⟨S, _, rfl⟩ := Finset.mem_image.1 hx
        exact ⟨rfl, by simpa using diagSubset_scope (Nat.succ_pos r) S⟩
      · intro Mask low hlow
        let D : Set (ℕ → O) :=
          {off | off r = m₀ ∧ ∀ i : Fin r, Mask i = false → m₀ < off i.val ∧ off i.val < γ}
        let Pr : (ℕ → O) → Prop := fun off => evN n rows p (combineN α r Mask low off)
        have hinv : ∀ u ∈ D, ∀ w ∈ D, SameTypeN n rows (r + 1) u w → (Pr u ↔ Pr w) := by
          intro u hu w hw hT'
          apply evalN_congr hR p r _ _ hp
          refine sameTypeN_shift_pseudoWall hR hn hN2 hS ha h1 hPW1 hPW2
            (fun i => if h : i < r then Mask ⟨i, h⟩ = true else False) ?_ ?_ ?_ (hT'.mono (by omega))
          · intro i hi
            simp only [hi, dite_true, combineN]
            by_cases hM : Mask ⟨i, hi⟩ = true
            · simp [hM, hlow ⟨i, hi⟩ hM]
            · simp [hM]
          · intro i hi hM
            simp only [hi, dite_true] at hM
            exact hu.2 ⟨i, hi⟩ (Bool.eq_false_iff.2 hM)
          · intro i hi hM
            simp only [hi, dite_true] at hM
            exact hw.2 ⟨i, hi⟩ (Bool.eq_false_iff.2 hM)
        obtain ⟨S, _, hSsem⟩ := definableN (n := n) (rows := rows) (Nat.succ_pos r) D Pr hinv
        refine ⟨(diagSubset S, []), Finset.mem_image.2 ⟨S, Finset.mem_univ S, rfl⟩,
          fun {L} _ hLγ off hoff => ?_⟩
        have hoffD : off ∈ D :=
          ⟨hoff.1, fun i hi => ⟨(hoff.2 i hi).1, (hoff.2 i hi).2.trans_le hLγ⟩⟩
        simp only [sigma]
        exact (hSsem off hoffD).symm
  | m :: bs, r, p, hp => by
      have hp' : p.inScope (bs.sum + (m + r)) := by
        simp only [List.sum_cons] at hp; exact inScope_mono p hp (by omega)
      obtain ⟨ℱ', hℱ's, hℱ'sem⟩ :=
        exists_finite_lift_basisN hR hn hN2 hS ha h1 hm₀ hPW1 hPW2 bs (m + r) p hp'
      -- For each `(Sx, x') ∈ (Fin m → Bool) × ℱ'`, wrap `x'` with the guard `∀ t, Sx t = false → m₀ < X t`.
      let guardMat : (Fin m → Bool) → Mx := fun Sx =>
        conjL (((List.finRange m).filter (fun t => Sx t == false)).map fun t => .neg (.le t.val (m + r)))
      have hguard_scope : ∀ Sx, (guardMat Sx).inScope (m + r + 1) := fun Sx => by
        apply conjL_scope (by omega)
        intro q hq
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hq
        exact ⟨by omega, by omega⟩
      have hguard_eval : ∀ (Sx : Fin m → Bool) (X : Fin m → O) (off : ℕ → O), off r = m₀ →
          (evN n rows (guardMat Sx) (push m X off) ↔ ∀ t : Fin m, Sx t = false → m₀ < X t) := by
        intro Sx X off hoff
        rw [evN_conjL]
        constructor
        · intro h t ht
          have hmem : t ∈ (List.finRange m).filter (fun t => Sx t == false) :=
            List.mem_filter.2 ⟨List.mem_finRange t, by simp [ht]⟩
          have hq := h _ (List.mem_map.2 ⟨t, hmem, rfl⟩)
          change ¬ (push m X off t.val ≤ push m X off (m + r)) at hq
          rw [push_lt X off t.isLt, push_ge X off (by omega), show m + r - m = r by omega, hoff] at hq
          exact lt_of_not_ge hq
        · intro h q hq
          obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
          have htf : Sx t = false := by
            have := (List.mem_filter.1 ht).2
            simpa using this
          change ¬ (push m X off t.val ≤ push m X off (m + r))
          rw [push_lt X off t.isLt, push_ge X off (by omega), show m + r - m = r by omega, hoff]
          exact not_le.2 (h t htf)
      let wrapItem : (Fin m → Bool) × (Mx × List ℕ) → Mx × List ℕ := fun item =>
        (attachOrL item.2.2 item.2.1 (.neg (guardMat item.1)), m :: item.2.2)
      have hwrap_spec : ∀ (Sx : Fin m → Bool) (x' : Mx × List ℕ), x' ∈ ℱ' →
          (wrapItem (Sx, x')).2.length = (m :: bs).length ∧
          (wrapItem (Sx, x')).1.inScope ((wrapItem (Sx, x')).2.sum + (r + 1)) := by
        intro Sx x' hx'
        obtain ⟨hlen', hsc'⟩ := hℱ's x' hx'
        refine ⟨by simp [wrapItem, hlen'], ?_⟩
        have h1 := (attachOrL_andL_inScope x'.2 (m + r + 1) x'.1 (.neg (guardMat Sx)) hsc'
          (hguard_scope Sx)).1
        have heq : x'.2.sum + (m + r + 1) = (m :: x'.2).sum + (r + 1) := by
          simp [List.sum_cons]; omega
        rwa [heq] at h1
      -- For each finite subset `G` of `Finset.univ ×ˢ ℱ'`, pick a single `sigma_disj_list` representative.
      let U : Finset ((Fin m → Bool) × (Mx × List ℕ)) := Finset.univ ×ˢ ℱ'
      have hdisj_of : ∀ G : Finset ((Fin m → Bool) × (Mx × List ℕ)), G ⊆ U →
          ∃ y : Mx × List ℕ,
            y.2.length = (m :: bs).length ∧ y.1.inScope (y.2.sum + (r + 1)) ∧
            ∀ {L : O}, 0 < L → ∀ off : ℕ → O,
              sigma rows (· ≤ n) false L y.1 y.2 off ↔
                ∃ item ∈ G, sigma rows (· ≤ n) false L (wrapItem item).1 (wrapItem item).2 off := by
        intro G hGU
        obtain ⟨q, bs', hlen', hsc', hsem'⟩ :=
          sigma_disj_list (R := rows) (A := (· ≤ n)) (b := false) (m :: bs).length (r + 1)
            (Nat.succ_pos r) (G.toList.map wrapItem) (fun z hz => by
              obtain ⟨item, hitem, rfl⟩ := List.mem_map.1 hz
              have hmemU := hGU (Finset.mem_toList.1 hitem)
              exact hwrap_spec item.1 item.2 (Finset.mem_product.1 hmemU).2)
        refine ⟨(q, bs'), hlen', hsc', fun {L} hL off => ?_⟩
        rw [hsem' hL off]
        constructor
        · rintro ⟨z, hz, hsig⟩
          obtain ⟨item, hitem, rfl⟩ := List.mem_map.1 hz
          exact ⟨item, Finset.mem_toList.1 hitem, hsig⟩
        · rintro ⟨item, hitem, hsig⟩
          exact ⟨wrapItem item, List.mem_map.2 ⟨item, Finset.mem_toList.2 hitem, rfl⟩, hsig⟩
      let pick : {G : Finset _ // G ⊆ U} → Mx × List ℕ := fun G => (hdisj_of G.1 G.2).choose
      let ℱ : Finset (Mx × List ℕ) :=
        U.powerset.attach.image (fun G => pick ⟨G.1, Finset.mem_powerset.1 G.2⟩)
      refine ⟨ℱ, ?_, ?_⟩
      · intro y hy
        obtain ⟨G, _, rfl⟩ := Finset.mem_image.1 hy
        exact ⟨(hdisj_of G.1 (Finset.mem_powerset.1 G.2)).choose_spec.1,
          (hdisj_of G.1 (Finset.mem_powerset.1 G.2)).choose_spec.2.1⟩
      · intro Mask low hlow
        -- The finite set of `(Sx, x') ∈ U` realized by some low tuple `xl` bounded by `α + m₀`.
        let G : Finset ((Fin m → Bool) × (Mx × List ℕ)) :=
          U.filter fun item => ∃ xl : Fin m → O,
            (∀ t, item.1 t = true → xl t ≤ α + m₀) ∧
            ∀ {L : O}, a ≤ L → L ≤ γ → ∀ off' : ℕ → O,
              offValidN m₀ (m + r) (appendMask item.1 Mask) L off' →
              (sigma rows (· ≤ n) false (α + L) p bs
                  (combineN α (m + r) (appendMask item.1 Mask) (appendLow xl low) off') ↔
                sigma rows (· ≤ n) false L item.2.1 item.2.2 off')
        have hGU : G ⊆ U := Finset.filter_subset _ _
        let Gsub : {H // H ∈ U.powerset} := ⟨G, Finset.mem_powerset.2 hGU⟩
        refine ⟨pick ⟨G, hGU⟩, Finset.mem_image.2 ⟨Gsub, Finset.mem_attach _ _, rfl⟩,
          fun {L} haL hLγ off hoff => ?_⟩
        have hL_pos : 0 < L := ha.trans_le haL
        rw [(hdisj_of G hGU).choose_spec.2.2 hL_pos off]
        have hcomb_push : ∀ (Sx : Fin m → Bool) (xl X : Fin m → O),
            ∀ i < m + r,
              push m (fun t => if Sx t then xl t else α + X t) (combineN α r Mask low off) i =
                combineN α (m + r) (appendMask Sx Mask) (appendLow xl low) (push m X off) i := by
          intro Sx xl X i hi
          by_cases him : i < m
          · rw [push_lt _ _ him]
            simp only [combineN, hi, dite_true, appendMask, appendLow, him, push_lt X off him]
          · have hge : m ≤ i := by omega
            rw [push_ge _ _ hge]
            have hir : i - m < r := by omega
            simp only [combineN, hi, hir, dite_true, dite_false, appendMask, appendLow, him,
              push_ge X off hge]
        have hoff_push : ∀ (Sx : Fin m → Bool) (X : Fin m → O),
            (∀ t, X t < L) → (∀ t, Sx t = false → m₀ < X t) →
            offValidN m₀ (m + r) (appendMask Sx Mask) L (push m X off) := by
          intro Sx X hXlt hXgt
          refine ⟨?_, fun i hi => ?_⟩
          · rw [push_ge X off (by omega), show m + r - m = r by omega]; exact hoff.1
          · by_cases him : i.val < m
            · simp only [appendMask, him, dite_true] at hi
              rw [push_lt X off him]
              exact ⟨hXgt ⟨i.val, him⟩ hi, hXlt ⟨i.val, him⟩⟩
            · simp only [appendMask, him, dite_false] at hi
              rw [push_ge X off (by omega)]
              exact hoff.2 ⟨i.val - m, by omega⟩ hi
        constructor
        · rw [sigma_cons]
          rintro ⟨x, hx, hnot⟩
          let Sx : Fin m → Bool := fun t => decide (x t ≤ α + m₀)
          let xl : Fin m → O := fun t => if x t ≤ α + m₀ then x t else 0
          let X : Fin m → O := fun t => if x t ≤ α + m₀ then m₀ else x t - α
          have hxl_le : ∀ t, Sx t = true → xl t ≤ α + m₀ := fun t ht => by
            have hle : x t ≤ α + m₀ := by simpa [Sx] using ht
            simp [xl, hle]
          have hXlt : ∀ t, X t < L := fun t => by
            dsimp [X]; split_ifs with hle
            · exact hm₀.trans_le haL
            · exact sub_lt_of_lt_add' (le_self_add.trans (le_of_not_ge hle)) (hx t)
          have hXgt : ∀ t, Sx t = false → m₀ < X t := fun t ht => by
            have hgt : ¬ x t ≤ α + m₀ := by simpa [Sx] using ht
            dsimp [X]; rw [if_neg hgt]
            apply (add_lt_add_iff_left α).1
            rw [Ordinal.add_sub_cancel_of_le (le_self_add.trans (le_of_not_ge hgt))]
            exact lt_of_not_ge hgt
          have hx_rec : (fun t => if Sx t then xl t else α + X t) = x := by
            funext t
            by_cases hle : x t ≤ α + m₀
            · simp [Sx, xl, hle]
            · simp only [Sx, X, decide_eq_false hle, Bool.false_eq_true, ite_false, if_neg hle]
              exact Ordinal.add_sub_cancel_of_le (le_self_add.trans (le_of_not_ge hle))
          have hlow' : ∀ i : Fin (m + r), appendMask Sx Mask i = true → appendLow xl low i ≤ α + m₀ := by
            intro i hi
            by_cases him : i.val < m
            · simp only [appendMask, appendLow, him, dite_true] at hi ⊢
              exact hxl_le ⟨i.val, him⟩ hi
            · simp only [appendMask, appendLow, him, dite_false] at hi ⊢
              exact hlow ⟨i.val - m, by omega⟩ hi
          obtain ⟨x', hx'mem, hx'sem⟩ := hℱ'sem (appendMask Sx Mask) (appendLow xl low) hlow'
          have hitemG : (Sx, x') ∈ G :=
            Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ Sx, hx'mem⟩,
              ⟨xl, hxl_le, fun haL' hLγ' off' hoff' => hx'sem haL' hLγ' off' hoff'⟩⟩
          refine ⟨(Sx, x'), hitemG, ?_⟩
          dsimp only [wrapItem]
          rw [sigma_cons]
          refine ⟨X, hXlt, ?_⟩
          rw [(sigma_attachOrL_andL hL_pos x'.2 x'.1 (.neg (guardMat Sx)) (push m X off)).1]
          simp only [OriginalProblems.Patterns.Matrix.eval, not_or, not_not]
          refine ⟨?_, (hguard_eval Sx X off hoff.1).2 hXgt⟩
          rw [← hx'sem haL hLγ (push m X off) (hoff_push Sx X hXlt hXgt)]
          rw [← sigma_congr_eq bs (m + r) p hp' (hcomb_push Sx xl X), hx_rec]
          exact hnot
        · rintro ⟨⟨Sx, x'⟩, hitemG, hsig⟩
          obtain ⟨_, xl, hxl_le, hx'sem⟩ := Finset.mem_filter.1 hitemG
          dsimp only [wrapItem] at hsig
          rw [sigma_cons] at hsig
          obtain ⟨X, hXlt, hnot⟩ := hsig
          rw [(sigma_attachOrL_andL hL_pos x'.2 x'.1 (.neg (guardMat Sx)) (push m X off)).1] at hnot
          simp only [OriginalProblems.Patterns.Matrix.eval, not_or, not_not] at hnot
          have hXgt : ∀ t, Sx t = false → m₀ < X t := (hguard_eval Sx X off hoff.1).1 hnot.2
          let x : Fin m → O := fun t => if Sx t then xl t else α + X t
          have hxlt : ∀ t, x t < α + L := fun t => by
            dsimp [x]
            cases hSxt : Sx t
            · simp only [Bool.false_eq_true, ite_false]
              exact (add_lt_add_iff_left α).2 (hXlt t)
            · simp only [ite_true]
              exact (hxl_le t hSxt).trans_lt ((add_lt_add_iff_left α).2 (hm₀.trans_le haL))
          rw [sigma_cons]
          refine ⟨x, hxlt, ?_⟩
          rw [sigma_congr_eq bs (m + r) p hp' (hcomb_push Sx xl X)]
          rw [hx'sem haL hLγ (push m X off) (hoff_push Sx X hXlt hXgt)]
          exact hnot.1

/-- **General `n`-Row Carlson Main Structural Lemma (`n ≥ 2`):**
In any pure `R_n` presentation (`presents (· ≤ n) false rows`, `2 ≤ n`), if
`[0, α] ≰₂ [α + 1, α + γ)`, then `ξ ↦ α + ξ` is a full `{≤, rows 1, ..., rows n}`-isomorphism
from `[1, γ]` onto `[α + 1, α + γ]`. -/
theorem mainStructuralLemmaN (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n) {α : O} :
    ∀ γ : O, NoRow2Across rows α γ →
      ∀ a b : O, 0 < a → a ≤ b → b ≤ γ →
        ∀ k, 1 ≤ k → k ≤ n → (rows k (α + a) (α + b) ↔ rows k a b) := by
  have hn1 : 1 ≤ n := by omega
  intro γ
  induction γ using WellFoundedLT.induction with
  | ind γ ih =>
    intro hN2 a b ha hab hbγ k hk1 hkn
    rcases hbγ.lt_or_eq with hlt | hbe
    · exact ih b hlt
        (fun u hu y hy hyb => hN2 u hu y hy (hyb.trans ((add_lt_add_iff_left α).2 hlt)))
        a b ha hab le_rfl k hk1 hkn
    · subst hbe
      have hS : ShiftBelowN n rows α b := fun x y hx hxy hyb j hj1 hjn =>
        ih y hyb (fun u hu z hz hzy => hN2 u hu z hz (hzy.trans ((add_lt_add_iff_left α).2 hyb)))
          x y hx hxy le_rfl j hj1 hjn
      rcases hab.lt_or_eq with haγ | rfl
      · have hb0 : 0 < b := ha.trans haγ
        constructor
        · intro h
          rw [hR.2 k hk1 hkn] at h ⊢
          refine ⟨haγ.le, fun blocks hlen r χ hχ u hu => ?_⟩
          obtain ⟨p, hps, hpsem⟩ := exists_lower_matrixN hR hn1 hS blocks r χ hχ
          let vα : ℕ → O := fun i => if i < r then α + u i else α
          have hvα : ∀ i < r + 1, vα i < α + a := fun i hi => by
            dsimp [vα]; split_ifs with hir
            · exact (add_lt_add_iff_left α).2 (hu i hir)
            · exact lt_add_pos α ha
          rw [← hpsem ha haγ.le u hu, ← hpsem hb0 le_rfl u (fun i hi => (hu i hi).trans haγ)]
          exact h.2 blocks hlen (r + 1) p hps vα hvα
        · intro h
          have h1aγ : rows 1 a b := rowsN_mono hR le_rfl hk1 hkn h
          obtain ⟨m₀, hm₀, hPW1, hPW2⟩ := exists_pseudoWallN hR hn1 ha (α := α)
          rw [hR.2 k hk1 hkn] at h ⊢
          refine ⟨(add_le_add_iff_left α).2 haγ.le, fun blocks hlen r p hp v hv => ?_⟩
          obtain ⟨ℱ, hℱs, hℱsem⟩ :=
            exists_finite_lift_basisN hR hn hN2 hS ha h1aγ hm₀ hPW1 hPW2 blocks r p hp
          let Mask : Fin r → Bool := fun i => decide (v i.val ≤ α + m₀)
          let low : Fin r → O := fun i => if v i.val ≤ α + m₀ then v i.val else 0
          let off : ℕ → O := fun i =>
            if i < r then (if v i ≤ α + m₀ then m₀ else v i - α) else m₀
          have hlow : ∀ i, Mask i = true → low i ≤ α + m₀ := fun i hi => by
            have hle : v i.val ≤ α + m₀ := by simpa [Mask] using hi
            simp [low, hle]
          obtain ⟨⟨χ, bs'⟩, hmem, hsem⟩ := hℱsem Mask low hlow
          obtain ⟨hlen', hsc'⟩ := hℱs (χ, bs') hmem
          have hv_eq : ∀ i < r, v i = combineN α r Mask low off i := fun i hi => by
            simp only [combineN, hi, dite_true, Mask, low, off]
            by_cases hle : v i ≤ α + m₀
            · simp [hle]
            · simp only [decide_eq_false hle, Bool.false_eq_true, ite_false, if_neg hle]
              exact (Ordinal.add_sub_cancel_of_le (le_self_add.trans (le_of_not_ge hle))).symm
          have hoff_lt : ∀ i < r + 1, off i < a := fun i hi => by
            dsimp [off]; split_ifs with hir hle
            · exact hm₀
            · exact sub_lt_of_lt_add' (le_self_add.trans (le_of_not_ge hle)) (hv i hir)
            · exact hm₀
          have hoff_valid : ∀ {L : O}, a ≤ L → offValidN m₀ r Mask L off := fun haL => by
            refine ⟨by simp [off], fun i hi => ?_⟩
            have hgt : ¬ v i.val ≤ α + m₀ := by simpa [Mask] using hi
            have h1' : m₀ < off i.val := by
              simp only [off, i.isLt, ite_true, if_neg hgt]
              apply (add_lt_add_iff_left α).1
              rw [Ordinal.add_sub_cancel_of_le (le_self_add.trans (le_of_not_ge hgt))]
              exact lt_of_not_ge hgt
            exact ⟨h1', (hoff_lt i.val (by omega)).trans_le haL⟩
          rw [sigma_congr_eq blocks r p hp hv_eq,
            sigma_congr_eq blocks r p hp hv_eq,
            hsem le_rfl haγ.le off (hoff_valid le_rfl),
            hsem haγ.le le_rfl off (hoff_valid haγ.le)]
          exact h.2 bs' (hlen'.symm ▸ hlen) (r + 1) χ hsc' off hoff_lt
      · exact iff_of_true (rowsN_refl hR hkn _) (rowsN_refl hR hkn _)

/-- Every `≤₁`-minimal ordinal `κ` satisfies `[0, κ] ≰₂ [κ + 1, ∞)` globally in pure `R_n` (`n ≥ 2`). -/
theorem noRow2Across_of_min1N (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {κ : O} (hκ : Min1 (rows 1) κ) (γ : O) : NoRow2Across rows κ γ := by
  have hn1 : 1 ≤ n := by omega
  have hL := rowsN_laws1 hR hn1
  intro u hu y hκy _ h2
  have h1 : rows 1 u κ := hL.between (rowsN_mono hR le_rfl (by decide) hn h2) hu hκy.le
  rcases hu.lt_or_eq with hlt | rfl
  · exact hκ u hlt h1
  · exact not_rowTwo_of_min1 hR hn1 hn hκ hκy h2

/-- **Global `Min1` Shift Isomorphism for Pure `R_n` (`n ≥ 2`):**
For every `κ ∈ Min1 (rows 1)`, `ξ ↦ κ + ξ` is a global `{≤, rows 1, ..., rows n}`-isomorphism
from `[1, ∞)` onto `[κ + 1, ∞)`. -/
theorem min1_shiftN_iff (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {κ : O} (hκ : Min1 (rows 1) κ) {a b : O} (ha : 0 < a) (hab : a ≤ b)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    rows k (κ + a) (κ + b) ↔ rows k a b :=
  mainStructuralLemmaN hR hn b (noRow2Across_of_min1N hR hn hκ b) a b ha hab le_rfl k hk1 hkn

/-- **Global Hard-Wall Shift Isomorphism for Pure `R_n` (`n ≥ 2`):**
For every hard wall `H` (`Wall (rows 1) H`), `ξ ↦ H + ξ` is a global
`{≤, rows 1, ..., rows n}`-isomorphism from `[0, ∞)` onto `[H, ∞)`. -/
theorem hardWall_shiftN (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {H : O} (hW : Wall (rows 1) H) {a b : O} (hab : a ≤ b)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    rows k (H + a) (H + b) ↔ rows k a b := by
  rcases eq_zero_or_pos a with rfl | ha
  · rw [add_zero]
    rcases eq_zero_or_pos b with rfl | hb
    · rw [add_zero]
      exact iff_of_true (rowsN_refl hR hkn H) (rowsN_refl hR hkn 0)
    · exact iff_of_false
        (wall_not_rowsN hW hR hk1 hkn le_rfl (lt_add_pos H hb))
        (wall_not_rowsN (hardWallN_zero hR (by omega)) hR hk1 hkn le_rfl hb)
  · have hN2 : NoRow2Across rows H b := fun u hu y hy _ h2 =>
      wall_not_rowsN hW hR (by decide) hn hu hy h2
    exact mainStructuralLemmaN hR hn b hN2 a b ha hab le_rfl k hk1 hkn

end MainStructuralLemmaN

/-! ### 3. Global Hard-Wall Laws & Carlson §§5, 7 Recurrence on `W_B = {H < B | Wall (rows 1) H}` -/

section GlobalWallLawsAndRecurrence

variable {n : ℕ} {rows : Rows}

/-- Hard walls are closed under ordinal addition in any pure `R_n` (`n ≥ 2`). -/
theorem wall_add (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {H₁ H₂ : O} (hW₁ : Wall (rows 1) H₁) (hW₂ : Wall (rows 1) H₂) :
    Wall (rows 1) (H₁ + H₂) := by
  intro u hu y hy h1
  rcases le_or_gt u H₁ with hu1 | h1u
  · exact hW₁ u hu1 y (le_self_add.trans_lt hy) h1
  · have hu_eq : H₁ + (u - H₁) = u := Ordinal.add_sub_cancel_of_le h1u.le
    have hy_eq : H₁ + (y - H₁) = y := Ordinal.add_sub_cancel_of_le (h1u.le.trans (hu.trans hy.le))
    have hu'_le : u - H₁ ≤ H₂ := (add_le_add_iff_left H₁).1 (by rwa [hu_eq])
    have hH₂_lt : H₂ < y - H₁ := (add_lt_add_iff_left H₁).1 (by rwa [hy_eq])
    have h1' : rows 1 (u - H₁) (y - H₁) := by
      rw [← hardWall_shiftN hR hn hW₁ (hu'_le.trans hH₂_lt.le) le_rfl (by omega), hu_eq, hy_eq]
      exact h1
    exact hW₂ (u - H₁) hu'_le (y - H₁) hH₂_lt h1'

/-- Subtracting a smaller hard wall from a larger hard wall yields a hard wall (`n ≥ 2`). -/
theorem wall_sub_of_wall (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {H₁ H₂ : O} (hW₁ : Wall (rows 1) H₁) (hW₂ : Wall (rows 1) H₂) (hle : H₁ ≤ H₂) :
    Wall (rows 1) (H₂ - H₁) := by
  intro u hu y hy h1
  have h1' : rows 1 (H₁ + u) (H₁ + y) :=
    (hardWall_shiftN hR hn hW₁ (hu.trans hy.le) le_rfl (by omega)).2 h1
  have hu' : H₁ + u ≤ H₂ := by
    rw [← Ordinal.add_sub_cancel_of_le hle]; exact (add_le_add_iff_left H₁).2 hu
  have hy' : H₂ < H₁ + y := by
    rw [← Ordinal.add_sub_cancel_of_le hle]; exact (add_lt_add_iff_left H₁).2 hy
  exact hW₂ (H₁ + u) hu' (H₁ + y) hy' h1'

/-- Every limit of hard walls satisfies `rows 1 L (L + 1)` in any pure `R_n` (`n ≥ 1`). -/
theorem rows1_succ_of_limitOfWallsN (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {L : O} (hlim : LimitOfWalls (rows 1) L) :
    rows 1 L (L + 1) := by
  rw [hR.2 1 one_pos hn]
  refine ⟨le_self_add, fun blocks hlen r p hs v hv => ?_⟩
  rcases blocks with _ | ⟨m, bs⟩
  · exact Iff.rfl
  · have hbs : bs = [] := by cases bs with | nil => rfl | cons _ _ => simp at hlen
    subst hbs
    constructor
    · rw [sigma_cons, sigma_cons]
      rintro ⟨x, hx, hev⟩
      exact ⟨x, fun t => (hx t).trans_le le_self_add, hev⟩
    · rw [sigma_cons, sigma_cons]
      rintro ⟨x, hx, hev⟩
      -- Bound all `v i` (`i < r`) and all `x t < L` strictly below `L`.
      have hfin_v : ∃ Bv < L, ∀ i < r, v i ≤ Bv := by
        clear hev hx hs
        induction r with
        | zero => exact ⟨0, hlim.1, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
        | succ k ih =>
          obtain ⟨B, hB, hleB⟩ := ih (fun i hi => hv i (Nat.lt_succ_of_lt hi))
          refine ⟨max B (v k), max_lt hB (hv k (Nat.lt_succ_self k)), fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
          · exact (hleB i hlt).trans (le_max_left _ _)
          · exact le_max_right _ _
      have hfin_x : ∃ Bx < L, ∀ t : Fin m, x t < L → x t ≤ Bx := by
        let f : Fin m → O := fun t => if x t < L then x t else 0
        refine ⟨Finset.univ.sup f, ?_, fun t ht => ?_⟩
        · rw [Finset.sup_lt_iff hlim.1]
          intro t _
          dsimp [f]; split_ifs with h
          · exact h
          · exact hlim.1
        · have hle' : f t ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ t)
          simpa [f, ht] using hle'
      obtain ⟨Bv, hBv, hBv_le⟩ := hfin_v
      obtain ⟨Bx, hBx, hBx_le⟩ := hfin_x
      obtain ⟨H, hBH, hHL, hWH⟩ := hlim.2 (max Bv Bx) (max_lt hBv hBx)
      obtain ⟨H', hHH', hH'L, _⟩ := hlim.2 H hHL
      have hH1_lt : H + 1 < L := (Order.add_one_le_of_lt hHH').trans_lt hH'L
      let x' : Fin m → O := fun t => if x t < L then x t else H + 1
      have hx'_lt : ∀ t : Fin m, x' t < L := fun t => by
        dsimp [x']; split_ifs with ht
        · exact ht
        · exact hH1_lt
      refine ⟨x', hx'_lt, ?_⟩
      have hslot : ∀ i < m + r,
          (push m x v i ≤ H ∧ push m x' v i = push m x v i) ∨
          (push m x v i = L ∧ push m x' v i = H + 1) := by
        intro i hi
        by_cases him : i < m
        · rw [push_lt x v him, push_lt x' v him]
          by_cases hlt : x ⟨i, him⟩ < L
          · exact Or.inl ⟨(hBx_le ⟨i, him⟩ hlt).trans ((le_max_right Bv Bx).trans hBH.le),
              by simp [x', hlt]⟩
          · have heq : x ⟨i, him⟩ = L :=
              le_antisymm (Order.lt_add_one_iff.1 (hx ⟨i, him⟩)) (not_lt.1 hlt)
            exact Or.inr ⟨heq, by simp [x', hlt]⟩
        · have hge : m ≤ i := by omega
          rw [push_ge x v hge, push_ge x' v hge]
          exact Or.inl ⟨(hBv_le (i - m) (by omega)).trans ((le_max_left Bv Bx).trans hBH.le), rfl⟩
      have hST : SameTypeN n rows (m + r) (push m x v) (push m x' v) := by
        intro i hi j hj
        rcases hslot i hi with ⟨hiH, hiEq⟩ | ⟨hiL, hiH1⟩ <;>
          rcases hslot j hj with ⟨hjH, hjEq⟩ | ⟨hjL, hjH1⟩
        · rw [hiEq, hjEq]; exact ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩
        · rw [hiEq, hjL, hjH1]
          refine ⟨iff_of_true (hiH.trans hHL.le) (hiH.trans (lt_add_one H).le), fun k hk1 hkn => ?_⟩
          exact iff_of_false (wall_not_rowsN hWH hR hk1 hkn hiH hHL)
            (wall_not_rowsN hWH hR hk1 hkn hiH (lt_add_one H))
        · rw [hiL, hiH1, hjEq]
          have h1 : push m x v j < L := hjH.trans_lt hHL
          have h2 : push m x v j < H + 1 := hjH.trans_lt (lt_add_one H)
          refine ⟨iff_of_false (not_le.2 h1) (not_le.2 h2), fun k _ hkn => ?_⟩
          exact iff_of_false (fun h => not_le.2 h1 (rowsN_le hR hkn h))
            (fun h => not_le.2 h2 (rowsN_le hR hkn h))
        · rw [hiL, hiH1, hjL, hjH1]
          exact ⟨iff_of_true le_rfl le_rfl,
            fun k _ hkn => iff_of_true (rowsN_refl hR hkn L) (rowsN_refl hR hkn (H + 1))⟩
      exact mt (evalN_congr hR p (m + r) _ _ (by simpa using hs) hST).2 hev

/-- No limit of hard walls is itself a hard wall in any pure `R_n` (`n ≥ 1`). -/
theorem not_wall_of_limitOfWallsN (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {L : O} (hlim : LimitOfWalls (rows 1) L) : ¬ Wall (rows 1) L :=
  fun hW => hW L le_rfl (L + 1) (lt_add_one L) (rows1_succ_of_limitOfWallsN hR hn hlim)

/-- **Global Carlson (2016) Lemma 7.1 for Pure `R_n` (`n ≥ 2`):**
If `IsLh (rows 1) α H` and `[0, α] ≰₂ [α + 1, H]`, then `H - α` is a hard wall (`Wall (rows 1) (H - α)`).
No `coreBound` or `BoundedReach` hypothesis is required. -/
theorem wall_sub_of_isLh_noRow2AcrossN (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {α H : O} (hH : IsLh (rows 1) α H) (hN2 : NoRow2Across rows α (H - α + 1)) :
    Wall (rows 1) (H - α) := by
  have hn1 : 1 ≤ n := by omega
  have hL := rowsN_laws1 hR hn1
  set δ := H - α with hδ_def
  have hαδ : α + δ = H := Ordinal.add_sub_cancel_of_le (hL.le hH.1)
  intro u hu y hy h1
  have hu_pos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
    rw [hu0] at h1
    exact hardWallN_zero hR hn1 0 le_rfl y (hu0 ▸ hu.trans_lt hy) h1
  have h1' : rows 1 u (δ + 1) :=
    hL.between h1 (hu.trans le_self_add) (Order.add_one_le_of_lt hy)
  have h1_shift : rows 1 (α + u) (α + (δ + 1)) :=
    (mainStructuralLemmaN hR hn (δ + 1) hN2 u (δ + 1) hu_pos (hu.trans le_self_add) le_rfl 1 le_rfl hn1).2 h1'
  have h1_αu : rows 1 α (α + u) :=
    hL.between hH.1 le_self_add (by rw [← hαδ]; exact (add_le_add_iff_left α).2 hu)
  have h1_H1 : rows 1 α (H + 1) := by
    rw [← add_assoc, hαδ] at h1_shift
    exact hL.trans h1_αu h1_shift
  exact (lt_add_one H).not_ge (hH.2 h1_H1)

/-- For every `≤₁`-minimal `κ` with `IsLh (rows 1) κ H` in pure `R_n` (`n ≥ 2`),
`H - κ` is a hard wall, and `ξ ↦ κ + ξ` is a full `{≤, rows 1, ..., rows n}`-isomorphism
`[1, H - κ] ≅ [κ + 1, H]`. -/
theorem wall_sub_of_min1_isLhN (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {κ H : O} (hκ : Min1 (rows 1) κ) (hH : IsLh (rows 1) κ H) :
    Wall (rows 1) (H - κ) ∧
    ∀ a b, 0 < a → a ≤ b → b ≤ H - κ →
      ∀ k, 1 ≤ k → k ≤ n → (rows k (κ + a) (κ + b) ↔ rows k a b) :=
  ⟨wall_sub_of_isLh_noRow2AcrossN hR hn hH (noRow2Across_of_min1N hR hn hκ _),
    fun _ _ ha hab _ _ hk1 hkn => min1_shiftN_iff hR hn hκ ha hab hk1 hkn⟩

/-- **Wall-shift preservation of `Min1` and `IsLh` (`n ≥ 2`):**
If `Wall (rows 1) H₁`, `Min1 (rows 1) κ`, `0 < κ`, and `IsLh (rows 1) κ H₂`, then
`H₁ + κ` is `≤₁`-minimal with `IsLh (rows 1) (H₁ + κ) (H₁ + H₂)`. -/
theorem wall_min1_isLh_add (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {H₁ κ H₂ : O} (hW₁ : Wall (rows 1) H₁) (hκ : Min1 (rows 1) κ) (hκ0 : 0 < κ)
    (hH₂ : IsLh (rows 1) κ H₂) :
    Min1 (rows 1) (H₁ + κ) ∧ IsLh (rows 1) (H₁ + κ) (H₁ + H₂) := by
  have hn1 : 1 ≤ n := by omega
  have hL := rowsN_laws1 hR hn1
  have hmin : Min1 (rows 1) (H₁ + κ) := by
    intro u hu h1
    rcases le_or_gt u H₁ with hu1 | h1u
    · exact hW₁ u hu1 (H₁ + κ) (lt_add_pos H₁ hκ0) h1
    · have hu_eq : H₁ + (u - H₁) = u := Ordinal.add_sub_cancel_of_le h1u.le
      have hu'_lt : u - H₁ < κ := (add_lt_add_iff_left H₁).1 (by rwa [hu_eq])
      have h1' : rows 1 (u - H₁) κ := by
        rw [← hardWall_shiftN hR hn hW₁ hu'_lt.le le_rfl hn1, hu_eq]; exact h1
      exact hκ (u - H₁) hu'_lt h1'
  refine ⟨hmin, ?_, ?_⟩
  · exact (hardWall_shiftN hR hn hW₁ (hL.le hH₂.1) le_rfl hn1).2 hH₂.1
  · intro y hy
    have hge : H₁ ≤ y := le_self_add.trans (hL.le hy)
    have hy_eq : H₁ + (y - H₁) = y := Ordinal.add_sub_cancel_of_le hge
    have hκ_le : κ ≤ y - H₁ := (add_le_add_iff_left H₁).1 (by rw [hy_eq]; exact hL.le hy)
    have h1' : rows 1 κ (y - H₁) := by
      rw [← hardWall_shiftN hR hn hW₁ hκ_le le_rfl hn1, hy_eq]; exact hy
    rw [← hy_eq]
    exact (add_le_add_iff_left H₁).2 (hH₂.2 h1')

/-! #### General `W_B` Enumeration (`thetaB`, `lhB`, `kappaB`) for Additively Indecomposable `B` -/

/-- The set of hard walls strictly below `B`. -/
def WallsBelow (rows : Rows) (B : O) : Set O :=
  {H | H < B ∧ Wall (rows 1) H}

private instance instSmallWallsBelow (rows : Rows) (B : O) : Small.{0} (WallsBelow rows B) :=
  small_of_injective (f := fun x : WallsBelow rows B => (⟨x.1, x.2.1⟩ : Set.Iio B))
    (fun _ _ h => Subtype.ext (congrArg (Subtype.val : Set.Iio B → O) h))

private noncomputable def wallsBelowRel (rows : Rows) (B : O) :
    Shrink.{0} (WallsBelow rows B) → Shrink.{0} (WallsBelow rows B) → Prop :=
  fun x y => ((equivShrink (WallsBelow rows B)).symm x).1 <
    ((equivShrink (WallsBelow rows B)).symm y).1

private instance instIsWellOrderWallsBelow (rows : Rows) (B : O) :
    IsWellOrder (Shrink.{0} (WallsBelow rows B)) (wallsBelowRel rows B) :=
  RelEmbedding.isWellOrder
    (⟨⟨fun x => ((equivShrink (WallsBelow rows B)).symm x).1,
      fun _ _ h => (equivShrink _).symm.injective (Subtype.ext h)⟩, Iff.rfl⟩ :
      RelEmbedding (wallsBelowRel rows B) ((· < ·) : O → O → Prop))

/-- The order type of `WallsBelow rows B`. -/
noncomputable def thetaB (rows : Rows) (B : O) : O :=
  Ordinal.type (wallsBelowRel rows B)

/-- The canonical order-isomorphism `WallsBelow rows B ≃o Set.Iio (thetaB rows B)`. -/
noncomputable def wallsBelowIso (rows : Rows) (B : O) :
    WallsBelow rows B ≃o Set.Iio (thetaB rows B) :=
  let r := wallsBelowRel rows B
  let e : WallsBelow rows B ≃ Set.Iio (thetaB rows B) :=
    { toFun := fun a => ⟨Ordinal.typein r (equivShrink _ a), Ordinal.typein_lt_type r _⟩
      invFun := fun o => (equivShrink _).symm (Ordinal.enum r ⟨o.1, o.2⟩)
      left_inv := fun a => by simp [Ordinal.enum_typein]
      right_inv := fun o => Subtype.ext (by
        simp only [Equiv.apply_symm_apply]
        exact Ordinal.typein_enum r o.2) }
  OrderIso.ofRelIsoLT ⟨e, fun {a b} => by
    change Ordinal.typein r (equivShrink _ a) < Ordinal.typein r (equivShrink _ b) ↔ a.1 < b.1
    rw [Ordinal.typein_lt_typein r]
    change ((equivShrink _).symm (equivShrink _ a)).1 <
      ((equivShrink _).symm (equivShrink _ b)).1 ↔ a.1 < b.1
    simp⟩

/-- The `α`-th hard wall below `B` (for `α < thetaB rows B`). -/
noncomputable def lhB (rows : Rows) (B α : O) : O :=
  if h : α < thetaB rows B then ((wallsBelowIso rows B).symm ⟨α, h⟩).1 else 0

/-- The `α`-th `≤₁`-minimal ordinal below `B` (root of `lhB rows B α`). -/
noncomputable def kappaB (rows : Rows) (B α : O) : O :=
  root (rows 1) (lhB rows B α)

/-- The `α`-th `≤₁`-component `[kappaB α, lhB α]` below `B`. -/
def CompB (rows : Rows) (B α : O) : Set O :=
  Set.Icc (kappaB rows B α) (lhB rows B α)

theorem lhB_mem {B α : O} (hα : α < thetaB rows B) :
    lhB rows B α ∈ WallsBelow rows B := by
  simp only [lhB, hα, dite_true]
  exact ((wallsBelowIso rows B).symm ⟨α, hα⟩).2

theorem lhB_lt_B {B α : O} (hα : α < thetaB rows B) : lhB rows B α < B :=
  (lhB_mem hα).1

theorem lhB_wall {B α : O} (hα : α < thetaB rows B) : Wall (rows 1) (lhB rows B α) :=
  (lhB_mem hα).2

theorem lhB_strictMono {B α β : O} (hαβ : α < β) (hβ : β < thetaB rows B) :
    lhB rows B α < lhB rows B β := by
  have hα : α < thetaB rows B := hαβ.trans hβ
  simp only [lhB, hα, hβ, dite_true]
  exact (wallsBelowIso rows B).symm.strictMono (Subtype.mk_lt_mk.2 hαβ)

theorem lhB_injective_of_lt {B α β : O} (hα : α < thetaB rows B) (hβ : β < thetaB rows B)
    (heq : lhB rows B α = lhB rows B β) : α = β := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (lhB_strictMono hlt hβ).ne heq
  · exact (lhB_strictMono hgt hα).ne heq.symm

theorem exists_index_of_mem_wallsBelow {B H : O} (hH : H ∈ WallsBelow rows B) :
    ∃ α < thetaB rows B, lhB rows B α = H := by
  let idx := wallsBelowIso rows B ⟨H, hH⟩
  have hlt : idx.1 < thetaB rows B := idx.2
  refine ⟨idx.1, hlt, ?_⟩
  simp only [lhB, hlt, dite_true]
  exact congr_arg Subtype.val ((wallsBelowIso rows B).symm_apply_apply ⟨H, hH⟩)

theorem zero_lt_thetaB (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {B : O} (hB : 0 < B) :
    0 < thetaB rows B := by
  obtain ⟨α, hα, _⟩ := exists_index_of_mem_wallsBelow (rows := rows) (B := B)
    ⟨hB, hardWallN_zero hR hn⟩
  exact (bot_le : (0 : O) ≤ α).trans_lt hα

theorem lhB_zero (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {B : O} (hB : 0 < B) :
    lhB rows B 0 = 0 := by
  have h0 : (0 : O) < thetaB rows B := zero_lt_thetaB hR hn hB
  obtain ⟨α, hα, hα0⟩ := exists_index_of_mem_wallsBelow (rows := rows) (B := B)
    ⟨hB, hardWallN_zero hR hn⟩
  rcases eq_zero_or_pos α with rfl | hαpos
  · exact hα0
  · exact absurd (lhB_strictMono hαpos hα) (by rw [hα0]; exact not_lt_of_ge bot_le)

theorem kappaB_spec (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {B α : O}
    (hα : α < thetaB rows B) :
    Min1 (rows 1) (kappaB rows B α) ∧ IsLh (rows 1) (kappaB rows B α) (lhB rows B α) :=
  ⟨root_min (rowsN_laws1 hR hn) _, (lhB_wall hα).isLh_root (rowsN_laws1 hR hn)⟩

theorem kappaB_zero (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {B : O} (hB : 0 < B) :
    kappaB rows B 0 = 0 :=
  nonpos_iff_eq_zero.1 ((root_le (rowsN_laws1 hR hn) _).trans_eq (lhB_zero hR hn hB))

theorem kappaB_le_lhB (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {B α : O} :
    kappaB rows B α ≤ lhB rows B α :=
  root_le (rowsN_laws1 hR hn) _

theorem kappaB_strictMono (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {B α β : O}
    (hαβ : α < β) (hβ : β < thetaB rows B) :
    kappaB rows B α < kappaB rows B β :=
  (lh_lt_iff (rowsN_laws1 hR hn) (kappaB_spec hR hn (hαβ.trans hβ)).1 (kappaB_spec hR hn hβ).1
    (kappaB_spec hR hn (hαβ.trans hβ)).2 (kappaB_spec hR hn hβ).2).1 (lhB_strictMono hαβ hβ)

theorem lhB_lt_kappaB_of_lt (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n) {B α β : O}
    (hαβ : α < β) (hβ : β < thetaB rows B) :
    lhB rows B α < kappaB rows B β := by
  have hL := rowsN_laws1 hR hn
  by_contra hle
  have hκ_le : kappaB rows B β ≤ lhB rows B α := not_lt.1 hle
  have hlt : lhB rows B α < lhB rows B β := lhB_strictMono hαβ hβ
  exact lhB_wall (hαβ.trans hβ) _ hκ_le _ hlt (kappaB_spec hR hn hβ).2.1

/-- For `AddIndecomp B` in pure `R_n` (`n ≥ 2`), `thetaB rows B` is additively indecomposable,
and `lhB (α + β) = lhB α + lhB β`. -/
theorem thetaB_add_indecomp_and_lhB_add (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {B : O} (hB : AddIndecomp B) :
    AddIndecomp (thetaB rows B) ∧
    ∀ {α β : O}, α < thetaB rows B → β < thetaB rows B →
      lhB rows B (α + β) = lhB rows B α + lhB rows B β := by
  have h0 : 0 < thetaB rows B := zero_lt_thetaB hR (by omega) hB.1
  -- Show by transfinite induction on `β < thetaB rows B` that `α + β < thetaB rows B` and
  -- `lhB (α + β) = lhB α + lhB β`.
  have hmain : ∀ β : O, β < thetaB rows B → ∀ α < thetaB rows B,
      α + β < thetaB rows B ∧ lhB rows B (α + β) = lhB rows B α + lhB rows B β := by
    intro β
    induction β using WellFoundedLT.induction with
    | ind β ih =>
      intro hβ α hα
      have hmem : lhB rows B α + lhB rows B β ∈ WallsBelow rows B :=
        ⟨addIndecomp_add_lt hB (lhB_lt_B hα) (lhB_lt_B hβ),
          wall_add hR hn (lhB_wall hα) (lhB_wall hβ)⟩
      obtain ⟨γ, hγ, hγeq⟩ := exists_index_of_mem_wallsBelow hmem
      have hγ_eq : γ = α + β := by
        refine le_antisymm ?_ ?_
        · -- `γ ≤ α + β`: every `ξ < γ` satisfies `ξ < α + β`.
          refine le_of_forall_lt fun ξ hξ => ?_
          have hξ_lt : lhB rows B ξ < lhB rows B α + lhB rows B β := by
            rw [← hγeq]; exact lhB_strictMono hξ hγ
          rcases lt_or_ge (lhB rows B ξ) (lhB rows B α) with hlt | hge
          · have hξα : ξ < α := by
              by_contra hnot
              rcases (not_lt.1 hnot).eq_or_lt with rfl | hαξ
              · exact hlt.ne rfl
              · exact hlt.not_ge (lhB_strictMono hαξ (hξ.trans hγ)).le
            exact hξα.trans_le le_self_add
          · set d := lhB rows B ξ - lhB rows B α
            have hd_add : lhB rows B α + d = lhB rows B ξ := Ordinal.add_sub_cancel_of_le hge
            have hd_lt : d < lhB rows B β := (add_lt_add_iff_left _).1 (by rwa [hd_add])
            have hd_mem : d ∈ WallsBelow rows B :=
              ⟨hd_lt.trans (lhB_lt_B hβ),
                wall_sub_of_wall hR hn (lhB_wall hα) (lhB_wall (hξ.trans hγ)) hge⟩
            obtain ⟨δ, hδ, hδeq⟩ := exists_index_of_mem_wallsBelow hd_mem
            have hδβ : δ < β := by
              by_contra hnot
              rcases (not_lt.1 hnot).eq_or_lt with rfl | hβδ
              · exact hd_lt.ne hδeq.symm
              · exact hd_lt.not_ge (hδeq ▸ (lhB_strictMono hβδ hδ).le)
            obtain ⟨hαδ_lt, hαδ_eq⟩ := ih δ hδβ hδ α hα
            have hξ_eq : ξ = α + δ := lhB_injective_of_lt (hξ.trans hγ) hαδ_lt (by
              rw [hαδ_eq, hδeq, hd_add])
            rw [hξ_eq]
            exact (add_lt_add_iff_left α).2 hδβ
        · -- `α + β ≤ γ`: every `ξ < α + β` satisfies `ξ < γ`.
          refine le_of_forall_lt fun ξ hξ => ?_
          rcases lt_or_ge ξ α with hlt | hge
          · have hlt' : lhB rows B ξ < lhB rows B γ := by
              rw [hγeq]
              exact (lhB_strictMono hlt hα).trans_le le_self_add
            by_contra hnot
            rcases (not_lt.1 hnot).eq_or_lt with rfl | hγξ
            · exact hlt'.ne rfl
            · exact hlt'.not_ge (lhB_strictMono hγξ (hlt.trans hα)).le
          · set δ := ξ - α
            have hαδ : α + δ = ξ := Ordinal.add_sub_cancel_of_le hge
            have hδβ : δ < β := (add_lt_add_iff_left α).1 (by rwa [hαδ])
            obtain ⟨hαδ_lt, hαδ_eq⟩ := ih δ hδβ (hδβ.trans hβ) α hα
            have hlt' : lhB rows B ξ < lhB rows B γ := by
              rw [← hαδ, hαδ_eq, hγeq]
              exact (add_lt_add_iff_left _).2 (lhB_strictMono hδβ hβ)
            by_contra hnot
            rcases (not_lt.1 hnot).eq_or_lt with rfl | hγξ
            · exact hlt'.ne rfl
            · exact hlt'.not_ge (lhB_strictMono hγξ (hαδ ▸ hαδ_lt)).le
      exact ⟨hγ_eq ▸ hγ, hγ_eq ▸ hγeq⟩
  refine ⟨⟨h0, fun α hα => ?_⟩, fun {α β} hα hβ => (hmain β hβ α hα).2⟩
  refine le_antisymm (le_of_forall_lt fun ξ hξ => ?_) le_add_self
  rcases lt_or_ge ξ α with hlt | hge
  · exact hlt.trans hα
  · set β := ξ - α
    have hαβ : α + β = ξ := Ordinal.add_sub_cancel_of_le hge
    have hβ : β < thetaB rows B := (add_lt_add_iff_left α).1 (by rwa [hαβ])
    rw [← hαβ]
    exact (hmain β hβ α hα).1

theorem lhB_add (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {B α β : O} (hB : AddIndecomp B) (hα : α < thetaB rows B) (hβ : β < thetaB rows B) :
    lhB rows B (α + β) = lhB rows B α + lhB rows B β :=
  (thetaB_add_indecomp_and_lhB_add hR hn hB).2 hα hβ

theorem kappaB_add (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {B α β : O} (hB : AddIndecomp B) (hα : α < thetaB rows B) (hβ : β < thetaB rows B)
    (hβ0 : 0 < β) :
    kappaB rows B (α + β) = lhB rows B α + kappaB rows B β := by
  have hn1 : 1 ≤ n := by omega
  have hL := rowsN_laws1 hR hn1
  have hκβ0 : 0 < kappaB rows B β := by
    rw [← kappaB_zero hR hn1 hB.1]; exact kappaB_strictMono hR hn1 hβ0 hβ
  have ⟨hmin, hish⟩ := wall_min1_isLh_add hR hn (lhB_wall hα)
    (kappaB_spec hR hn1 hβ).1 hκβ0 (kappaB_spec hR hn1 hβ).2
  have hαβ : α + β < thetaB rows B :=
    addIndecomp_add_lt (thetaB_add_indecomp_and_lhB_add hR hn hB).1 hα hβ
  rw [← lhB_add hR hn hB hα hβ] at hish
  exact root_eq_of_isLh hL hmin hish

/-- For every limit `δ < thetaB rows B`, `⨆ γ < δ, lhB γ = kappaB δ` (`n ≥ 1`). -/
theorem iSup_lhB_eq_kappaB_limit (hR : presents (· ≤ n) false rows) (hn : 1 ≤ n)
    {B δ : O} (hlim : IsSuccLimit δ) (hδ : δ < thetaB rows B) :
    (⨆ γ : Set.Iio δ, lhB rows B γ.1) = kappaB rows B δ := by
  have hL := rowsN_laws1 hR hn
  set σ := ⨆ γ : Set.Iio δ, lhB rows B γ.1 with hσ_def
  have hσ_le : σ ≤ kappaB rows B δ :=
    ciSup_le' fun γ => (lhB_lt_kappaB_of_lt hR hn γ.2 hδ).le
  have h0δ : 0 < δ := hlim.bot_lt
  have h1δ : 1 < δ := by simpa using hlim.succ_lt h0δ
  have hσ_pos : 0 < σ := by
    have hlt : lhB rows B 0 < lhB rows B 1 := lhB_strictMono zero_lt_one (h1δ.trans hδ)
    exact ((bot_le : (0 : O) ≤ lhB rows B 0).trans_lt hlt).trans_le
      (Ordinal.le_iSup (fun γ : Set.Iio δ => lhB rows B γ.1) ⟨1, h1δ⟩)
  have hlimW : LimitOfWalls (rows 1) σ := by
    refine ⟨hσ_pos, fun α hα => ?_⟩
    obtain ⟨⟨γ, hγ⟩, hαγ⟩ := Ordinal.lt_iSup_iff.1 hα
    have hγ1 : γ + 1 < δ := hlim.succ_lt hγ
    refine ⟨lhB rows B γ, hαγ, ?_, lhB_wall (hγ.trans hδ)⟩
    exact (lhB_strictMono (lt_add_one γ) (hγ1.trans hδ)).trans_le
      (Ordinal.le_iSup (fun ξ : Set.Iio δ => lhB rows B ξ.1) ⟨γ + 1, hγ1⟩)
  have hσ_min : Min1 (rows 1) σ := fun u hu h1 => by
    obtain ⟨H, huH, hHσ, hWH⟩ := hlimW.2 u hu
    exact hWH u huH.le σ hHσ h1
  have hσ_bdd : BoundedReach (rows 1) σ :=
    boundedReach_of_wall_ge (lhB_wall hδ) (hσ_le.trans (kappaB_le_lhB hR hn))
  obtain ⟨H, hH⟩ := exists_isLh hL (rowsN_closed1 hR hn) hσ_bdd
  have hHW : Wall (rows 1) H := wall_of_isLh hL hσ_min hH
  have hH_le : H ≤ lhB rows B δ :=
    not_lt.1 fun hlt => lhB_wall hδ _ (hσ_le.trans (kappaB_le_lhB hR hn)) H hlt hH.1
  have hH_mem : H ∈ WallsBelow rows B := ⟨hH_le.trans_lt (lhB_lt_B hδ), hHW⟩
  obtain ⟨η, hη, hηeq⟩ := exists_index_of_mem_wallsBelow hH_mem
  have hδ_le_η : δ ≤ η := by
    by_contra hlt
    have hηδ : η < δ := not_le.1 hlt
    have hη1 : η + 1 < δ := hlim.succ_lt hηδ
    have hH_lt_σ : H < σ := by
      rw [← hηeq]
      exact (lhB_strictMono (lt_add_one η) (hη1.trans hδ)).trans_le
        (Ordinal.le_iSup (fun ξ : Set.Iio δ => lhB rows B ξ.1) ⟨η + 1, hη1⟩)
    exact hH_lt_σ.not_ge (hL.le hH.1)
  have hη_eq_δ : η = δ := le_antisymm (by
    by_contra hgt
    exact (lhB_strictMono (not_le.1 hgt) hη).not_ge (hηeq.symm ▸ hH_le)) hδ_le_η
  rw [hη_eq_δ] at hηeq
  rw [← hηeq] at hH
  exact (root_eq_of_isLh hL hσ_min hH).symm

/-- **General `n`-Row Carlson (2016) Theorem 5.9 (First Recurrence Theorem for `≤₁`, `n ≥ 2`):**
For any `presents (· ≤ n) false rows` (`2 ≤ n`), additively indecomposable `B`, and
`α, β < thetaB rows B` with `0 < β`, `ξ ↦ lhB α + ξ` is a full `{≤, rows 1, ..., rows n}`-isomorphism
from `CompB rows B β` onto `CompB rows B (α + β)`. -/
theorem firstRecurrenceN_iso (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {B α β : O} (hB : AddIndecomp B) (hα : α < thetaB rows B) (hβ : β < thetaB rows B)
    (hβ0 : 0 < β) :
    (∀ x, x ∈ CompB rows B β ↔ lhB rows B α + x ∈ CompB rows B (α + β)) ∧
    ∀ x y, x ≤ y → ∀ k, 1 ≤ k → k ≤ n →
      (rows k (lhB rows B α + x) (lhB rows B α + y) ↔ rows k x y) := by
  refine ⟨fun x => ?_, fun x y hxy k hk1 hkn => hardWall_shiftN hR hn (lhB_wall hα) hxy hk1 hkn⟩
  simp only [CompB, Set.mem_Icc, kappaB_add hR hn hB hα hβ hβ0, lhB_add hR hn hB hα hβ,
    add_le_add_iff_left]

/-- **General `n`-Row Carlson (2016) Lemma 5.8 (Additive indecomposability of `κ_α`, `n ≥ 2`):**
For `0 < α < thetaB rows B`, `AddIndecomp (kappaB rows B α) ↔ AddIndecomp α`. -/
theorem kappaB_add_indecomp_iff (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {B α : O} (hB : AddIndecomp B) (hα0 : 0 < α) (hα : α < thetaB rows B) :
    AddIndecomp (kappaB rows B α) ↔ AddIndecomp α := by
  have hn1 : 1 ≤ n := by omega
  have hκα0 : 0 < kappaB rows B α := by
    rw [← kappaB_zero hR hn1 hB.1]; exact kappaB_strictMono hR hn1 hα0 hα
  constructor
  · intro hκ
    refine ⟨hα0, fun γ hγ => ?_⟩
    by_contra hne
    have hadd : γ + (α - γ) = α := Ordinal.add_sub_cancel_of_le hγ.le
    have hδ0 : 0 < α - γ := by
      by_contra h0
      have h0' : α - γ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
      rw [h0', add_zero] at hadd; exact hγ.ne hadd
    have hδlt : α - γ < α := by
      rcases (Ordinal.sub_le_self α γ).lt_or_eq with hlt' | heq
      · exact hlt'
      · rw [heq] at hadd; exact absurd hadd hne
    have hsum := kappaB_add hR hn hB (hγ.trans hα) (hδlt.trans hα) hδ0
    rw [hadd] at hsum
    exact (addIndecomp_add_lt hκ (lhB_lt_kappaB_of_lt hR hn1 hγ hα)
      (kappaB_strictMono hR hn1 hδlt hα)).ne hsum.symm
  · intro hA
    refine ⟨hκα0, fun γ hγ => ?_⟩
    rcases (Order.one_le_iff_pos.2 hα0).eq_or_lt with h1 | h1lt
    · -- `α = 1`: show `kappaB 1 = 1`!
      have h1ltB : (1 : O) < thetaB rows B := h1 ▸ hα
      have h1eq : lhB rows B 1 = 1 := by
        have h1W : Wall (rows 1) 1 := by
          intro u hu y hy h1r
          rcases (Order.le_one_iff.1 hu) with rfl | rfl
          · exact hardWallN_zero hR hn1 0 le_rfl y (zero_lt_one.trans hy) h1r
          · -- `rows 1 1 y` with `1 < y` contradicts `0 < 1 < y` via `∃ a < 1, ¬ (a ≤ 0)`.
            have key := ((hR.2 1 one_pos hn1 1 y).1 h1r).2 [1] le_rfl 1 (.le 0 1)
              (by simp [OriginalProblems.Patterns.Matrix.inScope]) (fun _ => 0)
              (fun _ _ => zero_lt_one)
            have hy_sig : sigma rows (· ≤ n) false y (.le 0 1) [1] (fun _ => 0) :=
              ⟨fun _ => 1, fun _ => hy, by
                simp [sigma, OriginalProblems.Patterns.Matrix.eval]⟩
            obtain ⟨a, ha, hna⟩ := key.2 hy_sig
            simp [sigma, OriginalProblems.Patterns.Matrix.eval] at hna
            exact hna (Order.lt_one_iff.1 (ha 0))
        have h1_lt_B : (1 : O) < B := by
          have h01 := lhB_strictMono zero_lt_one h1ltB
          rw [lhB_zero hR hn1 hB.1] at h01
          exact (Order.one_le_iff_pos.2 h01).trans_lt (lhB_lt_B h1ltB)
        obtain ⟨η, hη, hη1⟩ := exists_index_of_mem_wallsBelow (rows := rows) (B := B) ⟨h1_lt_B, h1W⟩
        have hη_pos : 0 < η := by
          by_contra h0
          have h0' : η = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
          rw [h0', lhB_zero hR hn1 hB.1] at hη1
          exact zero_ne_one hη1
        have hη_le : η ≤ 1 := by
          by_contra hgt
          have h1lt_lh := lhB_strictMono (not_le.1 hgt) hη
          have h0lt_lh := lhB_strictMono zero_lt_one h1ltB
          rw [lhB_zero hR hn1 hB.1] at h0lt_lh
          rw [hη1] at h1lt_lh
          exact h1lt_lh.not_ge (Order.one_le_iff_pos.2 h0lt_lh)
        have hηeq1 : η = 1 := le_antisymm hη_le (Order.one_le_iff_pos.2 hη_pos)
        rwa [hηeq1] at hη1
      have hκ1 : kappaB rows B 1 = 1 := by
        refine le_antisymm ((kappaB_le_lhB hR hn1).trans_eq h1eq) ?_
        have h01 := kappaB_strictMono hR hn1 zero_lt_one h1ltB
        rw [kappaB_zero hR hn1 hB.1] at h01
        exact Order.one_le_iff_pos.2 h01
      rw [← h1, hκ1] at hγ ⊢
      have hγ0 : γ = 0 := Order.lt_one_iff.1 hγ
      rw [hγ0, zero_add]
    · have hlim : IsSuccLimit α := by
        obtain ⟨β, rfl⟩ := addIndecomp_iff_exists_opow.1 hA
        have hβ0 : 0 < β := by
          by_contra h0
          have h0' : β = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
          rw [h0', Ordinal.opow_zero] at h1lt
          exact lt_irrefl 1 h1lt
        exact isSuccLimit_omega0_opow hβ0
      rw [← iSup_lhB_eq_kappaB_limit hR hn1 hlim hα] at hγ
      obtain ⟨⟨ξ, hξ⟩, hγξ⟩ := Ordinal.lt_iSup_iff.1 hγ
      refine le_antisymm ?_ le_add_self
      calc γ + kappaB rows B α ≤ lhB rows B ξ + kappaB rows B α := add_le_add hγξ.le le_rfl
        _ = kappaB rows B (ξ + α) := (kappaB_add hR hn hB (hξ.trans hα) hα hα0).symm
        _ = kappaB rows B α := by rw [hA.2 ξ hξ]

/-- **General `n`-Row Carlson Theorem 7.2 Step A (`n ≥ 2`):**
For `0 < δ₁ < δ₂ < thetaB rows B` with `AddIndecomp δ₂`,
`lhB δ₁ - kappaB δ₁ < lhB δ₂ - kappaB δ₂`. -/
theorem lhB_sub_kappaB_strictMono_of_addIndecomp (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {B δ₁ δ₂ : O} (hB : AddIndecomp B) (hδ₁0 : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂)
    (hδ₂ : δ₂ < thetaB rows B) (hInd : AddIndecomp δ₂) :
    lhB rows B δ₁ - kappaB rows B δ₁ < lhB rows B δ₂ - kappaB rows B δ₂ := by
  have hn1 : 1 ≤ n := by omega
  have hL := rowsN_laws1 hR hn1
  set μ₁ := lhB rows B δ₁ - kappaB rows B δ₁
  set μ₂ := lhB rows B δ₂ - kappaB rows B δ₂
  have hδ₁ : δ₁ < thetaB rows B := hδ₁₂.trans hδ₂
  have hκ₁_add : kappaB rows B δ₁ + μ₁ = lhB rows B δ₁ :=
    Ordinal.add_sub_cancel_of_le (kappaB_le_lhB hR hn1)
  have hκ₂_add : kappaB rows B δ₂ + μ₂ = lhB rows B δ₂ :=
    Ordinal.add_sub_cancel_of_le (kappaB_le_lhB hR hn1)
  by_contra hle
  have hμ₂₁ : μ₂ ≤ μ₁ := not_lt.1 hle
  have hlim₂ : IsSuccLimit δ₂ := by
    obtain ⟨β, rfl⟩ := addIndecomp_iff_exists_opow.1 hInd
    have hβ0 : 0 < β := by
      by_contra h0
      have h0' : β = 0 := nonpos_iff_eq_zero.1 (not_lt.1 h0)
      rw [h0', Ordinal.opow_zero] at hδ₁₂
      exact (Order.one_le_iff_pos.2 hδ₁0).not_gt hδ₁₂
    exact isSuccLimit_omega0_opow hβ0
  have hreach : rows 1 (kappaB rows B δ₂) (lhB rows B δ₂ + 1) := by
    rw [hR.2 1 one_pos hn1]
    refine ⟨(kappaB_le_lhB hR hn1).trans le_self_add, fun blocks hbl r p hs v hv => ?_⟩
    rcases blocks with _ | ⟨m, bs⟩
    · exact Iff.rfl
    · have hbs : bs = [] := by cases bs with | nil => rfl | cons _ _ => simp at hbl
      subst hbs
      rw [sigma_cons, sigma_cons]
      constructor
      · rintro ⟨x, hx, hev⟩
        exact ⟨x, fun t => (hx t).trans_le ((kappaB_le_lhB hR hn1).trans le_self_add), hev⟩
      · rintro ⟨x, hx, hev⟩
        have hκ₂_pos : 0 < kappaB rows B δ₂ := by
          rw [← kappaB_zero hR hn1 hB.1]
          exact kappaB_strictMono hR hn1 (hδ₁0.trans hδ₁₂) hδ₂
        have hfin_v : ∃ Bv < kappaB rows B δ₂, ∀ i < r, v i ≤ Bv := by
          clear hev hx hs
          induction r with
          | zero => exact ⟨0, hκ₂_pos, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
          | succ k ih =>
            obtain ⟨B', hB', hleB'⟩ := ih (fun i hi => hv i (Nat.lt_succ_of_lt hi))
            refine ⟨max B' (v k), max_lt hB' (hv k (Nat.lt_succ_self k)), fun i hi => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
            · exact (hleB' i hlt).trans (le_max_left _ _)
            · exact le_max_right _ _
        have hfin_x : ∃ Bx < kappaB rows B δ₂, ∀ t : Fin m, x t < kappaB rows B δ₂ → x t ≤ Bx := by
          let f : Fin m → O := fun t => if x t < kappaB rows B δ₂ then x t else 0
          refine ⟨Finset.univ.sup f, ?_, fun t ht => ?_⟩
          · rw [Finset.sup_lt_iff hκ₂_pos]
            intro t _; dsimp [f]; split_ifs with h
            · exact h
            · exact hκ₂_pos
          · have hle' : f t ≤ Finset.univ.sup f := Finset.le_sup (Finset.mem_univ t)
            simpa [f, ht] using hle'
        obtain ⟨Bv, hBv, hBv_le⟩ := hfin_v
        obtain ⟨Bx, hBx, hBx_le⟩ := hfin_x
        have hB_lt : max Bv Bx < kappaB rows B δ₂ := max_lt hBv hBx
        rw [← iSup_lhB_eq_kappaB_limit hR hn1 hlim₂ hδ₂] at hB_lt
        obtain ⟨⟨γ, hγ⟩, hBγ⟩ := Ordinal.lt_iSup_iff.1 hB_lt
        have hγ_th : γ < thetaB rows B := hγ.trans hδ₂
        have hγδ₁ : γ + δ₁ < δ₂ := addIndecomp_add_lt hInd hγ hδ₁₂
        have hγδ₁_th : γ + δ₁ < thetaB rows B := hγδ₁.trans hδ₂
        let H := lhB rows B γ
        have hHW : Wall (rows 1) H := lhB_wall hγ_th
        have hH_lt_κ : H < kappaB rows B (γ + δ₁) := by
          rw [kappaB_add hR hn hB hγ_th hδ₁ hδ₁0]
          exact lt_add_pos H (by
            rw [← kappaB_zero hR hn1 hB.1]; exact kappaB_strictMono hR hn1 hδ₁0 hδ₁)
        have hH_lt_κ₂ : H < kappaB rows B δ₂ := lhB_lt_kappaB_of_lt hR hn1 hγ hδ₂
        let x' : Fin m → O := fun t =>
          if x t < kappaB rows B δ₂ then x t
          else kappaB rows B (γ + δ₁) + (x t - kappaB rows B δ₂)
        have hx'_lt : ∀ t : Fin m, x' t < kappaB rows B δ₂ := fun t => by
          dsimp [x']; split_ifs with ht
          · exact ht
          · have hge : kappaB rows B δ₂ ≤ x t := not_lt.1 ht
            have hle_lh : x t ≤ lhB rows B δ₂ := Order.lt_add_one_iff.1 (hx t)
            have hd_le : x t - kappaB rows B δ₂ ≤ μ₂ := by
              apply (add_le_add_iff_left (kappaB rows B δ₂)).1
              rw [Ordinal.add_sub_cancel_of_le hge, hκ₂_add]; exact hle_lh
            have hle_lh1 : kappaB rows B (γ + δ₁) + (x t - kappaB rows B δ₂) ≤ lhB rows B (γ + δ₁) := by
              rw [kappaB_add hR hn hB hγ_th hδ₁ hδ₁0, lhB_add hR hn hB hγ_th hδ₁, add_assoc]
              exact (add_le_add_iff_left H).2
                (((add_le_add_iff_left (kappaB rows B δ₁)).2 (hd_le.trans hμ₂₁)).trans_eq hκ₁_add)
            exact hle_lh1.trans_lt (lhB_lt_kappaB_of_lt hR hn1 hγδ₁ hδ₂)
        refine ⟨x', hx'_lt, ?_⟩
        have hslot : ∀ i < m + r,
            (push m x v i ≤ H ∧ push m x' v i = push m x v i) ∨
            (kappaB rows B δ₂ ≤ push m x v i ∧
             push m x v i ≤ lhB rows B δ₂ ∧
             push m x' v i = kappaB rows B (γ + δ₁) + (push m x v i - kappaB rows B δ₂)) := by
          intro i hi
          by_cases him : i < m
          · rw [push_lt x v him, push_lt x' v him]
            by_cases hlt : x ⟨i, him⟩ < kappaB rows B δ₂
            · exact Or.inl ⟨(hBx_le ⟨i, him⟩ hlt).trans ((le_max_right Bv Bx).trans hBγ.le),
                by simp [x', hlt]⟩
            · exact Or.inr ⟨not_lt.1 hlt, Order.lt_add_one_iff.1 (hx ⟨i, him⟩), by simp [x', hlt]⟩
          · have hge : m ≤ i := by omega
            rw [push_ge x v hge, push_ge x' v hge]
            exact Or.inl ⟨(hBv_le (i - m) (by omega)).trans ((le_max_left Bv Bx).trans hBγ.le), rfl⟩
        have hST : SameTypeN n rows (m + r) (push m x v) (push m x' v) := by
          intro i hi j hj
          rcases hslot i hi with ⟨hiH, hiEq⟩ | ⟨hi_ge, hi_le, hiEq⟩ <;>
            rcases hslot j hj with ⟨hjH, hjEq⟩ | ⟨hj_ge, hj_le, hjEq⟩
          · rw [hiEq, hjEq]; exact ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩
          · have hlt1 : H < push m x v j := hH_lt_κ₂.trans_le hj_ge
            have hlt2 : H < push m x' v j := by rw [hjEq]; exact hH_lt_κ.trans_le le_self_add
            rw [hiEq]
            refine ⟨iff_of_true (hiH.trans hlt1.le) (hiH.trans hlt2.le), fun k hk1 hkn => ?_⟩
            exact iff_of_false (wall_not_rowsN hHW hR hk1 hkn hiH hlt1)
              (wall_not_rowsN hHW hR hk1 hkn hiH hlt2)
          · have hlt1 : push m x v j < push m x v i := hjH.trans_lt (hH_lt_κ₂.trans_le hi_ge)
            have hlt2 : push m x' v j < push m x' v i := by
              rw [hiEq, hjEq]; exact hjH.trans_lt (hH_lt_κ.trans_le le_self_add)
            refine ⟨iff_of_false (not_le.2 hlt1) (not_le.2 hlt2), fun k _ hkn => ?_⟩
            exact iff_of_false (fun h => not_le.2 hlt1 (rowsN_le hR hkn h))
              (fun h => not_le.2 hlt2 (rowsN_le hR hkn h))
          · set di := push m x v i - kappaB rows B δ₂
            set dj := push m x v j - kappaB rows B δ₂
            have hei : kappaB rows B δ₂ + di = push m x v i := Ordinal.add_sub_cancel_of_le hi_ge
            have hej : kappaB rows B δ₂ + dj = push m x v j := Ordinal.add_sub_cancel_of_le hj_ge
            have hdj_le : dj ≤ μ₂ := by
              apply (add_le_add_iff_left (kappaB rows B δ₂)).1; rw [hej, hκ₂_add]; exact hj_le
            have hle_iff : push m x v i ≤ push m x v j ↔ push m x' v i ≤ push m x' v j := by
              rw [← hei, ← hej, hiEq, hjEq, add_le_add_iff_left, add_le_add_iff_left]
            refine ⟨hle_iff, fun k hk1 hkn => ?_⟩
            rw [← hei, ← hej, hiEq, hjEq]
            by_cases hdi0 : di = 0
            · rw [hdi0, add_zero, add_zero]
              rcases eq_zero_or_pos dj with hdj0 | hdjpos
              · rw [hdj0, add_zero, add_zero]
                exact iff_of_true (rowsN_refl hR hkn _) (rowsN_refl hR hkn _)
              · rcases eq_or_lt_of_le hk1 with rfl | hk2
                · have hr1_a : rows 1 (kappaB rows B δ₂) (kappaB rows B δ₂ + dj) :=
                    hL.between (kappaB_spec hR hn1 hδ₂).2.1 le_self_add
                      (by rw [← hκ₂_add]; exact (add_le_add_iff_left _).2 hdj_le)
                  have hr1_b : rows 1 (kappaB rows B (γ + δ₁)) (kappaB rows B (γ + δ₁) + dj) := by
                    have hle_lh1 : kappaB rows B (γ + δ₁) + dj ≤ lhB rows B (γ + δ₁) := by
                      rw [kappaB_add hR hn hB hγ_th hδ₁ hδ₁0, lhB_add hR hn hB hγ_th hδ₁, add_assoc]
                      exact (add_le_add_iff_left H).2
                        (((add_le_add_iff_left (kappaB rows B δ₁)).2 (hdj_le.trans hμ₂₁)).trans_eq hκ₁_add)
                    exact hL.between (kappaB_spec hR hn1 hγδ₁_th).2.1 le_self_add hle_lh1
                  exact iff_of_true hr1_a hr1_b
                · exact iff_of_false
                    (fun h => not_rowTwo_of_min1 hR hn1 hn (kappaB_spec hR hn1 hδ₂).1
                      (lt_add_pos _ hdjpos) (rowsN_mono hR (by decide) hk2 hkn h))
                    (fun h => not_rowTwo_of_min1 hR hn1 hn (kappaB_spec hR hn1 hγδ₁_th).1
                      (lt_add_pos _ hdjpos) (rowsN_mono hR (by decide) hk2 hkn h))
            · have hdi_pos : 0 < di := pos_iff_ne_zero.2 hdi0
              by_cases hdij : di ≤ dj
              · rw [min1_shiftN_iff hR hn (kappaB_spec hR hn1 hδ₂).1 hdi_pos hdij hk1 hkn,
                  min1_shiftN_iff hR hn (kappaB_spec hR hn1 hγδ₁_th).1 hdi_pos hdij hk1 hkn]
              · exact iff_of_false
                  (fun h => hdij ((add_le_add_iff_left _).1 (rowsN_le hR hkn h)))
                  (fun h => hdij ((add_le_add_iff_left _).1 (rowsN_le hR hkn h)))
        exact mt (evalN_congr hR p (m + r) _ _ (by simpa using hs) hST).2 hev
  exact (lt_add_one (lhB rows B δ₂)).not_ge ((kappaB_spec hR hn1 hδ₂).2.2 hreach)

/-- **General `n`-Row Carlson Theorem 7.2 Lower Bound (`n ≥ 2`):**
Unconditionally in any `presents (· ≤ n) false rows` (`2 ≤ n`) and any additively indecomposable `B`,
for every `β` with `ω^β < thetaB rows B`, `kappaB (ω^β) + lhB β ≤ lhB (ω^β)`. -/
theorem kappaB_add_lhB_le_lhB_opow (hR : presents (· ≤ n) false rows) (hn : 2 ≤ n)
    {B : O} (hB : AddIndecomp B) :
    ∀ β : O, (ω : O) ^ β < thetaB rows B →
      kappaB rows B ((ω : O) ^ β) + lhB rows B β ≤ lhB rows B ((ω : O) ^ β) := by
  have hn1 : 1 ≤ n := by omega
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hpow
    have hβ_lt : β < thetaB rows B :=
      (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans_lt hpow
    have hW_sub : Wall (rows 1) (lhB rows B ((ω : O) ^ β) - kappaB rows B ((ω : O) ^ β)) :=
      (wall_sub_of_min1_isLhN hR hn (kappaB_spec hR hn1 hpow).1 (kappaB_spec hR hn1 hpow).2).1
    have hsub_lt_B : lhB rows B ((ω : O) ^ β) - kappaB rows B ((ω : O) ^ β) < B :=
      (Ordinal.sub_le_self _ _).trans_lt (lhB_lt_B hpow)
    obtain ⟨lam, hlam, hlameq⟩ :=
      exists_index_of_mem_wallsBelow (rows := rows) (B := B) ⟨hsub_lt_B, hW_sub⟩
    suffices hβ_le_lam : β ≤ lam by
      have hle : lhB rows B β ≤ lhB rows B lam := by
        rcases hβ_le_lam.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (lhB_strictMono hlt hlam).le
      rw [hlameq] at hle
      calc kappaB rows B ((ω : O) ^ β) + lhB rows B β
          ≤ kappaB rows B ((ω : O) ^ β) + (lhB rows B ((ω : O) ^ β) - kappaB rows B ((ω : O) ^ β)) :=
            (add_le_add_iff_left _).2 hle
        _ = lhB rows B ((ω : O) ^ β) := Ordinal.add_sub_cancel_of_le (kappaB_le_lhB hR hn1)
    refine le_of_forall_lt fun γ hγ => ?_
    have hpowγ_lt : (ω : O) ^ γ < (ω : O) ^ β :=
      (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hγ
    have hpowγ : (ω : O) ^ γ < thetaB rows B := hpowγ_lt.trans hpow
    have hγ_le_sub : lhB rows B γ ≤ lhB rows B ((ω : O) ^ γ) - kappaB rows B ((ω : O) ^ γ) := by
      apply (add_le_add_iff_left (kappaB rows B ((ω : O) ^ γ))).1
      rw [Ordinal.add_sub_cancel_of_le (kappaB_le_lhB hR hn1)]
      exact ih γ hγ hpowγ
    have hstrict := lhB_sub_kappaB_strictMono_of_addIndecomp hR hn hB
      (Ordinal.opow_pos γ Ordinal.omega0_pos) hpowγ_lt hpow (addIndecomp_opow_omega β)
    have hlt_lh : lhB rows B γ < lhB rows B lam := by
      rw [hlameq]; exact hγ_le_sub.trans_lt hstrict
    by_contra hnot
    rcases (not_lt.1 hnot).eq_or_lt with rfl | hlamγ
    · exact hlt_lh.ne rfl
    · exact hlt_lh.not_ge (lhB_strictMono hlamγ (hγ.trans hβ_lt)).le

end GlobalWallLawsAndRecurrence


/-! ## 4. Hard-Wall Property, Additive Closure of `canonicalRange n`, and Additive Indecomposability -/

section CanonicalRangeClosureAndIndecomposability

open Proofs.N61 LogicUnity.CrossRepo.RnCanonicalValueLimit

private theorem addIndecomp_of_add_lt {B : O} (hB0 : 0 < B)
    (hclosed : ∀ α < B, ∀ β < B, α + β < B) : AddIndecomp B := by
  refine ⟨hB0, fun γ hγ => le_antisymm ?_ le_add_self⟩
  refine le_of_forall_lt fun x hx => ?_
  by_cases h : x < γ
  · exact h.trans hγ
  · have hδ : x - γ < B := by
      rw [← add_lt_add_iff_left γ, Ordinal.add_sub_cancel_of_le (not_lt.1 h)]
      exact hx
    rw [← Ordinal.add_sub_cancel_of_le (not_lt.1 h)]
    exact hclosed γ hγ (x - γ) hδ

/-- Every canonical order-`n` pattern value (`n ≥ 1`) is a hard wall of `canon (· ≤ n) false`. -/
theorem canonicalValue_hardWall {n c : ℕ} (hn1 : 1 ≤ n) (hc : pattern n c) :
    Wall (canon (· ≤ n) false 1) (canonicalValue n c) := by
  set rows := canon (· ≤ n) false
  have hR : presents (· ≤ n) false rows := presents_canon (· ≤ n) false
  have hL : Laws (rows 1) := rowsN_laws1 hR hn1
  set v := canonicalValue n c
  intro u huv y hvy huy
  have hu1 : rows 1 u (v + 1) :=
    hL.between huy (huv.trans (lt_add_one v).le) (Order.succ_le_of_lt hvy)
  have hv_lt : v < coreBoundN n := canonicalValue_lt_coreBoundN hc
  obtain ⟨f, hcov_all, hgr⟩ := (canonicalValue_spec hc).1
  have hf_le : ∀ i : Fin (size c), f i ≤ v := fun i => hgr.2 ⟨i, rfl⟩
  have hcov : covers rows n c f := by
    refine ⟨hcov_all.1, fun k hk i j hij => ?_⟩
    exact (canon_all_agree_m_below_coreBoundN hn1 (f j) ((hf_le j).trans hv_lt.le) k hk (f i)).1
      (hcov_all.2 k hk i j hij)
  let m := size c
  have hm_pos : 0 < m := hc.1
  let t : TblN n m := tblN n rows m (RnFirstPairWitness.push m f (fun _ => 0))
  let q := diagN t
  let p : Mx := .neg q
  have hsc : p.inScope (m + 0) := by
    simpa [p, q, OriginalProblems.Patterns.Matrix.inScope] using diagN_scope hm_pos t
  have hsat_v1 : sigma rows (· ≤ n) false (v + 1) p [m] (fun _ => 0) := by
    rw [sigma_cons]
    refine ⟨f, fun i => (hf_le i).trans_lt (lt_add_one v), ?_⟩
    simp only [sigma, p, OriginalProblems.Patterns.Matrix.eval, not_not]
    exact (evN_diagN (n := n) (rows := rows) t (RnFirstPairWitness.push m f (fun _ => 0))).2 rfl
  have hsat_u : sigma rows (· ≤ n) false u p [m] (fun _ => 0) :=
    (((hR.2 1 (by decide) hn1 u (v + 1)).1 hu1).2 [m] (by simp) 0 p hsc (fun _ => 0)
      (fun _ h => by omega)).2 hsat_v1
  rw [sigma_cons] at hsat_u
  obtain ⟨g, hg_lt, hng⟩ := hsat_u
  simp only [sigma, p, OriginalProblems.Patterns.Matrix.eval, not_not] at hng
  have hteq : tblN n rows m (RnFirstPairWitness.push m g (fun _ => 0)) = t :=
    (evN_diagN (n := n) (rows := rows) t (RnFirstPairWitness.push m g (fun _ => 0))).1 hng
  have hcov_g : covers rows n c g := by
    refine ⟨fun i j hij => ?_, fun k hk i j hij => ?_⟩
    · have hi : i.val < m := i.isLt
      have hj : j.val < m := j.isLt
      have h1 := congr_arg (fun T : TblN n m => (T i j).1) hteq
      have h2 := congr_arg (fun T : TblN n m => (T j i).1) hteq
      simp only [tblN, t, RnFirstPairWitness.push, hi, hj, dite_true,
        decide_eq_decide] at h1 h2
      exact lt_of_le_not_ge (h1.2 (hcov.1.monotone hij.le))
        (fun h => (not_le.2 (hcov.1 hij)) (h2.1 h))
    · have hi : i.val < m := i.isLt
      have hj : j.val < m := j.isLt
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [hR.1]
        have h1 := congr_arg (fun T : TblN n m => (T i j).1) hteq
        simp only [tblN, t, RnFirstPairWitness.push, hi, hj, dite_true,
          decide_eq_decide] at h1
        exact h1.2 ((hR.1 (f i) (f j)).1 (hcov.2 0 hk i j hij))
      · have h1 := congr_arg (fun T : TblN n m => (T i j).2 ⟨k - 1, by omega⟩) hteq
        simp only [tblN, t, RnFirstPairWitness.push, hi, hj, dite_true,
          decide_eq_decide] at h1
        have hkeq : k - 1 + 1 = k := by omega
        rw [hkeq] at h1
        exact h1.2 (hcov.2 k hk i j hij)
  have hcov_g_all : covers (canon (fun _ => True) false) n c g := by
    refine ⟨hcov_g.1, fun k hk i j hij => ?_⟩
    have hgj_lt : g j ≤ coreBoundN n := ((hg_lt j).le.trans huv).trans hv_lt.le
    exact (canon_all_agree_m_below_coreBoundN hn1 (g j) hgj_lt k hk (g i)).2
      (hcov_g.2 k hk i j hij)
  let last : Fin m := ⟨m - 1, by omega⟩
  have hgr_g : IsGreatest (Set.range g) (g last) := by
    refine ⟨⟨last, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hcov_g.1.monotone (Nat.le_sub_one_of_lt i.isLt)
  have hv_le : v ≤ g last := (canonicalValue_spec hc).2 ⟨g, hcov_g_all, hgr_g⟩
  exact (hv_le.trans_lt (hg_lt last)).not_ge huv

/-- Two-block disjoint sum code of two order-`n` patterns of sizes `s₁, s₂` with relations
`R₁, R₂` (and no cross-block edges for `1 ≤ k ≤ n`). -/
@[irreducible] private noncomputable def blockSumCode (n s₁ s₂ : ℕ)
    (R₁ R₂ : ℕ → ℕ → ℕ → Prop) [∀ k i j, Decidable (R₁ k i j)]
    [∀ k i j, Decidable (R₂ k i j)] : ℕ :=
  encodeMatrix n (s₁ + s₂) (fun k i j =>
    if i < s₁ ∧ j < s₁ then decide (R₁ k i j)
    else if s₁ ≤ i ∧ s₁ ≤ j then decide (R₂ k (i - s₁) (j - s₁))
    else false)

private lemma blockSumCode_size (n s₁ s₂ : ℕ) (R₁ R₂ : ℕ → ℕ → ℕ → Prop)
    [∀ k i j, Decidable (R₁ k i j)] [∀ k i j, Decidable (R₂ k i j)] :
    size (blockSumCode n s₁ s₂ R₁ R₂) = s₁ + s₂ := by
  unfold blockSumCode; exact size_encodeMatrix _ _ _

private lemma blockSumCode_rel_left {n s₁ s₂ k i j : ℕ} {R₁ R₂ : ℕ → ℕ → ℕ → Prop}
    [∀ k i j, Decidable (R₁ k i j)] [∀ k i j, Decidable (R₂ k i j)]
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hi : i < s₁) (hj : j < s₁) :
    rel (blockSumCode n s₁ s₂ R₁ R₂) k i j ↔ R₁ k i j := by
  unfold blockSumCode
  rw [rel_encodeMatrix _ _ _ hk1 hkn (by omega) (by omega)]
  simp [hi, hj]

private lemma blockSumCode_rel_right {n s₁ s₂ k i j : ℕ} {R₁ R₂ : ℕ → ℕ → ℕ → Prop}
    [∀ k i j, Decidable (R₁ k i j)] [∀ k i j, Decidable (R₂ k i j)]
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hi1 : s₁ ≤ i) (hi2 : i < s₁ + s₂)
    (hj1 : s₁ ≤ j) (hj2 : j < s₁ + s₂) :
    rel (blockSumCode n s₁ s₂ R₁ R₂) k i j ↔ R₂ k (i - s₁) (j - s₁) := by
  unfold blockSumCode
  rw [rel_encodeMatrix _ _ _ hk1 hkn hi2 hj2]
  have h1 : ¬(i < s₁ ∧ j < s₁) := by omega
  simp [h1, hi1, hj1]

private lemma blockSumCode_rel_cross {n s₁ s₂ k i j : ℕ} {R₁ R₂ : ℕ → ℕ → ℕ → Prop}
    [∀ k i j, Decidable (R₁ k i j)] [∀ k i j, Decidable (R₂ k i j)]
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hi : i < s₁ + s₂) (hj : j < s₁ + s₂)
    (h1 : ¬(i < s₁ ∧ j < s₁)) (h2 : ¬(s₁ ≤ i ∧ s₁ ≤ j)) :
    ¬ rel (blockSumCode n s₁ s₂ R₁ R₂) k i j := by
  unfold blockSumCode
  rw [rel_encodeMatrix _ _ _ hk1 hkn hi hj]
  simp [h1, h2]

private lemma blockSumCode_pattern {n s₁ s₂ : ℕ} {R₁ R₂ : ℕ → ℕ → ℕ → Prop}
    [∀ k i j, Decidable (R₁ k i j)] [∀ k i j, Decidable (R₂ k i j)]
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hR₁0 : ∀ i j, R₁ 0 i j ↔ i ≤ j)
    (hR₂0 : ∀ i j, R₂ 0 i j ↔ i ≤ j)
    (hR₁_le : ∀ r ≤ n, ∀ i < s₁, ∀ j < s₁, R₁ r i j → i ≤ j)
    (hR₂_le : ∀ r ≤ n, ∀ i < s₂, ∀ j < s₂, R₂ r i j → i ≤ j)
    (hR₁_ax : ∀ r < n, ∀ x < s₁, ∀ y < s₁, ∀ z < s₁,
      R₁ (r + 1) x x ∧ (R₁ (r + 1) x y → R₁ r x y) ∧
      (R₁ (r + 1) x y → R₁ (r + 1) y z → R₁ (r + 1) x z) ∧
      (R₁ r x y → R₁ r y z → R₁ (r + 1) x z → R₁ (r + 1) x y))
    (hR₂_ax : ∀ r < n, ∀ x < s₂, ∀ y < s₂, ∀ z < s₂,
      R₂ (r + 1) x x ∧ (R₂ (r + 1) x y → R₂ r x y) ∧
      (R₂ (r + 1) x y → R₂ (r + 1) y z → R₂ (r + 1) x z) ∧
      (R₂ r x y → R₂ r y z → R₂ (r + 1) x z → R₂ (r + 1) x y)) :
    pattern n (blockSumCode n s₁ s₂ R₁ R₂) := by
  set code := blockSumCode n s₁ s₂ R₁ R₂
  have hsz : size code = s₁ + s₂ := blockSumCode_size n s₁ s₂ R₁ R₂
  refine ⟨by omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [hsz] at hx hy hz
  have h1r : 1 ≤ r + 1 := by omega
  have hrn : r + 1 ≤ n := by omega
  have hle_of_rel : ∀ k ≤ n, ∀ a < s₁ + s₂, ∀ b < s₁ + s₂, rel code k a b → a ≤ b := by
    intro k hkn a ha b hb hab
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa [rel] using hab
    · by_cases hL : a < s₁ ∧ b < s₁
      · exact hR₁_le k hkn a hL.1 b hL.2
          ((blockSumCode_rel_left hkpos hkn hL.1 hL.2).1 hab)
      · by_cases hRg : s₁ ≤ a ∧ s₁ ≤ b
        · have := hR₂_le k hkn (a - s₁) (by omega) (b - s₁) (by omega)
            ((blockSumCode_rel_right hkpos hkn hRg.1 ha hRg.2 hb).1 hab)
          omega
        · exact False.elim (blockSumCode_rel_cross hkpos hkn ha hb hL hRg hab)
  have hrefl : rel code (r + 1) x x := by
    by_cases hx1 : x < s₁
    · exact (blockSumCode_rel_left h1r hrn hx1 hx1).2 (hR₁_ax r hr x hx1 x hx1 x hx1).1
    · exact (blockSumCode_rel_right h1r hrn (by omega) hx (by omega) hx).2
        (hR₂_ax r hr (x - s₁) (by omega) (x - s₁) (by omega) (x - s₁) (by omega)).1
  have hsub : rel code (r + 1) x y → rel code r x y := by
    intro hxy
    by_cases hL : x < s₁ ∧ y < s₁
    · have h1 := (hR₁_ax r hr x hL.1 y hL.2 y hL.2).2.1
        ((blockSumCode_rel_left h1r hrn hL.1 hL.2).1 hxy)
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · simpa [rel] using (hR₁0 x y).1 h1
      · exact (blockSumCode_rel_left hrpos (by omega) hL.1 hL.2).2 h1
    · by_cases hRg : s₁ ≤ x ∧ s₁ ≤ y
      · have h2 := (hR₂_ax r hr (x - s₁) (by omega) (y - s₁) (by omega) (y - s₁) (by omega)).2.1
          ((blockSumCode_rel_right h1r hrn hRg.1 hx hRg.2 hy).1 hxy)
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · have := (hR₂0 (x - s₁) (y - s₁)).1 h2; simpa [rel] using (by omega : x ≤ y)
        · exact (blockSumCode_rel_right hrpos (by omega) hRg.1 hx hRg.2 hy).2 h2
      · exact False.elim (blockSumCode_rel_cross h1r hrn hx hy hL hRg hxy)
  have htrans : rel code (r + 1) x y → rel code (r + 1) y z → rel code (r + 1) x z := by
    intro hxy hyz
    by_cases hL1 : x < s₁ ∧ y < s₁
    · by_cases hL2 : y < s₁ ∧ z < s₁
      · exact (blockSumCode_rel_left h1r hrn hL1.1 hL2.2).2
          ((hR₁_ax r hr x hL1.1 y hL1.2 z hL2.2).2.2.1
            ((blockSumCode_rel_left h1r hrn hL1.1 hL1.2).1 hxy)
            ((blockSumCode_rel_left h1r hrn hL2.1 hL2.2).1 hyz))
      · exact False.elim (blockSumCode_rel_cross h1r hrn hy hz hL2 (by omega) hyz)
    · by_cases hRg1 : s₁ ≤ x ∧ s₁ ≤ y
      · by_cases hRg2 : s₁ ≤ y ∧ s₁ ≤ z
        · exact (blockSumCode_rel_right h1r hrn hRg1.1 hx hRg2.2 hz).2
            ((hR₂_ax r hr (x - s₁) (by omega) (y - s₁) (by omega) (z - s₁) (by omega)).2.2.1
              ((blockSumCode_rel_right h1r hrn hRg1.1 hx hRg1.2 hy).1 hxy)
              ((blockSumCode_rel_right h1r hrn hRg2.1 hy hRg2.2 hz).1 hyz))
        · exact False.elim (blockSumCode_rel_cross h1r hrn hy hz (by omega) hRg2 hyz)
      · exact False.elim (blockSumCode_rel_cross h1r hrn hx hy hL1 hRg1 hxy)
  have hbet : rel code r x y → rel code r y z → rel code (r + 1) x z → rel code (r + 1) x y := by
    intro hxy hyz hxz
    have hle1 : x ≤ y := hle_of_rel r (by omega) x hx y hy hxy
    have hle2 : y ≤ z := hle_of_rel r (by omega) y hy z hz hyz
    by_cases hL : x < s₁ ∧ z < s₁
    · have hy1 : y < s₁ := by omega
      have hxz' := (blockSumCode_rel_left h1r hrn hL.1 hL.2).1 hxz
      refine (blockSumCode_rel_left h1r hrn hL.1 hy1).2 ?_
      rcases Nat.eq_zero_or_pos r with rfl | hrpos
      · exact (hR₁_ax 0 hr x hL.1 y hy1 z hL.2).2.2.2
          ((hR₁0 x y).2 hle1) ((hR₁0 y z).2 hle2) hxz'
      · exact (hR₁_ax r hr x hL.1 y hy1 z hL.2).2.2.2
          ((blockSumCode_rel_left hrpos (by omega) hL.1 hy1).1 hxy)
          ((blockSumCode_rel_left hrpos (by omega) hy1 hL.2).1 hyz) hxz'
    · by_cases hRg : s₁ ≤ x ∧ s₁ ≤ z
      · have hy1 : s₁ ≤ y := by omega
        have hxz' := (blockSumCode_rel_right h1r hrn hRg.1 hx hRg.2 hz).1 hxz
        refine (blockSumCode_rel_right h1r hrn hRg.1 hx hy1 hy).2 ?_
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · exact (hR₂_ax 0 hr (x - s₁) (by omega) (y - s₁) (by omega) (z - s₁) (by omega)).2.2.2
            ((hR₂0 _ _).2 (by omega)) ((hR₂0 _ _).2 (by omega)) hxz'
        · exact (hR₂_ax r hr (x - s₁) (by omega) (y - s₁) (by omega) (z - s₁) (by omega)).2.2.2
            ((blockSumCode_rel_right hrpos (by omega) hRg.1 hx hy1 hy).1 hxy)
            ((blockSumCode_rel_right hrpos (by omega) hy1 hy hRg.2 hz).1 hyz) hxz'
      · exact False.elim (blockSumCode_rel_cross h1r hrn hx hz hL hRg hxz)
  exact ⟨hrefl, hsub, htrans, hbet⟩

/-- **Additive Closure of `canonicalRange n` (`n ≥ 2`):**
For every `n ≥ 2`, the set `canonicalRange n` of canonical order-`n` pattern values is closed
under ordinal addition. -/
theorem canonicalRange_add_closed {n : ℕ} (hn : 2 ≤ n) :
    ∀ {v₁ v₂ : O}, v₁ ∈ canonicalRange n → v₂ ∈ canonicalRange n →
      v₁ + v₂ ∈ canonicalRange n := by
  have hn1 : 1 ≤ n := by omega
  set rows := canon (· ≤ n) false
  have hR : presents (· ≤ n) false rows := presents_canon (· ≤ n) false
  rintro v₁ v₂ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
  rcases eq_zero_or_pos (canonicalValue n c₂) with hv₂0 | hv₂pos
  · rw [hv₂0, add_zero]; exact ⟨c₁, hc₁, rfl⟩
  have hW₁ : Wall (rows 1) (canonicalValue n c₁) := canonicalValue_hardWall hn1 hc₁
  have hv₁_lt : canonicalValue n c₁ < coreBoundN n := canonicalValue_lt_coreBoundN hc₁
  have hv₂_lt : canonicalValue n c₂ < coreBoundN n := canonicalValue_lt_coreBoundN hc₂
  obtain ⟨f₁, hcov₁_all, hgr₁⟩ := (canonicalValue_spec hc₁).1
  obtain ⟨f₂, hcov₂_all, hgr₂⟩ := (canonicalValue_spec hc₂).1
  have hf₁_le : ∀ i, f₁ i ≤ canonicalValue n c₁ := fun i => hgr₁.2 ⟨i, rfl⟩
  have hf₂_le : ∀ i, f₂ i ≤ canonicalValue n c₂ := fun i => hgr₂.2 ⟨i, rfl⟩
  have hcov₁ : covers rows n c₁ f₁ := ⟨hcov₁_all.1, fun k hk i j hij =>
    (canon_all_agree_m_below_coreBoundN hn1 (f₁ j) ((hf₁_le j).trans hv₁_lt.le) k hk (f₁ i)).1
      (hcov₁_all.2 k hk i j hij)⟩
  have hcov₂ : covers rows n c₂ f₂ := ⟨hcov₂_all.1, fun k hk i j hij =>
    (canon_all_agree_m_below_coreBoundN hn1 (f₂ j) ((hf₂_le j).trans hv₂_lt.le) k hk (f₂ i)).1
      (hcov₂_all.2 k hk i j hij)⟩
  let last₁ : Fin (size c₁) := ⟨size c₁ - 1, by have := hc₁.1; omega⟩
  let last₂ : Fin (size c₂) := ⟨size c₂ - 1, by have := hc₂.1; omega⟩
  have hf₁_last : f₁ last₁ = canonicalValue n c₁ := by
    refine le_antisymm (hf₁_le last₁) ?_
    obtain ⟨i, hi⟩ := hgr₁.1
    rw [← hi]
    exact hcov₁.1.monotone (Nat.le_sub_one_of_lt i.isLt)
  have hf₂_last : f₂ last₂ = canonicalValue n c₂ := by
    refine le_antisymm (hf₂_le last₂) ?_
    obtain ⟨i, hi⟩ := hgr₂.1
    rw [← hi]
    exact hcov₂.1.monotone (Nat.le_sub_one_of_lt i.isLt)
  rcases eq_zero_or_pos (f₂ ⟨0, hc₂.1⟩) with hf₂0 | hf₂0_pos
  · -- Case 2: `f₂ 0 = 0`, so `2 ≤ size c₂` and `0` has no outgoing positive-row edges in `c₂`.
    have hs₂_ge2 : 2 ≤ size c₂ := by
      by_contra hlt
      have h1 : size c₂ = 1 := by have := hc₂.1; omega
      have : last₂ = ⟨0, hc₂.1⟩ := Fin.ext (by simp [last₂, h1])
      rw [this, hf₂0] at hf₂_last
      exact hv₂pos.ne hf₂_last
    have hno_out : ∀ k, 1 ≤ k → k ≤ n → ∀ j : Fin (size c₂), 0 < j.val → ¬ rel c₂ k 0 j.val := by
      intro k hk1 hkn j hjpos hrel
      have hr : rows k (f₂ ⟨0, hc₂.1⟩) (f₂ j) := hcov₂.2 k hkn ⟨0, hc₂.1⟩ j hrel
      rw [hf₂0] at hr
      have hr1 : rows 1 0 (f₂ j) := rowsN_mono hR le_rfl hk1 hkn hr
      have hfj_pos : 0 < f₂ j := by
        rw [← hf₂0]; exact hcov₂.1 (Fin.mk_lt_mk.2 hjpos)
      exact hardWallN_zero hR hn1 (u := 0) (y := f₂ j) le_rfl hfj_pos hr1
    classical
    let R₁ : ℕ → ℕ → ℕ → Prop := fun k i j => rel c₁ k i j
    let R₂ : ℕ → ℕ → ℕ → Prop := fun k i j => rel c₂ k (i + 1) (j + 1)
    let code := blockSumCode n (size c₁) (size c₂ - 1) R₁ R₂
    have hsz : size code = size c₁ + (size c₂ - 1) :=
      blockSumCode_size n (size c₁) (size c₂ - 1) R₁ R₂
    have hpat : pattern n code := blockSumCode_pattern hc₁.1 (by omega)
      (fun i j => by simp [R₁, rel]) (fun i j => by simp [R₂, rel])
      (fun r hr i hi j hj h => pattern_rel_le hc₁ r hr hi hj h)
      (fun r hr i hi j hj h => by
        have := pattern_rel_le hc₂ r hr (by omega) (by omega) h; omega)
      (fun r hr x hx y hy z hz => hc₁.2 r hr x hx y hy z hz)
      (fun r hr x hx y hy z hz => hc₂.2 r hr (x + 1) (by omega) (y + 1) (by omega) (z + 1) (by omega))
    refine ⟨code, hpat, ?_⟩
    set V := canonicalValue n code
    have hV_lt : V < coreBoundN n := canonicalValue_lt_coreBoundN hpat
    obtain ⟨g, hcov_g_all, hgr_g⟩ := (canonicalValue_spec hpat).1
    have hg_le : ∀ i, g i ≤ V := fun i => hgr_g.2 ⟨i, rfl⟩
    have hcov_g : covers rows n code g := ⟨hcov_g_all.1, fun k hk i j hij =>
      (canon_all_agree_m_below_coreBoundN hn1 (g j) ((hg_le j).trans hV_lt.le) k hk (g i)).1
        (hcov_g_all.2 k hk i j hij)⟩
    -- Lower bound: `v₁ + v₂ ≤ V`.
    let g₁ : Fin (size c₁) → O := fun i => g ⟨i.val, by omega⟩
    have hcov_g₁ : covers (canon (fun _ => True) false) n c₁ g₁ := by
      refine ⟨fun i j hij => hcov_g_all.1 (Fin.mk_lt_mk.2 hij), fun k hk i j hij => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact hcov_g_all.2 0 hk ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by simpa [rel] using hij)
      · exact hcov_g_all.2 k hk ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
          ((blockSumCode_rel_left hkpos hk i.isLt j.isLt).2 hij)
    have hv₁_le_g₁ : canonicalValue n c₁ ≤ g₁ last₁ :=
      (canonicalValue_spec hc₁).2 ⟨g₁, hcov_g₁, ⟨⟨last₁, rfl⟩, by
        rintro _ ⟨i, rfl⟩; exact hcov_g₁.1.monotone (Nat.le_sub_one_of_lt i.isLt)⟩⟩
    let g₂ : Fin (size c₂) → O := fun i =>
      if h : i.val = 0 then 0 else g ⟨size c₁ + (i.val - 1), by omega⟩ - canonicalValue n c₁
    have hg₂_add : ∀ i : Fin (size c₂), 0 < i.val →
        canonicalValue n c₁ + g₂ i = g ⟨size c₁ + (i.val - 1), by omega⟩ := by
      intro i hi
      have hne : i.val ≠ 0 := by omega
      simp only [g₂, hne, dite_false]
      have hlt : g₁ last₁ < g ⟨size c₁ + (i.val - 1), by omega⟩ :=
        hcov_g.1 (Fin.mk_lt_mk.2 (show size c₁ - 1 < size c₁ + (i.val - 1) by have := hc₁.1; omega))
      exact Ordinal.add_sub_cancel_of_le (hv₁_le_g₁.trans hlt.le)
    have hg₂_strict : StrictMono g₂ := by
      intro i j hij
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · have hjpos : 0 < j.val := by omega
        have hlt : canonicalValue n c₁ < g ⟨size c₁ + (j.val - 1), by omega⟩ :=
          hv₁_le_g₁.trans_lt (hcov_g.1 (Fin.mk_lt_mk.2 (show size c₁ - 1 < size c₁ + (j.val - 1) by have := hc₁.1; omega)))
        rw [show g₂ i = 0 by simp [g₂, hi0]]
        rw [← add_lt_add_iff_left (canonicalValue n c₁), add_zero, hg₂_add j hjpos]
        exact hlt
      · have hjpos : 0 < j.val := by omega
        rw [← add_lt_add_iff_left (canonicalValue n c₁), hg₂_add i hipos, hg₂_add j hjpos]
        exact hcov_g.1 (Fin.mk_lt_mk.2 (by omega))
    have hcov_g₂ : covers rows n c₂ g₂ := by
      refine ⟨hg₂_strict, fun k hk i j hij => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [hR.1]; exact hg₂_strict.monotone (pattern_rel_le hc₂ 0 hk i.isLt j.isLt hij)
      · rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
          · have : i = j := Fin.ext (by omega)
            subst this; exact rowsN_refl hR hk _
          · exact False.elim (hno_out k hkpos hk j hjpos (by simpa [hi0] using hij))
        · have hjpos : 0 < j.val := by
            have := pattern_rel_le hc₂ k hk i.isLt j.isLt hij; omega
          have hrel_code : rel code k (size c₁ + (i.val - 1)) (size c₁ + (j.val - 1)) := by
            refine (blockSumCode_rel_right hkpos hk (by omega) (by omega) (by omega) (by omega)).2 ?_
            show rel c₂ k (size c₁ + (i.val - 1) - size c₁ + 1) (size c₁ + (j.val - 1) - size c₁ + 1)
            convert hij using 1 <;> omega
          have hrg := hcov_g.2 k hk ⟨size c₁ + (i.val - 1), by omega⟩ ⟨size c₁ + (j.val - 1), by omega⟩ hrel_code
          rw [← hg₂_add i hipos, ← hg₂_add j hjpos] at hrg
          have hle_g2 : g₂ i ≤ g₂ j := hg₂_strict.monotone (pattern_rel_le hc₂ k hk i.isLt j.isLt hij)
          exact (hardWall_shiftN hR hn hW₁ hle_g2 hkpos hk).1 hrg
    have hcov_g₂_all : covers (canon (fun _ => True) false) n c₂ g₂ := by
      refine ⟨hcov_g₂.1, fun k hk i j hij => ?_⟩
      have hgj_le : g₂ j ≤ coreBoundN n := by
        rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
        · simp [g₂, hj0]
        · have hne : j.val ≠ 0 := by omega
          simp only [g₂, hne, dite_false]
          exact ((Ordinal.sub_le_self _ _).trans (hg_le _)).trans hV_lt.le
      exact (canon_all_agree_m_below_coreBoundN hn1 (g₂ j) hgj_le k hk (g₂ i)).2
        (hcov_g₂.2 k hk i j hij)
    have hv₂_le_g₂ : canonicalValue n c₂ ≤ g₂ last₂ :=
      (canonicalValue_spec hc₂).2 ⟨g₂, hcov_g₂_all, ⟨⟨last₂, rfl⟩, by
        rintro _ ⟨i, rfl⟩; exact hcov_g₂.1.monotone (Nat.le_sub_one_of_lt i.isLt)⟩⟩
    have hsum_le_V : canonicalValue n c₁ + canonicalValue n c₂ ≤ V := by
      calc canonicalValue n c₁ + canonicalValue n c₂
          ≤ canonicalValue n c₁ + g₂ last₂ := (add_le_add_iff_left _).2 hv₂_le_g₂
        _ = g ⟨size c₁ + (last₂.val - 1), by omega⟩ := hg₂_add last₂ (by simp [last₂]; omega)
        _ ≤ V := hg_le _
    -- Upper bound: `V ≤ v₁ + v₂` (using `v₁ + v₂ ≤ V < coreBoundN n`).
    have hsum_lt_B : canonicalValue n c₁ + canonicalValue n c₂ < coreBoundN n :=
      hsum_le_V.trans_lt hV_lt
    let f : Fin (size code) → O := fun i =>
      if h : i.val < size c₁ then f₁ ⟨i.val, h⟩
      else canonicalValue n c₁ + f₂ ⟨i.val - size c₁ + 1, by omega⟩
    have hf_strict : StrictMono f := by
      intro i j hij
      by_cases hi : i.val < size c₁ <;> by_cases hj : j.val < size c₁
      · simp only [f, hi, hj, dite_true]; exact hcov₁.1 (Fin.mk_lt_mk.2 hij)
      · simp only [f, hi, hj, dite_true, dite_false]
        have hpos : 0 < f₂ ⟨j.val - size c₁ + 1, by omega⟩ := by
          rw [← hf₂0]; exact hcov₂.1 (Fin.mk_lt_mk.2 (by omega))
        exact (hf₁_le ⟨i.val, hi⟩).trans_lt (lt_add_pos _ hpos)
      · omega
      · simp only [f, hi, hj, dite_false]
        exact (add_lt_add_iff_left _).2 (hcov₂.1 (Fin.mk_lt_mk.2 (by omega)))
    have hf_le_sum : ∀ i : Fin (size code), f i ≤ canonicalValue n c₁ + canonicalValue n c₂ := by
      intro i
      by_cases hi : i.val < size c₁
      · simp only [f, hi, dite_true]; exact (hf₁_le _).trans le_self_add
      · simp only [f, hi, dite_false]; exact (add_le_add_iff_left _).2 (hf₂_le _)
    have hcov_f : covers rows n code f := by
      refine ⟨hf_strict, fun k hk i j hij => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [hR.1]; exact hf_strict.monotone (by simpa [rel] using hij)
      · by_cases hL : i.val < size c₁ ∧ j.val < size c₁
        · simp only [f, hL.1, hL.2, dite_true]
          exact hcov₁.2 k hk ⟨i.val, hL.1⟩ ⟨j.val, hL.2⟩
            ((blockSumCode_rel_left hkpos hk hL.1 hL.2).1 hij)
        · by_cases hRg : size c₁ ≤ i.val ∧ size c₁ ≤ j.val
          · have hi' : ¬ i.val < size c₁ := by omega
            have hj' : ¬ j.val < size c₁ := by omega
            simp only [f, hi', hj', dite_false]
            have hrel₂ : rel c₂ k (i.val - size c₁ + 1) (j.val - size c₁ + 1) :=
              (blockSumCode_rel_right hkpos hk hRg.1 (by omega) hRg.2 (by omega)).1 hij
            have hr₂ := hcov₂.2 k hk ⟨i.val - size c₁ + 1, by omega⟩ ⟨j.val - size c₁ + 1, by omega⟩ hrel₂
            exact (hardWall_shiftN hR hn hW₁ (rowsN_le hR hk hr₂) hkpos hk).2 hr₂
          · exact False.elim (blockSumCode_rel_cross hkpos hk (by omega) (by omega) hL hRg hij)
    have hcov_f_all : covers (canon (fun _ => True) false) n code f :=
      ⟨hcov_f.1, fun k hk i j hij =>
        (canon_all_agree_m_below_coreBoundN hn1 (f j) ((hf_le_sum j).trans hsum_lt_B.le) k hk (f i)).2
          (hcov_f.2 k hk i j hij)⟩
    let lastC : Fin (size code) := ⟨size code - 1, by omega⟩
    have hf_last : f lastC = canonicalValue n c₁ + canonicalValue n c₂ := by
      have hnot : ¬ lastC.val < size c₁ := by simp [lastC]; omega
      simp only [f, hnot, dite_false]
      have heq : (⟨lastC.val - size c₁ + 1, by omega⟩ : Fin (size c₂)) = last₂ :=
        Fin.ext (by simp [lastC, last₂]; omega)
      rw [heq, hf₂_last]
    have hV_le_sum : V ≤ canonicalValue n c₁ + canonicalValue n c₂ := by
      rw [← hf_last]
      exact (canonicalValue_spec hpat).2 ⟨f, hcov_f_all, ⟨⟨lastC, rfl⟩, by
        rintro _ ⟨i, rfl⟩; exact hf_strict.monotone (Nat.le_sub_one_of_lt i.isLt)⟩⟩
    exact le_antisymm hV_le_sum hsum_le_V
  · -- Case 1: `0 < f₂ 0`, use pure two-block disjoint sum of sizes `size c₁` and `size c₂`.
    classical
    let R₁ : ℕ → ℕ → ℕ → Prop := fun k i j => rel c₁ k i j
    let R₂ : ℕ → ℕ → ℕ → Prop := fun k i j => rel c₂ k i j
    let code := blockSumCode n (size c₁) (size c₂) R₁ R₂
    have hsz : size code = size c₁ + size c₂ := blockSumCode_size n (size c₁) (size c₂) R₁ R₂
    have hpat : pattern n code := blockSumCode_pattern hc₁.1 hc₂.1
      (fun i j => by simp [R₁, rel]) (fun i j => by simp [R₂, rel])
      (fun r hr i hi j hj h => pattern_rel_le hc₁ r hr hi hj h)
      (fun r hr i hi j hj h => pattern_rel_le hc₂ r hr hi hj h)
      (fun r hr x hx y hy z hz => hc₁.2 r hr x hx y hy z hz)
      (fun r hr x hx y hy z hz => hc₂.2 r hr x hx y hy z hz)
    refine ⟨code, hpat, ?_⟩
    set V := canonicalValue n code
    have hV_lt : V < coreBoundN n := canonicalValue_lt_coreBoundN hpat
    obtain ⟨g, hcov_g_all, hgr_g⟩ := (canonicalValue_spec hpat).1
    have hg_le : ∀ i, g i ≤ V := fun i => hgr_g.2 ⟨i, rfl⟩
    have hcov_g : covers rows n code g := ⟨hcov_g_all.1, fun k hk i j hij =>
      (canon_all_agree_m_below_coreBoundN hn1 (g j) ((hg_le j).trans hV_lt.le) k hk (g i)).1
        (hcov_g_all.2 k hk i j hij)⟩
    let g₁ : Fin (size c₁) → O := fun i => g ⟨i.val, by omega⟩
    have hcov_g₁ : covers (canon (fun _ => True) false) n c₁ g₁ := by
      refine ⟨fun i j hij => hcov_g_all.1 (Fin.mk_lt_mk.2 hij), fun k hk i j hij => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact hcov_g_all.2 0 hk ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by simpa [rel] using hij)
      · exact hcov_g_all.2 k hk ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
          ((blockSumCode_rel_left hkpos hk i.isLt j.isLt).2 hij)
    have hv₁_le_g₁ : canonicalValue n c₁ ≤ g₁ last₁ :=
      (canonicalValue_spec hc₁).2 ⟨g₁, hcov_g₁, ⟨⟨last₁, rfl⟩, by
        rintro _ ⟨i, rfl⟩; exact hcov_g₁.1.monotone (Nat.le_sub_one_of_lt i.isLt)⟩⟩
    let g₂ : Fin (size c₂) → O := fun i => g ⟨size c₁ + i.val, by omega⟩ - canonicalValue n c₁
    have hg₂_add : ∀ i : Fin (size c₂),
        canonicalValue n c₁ + g₂ i = g ⟨size c₁ + i.val, by omega⟩ := fun i =>
      Ordinal.add_sub_cancel_of_le (hv₁_le_g₁.trans
        (hcov_g.1 (Fin.mk_lt_mk.2 (show size c₁ - 1 < size c₁ + i.val by have := hc₁.1; omega))).le)
    have hg₂_strict : StrictMono g₂ := by
      intro i j hij
      rw [← add_lt_add_iff_left (canonicalValue n c₁), hg₂_add i, hg₂_add j]
      exact hcov_g.1 (Fin.mk_lt_mk.2 (by omega))
    have hcov_g₂ : covers rows n c₂ g₂ := by
      refine ⟨hg₂_strict, fun k hk i j hij => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [hR.1]; exact hg₂_strict.monotone (pattern_rel_le hc₂ 0 hk i.isLt j.isLt hij)
      · have hrel_code : rel code k (size c₁ + i.val) (size c₁ + j.val) := by
          refine (blockSumCode_rel_right hkpos hk (by omega) (by omega) (by omega) (by omega)).2 ?_
          simpa [R₂] using hij
        have hrg := hcov_g.2 k hk ⟨size c₁ + i.val, by omega⟩ ⟨size c₁ + j.val, by omega⟩ hrel_code
        rw [← hg₂_add i, ← hg₂_add j] at hrg
        exact (hardWall_shiftN hR hn hW₁
          (hg₂_strict.monotone (pattern_rel_le hc₂ k hk i.isLt j.isLt hij)) hkpos hk).1 hrg
    have hcov_g₂_all : covers (canon (fun _ => True) false) n c₂ g₂ :=
      ⟨hcov_g₂.1, fun k hk i j hij =>
        (canon_all_agree_m_below_coreBoundN hn1 (g₂ j)
          (((Ordinal.sub_le_self _ _).trans (hg_le _)).trans hV_lt.le) k hk (g₂ i)).2
          (hcov_g₂.2 k hk i j hij)⟩
    have hv₂_le_g₂ : canonicalValue n c₂ ≤ g₂ last₂ :=
      (canonicalValue_spec hc₂).2 ⟨g₂, hcov_g₂_all, ⟨⟨last₂, rfl⟩, by
        rintro _ ⟨i, rfl⟩; exact hcov_g₂.1.monotone (Nat.le_sub_one_of_lt i.isLt)⟩⟩
    have hsum_le_V : canonicalValue n c₁ + canonicalValue n c₂ ≤ V := by
      calc canonicalValue n c₁ + canonicalValue n c₂
          ≤ canonicalValue n c₁ + g₂ last₂ := (add_le_add_iff_left _).2 hv₂_le_g₂
        _ = g ⟨size c₁ + last₂.val, by omega⟩ := hg₂_add last₂
        _ ≤ V := hg_le _
    have hsum_lt_B : canonicalValue n c₁ + canonicalValue n c₂ < coreBoundN n :=
      hsum_le_V.trans_lt hV_lt
    let f : Fin (size code) → O := fun i =>
      if h : i.val < size c₁ then f₁ ⟨i.val, h⟩
      else canonicalValue n c₁ + f₂ ⟨i.val - size c₁, by omega⟩
    have hf_strict : StrictMono f := by
      intro i j hij
      by_cases hi : i.val < size c₁ <;> by_cases hj : j.val < size c₁
      · simp only [f, hi, hj, dite_true]; exact hcov₁.1 (Fin.mk_lt_mk.2 hij)
      · simp only [f, hi, hj, dite_true, dite_false]
        have hpos : 0 < f₂ ⟨j.val - size c₁, by omega⟩ :=
          hf₂0_pos.trans_le (hcov₂.1.monotone (Fin.mk_le_mk.2 (Nat.zero_le _)))
        exact (hf₁_le ⟨i.val, hi⟩).trans_lt (lt_add_pos _ hpos)
      · omega
      · simp only [f, hi, hj, dite_false]
        exact (add_lt_add_iff_left _).2 (hcov₂.1 (Fin.mk_lt_mk.2 (by omega)))
    have hf_le_sum : ∀ i : Fin (size code), f i ≤ canonicalValue n c₁ + canonicalValue n c₂ := by
      intro i
      by_cases hi : i.val < size c₁
      · simp only [f, hi, dite_true]; exact (hf₁_le _).trans le_self_add
      · simp only [f, hi, dite_false]; exact (add_le_add_iff_left _).2 (hf₂_le _)
    have hcov_f : covers rows n code f := by
      refine ⟨hf_strict, fun k hk i j hij => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [hR.1]; exact hf_strict.monotone (by simpa [rel] using hij)
      · by_cases hL : i.val < size c₁ ∧ j.val < size c₁
        · simp only [f, hL.1, hL.2, dite_true]
          exact hcov₁.2 k hk ⟨i.val, hL.1⟩ ⟨j.val, hL.2⟩
            ((blockSumCode_rel_left hkpos hk hL.1 hL.2).1 hij)
        · by_cases hRg : size c₁ ≤ i.val ∧ size c₁ ≤ j.val
          · have hi' : ¬ i.val < size c₁ := by omega
            have hj' : ¬ j.val < size c₁ := by omega
            simp only [f, hi', hj', dite_false]
            have hrel₂ : rel c₂ k (i.val - size c₁) (j.val - size c₁) :=
              (blockSumCode_rel_right hkpos hk hRg.1 (by omega) hRg.2 (by omega)).1 hij
            have hr₂ := hcov₂.2 k hk ⟨i.val - size c₁, by omega⟩ ⟨j.val - size c₁, by omega⟩ hrel₂
            exact (hardWall_shiftN hR hn hW₁ (rowsN_le hR hk hr₂) hkpos hk).2 hr₂
          · exact False.elim (blockSumCode_rel_cross hkpos hk (by omega) (by omega) hL hRg hij)
    have hcov_f_all : covers (canon (fun _ => True) false) n code f :=
      ⟨hcov_f.1, fun k hk i j hij =>
        (canon_all_agree_m_below_coreBoundN hn1 (f j) ((hf_le_sum j).trans hsum_lt_B.le) k hk (f i)).2
          (hcov_f.2 k hk i j hij)⟩
    let lastC : Fin (size code) := ⟨size code - 1, by have := hpat.1; omega⟩
    have hf_last : f lastC = canonicalValue n c₁ + canonicalValue n c₂ := by
      have hnot : ¬ lastC.val < size c₁ := by have := hc₂.1; simp [lastC]; omega
      simp only [f, hnot, dite_false]
      have heq : (⟨lastC.val - size c₁, by have := hc₂.1; simp [lastC]; omega⟩ : Fin (size c₂)) = last₂ :=
        Fin.ext (by simp [lastC, last₂]; omega)
      rw [heq, hf₂_last]
    have hV_le_sum : V ≤ canonicalValue n c₁ + canonicalValue n c₂ := by
      rw [← hf_last]
      exact (canonicalValue_spec hpat).2 ⟨f, hcov_f_all, ⟨⟨lastC, rfl⟩, by
        rintro _ ⟨i, rfl⟩; exact hf_strict.monotone (Nat.le_sub_one_of_lt i.isLt)⟩⟩
    exact le_antisymm hV_le_sum hsum_le_V

/-- Helper: `ε_ 0` is additively indecomposable. -/
private theorem addIndecomp_eps0 : AddIndecomp (ε_ 0) := by
  refine addIndecomp_of_add_lt (Ordinal.lt_epsilon_zero.2 ⟨1, by simp⟩) ?_
  intro α hα β hβ
  obtain ⟨k₁, hk₁⟩ := Ordinal.lt_epsilon_zero.1 hα
  obtain ⟨k₂, hk₂⟩ := Ordinal.lt_epsilon_zero.1 hβ
  let k := max k₁ k₂
  have hmono : ∀ a b : ℕ, a ≤ b → ((ω : O) ^ ·)^[a] 0 ≤ ((ω : O) ^ ·)^[b] 0 := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | @step m _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
  have hα' : α < (ω : O) ^ (((ω : O) ^ ·)^[k] 0) :=
    hk₁.trans_le ((hmono k₁ k (le_max_left _ _)).trans
      (Ordinal.right_le_opow _ Ordinal.one_lt_omega0))
  have hβ' : β < (ω : O) ^ (((ω : O) ^ ·)^[k] 0) :=
    hk₂.trans_le ((hmono k₂ k (le_max_right _ _)).trans
      (Ordinal.right_le_opow _ Ordinal.one_lt_omega0))
  have hsum := addIndecomp_add_lt (addIndecomp_opow_omega (((ω : O) ^ ·)^[k] 0)) hα' hβ'
  exact Ordinal.lt_epsilon_zero.2 ⟨k + 1, by simpa [Function.iterate_succ_apply'] using hsum⟩

/-- **Additive Indecomposability of `coreBoundN n` for ALL `n ≥ 1`:**
Unconditionally, `coreBoundN n` is additively indecomposable (`0 < coreBoundN n` and closed
under `+`). -/
theorem coreBoundN_add_indecomp {n : ℕ} (hn1 : 1 ≤ n) :
    AddIndecomp (coreBoundN n) := by
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · rw [coreBoundN_one_eq_eps0]; exact addIndecomp_eps0
  · refine addIndecomp_of_add_lt ?_ ?_
    · have hpat0 : pattern n (encodeMatrix n 1 (fun _ _ _ => true)) := by
        refine ⟨by rw [size_encodeMatrix]; omega, fun r hr x hx y hy z hz => ?_⟩
        rw [size_encodeMatrix] at hx hy hz
        have h1r : 1 ≤ r + 1 := by omega
        have hrn : r + 1 ≤ n := by omega
        refine ⟨(rel_encodeMatrix _ _ _ h1r hrn hx hx).2 rfl, fun _ => ?_,
          fun _ _ => (rel_encodeMatrix _ _ _ h1r hrn hx hz).2 rfl,
          fun _ _ _ => (rel_encodeMatrix _ _ _ h1r hrn hx hy).2 rfl⟩
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp [rel]; omega
        · exact (rel_encodeMatrix _ _ _ hrpos (by omega) hx hy).2 rfl
      exact (bot_le : (0 : O) ≤ _).trans_lt (canonicalValue_lt_coreBoundN hpat0)
    · intro α hα β hβ
      obtain ⟨⟨c₁, hc₁⟩, hα_lt⟩ := (Ordinal.lt_iSup_iff).1 hα
      obtain ⟨⟨c₂, hc₂⟩, hβ_lt⟩ := (Ordinal.lt_iSup_iff).1 hβ
      obtain ⟨c₃, hc₃, hc₃eq⟩ := canonicalRange_add_closed hn2 ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
      have hlt : α + β < canonicalValue n c₁ + canonicalValue n c₂ :=
        (add_lt_add_right hβ_lt α).trans_le (add_le_add_left hα_lt.le _)
      rw [← hc₃eq] at hlt
      exact hlt.trans (canonicalValue_lt_coreBoundN hc₃)

/-- **Additive Indecomposability of `canonicalAnswer n` for ALL `n ≥ 1`:**
Unconditionally, the order type `canonicalAnswer n` of `canonicalRange n` is additively
indecomposable. -/
theorem canonicalAnswer_add_indecomp {n : ℕ} (hn1 : 1 ≤ n) :
    AddIndecomp (canonicalAnswer n) := by
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · rw [canonicalAnswer_one_eq_eps0]; exact addIndecomp_eps0
  · let iso := canonicalAnswer_iso n
    have h0_mem : (0 : O) ∈ canonicalRange n := by
      let c0 := encodeMatrix n 1 (fun _ _ _ => true)
      have hpat0 : pattern n c0 := by
        refine ⟨by rw [size_encodeMatrix]; omega, fun r hr x hx y hy z hz => ?_⟩
        rw [size_encodeMatrix] at hx hy hz
        have h1r : 1 ≤ r + 1 := by omega
        have hrn : r + 1 ≤ n := by omega
        refine ⟨(rel_encodeMatrix _ _ _ h1r hrn hx hx).2 rfl, fun _ => ?_,
          fun _ _ => (rel_encodeMatrix _ _ _ h1r hrn hx hz).2 rfl,
          fun _ _ _ => (rel_encodeMatrix _ _ _ h1r hrn hx hy).2 rfl⟩
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp [rel]; omega
        · exact (rel_encodeMatrix _ _ _ hrpos (by omega) hx hy).2 rfl
      refine ⟨c0, hpat0, le_antisymm ?_ bot_le⟩
      have hcov : covers (canon (fun _ => True) false) n c0 (fun _ => 0) := by
        refine ⟨fun i j hij => by
          have hsz0 : size c0 = 1 := size_encodeMatrix _ _ _
          have hi : i.val < 1 := hsz0 ▸ i.isLt
          have hj : j.val < 1 := hsz0 ▸ j.isLt
          have hlt : i.val < j.val := hij
          omega,
          fun k hk i j _ => ?_⟩
        have hR_all := presents_canon (fun _ => True) false
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · exact (hR_all.1 0 0).2 le_rfl
        · exact (hR_all.2 k hkpos trivial 0 0).2 ⟨le_rfl, fun _ _ _ _ _ _ _ => Iff.rfl⟩
      have hgr : IsGreatest (Set.range (fun _ : Fin (size c0) => (0 : O))) 0 :=
        ⟨⟨⟨0, hpat0.1⟩, rfl⟩, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
      exact (canonicalValue_spec hpat0).2 ⟨_, hcov, hgr⟩
    refine addIndecomp_of_add_lt ((bot_le : (0 : O) ≤ _).trans_lt (Set.mem_Iio.1 (iso ⟨0, h0_mem⟩).2)) ?_
    intro α hα β hβ
    let a : canonicalRange n := iso.symm ⟨α, hα⟩
    let b : canonicalRange n := iso.symm ⟨β, hβ⟩
    let c : canonicalRange n := ⟨a.1 + b.1, canonicalRange_add_closed hn2 a.2 b.2⟩
    let γ : O := (iso c).1
    have hγ_lt : γ < canonicalAnswer n := (iso c).2
    -- Map `ξ < α + β` strictly monotonically into `Set.Iio γ`.
    let f : ∀ ξ : O, ξ < α + β → O := fun ξ hξ =>
      if h : ξ < α then ξ
      else
        have hδ : ξ - α < β := by
          rw [← add_lt_add_iff_left α, Ordinal.add_sub_cancel_of_le (not_lt.1 h)]
          exact hξ
        let d : canonicalRange n := iso.symm ⟨ξ - α, hδ.trans hβ⟩
        (iso ⟨a.1 + d.1, canonicalRange_add_closed hn2 a.2 d.2⟩).1
    have hf_lt : ∀ ξ (hξ : ξ < α + β), f ξ hξ < γ := by
      intro ξ hξ
      by_cases h : ξ < α
      · simp only [f, h, dite_true]
        have hα_le : α ≤ γ := by
          have ha_eq : (iso a).1 = α := congr_arg Subtype.val (iso.apply_symm_apply ⟨α, hα⟩)
          rw [← ha_eq]
          exact iso.monotone (show a ≤ c from Subtype.mk_le_mk.2 le_self_add)
        exact h.trans_le hα_le
      · simp only [f, h, dite_false]
        have hδ : ξ - α < β := by
          rw [← add_lt_add_iff_left α, Ordinal.add_sub_cancel_of_le (not_lt.1 h)]
          exact hξ
        let d : canonicalRange n := iso.symm ⟨ξ - α, hδ.trans hβ⟩
        have hd_lt_b : d.1 < b.1 := by
          have : d < b := iso.symm.strictMono (Subtype.mk_lt_mk.2 hδ)
          exact this
        exact iso.strictMono (Subtype.mk_lt_mk.2 ((add_lt_add_iff_left a.1).2 hd_lt_b))
    have hf_mono : ∀ {ξ₁ ξ₂} (h₁ : ξ₁ < α + β) (h₂ : ξ₂ < α + β), ξ₁ < ξ₂ → f ξ₁ h₁ < f ξ₂ h₂ := by
      intro ξ₁ ξ₂ h₁ h₂ hlt
      by_cases hα1 : ξ₁ < α <;> by_cases hα2 : ξ₂ < α
      · simp only [f, hα1, hα2, dite_true]; exact hlt
      · simp only [f, hα1, hα2, dite_true, dite_false]
        have hδ₂ : ξ₂ - α < β := by
          rw [← add_lt_add_iff_left α, Ordinal.add_sub_cancel_of_le (not_lt.1 hα2)]
          exact h₂
        let d₂ : canonicalRange n := iso.symm ⟨ξ₂ - α, hδ₂.trans hβ⟩
        have ha_eq : (iso a).1 = α := congr_arg Subtype.val (iso.apply_symm_apply ⟨α, hα⟩)
        have hα_le : α ≤ (iso ⟨a.1 + d₂.1, canonicalRange_add_closed hn2 a.2 d₂.2⟩).1 := by
          rw [← ha_eq]; exact iso.monotone (show a ≤ ⟨a.1 + d₂.1, _⟩ from Subtype.mk_le_mk.2 le_self_add)
        exact hα1.trans_le hα_le
      · exact False.elim (hα1 (hlt.trans hα2))
      · simp only [f, hα1, hα2, dite_false]
        have hδ₁ : ξ₁ - α < β := by
          rw [← add_lt_add_iff_left α, Ordinal.add_sub_cancel_of_le (not_lt.1 hα1)]
          exact h₁
        have hδ₂ : ξ₂ - α < β := by
          rw [← add_lt_add_iff_left α, Ordinal.add_sub_cancel_of_le (not_lt.1 hα2)]
          exact h₂
        have hδ_lt : ξ₁ - α < ξ₂ - α := by
          rw [← add_lt_add_iff_left α, Ordinal.add_sub_cancel_of_le (not_lt.1 hα1),
            Ordinal.add_sub_cancel_of_le (not_lt.1 hα2)]
          exact hlt
        have hd_lt : (iso.symm ⟨ξ₁ - α, hδ₁.trans hβ⟩).1 < (iso.symm ⟨ξ₂ - α, hδ₂.trans hβ⟩).1 :=
          iso.symm.strictMono (Subtype.mk_lt_mk.2 hδ_lt)
        exact iso.strictMono (Subtype.mk_lt_mk.2 ((add_lt_add_iff_left a.1).2 hd_lt))
    have hle_f : ∀ ξ : O, (hξ : ξ < α + β) → ξ ≤ f ξ hξ := by
      intro ξ
      induction ξ using WellFoundedLT.induction with
      | ind ξ ih =>
        intro hξ
        exact le_of_forall_lt fun η hη => (ih η hη (hη.trans hξ)).trans_lt (hf_mono (hη.trans hξ) hξ hη)
    have hsum_le_γ : α + β ≤ γ :=
      le_of_forall_lt fun ξ hξ => (hle_f ξ hξ).trans_lt (hf_lt ξ hξ)
    exact hsum_le_γ.trans_lt hγ_lt

end CanonicalRangeClosureAndIndecomposability


/-! ## 5. Exact Second Recurrence, Epsilon Law Bridge, and Conditional `WallBoundEqCanonical n` Package -/

section SecondRecurrenceAndEpsilonBridge

open Proofs.N61 LogicUnity.CrossRepo.RnCanonicalValueLimit

/-- Unconditionally for every `n ≥ 1`, `coreBoundN n` is `≤₁`-minimal in `canon (· ≤ n) false`. -/
theorem coreBoundN_min1 {n : ℕ} (hn1 : 1 ≤ n) :
    Min1 (canon (· ≤ n) false 1) (coreBoundN n) := by
  intro u hu hreach
  obtain ⟨⟨c, hc⟩, hu_lt⟩ := (Ordinal.lt_iSup_iff).1 hu
  exact canonicalValue_hardWall hn1 hc u hu_lt.le (coreBoundN n) (canonicalValue_lt_coreBoundN hc) hreach

/-- Unconditionally for every `n ≥ 2`, `coreBoundN n` is a limit of hard walls and hence NOT
a hard wall of `canon (· ≤ n) false` (`rows 1 (coreBoundN n) (coreBoundN n + 1)`). -/
theorem coreBoundN_not_wall {n : ℕ} (hn : 2 ≤ n) :
    ¬ Wall (canon (· ≤ n) false 1) (coreBoundN n) := by
  have hn1 : 1 ≤ n := by omega
  have hR : presents (· ≤ n) false (canon (· ≤ n) false) := presents_canon (· ≤ n) false
  have hlim : LimitOfWalls (canon (· ≤ n) false 1) (coreBoundN n) := by
    refine ⟨(coreBoundN_add_indecomp hn1).1, fun a ha => ?_⟩
    obtain ⟨⟨c, hc⟩, ha_lt⟩ := (Ordinal.lt_iSup_iff).1 ha
    exact ⟨canonicalValue n c, ha_lt, canonicalValue_lt_coreBoundN hc,
      canonicalValue_hardWall hn1 hc⟩
  exact not_wall_of_limitOfWallsN hR hn1 hlim

/-- Helper: every `κ < coreBoundN n` (`n ≥ 1`) has bounded `≤₁`-reach in `canon (· ≤ n) false`,
with `IsLh` witness strictly below `coreBoundN n`. -/
theorem exists_isLh_lt_coreBoundN {n : ℕ} (hn1 : 1 ≤ n) {κ : O} (hκ : κ < coreBoundN n) :
    ∃ H < coreBoundN n, IsLh (canon (· ≤ n) false 1) κ H := by
  have hR : presents (· ≤ n) false (canon (· ≤ n) false) := presents_canon (· ≤ n) false
  obtain ⟨⟨c, hc⟩, hκ_lt⟩ := (Ordinal.lt_iSup_iff).1 hκ
  have hW : Wall (canon (· ≤ n) false 1) (canonicalValue n c) := canonicalValue_hardWall hn1 hc
  have hbd : BoundedReach (canon (· ≤ n) false 1) κ :=
    boundedReach_of_wall_ge hW hκ_lt.le
  obtain ⟨H, hH⟩ := exists_isLh (rowsN_laws1 hR hn1) (rowsN_closed1 hR hn1) hbd
  have hH_le : H ≤ canonicalValue n c := by
    by_contra hgt
    exact hW κ hκ_lt.le H (not_le.1 hgt) hH.1
  exact ⟨H, hH_le.trans_lt (canonicalValue_lt_coreBoundN hc), hH⟩

/-- **Unconditional General-`n` Reflection Lemma (`n ≥ 2`):**
If `κ ≤ coreBoundN n` is `≤₁`-minimal and `rows 1 κ (κ + v + 1)` for a positive canonical value
`v ∈ canonicalRange n`, then there exists a strictly smaller `≤₁`-component `[κ', H']` below
`coreBoundN n` with `κ' < κ` and `v ≤ H' - κ'`. -/
theorem exists_smaller_component_ge_canonicalN {n : ℕ} (hn : 2 ≤ n)
    {κ v : O} (hκ : Min1 (canon (· ≤ n) false 1) κ) (hκB : κ ≤ coreBoundN n)
    (hv : v ∈ canonicalRange n) (hv0 : 0 < v)
    (hreach : canon (· ≤ n) false 1 κ (κ + v + 1)) :
    ∃ κ' < κ, ∃ H' < coreBoundN n,
      Min1 (canon (· ≤ n) false 1) κ' ∧
      IsLh (canon (· ≤ n) false 1) κ' H' ∧
      v ≤ H' - κ' := by
  have hn1 : 1 ≤ n := by omega
  set rows := canon (· ≤ n) false
  have hR : presents (· ≤ n) false rows := presents_canon (· ≤ n) false
  have hL : Laws (rows 1) := rowsN_laws1 hR hn1
  obtain ⟨c, hc, rfl⟩ := hv
  have hv_lt : canonicalValue n c < coreBoundN n := canonicalValue_lt_coreBoundN hc
  obtain ⟨f, hcov_all, hgr⟩ := (canonicalValue_spec hc).1
  have hf_le : ∀ i : Fin (size c), f i ≤ canonicalValue n c := fun i => hgr.2 ⟨i, rfl⟩
  have hcov : covers rows n c f := ⟨hcov_all.1, fun k hk i j hij =>
    (canon_all_agree_m_below_coreBoundN hn1 (f j) ((hf_le j).trans hv_lt.le) k hk (f i)).1
      (hcov_all.2 k hk i j hij)⟩
  let last : Fin (size c) := ⟨size c - 1, by have := hc.1; omega⟩
  rcases eq_zero_or_pos (f ⟨0, hc.1⟩) with hf0 | hf0_pos
  · -- Case A: `f 0 = 0`, reflect `a i := κ + f i` (size `m = size c`).
    let m := size c
    have hm_pos : 0 < m := hc.1
    let a : Fin m → O := fun i => κ + f i
    have ha_lt : ∀ i : Fin m, a i < κ + canonicalValue n c + 1 := fun i =>
      ((add_le_add_iff_left κ).2 (hf_le i)).trans_lt (lt_add_one _)
    let t : TblN n m := tblN n rows m (RnFirstPairWitness.push m a (fun _ => 0))
    let q := diagN t
    let p : Mx := .neg q
    have hsc : p.inScope (m + 0) := by
      simpa [p, q, OriginalProblems.Patterns.Matrix.inScope] using diagN_scope hm_pos t
    have hsat_top : sigma rows (· ≤ n) false (κ + canonicalValue n c + 1) p [m] (fun _ => 0) := by
      rw [sigma_cons]
      refine ⟨a, ha_lt, ?_⟩
      simp only [sigma, p, OriginalProblems.Patterns.Matrix.eval, not_not]
      exact (evN_diagN (n := n) (rows := rows) t (RnFirstPairWitness.push m a (fun _ => 0))).2 rfl
    have hsat_κ : sigma rows (· ≤ n) false κ p [m] (fun _ => 0) :=
      (((hR.2 1 (by decide) hn1 κ (κ + canonicalValue n c + 1)).1 hreach).2 [m] (by simp) 0 p hsc
        (fun _ => 0) (fun _ h => by omega)).2 hsat_top
    rw [sigma_cons] at hsat_κ
    obtain ⟨b, hb_lt, hnb⟩ := hsat_κ
    simp only [sigma, p, OriginalProblems.Patterns.Matrix.eval, not_not] at hnb
    have hteq : tblN n rows m (RnFirstPairWitness.push m b (fun _ => 0)) = t :=
      (evN_diagN (n := n) (rows := rows) t (RnFirstPairWitness.push m b (fun _ => 0))).1 hnb
    let i0 : Fin m := ⟨0, hm_pos⟩
    have ha0 : a i0 = κ := by simp [a, i0, hf0]
    set κ' := root (rows 1) (b i0)
    have hκ'_le : κ' ≤ b i0 := root_le hL (b i0)
    have hκ'_lt : κ' < κ := hκ'_le.trans_lt (hb_lt i0)
    have hκ'_min : Min1 (rows 1) κ' := root_min hL (b i0)
    have hκ'_r1_b0 : rows 1 κ' (b i0) := root_mem hL (b i0)
    obtain ⟨H', hH'_ltB, hH'_lh⟩ := exists_isLh_lt_coreBoundN hn1 (hκ'_lt.trans_le hκB)
    have hb_r1 : ∀ i : Fin m, rows 1 (b i0) (b i) := by
      intro i
      have hi0 : i0.val < m := i0.isLt
      have hi : i.val < m := i.isLt
      have h1 := congr_arg (fun T : TblN n m => (T i0 i).2 ⟨0, by omega⟩) hteq
      simp only [tblN, t, RnFirstPairWitness.push, hi0, hi, dite_true,
        decide_eq_decide] at h1
      refine h1.2 ?_
      rw [ha0]
      exact hL.between hreach le_self_add (ha_lt i).le
    have hb_le_H' : ∀ i : Fin m, b i ≤ H' := fun i =>
      hH'_lh.2 (hL.trans hκ'_r1_b0 (hb_r1 i))
    have hb_strict : StrictMono b := by
      intro i j hij
      have hi : i.val < m := i.isLt
      have hj : j.val < m := j.isLt
      have h1 := congr_arg (fun T : TblN n m => (T i j).1) hteq
      have h2 := congr_arg (fun T : TblN n m => (T j i).1) hteq
      simp only [tblN, t, RnFirstPairWitness.push, hi, hj, dite_true,
        decide_eq_decide] at h1 h2
      have haij : a i < a j := (add_lt_add_iff_left κ).2 (hcov.1 hij)
      exact lt_of_le_not_ge (h1.2 haij.le) (fun h => (not_le.2 haij) (h2.1 h))
    have hno_out : ∀ k, 1 ≤ k → k ≤ n → ∀ j : Fin m, 0 < j.val → ¬ rel c k 0 j.val := by
      intro k hk1 hkn j hjpos hrel
      have hr := hcov.2 k hkn i0 j hrel
      rw [hf0] at hr
      have hfj_pos : 0 < f j := by rw [← hf0]; exact hcov.1 (Fin.mk_lt_mk.2 hjpos)
      exact hardWallN_zero hR hn1 0 le_rfl (f j) hfj_pos (rowsN_mono hR le_rfl hk1 hkn hr)
    let f' : Fin m → O := fun i => if i.val = 0 then 0 else b i - κ'
    have hf'_add : ∀ i : Fin m, 0 < i.val → κ' + f' i = b i := by
      intro i hi
      have hne : i.val ≠ 0 := by omega
      simp only [f', hne, ite_false]
      exact Ordinal.add_sub_cancel_of_le (hκ'_le.trans (hb_strict (Fin.mk_lt_mk.2 hi)).le)
    have hf'_strict : StrictMono f' := by
      intro i j hij
      rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
      · have hjpos : 0 < j.val := by omega
        rw [show f' i = 0 by simp [f', hi0]]
        rw [← add_lt_add_iff_left κ', add_zero, hf'_add j hjpos]
        exact hκ'_le.trans_lt (hb_strict (Fin.mk_lt_mk.2 hjpos))
      · have hjpos : 0 < j.val := by omega
        rw [← add_lt_add_iff_left κ', hf'_add i hipos, hf'_add j hjpos]
        exact hb_strict hij
    have hcov_f' : covers rows n c f' := by
      refine ⟨hf'_strict, fun k hk i j hij => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [hR.1]; exact hf'_strict.monotone (pattern_rel_le hc 0 hk i.isLt j.isLt hij)
      · rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
        · rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
          · have : i = j := Fin.ext (by omega)
            subst this; exact rowsN_refl hR hk _
          · exact False.elim (hno_out k hkpos hk j hjpos (by simpa [hi0] using hij))
        · have hjpos : 0 < j.val := by
            have := pattern_rel_le hc k hk i.isLt j.isLt hij; omega
          have hfi_pos : 0 < f i := by rw [← hf0]; exact hcov.1 (Fin.mk_lt_mk.2 hipos)
          have hf'_pos : 0 < f' i := by
            rw [← add_lt_add_iff_left κ', add_zero, hf'_add i hipos]
            exact hκ'_le.trans_lt (hb_strict (Fin.mk_lt_mk.2 hipos))
          have hf_le_ij : f i ≤ f j := hcov.1.monotone (pattern_rel_le hc k hk i.isLt j.isLt hij)
          have hf'_le_ij : f' i ≤ f' j := hf'_strict.monotone (pattern_rel_le hc k hk i.isLt j.isLt hij)
          have hi : i.val < m := i.isLt
          have hj : j.val < m := j.isLt
          have h1 := congr_arg (fun T : TblN n m => (T i j).2 ⟨k - 1, by omega⟩) hteq
          simp only [tblN, t, RnFirstPairWitness.push, hi, hj, dite_true,
            decide_eq_decide] at h1
          have hkeq : k - 1 + 1 = k := by omega
          rw [hkeq] at h1
          have hra : rows k (a i) (a j) :=
            (min1_shiftN_iff hR hn hκ hfi_pos hf_le_ij hkpos hk).2 (hcov.2 k hk i j hij)
          have hrb : rows k (b i) (b j) := h1.2 hra
          rw [← hf'_add i hipos, ← hf'_add j hjpos] at hrb
          exact (min1_shiftN_iff hR hn hκ'_min hf'_pos hf'_le_ij hkpos hk).1 hrb
    have hcov_f'_all : covers (canon (fun _ => True) false) n c f' :=
      ⟨hcov_f'.1, fun k hk i j hij => by
        have hfj_le : f' j ≤ coreBoundN n := by
          rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
          · simp [f', hj0]
          · have hne : j.val ≠ 0 := by omega
            simp only [f', hne, ite_false]
            exact ((Ordinal.sub_le_self _ _).trans (hb_lt j).le).trans hκB
        exact (canon_all_agree_m_below_coreBoundN hn1 (f' j) hfj_le k hk (f' i)).2
          (hcov_f'.2 k hk i j hij)⟩
    have hv_le_f' : canonicalValue n c ≤ f' last :=
      (canonicalValue_spec hc).2 ⟨f', hcov_f'_all, ⟨⟨last, rfl⟩, by
        rintro _ ⟨i, rfl⟩; exact hf'_strict.monotone (Nat.le_sub_one_of_lt i.isLt)⟩⟩
    have hlast_pos : 0 < last.val := by
      by_contra h0
      have h1 : last = i0 := Fin.ext (by simp [i0]; omega)
      have hfl : f last = canonicalValue n c := by
        refine le_antisymm (hf_le last) ?_
        obtain ⟨i, hi⟩ := hgr.1; rw [← hi]; exact hcov.1.monotone (Nat.le_sub_one_of_lt i.isLt)
      rw [h1, hf0] at hfl
      exact hv0.ne hfl
    have hsub_le : f' last ≤ H' - κ' := by
      rw [← add_le_add_iff_left κ', hf'_add last hlast_pos,
        Ordinal.add_sub_cancel_of_le (hL.le hH'_lh.1)]
      exact hb_le_H' last
    exact ⟨κ', hκ'_lt, H', hH'_ltB, hκ'_min, hH'_lh, hv_le_f'.trans hsub_le⟩
  · -- Case B: `0 < f 0`, reflect `a 0 := κ`, `a (i + 1) := κ + f i` (size `m = size c + 1`).
    let m := size c + 1
    have hm_pos : 0 < m := by omega
    let a : Fin m → O := fun i =>
      if h : i.val = 0 then κ else κ + f ⟨i.val - 1, by omega⟩
    have ha_lt : ∀ i : Fin m, a i < κ + canonicalValue n c + 1 := by
      intro i
      by_cases h : i.val = 0
      · simp only [a, h, dite_true]
        exact le_self_add.trans_lt (lt_add_one _)
      · simp only [a, h, dite_false]
        exact ((add_le_add_iff_left κ).2 (hf_le _)).trans_lt (lt_add_one _)
    let t : TblN n m := tblN n rows m (RnFirstPairWitness.push m a (fun _ => 0))
    let q := diagN t
    let p : Mx := .neg q
    have hsc : p.inScope (m + 0) := by
      simpa [p, q, OriginalProblems.Patterns.Matrix.inScope] using diagN_scope hm_pos t
    have hsat_top : sigma rows (· ≤ n) false (κ + canonicalValue n c + 1) p [m] (fun _ => 0) := by
      rw [sigma_cons]
      refine ⟨a, ha_lt, ?_⟩
      simp only [sigma, p, OriginalProblems.Patterns.Matrix.eval, not_not]
      exact (evN_diagN (n := n) (rows := rows) t (RnFirstPairWitness.push m a (fun _ => 0))).2 rfl
    have hsat_κ : sigma rows (· ≤ n) false κ p [m] (fun _ => 0) :=
      (((hR.2 1 (by decide) hn1 κ (κ + canonicalValue n c + 1)).1 hreach).2 [m] (by simp) 0 p hsc
        (fun _ => 0) (fun _ h => by omega)).2 hsat_top
    rw [sigma_cons] at hsat_κ
    obtain ⟨b, hb_lt, hnb⟩ := hsat_κ
    simp only [sigma, p, OriginalProblems.Patterns.Matrix.eval, not_not] at hnb
    have hteq : tblN n rows m (RnFirstPairWitness.push m b (fun _ => 0)) = t :=
      (evN_diagN (n := n) (rows := rows) t (RnFirstPairWitness.push m b (fun _ => 0))).1 hnb
    let i0 : Fin m := ⟨0, hm_pos⟩
    have ha0 : a i0 = κ := by simp [a, i0]
    set κ' := root (rows 1) (b i0)
    have hκ'_le : κ' ≤ b i0 := root_le hL (b i0)
    have hκ'_lt : κ' < κ := hκ'_le.trans_lt (hb_lt i0)
    have hκ'_min : Min1 (rows 1) κ' := root_min hL (b i0)
    have hκ'_r1_b0 : rows 1 κ' (b i0) := root_mem hL (b i0)
    obtain ⟨H', hH'_ltB, hH'_lh⟩ := exists_isLh_lt_coreBoundN hn1 (hκ'_lt.trans_le hκB)
    have hb_r1 : ∀ i : Fin m, rows 1 (b i0) (b i) := by
      intro i
      have h1 := congr_arg (fun T : TblN n m => (T i0 i).2 ⟨0, by omega⟩) hteq
      simp only [tblN, t, RnFirstPairWitness.push, i0.isLt, i.isLt, dite_true,
        decide_eq_decide] at h1
      refine h1.2 ?_
      rw [ha0]
      by_cases h : i.val = 0
      · simp only [a, h, dite_true]; exact hL.refl κ
      · simp only [a, h, dite_false]
        exact hL.between hreach le_self_add
          (((add_le_add_iff_left κ).2 (hf_le _)).trans (lt_add_one _).le)
    have hb_le_H' : ∀ i : Fin m, b i ≤ H' := fun i =>
      hH'_lh.2 (hL.trans hκ'_r1_b0 (hb_r1 i))
    have ha_strict : StrictMono a := by
      intro i j hij
      by_cases hi : i.val = 0
      · have hj : j.val ≠ 0 := by omega
        simp only [a, hi, hj, dite_true, dite_false]
        exact lt_add_pos κ (hf0_pos.trans_le (hcov.1.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))))
      · have hj : j.val ≠ 0 := by omega
        simp only [a, hi, hj, dite_false]
        exact (add_lt_add_iff_left κ).2 (hcov.1 (Fin.mk_lt_mk.2 (by omega)))
    have hb_strict : StrictMono b := by
      intro i j hij
      have h1 := congr_arg (fun T : TblN n m => (T i j).1) hteq
      have h2 := congr_arg (fun T : TblN n m => (T j i).1) hteq
      simp only [tblN, t, RnFirstPairWitness.push, i.isLt, j.isLt, dite_true,
        decide_eq_decide] at h1 h2
      have haij : a i < a j := ha_strict hij
      exact lt_of_le_not_ge (h1.2 haij.le) (fun h => (not_le.2 haij) (h2.1 h))
    let f' : Fin (size c) → O := fun i => b ⟨i.val + 1, by omega⟩ - κ'
    have hf'_add : ∀ i : Fin (size c), κ' + f' i = b ⟨i.val + 1, by omega⟩ := fun i =>
      Ordinal.add_sub_cancel_of_le (hκ'_le.trans (hb_strict (Fin.mk_lt_mk.2 (by omega))).le)
    have hf'_pos : ∀ i : Fin (size c), 0 < f' i := fun i => by
      rw [← add_lt_add_iff_left κ', add_zero, hf'_add i]
      exact hκ'_le.trans_lt (hb_strict (Fin.mk_lt_mk.2 (by omega)))
    have hf'_strict : StrictMono f' := by
      intro i j hij
      rw [← add_lt_add_iff_left κ', hf'_add i, hf'_add j]
      exact hb_strict (Fin.mk_lt_mk.2 (by omega))
    have hcov_f' : covers rows n c f' := by
      refine ⟨hf'_strict, fun k hk i j hij => ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [hR.1]; exact hf'_strict.monotone (pattern_rel_le hc 0 hk i.isLt j.isLt hij)
      · have hfi_pos : 0 < f i := hf0_pos.trans_le (hcov.1.monotone (Fin.mk_le_mk.2 (Nat.zero_le _)))
        have hf_le_ij : f i ≤ f j := hcov.1.monotone (pattern_rel_le hc k hk i.isLt j.isLt hij)
        have hf'_le_ij : f' i ≤ f' j := hf'_strict.monotone (pattern_rel_le hc k hk i.isLt j.isLt hij)
        let i' : Fin m := ⟨i.val + 1, by omega⟩
        let j' : Fin m := ⟨j.val + 1, by omega⟩
        have h1 := congr_arg (fun T : TblN n m => (T i' j').2 ⟨k - 1, by omega⟩) hteq
        simp only [tblN, t, RnFirstPairWitness.push, i'.isLt, j'.isLt, dite_true,
          decide_eq_decide] at h1
        have hkeq : k - 1 + 1 = k := by omega
        rw [hkeq] at h1
        have hai : a i' = κ + f i := by simp [a, i']
        have haj : a j' = κ + f j := by simp [a, j']
        have hra : rows k (a i') (a j') := by
          rw [hai, haj]
          exact (min1_shiftN_iff hR hn hκ hfi_pos hf_le_ij hkpos hk).2 (hcov.2 k hk i j hij)
        have hrb : rows k (b i') (b j') := h1.2 hra
        change rows k (b ⟨i.val + 1, by omega⟩) (b ⟨j.val + 1, by omega⟩) at hrb
        rw [← hf'_add i, ← hf'_add j] at hrb
        exact (min1_shiftN_iff hR hn hκ'_min (hf'_pos i) hf'_le_ij hkpos hk).1 hrb
    have hcov_f'_all : covers (canon (fun _ => True) false) n c f' :=
      ⟨hcov_f'.1, fun k hk i j hij =>
        (canon_all_agree_m_below_coreBoundN hn1 (f' j)
          (((Ordinal.sub_le_self _ _).trans (hb_lt _).le).trans hκB) k hk (f' i)).2
          (hcov_f'.2 k hk i j hij)⟩
    have hv_le_f' : canonicalValue n c ≤ f' last :=
      (canonicalValue_spec hc).2 ⟨f', hcov_f'_all, ⟨⟨last, rfl⟩, by
        rintro _ ⟨i, rfl⟩; exact hf'_strict.monotone (Nat.le_sub_one_of_lt i.isLt)⟩⟩
    have hsub_le : f' last ≤ H' - κ' := by
      rw [← add_le_add_iff_left κ', hf'_add last, Ordinal.add_sub_cancel_of_le (hL.le hH'_lh.1)]
      exact hb_le_H' ⟨last.val + 1, by omega⟩
    exact ⟨κ', hκ'_lt, H', hH'_ltB, hκ'_min, hH'_lh, hv_le_f'.trans hsub_le⟩

/-- Helper: `1` is a hard wall of `canon (· ≤ n) false` for every `n ≥ 1`. -/
theorem hardWallN_one {n : ℕ} (hn1 : 1 ≤ n) :
    Wall (canon (· ≤ n) false 1) 1 := by
  set rows := canon (· ≤ n) false
  have hR : presents (· ≤ n) false rows := presents_canon (· ≤ n) false
  have hL : Laws (rows 1) := rowsN_laws1 hR hn1
  intro u huv y hvy huy
  have h12 : (1 : O) ≤ 2 := by norm_num
  have h2y : (2 : O) ≤ y := by
    have h1p1 : (1 : O) + 1 = 2 := by norm_num
    rw [← h1p1]; exact Order.add_one_le_of_lt hvy
  have hu2 : rows 1 u 2 := hL.between huy (huv.trans h12) h2y
  rcases eq_zero_or_pos u with rfl | hu_pos
  · exact hardWallN_zero hR hn1 0 le_rfl 2 (by norm_num) hu2
  · have hu1 : u = 1 := le_antisymm huv (Order.one_le_iff_pos.2 hu_pos)
    subst hu1
    -- `Σ₁` sentence: `∃ x₀ < 2, ∃ x₁ < 2, ¬(x₁ ≤ x₀)` holds at `2` (witness `0, 1`), fails at `1`.
    let p : Mx := .le 1 0
    have hsc : p.inScope (2 + 0) := ⟨by decide, by decide⟩
    have hsat2 : sigma rows (· ≤ n) false 2 p [2] (fun _ => 0) := by
      rw [sigma_cons]
      refine ⟨fun i => if i.val = 0 then 0 else 1, fun i => ?_, ?_⟩
      · fin_cases i <;> norm_num
      · simp only [sigma, p, OriginalProblems.Patterns.Matrix.eval, RnFirstPairWitness.push]
        norm_num
    have hsat1 : sigma rows (· ≤ n) false 1 p [2] (fun _ => 0) :=
      (((hR.2 1 (by decide) hn1 1 2).1 hu2).2 [2] (by simp) 0 p hsc (fun _ => 0)
        (fun _ h => by omega)).2 hsat2
    rw [sigma_cons] at hsat1
    obtain ⟨g, hg_lt, hng⟩ := hsat1
    simp only [sigma, p, OriginalProblems.Patterns.Matrix.eval, RnFirstPairWitness.push] at hng
    have h0 : g ⟨0, by decide⟩ = 0 := Order.lt_one_iff.1 (hg_lt ⟨0, by decide⟩)
    have h1 : g ⟨1, by decide⟩ = 0 := Order.lt_one_iff.1 (hg_lt ⟨1, by decide⟩)
    change ¬ (g ⟨1, by decide⟩ ≤ g ⟨0, by decide⟩) at hng
    rw [h0, h1] at hng
    exact hng le_rfl

/-- **Unconditional General-`n` Exact Second Recurrence on Any Initial Canonical Segment (`n ≥ 2`):**
For `rows = canon (· ≤ n) false`, `B = coreBoundN n`, if `(ω : O) ^ β < thetaB rows B` and
every wall `lhB rows B α` for `α ≤ β` lies in `canonicalRange n`, then
`lhB rows B ((ω : O) ^ β) = kappaB rows B ((ω : O) ^ β) + lhB rows B β`. -/
theorem secondRecurrenceN_of_mem_canonicalRange_below {n : ℕ} (hn : 2 ≤ n) :
    ∀ β : O, (ω : O) ^ β < thetaB (canon (· ≤ n) false) (coreBoundN n) →
      (∀ α ≤ β, lhB (canon (· ≤ n) false) (coreBoundN n) α ∈ canonicalRange n) →
      lhB (canon (· ≤ n) false) (coreBoundN n) ((ω : O) ^ β) =
        kappaB (canon (· ≤ n) false) (coreBoundN n) ((ω : O) ^ β) +
          lhB (canon (· ≤ n) false) (coreBoundN n) β := by
  have hn1 : 1 ≤ n := by omega
  set rows := canon (· ≤ n) false
  set B := coreBoundN n
  have hR : presents (· ≤ n) false rows := presents_canon (· ≤ n) false
  have hL : Laws (rows 1) := rowsN_laws1 hR hn1
  have hB : AddIndecomp B := coreBoundN_add_indecomp hn1
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro hpow hmem
    have hlow := kappaB_add_lhB_le_lhB_opow hR hn hB β hpow
    refine le_antisymm ?_ hlow
    rcases eq_zero_or_pos β with rfl | hβpos
    · -- `β = 0`: `ω^0 = 1`, `lhB 0 = 0`, `lhB 1 = 1 = kappaB 1 + 0`.
      rw [Ordinal.opow_zero, lhB_zero hR hn1 hB.1, add_zero]
      have h1_lt_B : (1 : O) < B := by
        have h1th : (1 : O) < thetaB rows B := by simpa using hpow
        have h01 : lhB rows B 0 < lhB rows B 1 := lhB_strictMono zero_lt_one h1th
        rw [lhB_zero hR hn1 hB.1] at h01
        exact (Order.one_le_iff_pos.2 h01).trans_lt (lhB_lt_B h1th)
      obtain ⟨α1, hα1, hα1eq⟩ := exists_index_of_mem_wallsBelow (rows := rows) (B := B)
        ⟨h1_lt_B, hardWallN_one hn1⟩
      have hα1_eq_1 : α1 = 1 := by
        have hα1_pos : 0 < α1 := by
          rcases eq_zero_or_pos α1 with rfl | hpos
          · rw [lhB_zero hR hn1 hB.1] at hα1eq; exact False.elim (zero_ne_one hα1eq)
          · exact hpos
        refine le_antisymm ?_ (Order.one_le_iff_pos.2 hα1_pos)
        by_contra hgt
        have h1_lt : (1 : O) < α1 := not_le.1 hgt
        have hlt1 := lhB_strictMono h1_lt hα1
        rw [hα1eq] at hlt1
        have h01 := lhB_strictMono zero_lt_one (h1_lt.trans hα1)
        rw [lhB_zero hR hn1 hB.1] at h01
        exact (Order.one_le_iff_pos.2 h01).not_gt hlt1
      subst hα1_eq_1
      rw [hα1eq]
      have hκ1 : kappaB rows B 1 = 1 := by
        have hle := kappaB_le_lhB hR hn1 (B := B) (α := 1)
        rw [hα1eq] at hle
        have hpos : 0 < kappaB rows B 1 := by
          rw [← lhB_zero hR hn1 hB.1]
          exact lhB_lt_kappaB_of_lt hR hn1 zero_lt_one (by simpa using hpow)
        exact le_antisymm hle (Order.one_le_iff_pos.2 hpos)
      rw [hκ1]
    · -- `0 < β`: suppose `kappaB (ω^β) + lhB β < lhB (ω^β)` and reflect.
      by_contra hgt
      have hlt : kappaB rows B ((ω : O) ^ β) + lhB rows B β < lhB rows B ((ω : O) ^ β) :=
        not_le.1 hgt
      have hreach : rows 1 (kappaB rows B ((ω : O) ^ β))
          (kappaB rows B ((ω : O) ^ β) + lhB rows B β + 1) :=
        hL.between (kappaB_spec hR hn1 hpow).2.1
          (le_self_add.trans (lt_add_one _).le) (Order.succ_le_of_lt hlt)
      have hβ_lt : β < thetaB rows B :=
        (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans_lt hpow
      have hlhβ_pos : 0 < lhB rows B β := by
        rw [← lhB_zero hR hn1 hB.1]; exact lhB_strictMono hβpos hβ_lt
      have hκ_le_B : kappaB rows B ((ω : O) ^ β) ≤ B :=
        (kappaB_le_lhB hR hn1).trans (lhB_lt_B hpow).le
      obtain ⟨κ', hκ'_lt, H', hH'_ltB, hκ'_min, hH'_lh, hβ_le_sub⟩ :=
        exists_smaller_component_ge_canonicalN hn (kappaB_spec hR hn1 hpow).1 hκ_le_B
          (hmem β le_rfl) hlhβ_pos hreach
      obtain ⟨δ, hδ_lt, hδ_eq⟩ := exists_index_of_mem_wallsBelow (rows := rows) (B := B)
        ⟨hH'_ltB, wall_of_isLh hL hκ'_min hH'_lh⟩
      have hκ'_eq : κ' = kappaB rows B δ := by
        unfold kappaB; rw [hδ_eq]
        exact (root_eq_of_isLh hL hκ'_min hH'_lh).symm
      have hδ_lt_pow : δ < (ω : O) ^ β := by
        by_contra hge
        rcases (not_lt.1 hge).eq_or_lt with rfl | hlt'
        · exact hκ'_lt.ne hκ'_eq
        · exact hκ'_lt.not_ge (hκ'_eq ▸ (kappaB_strictMono hR hn1 hlt' hδ_lt).le)
      rcases eq_zero_or_pos δ with rfl | hδpos
      · rw [lhB_zero hR hn1 hB.1] at hδ_eq
        rw [← hδ_eq, Ordinal.zero_sub] at hβ_le_sub
        exact hlhβ_pos.not_ge hβ_le_sub
      · obtain ⟨γ, α, hδ_dec, _⟩ := exists_add_opow_last δ hδpos
        have hα_lt_β : α < β := by
          have hpowα_le : (ω : O) ^ α ≤ δ := hδ_dec ▸ le_add_self
          exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1
            (hpowα_le.trans_lt hδ_lt_pow)
        have hpowα_lt : (ω : O) ^ α < thetaB rows B :=
          ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hα_lt_β).trans hpow
        have hγ_lt : γ < thetaB rows B :=
          (hδ_dec ▸ (le_self_add : γ ≤ γ + (ω : O) ^ α)).trans_lt hδ_lt
        have hih := ih α hα_lt_β hpowα_lt (fun ξ hξ => hmem ξ (hξ.trans hα_lt_β.le))
        have hsub_eq : H' - κ' = lhB rows B α := by
          rw [← hδ_eq, hκ'_eq, hδ_dec,
            lhB_add hR hn hB hγ_lt hpowα_lt,
            kappaB_add hR hn hB hγ_lt hpowα_lt (Ordinal.opow_pos α Ordinal.omega0_pos),
            hih, ← add_assoc, Ordinal.add_sub_cancel]
        rw [hsub_eq] at hβ_le_sub
        exact (lhB_strictMono hα_lt_β hβ_lt).not_ge hβ_le_sub

/-! ### Conditional Package on `WallBoundEqCanonical n` (`n ≥ 2`) -/

/-- **Remaining Open Wall-Characterization Bridge for `n ≥ 3`:**
Every hard wall of `canon (· ≤ n) false` strictly below `coreBoundN n` is a canonical order-`n`
pattern value. (Already proved unconditionally for `n = 2` in `RnCanonicalOrderTypeLaws` /
`RnCarlsonRecurrence`; open for `n ≥ 3`.) -/
def WallBoundEqCanonical (n : ℕ) : Prop :=
  ∀ H < coreBoundN n, Wall (canon (· ≤ n) false 1) H → H ∈ canonicalRange n

/-- Under `WallBoundEqCanonical n` (`n ≥ 1`), `WallsBelow (canon (· ≤ n) false) (coreBoundN n)`
coincides with `canonicalRange n`. -/
theorem wallsBelow_eq_canonicalRange_of_wallEqCanonical {n : ℕ} (hn1 : 1 ≤ n)
    (hW : WallBoundEqCanonical n) :
    WallsBelow (canon (· ≤ n) false) (coreBoundN n) = canonicalRange n := by
  ext H
  constructor
  · intro ⟨hHB, hHW⟩; exact hW H hHB hHW
  · rintro ⟨c, hc, rfl⟩
    exact ⟨canonicalValue_lt_coreBoundN hc, canonicalValue_hardWall hn1 hc⟩

/-- Under `WallBoundEqCanonical n` (`n ≥ 1`), `thetaB (canon (· ≤ n) false) (coreBoundN n)`
equals `canonicalAnswer n`. -/
theorem thetaB_eq_canonicalAnswer_of_wallEqCanonical {n : ℕ} (hn1 : 1 ≤ n)
    (hW : WallBoundEqCanonical n) :
    thetaB (canon (· ≤ n) false) (coreBoundN n) = canonicalAnswer n := by
  have heq := wallsBelow_eq_canonicalRange_of_wallEqCanonical hn1 hW
  let e1 : WallsBelow (canon (· ≤ n) false) (coreBoundN n) ≃o canonicalRange n :=
    OrderIso.setCongr _ _ heq
  let e : Set.Iio (thetaB (canon (· ≤ n) false) (coreBoundN n)) ≃o Set.Iio (canonicalAnswer n) :=
    (wallsBelowIso (canon (· ≤ n) false) (coreBoundN n)).symm.trans
      (e1.trans (canonicalAnswer_iso n))
  have hle_fwd : ∀ α : O, (hα : α < thetaB (canon (· ≤ n) false) (coreBoundN n)) →
      α ≤ (e ⟨α, hα⟩).1 := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hα
      exact le_of_forall_lt fun β hβ =>
        (ih β hβ (hβ.trans hα)).trans_lt (e.strictMono (Subtype.mk_lt_mk.2 hβ))
  have hle_bwd : ∀ α : O, (hα : α < canonicalAnswer n) → α ≤ (e.symm ⟨α, hα⟩).1 := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hα
      exact le_of_forall_lt fun β hβ =>
        (ih β hβ (hβ.trans hα)).trans_lt (e.symm.strictMono (Subtype.mk_lt_mk.2 hβ))
  exact le_antisymm
    (le_of_forall_lt fun α hα => (hle_fwd α hα).trans_lt (Set.mem_Iio.1 (e ⟨α, hα⟩).2))
    (le_of_forall_lt fun α hα => (hle_bwd α hα).trans_lt (Set.mem_Iio.1 (e.symm ⟨α, hα⟩).2))

/-- **Conditional Exact Second Recurrence (`n ≥ 2`, assuming `WallBoundEqCanonical n`):**
For every `β` with `ω^β < canonicalAnswer n`,
`lhB (ω^β) = kappaB (ω^β) + lhB β`. -/
theorem secondRecurrenceN_of_wallEqCanonical {n : ℕ} (hn : 2 ≤ n)
    (hW : WallBoundEqCanonical n) {β : O} (hpow : (ω : O) ^ β < canonicalAnswer n) :
    lhB (canon (· ≤ n) false) (coreBoundN n) ((ω : O) ^ β) =
      kappaB (canon (· ≤ n) false) (coreBoundN n) ((ω : O) ^ β) +
        lhB (canon (· ≤ n) false) (coreBoundN n) β := by
  have hn1 : 1 ≤ n := by omega
  have hth : thetaB (canon (· ≤ n) false) (coreBoundN n) = canonicalAnswer n :=
    thetaB_eq_canonicalAnswer_of_wallEqCanonical hn1 hW
  have hpow' : (ω : O) ^ β < thetaB (canon (· ≤ n) false) (coreBoundN n) := hth.symm ▸ hpow
  refine secondRecurrenceN_of_mem_canonicalRange_below hn β hpow' fun α hα => ?_
  have hα_lt : α < thetaB (canon (· ≤ n) false) (coreBoundN n) :=
    (hα.trans (Ordinal.right_le_opow β Ordinal.one_lt_omega0)).trans_lt hpow'
  exact hW _ (lhB_lt_B hα_lt) (lhB_wall hα_lt)

/-- **Conditional Corollary 7.3 (`n ≥ 2`, assuming `WallBoundEqCanonical n`):**
For every `γ, β` with `γ + ω^β < canonicalAnswer n`,
`lhB (γ + ω^β) = kappaB (γ + ω^β) + lhB β`. -/
theorem lhB_add_opow_of_wallEqCanonical {n : ℕ} (hn : 2 ≤ n)
    (hW : WallBoundEqCanonical n) {γ β : O} (hsum : γ + (ω : O) ^ β < canonicalAnswer n) :
    lhB (canon (· ≤ n) false) (coreBoundN n) (γ + (ω : O) ^ β) =
      kappaB (canon (· ≤ n) false) (coreBoundN n) (γ + (ω : O) ^ β) +
        lhB (canon (· ≤ n) false) (coreBoundN n) β := by
  have hn1 : 1 ≤ n := by omega
  have hR : presents (· ≤ n) false (canon (· ≤ n) false) := presents_canon (· ≤ n) false
  have hB : AddIndecomp (coreBoundN n) := coreBoundN_add_indecomp hn1
  have hth : thetaB (canon (· ≤ n) false) (coreBoundN n) = canonicalAnswer n :=
    thetaB_eq_canonicalAnswer_of_wallEqCanonical hn1 hW
  have hγ : γ < thetaB (canon (· ≤ n) false) (coreBoundN n) :=
    hth.symm ▸ (le_self_add.trans_lt hsum)
  have hpow : (ω : O) ^ β < thetaB (canon (· ≤ n) false) (coreBoundN n) :=
    hth.symm ▸ (le_add_self.trans_lt hsum)
  rw [lhB_add hR hn hB hγ hpow,
    kappaB_add hR hn hB hγ hpow (Ordinal.opow_pos β Ordinal.omega0_pos),
    secondRecurrenceN_of_wallEqCanonical hn hW (hth ▸ hpow), add_assoc]

/-- **Conditional Epsilon Law (`n ≥ 2`, assuming `WallBoundEqCanonical n`):**
For every `0 < α < canonicalAnswer n`,
`rows 1 (kappaB α) (kappaB α + kappaB α) ↔ ω^α = α`. -/
theorem kappaB_rowOne_double_iff_epsilon_of_wallEqCanonical {n : ℕ} (hn : 2 ≤ n)
    (hW : WallBoundEqCanonical n) {α : O} (hα0 : 0 < α) (hα : α < canonicalAnswer n) :
    canon (· ≤ n) false 1
        (kappaB (canon (· ≤ n) false) (coreBoundN n) α)
        (kappaB (canon (· ≤ n) false) (coreBoundN n) α +
          kappaB (canon (· ≤ n) false) (coreBoundN n) α) ↔
      (ω : O) ^ α = α := by
  have hn1 : 1 ≤ n := by omega
  set rows := canon (· ≤ n) false
  set B := coreBoundN n
  have hR : presents (· ≤ n) false rows := presents_canon (· ≤ n) false
  have hL : Laws (rows 1) := rowsN_laws1 hR hn1
  have hB : AddIndecomp B := coreBoundN_add_indecomp hn1
  have hth : thetaB rows B = canonicalAnswer n :=
    thetaB_eq_canonicalAnswer_of_wallEqCanonical hn1 hW
  have hα_th : α < thetaB rows B := hth.symm ▸ hα
  constructor
  · intro hdbl
    have hle : kappaB rows B α + kappaB rows B α ≤ lhB rows B α :=
      (kappaB_spec hR hn1 hα_th).2.2 hdbl
    obtain ⟨γ, β, hα_dec, _⟩ := exists_add_opow_last α hα0
    have hlh_eq : lhB rows B α = kappaB rows B α + lhB rows B β := by
      rw [hα_dec]; exact lhB_add_opow_of_wallEqCanonical hn hW (hα_dec ▸ hα)
    rw [hlh_eq, add_le_add_iff_left] at hle
    have hβ_lt_α_false : ¬ β < α := fun hβα =>
      (lhB_lt_kappaB_of_lt hR hn1 hβα hα_th).not_ge hle
    have hα_le_β : α ≤ β := not_lt.1 hβ_lt_α_false
    have hpow_le : (ω : O) ^ β ≤ α := hα_dec ▸ le_add_self
    exact le_antisymm
      (((Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).2 hα_le_β).trans hpow_le)
      (Ordinal.right_le_opow α Ordinal.one_lt_omega0)
  · intro heps
    have hlh_eq : lhB rows B α = kappaB rows B α + lhB rows B α := by
      have := secondRecurrenceN_of_wallEqCanonical hn hW (heps.symm ▸ hα)
      rwa [heps] at this
    have hle : kappaB rows B α + kappaB rows B α ≤ lhB rows B α := by
      rw [hlh_eq]
      exact (add_le_add_iff_left _).2 (kappaB_le_lhB hR hn1)
    exact hL.between (kappaB_spec hR hn1 hα_th).2.1 le_self_add hle

/-- **Conditional Epsilon Fixed-Point of `canonicalAnswer n` (`n ≥ 2`):**
Assuming both `WallBoundEqCanonical n` and unbounded `≤₁`-reach of `coreBoundN n` across
`canonicalRange n` (both proved unconditionally for `n = 2`), `canonicalAnswer n` is an
epsilon number: `ω ^ (canonicalAnswer n) = canonicalAnswer n`. -/
theorem canonicalAnswerN_epsilon_of_wallEqCanonical {n : ℕ} (hn : 2 ≤ n)
    (hW : WallBoundEqCanonical n)
    (hreachB : ∀ v ∈ canonicalRange n,
      canon (· ≤ n) false 1 (coreBoundN n) (coreBoundN n + v + 1)) :
    (ω : O) ^ (canonicalAnswer n) = canonicalAnswer n := by
  have hn1 : 1 ≤ n := by omega
  set rows := canon (· ≤ n) false
  set B := coreBoundN n
  have hR : presents (· ≤ n) false rows := presents_canon (· ≤ n) false
  have hL : Laws (rows 1) := rowsN_laws1 hR hn1
  have hB : AddIndecomp B := coreBoundN_add_indecomp hn1
  have hth : thetaB rows B = canonicalAnswer n :=
    thetaB_eq_canonicalAnswer_of_wallEqCanonical hn1 hW
  have hca_ind : AddIndecomp (canonicalAnswer n) := canonicalAnswer_add_indecomp hn1
  refine le_antisymm ?_ (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
  have h1_lt_ca : (1 : O) < canonicalAnswer n := by
    rw [← hth]
    have h1_lt_B : (1 : O) < B := by
      have hB1 : coreBoundN 1 < B :=
        LogicUnity.CrossRepo.RnGeneralCoreHierarchy.coreBoundN_strictMono le_rfl (by omega)
      rw [coreBoundN_one_eq_eps0] at hB1
      exact (Ordinal.lt_epsilon_zero.2 ⟨2, by simp [Ordinal.one_lt_omega0]⟩).trans hB1
    obtain ⟨α1, hα1, hα1eq⟩ := exists_index_of_mem_wallsBelow (rows := rows) (B := B)
      ⟨h1_lt_B, hardWallN_one hn1⟩
    have hα1_pos : 0 < α1 := by
      rcases eq_zero_or_pos α1 with rfl | hpos
      · rw [lhB_zero hR hn1 hB.1] at hα1eq; exact False.elim (zero_ne_one hα1eq)
      · exact hpos
    exact (Order.one_le_iff_pos.2 hα1_pos).trans_lt hα1
  have hlim : IsSuccLimit (canonicalAnswer n) := by
    refine ⟨not_isMin_iff.2 ⟨0, hca_ind.1⟩, fun b hb => ?_⟩
    have h1 : b + 1 < canonicalAnswer n := by
      calc b + 1 < b + canonicalAnswer n := (add_lt_add_iff_left b).2 h1_lt_ca
        _ = canonicalAnswer n := hca_ind.2 b hb.lt
    exact hb.2 (lt_add_one b) h1
  refine (Order.isNormal_iff.1
    (Ordinal.isNormal_opow Ordinal.one_lt_omega0)).2 _ hlim _ fun β hβ => ?_
  by_contra hgt
  have hle_pow : canonicalAnswer n ≤ (ω : O) ^ β := (not_le.1 hgt).le
  have hβ_th : β < thetaB rows B := hth.symm ▸ hβ
  rcases eq_zero_or_pos β with rfl | hβpos
  · rw [Ordinal.opow_zero] at hle_pow
    exact h1_lt_ca.not_ge hle_pow
  · have hlhβ_mem : lhB rows B β ∈ canonicalRange n :=
      hW _ (lhB_lt_B hβ_th) (lhB_wall hβ_th)
    have hlhβ_pos : 0 < lhB rows B β := by
      rw [← lhB_zero hR hn1 hB.1]; exact lhB_strictMono hβpos hβ_th
    obtain ⟨κ', _, H', hH'_ltB, hκ'_min, hH'_lh, hβ_le_sub⟩ :=
      exists_smaller_component_ge_canonicalN hn (coreBoundN_min1 hn1) le_rfl
        hlhβ_mem hlhβ_pos (hreachB _ hlhβ_mem)
    obtain ⟨δ, hδ_lt, hδ_eq⟩ := exists_index_of_mem_wallsBelow (rows := rows) (B := B)
      ⟨hH'_ltB, wall_of_isLh hL hκ'_min hH'_lh⟩
    have hκ'_eq : κ' = kappaB rows B δ := by
      unfold kappaB; rw [hδ_eq]
      exact (root_eq_of_isLh hL hκ'_min hH'_lh).symm
    rcases eq_zero_or_pos δ with rfl | hδpos
    · rw [lhB_zero hR hn1 hB.1] at hδ_eq
      rw [← hδ_eq, Ordinal.zero_sub] at hβ_le_sub
      exact hlhβ_pos.not_ge hβ_le_sub
    · obtain ⟨γ, α, hδ_dec, _⟩ := exists_add_opow_last δ hδpos
      have hα_lt_β : α < β := by
        have hpowα_le : (ω : O) ^ α ≤ δ := hδ_dec ▸ le_add_self
        have hδ_ca : δ < canonicalAnswer n := hth ▸ hδ_lt
        exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1
          ((hpowα_le.trans_lt hδ_ca).trans_le hle_pow)
      have hsub_eq : H' - κ' = lhB rows B α := by
        rw [← hδ_eq, hκ'_eq, hδ_dec,
          lhB_add_opow_of_wallEqCanonical hn hW (hδ_dec ▸ (hth ▸ hδ_lt)),
          Ordinal.add_sub_cancel]
      rw [hsub_eq] at hβ_le_sub
      exact (lhB_strictMono hα_lt_β hβ_th).not_ge hβ_le_sub

end SecondRecurrenceAndEpsilonBridge


/-! ## 6. Concrete `R1Calculator` `< ε₀` Verification (`by decide`) -/

section R1CalculatorChecksN

open R1Calculator

private def mOne : ONote := .oadd .zero 1 .zero
private def mTwo : ONote := .oadd .zero 2 .zero
private def mThree : ONote := .oadd .zero 3 .zero
private def mFour : ONote := .oadd .zero 4 .zero
private def mFive : ONote := .oadd .zero 5 .zero
private def mOmega : ONote := .oadd mOne 1 .zero
private def mOmegaP2 : ONote := .oadd mOne 1 mTwo
private def mOmegaP3 : ONote := .oadd mOne 1 mThree
private def mOmegaP4 : ONote := .oadd mOne 1 mFour
private def mOmegaSq : ONote := .oadd mTwo 1 .zero
private def mOmegaSqPlusOmega : ONote := .oadd mTwo 1 mOmega
private def mOmegaSqPlusOmegaP2 : ONote := .oadd mTwo 1 mOmegaP2
private def mOmegaSqPlusOmegaP3 : ONote := .oadd mTwo 1 mOmegaP3
private def mOmegaCube : ONote := .oadd mThree 1 .zero
private def mOmegaCubePlusOmegaSq : ONote := .oadd mThree 1 mOmegaSq
private def mOmegaCubePlusOmegaSqP2 : ONote := .oadd mThree 1 (.oadd mTwo 1 mTwo)
private def mOmegaCubePlusOmegaSqP3 : ONote := .oadd mThree 1 (.oadd mTwo 1 mThree)
private def mOmegaFour : ONote := .oadd mFour 1 .zero
private def mOmegaFourP4 : ONote := .oadd mFour 1 mFour
private def mOmegaFourP5 : ONote := .oadd mFour 1 mFive
private def mOmegaPowOmegaP2 : ONote := .oadd mOmegaP2 1 .zero
private def mOmegaPowOmegaP2End : ONote := .oadd mOmegaP2 1 mOmegaP3
private def mOmegaPowOmegaP2Over : ONote := .oadd mOmegaP2 1 mOmegaP4
private def mOmegaPowOmegaSqPlusOmega : ONote := .oadd mOmegaSqPlusOmega 1 .zero
private def mOmegaPowOmegaSqPlusOmegaEnd : ONote :=
  .oadd mOmegaSqPlusOmega 1 mOmegaSqPlusOmegaP2
private def mOmegaPowOmegaSqPlusOmegaOver : ONote :=
  .oadd mOmegaSqPlusOmega 1 mOmegaSqPlusOmegaP3

/-- `lh(ω⁴) = ω⁴ + 4` (`lhB(ω⁴) = kappaB(ω⁴) + lhB(4)` in `canon (· ≤ n) false` for all `n ≥ 1`). -/
theorem r1calcN_omegaFour :
    endpoint mOmegaFour = mOmegaFourP4 ∧
    intervalCheck ⟨mOmegaFour, by decide⟩ ⟨mOmegaFourP4, by decide⟩ = true ∧
    intervalCheck ⟨mOmegaFour, by decide⟩ ⟨mOmegaFourP5, by decide⟩ = false := by decide

/-- `lh(ω³ + ω²) = ω³ + ω² + 2` (Corollary 7.3 with `γ = ω³`, `β = 2`, `lhB(2) = 2`). -/
theorem r1calcN_omegaCubePlusOmegaSq :
    endpoint mOmegaCubePlusOmegaSq = mOmegaCubePlusOmegaSqP2 ∧
    intervalCheck ⟨mOmegaCubePlusOmegaSq, by decide⟩ ⟨mOmegaCubePlusOmegaSqP2, by decide⟩ = true ∧
    intervalCheck ⟨mOmegaCubePlusOmegaSq, by decide⟩ ⟨mOmegaCubePlusOmegaSqP3, by decide⟩ = false := by
  decide

/-- `lh(ω^(ω + 2)) = ω^(ω + 2) + ω + 3` (`β = ω + 2`, `lhB(ω + 2) = ω + 3`). -/
theorem r1calcN_omegaPowOmegaP2 :
    endpoint mOmegaPowOmegaP2 = mOmegaPowOmegaP2End ∧
    intervalCheck ⟨mOmegaPowOmegaP2, by decide⟩ ⟨mOmegaPowOmegaP2End, by decide⟩ = true ∧
    intervalCheck ⟨mOmegaPowOmegaP2, by decide⟩ ⟨mOmegaPowOmegaP2Over, by decide⟩ = false := by
  decide

/-- `lh(ω^(ω² + ω)) = ω^(ω² + ω) + ω² + ω + 2` (`β = ω² + ω`, `lhB(ω² + ω) = ω² + ω + 1`?
Wait: let `by decide` certify `endpoint(ω^(ω² + ω))`!). -/
theorem r1calcN_omegaPowOmegaSqPlusOmega :
    endpoint mOmegaPowOmegaSqPlusOmega =
      .oadd mOmegaSqPlusOmega 1 (.oadd mTwo 1 (.oadd mOne 1 mOne)) ∧
    intervalCheck ⟨mOmegaPowOmegaSqPlusOmega, by decide⟩
      ⟨.oadd mOmegaSqPlusOmega 1 (.oadd mTwo 1 (.oadd mOne 1 mOne)), by decide⟩ = true ∧
    intervalCheck ⟨mOmegaPowOmegaSqPlusOmega, by decide⟩
      ⟨mOmegaPowOmegaSqPlusOmegaEnd, by decide⟩ = false := by
  decide

end R1CalculatorChecksN

end LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence

#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.sigma_and_or
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.sigma_disj_list
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.mainStructuralLemmaN
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.hardWall_shiftN
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.min1_shiftN_iff
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.wall_add
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.not_wall_of_limitOfWallsN
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.wall_sub_of_isLh_noRow2AcrossN
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.wall_sub_of_min1_isLhN
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.firstRecurrenceN_iso
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.kappaB_add_indecomp_iff
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.lhB_sub_kappaB_strictMono_of_addIndecomp
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.kappaB_add_lhB_le_lhB_opow
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.canonicalValue_hardWall
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.canonicalRange_add_closed
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.coreBoundN_add_indecomp
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.canonicalAnswer_add_indecomp
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.coreBoundN_min1
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.coreBoundN_not_wall
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.exists_smaller_component_ge_canonicalN
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.secondRecurrenceN_of_mem_canonicalRange_below
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.thetaB_eq_canonicalAnswer_of_wallEqCanonical
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.secondRecurrenceN_of_wallEqCanonical
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.lhB_add_opow_of_wallEqCanonical
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.kappaB_rowOne_double_iff_epsilon_of_wallEqCanonical
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.canonicalAnswerN_epsilon_of_wallEqCanonical
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.r1calcN_omegaFour
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.r1calcN_omegaCubePlusOmegaSq
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.r1calcN_omegaPowOmegaP2
#print axioms LogicUnity.CrossRepo.RnGeneralCarlsonRecurrence.r1calcN_omegaPowOmegaSqPlusOmega
