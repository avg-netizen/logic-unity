import LogicUnity.CrossRepo.RoadPatMatHunRow

/-!
# Hunter's standard Bashicu matrices, with any number of rows, and those with at most N rows

Hunter (arXiv 2307.04606v3, Definition 1.1): an array has any number of rows; an expansion A[n] is G + B₀ + … + Bₙ "with all rows of zeroes at the bottom removed"; the set BMS is the closure of all (0…0)(1…1) with N rows, N ∈ ℕ (also N = 0, two columns without entries), under expansion.
* `Arr`: a number of rows and a matrix with this number of rows. `rows A`: the number of rows of A without the zero rows at the bottom. **`strip A`**: A without these rows. The matrix without columns has 0 rows.
* **`Hun`**: Hunter's set, by his clauses: `Hun.seed N` and `Hun.expand n`, with `expand` of `RoadPatMatDef` (its ancestors are Hunter's by `anc_iff_transGen`), followed by `strip`. **`HLt`**: reached by one or more such expansions, his order.
* **`hun_iff`**: X is in Hunter's set iff it is standard in the sense of `Std` for its own number of rows and has no zero row at the bottom. **`std_iff_hun`**: a matrix with N rows is in `Std N` iff `strip` of it is in Hunter's set.
* **`hun_rows`**: the members of Hunter's set with at most N rows are exactly the `strip A` for A in `Std N`; `strip_inj`: A is unique. **`hlt_strip`**: on matrices with N rows, `HLt` between the stripped matrices is `Lt`.
* **`hun_le_iff`**: a member has at most N rows iff it is below (0…0)(1…1) with N + 1 rows.
-/

namespace LogicUnity.CrossRepo.PatMat

open Relation
variable {N M K n m k p : ℕ}

/-- A number of rows, and a matrix with this number of rows. -/
abbrev Arr : Type := Σ N : ℕ, Mx N
theorem arr_ext {X Y : Arr} (h : X.1 = Y.1) (s : Sm X.2 Y.2) : X = Y := by
  obtain ⟨N, A⟩ := X; obtain ⟨M, B⟩ := Y
  obtain rfl : N = M := h
  rw [show A = B from eq_of_sm s]

theorem rows_ex (A : Mx N) : ∃ h, ∀ p m, h ≤ m → ent A p m = 0 := ⟨N, fun p _ l => ent_out A l p⟩
open Classical in
/-- The number of rows without the zero rows at the bottom. -/
noncomputable def rows (A : Mx N) : ℕ := Nat.find (rows_ex A)
theorem rows_zero (A : Mx N) (p : ℕ) (h : rows A ≤ m) : ent A p m = 0 := by classical exact Nat.find_spec (rows_ex A) p m h
theorem rows_le_iff {A : Mx N} : rows A ≤ K ↔ ∀ p m, K ≤ m → ent A p m = 0 := by
  classical exact ⟨fun h p m l => rows_zero A p (h.trans l), fun h => Nat.find_min' (rows_ex A) h⟩
theorem rows_le (A : Mx N) : rows A ≤ N := rows_le_iff.mpr fun p _ l => ent_out A l p
theorem rows_sm {A : Mx N} {B : Mx M} (h : Sm A B) : rows A = rows B :=
  le_antisymm (rows_le_iff.mpr fun p _ l => (h.2 p _).trans (rows_zero B p l)) (rows_le_iff.mpr fun p _ l => (h.2 p _).symm.trans (rows_zero A p l))
/-- **A without the zero rows at the bottom.** -/
noncomputable def strip (A : Mx N) : Arr := ⟨rows A, rs (rows A) A⟩
theorem strip_sm (A : Mx N) : Sm (strip A).2 A := rs_sm A fun p _ l => rows_zero A p l
theorem strip_eq {A : Mx N} {B : Mx M} : strip A = strip B ↔ Sm A B := by
  refine ⟨fun h => ?_, fun h => arr_ext (rows_sm h) ((strip_sm A).trans (h.trans (strip_sm B).symm))⟩
  have a := (strip_sm A).symm
  rw [h] at a; exact a.trans (strip_sm B)
theorem strip_inj {A B : Mx N} (h : strip A = strip B) : A = B := eq_of_sm (strip_eq.mp h)
theorem strip_strip (A : Mx N) : strip (strip A).2 = strip A := strip_eq.mpr (strip_sm A)

/-- (0…0)(1…1) with N rows. -/
def seed (N : ℕ) : Mx N := [fun _ => 0, fun _ => 1]
theorem seed_eq (N : ℕ) : seed N = chain N 1 := rfl
/-- **Hunter's set of standard matrices.** -/
inductive Hun : Arr → Prop
  | seed (N : ℕ) : Hun ⟨N, seed N⟩
  | expand {X : Arr} (n : ℕ) : Hun X → Hun (strip (expand X.2 n))
/-- X is an expansion of Y. -/
def HRed (X Y : Arr) : Prop := Y.2 ≠ [] ∧ ∃ n, X = strip (expand Y.2 n)
/-- **Hunter's order**: X is reached from Y by one or more expansions. -/
def HLt : Arr → Arr → Prop := TransGen HRed

theorem strip_seed (N : ℕ) : strip (seed N) = ⟨N, seed N⟩ := by
  have r : rows (seed N) = N := by
    refine le_antisymm (rows_le _) (not_lt.mp fun h => ?_)
    have := rows_zero (seed N) 1 (m := N - 1) (by omega)
    rw [seed_eq, ent_chain, if_pos ⟨le_rfl, by omega⟩] at this; omega
  exact arr_ext r (strip_sm _)
/-- A member of Hunter's set has no zero row at the bottom. -/
theorem Hun.strip {X : Arr} (h : Hun X) : strip X.2 = X := by
  cases h with
  | seed N => exact strip_seed N
  | expand n _ => exact strip_strip _
theorem Hun.std {X : Arr} (h : Hun X) : Std X.1 X.2 := by
  induction h with
  | seed N => exact .chain 1
  | expand n _ ih => exact (std_sm (strip_sm _)).mpr (ih.expand n)
theorem Std.hun {A : Mx N} (h : Std N A) : Hun (strip A) := by
  induction h with
  | chain k => rw [← strip_eq.mpr (seed_expand N k)]; exact .expand k (.seed (N + 1))
  | @expand A n _ ih => rw [← strip_eq.mpr (expand_sm (strip_sm A) n)]; exact .expand n ih
/-- **Hunter's set are the standard matrices of `Std` without a zero row at the bottom.** -/
theorem hun_iff {X : Arr} : Hun X ↔ Std X.1 X.2 ∧ strip X.2 = X := ⟨fun h => ⟨h.std, h.strip⟩, fun h => h.2 ▸ h.1.hun⟩
/-- **A matrix with N rows is in `Std N` iff it is, without its zero rows at the bottom, in Hunter's set.** -/
theorem std_iff_hun {A : Mx N} : Std N A ↔ Hun (strip A) := ⟨Std.hun, fun h => (std_sm (strip_sm A)).mp h.std⟩
/-- **The members of Hunter's set with at most N rows are the matrices of `Std N`**, without zero rows at the bottom. -/
theorem hun_rows {X : Arr} : Hun X ∧ X.1 ≤ N ↔ ∃ A : Mx N, Std N A ∧ strip A = X := by
  constructor
  · rintro ⟨h, l⟩
    have s := rs_up X.2 l
    exact ⟨_, (std_sm s).mpr h.std, (strip_eq.mpr s).trans h.strip⟩
  · rintro ⟨A, h, rfl⟩
    exact ⟨h.hun, rows_le A⟩

/-! ### The order -/

theorem hred_strip {A B : Mx N} (h : Red A B) : HRed (strip A) (strip B) := by
  obtain ⟨h1, n, rfl⟩ := h
  exact ⟨(strip_sm B).symm.ne h1, n, strip_eq.mpr (expand_sm (strip_sm B).symm n)⟩
theorem hred_back {X : Arr} {B : Mx N} (h : HRed X (strip B)) : ∃ A, Red A B ∧ strip A = X := by
  obtain ⟨h1, n, rfl⟩ := h
  exact ⟨_, ⟨(strip_sm B).ne h1, n, rfl⟩, strip_eq.mpr (expand_sm (strip_sm B).symm n)⟩
/-- What is below a stripped matrix with N rows is a stripped matrix with N rows. -/
theorem hlt_back {X Y : Arr} (h : HLt X Y) : ∀ {B : Mx N}, strip B = Y → ∃ A, Lt A B ∧ strip A = X := by
  induction h with
  | single h => rintro B rfl; obtain ⟨A, h1, h2⟩ := hred_back h; exact ⟨A, .single h1, h2⟩
  | tail _ h ih =>
    rintro B rfl
    obtain ⟨C, h1, h2⟩ := hred_back h
    obtain ⟨A, h3, h4⟩ := ih h2
    exact ⟨A, TransGen.tail h3 h1, h4⟩
/-- **On matrices with N rows, Hunter's order is `Lt`.** -/
theorem hlt_strip {A B : Mx N} : HLt (strip A) (strip B) ↔ Lt A B := by
  refine ⟨fun h => ?_, fun h => TransGen.lift strip (fun _ _ => hred_strip) h⟩
  obtain ⟨A', h1, h2⟩ := hlt_back h rfl
  rwa [strip_inj h2] at h1
/-- **A member of Hunter's set has at most N rows iff it is below (0…0)(1…1) with N + 1 rows.** -/
theorem hun_le_iff {X : Arr} (h : Hun X) : X.1 ≤ N ↔ HLt X ⟨N + 1, seed (N + 1)⟩ := by
  constructor
  · intro l
    have s := rs_up X.2 (show X.1 ≤ N + 1 by omega)
    have := hlt_strip.mpr (std_zero_row ((std_sm s).mpr h.std) fun p => by rw [s.2]; exact ent_out X.2 l p).1
    rwa [strip_eq.mpr s, h.strip, ← seed_eq, strip_seed] at this
  · intro l
    obtain ⟨A, h1, rfl⟩ := hlt_back l (strip_seed (N + 1))
    obtain ⟨Y, h2, -, n, rfl⟩ := TransGen.tail'_iff.mp h1
    obtain ⟨B, -, h4⟩ := Le.sm h2 (seed_expand N n)
    show rows A ≤ N
    rw [rows_sm h4]; exact rows_le B

end LogicUnity.CrossRepo.PatMat
