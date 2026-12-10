import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic

/-!
# LogicUnity.TrackC.SystemT

Exact Lean 4 formalization of the Yolcu–Aaronson–Heule (2021/2023) 11-rule
mixed binary–ternary Collatz string rewriting system `𝒯`, matrix interpretations,
and universal Track C theorem targets (zero `sorry`).
-/

namespace LogicUnity.TrackC

/-- The 7-symbol alphabet of Yolcu–Aaronson–Heule's system `𝒯`:
digits `{0, 1, 2, f, t}` and end markers `{◁, ▷}`. -/
inductive Sym : Type
  | d0 | d1 | d2 | f | t | lmark | rmark
  deriving DecidableEq, Repr

/-- The 11 rules of `𝒯` (C-R02 §1). -/
inductive Rule : Type
  | fR | tR                       -- dynamic: f▷ → ▷, t▷ → 2▷
  | f0 | f1 | f2 | t0 | t1 | t2   -- auxiliary A
  | l0 | l1 | l2                  -- auxiliary B: ◁0→◁t, ◁1→◁ff, ◁2→◁ft
  deriving DecidableEq, Repr

def Rule.lhs : Rule → List Sym
  | .fR => [.f, .rmark]
  | .tR => [.t, .rmark]
  | .f0 => [.f, .d0]
  | .f1 => [.f, .d1]
  | .f2 => [.f, .d2]
  | .t0 => [.t, .d0]
  | .t1 => [.t, .d1]
  | .t2 => [.t, .d2]
  | .l0 => [.lmark, .d0]
  | .l1 => [.lmark, .d1]
  | .l2 => [.lmark, .d2]

def Rule.rhs : Rule → List Sym
  | .fR => [.rmark]
  | .tR => [.d2, .rmark]
  | .f0 => [.d0, .f]
  | .f1 => [.d0, .t]
  | .f2 => [.d1, .f]
  | .t0 => [.d1, .t]
  | .t1 => [.d2, .f]
  | .t2 => [.d2, .t]
  | .l0 => [.lmark, .t]
  | .l1 => [.lmark, .f, .f]
  | .l2 => [.lmark, .f, .t]

/-- Single rewrite step in `𝒯` applying rule `r` in context `(u, v)`. -/
def Step (r : Rule) (w₁ w₂ : List Sym) : Prop :=
  ∃ u v : List Sym, w₁ = u ++ r.lhs ++ v ∧ w₂ = u ++ r.rhs ++ v

/-- Multi-step derivation in `𝒯`. -/
inductive Rewrites : List Sym → List Sym → Prop
  | refl (w : List Sym) : Rewrites w w
  | step {r w₁ w₂ w₃} : Step r w₁ w₂ → Rewrites w₂ w₃ → Rewrites w₁ w₃

/-! ### Homogenized Matrix Interpretations of Dimension `d` -/

/-- A homogenized `(d + 1) × (d + 1)` non-negative real matrix interpretation
of `𝒯` (where `D_σ = [[M_σ, v_σ], [0, 1]]` with bottom row `(0,...,0,1)`). -/
structure MatrixInterp (d : ℕ) where
  mat : Sym → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ
  nonneg : ∀ σ i j, 0 ≤ mat σ i j
  bottom_row : ∀ σ j, mat σ (Fin.last d) j = if j = Fin.last d then 1 else 0

/-- Evaluate a word by matrix product. -/
def MatrixInterp.eval {d : ℕ} (I : MatrixInterp d) : List Sym → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ
  | [] => 1
  | σ :: w => I.mat σ * I.eval w

/-- Entrywise weak inequality `A ≥ B`. -/
def MatGE {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, B i j ≤ A i j

/-- Weak orientation of all 11 rules of `𝒯`. -/
def MatrixInterp.WeaklyOrients {d : ℕ} (I : MatrixInterp d) : Prop :=
  ∀ r : Rule, MatGE (I.eval r.lhs) (I.eval r.rhs)

/-- Strict decrease on rule `r` in the top-right potential entry `(0, last)`. -/
def MatrixInterp.StrictlyOrients {d : ℕ} (I : MatrixInterp d) (r : Rule) : Prop :=
  I.eval r.rhs 0 (Fin.last d) < I.eval r.lhs 0 (Fin.last d)

/-- Upper triangular interpretation. -/
def MatrixInterp.IsUpperTriangular {d : ℕ} (I : MatrixInterp d) : Prop :=
  ∀ σ (i j : Fin (d + 1)), j < i → I.mat σ i j = 0

/-- Unitriangular: upper triangular with 1s on the entire diagonal. -/
def MatrixInterp.IsUnitriangular {d : ℕ} (I : MatrixInterp d) : Prop :=
  I.IsUpperTriangular ∧ ∀ σ i, I.mat σ i i = 1

/-- `{0, 1}`-diagonal upper triangular (the polynomial-derivation-length class). -/
def MatrixInterp.IsTriangular01 {d : ℕ} (I : MatrixInterp d) : Prop :=
  I.IsUpperTriangular ∧
    (∀ σ, I.mat σ 0 0 = 1) ∧
    (∀ σ i, I.mat σ i i = 0 ∨ I.mat σ i i = 1)

/-! ### Universal Track C Theorem Targets (zero `sorry`) -/

/-- **Target `LU-C-T1` (Theorem P):** No digit-count potential in *any* poset
orients all rules of `𝒯` weakly and one strictly.

STATUS (C-R08): **false as stated** — `ProofsParikh.target_theoremP_false`. Equality can
fail in contexts too small for the Parikh cycle to run. The corrected statement (every
symbol at least 16 times in the context) is `ProofsParikh.theorem_P`. -/
def Target_TheoremP : Prop :=
  ∀ (P : Type) [PartialOrder P] (V : (Sym → ℕ) → P),
    (∀ r : Rule, ∀ ctx : Sym → ℕ,
      V (fun σ => ctx σ + r.rhs.count σ) ≤ V (fun σ => ctx σ + r.lhs.count σ)) →
    ∀ r : Rule, ∀ ctx : Sym → ℕ,
      V (fun σ => ctx σ + r.rhs.count σ) = V (fun σ => ctx σ + r.lhs.count σ)

/-- **Target `LU-C-T3` (Theorem U):** No unitriangular matrix interpretation of
*any* dimension `d` orients all rules of `𝒯` weakly and any rule strictly.

STATUS (C-R08): proved — `ProofsOrbit.target_theoremU`, as a corollary of
`ProofsOrbit.theorem_S`. -/
def Target_TheoremU : Prop :=
  ∀ (d : ℕ) (I : MatrixInterp d),
    I.IsUnitriangular → I.WeaklyOrients → ∀ r : Rule, ¬ I.StrictlyOrients r

/-- **Target `LU-C-AllTriangular01` (Open universal goal):**
No `{0, 1}`-diagonal upper-triangular matrix interpretation of *any* dimension `d`
orients all rules of `𝒯` weakly and any rule strictly. -/
def Target_AllTriangular01 : Prop :=
  ∀ (d : ℕ) (I : MatrixInterp d),
    I.IsTriangular01 → I.WeaklyOrients → ∀ r : Rule, ¬ I.StrictlyOrients r

/-- **Target `LU-C-Dim2General` (Open universal goal):**
No general (possibly non-triangular) integer/real dimension-2 matrix interpretation
with `I.mat σ 0 0 ≥ 1` orients all rules of `𝒯` weakly and any rule strictly.

STATUS (C-R08): open over the reals. Proved for natural-number entries
(`ProofsOrbit.dim2_natural`); the argument needs `A * A ≥ A` for the block `02`, which
fails when the second diagonal entry of `A` lies strictly between 0 and 1.

STATUS (C-R09): narrowed — `ProofsReal.dim2_real_residual`: a counterexample must have
middle diagonal entry below 1 for `f`, for `1` and for one of `0`, `2`, and both markers
must have a positive entry through the middle state.

STATUS (C-R10): **proved** — `ProofsDim2Real.target_dim2General`. -/
def Target_Dim2General : Prop :=
  ∀ (I : MatrixInterp 2),
    (∀ σ, 1 ≤ I.mat σ 0 0) → I.WeaklyOrients → ∀ r : Rule, ¬ I.StrictlyOrients r

end LogicUnity.TrackC
