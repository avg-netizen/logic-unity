import LogicUnity.Lanes.FableC1.Pumping

/-!
# LogicUnity.Lanes.FableC1.TheoremN

Theorem N (LU-C-T7) in arbitrary dimension, reduced to a derivation certificate.

A *pumping certificate* for dimension `d` is a derivation in `𝒯`

  `p · uⁿ · q  →⁺  p · u^(n+c) · q`

that applies every one of the eleven rules, with `n ≥ d − 1` and `1, …, d − 1 ∣ c`
(`PumpCert d`).  Here `p`, `u`, `q` are arbitrary words; in the intended use `p` starts
with `◁`, `q` ends with `▷`, and `u` is a single symbol, but nothing in the argument
needs that.

* `theoremN_of_pumpCert` — `PumpCert d → TheoremN d`: given a pumping certificate, no
  matrix interpretation of dimension `d` with natural entries and first diagonal entries
  at least 1 orients all rules weakly and any rule strictly.  The proof is
  `pumping_real` (LU-C-L5) applied to the matrix of the word `u`, then the potential
  argument of `no_strict_of_cert`.
* `no_strict_of_pump_cert` — the same for a replayed path (`runDerivation`), the form in
  which certificates are stored.
* `PumpCert.mono` — a certificate for dimension `d` is one for every smaller dimension.
* `dim3_natural'`, `dim2_natural'` — the statements of `dim3_natural` and `dim2_natural`
  re-derived from the general reduction and the existing certificates `cert31`
  (`◁t1²▷ →⁺ ◁t1⁴▷`, `u = 1`, `n = c = 2`) and `cert47` (`◁2(02)▷ →⁺ ◁2(02)²▷`,
  `u = 02`, `n = c = 1`).
-/

namespace LogicUnity.Lanes.FableC1

open LogicUnity.TrackC Matrix

/-- The word `u` repeated `n` times. -/
def wpow (u : List Sym) : ℕ → List Sym
  | 0 => []
  | n + 1 => u ++ wpow u n

variable {d : ℕ}

theorem eval_wpow (I : MatrixInterp d) (u : List Sym) (n : ℕ) :
    I.eval (wpow u n) = I.eval u ^ n := by
  induction n with
  | zero => simp [wpow, MatrixInterp.eval]
  | succ n ih => rw [wpow, I.eval_append, ih, pow_succ']

/-- The matrix of a word under a natural interpretation has natural entries. -/
theorem eval_natural (I : MatrixInterp d) (hnat : I.IsNatural) (w : List Sym) :
    ∀ i j, ∃ k : ℕ, I.eval w i j = (k : ℝ) := by
  induction w with
  | nil =>
    intro i j
    by_cases h : i = j
    · exact ⟨1, by rw [MatrixInterp.eval, Matrix.one_apply, if_pos h, Nat.cast_one]⟩
    · exact ⟨0, by rw [MatrixInterp.eval, Matrix.one_apply, if_neg h, Nat.cast_zero]⟩
  | cons σ w ih => exact natural_mul (hnat σ) ih

/-- The pumping step: under a natural interpretation of dimension `d`, the corner entry
of `p uⁿ q` is at most that of `p u^(n+c) q`. -/
theorem pump_corner (I : MatrixInterp d) (hnat : I.IsNatural) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (p u q : List Sym) {n c : ℕ} (hn : d - 1 ≤ n) (hc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c) :
    MatGE (I.eval (p ++ wpow u (n + c) ++ q)) (I.eval (p ++ wpow u n ++ q)) := by
  have hblock : MatGE (I.eval (wpow u (n + c))) (I.eval (wpow u n)) := by
    rw [eval_wpow, eval_wpow]
    exact pumping_real (eval_natural I hnat u) (I.eval_first h00 u) (I.eval_bottom u) hc hn
  rw [I.eval_append, I.eval_append, I.eval_append, I.eval_append]
  exact matGE_mul (matGE_mul (matGE_refl _) hblock (I.eval_nonneg _) (I.eval_nonneg _))
    (matGE_refl _) (fun i j => by rw [← I.eval_append]; exact I.eval_nonneg _ i j)
    (I.eval_nonneg _)

/-- A derivation from `s` to `e` that applies every rule of `𝒯`. -/
def UsesAllRules (s e : List Sym) : Prop :=
  ∀ r : Rule, ∃ m₁ m₂, Rewrites s m₁ ∧ Step r m₁ m₂ ∧ Rewrites m₂ e

/-- A pumping certificate for dimension `d`: a derivation `p uⁿ q →⁺ p u^(n+c) q` that
applies every rule, with `n ≥ d − 1` and `1, …, d − 1 ∣ c`. -/
def PumpCert (d : ℕ) : Prop :=
  ∃ (p u q : List Sym) (n c : ℕ), d - 1 ≤ n ∧ (∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c) ∧
    UsesAllRules (p ++ wpow u n ++ q) (p ++ wpow u (n + c) ++ q)

/-- Theorem N (LU-C-T7) in dimension `d`. -/
def TheoremN (d : ℕ) : Prop :=
  ∀ I : MatrixInterp d, I.IsNatural → (∀ σ, 1 ≤ I.mat σ 0 0) → I.WeaklyOrients →
    ∀ r : Rule, ¬ I.StrictlyOrients r

/-- **The general reduction.**  A pumping certificate for dimension `d` proves Theorem N
in dimension `d`. -/
theorem theoremN_of_pumpCert (h : PumpCert d) : TheoremN d := by
  obtain ⟨p, u, q, n, c, hn, hc, huse⟩ := h
  intro I hnat h00 hw r hs
  obtain ⟨m₁, m₂, h1, h2, h3⟩ := huse r
  have a1 := I.rewrites_matGE hw h1 0 (Fin.last d)
  have a2 := I.step_strict hw h00 hs h2
  have a3 := I.rewrites_matGE hw h3 0 (Fin.last d)
  have a4 := pump_corner I hnat h00 p u q hn hc 0 (Fin.last d)
  linarith

/-- A certificate for dimension `d` is a certificate for every smaller dimension. -/
theorem PumpCert.mono {d d' : ℕ} (hd : d' ≤ d) (h : PumpCert d) : PumpCert d' := by
  obtain ⟨p, u, q, n, c, hn, hc, huse⟩ := h
  exact ⟨p, u, q, n, c, by omega, fun ℓ h1 h2 => hc ℓ h1 (by omega), huse⟩

/-- A replayed path that applies every rule gives `UsesAllRules`. -/
theorem usesAllRules_of_run (path : List (Rule × ℕ)) (s e : List Sym)
    (hrun : runDerivation path s = some e) (pos : Rule → ℕ) (hmem : ∀ r, (r, pos r) ∈ path) :
    UsesAllRules s e :=
  fun r => runDerivation_uses path s e r (pos r) hrun (hmem r)

/-- A replayed pumping certificate, as a `PumpCert`. -/
theorem pumpCert_of_run (p u q : List Sym) (n c : ℕ) (hn : d - 1 ≤ n)
    (hc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c) (path : List (Rule × ℕ))
    (hrun : runDerivation path (p ++ wpow u n ++ q) = some (p ++ wpow u (n + c) ++ q))
    (pos : Rule → ℕ) (hmem : ∀ r, (r, pos r) ∈ path) : PumpCert d :=
  ⟨p, u, q, n, c, hn, hc, usesAllRules_of_run path _ _ hrun pos hmem⟩

/-- **The general reduction, in the form certificates are stored.**  If a replayed path
derives `p u^(n+c) q` from `p uⁿ q` and applies every rule, with `n ≥ d − 1` and
`1, …, d − 1 ∣ c`, then no natural interpretation of dimension `d` with first diagonal
entries at least 1 orients all rules weakly and any rule strictly. -/
theorem no_strict_of_pump_cert (I : MatrixInterp d) (hnat : I.IsNatural)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (hw : I.WeaklyOrients)
    (p u q : List Sym) (n c : ℕ) (hn : d - 1 ≤ n) (hc : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ d - 1 → ℓ ∣ c)
    (path : List (Rule × ℕ))
    (hrun : runDerivation path (p ++ wpow u n ++ q) = some (p ++ wpow u (n + c) ++ q))
    (pos : Rule → ℕ) (hmem : ∀ r, (r, pos r) ∈ path) : ∀ r : Rule, ¬ I.StrictlyOrients r :=
  theoremN_of_pumpCert (pumpCert_of_run p u q n c hn hc path hrun pos hmem) I hnat h00 hw

/-! ### The existing certificates, read as pumping certificates -/

/-- `cert31 : ◁t1²▷ →⁺ ◁t1⁴▷` is a pumping certificate for dimension 3
(`u = 1`, `n = 2`, `c = 2`). -/
theorem pumpCert_three : PumpCert 3 :=
  pumpCert_of_run [.lmark, .t] [.d1] [.rmark] 2 2 (by decide)
    (fun ℓ h1 h2 => by
      have h3 : ℓ ≤ 2 := h2
      interval_cases ℓ <;> decide)
    cert31 cert31_runs cert31Pos cert31_mem

/-- `cert47 : ◁2(02)▷ →⁺ ◁2(02)²▷` is a pumping certificate for dimension 2
(`u = 02`, `n = 1`, `c = 1`). -/
theorem pumpCert_two : PumpCert 2 :=
  pumpCert_of_run [.lmark, .d2] [.d0, .d2] [.rmark] 1 1 (by decide)
    (fun ℓ h1 h2 => by
      have h3 : ℓ ≤ 1 := h2
      interval_cases ℓ; decide)
    cert47 cert47_runs cert47Pos cert47_mem

theorem theoremN_three : TheoremN 3 := theoremN_of_pumpCert pumpCert_three
theorem theoremN_two : TheoremN 2 := theoremN_of_pumpCert pumpCert_two
theorem theoremN_one : TheoremN 1 := theoremN_of_pumpCert (pumpCert_three.mono (by decide))
theorem theoremN_zero : TheoremN 0 := theoremN_of_pumpCert (pumpCert_three.mono (by decide))

/-- Theorem N for every dimension at most 3, from the one certificate `cert31`. -/
theorem theoremN_le_three {d : ℕ} (hd : d ≤ 3) : TheoremN d :=
  theoremN_of_pumpCert (pumpCert_three.mono hd)

/-- The statement of `dim3_natural`, re-derived from the general reduction. -/
theorem dim3_natural' (I : MatrixInterp 3) (hnat : I.IsNatural) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hw : I.WeaklyOrients) : ∀ r : Rule, ¬ I.StrictlyOrients r :=
  theoremN_three I hnat h00 hw

/-- The statement of `dim2_natural`, re-derived from the general reduction. -/
theorem dim2_natural' (I : MatrixInterp 2) (hnat : I.IsNatural) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0)
    (hw : I.WeaklyOrients) : ∀ r : Rule, ¬ I.StrictlyOrients r :=
  theoremN_two I hnat h00 hw

/-- Any pumping certificate for dimension 4 would settle dimension 4: this is the exact
shape a search has to hit (`n ≥ 3`, `1, 2, 3 ∣ c`, i.e. `6 ∣ c`). -/
theorem theoremN_four_of_run (p u q : List Sym) (n c : ℕ) (hn : 3 ≤ n) (hc : 6 ∣ c)
    (path : List (Rule × ℕ))
    (hrun : runDerivation path (p ++ wpow u n ++ q) = some (p ++ wpow u (n + c) ++ q))
    (pos : Rule → ℕ) (hmem : ∀ r, (r, pos r) ∈ path) : TheoremN 4 :=
  theoremN_of_pumpCert (pumpCert_of_run p u q n c hn
    (fun ℓ h1 h2 => by
      have h3 : ℓ ≤ 3 := h2
      interval_cases ℓ
      · exact one_dvd c
      · exact Dvd.dvd.trans (by decide) hc
      · exact Dvd.dvd.trans (by decide) hc)
    path hrun pos hmem)

end LogicUnity.Lanes.FableC1

#print axioms LogicUnity.Lanes.FableC1.pump_corner
#print axioms LogicUnity.Lanes.FableC1.theoremN_of_pumpCert
#print axioms LogicUnity.Lanes.FableC1.PumpCert.mono
#print axioms LogicUnity.Lanes.FableC1.no_strict_of_pump_cert
#print axioms LogicUnity.Lanes.FableC1.pumpCert_three
#print axioms LogicUnity.Lanes.FableC1.pumpCert_two
#print axioms LogicUnity.Lanes.FableC1.theoremN_le_three
#print axioms LogicUnity.Lanes.FableC1.dim3_natural'
#print axioms LogicUnity.Lanes.FableC1.dim2_natural'
#print axioms LogicUnity.Lanes.FableC1.theoremN_four_of_run
