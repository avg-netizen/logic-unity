import LogicUnity.CrossRepo.RnUpperWitnessBase

/-!
# A Σ₂ back-and-forth that respects the row-two pairs below: `E·ω <₂ E·(ω+1)`

Lane: claudep, upper witness (U₁).  Draft: `notes/drafts/I1-RN-UPPER-WITNESS-draft.md`.
Setting: `presents (· ≤ 2) false rows` alone.

`RnFirstPairWitness.pure_sigma2` proved `ε₀·ω <₂ ε₀·(ω+1)` by a back-and-forth that used
row two being *diagonal* below `ε₀·(ω+1)`.  Here the back-and-forth is generalized to an
arbitrary block length `E`, with **no hypothesis on row two at all**: every row-two atom the
moves can touch sits next to a far-reaching root, and below `ε_(ω^m)` the level bound of
A-R1082 makes all of them false (`RnUpperWitnessBase`).  What remains are row-one reach
facts of the block roots (`Roots`):

* every `E·k` (`k ≥ 1`) reaches every `E·k + c`, `c < E`;
* `E·ω` reaches every `E·ω + c`, `c < E`.

**`pair_of_roots`**: `Roots rows E`, `E` a limit, `E·ω < ε_(ω^m)` (`m ≥ 1`) ⇒
`rows 2 (E·ω) (E·ω + E)`.

The forward direction moves the top block `[E·ω, E·ω + E)` to a block `[E·M, E·M + E)`
above all lower points (`tail_sameType` with `blockIso_lt`); the backward direction first
reflects all points above `E·(M+1)` below it through `E·(M+1) ≤₁ …` (`reflect_type`, a
one-block Σ₁ reflection of a complete atomic diagram), then moves the block
`[E·M, E·M + E)` up to the top block.
-/

namespace LogicUnity.CrossRepo.RnUpperWitness

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnSharedExact
open LogicUnity.CrossRepo.RnFirstPairWitness (push sigma_two push_map push_y push_x push_v
  push_inner_x push_inner_v)
open scoped Ordinal

variable {rows : Rows}

/-! ### 1. Matrices and types -/

theorem inScope_mono {N N' : ℕ} (hN : N ≤ N') : ∀ p : Mx, p.inScope N → p.inScope N'
  | .eqn _ _, h => ⟨h.1.trans_le hN, h.2.trans_le hN⟩
  | .le _ _, h => ⟨h.1.trans_le hN, h.2.trans_le hN⟩
  | .row _ _ _, h => ⟨h.1.trans_le hN, h.2.trans_le hN⟩
  | .add _ _ _, h => ⟨h.1.trans_le hN, h.2.1.trans_le hN, h.2.2.trans_le hN⟩
  | .neg p, h => inScope_mono hN p h
  | .conj p q, h => ⟨inScope_mono hN p h.1, inScope_mono hN q h.2⟩

theorem sameType_symm {N : ℕ} {u w : ℕ → Ord} (h : SameType rows N u w) :
    SameType rows N w u := fun i hi j hj =>
  ⟨(h i hi j hj).1.symm, (h i hi j hj).2.1.symm, (h i hi j hj).2.2.symm⟩

theorem sameType_trans {N : ℕ} {u w z : ℕ → Ord} (h : SameType rows N u w)
    (h' : SameType rows N w z) : SameType rows N u z := fun i hi j hj =>
  ⟨(h i hi j hj).1.trans (h' i hi j hj).1, (h i hi j hj).2.1.trans (h' i hi j hj).2.1,
    (h i hi j hj).2.2.trans (h' i hi j hj).2.2⟩

/-- Equations `x_i = p_i` for the selected slots. -/
noncomputable def eqs (N : ℕ) (S : ℕ → Prop) : Mx :=
  conjL (((List.range N).filter fun i => decide (S i)).map fun i => Matrix.eqn i (N + i))

theorem eqs_scope {N : ℕ} (hN : 0 < N) (S : ℕ → Prop) : (eqs N S).inScope (N + N) := by
  apply conjL_scope (by omega)
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  have := List.mem_range.1 (List.mem_filter.1 hi).1
  exact ⟨by omega, by omega⟩

theorem ev_eqs {N : ℕ} (S : ℕ → Prop) (u : ℕ → Ord) :
    ev rows (eqs N S) u ↔ ∀ i < N, S i → u i = u (N + i) := by
  rw [eqs, ev_conjL]
  constructor
  · intro h i hi hS
    exact h _ (List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 hi, by simpa using hS⟩, rfl⟩)
  · intro h p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
    obtain ⟨hi1, hi2⟩ := List.mem_filter.1 hi
    exact h i (List.mem_range.1 hi1) (by simpa using hi2)

/-- **Σ₁ reflection of a complete atomic diagram.** If `d ≤₁ T`, any `N` points below `T`
have a copy below `d` of the same atomic type that fixes the points already below `d`. -/
theorem reflect_type (hR : presents (· ≤ 2) false rows) {d T : Ord} (hd : 0 < d)
    (h : rows 1 d T) {N : ℕ} (hN : 0 < N) (W : ℕ → Ord) (hW : ∀ i < N, W i < T) :
    ∃ z : ℕ → Ord, (∀ i < N, z i < d) ∧ SameType rows N W z ∧ ∀ i < N, W i < d → z i = W i := by
  let p : ℕ → Ord := fun i => if W i < d then W i else 0
  have hp : ∀ i < N, p i < d := by
    intro i _
    by_cases h' : W i < d
    · simp only [p, if_pos h']; exact h'
    · simp only [p, if_neg h']; exact hd
  let φ : Mx := .conj (diag (tbl rows N W)) (eqs N fun i => W i < d)
  have hφ : φ.inScope ([N].sum + N) := by
    simp only [List.sum_cons, List.sum_nil, add_zero]
    exact ⟨inScope_mono (by omega) _ (diag_scope hN _), eqs_scope hN _⟩
  have key := ((hR.2 1 one_pos (show (1 : ℕ) ≤ 2 by decide) d T).1 h).2 [N] (by simp) N
    (.neg φ) hφ p hp
  have hT : sigma rows (· ≤ 2) false T (.neg φ) [N] p := by
    refine ⟨fun i => W i, fun i => hW i i.isLt, ?_⟩
    simp only [sigma, Matrix.eval, not_not]
    refine ⟨?_, ?_⟩
    · change ev rows (diag (tbl rows N W)) _
      rw [ev_diag]
      funext i j
      simp [tbl, i.isLt, j.isLt]
    · change ev rows (eqs N fun i => W i < d) _
      rw [ev_eqs]
      intro i hi hS
      simp [hi, p, hS]
  obtain ⟨a, ha, hev⟩ := key.2 hT
  simp only [sigma, Matrix.eval, not_not] at hev
  obtain ⟨hdiag, heq⟩ := hev
  change ev rows (diag (tbl rows N W)) _ at hdiag
  change ev rows (eqs N fun i => W i < d) _ at heq
  rw [ev_diag] at hdiag
  rw [ev_eqs] at heq
  let z : ℕ → Ord := push N a p
  have hz : ∀ i (hi : i < N), z i = a ⟨i, hi⟩ := fun i hi => by simp [z, push, hi]
  refine ⟨z, fun i hi => by rw [hz i hi]; exact ha _, ?_, ?_⟩
  · exact sameType_symm (sameType_of_tbl hdiag)
  · intro i hi hS
    have := heq i hi hS
    rw [hz i hi]
    simpa [push, hi, p, hS] using this

/-- Bounds of a pushed environment. -/
theorem push_bound {k1 k2 n : ℕ} {β : Ord} (y : Fin k2 → Ord) (x : Fin k1 → Ord)
    (v : ℕ → Ord) (hy : ∀ t, y t < β) (hx : ∀ t, x t < β) (hv : ∀ i < n, v i < β) :
    ∀ i < k2 + (k1 + n), push k2 y (push k1 x v) i < β := by
  intro i hi
  unfold push
  by_cases h2 : i < k2
  · simp only [h2, dite_true]; exact hy _
  · by_cases h1 : i - k2 < k1
    · simp only [h2, h1, dite_false, dite_true]; exact hx _
    · simp only [h2, h1, dite_false]; exact hv _ (by omega)

/-! ### 2. The tail map -/

/-- Identity below `c`; the block at `X` moved to `Y`. -/
noncomputable def tmap (c X Y : Ord) (z : Ord) : Ord := if z < c then z else Y + (z - X)

/-- **Tail transfer.** Moving a block `[X, X + B)` to `[Y, Y + B)` while fixing the points
below `c ≤ X, Y` keeps the atomic type, given the block isomorphism and equal crossing atoms. -/
theorem tail_sameType (hR : presents (· ≤ 2) false rows) {c X Y B : Ord} (hcX : c ≤ X)
    (hcY : c ≤ Y) (hI : IsoBelow rows X Y B)
    (hcross : ∀ u < c, ∀ o < B, (rows 1 u (X + o) ↔ rows 1 u (Y + o)) ∧
      ¬ rows 2 u (X + o) ∧ ¬ rows 2 u (Y + o))
    {N : ℕ} {w : ℕ → Ord} (hw : ∀ i < N, w i < c ∨ (X ≤ w i ∧ w i < X + B)) :
    SameType rows N w (fun i => tmap c X Y (w i)) := by
  apply sameType_of_rows
  intro i hi j hj
  have low : ∀ {l}, w l < c → tmap c X Y (w l) = w l := fun h => if_pos h
  have high : ∀ {l}, X ≤ w l → tmap c X Y (w l) = Y + (w l - X) := fun h =>
    if_neg (not_lt.2 (hcX.trans h))
  have k12 : ∀ {k : ℕ}, (k = 1 ∨ k = 2) → k ≤ 2 := by rintro k (rfl | rfl) <;> decide
  rcases hw i hi with hil | ⟨hih, hih'⟩ <;> rcases hw j hj with hjl | ⟨hjh, hjh'⟩
  · exact ⟨by rw [low hil, low hjl], fun _ _ => by rw [low hil, low hjl]⟩
  · simp only [low hil, high hjh]
    have ej : X + (w j - X) = w j := Ordinal.add_sub_cancel_of_le hjh
    obtain ⟨h1, h2, h2'⟩ := hcross _ hil _ (sub_lt_of_lt_add' hjh hjh')
    rw [ej] at h1 h2
    refine ⟨iff_of_true (hil.le.trans (hcX.trans hjh)) (hil.le.trans (hcY.trans le_self_add)), ?_⟩
    rintro k (rfl | rfl)
    · exact h1
    · exact iff_of_false h2 h2'
  · simp only [high hih, low hjl]
    have n1 : ¬ w i ≤ w j := not_le.2 (hjl.trans_le (hcX.trans hih))
    have n2 : ¬ Y + (w i - X) ≤ w j := not_le.2 (hjl.trans_le (hcY.trans le_self_add))
    refine ⟨iff_of_false n1 n2, ?_⟩
    intro k hk
    exact iff_of_false (fun h => n1 (rows_le hR (k12 hk) h)) (fun h => n2 (rows_le hR (k12 hk) h))
  · simp only [high hih, high hjh]
    have ei : X + (w i - X) = w i := Ordinal.add_sub_cancel_of_le hih
    have ej : X + (w j - X) = w j := Ordinal.add_sub_cancel_of_le hjh
    have hoj : w j - X < B := sub_lt_of_lt_add' hjh hjh'
    have hle : w i ≤ w j ↔ w i - X ≤ w j - X := by
      conv_lhs => rw [← ei, ← ej]
      exact add_le_add_iff_left X
    refine ⟨hle.trans (add_le_add_iff_left Y).symm, ?_⟩
    intro k hk
    by_cases h : w i - X ≤ w j - X
    · have := hI.row hk h hoj
      rwa [ei, ej] at this
    · have n1 : ¬ w i ≤ w j := fun h' => h (hle.1 h')
      have n2 : ¬ Y + (w i - X) ≤ Y + (w j - X) := fun h' => h ((add_le_add_iff_left Y).1 h')
      exact iff_of_false (fun h' => n1 (rows_le hR (k12 hk) h'))
        (fun h' => n2 (rows_le hR (k12 hk) h'))

/-! ### 3. Block roots -/

/-- **Reach of the block roots of `E`** (row one only). -/
structure Roots (rows : Rows) (E : Ord) : Prop where
  pos : 0 < E
  lim : ∀ o < E, o + 1 < E
  blk : ∀ k : ℕ, 1 ≤ k → ∀ c < E, rows 1 (E * (k : Ord)) (E * (k : Ord) + c)
  top : ∀ c < E, rows 1 (E * ω) (E * ω + c)

section Roots

variable {E : Ord}

theorem mul_nat_lt_omega (hE : 0 < E) (n : ℕ) : E * (n : Ord) < E * ω :=
  (mul_lt_mul_iff_of_pos_left hE).2 (natCast_lt_omega0 n)

theorem mul_nat_succ (n : ℕ) : E * ((n + 1 : ℕ) : Ord) = E * (n : Ord) + E := by
  rw [Nat.cast_succ, mul_add_one]

theorem exists_nat_gt (hE : 0 < E) {z : Ord} (hz : z < E * ω) : ∃ n : ℕ, 1 ≤ n ∧ z < E * (n : Ord) := by
  have hdiv : z / E < ω := (Ordinal.lt_mul_iff_div_lt hE.ne').1 hz
  obtain ⟨n, hn⟩ := lt_omega0.1 hdiv
  refine ⟨n + 1, by omega, ?_⟩
  have := Ordinal.lt_mul_div_add z hE.ne'
  rw [hn] at this
  rwa [mul_nat_succ]

theorem mul_omega_pos (hE : 0 < E) : 0 < E * ω := mul_pos hE omega0_pos

theorem Roots.chain (hR : presents (· ≤ 2) false rows) (hE : Roots rows E) {k : ℕ} (hk : 1 ≤ k) :
    ∀ j : ℕ, k ≤ j → rows 1 (E * (k : Ord)) (E * (j : Ord)) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact rows_refl hR one_pos (by decide) _
  | succ j hkj ih =>
    have hblk : rows 1 (E * (j : Ord)) (E * (j : Ord) + E) :=
      reach_closed_block hR hE.lim hE.pos (hE.blk j (hk.trans hkj))
    rw [mul_nat_succ]
    exact rows1_trans' hR ih hblk

/-- Every block root reaches every point below `E·ω`. -/
theorem Roots.reach (hR : presents (· ≤ 2) false rows) (hE : Roots rows E) {k : ℕ} (hk : 1 ≤ k)
    {z : Ord} (hkz : E * (k : Ord) ≤ z) (hz : z < E * ω) : rows 1 (E * (k : Ord)) z := by
  have hdiv : z / E < ω := (Ordinal.lt_mul_iff_div_lt hE.pos.ne').1 hz
  obtain ⟨j, hj⟩ := lt_omega0.1 hdiv
  have hz' : E * (j : Ord) + z % E = z := by rw [← hj]; exact Ordinal.div_add_mod z E
  have hmod : z % E < E := Ordinal.mod_lt z hE.pos.ne'
  have hkj : k ≤ j := by
    by_contra hlt
    push Not at hlt
    have h1 : z < E * ((j + 1 : ℕ) : Ord) := by
      rw [mul_nat_succ, ← hz']; exact (add_lt_add_iff_left _).2 hmod
    have h2 : E * ((j + 1 : ℕ) : Ord) ≤ E * (k : Ord) :=
      (mul_le_mul_iff_right₀ hE.pos).2 (by exact_mod_cast hlt)
    exact absurd (hkz.trans_lt (h1.trans_le h2)) (lt_irrefl _)
  rw [← hz']
  exact rows1_trans' hR (hE.chain hR hk j hkj) (hE.blk j (hk.trans hkj) _ hmod)

/-- Every block root reaches `E·ω`. -/
theorem Roots.reach_omega (hR : presents (· ≤ 2) false rows) (hE : Roots rows E) {k : ℕ}
    (hk : 1 ≤ k) : rows 1 (E * (k : Ord)) (E * ω) := by
  apply RnKappaIndex.rows1_closed hR ((mul_nat_lt_omega hE.pos k).le)
  intro α hα
  obtain ⟨n, -, hn⟩ := exists_nat_gt hE.pos hα
  refine ⟨E * ((n + k : ℕ) : Ord), hn.trans_le ((mul_le_mul_iff_right₀ hE.pos).2
    (by exact_mod_cast Nat.le_add_right n k)), mul_nat_lt_omega hE.pos _, ?_⟩
  exact hE.reach hR hk ((mul_le_mul_iff_right₀ hE.pos).2 (by exact_mod_cast Nat.le_add_left k n))
    (mul_nat_lt_omega hE.pos _)

/-- `E·ω` reaches `E·ω + E`. -/
theorem Roots.top_end (hR : presents (· ≤ 2) false rows) (hE : Roots rows E) :
    rows 1 (E * ω) (E * ω + E) :=
  reach_closed_block hR hE.lim hE.pos hE.top

/-- Crossing atoms of a low point with the top block and with a block `E·M`. -/
theorem Roots.cross (hR : presents (· ≤ 2) false rows) (hE : Roots rows E) {m : ℕ} (hm : 1 ≤ m)
    (hsmall : E * ω < ε_ (ω ^ (m : Ord))) {M : ℕ} (hM : 1 ≤ M) {u o : Ord}
    (hu : u < E * (M : Ord)) (ho : o < E) :
    (rows 1 u (E * ω + o) ↔ rows 1 u (E * (M : Ord) + o)) ∧
      ¬ rows 2 u (E * ω + o) ∧ ¬ rows 2 u (E * (M : Ord) + o) := by
  have hom : o + (m : Ord) < E := add_nat_lt hE.lim ho m
  have hcM := mul_nat_lt_omega hE.pos M
  have ha := root_atoms hR hm hsmall (o := o) (by rw [add_assoc]; exact hE.top _ hom)
    (hu.trans hcM)
  have hc := root_atoms hR hm (hcM.trans hsmall) (o := o)
    (by rw [add_assoc]; exact hE.blk M hM _ hom) hu
  refine ⟨ha.1.trans (Iff.trans ⟨fun h => rows1_between' hR hu.le hcM.le h,
    fun h => rows1_trans' hR h (hE.reach_omega hR hM)⟩ hc.1.symm), ha.2, hc.2⟩

theorem Roots.iso (hR : presents (· ≤ 2) false rows) (hE : Roots rows E) {m : ℕ} (hm : 1 ≤ m)
    (hsmall : E * ω < ε_ (ω ^ (m : Ord))) {M : ℕ} (hM : 1 ≤ M) :
    IsoBelow rows (E * ω) (E * (M : Ord)) E :=
  blockIso_lt hR hm hE.lim hsmall ((mul_nat_lt_omega hE.pos M).trans hsmall) hE.top
    (hE.blk M hM)

end Roots

/-! ### 4. The two Σ₂ directions -/

section Sigma

variable {E : Ord}

/-- Forward: a universal witness block valid below `E·ω` stays valid below `E·ω + E`. -/
theorem sigma2_fwd (hR : presents (· ≤ 2) false rows) (hE : Roots rows E) {m : ℕ} (hm : 1 ≤ m)
    (hsmall : E * ω < ε_ (ω ^ (m : Ord))) {k1 k2 n : ℕ} (q : Mx)
    (hs : q.inScope (k2 + (k1 + n))) (v : ℕ → Ord)
    (hv : ∀ i < n, v i < E * ω) (x : Fin k1 → Ord) (hx : ∀ t, x t < E * ω)
    (hA : ∀ y : Fin k2 → Ord, (∀ t, y t < E * ω) → ev rows q (push k2 y (push k1 x v))) :
    ∀ y : Fin k2 → Ord, (∀ t, y t < E * ω + E) → ev rows q (push k2 y (push k1 x v)) := by
  intro y hy
  set a : Ord := E * ω with ha
  set N := k2 + (k1 + n) with hN
  set W := push k2 y (push k1 x v) with hW
  have ha0 : (⊥ : Ord) < a := by rw [Ordinal.bot_eq_zero]; exact mul_omega_pos hE.pos
  let s := ((Finset.range N).filter (fun i => W i < a)).sup W
  have hslt : s < a := (Finset.sup_lt_iff ha0).2 fun i hi => (Finset.mem_filter.1 hi).2
  have hlow : ∀ i < N, W i < a → W i ≤ s := fun i hi h =>
    Finset.le_sup (f := W) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h⟩)
  obtain ⟨M, hM, hsM⟩ := exists_nat_gt hE.pos hslt
  set c : Ord := E * (M : Ord) with hc
  have hca : c < a := mul_nat_lt_omega hE.pos M
  have hWb : ∀ i < N, W i < a + E := push_bound y x v hy
    (fun t => (hx t).trans_le le_self_add) (fun i hi => (hv i hi).trans_le le_self_add)
  have hsplit : ∀ i < N, W i < c ∨ (a ≤ W i ∧ W i < a + E) := by
    intro i hi
    by_cases h : W i < a
    · exact Or.inl ((hlow i hi h).trans_lt hsM)
    · exact Or.inr ⟨not_lt.1 h, hWb i hi⟩
  have hST := tail_sameType hR (N := N) (w := W) hca.le le_rfl (hE.iso hR hm hsmall hM)
    (fun u hu o ho => hE.cross hR hm hsmall hM hu ho) hsplit
  let Ψ := tmap c a c
  have hfix : ∀ i < N, W i < a → Ψ (W i) = W i := fun i hi h =>
    if_pos ((hlow i hi h).trans_lt hsM)
  have hxfix : ∀ t, Ψ (x t) = x t := by
    intro t
    have hi : k2 + t.val < N := by have := t.isLt; omega
    have h := hfix _ hi (by rw [hW, push_x]; exact hx t)
    rwa [hW, push_x] at h
  have hvfix : ∀ t < n, Ψ (v t) = v t := by
    intro t ht
    have hi : k2 + (k1 + t) < N := by omega
    have h := hfix _ hi (by rw [hW, push_v]; exact hv t ht)
    rwa [hW, push_v] at h
  have hy' : ∀ t, Ψ (y t) < a := by
    intro t
    have hi : t.val < N := by have := t.isLt; omega
    have hyt : W t.val = y t := push_y y _ t
    rcases hsplit _ hi with h | ⟨h1, h2⟩
    · rw [hyt] at h
      change (if y t < c then y t else c + (y t - a)) < a
      rw [if_pos h]; exact h.trans hca
    · rw [hyt] at h1 h2
      change (if y t < c then y t else c + (y t - a)) < a
      rw [if_neg (not_lt.2 (hca.le.trans h1))]
      have := (add_lt_add_iff_left c).2 (sub_lt_of_lt_add' h1 h2)
      rw [hc, ← mul_nat_succ] at this
      exact this.trans (mul_nat_lt_omega hE.pos _)
  have hmap := push_map Ψ x x y v hxfix hvfix
  have h1 := hA _ hy'
  rw [eval_congr_eq hR q hs hmap] at h1
  exact (eval_congr hR q N W _ hs hST).2 h1

/-- Backward: an existential block below `E·ω + E` has a copy below `E·ω`. -/
theorem sigma2_bwd (hR : presents (· ≤ 2) false rows) (hE : Roots rows E) {m : ℕ} (hm : 1 ≤ m)
    (hsmall : E * ω < ε_ (ω ^ (m : Ord))) {k1 k2 n : ℕ} (q : Mx)
    (hs : q.inScope (k2 + (k1 + n))) (v : ℕ → Ord)
    (hv : ∀ i < n, v i < E * ω) (x : Fin k1 → Ord) (hx : ∀ t, x t < E * ω + E)
    (hB : ∀ y : Fin k2 → Ord, (∀ t, y t < E * ω + E) → ev rows q (push k2 y (push k1 x v))) :
    ∃ x' : Fin k1 → Ord, (∀ t, x' t < E * ω) ∧
      ∀ y' : Fin k2 → Ord, (∀ t, y' t < E * ω) → ev rows q (push k2 y' (push k1 x' v)) := by
  set a : Ord := E * ω with ha
  have ha0 : (⊥ : Ord) < a := by rw [Ordinal.bot_eq_zero]; exact mul_omega_pos hE.pos
  set Wl := push k1 x v with hWl
  let s := ((Finset.range (k1 + n)).filter (fun i => Wl i < a)).sup Wl
  have hslt : s < a := (Finset.sup_lt_iff ha0).2 fun i hi => (Finset.mem_filter.1 hi).2
  have hlow : ∀ i < k1 + n, Wl i < a → Wl i ≤ s := fun i hi h =>
    Finset.le_sup (f := Wl) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h⟩)
  obtain ⟨M, hM, hsM⟩ := exists_nat_gt hE.pos hslt
  set c : Ord := E * (M : Ord) with hc
  have hca : c < a := mul_nat_lt_omega hE.pos M
  set d : Ord := E * ((M + 1 : ℕ) : Ord) with hd
  have hdc : d = c + E := mul_nat_succ M
  have hda : d < a := mul_nat_lt_omega hE.pos _
  have hxlow : ∀ t, x t < a → x t < c := by
    intro t h
    have h' := hlow t.val (by have := t.isLt; omega) (by rw [hWl, push_inner_x]; exact h)
    rw [hWl, push_inner_x] at h'
    exact h'.trans_lt hsM
  have hvlow : ∀ t < n, v t < c := by
    intro t ht
    have h' := hlow (k1 + t) (by omega) (by rw [hWl, push_inner_v]; exact hv t ht)
    rw [hWl, push_inner_v] at h'
    exact h'.trans_lt hsM
  let x' : Fin k1 → Ord := fun t => if x t < a then x t else c + (x t - a)
  have hx'd : ∀ t, x' t < d := by
    intro t
    by_cases h : x t < a
    · simp only [x', if_pos h]; exact (hxlow t h).trans_le (hdc ▸ le_self_add)
    · simp only [x', if_neg h]; rw [hdc]
      exact (add_lt_add_iff_left c).2 (sub_lt_of_lt_add' (not_lt.1 h) (hx t))
  refine ⟨x', fun t => (hx'd t).trans hda, ?_⟩
  intro y' hy'
  set N := k2 + (k1 + n) with hN
  set W := push k2 y' (push k1 x' v) with hW
  have hWa : ∀ i < N, W i < a := push_bound y' x' v hy' (fun t => (hx'd t).trans hda) hv
  -- reflect everything below `d`
  have ha1 : ∀ z < a, z + 1 < a := by
    intro z hz
    obtain ⟨j, -, hj⟩ := exists_nat_gt hE.pos hz
    exact (Order.add_one_le_of_lt hj).trans_lt (mul_nat_lt_omega hE.pos j)
  let S := (Finset.range N).sup W
  have hS : S < a := (Finset.sup_lt_iff ha0).2 fun i hi => hWa i (Finset.mem_range.1 hi)
  let T := max d (S + 1)
  have hT : T < a := max_lt hda (ha1 S hS)
  have hWT : ∀ i < N, W i < T := fun i hi =>
    (Order.lt_add_one_iff.2 (Finset.le_sup (f := W) (Finset.mem_range.2 hi))).trans_le
      (le_max_right _ _)
  have hdT : rows 1 d T := hE.reach hR (by omega) (le_max_left _ _) hT
  have hd0 : 0 < d := mul_pos hE.pos (by exact_mod_cast Nat.succ_pos M)
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · -- no slots: the matrix sees nothing
    have hsN : q.inScope 0 := by rw [← hN0]; exact hs
    have h0 := hB (fun _ => 0) (fun t => absurd t.isLt (by omega))
    exact (eval_congr hR q 0 _ _ hsN (fun i hi => absurd hi (Nat.not_lt_zero _))).1 h0
  obtain ⟨z, hzd, hWz, hzfix⟩ := reflect_type hR hd0 hdT hNpos W hWT
  -- move the block `[c, d)` to the top block
  let y'' : Fin k2 → Ord := fun t => z t.val
  have hzpush : ∀ i < N, z i = push k2 y'' (push k1 x' v) i := by
    intro i hi
    by_cases h2 : i < k2
    · simp [push, h2, y'']
    · have hWd : W i < d := by
        have hlt : push k1 x' v (i - k2) < d := by
          have := push_bound (k2 := 0) (fun t : Fin 0 => t.elim0) x' v (β := d)
            (fun t => t.elim0) hx'd (fun j hj => (hvlow j hj).trans_le (hdc ▸ le_self_add))
            (i - k2) (by omega)
          simpa [push] using this
        simpa [hW, push, h2] using hlt
      rw [hzfix i hi hWd]
      simp [hW, push, h2]
  have hsplit : ∀ i < N, z i < c ∨ (c ≤ z i ∧ z i < c + E) := by
    intro i hi
    by_cases h : z i < c
    · exact Or.inl h
    · exact Or.inr ⟨not_lt.1 h, hdc ▸ hzd i hi⟩
  have hST := tail_sameType hR (N := N) (w := z) (X := c) (Y := a) le_rfl hca.le
    (hE.iso hR hm hsmall hM).symm
    (fun u hu o ho => by
      obtain ⟨h1, h2, h3⟩ := hE.cross hR hm hsmall hM hu ho
      exact ⟨h1.symm, h3, h2⟩) hsplit
  let χ := tmap c c a
  have hxmap : ∀ t, χ (x' t) = x t := by
    intro t
    by_cases h : x t < a
    · have hx't : x' t = x t := if_pos h
      rw [hx't]; exact if_pos (hxlow t h)
    · have hx't : x' t = c + (x t - a) := if_neg h
      change (if x' t < c then x' t else a + (x' t - c)) = x t
      rw [hx't, if_neg (not_lt.2 le_self_add), Ordinal.add_sub_cancel,
        Ordinal.add_sub_cancel_of_le (not_lt.1 h)]
  have hvmap : ∀ t < n, χ (v t) = v t := fun t ht => if_pos (hvlow t ht)
  have hmap := push_map χ x' x y'' v hxmap hvmap
  have hyb : ∀ t, χ (y'' t) < a + E := by
    intro t
    have hi : t.val < N := by have := t.isLt; omega
    change (if z t.val < c then z t.val else a + (z t.val - c)) < a + E
    rcases hsplit _ hi with h | ⟨h1, h2⟩
    · rw [if_pos h]; exact (h.trans hca).trans_le le_self_add
    · rw [if_neg (not_lt.2 h1)]
      exact (add_lt_add_iff_left a).2 (sub_lt_of_lt_add' h1 h2)
  have h1 := hB _ hyb
  rw [eval_congr_eq hR q hs hmap] at h1
  -- `h1` is the statement at `χ ∘ (push k2 y'' (push k1 x' v))`; pass to `z`, then to `W`
  have h2 : ev rows q (fun i => χ (z i)) := by
    refine (eval_congr_eq hR q hs (fun i hi => ?_)).1 h1
    rw [hzpush i hi]
  have h3 : ev rows q z := (eval_congr hR q N z _ hs hST).2 h2
  exact (eval_congr hR q N W z hs hWz).2 h3

end Sigma

/-! ### 5. The pair -/

/-- **`E·ω <₂ E·ω + E` from the reach of the block roots.** No hypothesis on row two:
below `ε_(ω^m)` every row-two atom the back-and-forth touches is excluded by the level
bound. -/
theorem pair_of_roots (hR : presents (· ≤ 2) false rows) {E : Ord} (hE : Roots rows E)
    {m : ℕ} (hm : 1 ≤ m) (hsmall : E * ω < ε_ (ω ^ (m : Ord))) :
    rows 2 (E * ω) (E * ω + E) := by
  have hab : rows 1 (E * ω) (E * ω + E) := hE.top_end hR
  have hsig := ((hR.2 1 one_pos (show (1 : ℕ) ≤ 2 by decide) _ _).1 hab).2
  rw [hR.2 2 two_pos le_rfl]
  refine ⟨le_self_add, ?_⟩
  intro blocks hlen n p hs v hv
  match blocks, hlen with
  | [], _ => exact hsig [] (by simp) n p hs v hv
  | [k1], _ => exact hsig [k1] (by simp) n p hs v hv
  | [k1, k2], _ =>
    have hs' : p.inScope (k2 + (k1 + n)) := by
      have e : [k1, k2].sum + n = k2 + (k1 + n) := by simp; omega
      rwa [e] at hs
    rw [sigma_two, sigma_two]
    constructor
    · rintro ⟨x, hx, hA⟩
      exact ⟨x, fun t => (hx t).trans_le le_self_add,
        sigma2_fwd hR hE hm hsmall p hs' v hv x hx hA⟩
    · rintro ⟨x, hx, hB⟩
      exact sigma2_bwd hR hE hm hsmall p hs' v hv x hx hB
  | _ :: _ :: _ :: _, h => exact absurd h (by simp)

end LogicUnity.CrossRepo.RnUpperWitness

#print axioms LogicUnity.CrossRepo.RnUpperWitness.reflect_type
#print axioms LogicUnity.CrossRepo.RnUpperWitness.tail_sameType
#print axioms LogicUnity.CrossRepo.RnUpperWitness.Roots.reach
#print axioms LogicUnity.CrossRepo.RnUpperWitness.sigma2_fwd
#print axioms LogicUnity.CrossRepo.RnUpperWitness.sigma2_bwd
#print axioms LogicUnity.CrossRepo.RnUpperWitness.pair_of_roots
