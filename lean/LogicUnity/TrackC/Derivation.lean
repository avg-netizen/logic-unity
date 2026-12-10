import LogicUnity.TrackC.SystemT
import Mathlib.Tactic

/-!
# LogicUnity.TrackC.Derivation

A checker for derivations in `𝒯` and the facts about matrix interpretations used by the
orbit-certificate arguments (notes C-R06, C-R07):

* `runDerivation` replays a list of (rule, position) steps; `runDerivation_sound` and
  `runDerivation_uses` turn a successful replay into `Rewrites` facts;
* weak orientation makes `eval` entrywise non-increasing along derivations
  (`rewrites_matGE`), and a strict rule lowers the corner entry at every step in every
  context (`step_strict`), provided the first diagonal entries are at least 1;
* `cert47` : the derivation `◁202▷ →⁺ ◁20202▷` (47 reaches 425), 146 steps, on which
  every one of the eleven rules is applied.
-/

namespace LogicUnity.TrackC

open Matrix

/-! ### Replaying derivations -/

/-- Apply rule `r` at position `pos` of `w`, if its left-hand side occurs there. -/
def applyAt (r : Rule) (pos : ℕ) (w : List Sym) : Option (List Sym) :=
  if (w.drop pos).take r.lhs.length = r.lhs then
    some (w.take pos ++ r.rhs ++ w.drop (pos + r.lhs.length))
  else none

theorem applyAt_sound {r : Rule} {pos : ℕ} {w w' : List Sym}
    (h : applyAt r pos w = some w') : Step r w w' := by
  unfold applyAt at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  refine ⟨w.take pos, w.drop (pos + r.lhs.length), ?_, h.symm⟩
  have h2 : w.drop pos = r.lhs ++ w.drop (pos + r.lhs.length) := by
    have := (List.take_append_drop r.lhs.length (w.drop pos)).symm
    rw [hc, List.drop_drop] at this
    exact this
  calc w = w.take pos ++ w.drop pos := (List.take_append_drop pos w).symm
    _ = w.take pos ++ (r.lhs ++ w.drop (pos + r.lhs.length)) := by rw [← h2]
    _ = w.take pos ++ r.lhs ++ w.drop (pos + r.lhs.length) := by rw [List.append_assoc]

/-- Replay a list of steps. -/
def runDerivation : List (Rule × ℕ) → List Sym → Option (List Sym)
  | [], w => some w
  | (r, pos) :: rest, w =>
    match applyAt r pos w with
    | some w' => runDerivation rest w'
    | none => none

theorem Rewrites.trans {a b c : List Sym} (h₁ : Rewrites a b) (h₂ : Rewrites b c) :
    Rewrites a c := by
  induction h₁ with
  | refl w => exact h₂
  | step hs _ ih => exact Rewrites.step hs (ih h₂)

theorem runDerivation_sound : ∀ (path : List (Rule × ℕ)) (s e : List Sym),
    runDerivation path s = some e → Rewrites s e
  | [], s, e, h => by
    simp only [runDerivation, Option.some.injEq] at h
    subst h
    exact Rewrites.refl _
  | (r, pos) :: rest, s, e, h => by
    simp only [runDerivation] at h
    cases hstep : applyAt r pos s with
    | none => rw [hstep] at h; exact absurd h (by simp)
    | some w' =>
      rw [hstep] at h
      exact Rewrites.step (applyAt_sound hstep) (runDerivation_sound rest w' e h)

/-- If a replayed derivation contains a step with rule `r`, it factors through an
application of `r`. -/
theorem runDerivation_uses : ∀ (path : List (Rule × ℕ)) (s e : List Sym) (r : Rule) (pos : ℕ),
    runDerivation path s = some e → (r, pos) ∈ path →
    ∃ m₁ m₂, Rewrites s m₁ ∧ Step r m₁ m₂ ∧ Rewrites m₂ e
  | [], _, _, _, _, _, hm => by simp at hm
  | (r', pos') :: rest, s, e, r, pos, h, hm => by
    simp only [runDerivation] at h
    cases hstep : applyAt r' pos' s with
    | none => rw [hstep] at h; exact absurd h (by simp)
    | some w' =>
      rw [hstep] at h
      rcases List.mem_cons.mp hm with heq | hrest
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨s, w', Rewrites.refl _, applyAt_sound hstep, runDerivation_sound rest w' e h⟩
      · obtain ⟨m₁, m₂, h1, h2, h3⟩ := runDerivation_uses rest w' e r pos h hrest
        exact ⟨m₁, m₂, Rewrites.step (applyAt_sound hstep) h1, h2, h3⟩

/-! ### Matrix interpretations along derivations -/

variable {d : ℕ}

theorem MatrixInterp.eval_append (I : MatrixInterp d) (u v : List Sym) :
    I.eval (u ++ v) = I.eval u * I.eval v := by
  induction u with
  | nil => simp [MatrixInterp.eval]
  | cons σ u ih => simp [MatrixInterp.eval, ih, Matrix.mul_assoc]

theorem MatrixInterp.eval_nonneg (I : MatrixInterp d) (w : List Sym) :
    ∀ i j, 0 ≤ I.eval w i j := by
  induction w with
  | nil =>
    intro i j
    simp only [MatrixInterp.eval, Matrix.one_apply]
    split_ifs <;> norm_num
  | cons σ w ih =>
    intro i j
    simp only [MatrixInterp.eval, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (I.nonneg σ i k) (ih k j)

theorem matGE_mul {n : ℕ} {A B C D : Matrix (Fin n) (Fin n) ℝ}
    (hAB : MatGE A B) (hCD : MatGE C D) (hB : ∀ i j, 0 ≤ B i j) (hC : ∀ i j, 0 ≤ C i j) :
    MatGE (A * C) (B * D) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ =>
    (mul_le_mul_of_nonneg_left (hCD k j) (hB i k)).trans
      (mul_le_mul_of_nonneg_right (hAB i k) (hC k j))

theorem matGE_refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : MatGE A A := fun _ _ => le_refl _

theorem matGE_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ} (h₁ : MatGE A B) (h₂ : MatGE B C) :
    MatGE A C := fun i j => (h₂ i j).trans (h₁ i j)

theorem MatrixInterp.step_matGE (I : MatrixInterp d) (hw : I.WeaklyOrients) {r : Rule}
    {w₁ w₂ : List Sym} (h : Step r w₁ w₂) : MatGE (I.eval w₁) (I.eval w₂) := by
  obtain ⟨u, v, rfl, rfl⟩ := h
  rw [I.eval_append, I.eval_append, I.eval_append, I.eval_append]
  exact matGE_mul (matGE_mul (matGE_refl _) (hw r) (I.eval_nonneg u) (I.eval_nonneg _))
    (matGE_refl _) (fun i j => by
      rw [← I.eval_append]; exact I.eval_nonneg _ i j) (I.eval_nonneg v)

theorem MatrixInterp.rewrites_matGE (I : MatrixInterp d) (hw : I.WeaklyOrients)
    {w₁ w₂ : List Sym} (h : Rewrites w₁ w₂) : MatGE (I.eval w₁) (I.eval w₂) := by
  induction h with
  | refl w => exact matGE_refl _
  | step hs _ ih => exact matGE_trans (I.step_matGE hw hs) ih

theorem MatrixInterp.eval_bottom (I : MatrixInterp d) (w : List Sym) :
    ∀ j, I.eval w (Fin.last d) j = if j = Fin.last d then 1 else 0 := by
  induction w with
  | nil =>
    intro j
    simp only [MatrixInterp.eval, Matrix.one_apply]
    by_cases h : j = Fin.last d
    · simp [h]
    · simp [h, Ne.symm h]
  | cons σ w ih =>
    intro j
    simp only [MatrixInterp.eval, Matrix.mul_apply, I.bottom_row]
    simpa using ih j

theorem MatrixInterp.eval_first (I : MatrixInterp d) (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) (w : List Sym) :
    1 ≤ I.eval w 0 0 := by
  induction w with
  | nil => simp [MatrixInterp.eval]
  | cons σ w ih =>
    simp only [MatrixInterp.eval, Matrix.mul_apply]
    have hterm : I.mat σ 0 0 * I.eval w 0 0 ≤ ∑ k, I.mat σ 0 k * I.eval w k 0 :=
      Finset.single_le_sum (f := fun k => I.mat σ 0 k * I.eval w k 0)
        (fun k _ => mul_nonneg (I.nonneg σ 0 k) (I.eval_nonneg w k 0)) (Finset.mem_univ 0)
    have : (1 : ℝ) ≤ I.mat σ 0 0 * I.eval w 0 0 := by
      have := mul_le_mul (h00 σ) ih (by norm_num) (le_trans (by norm_num) (h00 σ))
      simpa using this
    exact this.trans hterm

/-- A strict rule lowers the corner entry at every application, in every context. -/
theorem MatrixInterp.step_strict (I : MatrixInterp d) (hw : I.WeaklyOrients)
    (h00 : ∀ σ, 1 ≤ I.mat σ 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    {w₁ w₂ : List Sym} (h : Step r w₁ w₂) :
    I.eval w₂ 0 (Fin.last d) < I.eval w₁ 0 (Fin.last d) := by
  obtain ⟨u, v, rfl, rfl⟩ := h
  rw [I.eval_append, I.eval_append, I.eval_append, I.eval_append]
  set U := I.eval u
  set V := I.eval v
  set L := I.eval r.lhs
  set R := I.eval r.rhs
  have hU : ∀ i j, 0 ≤ U i j := I.eval_nonneg u
  have hV : ∀ i j, 0 ≤ V i j := I.eval_nonneg v
  have hLR : ∀ i j, R i j ≤ L i j := hw r
  have hU0 : 1 ≤ U 0 0 := I.eval_first h00 u
  have hVl : V (Fin.last d) (Fin.last d) = 1 := by
    have := I.eval_bottom v (Fin.last d); simpa using this
  -- (U * X) 0 last with X = L, R
  have key : ∀ X : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      (U * X * V) 0 (Fin.last d) = ∑ b, (∑ a, U 0 a * X a b) * V b (Fin.last d) := by
    intro X; simp [Matrix.mul_apply]
  rw [key L, key R]
  have hle : ∀ b, (∑ a, U 0 a * R a b) * V b (Fin.last d) ≤ (∑ a, U 0 a * L a b) * V b (Fin.last d) :=
    fun b => mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hLR a b) (hU 0 a)) (hV b _)
  have hlt : (∑ a, U 0 a * R a (Fin.last d)) * V (Fin.last d) (Fin.last d)
      < (∑ a, U 0 a * L a (Fin.last d)) * V (Fin.last d) (Fin.last d) := by
    rw [hVl, mul_one, mul_one]
    apply Finset.sum_lt_sum
    · exact fun a _ => mul_le_mul_of_nonneg_left (hLR a _) (hU 0 a)
    · exact ⟨0, Finset.mem_univ 0, mul_lt_mul_of_pos_left hs (lt_of_lt_of_le one_pos hU0)⟩
  exact Finset.sum_lt_sum (fun b _ => hle b) ⟨Fin.last d, Finset.mem_univ _, hlt⟩

/-! ### The certificate 47 → 425 -/

/-- `◁202▷`. -/
def s47 : List Sym := [.lmark, .d2, .d0, .d2, .rmark]

/-- `◁20202▷`. -/
def e425 : List Sym := [.lmark, .d2, .d0, .d2, .d0, .d2, .rmark]

/-- A derivation of `◁20202▷` from `◁202▷` (found by breadth-first search; notes C-R06). -/
def cert47 : List (Rule × ℕ) :=
  [
   (.l2, 0), (.t0, 2), (.f1, 1), (.t2, 3), (.tR, 4), (.t2, 2), (.t2, 3), (.tR, 4),
   (.l0, 0), (.t2, 1), (.t2, 2), (.t2, 3), (.tR, 4), (.l2, 0), (.t2, 2), (.f2, 1),
   (.t2, 3), (.f2, 2), (.t2, 4), (.tR, 5), (.f2, 3), (.f2, 4), (.fR, 5), (.l1, 0),
   (.f1, 2), (.f0, 1), (.t1, 3), (.f1, 4), (.tR, 5), (.f2, 2), (.f0, 3), (.f2, 4),
   (.fR, 5), (.l0, 0), (.t1, 1), (.f0, 2), (.f1, 3), (.tR, 4), (.l2, 0), (.t0, 2),
   (.f1, 1), (.t0, 3), (.t1, 2), (.t2, 4), (.tR, 5), (.f2, 3), (.f2, 4), (.fR, 5),
   (.l0, 0), (.t2, 1), (.t1, 2), (.f1, 3), (.tR, 4), (.l2, 0), (.t2, 2), (.f2, 1),
   (.t0, 3), (.f1, 2), (.t2, 4), (.tR, 5), (.t2, 3), (.t2, 4), (.tR, 5), (.l1, 0),
   (.f0, 2), (.f0, 1), (.f2, 3), (.f1, 2), (.f2, 4), (.f2, 5), (.fR, 6), (.t1, 3),
   (.f1, 4), (.tR, 5), (.l0, 0), (.t0, 1), (.t2, 2), (.t0, 3), (.t2, 4), (.tR, 5),
   (.l1, 0), (.f2, 2), (.f1, 1), (.f1, 3), (.t0, 2), (.t2, 4), (.t2, 3), (.t2, 5),
   (.tR, 6), (.t2, 4), (.t2, 5), (.tR, 6), (.l0, 0), (.t1, 1), (.f2, 2), (.f2, 3),
   (.f2, 4), (.f2, 5), (.fR, 6), (.l2, 0), (.t1, 2), (.f1, 3), (.f2, 1), (.f0, 2),
   (.t1, 4), (.f1, 5), (.tR, 6), (.f2, 3), (.f0, 4), (.f2, 5), (.fR, 6), (.l1, 0),
   (.f0, 2), (.f0, 1), (.f1, 3), (.f0, 2), (.t0, 4), (.f1, 3), (.t1, 5), (.fR, 6),
   (.t2, 4), (.tR, 5), (.l0, 0), (.t0, 1), (.t0, 2), (.t2, 3), (.t2, 4), (.tR, 5),
   (.l1, 0), (.f1, 2), (.f0, 1), (.t2, 3), (.f2, 2), (.t2, 4), (.f2, 3), (.t2, 5),
   (.tR, 6), (.f2, 4), (.f2, 5), (.fR, 6), (.l0, 0), (.t1, 1), (.f1, 2), (.t1, 3),
   (.f1, 4), (.tR, 5)
  ]

theorem cert47_runs : runDerivation cert47 s47 = some e425 := by decide

theorem cert47_rewrites : Rewrites s47 e425 := runDerivation_sound _ _ _ cert47_runs

/-- A position at which each rule is applied on `cert47`. -/
def cert47Pos : Rule → ℕ
  | .fR => 5
  | .tR => 4
  | .f0 => 1
  | .f1 => 1
  | .f2 => 1
  | .t0 => 2
  | .t1 => 3
  | .t2 => 3
  | .l0 => 0
  | .l1 => 0
  | .l2 => 0

theorem cert47_mem (r : Rule) : (r, cert47Pos r) ∈ cert47 := by
  cases r <;> decide

/-- Every rule is applied on the derivation `cert47`. -/
theorem cert47_uses (r : Rule) : ∃ m₁ m₂, Rewrites s47 m₁ ∧ Step r m₁ m₂ ∧ Rewrites m₂ e425 :=
  runDerivation_uses cert47 s47 e425 r (cert47Pos r) cert47_runs (cert47_mem r)

end LogicUnity.TrackC
