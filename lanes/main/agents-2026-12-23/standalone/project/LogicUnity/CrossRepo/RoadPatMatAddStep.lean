-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadPatMatAddStep; 496 of 559 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadPatMatAddTop
import LogicUnity.CrossRepo.RoadPatMatCopy

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Additive patterns: the step

`Rz R N a L f`: `f` realizes the first `L` columns of `a` in the rows `1, …, N` with the relations `T`.
`add_step`: a realization of the columns `0, …, L` gives one of the copies `0, …, n`, below the value of column `L`.
-/

namespace LogicUnity.CrossRepo.PatMat.Add

open Classical OriginalProblems.Patterns Ordinal

variable {R : Rows} {A : ℕ → Prop} {N : ℕ}

theorem T_row {k : ℕ} (hk : 3 ≤ k) {x y : Ord} (h : T R k x y) : R (k - 1) (last x) (last y) := by
  match k, hk, h with
  | _ + 3, _, h => exact h.2

theorem T_mk {k : ℕ} (hk : 3 ≤ k) {x y : Ord} (h : T R 2 x y) (e : R (k - 1) (last x) (last y)) : T R k x y := by
  match k, hk, e with
  | _ + 3, _, e => exact ⟨h, e⟩

theorem T_one {k : ℕ} (hk : 1 ≤ k) {x y : Ord} (h : T R k x y) : T R 1 x y := by
  match k, hk, h with
  | 1, _, h => exact h
  | 2, _, h => exact h.1
  | _ + 3, _, h => exact h.1.1

theorem T_last {k : ℕ} (hk : 2 ≤ k) {x y : Ord} (h : T R k x y) : last x < last y := by
  match k, hk, h with
  | 2, _, h => exact h.2
  | _ + 3, _, h => exact h.1.2

/-- Realizations. -/
def Rz (R : Rows) (N : ℕ) (a : ℕ → ℕ → ℕ) (L : ℕ) (f : ℕ → Ord) : Prop :=
  (∀ i < L, f i ≠ 0) ∧ (∀ i j, i < j → j < L → f i < f j) ∧
    ∀ k, 1 ≤ k → k ≤ N → ∀ i j, j < L → Anc a k i j → T R k (f i) (f j)

theorem Rz.congr {a a' : ℕ → ℕ → ℕ} {L : ℕ} {f : ℕ → Ord} (h : Rz R N a L f)
    (e : ∀ p < L, ∀ m < N, a p m = a' p m) : Rz R N a' L f :=
  ⟨h.1, h.2.1, fun k h1 h2 i j hj hij => h.2.2 k h1 h2 i j hj
    ((anc_congr fun p hp m hm => e p (by omega) m (by omega)).2 hij)⟩

theorem Rz.mono {a : ℕ → ℕ → ℕ} {L M : ℕ} {f : ℕ → Ord} (h : Rz R N a L f) (l : M ≤ L) : Rz R N a M f :=
  ⟨fun i hi => h.1 i (hi.trans_le l), fun i j hij hj => h.2.1 i j hij (hj.trans_le l),
    fun k h1 h2 i j hj => h.2.2 k h1 h2 i j (hj.trans_le l)⟩

/-! ### Copies of finitely many points -/

/-- `y'` is a copy of `y`: last terms below `α` stay, the others go above `ζ`; lower bounds `g` on last terms stay. -/
structure Moved (R : Rows) (N : ℕ) (α ζ : Ord) {ι κ : Type} (g : κ → Ord) (y y' : ι → Ord) : Prop where
  mono : ∀ i j, y i < y j → y' i < y' j
  rel : ∀ k ≤ N, ∀ i j, T R k (y i) (y j) → T R k (y' i) (y' j)
  low : ∀ j, last (y j) < α → last (y' j) = last (y j)
  high : ∀ j, α ≤ last (y j) → ζ < last (y' j)
  lt : ∀ i j, g i < last (y j) → g i < last (y' j)
  row : ∀ q, 2 ≤ q → q < N → ∀ i j, R q (g i) (last (y j)) → R q (g i) (last (y' j))

theorem Moved.shift {α ζ : Ord} {ι κ : Type} {g : κ → Ord} {u u' : ι → Ord} (h : Moved R N α ζ g u u')
    (h0 : ∀ i, u i ≠ 0) (h0' : ∀ i, u' i ≠ 0) (d e : Ord) :
    Moved R N α ζ g (fun i => d + u i) (fun i => e + u' i) where
  mono i j l := (add_lt_add_iff_left e).2 (h.mono i j ((add_lt_add_iff_left d).1 l))
  rel k hk i j t := (T_shift (h0' i)).2 (h.rel k hk i j ((T_shift (h0 i)).1 t))
  low j l := by simp only [last_add (h0 j), last_add (h0' j)] at l ⊢; exact h.low j l
  high j l := by simp only [last_add (h0 j), last_add (h0' j)] at l ⊢; exact h.high j l
  lt i j l := by simp only [last_add (h0 j), last_add (h0' j)] at l ⊢; exact h.lt i j l
  row q q2 qN i j l := by simp only [last_add (h0 j), last_add (h0' j)] at l ⊢; exact h.row q q2 qN i j l

section move

variable (hR : presents A true R) (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k)
  {ρ c : Ord} (hρ : ρ ≠ 0) (hT : T R 1 ρ c) {ι κ : Type} [Fintype ι] [Fintype κ] (g : κ → Ord) (y : ι → Ord)
  (hg : ∀ i, g i < last ρ) (hy : ∀ j, ρ ≤ y j) (hyc : ∀ j, y j < c)

include hR h1 hA hρ hT hg hy hyc

/-- The copies below `last ρ`, before the shift. -/
theorem move_core : ∃ d, d + last ρ = ρ ∧ ∃ u : ι → Ord, (∀ j, d + u j = y j) ∧ (∀ j, u j ≠ 0) ∧
    (∀ η < last ρ, ∃ u' : ι → Ord, (∀ j, η < u' j ∧ u' j < last ρ) ∧ Moved R N (last ρ) η g u u') ∧
    (∀ k, 2 ≤ k → k < N → last ρ < last c → R k (last ρ) (last c) → ∀ (v : ℕ) (p : Fin v → Ord), (∀ l, p l < last c) →
      ∀ η < last c, ∃ u' : ι → Ord, (∀ j, η < u' j ∧ u' j < last c) ∧ Moved R N (last ρ) η g u u' ∧
        ∀ q, 1 ≤ q → q < k → ∀ l j, R q (p l) (last c) → R q (last ρ) (last (u j)) → R q (p l) (last (u' j))) := by
  obtain ⟨d, hd⟩ := last_split hρ
  have a0 : 0 < last ρ := pos_iff_ne_zero.2 (last_ne hρ)
  have dy : ∀ j, d + (y j - d) = y j := fun j =>
    Ordinal.add_sub_cancel_of_le ((hd ▸ le_self_add : d ≤ ρ).trans (hy j))
  have hc : d + (last ρ + (c - ρ)) = c := by
    rw [← add_assoc, hd, Ordinal.add_sub_cancel_of_le hT.1.le]
  have ab : last ρ < last ρ + (c - ρ) := by
    rw [← add_lt_add_iff_left d, hd, hc]; exact hT.1
  have hu : ∀ j, last ρ ≤ y j - d := fun j => by
    rw [← add_le_add_iff_left d, hd, dy]; exact hy j
  have hub : ∀ j, y j - d < last ρ + (c - ρ) := fun j => by
    rw [← add_lt_add_iff_left d, dy, hc]; exact hyc j
  let e := Fintype.equivFin ι
  let e' := Fintype.equivFin κ
  refine ⟨d, hd, fun j => y j - d, dy, fun j => (a0.trans_le (hu j)).ne', ?_, ?_⟩
  · intro η hη
    obtain ⟨v, v1, v2, v3, v4, v5, v6, v7⟩ := copy_one hR h1 hA ab hT.2 (fun i => g (e'.symm i))
      (fun j => y (e.symm j) - d) (fun i => hg _) (fun j => hu _) (fun j => hub _) hη
    refine ⟨fun j => v (e j), fun j => v1 _, ⟨fun i j l => v2 _ _ (by simpa using l),
      fun k hk i j l => v3 k hk _ _ (by simpa using l), fun j l => ?_, fun j l => v5 _ (by simpa using l),
      fun i j l => ?_, fun q q2 qN i j l => ?_⟩⟩
    · simpa using v4 (e j) (by simpa using l)
    · simpa using v6 (e' i) (e j) (by simpa using l)
    · simpa using v7 q q2 qN (e' i) (e j) (by simpa using l)
  · intro k k2 kN hac h' v₀ p hp η hη
    obtain ⟨v, v1, v2, v3, v4, v5, v6, v7, v8⟩ := copy_top hR h1 hA ab hT.2 k2 kN hac h' (fun i => g (e'.symm i))
      (fun j => y (e.symm j) - d) p (fun i => hg _) (fun j => hu _) (fun j => hub _) hp hη
    refine ⟨fun j => v (e j), fun j => v1 _, ⟨fun i j l => v2 _ _ (by simpa using l),
      fun k hk i j l => v3 k hk _ _ (by simpa using l), fun j l => ?_, fun j l => v5 _ (by simpa using l),
      fun i j l => ?_, fun q q2 qN i j l => ?_⟩, fun q q1 qk l j x y => ?_⟩
    · simpa using v4 (e j) (by simpa using l)
    · simpa using v6 (e' i) (e j) (by simpa using l)
    · simpa using v7 q q2 qN (e' i) (e j) (by simpa using l)
    · exact v8 q q1 qk l (e j) x (by simpa using y)

/-- Copies below `ρ`. -/
theorem move_down {η : Ord} (hη : η < ρ) :
    ∃ y' : ι → Ord, (∀ j, η < y' j ∧ y' j < ρ) ∧ Moved R N (last ρ) 0 g y y' := by
  obtain ⟨d, hd, u, hu, u0, H, -⟩ := move_core hR h1 hA hρ hT g y hg hy hyc
  have a0 : 0 < last ρ := pos_iff_ne_zero.2 (last_ne hρ)
  obtain ⟨θ, hθ, hθ'⟩ : ∃ θ < last ρ, η ≤ d + θ := by
    rcases le_total η d with h | h
    · exact ⟨0, a0, by simpa using h⟩
    · refine ⟨η - d, ?_, (Ordinal.add_sub_cancel_of_le h).ge⟩
      rw [← add_lt_add_iff_left d, Ordinal.add_sub_cancel_of_le h, hd]; exact hη
  obtain ⟨u', b, M⟩ := H θ hθ
  have u0' : ∀ j, u' j ≠ 0 := fun j => (zero_le.trans_lt (b j).1).ne'
  have M' := M.shift u0 u0' d d
  refine ⟨fun j => d + u' j, fun j => ⟨hθ'.trans_lt ((add_lt_add_iff_left d).2 (b j).1), ?_⟩, ?_⟩
  · have := (add_lt_add_iff_left d).2 (b j).2; rwa [hd] at this
  · have e : (fun i => d + u i) = y := funext hu
    rw [e] at M'
    exact ⟨M'.mono, M'.rel, M'.low, fun j l => zero_le.trans_lt (M'.high j l), M'.lt, M'.row⟩

/-- Copies between `η` and `c`, if the last term grows from `ρ` to `c`. -/
theorem move_up (hl : last ρ < last c) {η : Ord} (hη : η < c) :
    ∃ y' : ι → Ord, (∀ j, η < y' j ∧ y' j < c) ∧ Moved R N (last ρ) 0 g y y' := by
  obtain ⟨d, hd, u, hu, u0, H, -⟩ := move_core hR h1 hA hρ hT g y hg hy hyc
  have a0 : 0 < last ρ := pos_iff_ne_zero.2 (last_ne hρ)
  have c0 : c ≠ 0 := (zero_le.trans_lt hT.1).ne'
  obtain ⟨e, he⟩ := last_split c0
  obtain ⟨ξ, θ, hθ, h2, h3⟩ : ∃ ξ θ, θ < last ρ ∧ η ≤ ξ + θ ∧ ξ + last ρ ≤ c := by
    rcases le_total η e with h | h
    · refine ⟨e, 0, a0, by simpa using h, ?_⟩
      have := (add_le_add_iff_left e).2 hl.le; rwa [he] at this
    · have l : η - e < last c := by
        rw [← add_lt_add_iff_left e, Ordinal.add_sub_cancel_of_le h, he]; exact hη
      refine ⟨e + last ρ * ((η - e) / last ρ), (η - e) % last ρ, Ordinal.mod_lt _ a0.ne', ?_, ?_⟩
      · rw [add_assoc, Ordinal.div_add_mod, Ordinal.add_sub_cancel_of_le h]
      · have q : last ρ * ((η - e) / last ρ) < last c := (Ordinal.mul_div_le _ _).trans_lt l
        have := (add_le_add_iff_left e).2 ((last_principal c0) q hl).le
        rwa [he, ← add_assoc] at this
  obtain ⟨u', b, M⟩ := H θ hθ
  have u0' : ∀ j, u' j ≠ 0 := fun j => (zero_le.trans_lt (b j).1).ne'
  have M' := M.shift u0 u0' d ξ
  refine ⟨fun j => ξ + u' j, fun j => ⟨h2.trans_lt ((add_lt_add_iff_left ξ).2 (b j).1),
    ((add_lt_add_iff_left ξ).2 (b j).2).trans_le h3⟩, ?_⟩
  have e' : (fun i => d + u i) = y := funext hu
  rw [e'] at M'
  exact ⟨M'.mono, M'.rel, M'.low, fun j l => zero_le.trans_lt (M'.high j l), M'.lt, M'.row⟩

/-- Copies between `η` and `c` with large last terms, if row `k ≥ 2` holds between the last terms of
`ρ` and `c`; points `p` with lower rows to `last c` get these rows to the last terms of the copies. -/
theorem move_up_two {k : ℕ} (k2 : 2 ≤ k) (kN : k < N) (hl : last ρ < last c) (hr : R k (last ρ) (last c)) {η ζ : Ord}
    (hη : η < c) (hζ : ζ < last c) {v : ℕ} (p : Fin v → Ord) (hp : ∀ l, p l < last c) :
    ∃ y' : ι → Ord, (∀ j, η < y' j ∧ y' j < c) ∧ Moved R N (last ρ) ζ g y y' ∧
      ∀ q, 1 ≤ q → q < k → ∀ l j, R q (p l) (last c) → R q (last ρ) (last (y j)) → R q (p l) (last (y' j)) := by
  obtain ⟨d, hd, u, hu, u0, -, H⟩ := move_core hR h1 hA hρ hT g y hg hy hyc
  have c0 : c ≠ 0 := (zero_le.trans_lt hT.1).ne'
  obtain ⟨e, he⟩ := last_split c0
  obtain ⟨θ, hθ, hθ'⟩ : ∃ θ < last c, η ≤ e + θ := by
    rcases le_total η e with h | h
    · exact ⟨0, pos_iff_ne_zero.2 (last_ne c0), by simpa using h⟩
    · refine ⟨η - e, ?_, (Ordinal.add_sub_cancel_of_le h).ge⟩
      rw [← add_lt_add_iff_left e, Ordinal.add_sub_cancel_of_le h, he]; exact hη
  obtain ⟨u', b, M, P⟩ := H k k2 kN hl hr v p hp (max θ ζ) (max_lt hθ hζ)
  have u0' : ∀ j, u' j ≠ 0 := fun j => (zero_le.trans_lt (b j).1).ne'
  have M' := M.shift u0 u0' d e
  refine ⟨fun j => e + u' j, fun j => ⟨hθ'.trans_lt ((add_lt_add_iff_left e).2
    ((le_max_left _ _).trans_lt (b j).1)), ?_⟩, ?_, ?_⟩
  · have := (add_lt_add_iff_left e).2 (b j).2; rwa [he] at this
  · have e' : (fun i => d + u i) = y := funext hu
    rw [e'] at M'
    exact ⟨M'.mono, M'.rel, M'.low, fun j l => (le_max_right _ _).trans_lt (M'.high j l), M'.lt, M'.row⟩
  · intro q q1 qk l j x z
    rw [last_add (u0' j)]
    rw [← hu j, last_add (u0 j)] at z
    exact P q q1 qk l j x z

end move

/-! ### Families of copies -/

theorem anc_one {a : ℕ → ℕ → ℕ} {r L j : ℕ} (h : Anc a 1 r L) (hj : 0 < j) (hl : r + j < L) : Anc a 1 r (r + j) :=
  ⟨show r < r + j by omega, h.2.2 _ hl (by omega) hl, fun x hx hr _ => h.2.2 x (by omega) hr (show x < L by omega)⟩

/-- `H t i`, for `t < n` and `i < s`, are values for the copies `0, …, n-1` of the columns `r + i`. -/
structure Fam (R : Rows) (N : ℕ) (a : ℕ → ℕ → ℕ) (r L s m₀ : ℕ) (f : ℕ → Ord) (n : ℕ) (H : ℕ → ℕ → Ord) : Prop where
  ne : ∀ t < n, ∀ i < s, H t i ≠ 0
  bot : ∀ p < r, ∀ t < n, ∀ i < s, f p < H t i
  ord : ∀ t < n, ∀ i j, i < j → j < s → H t i < H t j
  ordt : ∀ t t', t < t' → t' < n → ∀ i < s, ∀ j < s, H t i < H t' j
  within : ∀ t < n, ∀ k, 1 ≤ k → k ≤ N → ∀ i < s, ∀ j < s, Anc a k (r + i) (r + j) → T R k (H t i) (H t j)
  left : ∀ p < r, ∀ t < n, ∀ k, 1 ≤ k → k ≤ N → ∀ j < s, Anc a k p (r + j) → T R k (f p) (H t j)
  cross : ∀ t t', t < t' → t' < n → ∀ k, 1 ≤ k → k ≤ m₀ → ∀ i < s, ∀ j < s, Anc a k (r + i) L →
    (j = 0 ∨ Anc a k r (r + j)) → T R k (H t i) (H t' j)

section step

variable {a : ℕ → ℕ → ℕ} {r L m₀ : ℕ} {f : ℕ → Ord}

theorem Fam.assemble (hr : r < L) (hP : Anc a (m₀ + 1) r L) (hf : Rz R N a (L + 1) f) {n : ℕ} {H : ℕ → ℕ → Ord}
    (F : Fam R N a r L (L - r) m₀ f (n + 1) H) (top : ∀ t < n + 1, ∀ i < L - r, H t i < f L) :
    ∃ g, Rz R N (Ex a r L m₀) (ps r L n (L - r)) g ∧ ∀ p < ps r L n (L - r), g p < f L := by
  obtain ⟨s, hs⟩ : ∃ s, s = L - r := ⟨_, rfl⟩
  have s0 : 0 < s := by omega
  let g : ℕ → Ord := fun p => if p < r then f p else H ((p - r) / s) ((p - r) % s)
  have v1 : ∀ p < r, g p = f p := fun p hp => if_pos hp
  have v2 : ∀ t, ∀ i < s, g (ps r L t i) = H t i := fun t i hi => by
    have e : ps r L t i - r = i + s * t := by simp only [ps, ← hs]; rw [Nat.mul_comm]; omega
    have h : ¬ ps r L t i < r := by simp only [ps]; omega
    simp only [g, if_neg h, e, Nat.add_mul_div_left _ _ s0, Nat.div_eq_of_lt hi, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
  have cs : ∀ p < ps r L n (L - r), p < r ∨ ∃ t < n + 1, ∃ i < s, p = ps r L t i := fun p hp => by
    rcases ps_cases hr p with h | ⟨t, i, hi, rfl⟩
    · exact .inl h
    · refine .inr ⟨t, ?_, i, hs ▸ hi, rfl⟩
      by_contra c
      have : (n + 1) * (L - r) ≤ t * (L - r) := Nat.mul_le_mul_right _ (by omega)
      simp only [ps, Nat.succ_mul] at hp this; omega
  have lt' : ∀ t t', t' < t → ∀ i < s, ∀ j < s, ¬ ps r L t i < ps r L t' j := fun t t' h i hi j hj c =>
    absurd (ps_lt (r := r) (L := L) h (hs ▸ hj) (j := i)) (by omega)
  rw [← hs] at F top
  refine ⟨g, ⟨fun p hp => ?_, fun p q hpq hq => ?_, fun k k1 k2 p q hq hpq => ?_⟩, fun p hp => ?_⟩
  · rcases cs p hp with h | ⟨t, ht, i, hi, rfl⟩
    · rw [v1 p h]; exact hf.1 p (by omega)
    · rw [v2 t i hi]; exact F.ne t ht i hi
  · rcases cs p (hpq.trans hq) with h | ⟨t, ht, i, hi, rfl⟩ <;> rcases cs q hq with h' | ⟨t', ht', j, hj, rfl⟩
    · rw [v1 p h, v1 q h']; exact hf.2.1 p q hpq (by omega)
    · rw [v1 p h, v2 t' j hj]; exact F.bot p h t' ht' j hj
    · simp only [ps] at hpq; omega
    · rw [v2 t i hi, v2 t' j hj]
      rcases lt_trichotomy t t' with c | rfl | c
      · exact F.ordt t t' c ht' i hi j hj
      · exact F.ord t ht i j (ps_lt_same.1 hpq) hj
      · exact absurd hpq (lt' _ _ c i hi j hj)
  · have hlt := hpq.lt
    rcases cs p (hlt.trans hq) with h | ⟨t, ht, i, hi, rfl⟩ <;> rcases cs q hq with h' | ⟨t', ht', j, hj, rfl⟩
    · rw [v1 p h, v1 q h']; exact hf.2.2 k k1 k2 p q (by omega) ((anc_old (by omega) k p).1 hpq)
    · rw [v1 p h, v2 t' j hj]; exact F.left p h t' ht' k k1 k2 j hj ((copy_left hr hP t' h (hs ▸ hj)).1 hpq)
    · simp only [ps] at hlt; omega
    · rw [v2 t i hi, v2 t' j hj]
      rcases lt_trichotomy t t' with c | rfl | c
      · obtain ⟨c1, c2, c3⟩ := copy_cross hr hP c (hs ▸ hi) (hs ▸ hj) hpq
        exact F.cross t t' c ht' k k1 c1 i hi j hj c2 c3
      · exact F.within t ht k k1 k2 i hi j hj ((copy_within hr hP t (hs ▸ hi) (hs ▸ hj)).1 hpq)
      · exact absurd hlt (lt' _ _ c i hi j hj)
  · rcases cs p hp with h | ⟨t, ht, i, hi, rfl⟩
    · rw [v1 p h]; exact hf.2.1 p L (by omega) (Nat.lt_succ_self L)
    · rw [v2 t i hi]; exact top t ht i hi

/-- The last terms before `r` that are smaller than the one of `r`. -/
noncomputable def gl (r : ℕ) (f : ℕ → Ord) (p : Fin r) : Ord := if last (f p) < last (f r) then last (f p) else 0

theorem gl_lt (h : f r ≠ 0) (p : Fin r) : gl r f p < last (f r) := by
  unfold gl; split_ifs with c
  · exact c
  · exact pos_iff_ne_zero.2 (last_ne h)

/-- The relations from the columns before `r` pass to copies. -/
theorem left_ok (hR : presents A true R) (h1 : A 1) (hr : r < L) (hP : Anc a (m₀ + 1) r L) (hm : m₀ < N)
    (hf : Rz R N a (L + 1) f) {ζ : Ord} {ι : Type} {y y' : ι → Ord} (M : Moved R N (last (f r)) ζ (gl r f) y y')
    {p j k : ℕ} {x : ι} (hp : p < r) (hj : j < L - r) (k1 : 1 ≤ k) (k2 : k ≤ N) (hA : Anc a k p (r + j))
    (h : T R k (f p) (y x)) (l : f p < y' x) (l' : y' x < f L) : T R k (f p) (y' x) := by
  have r1 : Anc a 1 r L := hP.mono (by omega)
  have rj : j = 0 ∨ Anc a 1 r (r + j) := (Nat.eq_zero_or_pos j).imp id fun h => anc_one r1 h (by omega)
  have p1 : Anc a 1 p r := by
    rcases rj with rfl | h
    · exact hA.mono k1
    · exact (hA.mono k1).of_prev h.pred hp
  have t1 : T R 1 (f p) (y' x) :=
    T_between hR h1 (hf.2.2 1 le_rfl (by omega) p L (Nat.lt_succ_self L) (p1.trans r1)) l l'.le
  rcases Nat.lt_or_ge k 2 with c | c
  · obtain rfl : k = 1 := by omega
    exact t1
  have p2 : Anc a 2 p r := by
    rcases rj with rfl | h
    · exact hA.mono c
    · exact (hA.mono c).of_prev h hp
  have e : gl r f ⟨p, hp⟩ = last (f p) := if_pos (hf.2.2 2 (by omega) (by omega) p r (by omega) p2).2
  have t2 : T R 2 (f p) (y' x) := ⟨t1, by
    have := M.lt ⟨p, hp⟩ x (by rw [e]; exact T_last c h); rwa [e] at this⟩
  rcases Nat.lt_or_ge k 3 with c' | c'
  · obtain rfl : k = 2 := by omega
    exact t2
  refine T_mk c' t2 ?_
  have := M.row (k - 1) (by omega) (by omega) ⟨p, hp⟩ x (by rw [e]; exact T_row c' h)
  rwa [e] at this

/-- The block itself is a family with one copy. -/
theorem fam_one (hr : r < L) (hf : Rz R N a (L + 1) f) : Fam R N a r L (L - r) m₀ f 1 (fun _ i => f (r + i)) where
  ne _ _ i hi := hf.1 _ (by omega)
  bot p hp _ _ i hi := hf.2.1 _ _ (by omega) (by omega)
  ord _ _ i j h hj := hf.2.1 _ _ (by omega) (by omega)
  ordt t t' h h' := by omega
  within _ _ k k1 k2 i hi j hj h := hf.2.2 k k1 k2 _ _ (by omega) h
  left p hp _ _ k k1 k2 j hj h := hf.2.2 k k1 k2 _ _ (by omega) h
  cross t t' h h' := by omega

/-! ### Lowest nonzero row 1: copies below -/

theorem fam_down (hR : presents A true R) (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k) (hr : r < L)
    (hP : Anc a (0 + 1) r L) (hm : 0 < N) (hf : Rz R N a (L + 1) f) (n : ℕ) :
    ∃ H, Fam R N a r L (L - r) 0 f n H ∧ ∀ t < n, ∀ i < L - r, H t i < f r := by
  have ρ0 := hf.1 r (by omega)
  have hT := hf.2.2 1 le_rfl hm r L (Nat.lt_succ_self L) hP
  induction n with
  | zero => exact ⟨fun _ _ => 0, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega⟩
  | succ n ih =>
    obtain ⟨H, F, top⟩ := ih
    obtain ⟨η, hη, e1, e2⟩ : ∃ η < f r, (∀ p < r, f p ≤ η) ∧ ∀ t < n, ∀ i < L - r, H t i ≤ η := by
      rcases Nat.eq_zero_or_pos n with rfl | n0
      · rcases Nat.eq_zero_or_pos r with rfl | r0
        · exact ⟨0, pos_iff_ne_zero.2 ρ0, by omega, by omega⟩
        · refine ⟨f (r - 1), hf.2.1 _ _ (by omega) (by omega), fun p hp => ?_, by omega⟩
          rcases Nat.eq_or_lt_of_le (show p ≤ r - 1 by omega) with rfl | h
          · exact le_rfl
          · exact (hf.2.1 _ _ h (by omega)).le
      · refine ⟨H (n - 1) (L - r - 1), top _ (by omega) _ (by omega), fun p hp => (F.bot p hp _ (by omega) _ (by omega)).le,
          fun t ht i hi => ?_⟩
        rcases Nat.eq_or_lt_of_le (show t ≤ n - 1 by omega) with rfl | h
        · rcases Nat.eq_or_lt_of_le (show i ≤ L - r - 1 by omega) with rfl | h
          · exact le_rfl
          · exact (F.ord _ ht _ _ h (by omega)).le
        · exact (F.ordt _ _ h (by omega) _ hi _ (by omega)).le
    obtain ⟨y', b, M⟩ := move_down hR h1 hA ρ0 hT (gl r f) (fun i : Fin (L - r) => f (r + i)) (gl_lt ρ0)
      (fun j => by
        rcases Nat.eq_zero_or_pos j.val with h | h
        · simp [h]
        · exact (hf.2.1 r (r + j) (by omega) (by omega)).le)
      (fun j => hf.2.1 (r + j) L (by omega) (Nat.lt_succ_self L)) hη
    let H' : ℕ → ℕ → Ord := fun t i => if t < n then H t i else if h : i < L - r then y' ⟨i, h⟩ else 0
    have v1 : ∀ t < n, ∀ i, H' t i = H t i := fun t ht i => if_pos ht
    have v2 : ∀ i (hi : i < L - r), H' n i = y' ⟨i, hi⟩ := fun i hi => by simp [H', hi]
    have cs : ∀ t < n + 1, t < n ∨ t = n := fun t ht => by omega
    refine ⟨H', ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega⟩, ?_⟩
    · intro t ht i hi
      rcases cs t ht with h | rfl
      · rw [v1 t h]; exact F.ne t h i hi
      · rw [v2 i hi]; exact (zero_le.trans_lt (b _).1).ne'
    · intro p hp t ht i hi
      rcases cs t ht with h | rfl
      · rw [v1 t h]; exact F.bot p hp t h i hi
      · rw [v2 i hi]; exact (e1 p hp).trans_lt (b _).1
    · intro t ht i j hij hj
      rcases cs t ht with h | rfl
      · rw [v1 t h, v1 t h]; exact F.ord t h i j hij hj
      · rw [v2 i (hij.trans hj), v2 j hj]; exact M.mono _ _ (hf.2.1 _ _ (by simp only; omega) (by simp only; omega))
    · intro t t' h ht' i hi j hj
      rcases cs t' ht' with h' | rfl
      · rw [v1 t (h.trans h'), v1 t' h']; exact F.ordt t t' h h' i hi j hj
      · rw [v1 t h, v2 j hj]; exact (e2 t h i hi).trans_lt (b _).1
    · intro t ht k k1 k2 i hi j hj hij
      rcases cs t ht with h | rfl
      · rw [v1 t h, v1 t h]; exact F.within t h k k1 k2 i hi j hj hij
      · rw [v2 i hi, v2 j hj]; exact M.rel k k2 ⟨i, hi⟩ ⟨j, hj⟩ (hf.2.2 k k1 k2 _ _ (by omega) hij)
    · intro p hp t ht k k1 k2 j hj hij
      rcases cs t ht with h | rfl
      · rw [v1 t h]; exact F.left p hp t h k k1 k2 j hj hij
      · rw [v2 j hj]
        exact left_ok hR h1 hr hP hm hf M (x := ⟨j, hj⟩) hp hj k1 k2 hij (hf.2.2 k k1 k2 _ _ (by omega) hij)
          ((e1 p hp).trans_lt (b _).1) ((b _).2.trans (hf.2.1 r L hr (Nat.lt_succ_self L)))
    · intro t ht i hi
      rcases cs t ht with h | rfl
      · rw [v1 t h]; exact top t h i hi
      · rw [v2 i hi]; exact (b _).2

/-- Families below `ρ` get the block itself as their last copy. -/
theorem Fam.snoc (hr : r < L) (hf : Rz R N a (L + 1) f) {n : ℕ} {H : ℕ → ℕ → Ord} (F : Fam R N a r L (L - r) 0 f n H)
    (top : ∀ t < n, ∀ i < L - r, H t i < f r) :
    ∃ H', Fam R N a r L (L - r) 0 f (n + 1) H' ∧ ∀ t < n + 1, ∀ i < L - r, H' t i < f L := by
  have B := fam_one (R := R) (N := N) (m₀ := 0) hr hf
  let H' : ℕ → ℕ → Ord := fun t i => if t < n then H t i else f (r + i)
  have v1 : ∀ t < n, ∀ i, H' t i = H t i := fun t ht i => if_pos ht
  have v2 : ∀ i, H' n i = f (r + i) := fun i => by simp [H']
  have cs : ∀ t < n + 1, t < n ∨ t = n := fun t ht => by omega
  refine ⟨H', ⟨?_, ?_, ?_, ?_, ?_, ?_, by omega⟩, ?_⟩
  · intro t ht i hi
    rcases cs t ht with h | rfl
    · rw [v1 t h]; exact F.ne t h i hi
    · rw [v2 i]; exact B.ne 0 Nat.one_pos i hi
  · intro p hp t ht i hi
    rcases cs t ht with h | rfl
    · rw [v1 t h]; exact F.bot p hp t h i hi
    · rw [v2 i]; exact B.bot p hp 0 Nat.one_pos i hi
  · intro t ht i j hij hj
    rcases cs t ht with h | rfl
    · rw [v1 t h, v1 t h]; exact F.ord t h i j hij hj
    · rw [v2 i, v2 j]; exact B.ord 0 Nat.one_pos i j hij hj
  · intro t t' h ht' i hi j hj
    rcases cs t' ht' with h' | rfl
    · rw [v1 t (h.trans h'), v1 t' h']; exact F.ordt t t' h h' i hi j hj
    · rw [v1 t h, v2 j]
      refine (top t h i hi).trans_le ?_
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · simp
      · exact (hf.2.1 r (r + j) (by omega) (by omega)).le
  · intro t ht k k1 k2 i hi j hj hij
    rcases cs t ht with h | rfl
    · rw [v1 t h, v1 t h]; exact F.within t h k k1 k2 i hi j hj hij
    · rw [v2 i, v2 j]; exact B.within 0 Nat.one_pos k k1 k2 i hi j hj hij
  · intro p hp t ht k k1 k2 j hj hij
    rcases cs t ht with h | rfl
    · rw [v1 t h]; exact F.left p hp t h k k1 k2 j hj hij
    · rw [v2 j]; exact B.left p hp 0 Nat.one_pos k k1 k2 j hj hij
  · intro t ht i hi
    rcases cs t ht with h | rfl
    · rw [v1 t h]; exact (top t h i hi).trans (hf.2.1 r L hr (Nat.lt_succ_self L))
    · rw [v2 i]; exact hf.2.1 _ L (by omega) (Nat.lt_succ_self L)

/-! ### Lowest nonzero row 2 or 3: copies above -/

theorem fam_up (hR : presents A true R) (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k) (hr : r < L)
    (hP : Anc a (m₀ + 1) r L) (hm : m₀ < N) (h0 : 1 ≤ m₀) (hf : Rz R N a (L + 1) f) (n : ℕ) :
    ∃ H, Fam R N a r L (L - r) m₀ f (n + 1) H ∧ (∀ t < n + 1, ∀ i < L - r, f r ≤ H t i ∧ H t i < f L) ∧
      ∀ i, H 0 i = f (r + i) := by
  have ρ0 := hf.1 r (by omega)
  have hT := hf.2.2 _ (Nat.succ_pos _) hm r L (Nat.lt_succ_self L) hP
  have hl : last (f r) < last (f L) := T_last (by omega) hT
  have ge : ∀ i < L - r, f r ≤ f (r + i) := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simp
    · exact (hf.2.1 r (r + i) (by omega) (by omega)).le
  have lt : ∀ i < L - r, f (r + i) < f L := fun i hi => hf.2.1 _ L (by omega) (Nat.lt_succ_self L)
  have B := fam_one (R := R) (N := N) (m₀ := m₀) hr hf
  induction n with
  | zero => exact ⟨_, B, fun t _ i hi => ⟨ge i hi, lt i hi⟩, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨H, F, top, H0⟩ := ih
    -- the relations from `r` to the later copies
    have bg : ∀ k, 2 ≤ k → k ≤ m₀ → ∀ t < n + 1, ∀ j < L - r, (j = 0 ∨ Anc a k r (r + j)) →
        last (f r) ≤ last (H t j) ∧ (3 ≤ k → R (k - 1) (last (f r)) (last (H t j))) := by
      intro k k2 km t ht j hj c
      have key : j = 0 ∧ t = 0 ∨ T R k (f r) (H t j) := by
        rcases Nat.eq_zero_or_pos t with rfl | t0
        · rcases c with rfl | c
          · exact .inl ⟨rfl, rfl⟩
          · rw [H0]; exact .inr (hf.2.2 k (by omega) (by omega) _ _ (by omega) c)
        · have := F.cross 0 t t0 ht k (by omega) km 0 (by omega) j hj (hP.mono (by omega)) c
          rw [H0] at this; exact .inr this
      rcases key with ⟨rfl, rfl⟩ | h
      · rw [H0]
        exact ⟨le_rfl, fun h3 => Proofs.N61.row_reflexive hR (by omega) (hA _ (by omega) (by omega)) _⟩
      · exact ⟨(T_last k2 h).le, fun h3 => T_row h3 h⟩
    -- the copies of the whole family
    let ι := Fin (n + 1) × Fin (L - r)
    let y : ι → Ord := fun q => H q.1 q.2
    have hη : f (L - 1) < f L := hf.2.1 _ _ (by omega) (Nat.lt_succ_self L)
    have eη : ∀ i < L - r, f (r + i) ≤ f (L - 1) := fun i hi => by
      rcases Nat.eq_or_lt_of_le (show r + i ≤ L - 1 by omega) with h | h
      · rw [h]
      · exact (hf.2.1 _ _ h (by omega)).le
    obtain ⟨y', b, ζ, M, hζ, hq⟩ : ∃ y' : ι → Ord, (∀ q, f (L - 1) < y' q ∧ y' q < f L) ∧ ∃ ζ,
        Moved R N (last (f r)) ζ (gl r f) y y' ∧ (2 ≤ m₀ → ∀ i < L - r, last (f (r + i)) < last (f L) →
          last (f (r + i)) ≤ ζ) ∧ ∀ q, 1 ≤ q → q < m₀ → ∀ i < L - r, last (f (r + i)) < last (f L) → ∀ x,
            R q (last (f (r + i))) (last (f L)) → R q (last (f r)) (last (y x)) → R q (last (f (r + i))) (last (y' x)) := by
      have hT1 := T_one (Nat.succ_pos _) hT
      rcases Nat.lt_or_ge m₀ 2 with c | c
      · obtain ⟨y', b, M⟩ := move_up hR h1 hA ρ0 hT1 (gl r f) y (gl_lt ρ0) (fun q => (top _ q.1.2 _ q.2.2).1)
          (fun q => (top _ q.1.2 _ q.2.2).2) hl hη
        exact ⟨y', b, 0, M, fun h => by omega, fun q _ _ => by omega⟩
      · have l0 : 0 < last (f L) := pos_iff_ne_zero.2 (last_ne (hf.1 L (Nat.lt_succ_self L)))
        let w : ℕ → Ord := fun i => if last (f (r + i)) < last (f L) then last (f (r + i)) else 0
        have hw : ∀ i, w i < last (f L) := fun i => by
          simp only [w]; split_ifs with c
          · exact c
          · exact l0
        have hζ : (Finset.range (L - r)).sup w < last (f L) := (Finset.sup_lt_iff l0).2 fun i _ => hw i
        obtain ⟨y', b, M, P⟩ := move_up_two hR h1 hA ρ0 hT1 (gl r f) y (gl_lt ρ0) (fun q => (top _ q.1.2 _ q.2.2).1)
          (fun q => (top _ q.1.2 _ q.2.2).2) c hm hl (T_row (by omega) hT) hη hζ (fun i : Fin (L - r) => w i)
          (fun i => hw i)
        refine ⟨y', b, _, M, fun _ i hi l => ?_, fun q q1 qm i hi l x h h' => ?_⟩
        · have := Finset.le_sup (f := w) (Finset.mem_range.2 hi)
          simpa only [w, if_pos l] using this
        · have := P q q1 qm ⟨i, hi⟩ x (by simpa only [w, if_pos l] using h) h'
          simpa only [w, if_pos l] using this
    let H' : ℕ → ℕ → Ord := fun t i => if t = 0 then f (r + i) else
      if h : t - 1 < n + 1 ∧ i < L - r then y' (⟨t - 1, h.1⟩, ⟨i, h.2⟩) else 0
    have v1 : ∀ i, H' 0 i = f (r + i) := fun i => if_pos rfl
    have v2 : ∀ t (ht : t < n + 1) i (hi : i < L - r), H' (t + 1) i = y' (⟨t, ht⟩, ⟨i, hi⟩) := fun t ht i hi => by
      have h : t + 1 - 1 < n + 1 ∧ i < L - r := ⟨ht, hi⟩
      exact (if_neg (Nat.succ_ne_zero t)).trans (dif_pos h)
    refine ⟨H', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro (_ | t) ht i hi
      · rw [v1]; exact hf.1 _ (by omega)
      · rw [v2 t (by omega) i hi]; exact (zero_le.trans_lt (b _).1).ne'
    · rintro p hp (_ | t) ht i hi
      · rw [v1]; exact hf.2.1 _ _ (by omega) (by omega)
      · rw [v2 t (by omega) i hi]; exact (hf.2.1 _ _ (by omega) (by omega)).trans (b _).1
    · rintro (_ | t) ht i j hij hj
      · rw [v1, v1]; exact hf.2.1 _ _ (by omega) (by omega)
      · rw [v2 t (by omega) i (hij.trans hj), v2 t (by omega) j hj]
        exact M.mono _ _ (F.ord t (by omega) i j hij hj)
    · rintro (_ | t) (_ | t') h ht' i hi j hj
      · omega
      · rw [v1, v2 t' (by omega) j hj]; exact (eη i hi).trans_lt (b _).1
      · omega
      · rw [v2 t (by omega) i hi, v2 t' (by omega) j hj]
        exact M.mono _ _ (F.ordt t t' (by omega) (by omega) i hi j hj)
    · rintro (_ | t) ht k k1 k2 i hi j hj hij
      · rw [v1, v1]; exact hf.2.2 k k1 k2 _ _ (by omega) hij
      · rw [v2 t (by omega) i hi, v2 t (by omega) j hj]
        exact M.rel k k2 _ _ (F.within t (by omega) k k1 k2 i hi j hj hij)
    · rintro p hp (_ | t) ht k k1 k2 j hj hij
      · rw [v1]; exact hf.2.2 k k1 k2 _ _ (by omega) hij
      · rw [v2 t (by omega) j hj]
        exact left_ok hR h1 hr hP hm hf M hp hj k1 k2 hij (F.left p hp t (by omega) k k1 k2 j hj hij)
          ((hf.2.1 _ _ (by omega) (by omega)).trans (b _).1) (b _).2
    · rintro (_ | t) (_ | t') h ht' k k1 k2 i hi j hj hij c
      · omega
      · rw [v1, v2 t' (by omega) j hj]
        have t1 := T_between hR h1 (hf.2.2 1 le_rfl (by omega) _ L (Nat.lt_succ_self L) (hij.mono k1))
          ((eη i hi).trans_lt (b (⟨t', by omega⟩, ⟨j, hj⟩)).1) (b _).2.le
        rcases Nat.lt_or_ge k 2 with c' | c'
        · obtain rfl : k = 1 := by omega
          exact t1
        have hc := hf.2.2 k k1 (by omega) _ L (Nat.lt_succ_self L) hij
        obtain ⟨g1, g2⟩ := bg k c' k2 t' (by omega) j hj c
        have t2 : T R 2 (f (r + i)) (y' (⟨t', by omega⟩, ⟨j, hj⟩)) :=
          ⟨t1, (hζ (by omega) i hi (T_last c' hc)).trans_lt (M.high _ g1)⟩
        rcases Nat.lt_or_ge k 3 with c3 | c3
        · obtain rfl : k = 2 := by omega
          exact t2
        · exact T_mk c3 t2 (hq (k - 1) (by omega) (by omega) i hi (T_last c' hc) _ (T_row c3 hc) (g2 c3))
      · omega
      · rw [v2 t (by omega) i hi, v2 t' (by omega) j hj]
        exact M.rel k (by omega) _ _ (F.cross t t' (by omega) (by omega) k k1 k2 i hi j hj hij c)
    · rintro (_ | t) ht i hi
      · rw [v1]; exact ⟨ge i hi, lt i hi⟩
      · rw [v2 t (by omega) i hi]
        exact ⟨((ge 0 (by omega)).trans (eη 0 (by omega))).trans (b _).1.le, (b _).2⟩
    · exact v1

/-- **The step.** -/
theorem add_step (hR : presents A true R) (h1 : A 1) (hA : ∀ k, 1 ≤ k → k < N → A k) (hr : r < L)
    (hP : Anc a (m₀ + 1) r L) (hm : m₀ < N) (hf : Rz R N a (L + 1) f) (n : ℕ) :
    ∃ g, Rz R N (Ex a r L m₀) (ps r L n (L - r)) g ∧ ∀ p < ps r L n (L - r), g p < f L := by
  rcases Nat.eq_zero_or_pos m₀ with rfl | h0
  · obtain ⟨H, F, top⟩ := fam_down hR h1 hA hr hP hm hf n
    obtain ⟨H', F', top'⟩ := F.snoc hr hf top
    exact F'.assemble hr hP hf top'
  · obtain ⟨H, F, top, -⟩ := fam_up hR h1 hA hr hP hm h0 hf n
    exact F.assemble hr hP hf fun t ht i hi => (top t ht i hi).2

end step

end LogicUnity.CrossRepo.PatMat.Add
