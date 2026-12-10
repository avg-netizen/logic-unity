import LogicUnity.Lanes.OpusA.ReachVeblen
import LogicUnity.TrackA.BridgeArc

/-!
# LogicUnity.Lanes.OpusA.ReachShape

The reflection-side lower bound for **every** single-arc shape with finite exponents.

For a list of exponents `es`, `τ = shapeOrd es = ω^e₁ + ω^e₂ + …` (the shape of notes
A-R36, the same function as in `BridgeArc`).  In the Σ₁ language, `w ≥ u·τ` is expressed
by a chain `z₀ = u`, `z_j + z_{j+1} = z_{j+1}` (so `z_j ≥ u·ω^j`) and partial sums
`p_i = z_{e_i} + p_{i+1}` (`psum`).  With it:

* `pull_shape` — the Σ₁ reflection step for `x ≤₁ x·τ + ν`;
* `levelG` — **for `1 ≤ ξ < ω^ω`: if `y > 0`, `y·(1+ξ) ≤ w` and `y ≤₁ w`, then
  `y ∈ range φ(ξ, ·)`**; so `φ(ξ, 0) ≤ y`;
* `veblen_le_of_reach_shape` — every realization of a single-arc pattern
  `a ≤₁ top` with `top ≥ a·τ` has `φ(−1+τ, 0) ≤ a` (stated with `1 + ξ = τ`).
-/

namespace LogicUnity.Lanes.OpusA

open OriginalProblems.Patterns Ordinal Order LogicUnity.TrackA.Raw

variable {allowed : ℕ → Prop} {R : Rows}

/-! ### The formula -/

/-- `w j + w (j+1) = w (j+1)` for all `j < n`. -/
def zchain : ℕ → Matrix
  | 0 => .eqn 0 0
  | j + 1 => .conj (zchain j) (.add j (j + 1) (j + 1))

theorem zchain_inScope : ∀ j N, j < N → (zchain j).inScope N
  | 0, N, h => by simp only [zchain, Matrix.inScope]; omega
  | j + 1, N, h => by
      simp only [zchain, Matrix.inScope]
      exact ⟨zchain_inScope j N (by omega), by omega, by omega, by omega⟩

theorem zchain_eval (w : ℕ → Ord) : ∀ j,
    (zchain j).eval R allowed true w ↔ ∀ i < j, w i + w (i + 1) = w (i + 1)
  | 0 => by simp [zchain, Matrix.eval]
  | j + 1 => by
      simp only [zchain, Matrix.eval, zchain_eval w j, true_and]
      constructor
      · rintro ⟨h, h'⟩ i hi
        rcases Nat.lt_or_ge i j with hi' | hi'
        · exact h i hi'
        · obtain rfl : i = j := by omega
          exact h'
      · intro h; exact ⟨fun i hi => h i (by omega), h j (by omega)⟩

theorem natCast_opow_succ (j : ℕ) : ω ^ ((j + 1 : ℕ) : Ord) = ω ^ (j : Ord) * ω := by
  rw [Nat.cast_succ, opow_add_one]

theorem zchain_sound (w : ℕ → Ord) (n : ℕ) (h : ∀ i < n, w i + w (i + 1) = w (i + 1)) :
    ∀ j ≤ n, w 0 * ω ^ (j : Ord) ≤ w j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [natCast_opow_succ, ← mul_assoc]
    exact (mul_le_mul_right' (ih (by omega)) ω).trans
      (add_eq_right_iff_mul_omega0_le.1 (h j (by omega)))

/-- `p_i = z_{e_i} + p_{i+1}`, with `p_i` at index `b + i`. -/
def psum (b : ℕ) : List ℕ → ℕ → Matrix
  | [], _ => .eqn 0 0
  | e :: es, i => .conj (.add e (b + i + 1) (b + i)) (psum b es (i + 1))

theorem psum_inScope (b N : ℕ) : ∀ (es : List ℕ) (i : ℕ), b + i + es.length < N →
    (∀ e ∈ es, e < N) → (psum b es i).inScope N
  | [], i, h, _ => by simp only [psum, Matrix.inScope]; omega
  | e :: es, i, h, he => by
      simp only [psum, Matrix.inScope, List.length_cons] at h ⊢
      exact ⟨⟨he e (by simp), by omega, by omega⟩,
        psum_inScope b N es (i + 1) (by omega) (fun e' h' => he e' (by simp [h']))⟩

theorem psum_sound (b : ℕ) (u : Ord) (w : ℕ → Ord) :
    ∀ (es : List ℕ) (i : ℕ), (psum b es i).eval R allowed true w →
      (∀ e ∈ es, u * ω ^ (e : Ord) ≤ w e) → u * shapeOrd es ≤ w (b + i)
  | [], i, _, _ => by simp [shapeOrd]
  | e :: es, i, h, he => by
      simp only [psum, Matrix.eval] at h
      obtain ⟨⟨-, ha⟩, hr⟩ := h
      have ih := psum_sound b u w es (i + 1) hr (fun e' h' => he e' (by simp [h']))
      rw [shapeOrd, mul_add, ← ha]
      exact add_le_add (he e (by simp)) ih

theorem psum_witness (b : ℕ) (x : Ord) (w : ℕ → Ord) :
    ∀ (es : List ℕ) (i : ℕ), (∀ j ≤ es.length, w (b + i + j) = x * shapeOrd (es.drop j)) →
      (∀ e ∈ es, w e = x * ω ^ (e : Ord)) → (psum b es i).eval R allowed true w
  | [], i, _, _ => by simp [psum, Matrix.eval]
  | e :: es, i, hw, he => by
      simp only [psum, Matrix.eval]
      refine ⟨⟨trivial, ?_⟩, psum_witness b x w es (i + 1) ?_ (fun e' h' => he e' (by simp [h']))⟩
      · have h0 := hw 0 (by simp)
        have h1 := hw 1 (by simp)
        simp only [add_zero, List.drop_zero, List.drop_one, List.tail_cons] at h0 h1
        rw [he e (by simp), h1, h0, shapeOrd, mul_add]
      · intro j hj
        have := hw (j + 1) (by simp; omega)
        rw [show b + i + (j + 1) = b + (i + 1) + j by omega, List.drop_succ_cons] at this
        exact this

/-- The largest exponent of a list. -/
def maxl : List ℕ → ℕ
  | [] => 0
  | e :: es => max e (maxl es)

theorem le_maxl : ∀ (es : List ℕ), ∀ e ∈ es, e ≤ maxl es
  | [], e, h => by simp at h
  | a :: es, e, h => by
      simp only [List.mem_cons, maxl] at h ⊢
      rcases h with rfl | h
      · omega
      · have := le_maxl es e h; omega

theorem opow_le_shapeOrd : ∀ (es : List ℕ), ∀ e ∈ es, ω ^ (e : Ord) ≤ shapeOrd es
  | [], e, h => by simp at h
  | a :: es, e, h => by
      simp only [List.mem_cons] at h
      rw [shapeOrd]
      rcases h with rfl | h
      · exact le_self_add
      · exact (opow_le_shapeOrd es e h).trans le_add_self

theorem opow_maxl_le_shapeOrd : ∀ (es : List ℕ), es ≠ [] → ω ^ (maxl es : Ord) ≤ shapeOrd es
  | [], h => absurd rfl h
  | a :: es, _ => by
      rw [maxl]
      rcases le_total a (maxl es) with hle | hle
      · rw [max_eq_right hle]
        rcases eq_or_ne es [] with rfl | hne
        · simp only [maxl] at hle ⊢
          rw [shapeOrd]; exact (opow_le_opow_right omega0_pos (by exact_mod_cast Nat.zero_le a)).trans le_self_add
        · exact (opow_maxl_le_shapeOrd es hne).trans (by rw [shapeOrd]; exact le_add_self)
      · rw [max_eq_left hle, shapeOrd]; exact le_self_add

theorem shapeOrd_pos (es : List ℕ) (h : es ≠ []) : 0 < shapeOrd es :=
  lt_of_lt_of_le (opow_pos _ omega0_pos) (opow_maxl_le_shapeOrd es h)

theorem shapeOrd_drop_le : ∀ (es : List ℕ) (i : ℕ), shapeOrd (es.drop i) ≤ shapeOrd es
  | es, 0 => by simp
  | [], i + 1 => by simp
  | e :: es, i + 1 => by
      simp only [List.drop_succ_cons, shapeOrd]; exact (shapeOrd_drop_le es i).trans le_add_self

/-- The Σ₁ reflection step for a shape `τ = shapeOrd es`. -/
theorem pull_shape (hR : presents allowed true R) (h1 : allowed 1) (es : List ℕ)
    (hne : es ≠ []) {x c L ν : Ord} (hxc : R 1 x c) (hc : x * shapeOrd es + ν < c)
    (hL : L < x) (hν : ν < x) :
    ∃ y w, y < x ∧ L < y ∧ ν ≤ y ∧ y * shapeOrd es ≤ w ∧ R 1 y (w + ν) := by
  set E := maxl es with hE
  set r := es.length with hr
  have hEe : ∀ e ∈ es, e ≤ E := le_maxl es
  have hxle : x ≤ x * shapeOrd es + ν :=
    (le_mul_left x (shapeOrd_pos es hne)).trans le_self_add
  have hxx : R 1 x (x * shapeOrd es + ν) := row1_mono hR h1 hxc hxle hc.le
  set K := E + r + 3 with hK
  let p : Matrix := .conj (.neg (.le 0 K)) (.conj (.le (K + 1) 0)
    (.conj (zchain E) (.conj (psum (E + 1) es 0) (.conj (.add (E + 1) (K + 1) (E + r + 2))
      (.row 1 0 (E + r + 2))))))
  have hs : p.inScope (K + 2) := by
    simp only [p, Matrix.inScope]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, zchain_inScope E _ (by omega),
      psum_inScope (E + 1) _ es 0 (by omega) (fun e he => by have := hEe e he; omega),
      ⟨by omega, by omega, by omega⟩, by omega, by omega⟩
  let v : ℕ → Ord := fun i => if i = 0 then L else ν
  let W : ℕ → Ord := fun n =>
    if n ≤ E then x * ω ^ (n : Ord) else
    if n ≤ E + 1 + r then x * shapeOrd (es.drop (n - (E + 1))) else x * shapeOrd es + ν
  let t : Fin K → Ord := fun i => W i.val
  have henv : ∀ n (hn : n < K), env K t v n = W n := fun n hn => by rw [env_lt hn]
  have hv0 : ∀ t : Fin K → Ord, env K t v K = L := fun t => by
    have := env_add K t v 0; simpa [v] using this
  have hv1 : ∀ t : Fin K → Ord, env K t v (K + 1) = ν := fun t => by
    have := env_add K t v 1; simpa [v] using this
  have hWz : ∀ n ≤ E, W n = x * ω ^ (n : Ord) := fun n hn => by simp only [W]; rw [if_pos hn]
  have hWp : ∀ i ≤ r, W (E + 1 + i) = x * shapeOrd (es.drop i) := fun i hi => by
    simp only [W]; rw [if_neg (by omega), if_pos (by omega)]; congr 3; omega
  have hWtop : W (E + r + 2) = x * shapeOrd es + ν := by
    simp only [W]; rw [if_neg (by omega), if_neg (by omega)]
  have ht_lt : ∀ i, t i < c := by
    intro i
    simp only [t, W]
    split_ifs with h h'
    · refine lt_of_le_of_lt ?_ (lt_of_le_of_lt le_self_add hc)
      exact mul_le_mul_left' ((opow_le_opow_right omega0_pos (by exact_mod_cast h)).trans
        (opow_maxl_le_shapeOrd es hne)) x
    · exact lt_of_le_of_lt ((mul_le_mul_left' (shapeOrd_drop_le _ _) x).trans le_self_add) hc
    · exact hc
  have h0 : env K t v 0 = x := by rw [henv 0 (by omega), hWz 0 (Nat.zero_le _)]; simp
  have hp0 : W (E + 1) = x * shapeOrd es := by have := hWp 0 (Nat.zero_le _); simpa using this
  have hp : p.eval R allowed true (env K t v) := by
    simp only [p, Matrix.eval]
    refine ⟨?_, ?_, ?_, ?_, ⟨trivial, ?_⟩, h1, ?_⟩
    · rw [h0, hv0]; exact not_le.2 hL
    · rw [h0, hv1]; exact hν.le
    · rw [zchain_eval]
      intro i hi
      rw [henv i (by omega), henv (i + 1) (by omega), hWz i (by omega), hWz (i + 1) (by omega),
        ← mul_add, add_eq_right_iff_mul_omega0_le.2 (natCast_opow_succ i).ge]
    · refine psum_witness (E + 1) x _ es 0 ?_ ?_
      · intro j hj
        rw [show E + 1 + 0 + j = E + 1 + j by omega, henv _ (by omega), hWp j hj]
      · intro e he
        rw [henv e (by have := hEe e he; omega), hWz e (hEe e he)]
    · rw [henv (E + 1) (by omega), henv (E + r + 2) (by omega), hv1, hWtop, hp0]
    · rw [h0, henv _ (by omega), hWtop]; exact hxx
  obtain ⟨t', ht', he⟩ := pull hR h1 hxc K 2 p hs v
    (by intro i hi; rcases i with _ | _ | i <;> simp_all [v]) t ht_lt hp
  simp only [p, Matrix.eval] at he
  obtain ⟨hg, hl, hz, hps, ⟨-, ha⟩, -, hr'⟩ := he
  rw [zchain_eval] at hz
  have hzs := zchain_sound _ E hz
  have hpsum := psum_sound (E + 1) (env K t' v 0) (env K t' v) es 0 hps
    (fun e he => hzs e (hEe e he))
  rw [hv0] at hg
  rw [hv1] at hl ha
  refine ⟨env K t' v 0, env K t' v (E + 1), ?_, not_le.1 hg, hl, ?_, ?_⟩
  · rw [env_lt (by omega)]; exact ht' _
  · simpa using hpsum
  · rw [ha]; exact hr'

/-! ### The induction on the level -/

theorem shape_closure (hR : presents allowed true R) (h1 : allowed 1) (es : List ℕ)
    (hne : es ≠ []) (o : Ord)
    (hrange : ∀ y w : Ord, 0 < y → y * shapeOrd es ≤ w → R 1 y w → ∃ ζ, veblen o ζ = y) :
    ∀ ν x w : Ord, x * shapeOrd es ≤ w → R 1 x (w + ν) → ν ≤ x →
      ∀ ν' < ν, ∀ η, veblen o η < x → veblen o (η + ω ^ ν') < x := by
  intro ν
  induction ν using WellFoundedLT.induction with
  | ind ν ih =>
  intro x w hxw hx hνx ν' hν' η hη
  obtain ⟨y, w', hyx, hLy, hνy, hyw, hy⟩ := pull_shape hR h1 es hne hx
    (lt_of_le_of_lt (add_le_add_left hxw _) ((add_lt_add_iff_left _).2 hν')) hη
    (lt_of_lt_of_le hν' hνx)
  have hy0 : 0 < y := lt_of_le_of_lt (by simp) hLy
  obtain ⟨ζ, rfl⟩ := hrange _ w' hy0 hyw (row1_mono hR h1 hy
    ((le_mul_left _ (shapeOrd_pos es hne)).trans hyw) le_self_add)
  by_cases h0 : ν' = 0
  · subst h0
    rw [opow_zero]
    have : η < ζ := veblen_lt_veblen_iff_right.1 hLy
    exact lt_of_le_of_lt (veblen_le_veblen_iff_right.2 (Order.add_one_le_of_lt this)) hyx
  · exact lt_of_le_of_lt (veblen_closure_le h0 (ih ν' hν' _ w' hyw hy hνy) hLy) hyx

theorem shape_fix (hR : presents allowed true R) (h1 : allowed 1) (es : List ℕ)
    (hne : es ≠ []) (o : Ord)
    (hrange : ∀ y w : Ord, 0 < y → y * shapeOrd es ≤ w → R 1 y w → ∃ ζ, veblen o ζ = y)
    {y : Ord} (hy : 0 < y) (hr : R 1 y (y * shapeOrd es + y)) : veblen o y = y := by
  set w0 := y * shapeOrd es with hw0
  have hyw0 : y ≤ w0 := le_mul_left y (shapeOrd_pos es hne)
  have hlt : y < w0 + y := lt_of_le_of_lt hyw0 (lt_add_of_pos_right _ hy)
  have hlim := isSuccLimit_of_reach hR h1 hr hlt hy
  have hstart : veblen o 0 < y := by
    obtain ⟨y', w', hy'y, hy'0, -, hy'w, hy'⟩ := pull_shape hR h1 es hne (ν := 0) (L := 0) hr
      (by rw [add_zero]; exact lt_add_of_pos_right _ hy) hy hy
    rw [add_zero] at hy'
    obtain ⟨ζ, rfl⟩ := hrange _ w' hy'0 hy'w hy'
    exact lt_of_le_of_lt (veblen_le_veblen_iff_right.2 (by simp)) hy'y
  refine le_antisymm ?_ (right_le_veblen _ _)
  rw [(isNormal_veblen _).le_iff_forall_le hlim]
  intro ξ hξ
  have hξ1 : ξ + 1 < y := hlim.add_one_lt hξ
  have hr' : R 1 y (w0 + (ξ + 1)) :=
    row1_mono hR h1 hr (hyw0.trans le_self_add) ((add_le_add_iff_left _).2 hξ1.le)
  have := shape_closure hR h1 es hne o hrange (ξ + 1) y w0 le_rfl hr' hξ1.le ξ (lt_add_one ξ) 0
    hstart
  rw [zero_add] at this
  exact (veblen_le_veblen_iff_right.2 (right_le_opow ξ one_lt_omega0)).trans this.le

/-- Every ordinal below `ω^ω` is a shape. -/
theorem exists_shape : ∀ α : Ord, α < ω ^ ω → ∃ es : List ℕ, shapeOrd es = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro hα
  rcases eq_or_ne α 0 with rfl | h0
  · exact ⟨[], rfl⟩
  have hlog : log ω α < ω := (lt_opow_iff_log_lt one_lt_omega0 h0).1 hα
  obtain ⟨e, he⟩ := lt_omega0.1 hlog
  have hle : ω ^ (e : Ord) ≤ α := he ▸ opow_log_le_self ω h0
  have hlt : α < ω ^ ((e : Ord) + 1) := by
    have := lt_opow_succ_log_self one_lt_omega0 α
    rwa [he, Order.succ_eq_add_one] at this
  set β := α - ω ^ (e : Ord) with hβdef
  have hβ : ω ^ (e : Ord) + β = α := Ordinal.add_sub_cancel_of_le hle
  have hβα : β < α := by
    refine lt_of_le_of_ne (hβ ▸ le_add_self) (fun hb => ?_)
    rw [hb] at hβ
    have := add_eq_right_iff_mul_omega0_le.1 hβ
    rw [← opow_add_one] at this
    exact absurd hlt (not_lt.2 this)
  obtain ⟨es, hes⟩ := ih β hβα (hβα.trans hα)
  exact ⟨e :: es, by rw [shapeOrd, hes, hβ]⟩

/-- **The level theorem.** For `1 ≤ ξ < ω^ω`: if `y > 0`, `y·(1+ξ) ≤ w` and `y ≤₁ w`, then
`y` is in the range of `φ(ξ, ·)`. -/
theorem levelG (hR : presents allowed true R) (h1 : allowed 1) :
    ∀ ξ : Ord, ξ ≠ 0 → ξ < ω ^ ω → ∀ y w : Ord, 0 < y → y * (1 + ξ) ≤ w → R 1 y w →
      ∃ ζ, veblen ξ ζ = y := by
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
  intro hξ0 hξω y w hy hw h
  have hmem : y ∈ Set.range (veblen ξ) := by
    rw [mem_range_veblen hξ0]
    rcases zero_or_succ_or_isSuccLimit ξ with h0 | ⟨ζ, rfl⟩ | hlim
    · exact absurd h0 hξ0
    · intro b hb
      suffices hfix : veblen ζ y = y from veblen_eq_self_of_le (Order.lt_succ_iff.1 hb) hfix
      have hsucc : 1 + Order.succ ζ = (1 + ζ) + 1 := by
        rw [Order.succ_eq_add_one, add_assoc]
      rcases eq_or_ne ζ 0 with rfl | hζ0
      · rw [veblen_zero_apply]
        refine omega0_opow_eq_of_reach_double hR h1 hy (row1_mono hR h1 h le_self_add ?_)
        rw [hsucc, add_zero, mul_add_one, mul_one] at hw; exact hw
      · have hζω : ζ < ω ^ ω := (Order.lt_succ ζ).trans hξω
        have h1ζ : 1 + ζ < ω ^ ω :=
          isPrincipal_add_omega0_opow ω (lt_of_lt_of_le one_lt_omega0
            (by simpa using right_le_opow (ω : Ord) one_lt_omega0)) hζω
        obtain ⟨es, hes⟩ := exists_shape (1 + ζ) h1ζ
        have hne : es ≠ [] := by
          rintro rfl
          simp only [shapeOrd] at hes
          exact absurd hes.symm (ne_of_gt (lt_of_lt_of_le zero_lt_one le_self_add))
        have hrange : ∀ y w : Ord, 0 < y → y * shapeOrd es ≤ w → R 1 y w →
            ∃ ζ', veblen ζ ζ' = y := fun y w hy hw h =>
          ih ζ (Order.lt_succ ζ) hζ0 hζω y w hy (hes ▸ hw) h
        refine shape_fix hR h1 es hne ζ hrange hy (row1_mono hR h1 h ?_ ?_)
        · exact (le_mul_left y (shapeOrd_pos es hne)).trans le_self_add
        · rw [hes, ← mul_add_one, ← hsucc]; exact hw
    · intro b hb
      have hb1 : b + 1 < ξ := hlim.add_one_lt hb
      have hb10 : b + 1 ≠ 0 := (Order.lt_add_one_iff.2 (by simp : (0 : Ord) ≤ b)).ne'
      obtain ⟨ζ, hζ⟩ := ih (b + 1) hb1 hb10 (hb1.trans hξω) y w hy
        ((mul_le_mul_left' ((add_le_add_iff_left 1).2 hb1.le) y).trans hw) h
      have : y ∈ Set.range (veblen (b + 1)) := ⟨ζ, hζ⟩
      rw [mem_range_veblen hb10] at this
      exact this b (lt_add_one b)
  exact hmem

/-- **Lower bound for every single-arc shape.** If `a > 0`, `a ≤₁ top` and `top ≥ a·(1+ξ)`
with `1 ≤ ξ < ω^ω`, then `φ(ξ, 0) ≤ a`. For a pattern of shape `τ` (top `≥ a·τ`) take
`ξ = −1 + τ`, so `1 + ξ = τ`. -/
theorem veblen_le_of_reach_shape (hR : presents allowed true R) (h1 : allowed 1) {ξ : Ord}
    (hξ0 : ξ ≠ 0) (hξω : ξ < ω ^ ω) {a top : Ord} (ha : 0 < a) (htop : a * (1 + ξ) ≤ top)
    (h : R 1 a top) : veblen ξ 0 ≤ a := by
  obtain ⟨ζ, rfl⟩ := levelG hR h1 ξ hξ0 hξω a top ha htop h
  exact veblen_le_veblen_iff_right.2 (by simp)

end LogicUnity.Lanes.OpusA

#print axioms LogicUnity.Lanes.OpusA.pull_shape
#print axioms LogicUnity.Lanes.OpusA.exists_shape
#print axioms LogicUnity.Lanes.OpusA.levelG
#print axioms LogicUnity.Lanes.OpusA.veblen_le_of_reach_shape
