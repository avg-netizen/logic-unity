import LogicUnity.CrossRepo.RoadFoothillTest

/-!
# Closure under minimum: no test of bounded size

A foothill (lane E, 26 December 2026), on top of `RoadFoothillTest`; nothing on the systems E and I.

For each `k` a well-order with one colour and two binary relations, always the same ones. Copies are closed under minimum.
Each tuple with at most `k` points at or above the first stage `S` has a copy below `S` that fixes *all* its points below
`S`; but `S` is not the stage with parameters (`Blocks.main`). So closure under minimum gives no test with tuples of bounded
size, not even for one fixed language. With medians there is one (`par_iff_small`).

The order: first points `x` with places in `ω+1`, then blocks of `k+1` points, one block for each place in `ω+1`. The
relations: "is an `x`", "in the same block", and "`y` is green for `x`": the block of `y` comes before the place of `x`, and
`y` is the green point of its block. Block `n` has at most one green point, `p n`; the last block has none.
-/

namespace LogicUnity.CrossRepo.RoadFoothillStage.Blocks

variable {k : ℕ}

abbrev Pt (k : ℕ) := Bool ×ₗ WithTop ℕ ×ₗ Fin (k + 1)

def mk (b : Bool) (n : WithTop ℕ) (j : Fin (k + 1)) : Pt k := toLex (b, toLex (n, j))
/-- `false` for the points `x`, `true` for the points in blocks. -/
def kk (q : Pt k) : Bool := (ofLex q).1
def nn (q : Pt k) : WithTop ℕ := (ofLex (ofLex q).2).1
def jj (q : Pt k) : Fin (k + 1) := (ofLex (ofLex q).2).2

theorem lt_iff {q q' : Pt k} : q < q' ↔ kk q < kk q' ∨ kk q = kk q' ∧ (nn q < nn q' ∨ nn q = nn q' ∧ jj q < jj q') := by
  rw [Prod.Lex.lt_iff, Prod.Lex.lt_iff]; rfl

theorem nn_le {q q' : Pt k} (h : q ≤ q') (e : kk q = kk q') : nn q ≤ nn q' := by
  by_contra c
  exact h.not_gt (lt_iff.2 (.inr ⟨e.symm, .inl (not_le.1 c)⟩))

def green (p : ℕ → Option (Fin (k + 1))) : WithTop ℕ → Fin (k + 1) → Prop
  | (n : ℕ), j => p n = some j
  | ⊤, _ => False

def Bl (q q' : Pt k) : Prop := kk q = true ∧ kk q' = true ∧ nn q = nn q'
def Gr (p : ℕ → Option (Fin (k + 1))) (q q' : Pt k) : Prop := kk q = false ∧ kk q' = true ∧ nn q' < nn q ∧ green p (nn q') (jj q')

def sys (p : ℕ → Option (Fin (k + 1))) : Sys (Pt k) where
  I := Unit ⊕ Bool
  ar := Sum.elim (fun _ => 1) fun _ => 2
  rel := fun i => match i with
    | .inl _ => fun v => kk (v (0 : Fin 1)) = false
    | .inr false => fun v => Bl (v (0 : Fin 2)) (v (1 : Fin 2))
    | .inr true => fun v => Gr p (v (0 : Fin 2)) (v (1 : Fin 2))

variable {p : ℕ → Option (Fin (k + 1))}

theorem same_iff {A : Type} {z w : A → Pt k} : Same (sys p) z w ↔ (∀ a b, z a < z b ↔ w a < w b) ∧ (∀ a, kk (z a) = kk (w a)) ∧
    (∀ a b, Bl (z a) (z b) ↔ Bl (w a) (w b)) ∧ ∀ a b, Gr p (z a) (z b) ↔ Gr p (w a) (w b) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a => ?_, fun a b => h2 (.inr false) ![a, b], fun a b => h2 (.inr true) ![a, b]⟩
    have : kk (z a) = false ↔ kk (w a) = false := h2 (.inl ()) fun _ => a
    cases h : kk (z a) <;> cases h' : kk (w a) <;> simp_all
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, fun i => ?_⟩
    match i with
    | .inl _ => exact fun v => by show kk (z _) = false ↔ kk (w _) = false; rw [h2]
    | .inr false => exact fun v => h3 _ _
    | .inr true => exact fun v => h4 _ _

theorem pair {q q' r r' : Pt k} (h1 : q < q' ↔ r < r') (h1' : q' < q ↔ r' < r) (e : kk q = kk r) (e' : kk q' = kk r')
    (hb : Bl q q' ↔ Bl r r') (hg : Gr p q q' ↔ Gr p r r') :
    (Bl q q' ↔ Bl (q ⊓ r) (q' ⊓ r')) ∧ (Gr p q q' ↔ Gr p (q ⊓ r) (q' ⊓ r')) := by
  -- points of the same block have the same place; an order between points of different blocks is an order of places
  have mono : ∀ {a b : Pt k}, kk a = kk b → a < b → nn a ≤ nn b := fun h l => nn_le l.le h
  have conv : ∀ {a b : Pt k}, kk a = kk b → nn a < nn b → a < b := fun h l => lt_iff.2 (.inr ⟨h, .inl l⟩)
  rcases le_total q r with l | l <;> rcases le_total q' r' with l' | l'
  · rw [inf_eq_left.2 l, inf_eq_left.2 l']; exact ⟨Iff.rfl, Iff.rfl⟩
  · rw [inf_eq_left.2 l, inf_eq_right.2 l']
    have n := nn_le l e
    have n' := nn_le l' e'.symm
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · have t := hb.1 h
      refine ⟨h.1, t.2.1, le_antisymm (n.trans t.2.2.le) (n'.trans h.2.2.ge)⟩
    · refine ⟨h.1, e'.trans h.2.1, le_antisymm (h.2.2.le.trans n') (not_lt.1 fun c => ?_)⟩
      have k0 : kk q = kk q' := h.1.trans (e'.trans h.2.1).symm
      have t := mono (e.symm.trans (k0.trans e')) (h1.1 (conv k0 c))
      have u : Bl r r' := ⟨e.symm.trans h.1, h.2.1, le_antisymm t (h.2.2.ge.trans n)⟩
      exact c.ne (hb.2 u).2.2
    · have t := hg.1 h
      exact ⟨h.1, t.2.1, n'.trans_lt h.2.2.1, t.2.2.2⟩
    · exact hg.2 ⟨e.symm.trans h.1, h.2.1, h.2.2.1.trans_le n, h.2.2.2⟩
  · rw [inf_eq_right.2 l, inf_eq_left.2 l']
    have n := nn_le l e.symm
    have n' := nn_le l' e'
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · have t := hb.1 h
      refine ⟨t.1, h.2.1, le_antisymm (n.trans h.2.2.le) (n'.trans t.2.2.ge)⟩
    · refine ⟨e.trans h.1, h.2.1, le_antisymm (not_lt.1 fun c => ?_) (h.2.2.ge.trans n)⟩
      have k0 : kk q' = kk q := h.2.1.trans (e.trans h.1).symm
      have t := mono (e'.symm.trans (k0.trans e)) (h1'.1 (conv k0 c))
      have u : Bl r r' := ⟨h.1, e'.symm.trans h.2.1, le_antisymm (h.2.2.le.trans n') t⟩
      exact c.ne' (hb.2 u).2.2
    · have t := hg.1 h
      exact ⟨t.1, h.2.1, n'.trans_lt t.2.2.1, h.2.2.2⟩
    · exact ⟨e.trans h.1, h.2.1, h.2.2.1.trans_le n, h.2.2.2⟩
  · rw [inf_eq_right.2 l, inf_eq_right.2 l']; exact ⟨hb, hg⟩

/-- Copies are closed under pointwise minimum. -/
theorem closed (A : Type) (z w : A → Pt k) (h : Same (sys p) z w) : Same (sys p) z (z ⊓ w) := by
  obtain ⟨h1, h2, h3, h4⟩ := same_iff.1 h
  have P := fun a b => pair (h1 a b) (h1 b a) (h2 a) (h2 b) (h3 a b) (h4 a b)
  refine same_iff.2 ⟨fun a b => ?_, fun a => ?_, fun a b => (P a b).1, fun a b => (P a b).2⟩
  · simp only [Pi.inf_apply]
    constructor
    · intro l; exact lt_inf_iff.2 ⟨inf_le_left.trans_lt l, inf_le_right.trans_lt ((h1 a b).1 l)⟩
    · intro l; by_contra c
      have c' := mt (h1 a b).2 c
      exact absurd l (not_lt.2 (inf_le_inf (not_lt.1 c) (not_lt.1 c')))
  · show kk (z a) = kk (z a ⊓ w a)
    rcases le_total (z a) (w a) with l | l
    · rw [inf_eq_left.2 l]
    · rw [inf_eq_right.2 l]; exact h2 a

/-! ### Copies -/

/-- Put a new place for the last one. -/
def sub (c m : WithTop ℕ) : WithTop ℕ := if m = ⊤ then c else m

theorem sub_top (c : WithTop ℕ) : sub c ⊤ = c := if_pos rfl
theorem sub_coe (c : WithTop ℕ) (m : ℕ) : sub c m = m := if_neg (WithTop.coe_ne_top)

theorem cases_top (m : WithTop ℕ) : m = ⊤ ∨ ∃ n : ℕ, m = n := by
  cases m with
  | top => exact .inl rfl
  | coe n => exact .inr ⟨n, rfl⟩

theorem coe_lt (m n : ℕ) : ((m : ℕ) : WithTop ℕ) < (n : WithTop ℕ) ↔ m < n := WithTop.coe_lt_coe

theorem sub_lt {c m m' : WithTop ℕ} {N : ℕ} (hc : (N : WithTop ℕ) ≤ c) (h : ∀ n : ℕ, m = n → n < N) (h' : ∀ n : ℕ, m' = n → n < N) :
    m < m' ↔ sub c m < sub c m' := by
  rcases cases_top m with rfl | ⟨n, rfl⟩ <;> rcases cases_top m' with rfl | ⟨n', rfl⟩
  · simp
  · rw [sub_top, sub_coe]
    exact iff_of_false not_top_lt (not_lt.2 (((coe_lt _ _).2 (h' _ rfl)).le.trans hc))
  · rw [sub_top, sub_coe]
    exact iff_of_true (WithTop.coe_lt_top n) (((coe_lt _ _).2 (h _ rfl)).trans_le hc)
  · rw [sub_coe, sub_coe]

theorem sub_inj {c m m' : WithTop ℕ} {N : ℕ} (hc : (N : WithTop ℕ) ≤ c) (h : ∀ n : ℕ, m = n → n < N) (h' : ∀ n : ℕ, m' = n → n < N) :
    m = m' ↔ sub c m = sub c m' := by
  refine ⟨fun e => by rw [e], fun e => ?_⟩
  rcases lt_trichotomy m m' with l | l | l
  · exact absurd e ((sub_lt hc h h').1 l).ne
  · exact l
  · exact absurd e ((sub_lt hc h' h).1 l).ne'

/-- Move the last block to block `n` and the last points `x` to place `c`. -/
def mv (c : WithTop ℕ) (n : ℕ) (q : Pt k) : Pt k := mk (kk q) (if kk q then sub n (nn q) else sub c (nn q)) (jj q)

theorem mv_same {A : Type} {z : A → Pt k} {c : WithTop ℕ} {N n : ℕ} (hN : ∀ a (m : ℕ), nn (z a) = m → m < N) (hn : N ≤ n)
    (hc : (N : WithTop ℕ) ≤ c) (free : ∀ a, kk (z a) = true → nn (z a) = ⊤ → (n : WithTop ℕ) < c → p n ≠ some (jj (z a))) :
    Same (sys p) z fun a => mv c n (z a) := by
  have hn' : (N : WithTop ℕ) ≤ (n : WithTop ℕ) := by exact_mod_cast hn
  have k1 : ∀ q : Pt k, kk (mv c n q) = kk q := fun q => rfl
  have j1 : ∀ q : Pt k, jj (mv c n q) = jj q := fun q => rfl
  have nt : ∀ q : Pt k, kk q = true → nn (mv c n q) = sub n (nn q) := fun q h => by
    show (if kk q then _ else _) = _; rw [h]; rfl
  have nf : ∀ q : Pt k, kk q = false → nn (mv c n q) = sub c (nn q) := fun q h => by
    show (if kk q then _ else _) = _; rw [h]; rfl
  have cmp : ∀ a b, kk (z a) = kk (z b) → (nn (z a) < nn (z b) ↔ nn (mv c n (z a)) < nn (mv c n (z b))) ∧
      (nn (z a) = nn (z b) ↔ nn (mv c n (z a)) = nn (mv c n (z b))) := fun a b e => by
    cases h : kk (z a) with
    | true => rw [nt _ h, nt _ (e.symm.trans h)]; exact ⟨sub_lt hn' (hN a) (hN b), sub_inj hn' (hN a) (hN b)⟩
    | false => rw [nf _ h, nf _ (e.symm.trans h)]; exact ⟨sub_lt hc (hN a) (hN b), sub_inj hc (hN a) (hN b)⟩
  refine same_iff.2 ⟨fun a b => ?_, fun a => rfl, fun a b => ?_, fun a b => ?_⟩
  · rw [lt_iff, lt_iff, k1, k1, j1, j1]
    exact or_congr Iff.rfl (and_congr_right fun e => by rw [(cmp a b e).1, (cmp a b e).2])
  · unfold Bl; rw [k1, k1]
    exact and_congr_right fun e => and_congr_right fun e' => (cmp a b (e.trans e'.symm)).2
  · unfold Gr; rw [k1, k1, j1]
    refine and_congr_right fun e => and_congr_right fun e' => ?_
    rw [nf _ e, nt _ e']
    rcases cases_top (nn (z b)) with h | ⟨m, h⟩
    · rw [h, sub_top]
      refine iff_of_false (fun t => not_top_lt t.1) fun t => ?_
      rcases cases_top (nn (z a)) with h' | ⟨m', h'⟩
      · rw [h', sub_top] at t; exact free b e' h t.1 t.2
      · rw [h', sub_coe] at t
        have := (coe_lt _ _).1 t.1
        have := hN a m' h'
        omega
    · rw [h, sub_coe]
      refine and_congr_left fun _ => ?_
      rcases cases_top (nn (z a)) with h' | ⟨m', h'⟩
      · rw [h', sub_top]
        exact iff_of_true (WithTop.coe_lt_top m) (((coe_lt _ _).2 (hN b m h)).trans_le hc)
      · rw [h', sub_coe]

/-- The first point of the last block. -/
def S (k : ℕ) : Pt k := mk true ⊤ 0

theorem lt_S {q : Pt k} : q < S k ↔ kk q = false ∨ nn q < ⊤ := by
  have h1 : kk (S k) = true := rfl
  have h2 : nn (S k) = ⊤ := rfl
  have h3 : jj (S k) = 0 := rfl
  rw [lt_iff, h1, h2, h3]
  cases h : kk q <;> simp

theorem mv_lt {c : WithTop ℕ} {n : ℕ} (q : Pt k) : mv c n q < S k := by
  rw [lt_S]
  show kk q = false ∨ (if kk q then sub n (nn q) else sub c (nn q)) < ⊤
  cases h : kk q
  · exact .inl rfl
  · refine .inr ?_
    rcases cases_top (nn q) with e | ⟨m, e⟩ <;> rw [e]
    · exact WithTop.coe_lt_top n
    · exact WithTop.coe_lt_top m

theorem mv_eq {n : ℕ} {q : Pt k} (h : q < S k) : mv ⊤ n q = q := by
  have : (if kk q then sub n (nn q) else sub ⊤ (nn q)) = nn q := by
    rcases cases_top (nn q) with e | ⟨m, e⟩
    · rcases lt_S.1 h with f | f
      · rw [f, e]; rfl
      · exact absurd e f.ne
    · rw [e, sub_coe, sub_coe]; split <;> rfl
  show mk (kk q) (if kk q then sub n (nn q) else sub ⊤ (nn q)) (jj q) = q
  rw [this]; rfl

theorem bounded {A : Type} [Finite A] (z : A → Pt k) : ∃ N : ℕ, ∀ a (m : ℕ), nn (z a) = m → m < N := by
  have : ∀ a, ∃ K : ℕ, ∀ m : ℕ, nn (z a) = m → m < K := fun a => by
    rcases cases_top (nn (z a)) with h | ⟨n, h⟩
    · exact ⟨0, fun m e => absurd (h.symm.trans e) (by simp)⟩
    · exact ⟨n + 1, fun m e => by have := h.symm.trans e; have : n = m := by exact_mod_cast this
                                  omega⟩
  choose K hK using this
  have := Fintype.ofFinite A
  exact ⟨Finset.univ.sup K, fun a m h => (hK a m h).trans_le (Finset.le_sup (Finset.mem_univ a))⟩

theorem first : First (sys p) (S k) := fun A _ z => by
  obtain ⟨N, hN⟩ := bounded z
  exact ⟨_, mv_same (c := N) hN le_rfl le_rfl fun a _ _ h => absurd h (lt_irrefl _), fun a => mv_lt _⟩

theorem firstStage : FirstStage (sys p) (S k) := by
  refine ⟨first, fun τ hτ => ?_⟩
  by_contra c
  -- `m+2` points in different blocks have no copy below a point of block `m`
  have : ∃ m : ℕ, kk τ = true → nn τ = m := by
    rcases lt_S.1 (not_le.1 c) with h | h
    · exact ⟨0, fun e => by rw [h] at e; cases e⟩
    · rcases cases_top (nn τ) with e | ⟨m, e⟩
      · exact absurd e h.ne
      · exact ⟨m, fun _ => e⟩
  obtain ⟨m, hm⟩ := this
  obtain ⟨w, h1, h2⟩ := hτ (Fin (m + 2)) fun i => mk true ((i : ℕ) : WithTop ℕ) 0
  obtain ⟨g1, g2, g3, -⟩ := same_iff.1 h1
  have kw : ∀ i, kk (w i) = true := fun i => (g2 i).symm
  have up : ∀ i : ℕ, ∀ h : i < m + 2, ((i : ℕ) : WithTop ℕ) ≤ nn (w ⟨i, h⟩) := fun i => by
    induction i with
    | zero => exact fun _ => bot_le
    | succ i ih =>
      intro h
      have a := ih (by omega)
      have l : w ⟨i, by omega⟩ < w ⟨i + 1, h⟩ := (g1 _ _).1 (lt_iff.2 (.inr ⟨rfl, .inl ((coe_lt _ _).2 (Nat.lt_succ_self i))⟩))
      have l1 := nn_le l.le ((kw _).trans (kw _).symm)
      have l2 : nn (w ⟨i, by omega⟩) ≠ nn (w ⟨i + 1, h⟩) := fun e => by
        have := ((g3 ⟨i, by omega⟩ ⟨i + 1, h⟩).2 ⟨kw _, kw _, e⟩).2.2
        have : i = i + 1 := WithTop.coe_injective this
        omega
      have l3 := a.trans_lt (l1.lt_of_ne l2)
      rcases cases_top (nn (w ⟨i + 1, h⟩)) with e | ⟨n, e⟩ <;> rw [e] at l3 ⊢
      · exact le_top
      · have := (coe_lt _ _).1 l3
        exact_mod_cast this
  have l := h2 ⟨m + 1, by omega⟩
  have kτ : kk τ = true := by
    rcases lt_iff.1 l with h | h
    · rw [kw] at h; exact absurd h (by simp)
    · exact h.1.symm.trans (kw _)
  have := (up (m + 1) (by omega)).trans (nn_le l.le ((kw _).trans kτ.symm))
  rw [hm kτ] at this
  have : m + 1 ≤ m := by exact_mod_cast this
  omega

/-- If the points at or above `S` avoid the green points of blocks that come again and again, all parameters can be fixed. -/
theorem fix {A : Type} [Finite A] (z : A → Pt k) (cof : ∀ N, ∃ n ≥ N, ∀ a, S k ≤ z a → p n ≠ some (jj (z a))) :
    ∃ w, Same (sys p) z w ∧ (∀ a, w a < S k) ∧ ∀ a, z a < S k → w a = z a := by
  obtain ⟨N, hN⟩ := bounded z
  obtain ⟨n, hn, h⟩ := cof N
  refine ⟨_, mv_same (c := ⊤) hN hn le_top fun a e e' _ => h a (not_lt.1 fun l => ?_), fun a => mv_lt _, fun a ha => mv_eq ha⟩
  rcases lt_S.1 l with f | f
  · rw [e] at f; cases f
  · exact f.ne e'

theorem not_par {N : ℕ} (h : ∀ n ≥ N, p n ≠ none) : ¬ Par (sys p) (S k) := fun hp => by
  obtain ⟨w, h1, h2, h3⟩ := hp (Bool ⊕ Fin (k + 1)) (Sum.elim (fun b => if b then mk true (N : WithTop ℕ) 0 else mk false ⊤ 0) fun j => mk true ⊤ j)
  obtain ⟨g1, g2, g3, g4⟩ := same_iff.1 h1
  have e0 : w (.inl false) = mk false ⊤ 0 := h3 (.inl false) (lt_S.2 (.inl rfl))
  have e1 : w (.inl true) = mk true (N : WithTop ℕ) 0 := h3 (.inl true) (lt_S.2 (.inr (WithTop.coe_lt_top N)))
  have kw : ∀ j, kk (w (.inr j)) = true := fun j => (g2 (.inr j)).symm
  obtain ⟨n, hn⟩ : ∃ n : ℕ, nn (w (.inr 0)) = n := by
    rcases cases_top (nn (w (.inr 0))) with e | e
    · rcases lt_S.1 (h2 (.inr 0)) with f | f
      · rw [kw] at f; cases f
      · exact absurd e f.ne
    · exact e
  have hn' : ∀ j, nn (w (.inr j)) = n := fun j => ((g3 (.inr j) (.inr 0)).1 ⟨rfl, rfl, rfl⟩).2.2.trans hn
  have Nn : N ≤ n := by
    have l := (g1 (.inl true) (.inr 0)).1 (lt_iff.2 (.inr ⟨rfl, .inl (WithTop.coe_lt_top N)⟩))
    have := nn_le l.le (by rw [e1, kw]; rfl)
    rw [e1, hn] at this
    exact WithTop.coe_le_coe.1 this
  have inj : Function.Injective fun j => jj (w (.inr j)) := by
    refine StrictMono.injective fun i j l => ?_
    have := (g1 (.inr i) (.inr j)).1 (lt_iff.2 (.inr ⟨rfl, .inr ⟨rfl, l⟩⟩))
    rcases lt_iff.1 this with f | ⟨-, f | f⟩
    · rw [kw, kw] at f; exact absurd f (lt_irrefl _)
    · rw [hn', hn'] at f; exact absurd f (lt_irrefl _)
    · exact f.2
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 (h n Nn)
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective inj i
  have bad : Gr p (w (.inl false)) (w (.inr j)) := by
    refine ⟨by rw [e0]; rfl, kw j, ?_, ?_⟩
    · rw [hn', e0]; exact WithTop.coe_lt_top n
    · rw [hn']; exact hi.trans (congrArg some hj.symm)
  exact ((g4 (.inl false) (.inr j)).2 bad).2.2.2

/-- The block `n` has its green point at place `n mod (k+1)`. -/
def turn (k : ℕ) : ℕ → Option (Fin (k + 1)) := fun n => some ⟨n % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

/-- **No test of bounded size for closure under minimum.** -/
theorem main (k : ℕ) : MinClosed (sys (turn k)) ∧ FirstStage (sys (turn k)) (S k) ∧
    (∀ (A : Type) [Finite A] (z : A → Pt k), Nat.card {a // S k ≤ z a} ≤ k →
      ∃ w, Same (sys (turn k)) z w ∧ (∀ a, w a < S k) ∧ ∀ a, z a < S k → w a = z a) ∧
    ¬ Par (sys (turn k)) (S k) := by
  refine ⟨fun A _ z w h => closed A z w h, firstStage, fun A _ z hz => fix z fun N => ?_, not_par (N := 0) fun n _ => by simp [turn]⟩
  obtain ⟨j, hj⟩ : ∃ j, ∀ a, S k ≤ z a → jj (z a) ≠ j := by
    by_contra c
    push Not at c
    have : Function.Surjective fun a : {a // S k ≤ z a} => jj (z a) := fun j => by
      obtain ⟨a, h1, h2⟩ := c j; exact ⟨⟨a, h1⟩, h2⟩
    have := Nat.card_le_card_of_surjective _ this
    simp at this; omega
  refine ⟨N * (k + 1) + j, (Nat.le_mul_of_pos_right N (Nat.succ_pos k)).trans (Nat.le_add_right _ _), fun a ha e => hj a ha ?_⟩
  have : (N * (k + 1) + (j : ℕ)) % (k + 1) = j := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.2]
  exact Fin.ext (by have := congrArg Fin.val (Option.some.inj e); simp only at this; omega)

/-- With infinitely many blocks without a green point, `S` is the stage with parameters. -/
theorem par (h : ∀ N, ∃ n ≥ N, p n = none) : Par (sys p) (S k) := fun A _ z => fix z fun N => by
  obtain ⟨n, h1, h2⟩ := h N; exact ⟨n, h1, fun a _ => by rw [h2]; simp⟩

end LogicUnity.CrossRepo.RoadFoothillStage.Blocks
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.Blocks.main
#print axioms LogicUnity.CrossRepo.RoadFoothillStage.Blocks.par
