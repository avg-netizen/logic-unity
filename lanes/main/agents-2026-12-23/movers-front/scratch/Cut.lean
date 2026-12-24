import LogicUnity.CrossRepo.RoadCrossRootMainMeasBothFill

/-!
# Every copy of a pattern with movers lies above a small one

A copy ρ of a pattern on m seeds is given by its gaps, and each gap is a sum of powers of ω with coefficients: a list of levels, one for each
exponent, and for each level the coefficients of the m gaps (`Cfg`, `V`). The conditions of a copy are finitely many inequalities between sums of
neighbouring gaps. Whether such an inequality holds depends only on the coefficients and the order of the levels, not on the exponents (`cmp`).

* `keep`: at most `mu Q` levels decide the inequalities in the list Q; the others can be left out.
* `le_cut`: the coefficients of gap t can be cut at 2^t.
* `num_le`: the exponents can be replaced by 0, 1, 2, ….
* `reduce`: so below every copy, along every ordinal α, there is a copy with at most `lev m` exponents 0, 1, … and coefficients below 2^m. The
  bound does not depend on α.
-/

namespace LogicUnity.CrossRepo.MainMfr

set_option autoImplicit false

open Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb sm_lt)
universe u v

/-! ### Sums of neighbouring gaps -/

section
variable (g : ℕ → Ordinal.{u}) (p : ℕ)

/-- The sum of the gaps g t with p ≤ t < q. -/
noncomputable def gs : ℕ → Ordinal.{u}
  | 0 => 0
  | q+1 => if p ≤ q then gs q + g q else 0

variable {g p}

theorem gs_succ {q : ℕ} (h : p ≤ q) : gs g p (q+1) = gs g p q + g q := by simp [gs, h]

theorem gs_ge : ∀ {q : ℕ}, q ≤ p → gs g p q = 0
  | 0, _ => rfl
  | q+1, h => by rw [gs, if_neg (by omega)]

theorem gs_add {q r : ℕ} (h : p ≤ q) (h' : q ≤ r) : gs g p q + gs g q r = gs g p r := by
  induction r, h' using Nat.le_induction with
  | base => rw [gs_ge le_rfl, add_zero]
  | succ r h' ih => rw [gs_succ h', gs_succ (h.trans h'), ← add_assoc, ih]

theorem gs_mono {g' : ℕ → Ordinal.{u}} : ∀ {q : ℕ}, (∀ t < q, g t ≤ g' t) → gs g p q ≤ gs g' p q
  | 0, _ => le_rfl
  | q+1, H => by
    by_cases h : p ≤ q
    · rw [gs_succ h, gs_succ h]
      exact add_le_add (gs_mono fun t ht => H t (by omega)) (H q (by omega))
    · rw [gs_ge (by omega), gs_ge (by omega)]

theorem gs_lt {x : Ordinal.{u}} (H : ∀ t, g t < ω ^ x) : ∀ q, gs g p q < ω ^ x
  | 0 => pw_pos x
  | q+1 => by
    by_cases h : p ≤ q
    · rw [gs_succ h]; exact isPrincipal_add_omega0_opow x (gs_lt H q) (H q)
    · rw [gs_ge (by omega)]; exact pw_pos x
end

/-! ### One level -/

section
variable (k : ℕ → ℕ) (p : ℕ)

/-- The sum of the coefficients k t with p ≤ t < q. -/
def cs : ℕ → ℕ
  | 0 => 0
  | q+1 => if p ≤ q then cs q + k q else 0

/-- The last t with p ≤ t < q and k t ≠ 0, or p. Lower terms before this gap are absorbed. -/
def st : ℕ → ℕ
  | 0 => p
  | q+1 => if p ≤ q ∧ k q ≠ 0 then q else st q

variable {k p}

theorem cs_succ {q : ℕ} (h : p ≤ q) : cs k p (q+1) = cs k p q + k q := by simp [cs, h]

theorem cs_ge : ∀ {q : ℕ}, q ≤ p → cs k p q = 0
  | 0, _ => rfl
  | q+1, h => by rw [cs, if_neg (by omega)]

theorem cs_add {q r : ℕ} (h : p ≤ q) (h' : q ≤ r) : cs k p q + cs k q r = cs k p r := by
  induction r, h' using Nat.le_induction with
  | base => rw [cs_ge le_rfl, add_zero]
  | succ r h' ih => rw [cs_succ h', cs_succ (h.trans h'), ← add_assoc, ih]

theorem cs_mono {k' : ℕ → ℕ} : ∀ {q : ℕ}, (∀ t < q, p ≤ t → k t ≤ k' t) → cs k p q ≤ cs k' p q
  | 0, _ => le_rfl
  | q+1, H => by
    by_cases h : p ≤ q
    · rw [cs_succ h, cs_succ h]
      exact add_le_add (cs_mono fun t ht => H t (by omega)) (H q (by omega) h)
    · rw [cs_ge (by omega), cs_ge (by omega)]

theorem le_cs {t : ℕ} (h : p ≤ t) : ∀ {q : ℕ}, t < q → k t ≤ cs k p q
  | 0, l => absurd l (by omega)
  | q+1, l => by
    rw [cs_succ (by omega)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp l with l | rfl
    · exact (le_cs h l).trans (Nat.le_add_right _ _)
    · exact Nat.le_add_left _ _

theorem st_spec : ∀ q, (st k p q = p ∨ (p ≤ st k p q ∧ st k p q < q ∧ k (st k p q) ≠ 0)) ∧ ∀ t < q, p ≤ t → k t ≠ 0 → t ≤ st k p q
  | 0 => ⟨.inl rfl, fun _ h => absurd h (by omega)⟩
  | q+1 => by
    obtain ⟨h1, h2⟩ := st_spec q
    by_cases c : p ≤ q ∧ k q ≠ 0
    · rw [st, if_pos c]
      exact ⟨.inr ⟨c.1, by omega, c.2⟩, fun t ht _ _ => by omega⟩
    · rw [st, if_neg c]
      refine ⟨h1.imp_right fun ⟨a, b, d⟩ => ⟨a, by omega, d⟩, fun t ht hp hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact h2 t ht hp hk
      · exact absurd ⟨hp, hk⟩ c

theorem st_ge (q : ℕ) : p ≤ st k p q := by rcases (st_spec (k := k) (p := p) q).1 with h | h <;> omega

theorem st_le {q : ℕ} (h : p ≤ q) : st k p q ≤ q := by rcases (st_spec (k := k) (p := p) q).1 with h | h <;> omega

theorem st_congr {k' : ℕ → ℕ} (H : ∀ t, k t ≠ 0 ↔ k' t ≠ 0) : ∀ q, st k p q = st k' p q
  | 0 => rfl
  | q+1 => by simp only [st, H, st_congr H q]

theorem st_mono {q p' q' : ℕ} (h : p ≤ p') (h' : q ≤ q') : st k p q ≤ st k p' q' := by
  have g := st_ge (k := k) (p := p') q'
  rcases (st_spec (k := k) (p := p) q).1 with e | ⟨_, e2, e3⟩
  · omega
  · by_cases c : p' ≤ st k p q
    · exact (st_spec (k := k) (p := p') q').2 _ (by omega) c e3
    · omega

/-- **A sum of gaps, level by level.** -/
theorem gs_level {x : Ordinal.{u}} {g r : ℕ → Ordinal.{u}} (hr : ∀ t, r t < ω ^ x) (hg : ∀ t, g t = ω ^ x * (k t : Ordinal.{u}) + r t) {q : ℕ}
    (h : p ≤ q) : gs g p q = ω ^ x * (cs k p q : Ordinal.{u}) + gs r (st k p q) q := by
  induction q, h using Nat.le_induction with
  | base => rw [gs_ge le_rfl, cs_ge le_rfl, gs_ge (st_ge p)]; simp
  | succ q h ih =>
    rw [gs_succ h, cs_succ h, ih, hg, Nat.cast_add, mul_add]
    by_cases z : k q = 0
    · rw [st, if_neg (by simp [z]), gs_succ (st_le h), z]
      simp [add_assoc]
    · rw [st, if_pos ⟨h, z⟩, gs_succ le_rfl, gs_ge le_rfl, zero_add]
      have a : gs r (st k p q) q + ω ^ x * (k q : Ordinal.{u}) = ω ^ x * (k q : Ordinal.{u}) :=
        pw_absorb (gs_lt hr q) (Ordinal.le_mul_left _ (by exact_mod_cast Nat.pos_of_ne_zero z))
      rw [add_assoc, ← add_assoc (gs r (st k p q) q), a, ← add_assoc]
end

theorem lex {x R R' : Ordinal.{u}} (h : R < ω ^ x) (h' : R' < ω ^ x) (X Y : ℕ) :
    ω ^ x * (X : Ordinal.{u}) + R ≤ ω ^ x * (Y : Ordinal.{u}) + R' ↔ X < Y ∨ X = Y ∧ R ≤ R' := by
  have key {X Y : ℕ} {R : Ordinal.{u}} (R' : Ordinal.{u}) (h : R < ω ^ x) (l : X < Y) : ω ^ x * (X : Ordinal.{u}) + R < ω ^ x * (Y : Ordinal.{u}) + R' := by
    refine lt_of_lt_of_le ((add_lt_add_iff_left _).mpr h) (le_trans ?_ le_self_add)
    have : ω ^ x * (X : Ordinal.{u}) + ω ^ x = ω ^ x * ((X + 1 : ℕ) : Ordinal.{u}) := by rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    rw [this]
    exact mul_le_mul_right (Nat.cast_le.mpr l) _
  rcases lt_trichotomy X Y with l | rfl | l
  · exact iff_of_true (key R' h l).le (.inl l)
  · simp
  · exact iff_of_false (not_le.mpr (key R h' l)) (by omega)

/-! ### Lists of levels -/

/-- A list of levels: exponents with their coefficients. -/
abbrev Cfg : Type (u+1) := List (Ordinal.{u} × (ℕ → ℕ))

/-- The gaps. -/
noncomputable def V : Cfg.{u} → ℕ → Ordinal.{u}
  | [], _ => 0
  | (x, k) :: L, t => ω ^ x * (k t : Ordinal.{u}) + V L t

/-- The exponents go down. -/
def Desc (L : Cfg.{u}) : Prop := L.Pairwise fun a b => b.1 < a.1

theorem mul_lt {x y : Ordinal.{u}} (h : y < x) (n : ℕ) : ω ^ y * (n : Ordinal.{u}) < ω ^ x := by
  refine lt_of_lt_of_le ((mul_lt_mul_iff_right₀ (pw_pos y)).mpr (natCast_lt_omega0 n)) ?_
  rw [← opow_succ]
  exact opow_le_opow_right omega0_pos (Order.succ_le_of_lt h)

theorem V_lt {x : Ordinal.{u}} : ∀ {L : Cfg.{u}}, (∀ z ∈ L, z.1 < x) → ∀ t, V L t < ω ^ x
  | [], _, _ => pw_pos x
  | (_, _) :: _, H, t => isPrincipal_add_omega0_opow x (mul_lt (H _ List.mem_cons_self) _) (V_lt (fun z hz => H z (List.mem_cons_of_mem _ hz)) t)

theorem gs_zero (p : ℕ) : ∀ q, gs (V.{u} []) p q = 0
  | 0 => rfl
  | q+1 => by
    by_cases h : p ≤ q
    · rw [gs_succ h, gs_zero p q]; exact add_zero _
    · exact gs_ge (by omega)

/-- The comparison of the sum from p to q with the sum from p' to q'. It looks at the coefficients only. -/
def Le : List (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ → Prop
  | [], _, _, _, _ => True
  | k :: K, p, q, p', q' => cs k p q < cs k p' q' ∨ cs k p q = cs k p' q' ∧ Le K (st k p q) q (st k p' q') q'

/-- **The comparison does not depend on the exponents.** -/
theorem cmp : ∀ {L : Cfg.{u}}, Desc L → ∀ {p q p' q' : ℕ}, p ≤ q → p' ≤ q' →
    (gs (V L) p q ≤ gs (V L) p' q' ↔ Le (L.map Prod.snd) p q p' q')
  | [], _, p, q, p', q', _, _ => by rw [gs_zero, gs_zero]; exact iff_of_true le_rfl trivial
  | (x, k) :: L, d, p, q, p', q', h, h' => by
    obtain ⟨d1, d2⟩ := List.pairwise_cons.mp d
    have hr := V_lt (x := x) (L := L) d1
    have e (t : ℕ) : V ((x, k) :: L) t = ω ^ x * (k t : Ordinal.{u}) + V L t := rfl
    rw [gs_level hr e h, gs_level hr e h', lex (gs_lt hr q) (gs_lt hr q'), cmp d2 (st_le h) (st_le h')]
    rfl

/-! ### Cutting the coefficients -/

/-- The coefficients cut at 2^t. -/
def cut (k : ℕ → ℕ) (t : ℕ) : ℕ := min (k t) (2 ^ t)

theorem cut_ne (k : ℕ → ℕ) (t : ℕ) : cut k t ≠ 0 ↔ k t ≠ 0 := by
  have := Nat.two_pow_pos t
  unfold cut; omega

theorem cs_cut_lt (k : ℕ → ℕ) (p : ℕ) : ∀ q, cs (cut k) p q < 2 ^ q
  | 0 => by simp [cs]
  | q+1 => by
    by_cases h : p ≤ q
    · rw [cs_succ h, pow_succ]
      have h1 := cs_cut_lt k p q
      have h2 : cut k q ≤ 2 ^ q := min_le_right _ _
      omega
    · rw [cs_ge (by omega)]; exact Nat.two_pow_pos _

theorem cut_apart (k : ℕ → ℕ) {p q p' q' : ℕ} (h : q ≤ p') : (cs k p q < cs k p' q' → cs (cut k) p q < cs (cut k) p' q') ∧
    (cs k p q ≤ cs k p' q' → cs (cut k) p q ≤ cs (cut k) p' q') := by
  by_cases c : ∃ t, p' ≤ t ∧ t < q' ∧ 2 ^ t < k t
  · obtain ⟨t, h1, h2, h3⟩ := c
    have a := le_cs (k := cut k) h1 h2
    have b : cut k t = 2 ^ t := min_eq_right h3.le
    have d := (cs_cut_lt k p q).trans_le (Nat.pow_le_pow_right (by omega) (h.trans h1))
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  · have a : cs k p' q' ≤ cs (cut k) p' q' := cs_mono fun t h1 h2 => by
      have : ¬ 2 ^ t < k t := fun l => c ⟨t, h2, h1, l⟩
      unfold cut; omega
    have b : cs (cut k) p q ≤ cs k p q := cs_mono fun t _ _ => min_le_left _ _
    exact ⟨fun _ => by omega, fun _ => by omega⟩

theorem cut_cs (k : ℕ → ℕ) {p q p' q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') :
    (cs k p q < cs k p' q' → cs (cut k) p q < cs (cut k) p' q') ∧ (cs k p q ≤ cs k p' q' → cs (cut k) p q ≤ cs (cut k) p' q') := by
  rcases le_total q p' with c | c
  · exact cut_apart k c
  · have a := cut_apart k (p := p) (q := p') (p' := q) (q' := q') c
    rw [← cs_add hp c, ← cs_add c hq, ← cs_add hp c, ← cs_add c hq]
    exact ⟨fun l => by have := a.1 (by omega); omega, fun l => by have := a.2 (by omega); omega⟩

/-- **The cut keeps the inequalities.** -/
theorem le_cut : ∀ (K : List (ℕ → ℕ)) {p q p' q' : ℕ}, p ≤ q → p' ≤ q' → p ≤ p' → q ≤ q' → Le K p q p' q' → Le (K.map cut) p q p' q'
  | [], _, _, _, _, _, _, _, _, _ => trivial
  | k :: K, p, q, p', q', h, h', hp, hq, H => by
    obtain ⟨c1, c2⟩ := cut_cs k hp hq
    rcases H with l | ⟨e, H⟩
    · exact .inl (c1 l)
    · rcases (c2 e.le).lt_or_eq with l | e'
      · exact .inl l
      · refine .inr ⟨e', ?_⟩
        rw [st_congr (cut_ne k), st_congr (cut_ne k)]
        exact le_cut K (st_le h) (st_le h') (st_mono hp hq) hq H

/-! ### Leaving out levels -/

/-- An inequality: the sum from z.1 to z.2.1 against the sum from z.2.2.1 to z.2.2.2. -/
abbrev Quad := ℕ × ℕ × ℕ × ℕ

def LeQ (K : List (ℕ → ℕ)) (z : Quad) : Prop := Le K z.1 z.2.1 z.2.2.1 z.2.2.2

/-- How many levels can matter for one inequality. -/
def wt (z : Quad) : ℕ := 1 + (z.2.1 - z.1) + (z.2.2.2 - z.2.2.1)

def mu (Q : List Quad) : ℕ := (Q.map wt).sum

/-- The inequality that is left after a level where both sides agree. -/
def nx (k : ℕ → ℕ) (z : Quad) : Quad := (st k z.1 z.2.1, z.2.1, st k z.2.2.1 z.2.2.2, z.2.2.2)

/-- Both sides agree on the level. -/
def Same (k : ℕ → ℕ) (z : Quad) : Prop := cs k z.1 z.2.1 = cs k z.2.2.1 z.2.2.2

instance (k : ℕ → ℕ) : DecidablePred (Same k) := fun _ => inferInstanceAs (Decidable (_ = _))

def Fine (z : Quad) : Prop := z.1 ≤ z.2.1 ∧ z.2.2.1 ≤ z.2.2.2

theorem nx_fine {k : ℕ → ℕ} {z : Quad} (h : Fine z) : Fine (nx k z) := ⟨st_le h.1, st_le h.2⟩

theorem wt_nx {k : ℕ → ℕ} {z : Quad} (h : Fine z) : wt (nx k z) ≤ wt z ∧ (nx k z ≠ z → wt (nx k z) < wt z) := by
  have a := st_ge (k := k) (p := z.1) z.2.1
  have b := st_ge (k := k) (p := z.2.2.1) z.2.2.2
  have a' := st_le (k := k) h.1
  have b' := st_le (k := k) h.2
  obtain ⟨p, q, p', q'⟩ := z
  simp only [wt, nx, ne_eq, Prod.mk.injEq, true_and, and_true] at *
  constructor
  · omega
  · intro n
    have : st k p q ≠ p ∨ st k p' q' ≠ p' := by by_contra c; push Not at c; exact n c
    omega

def nxs (k : ℕ → ℕ) (Q : List Quad) : List Quad := (Q.filter fun z => decide (Same k z)).map (nx k)

theorem mu_nxs (k : ℕ → ℕ) : ∀ {Q : List Quad}, (∀ z ∈ Q, Fine z) → mu (nxs k Q) ≤ mu Q ∧
    ((∃ z ∈ Q, ¬ (Same k z ∧ nx k z = z)) → mu (nxs k Q) < mu Q)
  | [], _ => ⟨le_rfl, by simp⟩
  | z :: Q, H => by
    obtain ⟨h1, h2⟩ := mu_nxs k (Q := Q) fun y hy => H y (List.mem_cons_of_mem _ hy)
    have w := wt_nx (k := k) (H z List.mem_cons_self)
    have e : mu (z :: Q) = wt z + mu Q := by simp [mu]
    have pos : 0 < wt z := by unfold wt; omega
    by_cases s : Same k z
    · have e' : mu (nxs k (z :: Q)) = wt (nx k z) + mu (nxs k Q) := by simp [mu, nxs, s]
      rw [e, e']
      refine ⟨by omega, ?_⟩
      rintro ⟨y, hy, n⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · have := w.2 fun e => n ⟨s, e⟩
        omega
      · have := h2 ⟨y, hy, n⟩
        omega
    · have e' : mu (nxs k (z :: Q)) = mu (nxs k Q) := by simp [mu, nxs, s]
      rw [e, e']
      exact ⟨by omega, fun _ => by omega⟩

/-- **Few levels decide the inequalities in Q.** -/
theorem keep : ∀ (L : Cfg.{u}) {Q : List Quad}, (∀ z ∈ Q, Fine z) → ∃ L' : Cfg.{u}, L'.Sublist L ∧ L'.length ≤ mu Q ∧
    ∀ z ∈ Q, LeQ (L.map Prod.snd) z ↔ LeQ (L'.map Prod.snd) z
  | [], _, _ => ⟨[], List.Sublist.refl _, Nat.zero_le _, fun _ _ => Iff.rfl⟩
  | (x, k) :: L, Q, H => by
    have H1 : ∀ z ∈ nxs k Q, Fine z := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
      exact nx_fine (H y (List.mem_filter.mp hy).1)
    obtain ⟨L1, s, l, E⟩ := keep L H1
    have up {z : Quad} (hz : z ∈ Q) (e : Same k z) : LeQ (L.map Prod.snd) (nx k z) ↔ LeQ (L1.map Prod.snd) (nx k z) :=
      E _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hz, decide_eq_true e⟩))
    obtain ⟨m1, m2⟩ := mu_nxs k H
    by_cases c : ∃ z ∈ Q, ¬ (Same k z ∧ nx k z = z)
    · refine ⟨(x, k) :: L1, s.cons_cons _, by have := m2 c; simp only [List.length_cons]; omega, fun z hz => ?_⟩
      refine or_congr Iff.rfl (and_congr_right fun e => ?_)
      exact up hz e
    · push Not at c
      refine ⟨L1, s.cons _, l.trans m1, fun z hz => ?_⟩
      obtain ⟨e, e'⟩ := c z hz
      have := up hz e
      refine Iff.trans ⟨fun h => ?_, fun h => .inr ⟨e, ?_⟩⟩ (e' ▸ this)
      · rcases h with h | ⟨-, h⟩
        · exact absurd e (Nat.ne_of_lt h)
        · have h : LeQ (L.map Prod.snd) (nx k z) := h
          rwa [e'] at h
      · change LeQ (L.map Prod.snd) (nx k z)
        rwa [e']

/-! ### Values go down -/

theorem V_sub {L L' : Cfg.{u}} (h : L'.Sublist L) (t : ℕ) : V L' t ≤ V L t := by
  induction h with
  | slnil => exact le_rfl
  | cons a _ ih => exact ih.trans le_add_self
  | cons_cons a _ ih => exact add_le_add_right ih _

/-- The levels with the exponents …, 2, 1, 0. -/
def nlev : List (ℕ → ℕ) → Cfg.{u}
  | [] => []
  | k :: K => ((K.length : Ordinal.{u}), k) :: nlev K

theorem nlev_snd : ∀ K : List (ℕ → ℕ), (nlev.{u} K).map Prod.snd = K
  | [] => rfl
  | k :: K => by rw [nlev, List.map_cons, nlev_snd K]

theorem nlev_lt : ∀ {K : List (ℕ → ℕ)}, ∀ z ∈ nlev.{u} K, z.1 < K.length
  | [], z, h => absurd h List.not_mem_nil
  | k :: K, z, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.cast_lt.mpr (Nat.lt_succ_self _)
    · exact (nlev_lt z h).trans (Nat.cast_lt.mpr (Nat.lt_succ_self _))

theorem nlev_desc : ∀ K : List (ℕ → ℕ), Desc (nlev.{u} K)
  | [] => List.Pairwise.nil
  | _ :: K => List.pairwise_cons.mpr ⟨fun z hz => nlev_lt z hz, nlev_desc K⟩

/-- The gaps with the exponents …, 2, 1, 0. -/
noncomputable def num (K : List (ℕ → ℕ)) : ℕ → Ordinal.{u} := V (nlev K)

theorem len_le : ∀ {L : Cfg.{u}} {x : Ordinal.{u}}, Desc L → (∀ z ∈ L, z.1 < x) → (L.length : Ordinal.{u}) ≤ x
  | [], _, _, _ => by simp
  | z :: L, x, d, H => by
    obtain ⟨d1, d2⟩ := List.pairwise_cons.mp d
    have := (len_le d2 d1).trans_lt (H z List.mem_cons_self)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, ← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt this

/-- **Exponents 0, 1, 2, … and cut coefficients give smaller gaps.** -/
theorem num_le : ∀ {L : Cfg.{u}}, Desc L → ∀ t, num ((L.map Prod.snd).map cut) t ≤ V L t
  | [], _, _ => le_rfl
  | (x, k) :: L, d, t => by
    obtain ⟨d1, d2⟩ := List.pairwise_cons.mp d
    refine add_le_add ?_ (num_le d2 t)
    refine mul_le_mul' (opow_le_opow_right omega0_pos ?_) (Nat.cast_le.mpr (min_le_left _ _))
    simpa using len_le d2 d1

theorem V_zero : ∀ {L : Cfg.{u}} {t : ℕ}, V L t = 0 ↔ ∀ k ∈ L.map Prod.snd, k t = 0
  | [], _ => iff_of_true rfl (by simp)
  | (x, k) :: L, t => by
    have p := (pw_pos x).ne'
    simp only [V, add_eq_zero_iff, V_zero (L := L), mul_eq_zero, p, false_or, Nat.cast_eq_zero, List.map_cons, List.forall_mem_cons]

/-! ### Every finite list of ordinals has levels -/

theorem exists_cfg (m : ℕ) (x : Ordinal.{u}) : ∀ g : ℕ → Ordinal.{u}, (∀ t < m, g t < ω ^ x) →
    ∃ L : Cfg.{u}, Desc L ∧ (∀ z ∈ L, z.1 < x) ∧ ∀ t < m, V L t = g t := by
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    intro g H
    by_cases z : ∀ t < m, g t = 0
    · exact ⟨[], List.Pairwise.nil, by simp, fun t ht => (z t ht).symm⟩
    · push Not at z
      obtain ⟨t0, ht0, n0⟩ := z
      obtain ⟨s, hs, mx⟩ := (Finset.range m).exists_max_image g ⟨t0, Finset.mem_range.mpr ht0⟩
      have ns : g s ≠ 0 := fun e => n0 (le_antisymm (e ▸ mx t0 (Finset.mem_range.mpr ht0)) zero_le)
      let y := log ω (g s)
      have yx : y < x := (opow_lt_opow_iff_right one_lt_omega0).mp ((opow_log_le_self ω ns).trans_lt (H s (Finset.mem_range.mp hs)))
      have up (t : ℕ) (ht : t < m) : g t < ω ^ Order.succ y := (mx t (Finset.mem_range.mpr ht)).trans_lt (lt_opow_succ_log_self one_lt_omega0 _)
      have dv (t : ℕ) : ∃ n : ℕ, t < m → g t / ω ^ y = n := by
        by_cases ht : t < m
        · have := up t ht
          rw [opow_succ] at this
          obtain ⟨n, hn⟩ := lt_omega0.mp ((Ordinal.lt_mul_iff_div_lt (pw_pos y).ne').mp this)
          exact ⟨n, fun _ => hn⟩
        · exact ⟨0, fun h => absurd h ht⟩
      choose k hk using dv
      obtain ⟨L, d, b, E⟩ := ih y yx (fun t => g t % ω ^ y) fun t _ => mod_lt _ (pw_pos y).ne'
      refine ⟨(y, k) :: L, List.pairwise_cons.mpr ⟨b, d⟩, fun z hz => ?_, fun t ht => ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        exacts [yx, (b z hz).trans yx]
      · rw [V, E t ht, ← hk t ht]
        exact div_add_mod _ _

/-! ### The bound -/

/-- All inequalities between places up to m. -/
def quads (m : ℕ) : List Quad :=
  ((List.range (m+1)) ×ˢ (List.range (m+1)) ×ˢ (List.range (m+1)) ×ˢ (List.range (m+1))).filter fun z => decide (z.1 ≤ z.2.1 ∧ z.2.2.1 ≤ z.2.2.2)

theorem mem_quads {m : ℕ} {p q p' q' : ℕ} (h : p ≤ q) (h' : p' ≤ q') (l : q ≤ m) (l' : q' ≤ m) : (p, q, p', q') ∈ quads m := by
  simp only [quads, List.mem_filter, List.mem_product, List.mem_range, decide_eq_true_eq]
  omega

/-- The number of exponents. -/
def lev (m : ℕ) : ℕ := (m+1) * ((m+1) * ((m+1) * (m+1))) * (1 + m + m)

theorem mu_le {m : ℕ} : ∀ {Q : List Quad}, (∀ z ∈ Q, z.2.1 ≤ m ∧ z.2.2.2 ≤ m) → mu Q ≤ Q.length * (1 + m + m)
  | [], _ => Nat.zero_le _
  | z :: Q, H => by
    have := mu_le fun y hy => H y (List.mem_cons_of_mem _ hy)
    have h := H z List.mem_cons_self
    have e : mu (z :: Q) = wt z + mu Q := by simp [mu]
    have : wt z ≤ 1 + m + m := by unfold wt; omega
    rw [e, List.length_cons, Nat.add_mul]
    omega

theorem mu_quads (m : ℕ) : mu (quads m) ≤ lev m := by
  refine (mu_le (m := m) fun z hz => ?_).trans (Nat.mul_le_mul_right _ ?_)
  · obtain ⟨p, q, p', q'⟩ := z
    simp only [quads, List.mem_filter, List.mem_product, List.mem_range] at hz
    dsimp only
    omega
  · refine (List.length_filter_le _ _).trans ?_
    simp [List.length_product]

/-- The conditions of a copy, for ordinals. -/
def Cop {ι : Type v} {m : ℕ} (α : Ordinal.{u}) (G : ι → Fin m → Fin m → Prop) (ρ : Fin m → Ordinal.{u}) : Prop :=
  StrictMono ρ ∧ (∀ i, ρ i < α) ∧ ∀ a i j, G a i j → i ≤ j ∧ ρ j + (α - ρ i) ≤ α ∧ ∀ i' j', G a i' j' → i ≤ i' → ρ j + (ρ i' - ρ i) ≤ ρ j'

/-- The places for gaps g; the first gap lies before the first seed. -/
noncomputable def plg (g : ℕ → Ordinal.{u}) (i : ℕ) : Ordinal.{u} := gs g 0 (i+1)

theorem plg_add {g : ℕ → Ordinal.{u}} {i j : ℕ} (h : i ≤ j) : plg g i + gs g (i+1) (j+1) = plg g j := gs_add (Nat.zero_le _) (by omega)

theorem plg_sub {g : ℕ → Ordinal.{u}} {i j : ℕ} (h : i ≤ j) : plg g j - plg g i = gs g (i+1) (j+1) := by
  rw [← plg_add h, Ordinal.add_sub_cancel]

theorem plg_succ (g : ℕ → Ordinal.{u}) (i : ℕ) : plg g (i+1) = plg g i + g (i+1) := gs_succ (Nat.zero_le _)

theorem plg_strict {g : ℕ → Ordinal.{u}} {m : ℕ} (H : ∀ t, t + 1 < m → g (t+1) ≠ 0) : ∀ {i j : ℕ}, i < j → j < m → plg g i < plg g j := by
  intro i j h
  have step (t : ℕ) (ht : t + 1 < m) : plg g t < plg g (t+1) := by
    rw [plg_succ]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr (H t ht))
  induction j, h using Nat.le_induction with
  | base => exact step i
  | succ j h ih => exact fun hj => (ih (by omega)).trans (step j hj)

theorem gap_absorb {a b x c d y α : Ordinal.{u}} (h : a + x + (α - a) ≤ α) (ha : a ≤ α) (hc : c ≤ a) (hy : y ≤ x) (hb : b = c + y) (hd : d = c) :
    b + (α - d) ≤ α := by
  subst hb hd
  have e1 : x + (α - a) ≤ α - a := by
    rw [← add_le_add_iff_left a, ← add_assoc, Ordinal.add_sub_cancel_of_le ha]; exact h
  have e2 : y + (α - d) ≤ α - d := by
    refine Ordinal.add_le_right_iff_mul_omega0_le.mpr ((mul_le_mul_left hy ω).trans ((Ordinal.add_le_right_iff_mul_omega0_le.mp e1).trans ?_))
    rw [Ordinal.sub_le]
    exact (Ordinal.add_sub_cancel_of_le (hc.trans ha)).ge.trans (add_le_add_left hc _)
  rw [add_assoc]
  exact (add_le_add_right e2 _).trans (Ordinal.add_sub_cancel_of_le (hc.trans ha)).le

/-- **Below every copy, along every ordinal, there is a small copy.** The bounds for the number of exponents and for the coefficients depend only on
the number of seeds. -/
theorem reduce {ι : Type v} {m : ℕ} {α : Ordinal.{u}} {G : ι → Fin m → Fin m → Prop} {ρ : Fin m → Ordinal.{u}} (h : Cop α G ρ) :
    ∃ K : List (ℕ → ℕ), K.length ≤ lev m ∧ (∀ k ∈ K, ∀ t < m, k t < 2 ^ m) ∧ Cop α G (fun i => plg (num K) i) ∧ ∀ i : Fin m, plg (num K) i ≤ ρ i := by
  classical
  obtain ⟨hρ, b, E⟩ := h
  -- the gaps of the copy
  let r (k : ℕ) : Ordinal.{u} := if hk : k < m then ρ ⟨k, hk⟩ else 0
  let γ (k : ℕ) : Ordinal.{u} := r k - if k = 0 then 0 else r (k-1)
  have hr (i : Fin m) : r i = ρ i := by simp only [r, dif_pos i.2]
  have rm {i j : ℕ} (l : i ≤ j) (hj : j < m) : r i ≤ r j := by
    rw [hr ⟨i, by omega⟩, hr ⟨j, hj⟩]; exact hρ.monotone (Fin.mk_le_mk.mpr l)
  obtain ⟨x, hx⟩ : ∃ x : Ordinal.{u}, α ≤ ω ^ x := ⟨α, right_le_opow α one_lt_omega0⟩
  obtain ⟨L, d, -, hL⟩ := exists_cfg m x γ fun t ht =>
    ((Ordinal.sub_le_self _ _).trans_lt (by rw [hr ⟨t, ht⟩]; exact b _)).trans_le hx
  have val : ∀ i < m, plg (V L) i = r i := by
    intro i
    induction i with
    | zero => intro hi; rw [plg, gs_succ le_rfl, gs_ge le_rfl, zero_add, hL 0 hi]; simp [γ]
    | succ i ih =>
      intro hi
      rw [plg_succ, ih (by omega), hL _ hi]
      simp only [γ, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact Ordinal.add_sub_cancel_of_le (rm (Nat.le_succ i) hi)
  have val' (i : Fin m) : plg (V L) i = ρ i := (val i i.2).trans (hr i)
  -- the levels that matter
  obtain ⟨L', s, l, H⟩ := keep L (Q := quads m) fun z hz => by
    simpa [Fine] using (List.mem_filter.mp hz).2
  have d' : Desc L' := d.sublist s
  let K := (L'.map Prod.snd).map cut
  have low (t : ℕ) : num.{u} K t ≤ V L t := (num_le d' t).trans (V_sub s t)
  have low' (p q : ℕ) : gs (num.{u} K) p q ≤ gs (V L) p q := gs_mono fun t _ => low t
  have trans {p q p' q' : ℕ} (h : p ≤ q) (h' : p' ≤ q') (hp : p ≤ p') (hq : q ≤ q') (hm : q' ≤ m) (c : gs (V L) p q ≤ gs (V L) p' q') :
      gs (num.{u} K) p q ≤ gs (num K) p' q' := by
    refine (cmp (nlev_desc K) h h').mpr ?_
    rw [nlev_snd]
    exact le_cut _ h h' hp hq ((H _ (mem_quads h h' (hq.trans hm) hm)).mp ((cmp d h h').mp c))
  have pos (t : ℕ) (ht : t + 1 < m) : num.{u} K (t+1) ≠ 0 := by
    intro z
    have z1 : V L' (t+1) = 0 := by
      refine V_zero.mpr fun k hk => ?_
      have := V_zero.mp z (cut k) (by rw [nlev_snd]; exact List.mem_map_of_mem hk)
      exact not_not.mp fun n => (cut_ne k _).mpr n this
    have one (g : ℕ → Ordinal.{u}) : gs g (t+1) (t+2) = g (t+1) := by rw [gs_succ le_rfl, gs_ge le_rfl, zero_add]
    have z2 : gs (V L) (t+1) (t+2) ≤ gs (V L) 0 0 := by
      refine (cmp d (Nat.le_succ _) le_rfl).mpr ((H _ (mem_quads (Nat.le_succ _) le_rfl ht (Nat.zero_le _))).mpr ?_)
      refine (cmp d' (Nat.le_succ _) le_rfl).mp ?_
      rw [one, z1]; exact zero_le
    rw [one, gs_ge le_rfl] at z2
    have := plg_succ (V L) t
    rw [le_antisymm z2 zero_le, add_zero, val _ ht, val _ (by omega), hr ⟨_, ht⟩, hr ⟨t, by omega⟩] at this
    exact absurd this (hρ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t))).ne'
  have le (i : Fin m) : plg (num.{u} K) i ≤ ρ i := by rw [← val' i]; exact low' _ _
  refine ⟨K, by simpa [K] using l.trans (mu_quads m), fun k hk t ht => ?_, ⟨fun i j l => plg_strict pos l j.2, fun i => (le i).trans_lt (b i),
    fun a i j g => ?_⟩, le⟩
  · obtain ⟨k', -, rfl⟩ := List.mem_map.mp hk
    exact (min_le_right _ _).trans_lt (Nat.pow_lt_pow_right (by omega) ht)
  · obtain ⟨h1, h2, h3⟩ := E a i j g
    refine ⟨h1, ?_, fun i' j' g' l => ?_⟩
    · rw [← val' i, ← val' j, ← plg_add h1] at h2
      exact gap_absorb h2 (by rw [val' i]; exact (b i).le) (low' _ _) (low' _ _) (plg_add h1).symm rfl
    · have c := h3 i' j' g' l
      have jj : j ≤ j' := hρ.le_iff_le.mp (le_self_add.trans c)
      rw [← val' i, ← val' j, ← val' i', ← val' j', plg_sub l, ← plg_add jj, add_le_add_iff_left] at c
      change plg (num K) j + (plg (num K) i' - plg (num K) i) ≤ plg (num K) j'
      rw [plg_sub l, ← plg_add (show j.val ≤ j'.val from jj), add_le_add_iff_left]
      exact trans (by simpa using l) (by simpa using jj) (by simpa using h1) (by simpa using (E a i' j' g').1) j'.2 c

#print axioms reduce
end LogicUnity.CrossRepo.MainMfr
