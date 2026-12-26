import LogicUnity.CrossRepo.RoadFoothillBaseZone

/-!
# The rule `y + (rest of x behind twice its leading power)`: ways and their values

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

Rule N: `p (x, y) = y + lN x`, `y` a power of `ω`, `x < y`, with `lN x = x - ω ^ (log x) * 2`. So `lN (ω ^ c * 2 + r) = r` for all
`r < ω ^ (c + 1)`, and `lN x = 0` for `x < ω ^ c * 2`. In rule M this holds for `r < ω ^ c` only. In N all points behind `y * 2` are codes, each
label `x < ω ^ a` has a code below `ω ^ a`, and all blocks look alike. No marks.

* `val_tied`, `behind`, `pos_iff`, `pos_end`: the points of a block, as for M (`RoadFoothillBaseZone`).
* `mn`: **if the way `t` leads from `ω ^ c` to `y`, each way `s` with `V s ≤ V t` and labels below `ω ^ c` leads from `ω ^ c` to some
  `y' ≤ y`, and to some `y' < y` if `V s < V t`.**
-/

set_option linter.unusedSectionVars false

namespace LogicUnity.CrossRepo.RoadFoothillBase.Rest

open Ordinal
open Jump (Cp ResP Gr)
open Region (refl le trans)
open Label (copy_on)
open Free
open Move (pt pt_lt pt_eq pt_pow exists_name pt_ge)
open RoadFoothillsPlaceMod (All)
open RoadFoothillsRule (O add_pow pow_mono pow_lt)

noncomputable def lN (x : O) : O := x - ω ^ log ω x * 2

theorem lN_le (x : O) : lN x ≤ x := Ordinal.sub_le_self _ _

theorem lN_code {c r : O} (hr : r < ω ^ (c + 1)) : lN (ω ^ c * 2 + r) = r := by
  have e : log ω (ω ^ c * 2 + r) = c := by
    have h1 : ω ^ c ≤ ω ^ c * 2 + r := by
      have : (ω : O) ^ c * 2 = ω ^ c + ω ^ c := by rw [← one_add_one_eq_two, mul_add, mul_one]
      rw [this, add_assoc]; exact le_self_add
    have h2 : ω ^ c * 2 + r < ω ^ (c + 1) := mul_lt 2 hr
    have h0 : ω ^ c * 2 + r ≠ 0 := ((opow_pos c omega0_pos).trans_le h1).ne'
    refine le_antisymm (Order.lt_add_one_iff.1 ((lt_opow_iff_log_lt one_lt_omega0 h0).1 h2)) ((opow_le_iff_le_log one_lt_omega0 h0).1 h1)
  rw [lN, e, Ordinal.add_sub_cancel]

/-- The code of `x` in the lowest block. -/
noncomputable def cod (x : O) : O := ω ^ log ω x * 2 + x

theorem lt_next (x : O) : x < ω ^ (log ω x + 1) := by
  have := lt_opow_succ_log_self one_lt_omega0 x
  rwa [Order.succ_eq_add_one] at this

theorem lN_cod (x : O) : lN (cod x) = x := lN_code (lt_next x)

theorem cod_lt {a x : O} (x0 : x ≠ 0) (h : x < ω ^ a) : cod x < ω ^ a :=
  (mul_lt 2 (lt_next x)).trans_le (pow_mono (Order.add_one_le_of_lt ((lt_opow_iff_log_lt one_lt_omega0 x0).1 h)))

variable {R : O → O → Prop}

/-- **A value reaches nothing.** -/
theorem val_tied (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {a x : O} (ha : 1 ≤ a) (x0 : x ≠ 0) (hx : x < ω ^ a) {q : O} (k : R (ω ^ a + x) q) : q = ω ^ a + x := by
  have := value_tied h (x := cod x) (pow_mem ha) (cod_lt x0 hx) (by rw [lN_cod]; exact pos_iff_ne_zero.2 x0) (q := q)
  rw [lN_cod] at this
  exact this k

theorem two_eq (a : O) : (ω : O) ^ a * 2 = ω ^ a + ω ^ a := by rw [← one_add_one_eq_two, mul_add, mul_one]

theorem two_gt (a : O) : (ω : O) ^ a < ω ^ a * 2 := by rw [two_eq]; exact lt_add_of_pos_right _ (opow_pos _ omega0_pos)

/-- A point of the block that reaches a later point lies behind the values. -/
theorem behind (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {a : O} (ha : 1 ≤ a) {u u' : O} (h1 : ω ^ a < u) (h2 : u < u') (k : R u u') : ω ^ a * 2 ≤ u := by
  by_contra q
  obtain ⟨x, rfl⟩ := exists_add_of_le h1.le
  have x0 : 0 < x := (lt_add_iff_pos_right _).1 h1
  rw [two_eq] at q
  exact h2.ne' (val_tied h ha x0.ne' ((add_lt_add_iff_left _).1 (not_le.1 q)) k)

theorem st_next (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {a : O} (ha : 1 ≤ a) : R (ω ^ a * 2) (ω ^ a * 2 + 1) := start_reach h lN_le ha

/-- **Positions behind the values: the relation of the order alone.** -/
theorem pos_iff (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {a : O} (ha : 1 ≤ a) {d e : O} (d0 : 0 < d) (hd : d < ω ^ (a + 1)) (he : e < ω ^ (a + 1)) :
    R (ω ^ a * 2 + d) (ω ^ a * 2 + e) ↔ All 0 d e := by simpa using free_two h lN_le ha (n := 2) le_rfl d0 hd he

/-- Behind the values the next power is reached from the multiples of `ε₀` only. -/
theorem pos_end (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {a : O} (ha : 1 ≤ a) {d : O} (d0 : 0 < d) (hd : d < ω ^ (a + 1)) :
    R (ω ^ a * 2 + d) (ω ^ (a + 1)) ↔ d % ε₀ = 0 := by simpa using end_two h lN_le ha (n := 2) le_rfl d0 hd

/-- Positions in a block after its power. -/
inductive Po : Type 1
  | lb (x : O)
  | g (d : O)

/-- Ways. -/
inductive Nm : Type 1
  | o
  | pos (t : Nm) (π : Po)
  | ext (t r : Nm)

/-- A place: a block and a position in it. -/
abbrev Pl := O × Option Po

noncomputable def vl : Pl → O
  | (a, none) => ω ^ a
  | (a, some (.lb x)) => ω ^ a + x
  | (a, some (.g d)) => ω ^ a * 2 + d

/-- The position exists in block `a`. -/
def Okp (a : O) : Option Po → Prop
  | none => True
  | some (.lb x) => x ≠ 0 ∧ x < ω ^ a
  | some (.g d) => 0 < d ∧ d < ε₀

/-- The position is held from below by finitely many positions before it, over the order alone. -/
def Pin (d : O) : Prop := ∃ P : Set O, P.Finite ∧ d ∈ P ∧ (∀ e ∈ P, 0 < e ∧ e ≤ d) ∧
  ∀ g : O → O, (∀ e ∈ P, ∀ e' ∈ P, e < e' → g e < g e') → (∀ e ∈ P, 0 < g e) → (∀ e ∈ P, ∀ e' ∈ P, All 0 e e' → All 0 (g e) (g e')) → d ≤ g d

variable {Λ : O}

/-- Strength of a position. -/
noncomputable def ex (Λ : O) : Option Po → O
  | none => 0
  | some (.lb x) => x
  | some (.g d) => Λ + d

noncomputable def V (Λ : O) : Nm → O
  | .o => 0
  | .pos t π => V Λ t + ω ^ ex Λ (some π)
  | .ext t r => V Λ t + ω ^ (Λ + ε₀ + V Λ r)

/-- All labels have codes below `ω ^ k`. -/
def Lab : Nm → O → Prop
  | .o, _ => True
  | .pos t π, k => Lab t k ∧ ∀ x, π = .lb x → x < ω ^ k
  | .ext t r, k => Lab t k ∧ Lab r k

def lp : Nm → Option Po
  | .o => none
  | .pos _ π => some π
  | .ext _ r => lp r

def NP : Nm → Prop
  | .pos _ _ => False
  | _ => True

def sz : Nm → ℕ
  | .o => 0
  | .pos t _ => sz t + 1
  | .ext t r => sz t + sz r + 1

def Pok (Λ : O) : Po → Prop
  | .lb x => x ≠ 0 ∧ x < Λ
  | .g d => 0 < d ∧ d < ε₀ ∧ Pin d

/-- Well-formed ways. -/
def Wf (Λ : O) : Nm → Prop
  | .o => True
  | .pos t π => Wf Λ t ∧ NP t ∧ ex Λ (lp t) < ex Λ (some π) ∧ Pok Λ π
  | .ext t r => Wf Λ t ∧ Wf Λ r

/-- The way `t` leads from the power `ω ^ c` to the place `y`. -/
def Ev (R : O → O → Prop) : O → Pl → Nm → Prop
  | c, y, .o => y = (c, none)
  | c, y, .pos t π => ∃ y0 : Pl, Ev R c y0 t ∧ y = (y0.1, some π) ∧ Okp y.1 y.2
  | c, y, .ext t r => ∃ (y0 : Pl) (b : O), Ev R c y0 t ∧ y0.1 < b ∧ Ev R b y r ∧ R (ω ^ b) (vl y)

/-! ### The order of the places -/

theorem vl_ge (y : Pl) : ω ^ y.1 ≤ vl y := by
  rcases y with ⟨a, _ | x | d⟩
  · exact le_rfl
  · exact le_self_add
  · exact (two_gt a).le.trans le_self_add

theorem eps_lt {a : O} (ha : ε₀ < a) : (ε₀ : O) < ω ^ (a + 1) := by
  conv_lhs => rw [← omega0_opow_epsilon 0]
  exact pow_lt (ha.trans (lt_add_one a))

theorem vl_next {y : Pl} (h : Okp y.1 y.2) (ha : ε₀ < y.1) : vl y < ω ^ (y.1 + 1) := by
  rcases y with ⟨a, _ | x | d⟩
  · exact pow_lt (lt_add_one a)
  · exact add_pow (pow_lt (lt_add_one a)) ((h.2).trans (pow_lt (lt_add_one a)))
  · exact mul_lt 2 (h.2.trans (eps_lt ha))

theorem lt_blk {y y' : Pl} (h : Okp y.1 y.2) (ha : ε₀ < y.1) (l : y.1 < y'.1) : vl y < vl y' :=
  ((vl_next h ha).trans_le (pow_mono (Order.add_one_le_of_lt l))).trans_le (vl_ge y')

theorem blk_le {y y' : Pl} (h : Okp y'.1 y'.2) (ha : ε₀ < y'.1) (l : vl y ≤ vl y') : y.1 ≤ y'.1 :=
  not_lt.1 fun q => (lt_blk h ha q).not_ge l

theorem blk_lt {y : Pl} {b : O} (l : vl y < ω ^ b) : y.1 < b := (opow_lt_opow_iff_right one_lt_omega0).1 ((vl_ge y).trans_lt l)

theorem vl_lt {a : O} {p q : Option Po} (hq : ∀ x, q = some (.lb x) → x < Λ) (op : Okp a p) (oq : Okp a q) (l : ex Λ p < ex Λ q) : vl (a, p) < vl (a, q) := by
  rcases p with _ | x | d <;> rcases q with _ | x' | d' <;> simp only [ex] at l <;> simp only [vl]
  · exact absurd l (lt_irrefl _)
  · exact lt_add_of_pos_right _ l
  · exact (two_gt a).trans_le le_self_add
  · exact absurd l not_lt_zero
  · exact (add_lt_add_iff_left _).2 l
  · exact ((add_lt_add_iff_left _).2 op.2).trans_le ((two_eq a).ge.trans le_self_add)
  · exact absurd l not_lt_zero
  · exact absurd (l.trans (hq _ rfl)) (not_lt.2 le_self_add)
  · exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).1 l)

theorem ex_inj {p q : Po} (hp : Pok Λ p) (hq : Pok Λ q) (e : ex Λ (some p) = ex Λ (some q)) : p = q := by
  rcases p with x | d <;> rcases q with x' | d' <;> simp only [ex] at e
  · rw [e]
  · exact absurd (e ▸ hp.2) (not_lt.2 le_self_add)
  · exact absurd (e.symm ▸ hq.2) (not_lt.2 le_self_add)
  · rw [(add_right_inj _).1 e]

theorem lp_ok : ∀ {t : Nm}, Wf Λ t → ∀ π, lp t = some π → Pok Λ π
  | .o, _, π, e => by cases e
  | .pos t π', h, π, e => by cases e; exact h.2.2.2
  | .ext t r, h, π, e => lp_ok (t := r) h.2 π e

theorem lab_of {π : Po} (h : Pok Λ π) : ∀ x, some π = some (Po.lb x) → x < Λ := fun x e => by cases e; exact h.2

theorem Ev.ok : ∀ {t : Nm} {c y}, Ev R c y t → Okp y.1 y.2
  | .o, _, _, h => by cases h; trivial
  | .pos _ _, _, _, h => by obtain ⟨_, _, _, h⟩ := h; exact h
  | .ext _ r, _, _, h => by obtain ⟨_, _, _, _, h, _⟩ := h; exact Ev.ok h

theorem Ev.eq : ∀ {t : Nm} {c y}, Ev R c y t → y.2 = lp t
  | .o, _, _, h => by cases h; rfl
  | .pos t π, _, _, h => by obtain ⟨y0, _, rfl, _⟩ := h; rfl
  | .ext _ r, _, _, h => by obtain ⟨_, _, _, _, h, _⟩ := h; exact Ev.eq (t := r) h

theorem Ev.le : ∀ {t : Nm} {c y}, Ev R c y t → c ≤ y.1
  | .o, _, _, h => by cases h; exact le_rfl
  | .pos t π, _, _, h => by obtain ⟨y0, h, rfl, _⟩ := h; exact h.le
  | .ext _ r, _, _, h => by obtain ⟨_, _, h0, l, h, _⟩ := h; exact h0.le.trans (l.le.trans h.le)

theorem Ev.ge {t : Nm} {c y} (h : Ev R c y t) : ω ^ c ≤ vl y := (pow_mono h.le).trans (vl_ge y)

/-- The step to a position goes forward. -/
theorem Ev.step {t : Nm} {π : Po} (hw : Wf Λ (.pos t π)) {c y0} (h : Ev R c y0 t) (ho : Okp y0.1 (some π)) : vl y0 < vl (y0.1, some π) := by
  have := vl_lt (Λ := Λ) (a := y0.1) (p := y0.2) (q := some π) (lab_of hw.2.2.2) h.ok ho (by rw [h.eq]; exact hw.2.2.1)
  exact this

/-- Two sums with one last step each. -/
theorem star {a b e f : O} (l : a + ω ^ e ≤ b + ω ^ f) : a + ω ^ e ≤ b ∨ e < f ∨ (e = f ∧ a + ω ^ e = b + ω ^ f) := by
  by_cases k : a + ω ^ e ≤ b
  · exact .inl k
  right
  have k := not_le.1 k
  obtain ⟨r, r1, r2⟩ : ∃ r < ω ^ e, b ≤ a + r := by
    rcases le_total b a with q | q
    · exact ⟨0, opow_pos _ omega0_pos, by simpa using q⟩
    · obtain ⟨r, rfl⟩ := exists_add_of_le q
      exact ⟨r, (add_lt_add_iff_left a).1 k, le_rfl⟩
  rcases lt_trichotomy e f with q | rfl | q
  · exact .inl q
  · refine .inr ⟨rfl, le_antisymm l ?_⟩
    calc b + ω ^ e ≤ a + r + ω ^ e := add_le_add_left r2 _
      _ = a + ω ^ e := by rw [add_assoc, add_omega0_opow r1]
  · exfalso
    refine l.not_gt ?_
    calc b + ω ^ f ≤ a + r + ω ^ f := add_le_add_left r2 _
      _ = a + (r + ω ^ f) := add_assoc _ _ _
      _ < a + ω ^ e := (add_lt_add_iff_left a).2 (isPrincipal_add_omega0_opow e r1 ((opow_lt_opow_iff_right one_lt_omega0).2 q))

theorem lt_step (a e : O) : a < a + ω ^ e := lt_add_of_pos_right _ (opow_pos _ omega0_pos)

theorem ex_lt {π : Po} (h : Pok Λ π) (v : O) : ex Λ (some π) < Λ + ε₀ + v := by
  have l0 : Λ + ε₀ ≤ Λ + ε₀ + v := le_self_add
  cases π with
  | lb x => exact (h.2.trans_le le_self_add).trans_le l0
  | g d => exact ((add_lt_add_iff_left Λ).2 h.2.1).trans_le l0

theorem th_lt {a b : O} : Λ + ε₀ + a < Λ + ε₀ + b ↔ a < b := add_lt_add_iff_left _

/-! ### Copies of ways -/

/-- What a copying map does. -/
structure Hom (R : O → O → Prop) (E : Set O) (b₀ : O) (f : O → O) : Prop where
  lt : ∀ x ∈ E, ∀ y ∈ E, x < y ↔ f x < f y
  pp : ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, Gr Label.Pow (fun x y => y + lN x) x y z ↔ Gr Label.Pow (fun x y => y + lN x) (f x) (f y) (f z)
  q : ∀ x ∈ E, ∀ y ∈ E, R x y ↔ R (f x) (f y)
  fix : ∀ x ∈ E, x < ω ^ b₀ → f x = x

theorem Hom.sub {E E' : Set O} {b₀ : O} {f : O → O} (H : Hom R E b₀ f) (l : E' ⊆ E) : Hom R E' b₀ f :=
  ⟨fun x hx y hy => H.lt x (l hx) y (l hy), fun x hx y hy z hz => H.pp x (l hx) y (l hy) z (l hz),
    fun x hx y hy => H.q x (l hx) y (l hy), fun x hx => H.fix x (l hx)⟩

theorem lN0 : lN 0 = 0 := le_antisymm (lN_le 0) zero_le

theorem Hom.pow {E : Set O} {b₀ : O} {f : O → O} (H : Hom R E b₀ f) (b0 : ε₀ < b₀) (h0 : 0 ∈ E) (he : ω ^ (ε₀ : O) ∈ E) {a : O}
    (ha : b₀ ≤ a) (hv : ω ^ a ∈ E) : ∃ a', ε₀ < a' ∧ f (ω ^ a) = ω ^ a' := by
  have p0 : ∀ b : O, (0 : O) < ω ^ b := fun b => opow_pos _ omega0_pos
  have a1 : (1 : O) ≤ a := Order.one_le_iff_pos.2 ((zero_le.trans_lt b0).trans_le ha)
  have := (H.pp _ h0 _ hv _ hv).1 ⟨p0 _, pow_mem a1, by simp [lN0]⟩
  obtain ⟨a', -, e⟩ := this.2.1
  have l := (H.lt _ he _ hv).1 (pow_lt (b0.trans_le ha))
  rw [H.fix _ he (pow_lt b0), e] at l
  exact ⟨a', (opow_lt_opow_iff_right one_lt_omega0).1 l, e⟩

/-- **A finite set of points carries the way.** -/
theorem sup (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {b₀ : O} (b0 : ε₀ < b₀) : ∀ (q : Nm), Wf Λ q → Lab q b₀ →
    ∀ b y, b₀ ≤ b → Ev R b y q → ∃ E : Set O, E.Finite ∧ (∀ p ∈ E, p ≤ vl y) ∧ 0 ∈ E ∧ ω ^ (ε₀ : O) ∈ E ∧ ω ^ b ∈ E ∧ vl y ∈ E ∧ ω ^ y.1 ∈ E ∧
      ∀ f, Hom R E b₀ f → ∃ (b' : O) (y' : Pl), ε₀ < b' ∧ f (ω ^ b) = ω ^ b' ∧ Ev R b' y' q ∧ vl y' ≤ f (vl y) ∧ f (ω ^ y.1) = ω ^ y'.1 := by
  have e1 : (1 : O) < ε₀ := by exact_mod_cast natCast_lt_epsilon 1 0
  intro q
  induction q with
  | o =>
    rintro - - b y hb rfl
    refine ⟨{0, ω ^ (ε₀ : O), ω ^ b}, by simp, ?_, by simp, by simp, by simp, by simp [vl], by simp, fun f H => ?_⟩
    · rintro p (rfl | rfl | rfl)
      exacts [zero_le, pow_mono (b0.le.trans hb), le_rfl]
    · obtain ⟨b', l, e⟩ := H.pow b0 (by simp) (by simp) hb (by simp)
      exact ⟨b', (b', none), l, e, rfl, e.ge, e⟩
  | pos t π ih =>
    rintro hw ⟨hl, hπ⟩ b y hb ⟨y0, hy0, rfl, hok⟩
    obtain ⟨E, fE, E1, E2, Ee, E3, E4, E5, E6⟩ := ih hw.1 hl b y0 hb hy0
    have st := hy0.step hw hok
    set a := y0.1 with ha
    have ba : b₀ ≤ a := hb.trans hy0.le
    have a1 : (1 : O) < a := (e1.trans b0).trans_le ba
    -- the points to add
    obtain ⟨X, fX, X1, X2, X3⟩ : ∃ X : Set O, X.Finite ∧ (∀ p ∈ X, p ≤ vl (a, some π)) ∧ vl (a, some π) ∈ X ∧
        ∀ f a', Hom R (E ∪ X) b₀ f → ε₀ < a' → f (ω ^ a) = ω ^ a' → Okp a' (some π) ∧ vl (a', some π) ≤ f (vl (a, some π)) := by
      cases π with
      | lb x =>
        have xb : x < ω ^ b₀ := hπ x rfl
        have x0 : x ≠ 0 := hok.1
        have cb : log ω x < b₀ := (lt_opow_iff_log_lt one_lt_omega0 x0).1 xb
        have k1 : cod x < ω ^ b₀ := cod_lt x0 xb
        have k2 : (ω : O) ^ log ω x < ω ^ b₀ := pow_lt cb
        have k3 : (ω : O) ^ b₀ ≤ ω ^ a := pow_mono ba
        refine ⟨{ω ^ log ω x, cod x, ω ^ a + x}, by simp, ?_, by simp [vl], fun f a' H _ e => ?_⟩
        · rintro p (rfl | rfl | rfl)
          exacts [(k2.trans_le k3).le.trans le_self_add, (k1.trans_le k3).le.trans le_self_add, le_rfl]
        · have hv : ω ^ a ∈ E ∪ {ω ^ log ω x, cod x, ω ^ a + x} := .inl E5
          have m0 : ω ^ log ω x ∈ E ∪ {ω ^ log ω x, cod x, ω ^ a + x} := by simp
          have m1 : cod x ∈ E ∪ {ω ^ log ω x, cod x, ω ^ a + x} := by simp
          have m2 : ω ^ a + x ∈ E ∪ {ω ^ log ω x, cod x, ω ^ a + x} := by simp
          have := (H.pp _ m1 _ hv _ m2).1 ⟨k1.trans_le k3, pow_mem a1.le, by show _ = ω ^ a + lN (cod x); rw [lN_cod]⟩
          rw [H.fix _ m1 k1, e] at this
          have e2 : f (ω ^ a + x) = ω ^ a' + lN (cod x) := this.2.2
          rw [lN_cod] at e2
          have l := (H.lt _ m0 _ hv).1 (k2.trans_le k3)
          rw [H.fix _ m0 k2, e] at l
          exact ⟨⟨x0, (lt_next x).trans_le (pow_mono (Order.add_one_le_of_lt ((opow_lt_opow_iff_right one_lt_omega0).1 l)))⟩, e2.ge⟩
      | g d =>
        obtain ⟨P, fP, P1, P2, P3⟩ : Pin d := hw.2.2.2.2.2
        have dε : d < ε₀ := hok.2
        refine ⟨insert (ω ^ a * 2) (insert (ω ^ a * 2 + 1) ((fun e => ω ^ a * 2 + e) '' P)), ((fP.image _).insert _).insert _, ?_, .inr (.inr ⟨d, P1, rfl⟩), fun f a' H a0 e => ⟨hok, ?_⟩⟩
        · rintro p (rfl | rfl | ⟨e, he, rfl⟩)
          · exact le_self_add
          · exact (add_le_add_iff_left _).2 (Order.one_le_iff_pos.2 hok.1)
          · exact (add_le_add_iff_left _).2 (P2 e he).2
        · set Y := E ∪ insert (ω ^ a * 2) (insert (ω ^ a * 2 + 1) ((fun e => ω ^ a * 2 + e) '' P)) with hY
          have m0 : ω ^ a ∈ Y := .inl E5
          have m1 : ω ^ a * 2 ∈ Y := .inr (.inl rfl)
          have m2 : ω ^ a * 2 + 1 ∈ Y := .inr (.inr (.inl rfl))
          have mz : ∀ e ∈ P, ω ^ a * 2 + e ∈ Y := fun e he => .inr (.inr (.inr ⟨e, he, rfl⟩))
          have l1 := (H.lt _ m0 _ m1).1 (two_gt a)
          rw [e] at l1
          have a1' : 1 ≤ a' := (e1.trans a0).le
          have l2 : ω ^ a' * 2 ≤ f (ω ^ a * 2) := behind h a1' l1 ((H.lt _ m1 _ m2).1 (lt_add_one _)) ((H.q _ m1 _ m2).1 (st_next h a1.le))
          show ω ^ a' * 2 + d ≤ f (ω ^ a * 2 + d)
          by_contra c
          have c : f (ω ^ a * 2 + d) < ω ^ a' * 2 + d := not_le.1 c
          have l3 : ∀ e ∈ P, ω ^ a' * 2 < f (ω ^ a * 2 + e) := fun e he =>
            l2.trans_lt ((H.lt _ m1 _ (mz e he)).1 (lt_add_of_pos_right _ (P2 e he).1))
          let g : O → O := fun e => f (ω ^ a * 2 + e) - ω ^ a' * 2
          have hg : ∀ e ∈ P, f (ω ^ a * 2 + e) = ω ^ a' * 2 + g e := fun e he => (Ordinal.add_sub_cancel_of_le (l3 e he).le).symm
          have g0 : ∀ e ∈ P, 0 < g e := fun e he => by have := l3 e he; rw [hg e he] at this; exact (lt_add_iff_pos_right _).1 this
          have gm : ∀ e ∈ P, ∀ e' ∈ P, e < e' → g e < g e' := fun e he e' he' l => by
            have := (H.lt _ (mz e he) _ (mz e' he')).1 ((add_lt_add_iff_left _).2 l)
            rw [hg e he, hg e' he'] at this
            exact (add_lt_add_iff_left _).1 this
          have gd : g d < d := by rw [hg d P1] at c; exact (add_lt_add_iff_left _).1 c
          have gε : ∀ e ∈ P, g e < ω ^ (a' + 1) := fun e he => by
            refine lt_of_le_of_lt ?_ ((gd.trans dε).trans (eps_lt a0))
            rcases (P2 e he).2.lt_or_eq with q | rfl
            exacts [(gm e he d P1 q).le, le_rfl]
          have eε : ∀ e ∈ P, e < ω ^ (a + 1) := fun e he => ((P2 e he).2.trans_lt dε).trans (eps_lt (b0.trans_le ba))
          have := P3 g gm g0 fun e he e' he' k => by
            have k1 := (H.q _ (mz e he) _ (mz e' he')).1 ((pos_iff h a1.le (P2 e he).1 (eε e he) (eε e' he')).2 k)
            rw [hg e he, hg e' he'] at k1
            exact (pos_iff h a1' (g0 e he) (gε e he) (gε e' he')).1 k1
          exact absurd gd (not_lt.2 this)
    refine ⟨E ∪ X, fE.union fX, ?_, .inl E2, .inl Ee, .inl E3, .inr X2, .inl E5, fun f H => ?_⟩
    · rintro p (hp | hp)
      · exact (E1 p hp).trans st.le
      · exact X1 p hp
    · obtain ⟨b', y', l, e1, e2, e3, e4⟩ := E6 f (H.sub Set.subset_union_left)
      obtain ⟨o1, o2⟩ := X3 f y'.1 H (l.trans_le e2.le) e4
      exact ⟨b', _, l, e1, ⟨y', e2, rfl, o1⟩, o2, e4⟩
  | ext t r iht ihr =>
    rintro ⟨hw1, hw2⟩ ⟨hl1, hl2⟩ b y hb ⟨y0, b1, hy0, l, hy, k⟩
    have bb1 : b₀ ≤ b1 := hb.trans (hy0.le.trans l.le)
    obtain ⟨E, fE, E1, E2, Ee, E3, E4, E5, E6⟩ := iht hw1 hl1 b y0 hb hy0
    obtain ⟨E', fE', E1', E2', Ee', E3', E4', E5', E6'⟩ := ihr hw2 hl2 b1 y bb1 hy
    have y0y : vl y0 ≤ vl y := (lt_blk hy0.ok (b0.trans_le (hb.trans hy0.le)) (l.trans_le hy.le)).le
    refine ⟨E ∪ E', fE.union fE', ?_, .inl E2, .inl Ee, .inl E3, .inr E4', .inr E5', fun f H => ?_⟩
    · rintro p (hp | hp)
      · exact (E1 p hp).trans y0y
      · exact E1' p hp
    · obtain ⟨b', y', l', e1, e2, e3, e4⟩ := E6 f (H.sub Set.subset_union_left)
      obtain ⟨b1', y1, l1', d1, d2, d3, d4⟩ := E6' f (H.sub Set.subset_union_right)
      refine ⟨b', y1, l', e1, ⟨y', b1', e2, ?_, d2, ?_⟩, d3, d4⟩
      · have := (H.lt _ (.inl E5) _ (.inr E3')).1 (pow_lt l)
        rw [e4, d1] at this; exact (opow_lt_opow_iff_right one_lt_omega0).1 this
      · have := (H.q _ (.inr E3') _ (.inr E4')).1 k
        rw [d1] at this
        exact h.mid this d2.ge d3

/-- A power that reaches more than a way has a lower copy with that way. -/
theorem down (h : ResP (Gr Label.Pow fun x y => y + lN x) R) {q : Nm} (hw : Wf Λ q) {b a : O} {y : Pl} {u : O} (hb : ε₀ < b) (hl : Lab q b)
    (hy : Ev R b y q) (yu : vl y < u) (k : R (ω ^ b) u) (ab : a < b) :
    ∃ b' y', a < b' ∧ Ev R b' y' q ∧ R (ω ^ b') (vl y') ∧ y'.1 < b := by
  obtain ⟨E, fE, E1, E2, Ee, E3, E4, E5, E6⟩ := sup h hb q hw hl b y le_rfl hy
  have na : (ω : O) ^ a < ω ^ b := pow_lt ab
  have by' : ω ^ b ≤ vl y := hy.ge
  obtain ⟨f, f1, f2, f3⟩ := copy_on h k (fE.insert (ω ^ a)) (by
    rintro x (rfl | hx)
    exacts [(na.trans_le by').trans yu, (E1 x hx).trans_lt yu])
  have sub : E ⊆ insert (ω ^ a) E := Set.subset_insert _ _
  have H : Hom R E b f := Hom.sub ⟨f1.1, f1.2.1, f1.2.2, f3⟩ sub
  obtain ⟨b', y', -, e1, e2, e3, e4⟩ := E6 f H
  refine ⟨b', y', ?_, e2, ?_, ?_⟩
  · have := (f1.1 _ (.inl rfl) _ (sub E3)).1 na
    rw [f3 _ (.inl rfl) na, e1] at this; exact (opow_lt_opow_iff_right one_lt_omega0).1 this
  · have := (f1.2.2 _ (sub E3) _ (sub E4)).1 (h.mid k by' yu.le)
    rw [e1] at this
    exact h.mid this e2.ge e3
  · exact blk_lt (e3.trans_lt (f2 _ (sub E4)))

theorem Lab.mono : ∀ {t : Nm} {k k' : O}, Lab t k → k ≤ k' → Lab t k'
  | .o, _, _, _, _ => trivial
  | .pos _ _, _, _, h, l => ⟨Lab.mono h.1 l, fun x e => (h.2 x e).trans_le (pow_mono l)⟩
  | .ext _ _, _, _, h, l => ⟨Lab.mono h.1 l, Lab.mono h.2 l⟩

/-- A position after a way, in the block that was found. -/
theorem Ev.pos_ok {t : Nm} {π : Po} {c : O} {y : Pl} (hy : Ev R c y t) (hw : Pok Λ π) (hl : Lab (.pos t π) c) : Ev R c (y.1, some π) (.pos t π) := by
  refine ⟨y, hy, rfl, ?_⟩
  cases π with
  | lb x => exact ⟨hw.1, (hl.2 x rfl).trans_le (pow_mono hy.le)⟩
  | g d => exact ⟨hw.1, hw.2.1⟩

/-- **Ways of smaller value lead less far.** -/
theorem mn (h : ResP (Gr Label.Pow fun x y => y + lN x) R) : ∀ m : ℕ, ∀ s : Nm, sz s ≤ m → Wf Λ s →
    (∀ t, Wf Λ t → ∀ c y, ε₀ < c → Lab s c → Ev R c y t → V Λ s ≤ V Λ t → ∃ y', Ev R c y' s ∧ vl y' ≤ vl y ∧ (V Λ s < V Λ t → vl y' < vl y)) ∧
    ∀ t r, Wf Λ t → Wf Λ r → ∀ c y0 b y, ε₀ < c → Lab s c → Ev R c y0 t → y0.1 < b → Ev R b y r → R (ω ^ b) (vl y) →
      V Λ s < V Λ (.ext t r) → ∃ y', Ev R c y' s ∧ y'.1 < b := by
  intro m
  induction m with
  | zero =>
    intro s hs _
    cases s with
    | o =>
      refine ⟨fun t ht c y hc _ hy l => ⟨(c, none), rfl, hy.ge, fun l => ?_⟩, fun t r _ _ c y0 b y _ _ h0 l _ _ _ => ⟨(c, none), rfl, h0.le.trans_lt l⟩⟩
      cases t with
      | o => exact absurd l (lt_irrefl _)
      | pos t π =>
        obtain ⟨y0, h0, rfl, ho⟩ := hy
        exact h0.ge.trans_lt (h0.step ht ho)
      | ext t r =>
        obtain ⟨y0, b, h0, l, hy, -⟩ := hy
        exact lt_blk (y := (c, none)) trivial hc (h0.le.trans_lt (l.trans_le hy.le))
    | _ => simp [sz] at hs
  | succ m ih =>
    intro s hs hw
    -- the second part follows from the first, for the way before
    have second : ∀ t r, Wf Λ t → Wf Λ r →
        (∀ c y, ε₀ < c → Lab s c → Ev R c y t → V Λ s ≤ V Λ t → ∃ y', Ev R c y' s ∧ vl y' ≤ vl y ∧ (V Λ s < V Λ t → vl y' < vl y)) →
        ∀ c y0 b y, ε₀ < c → Lab s c → Ev R c y0 t → y0.1 < b → Ev R b y r → R (ω ^ b) (vl y) →
          V Λ s < V Λ (.ext t r) → ∃ y', Ev R c y' s ∧ y'.1 < b := by
      intro t r ht hr M c y0 b y hc hl h0 l hy k lt
      cases s with
      | o => exact ⟨(c, none), rfl, h0.le.trans_lt l⟩
      | pos s0 π =>
        simp only [sz] at hs
        obtain ⟨y', e1, e2⟩ := (ih s0 (by omega) hw.1).2 t r ht hr c y0 b y hc hl.1 h0 l hy k ((lt_step _ _).trans lt)
        exact ⟨_, e1.pos_ok hw.2.2.2 hl, e2⟩
      | ext s0 q =>
        simp only [sz] at hs
        rcases star (show V Λ s0 + ω ^ (Λ + ε₀ + V Λ q) ≤ V Λ t + ω ^ (Λ + ε₀ + V Λ r) from lt.le) with q1 | q1 | q1
        · obtain ⟨y', e1, e2, -⟩ := M c y0 hc hl h0 q1
          exact ⟨y', e1, (blk_le h0.ok (hc.trans_le h0.le) e2).trans_lt l⟩
        · have q1 := th_lt.1 q1
          obtain ⟨y1, e1, e2⟩ := (ih s0 (by omega) hw.1).2 t r ht hr c y0 b y hc hl.1 h0 l hy k ((lt_step _ _).trans lt)
          have cb : c ≤ b := h0.le.trans l.le
          obtain ⟨u, u1, u2, u3⟩ := (ih q (by omega) hw.2).1 r hr b y (hc.trans_le cb) (hl.2.mono cb) hy q1.le
          obtain ⟨b', y', w1, w2, w3, w4⟩ := down h hw.2 (hc.trans_le cb) (hl.2.mono cb) u1 (u3 q1) k e2
          exact ⟨y', ⟨y1, b', e1, w1, w2, w3⟩, w4⟩
        · exact absurd q1.2 lt.ne
    have first : ∀ t, Wf Λ t → ∀ c y, ε₀ < c → Lab s c → Ev R c y t → V Λ s ≤ V Λ t →
        ∃ y', Ev R c y' s ∧ vl y' ≤ vl y ∧ (V Λ s < V Λ t → vl y' < vl y) := by
      intro t
      induction t with
      | o =>
        intro _ c y _ hl hy l
        cases s with
        | o => exact ⟨y, hy, le_rfl, fun l => absurd l (lt_irrefl _)⟩
        | pos s0 π => exact absurd l (not_le.2 (zero_le.trans_lt (lt_step _ _)))
        | ext s0 q => exact absurd l (not_le.2 (zero_le.trans_lt (lt_step _ _)))
      | pos t π' iht =>
        intro ht c y hc hl hy l
        obtain ⟨y0, h0, rfl, ho⟩ := hy
        have st := h0.step ht ho
        have old : V Λ s ≤ V Λ t → ∃ y', Ev R c y' s ∧ vl y' ≤ vl (y0.1, some π') ∧ (V Λ s < V Λ (.pos t π') → vl y' < vl (y0.1, some π')) := fun q => by
          obtain ⟨y', e1, e2, -⟩ := iht ht.1 c y0 hc hl h0 q
          exact ⟨y', e1, (e2.trans_lt st).le, fun _ => e2.trans_lt st⟩
        cases s with
        | o => exact old zero_le
        | ext s0 q =>
          rcases star (show V Λ s0 + ω ^ (Λ + ε₀ + V Λ q) ≤ V Λ t + ω ^ ex Λ (some π') from l) with q1 | q1 | q1
          · exact old q1
          · exact absurd q1 (ex_lt ht.2.2.2 _).asymm
          · exact absurd q1.1 (ex_lt ht.2.2.2 _).ne'
        | pos s0 π =>
          simp only [sz] at hs
          rcases star (show V Λ s0 + ω ^ ex Λ (some π) ≤ V Λ t + ω ^ ex Λ (some π') from l) with q1 | q1
          · exact old q1
          -- `s0` lies in or before the block of `y0`
          have l0 : V Λ s0 ≤ V Λ t := by
            have l1 := (lt_step (V Λ s0) (ex Λ (some π))).le.trans l
            cases s0 with
            | o => exact zero_le
            | pos _ _ => exact hw.2.1.elim
            | ext s1 q =>
              rcases star (show V Λ s1 + ω ^ (Λ + ε₀ + V Λ q) ≤ V Λ t + ω ^ ex Λ (some π') from l1) with q2 | q2 | q2
              · exact q2
              · exact absurd q2 (ex_lt ht.2.2.2 _).asymm
              · exact absurd q2.1 (ex_lt ht.2.2.2 _).ne'
          obtain ⟨y1, e1, e2, -⟩ := (ih s0 (by omega) hw.1).1 t ht.1 c y0 hc hl.1 h0 l0
          have e1' := e1.pos_ok hw.2.2.2 hl
          have bl := blk_le h0.ok (hc.trans_le h0.le) e2
          have early : y1.1 < y0.1 → vl (y1.1, some π) < vl (y0.1, some π') := fun q' =>
            lt_blk (y := (y1.1, some π)) (y' := (y0.1, some π')) e1'.ok (hc.trans_le e1.le) q'
          have ππ : ex Λ (some π) < ex Λ (some π') → vl (y1.1, some π) < vl (y0.1, some π') := fun q => by
            rcases bl.lt_or_eq with q' | q'
            · exact early q'
            · have o := e1'.ok
              simp only at o
              rw [q'] at o ⊢; exact vl_lt (lab_of ht.2.2.2) o ho q
          refine ⟨_, e1', ?_, fun lt => ?_⟩
          · rcases q1 with q1 | q1
            · exact (ππ q1).le
            · rcases bl.lt_or_eq with q' | q'
              · exact (early q').le
              · rw [q', ex_inj hw.2.2.2 ht.2.2.2 q1.1]
          · rcases q1 with q1 | q1
            · exact ππ q1
            · exact absurd q1.2 lt.ne
      | ext t r iht _ =>
        intro ht c y hc hl hy l
        obtain ⟨y0, b, h0, lb, hy, k⟩ := hy
        have sec := second t r ht.1 ht.2 (iht ht.1) c y0 b y hc hl h0 lb hy k
        have fin : V Λ s < V Λ (.ext t r) → ∃ y', Ev R c y' s ∧ vl y' ≤ vl y ∧ (V Λ s < V Λ (.ext t r) → vl y' < vl y) := fun q => by
          obtain ⟨y', e1, e2⟩ := sec q
          have := lt_blk e1.ok (hc.trans_le e1.le) (e2.trans_le hy.le)
          exact ⟨y', e1, this.le, fun _ => this⟩
        rcases l.lt_or_eq with q | q
        · exact fin q
        cases s with
        | o => exact absurd q (zero_le.trans_lt (lt_step _ _)).ne
        | pos s0 π =>
          rcases star (show V Λ t + ω ^ (Λ + ε₀ + V Λ r) ≤ V Λ s0 + ω ^ ex Λ (some π) from q.ge) with q1 | q1 | q1
          · exact absurd (q1.trans_lt (lt_step _ _)) q.not_gt
          · exact absurd q1 (ex_lt hw.2.2.2 _).asymm
          · exact absurd q1.1 (ex_lt hw.2.2.2 _).ne'
        | ext s0 q' =>
          simp only [sz] at hs
          have cb : c ≤ b := h0.le.trans lb.le
          have ls0 : V Λ s0 < V Λ (.ext t r) := (lt_step _ _).trans_eq q
          have e : V Λ q' = V Λ r := by
            rcases star (show V Λ s0 + ω ^ (Λ + ε₀ + V Λ q') ≤ V Λ t + ω ^ (Λ + ε₀ + V Λ r) from l) with q1 | q1 | q1
            · exact absurd (q1.trans_lt (lt_step _ _)) q.not_lt
            · rcases star (show V Λ t + ω ^ (Λ + ε₀ + V Λ r) ≤ V Λ s0 + ω ^ (Λ + ε₀ + V Λ q') from q.ge) with q2 | q2 | q2
              · exact absurd (q2.trans_lt (lt_step _ _)) q.not_gt
              · exact absurd q1 q2.asymm
              · exact absurd q2.1 q1.ne'
            · exact (add_right_inj _).1 q1.1
          obtain ⟨y1, e1, e2⟩ := (ih s0 (by omega) hw.1).2 t r ht.1 ht.2 c y0 b y hc hl.1 h0 lb hy k ls0
          obtain ⟨y', u1, u2, -⟩ := (ih q' (by omega) hw.2).1 r ht.2 b y (hc.trans_le cb) (hl.2.mono cb) hy e.le
          exact ⟨y', ⟨y1, b, e1, e2, u1, h.mid k u1.ge u2⟩, u2, fun lt => absurd q lt.ne⟩
    exact ⟨first, fun t r ht hr => second t r ht hr (first t ht)⟩

/-- Beyond each bound there is a power that reaches everything. -/
theorem exists_big (h : ResP (Gr Label.Pow fun x y => y + lN x) R) (a : O) : ∃ b > a, ∀ β, ω ^ b ≤ β → R (ω ^ b) β := by
  obtain ⟨κ, h1, -, h2⟩ := RoadFoothillsMinimal.universal h id (ω ^ a)
  obtain ⟨b, -, rfl⟩ := Label.top_pow h h2
  exact ⟨b, (opow_lt_opow_iff_right one_lt_omega0).1 h1, h2⟩

/-- **From each power each way leads somewhere.** -/
theorem exists_ev (h : ResP (Gr Label.Pow fun x y => y + lN x) R) : ∀ (t : Nm) (c : O), Wf Λ t → Lab t c → ∃ y, Ev R c y t
  | .o, c, _, _ => ⟨(c, none), rfl⟩
  | .pos t π, c, hw, hl => by
    obtain ⟨y, hy⟩ := exists_ev h t c hw.1 hl.1
    exact ⟨_, hy.pos_ok hw.2.2.2 hl⟩
  | .ext t r, c, hw, hl => by
    obtain ⟨y0, h0⟩ := exists_ev h t c hw.1 hl.1
    obtain ⟨b, b1, b2⟩ := exists_big h y0.1
    obtain ⟨y, hy⟩ := exists_ev h r b hw.2 (hl.2.mono (h0.le.trans b1.le))
    exact ⟨y, y0, b, h0, b1, hy, b2 _ hy.ge⟩

end LogicUnity.CrossRepo.RoadFoothillBase.Rest
