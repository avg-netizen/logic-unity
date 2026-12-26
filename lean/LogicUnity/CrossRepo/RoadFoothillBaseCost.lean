import LogicUnity.CrossRepo.RoadFoothillBaseCover

/-!
# The base with marks: the cost of a finite set over a power

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

A *cost* `Nm` describes a way from a power to a later point: nothing (`o`), a step to a position of the block in which one is (`pos`: a
label, the mark `w`, a place in the first gap, the end), or a step to a later power that reaches the end of its own way (`ext t r`). `V` is its
value, an ordinal: a step adds `ω ^ ·` of its strength. `Ev R c y t`: the way `t` leads from the power of block `c` to `y`.

* `Cov.mn`: **if the way `t` leads from `c` to `y`, each way `s` with `V s ≤ V t` and labels below `c` leads from `c` to some `y' ≤ y`.**
* `Cov.exists_ev`: from each power each way with labels below it leads somewhere.
-/

set_option linter.unusedSectionVars false

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower.Cov

open Jump (ResP Cp)
open Region (bot_iff)
open Pt Ordinal

/-- Positions in a block after its power. -/
inductive Po (G : Type 1) : Type 1
  | lb (x : Ordinal.{0})
  | w
  | g (d : G)
  | e

/-- Ways. -/
inductive Nm (G : Type 1) : Type 1
  | o
  | pos (t : Nm G) (π : Po G)
  | ext (t r : Nm G)

variable {G : Type 1} [LinearOrder G] [OrderBot G] {R : Mm G → Mm G → Prop} {S : G → G → Prop}

def pt (a : Ordinal.{0}) : Option (Po G) → Pt G
  | none => v a 0
  | some (.lb x) => v a x
  | some .w => w a
  | some (.g d) => z a 0 d
  | some .e => n a

/-- The place is held from below by finitely many places before it. -/
def Pin (S : G → G → Prop) (d : G) : Prop := ∃ P : Set G, P.Finite ∧ d ∈ P ∧ (∀ e ∈ P, e ≤ d) ∧
  ∀ g : G → G, (∀ e ∈ P, ∀ e' ∈ P, e < e' → g e < g e') → (∀ e ∈ P, ∀ e' ∈ P, S e e' → S (g e) (g e')) → d ≤ g d

section defs
variable (Λ : Ordinal.{0}) (rk : G → Ordinal.{0})

/-- Strength of a position. -/
noncomputable def ex : Option (Po G) → Ordinal.{0}
  | none => 0
  | some (.lb x) => x
  | some .w => Λ
  | some (.g d) => Λ + 1 + rk d
  | some .e => Λ + Λ

noncomputable def V : Nm G → Ordinal.{0}
  | .o => 0
  | .pos t π => V t + ω ^ ex Λ rk (some π)
  | .ext t r => V t + ω ^ (Λ + Λ + 1 + V r)
end defs

def Lab : Nm G → Ordinal.{0} → Prop
  | .o, _ => True
  | .pos t π, k => Lab t k ∧ ∀ x, π = .lb x → x < k
  | .ext t r, k => Lab t k ∧ Lab r k

def lp : Nm G → Option (Po G)
  | .o => none
  | .pos _ π => some π
  | .ext _ r => lp r

def NP : Nm G → Prop
  | .pos _ _ => False
  | _ => True

def sz : Nm G → ℕ
  | .o => 0
  | .pos t _ => sz t + 1
  | .ext t r => sz t + sz r + 1

def Pok (S : G → G → Prop) (Λ : Ordinal.{0}) : Po G → Prop
  | .lb x => x ≠ 0 ∧ x < Λ
  | .g d => Pin S d
  | _ => True

/-- Well-formed ways. -/
def Wf (S : G → G → Prop) (Λ : Ordinal.{0}) (rk : G → Ordinal.{0}) : Nm G → Prop
  | .o => True
  | .pos t π => Wf S Λ rk t ∧ NP t ∧ ex Λ rk (lp t) < ex Λ rk (some π) ∧ Pok S Λ π
  | .ext t r => Wf S Λ rk t ∧ Wf S Λ rk r

/-- The way `t` leads from the power of block `c` to `y`. -/
def Ev (R : Mm G → Mm G → Prop) : Ordinal.{0} → Pt G → Nm G → Prop
  | c, y, .o => y = v c 0
  | c, y, .pos t π => ∃ y0, Ev R c y0 t ∧ y = pt (blk y0) (some π) ∧ ok y
  | c, y, .ext t r => ∃ y0 b, Ev R c y0 t ∧ blk y0 < b ∧ Ev R b y r ∧ Q R (v b 0) y

/-- What is needed of the numbers. -/
structure Num (Λ : Ordinal.{0}) (rk : G → Ordinal.{0}) : Prop where
  mono : StrictMono rk
  lt : ∀ d, 1 + rk d < Λ

section num
variable {Λ : Ordinal.{0}} {rk : G → Ordinal.{0}}

omit [LinearOrder G] [OrderBot G] in
@[simp] theorem blk_pt (a : Ordinal.{0}) (p : Option (Po G)) : blk (pt a p) = a := by
  rcases p with _ | (_ | _ | _ | _) <;> rfl

theorem pt_lt (N : Num Λ rk) {a : Ordinal.{0}} {p q : Option (Po G)} (hp : ∀ x, p = some (.lb x) → x < Λ) (hq : ∀ x, q = some (.lb x) → x < Λ)
    (l : ex Λ rk p < ex Λ rk q) : pt a p < pt a q := by
  have g1 : ∀ d, Λ ≤ Λ + 1 + rk d := fun d => (le_self_add).trans le_self_add
  have g2 : ∀ d, Λ + 1 + rk d < Λ + Λ := fun d => by rw [add_assoc]; exact (add_lt_add_iff_left Λ).2 (N.lt d)
  have g3 : Λ ≤ Λ + Λ := le_self_add
  rcases p with _ | (x | _ | d | _) <;> rcases q with _ | (y | _ | d' | _) <;> simp only [ex] at l <;> simp only [pt, lt_def, blk, kd, nx, dx] <;> try simp
  all_goals first
    | exact absurd l (lt_irrefl _)
    | exact absurd l not_lt_zero
    | exact l
    | exact pos_iff_ne_zero.1 l
    | exact absurd (l.trans (hq _ rfl)) (not_lt.2 le_rfl)
    | exact absurd (l.trans (hq _ rfl)) (not_lt.2 (g1 _))
    | exact absurd (l.trans (hq _ rfl)) (not_lt.2 g3)
    | exact absurd l (not_lt.2 (g1 _))
    | exact N.mono.lt_iff_lt.1 ((add_lt_add_iff_left _).1 l)
    | exact absurd l (not_lt.2 g3)
    | exact absurd l (not_lt.2 (g2 _).le)

theorem lp_ok : ∀ {t : Nm G}, Wf S Λ rk t → ∀ π, lp t = some π → Pok S Λ π
  | .o, _, π, e => by cases e
  | .pos t π', h, π, e => by cases e; exact h.2.2.2
  | .ext t r, h, π, e => lp_ok (t := r) h.2 π e

theorem lp_lab {t : Nm G} (h : Wf S Λ rk t) (x) (e : lp t = some (.lb x)) : x < Λ := (lp_ok h _ e).2

theorem Ev.ok : ∀ {t : Nm G} {c y}, Ev R c y t → ok y
  | .o, _, _, h => by cases h; exact .inl rfl
  | .pos _ _, _, _, h => by obtain ⟨_, _, _, h⟩ := h; exact h
  | .ext _ r, _, _, h => by obtain ⟨_, _, _, _, h, _⟩ := h; exact Ev.ok h

theorem Ev.eq : ∀ {t : Nm G} {c y}, Ev R c y t → y = pt (blk y) (lp t)
  | .o, _, _, h => by cases h; rfl
  | .pos t π, _, _, h => by obtain ⟨y0, _, rfl, _⟩ := h; rw [blk_pt]; rfl
  | .ext _ r, _, _, h => by obtain ⟨_, _, _, _, h, _⟩ := h; exact Ev.eq (t := r) h

theorem Ev.le : ∀ {t : Nm G} {c y}, Ev R c y t → c ≤ blk y
  | .o, _, _, h => by cases h; exact le_rfl
  | .pos t π, _, _, h => by obtain ⟨y0, h, rfl, _⟩ := h; rw [blk_pt]; exact h.le
  | .ext _ r, _, _, h => by obtain ⟨_, _, h0, l, h, _⟩ := h; exact h0.le.trans (l.le.trans h.le)

/-- The step to a position goes forward. -/
theorem Ev.step (N : Num Λ rk) {t : Nm G} {π : Po G} (hw : Wf S Λ rk (.pos t π)) {c y0} (h : Ev R c y0 t) : y0 < pt (blk y0) (some π) := by
  conv_lhs => rw [h.eq]
  exact pt_lt N (fun x e => lp_lab hw.1 x e) (fun x e => by cases e; exact hw.2.2.2.2) hw.2.2.1

/-- Two sums with one last step each. -/
theorem star {a b e f : Ordinal.{0}} (l : a + ω ^ e ≤ b + ω ^ f) : a + ω ^ e ≤ b ∨ e < f ∨ (e = f ∧ a + ω ^ e = b + ω ^ f) := by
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

theorem lt_step (a e : Ordinal.{0}) : a < a + ω ^ e := lt_add_of_pos_right _ (opow_pos _ omega0_pos)

theorem ex_lt (N : Num Λ rk) {S : G → G → Prop} {π : Po G} (h : Pok S Λ π) (v : Ordinal.{0}) : ex Λ rk (some π) < Λ + Λ + 1 + v := by
  have l0 : Λ + Λ < Λ + Λ + 1 + v := (lt_add_one _).trans_le le_self_add
  cases π with
  | lb x => exact (h.2.trans_le le_self_add).trans l0
  | w => exact (le_self_add (a := Λ) (b := Λ)).trans_lt l0
  | g d => refine lt_trans ?_ l0; simp only [ex]; rw [add_assoc]; exact (add_lt_add_iff_left Λ).2 (N.lt d)
  | e => exact l0

theorem th_lt {a b : Ordinal.{0}} : Λ + Λ + 1 + a < Λ + Λ + 1 + b ↔ a < b := add_lt_add_iff_left _

end num

/-! ### Copies of ways -/

/-- What a copying map does. -/
structure Hom (R : Mm G → Mm G → Prop) (E : Set (Pt G)) (b₀ : Ordinal.{0}) (f : Pt G → Pt G) : Prop where
  ok : ∀ x ∈ E, ok (f x)
  lt : ∀ x ∈ E, ∀ y ∈ E, x < y ↔ f x < f y
  pp : ∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, PP x y z ↔ PP (f x) (f y) (f z)
  q : ∀ x ∈ E, ∀ y ∈ E, Q R x y ↔ Q R (f x) (f y)
  fix : ∀ x ∈ E, blk x < b₀ → f x = x

theorem Hom.sub {E E' : Set (Pt G)} {b₀ : Ordinal.{0}} {f : Pt G → Pt G} (H : Hom R E b₀ f) (l : E' ⊆ E) : Hom R E' b₀ f :=
  ⟨fun x hx => H.ok x (l hx), fun x hx y hy => H.lt x (l hx) y (l hy), fun x hx y hy z hz => H.pp x (l hx) y (l hy) z (l hz),
    fun x hx y hy => H.q x (l hx) y (l hy), fun x hx => H.fix x (l hx)⟩

theorem Hom.pow {E : Set (Pt G)} {b₀ : Ordinal.{0}} {f : Pt G → Pt G} (H : Hom R E b₀ f) (b0 : 0 < b₀) (hz : (z 0 0 ⊥ : Pt G) ∈ E) {a : Ordinal.{0}}
    (ha : b₀ ≤ a) (hv : v a 0 ∈ E) : ∃ a', f (v a 0) = v a' 0 := by
  have := (H.pp _ hz _ hv _ hv).1 (.inl ⟨a, ⟨by simp, b0.trans_le ha⟩, rfl, by simp⟩)
  rw [H.fix _ hz b0] at this
  exact PP_p this (by simp)

theorem Hom.w {E : Set (Pt G)} {b₀ : Ordinal.{0}} {f : Pt G → Pt G} (H : Hom R E b₀ f) {a a' : Ordinal.{0}} (hv : v a 0 ∈ E) (hw : Pt.w a ∈ E)
    (e : f (v a 0) = v a' 0) : f (Pt.w a) = Pt.w a' := by
  have := (H.pp _ hv _ hw _ hw).1 (.inr (.inl ⟨a, rfl, rfl, rfl⟩))
  rw [e] at this; exact PP_w this

variable {Λ : Ordinal.{0}} {rk : G → Ordinal.{0}}

/-- **A finite set of points carries the way.** -/
theorem sup [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) (N : Num Λ rk) {b₀ : Ordinal.{0}} (b0 : 0 < b₀) : ∀ (q : Nm G), Wf S Λ rk q → Lab q b₀ →
    ∀ b y, b₀ ≤ b → Ev R b y q → ∃ E : Set (Pt G), E.Finite ∧ (∀ p ∈ E, ok p ∧ p ≤ y) ∧ (z 0 0 ⊥ : Pt G) ∈ E ∧ v b 0 ∈ E ∧ y ∈ E ∧ v (blk y) 0 ∈ E ∧
      ∀ f, Hom R E b₀ f → ∃ b' y', f (v b 0) = v b' 0 ∧ Ev R b' y' q ∧ y' ≤ f y ∧ f (v (blk y) 0) = v (blk y') 0 := by
  intro q
  induction q with
  | o =>
    rintro - - b y hb rfl
    have l0 : (z 0 0 ⊥ : Pt G) < v b 0 := lt_v.2 (b0.trans_le hb)
    refine ⟨{z 0 0 ⊥, v b 0}, by simp, ?_, by simp, by simp, by simp, by simp, fun f H => ?_⟩
    · rintro p (rfl | rfl)
      · exact ⟨le_rfl, l0.le⟩
      · exact ⟨.inl rfl, le_rfl⟩
    · obtain ⟨b', e⟩ := H.pow b0 (by simp) hb (by simp)
      exact ⟨b', v b' 0, e, rfl, e.ge, by simpa using e⟩
  | pos t π ih =>
    rintro hw ⟨hl, hπ⟩ b y hb ⟨y0, hy0, rfl, hok⟩
    obtain ⟨E, fE, E1, E2, E3, E4, E5, E6⟩ := ih hw.1 hl b y0 hb hy0
    have st := hy0.step N hw
    set a := blk y0 with ha
    have ba : b₀ ≤ a := hb.trans hy0.le
    -- the points to add
    obtain ⟨X, fX, X1, X2, X3⟩ : ∃ X : Set (Pt G), X.Finite ∧ (∀ p ∈ X, ok p ∧ p ≤ pt a (some π)) ∧ pt a (some π) ∈ X ∧
        ∀ f a', Hom R (E ∪ X) b₀ f → f (v a 0) = v a' 0 → ok (pt a' (some π)) ∧ pt a' (some π) ≤ f (pt a (some π)) := by
      cases π with
      | lb x =>
        have xb := hπ x rfl
        refine ⟨{z x x ⊥, v a x}, by simp, ?_, by simp [pt], fun f a' H e => ?_⟩
        · rintro p (rfl | rfl)
          · exact ⟨le_rfl, (lt_of_blk (show blk (z x x ⊥ : Pt G) < blk (v a x : Pt G) from xb.trans_le ba)).le⟩
          · exact ⟨hok, le_rfl⟩
        · have hv : v a 0 ∈ E ∪ {z x x ⊥, v a x} := .inl E5
          have m1 : (z x x ⊥ : Pt G) ∈ E ∪ {z x x ⊥, v a x} := by simp
          have m2 : (v a x : Pt G) ∈ E ∪ {z x x ⊥, v a x} := by simp
          have := (H.pp _ m1 _ hv _ m2).1 (.inl ⟨a, ⟨by simp, xb.trans_le ba⟩, rfl, by simp⟩)
          rw [H.fix _ m1 xb, e] at this
          have e2 := PP_v this
          rw [lab_z] at e2
          have := H.ok _ m2
          rw [e2] at this
          exact ⟨this, e2.ge⟩
      | w =>
        refine ⟨{w a}, by simp, ?_, by simp [pt], fun f a' H e => ⟨trivial, ?_⟩⟩
        · rintro p rfl; exact ⟨trivial, le_rfl⟩
        · exact (H.w (.inl E5) (.inr rfl) e).ge
      | e =>
        refine ⟨{w a, n a}, by simp, ?_, by simp [pt], fun f a' H e => ⟨trivial, ?_⟩⟩
        · rintro p (rfl | rfl)
          · exact ⟨trivial, le_n.2 le_rfl⟩
          · exact ⟨trivial, le_rfl⟩
        · have m1 : (w a : Pt G) ∈ E ∪ {w a, n a} := by simp
          have m2 : (n a : Pt G) ∈ E ∪ {w a, n a} := by simp
          have := (H.pp _ m1 _ m2 _ m2).1 (.inr (.inr ⟨a, rfl, rfl, rfl⟩))
          rw [H.w (.inl E5) m1 e] at this
          exact (PP_n this).ge
      | g d =>
        obtain ⟨P, fP, P1, P2, P3⟩ : Pin S d := hw.2.2.2
        refine ⟨insert (w a) ((fun e => z a 0 e) '' P), (fP.image _).insert _, ?_, .inr ⟨d, P1, rfl⟩, fun f a' H e => ⟨zero_le, ?_⟩⟩
        · rintro p (rfl | ⟨e, he, rfl⟩)
          · exact ⟨trivial, (lt_def.2 (by simp [pt])).le⟩
          · exact ⟨zero_le, le_def.2 (by simpa [pt] using P2 e he)⟩
        · have mw : (w a : Pt G) ∈ E ∪ insert (w a) ((fun e => z a 0 e) '' P) := .inr (.inl rfl)
          have mz : ∀ e ∈ P, (z a 0 e : Pt G) ∈ E ∪ insert (w a) ((fun e => z a 0 e) '' P) := fun e he => .inr (.inr ⟨e, he, rfl⟩)
          have ew := H.w (.inl E5) mw e
          by_contra c
          have c : f (z a 0 d) < z a' 0 d := not_le.1 c
          have key : ∀ e, ∃ e', e ∈ P → f (z a 0 e) = z a' 0 e' := fun e => by
            by_cases he : e ∈ P
            · have l1 := (H.lt _ mw _ (mz e he)).1 (lt_def.2 (by simp))
              rw [ew] at l1
              have l2 : f (z a 0 e) ≤ f (z a 0 d) := by
                rcases (P2 e he).lt_or_eq with q | rfl
                · exact ((H.lt _ (mz e he) _ (mz d P1)).1 (lt_def.2 (by simpa using q))).le
                · exact le_rfl
              obtain ⟨e', h'⟩ := in_gap (z0_le l1) (l2.trans c.le)
              exact ⟨e', fun _ => h'⟩
            · exact ⟨e, fun q => absurd q he⟩
          choose g hg using key
          have gm : ∀ e ∈ P, ∀ e' ∈ P, e < e' → g e < g e' := fun e he e' he' l => by
            have := (H.lt _ (mz e he) _ (mz e' he')).1 (lt_def.2 (by simpa using l))
            rw [hg e he, hg e' he', lt_def] at this
            simpa using this
          have := P3 g gm fun e he e' he' k => by
            by_cases ne : e = ⊥
            · subst ne
              rw [(bot_iff hS.res _).1 k]
              exact Region.refl hS.res _
            · have k1 := (H.q _ (mz e he) _ (mz e' he')).1 ((gap_iff h hS (a := a) (x := 0) zero_le ne).1 k)
              rw [hg e he, hg e' he'] at k1
              by_cases ng : g e = ⊥
              · rw [ng] at k1 ⊢
                have := Q_z0 h k1
                simp only [Pt.z.injEq, true_and] at this
                rw [this]; exact Region.refl hS.res _
              · exact (gap_iff h hS (a := a') (x := 0) zero_le ng).2 k1
          rw [hg d P1, lt_def] at c
          exact absurd (show g d < d by simpa using c) (not_lt.2 this)
    refine ⟨E ∪ X, fE.union fX, ?_, .inl E2, .inl E3, .inr X2, .inl (by rw [blk_pt]; exact E5), fun f H => ?_⟩
    · rintro p (hp | hp)
      · exact ⟨(E1 p hp).1, (E1 p hp).2.trans st.le⟩
      · exact X1 p hp
    · obtain ⟨b', y', e1, e2, e3, e4⟩ := E6 f (H.sub Set.subset_union_left)
      obtain ⟨o1, o2⟩ := X3 f (blk y') H e4
      exact ⟨b', _, e1, ⟨y', e2, rfl, o1⟩, o2, by rw [blk_pt, blk_pt]; exact e4⟩
  | ext t r iht ihr =>
    rintro ⟨hw1, hw2⟩ ⟨hl1, hl2⟩ b y hb ⟨y0, b1, hy0, l, hy, k⟩
    have bb1 : b₀ ≤ b1 := hb.trans (hy0.le.trans l.le)
    obtain ⟨E, fE, E1, E2, E3, E4, E5, E6⟩ := iht hw1 hl1 b y0 hb hy0
    obtain ⟨E', fE', E1', E2', E3', E4', E5', E6'⟩ := ihr hw2 hl2 b1 y bb1 hy
    have y0y : y0 ≤ y := (lt_of_blk (l.trans_le hy.le)).le
    refine ⟨E ∪ E', fE.union fE', ?_, .inl E2, .inl E3, .inr E4', .inr E5', fun f H => ?_⟩
    · rintro p (hp | hp)
      · exact ⟨(E1 p hp).1, (E1 p hp).2.trans y0y⟩
      · exact E1' p hp
    · obtain ⟨b', y', e1, e2, e3, e4⟩ := E6 f (H.sub Set.subset_union_left)
      obtain ⟨b1', y1, d1, d2, d3, d4⟩ := E6' f (H.sub Set.subset_union_right)
      refine ⟨b', y1, e1, ⟨y', b1', e2, ?_, d2, ?_⟩, d3, d4⟩
      · have := (H.lt _ (.inl E5) _ (.inr E3')).1 (lt_v.2 l)
        rw [e4, d1, lt_v] at this; exact this
      · have := (H.q _ (.inr E3') _ (.inr E4')).1 k
        rw [d1] at this
        exact Q_mid h this d2.ok (v_le.2 d2.le) d3

/-- A power that reaches more than a way has a lower copy with that way. -/
theorem down [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) (N : Num Λ rk) {q : Nm G} (hw : Wf S Λ rk q) {b a : Ordinal.{0}} {y u : Pt G} (hl : Lab q b)
    (hy : Ev R b y q) (yu : y < u) (k : Q R (v b 0) u) (ab : a < b) :
    ∃ b' y', a < b' ∧ Ev R b' y' q ∧ Q R (v b' 0) y' ∧ blk y' < b := by
  have b0 : 0 < b := zero_le.trans_lt ab
  obtain ⟨E, fE, E1, E2, E3, E4, E5, E6⟩ := sup h hS N b0 q hw hl b y le_rfl hy
  have na : (n a : Pt G) < v b 0 := lt_v.2 ab
  have by' : v b 0 ≤ y := v_le.2 hy.le
  obtain ⟨f, f1, f2, f3, f4, f5, f6⟩ := copy h k (fE.insert (n a)) (by
    rintro x (rfl | hx)
    exacts [trivial, (E1 x hx).1]) (by
    rintro x (rfl | hx)
    exacts [(na.trans_le by').trans yu, (E1 x hx).2.trans_lt yu])
  have sub : E ⊆ insert (n a) E := Set.subset_insert _ _
  have H : Hom R E b f := Hom.sub ⟨f1, f2, f3, f4, fun x hx l => f6 x hx (lt_v.2 l)⟩ sub
  obtain ⟨b', y', e1, e2, e3, e4⟩ := E6 f H
  refine ⟨b', y', ?_, e2, ?_, ?_⟩
  · have := (f2 _ (.inl rfl) _ (sub E3)).1 na
    rw [f6 _ (.inl rfl) na, e1, lt_v] at this; exact this
  · have := (f4 _ (sub E3) _ (sub E4)).1 (Q_mid h k hy.ok by' yu.le)
    rw [e1] at this
    exact Q_mid h this e2.ok (v_le.2 e2.le) e3
  · exact lt_v.1 (e3.trans_lt (f5 _ (sub E4)))

theorem Lab.mono : ∀ {t : Nm G} {k k' : Ordinal.{0}}, Lab t k → k ≤ k' → Lab t k'
  | .o, _, _, _, _ => trivial
  | .pos _ _, _, _, h, l => ⟨Lab.mono h.1 l, fun x e => (h.2 x e).trans_le l⟩
  | .ext _ _, _, _, h, l => ⟨Lab.mono h.1 l, Lab.mono h.2 l⟩

/-- A position after a way, in the block that was found. -/
theorem Ev.pos_ok {t : Nm G} {π : Po G} {c : Ordinal.{0}} {y : Pt G} (hy : Ev R c y t) (hl : Lab (.pos t π) c) : Ev R c (pt (blk y) (some π)) (.pos t π) := by
  refine ⟨y, hy, rfl, ?_⟩
  cases π with
  | lb x => exact .inr ((hl.2 x rfl).trans_le hy.le)
  | g d => exact zero_le
  | _ => trivial

/-- **Ways of smaller value lead less far.** -/
theorem mn [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) (N : Num Λ rk) : ∀ m : ℕ, ∀ s : Nm G, sz s ≤ m → Wf S Λ rk s →
    (∀ t, Wf S Λ rk t → ∀ c y, Lab s c → Ev R c y t → V Λ rk s ≤ V Λ rk t → ∃ y', Ev R c y' s ∧ y' ≤ y ∧ (V Λ rk s < V Λ rk t → y' < y)) ∧
    ∀ t r, Wf S Λ rk t → Wf S Λ rk r → ∀ c y0 b y, Lab s c → Ev R c y0 t → blk y0 < b → Ev R b y r → Q R (v b 0) y →
      V Λ rk s < V Λ rk (.ext t r) → ∃ y', Ev R c y' s ∧ blk y' < b := by
  intro m
  induction m with
  | zero =>
    intro s hs _
    cases s with
    | o =>
      refine ⟨fun t ht c y _ hy l => ⟨v c 0, rfl, v_le.2 hy.le, fun l => ?_⟩, fun t r _ _ c y0 b y _ h0 l _ _ _ => ⟨v c 0, rfl, h0.le.trans_lt l⟩⟩
      cases t with
      | o => exact absurd l (lt_irrefl _)
      | pos t π =>
        obtain ⟨y0, h0, rfl, -⟩ := hy
        exact (v_le.2 h0.le).trans_lt (h0.step N ht)
      | ext t r =>
        obtain ⟨y0, b, h0, l, hy, -⟩ := hy
        exact lt_of_blk (h0.le.trans_lt (l.trans_le hy.le))
    | _ => simp [sz] at hs
  | succ m ih =>
    intro s hs hw
    -- the second part follows from the first, for the way before
    have second : ∀ t r, Wf S Λ rk t → Wf S Λ rk r →
        (∀ c y, Lab s c → Ev R c y t → V Λ rk s ≤ V Λ rk t → ∃ y', Ev R c y' s ∧ y' ≤ y ∧ (V Λ rk s < V Λ rk t → y' < y)) →
        ∀ c y0 b y, Lab s c → Ev R c y0 t → blk y0 < b → Ev R b y r → Q R (v b 0) y →
          V Λ rk s < V Λ rk (.ext t r) → ∃ y', Ev R c y' s ∧ blk y' < b := by
      intro t r ht hr M c y0 b y hl h0 l hy k lt
      cases s with
      | o => exact ⟨v c 0, rfl, h0.le.trans_lt l⟩
      | pos s0 π =>
        simp only [sz] at hs
        obtain ⟨y', e1, e2⟩ := (ih s0 (by omega) hw.1).2 t r ht hr c y0 b y hl.1 h0 l hy k ((lt_step _ _).trans lt)
        exact ⟨_, e1.pos_ok hl, by rwa [blk_pt]⟩
      | ext s0 q =>
        simp only [sz] at hs
        rcases star (show V Λ rk s0 + ω ^ (Λ + Λ + 1 + V Λ rk q) ≤ V Λ rk t + ω ^ (Λ + Λ + 1 + V Λ rk r) from lt.le) with q1 | q1 | q1
        · obtain ⟨y', e1, e2, -⟩ := M c y0 hl h0 q1
          exact ⟨y', e1, (blk_le e2).trans_lt l⟩
        · have q1 := th_lt.1 q1
          obtain ⟨y1, e1, e2⟩ := (ih s0 (by omega) hw.1).2 t r ht hr c y0 b y hl.1 h0 l hy k ((lt_step _ _).trans lt)
          have cb : c ≤ b := h0.le.trans l.le
          obtain ⟨u, u1, u2, u3⟩ := (ih q (by omega) hw.2).1 r hr b y (hl.2.mono cb) hy q1.le
          obtain ⟨b', y', w1, w2, w3, w4⟩ := down h hS N hw.2 (hl.2.mono cb) u1 (u3 q1) k e2
          exact ⟨y', ⟨y1, b', e1, w1, w2, w3⟩, w4⟩
        · exact absurd q1.2 lt.ne
    have first : ∀ t, Wf S Λ rk t → ∀ c y, Lab s c → Ev R c y t → V Λ rk s ≤ V Λ rk t →
        ∃ y', Ev R c y' s ∧ y' ≤ y ∧ (V Λ rk s < V Λ rk t → y' < y) := by
      intro t
      induction t with
      | o =>
        intro _ c y hl hy l
        cases s with
        | o => exact ⟨y, hy, le_rfl, fun l => absurd l (lt_irrefl _)⟩
        | pos s0 π => exact absurd l (not_le.2 (zero_le.trans_lt (lt_step _ _)))
        | ext s0 q => exact absurd l (not_le.2 (zero_le.trans_lt (lt_step _ _)))
      | pos t π' iht =>
        intro ht c y hl hy l
        obtain ⟨y0, h0, rfl, ho⟩ := hy
        have st := h0.step N ht
        have old : V Λ rk s ≤ V Λ rk t → ∃ y', Ev R c y' s ∧ y' ≤ pt (blk y0) (some π') ∧ (V Λ rk s < V Λ rk (.pos t π') → y' < pt (blk y0) (some π')) := fun q => by
          obtain ⟨y', e1, e2, -⟩ := iht ht.1 c y0 hl h0 q
          exact ⟨y', e1, (e2.trans_lt st).le, fun _ => e2.trans_lt st⟩
        cases s with
        | o => exact old zero_le
        | ext s0 q =>
          rcases star (show V Λ rk s0 + ω ^ (Λ + Λ + 1 + V Λ rk q) ≤ V Λ rk t + ω ^ ex Λ rk (some π') from l) with q1 | q1 | q1
          · exact old q1
          · exact absurd q1 (ex_lt N ht.2.2.2 _).asymm
          · exact absurd q1.1 (ex_lt N ht.2.2.2 _).ne'
        | pos s0 π =>
          simp only [sz] at hs
          rcases star (show V Λ rk s0 + ω ^ ex Λ rk (some π) ≤ V Λ rk t + ω ^ ex Λ rk (some π') from l) with q1 | q1
          · exact old q1
          -- `s0` lies in or before the block of `y0`
          have l0 : V Λ rk s0 ≤ V Λ rk t := by
            have l1 := (lt_step (V Λ rk s0) (ex Λ rk (some π))).le.trans l
            cases s0 with
            | o => exact zero_le
            | pos _ _ => exact hw.2.1.elim
            | ext s1 q =>
              rcases star (show V Λ rk s1 + ω ^ (Λ + Λ + 1 + V Λ rk q) ≤ V Λ rk t + ω ^ ex Λ rk (some π') from l1) with q2 | q2 | q2
              · exact q2
              · exact absurd q2 (ex_lt N ht.2.2.2 _).asymm
              · exact absurd q2.1 (ex_lt N ht.2.2.2 _).ne'
          obtain ⟨y1, e1, e2, -⟩ := (ih s0 (by omega) hw.1).1 t ht.1 c y0 hl.1 h0 l0
          have lab : ∀ x, some π = some (Po.lb x) → x < Λ := fun x e => by cases e; exact hw.2.2.2.2
          have lab' : ∀ x, some π' = some (Po.lb x) → x < Λ := fun x e => by cases e; exact ht.2.2.2.2
          have ππ : ex Λ rk (some π) < ex Λ rk (some π') → pt (blk y1) (some π) < pt (blk y0) (some π') := fun q => by
            rcases (blk_le e2).lt_or_eq with q' | q'
            · exact lt_of_blk (by rw [blk_pt, blk_pt]; exact q')
            · rw [q']; exact pt_lt N lab lab' q
          refine ⟨_, e1.pos_ok hl, ?_, fun lt => ?_⟩
          · rcases q1 with q1 | q1
            · exact (ππ q1).le
            · rcases (blk_le e2).lt_or_eq with q' | q'
              · exact (lt_of_blk (by rw [blk_pt, blk_pt]; exact q')).le
              · rw [q']
                have : π = π' := by
                  have g1 : ∀ d, Λ < Λ + 1 + rk d := fun d => (lt_add_one _).trans_le le_self_add
                  have g2 : ∀ d, Λ + 1 + rk d < Λ + Λ := fun d => by rw [add_assoc]; exact (add_lt_add_iff_left Λ).2 (N.lt d)
                  have g3 : Λ < Λ + Λ := (g1 ⊥).trans (g2 ⊥)
                  have h3 := q1.1
                  have p1 := lab; have p2 := lab'
                  cases π <;> cases π' <;> simp only [ex] at h3
                  all_goals first
                    | rfl
                    | exact congrArg Po.lb h3
                    | exact absurd h3 (p1 _ rfl).ne
                    | exact absurd h3 (p2 _ rfl).ne'
                    | exact absurd h3 ((p1 _ rfl).trans (g1 _)).ne
                    | exact absurd h3 ((p2 _ rfl).trans (g1 _)).ne'
                    | exact absurd h3 ((p1 _ rfl).trans g3).ne
                    | exact absurd h3 ((p2 _ rfl).trans g3).ne'
                    | exact absurd h3 (g1 _).ne
                    | exact absurd h3 (g1 _).ne'
                    | exact absurd h3 (g2 _).ne
                    | exact absurd h3 (g2 _).ne'
                    | exact absurd h3 g3.ne
                    | exact absurd h3 g3.ne'
                    | exact congrArg Po.g (N.mono.injective ((add_right_inj _).1 h3))
                rw [this]
          · rcases q1 with q1 | q1
            · exact ππ q1
            · exact absurd q1.2 lt.ne
      | ext t r iht _ =>
        intro ht c y hl hy l
        obtain ⟨y0, b, h0, lb, hy, k⟩ := hy
        have sec := second t r ht.1 ht.2 (iht ht.1) c y0 b y hl h0 lb hy k
        have fin : V Λ rk s < V Λ rk (.ext t r) → ∃ y', Ev R c y' s ∧ y' ≤ y ∧ (V Λ rk s < V Λ rk (.ext t r) → y' < y) := fun q => by
          obtain ⟨y', e1, e2⟩ := sec q
          have := lt_of_blk (e2.trans_le hy.le)
          exact ⟨y', e1, this.le, fun _ => this⟩
        rcases l.lt_or_eq with q | q
        · exact fin q
        cases s with
        | o => exact absurd q (zero_le.trans_lt (lt_step _ _)).ne
        | pos s0 π =>
          rcases star (show V Λ rk t + ω ^ (Λ + Λ + 1 + V Λ rk r) ≤ V Λ rk s0 + ω ^ ex Λ rk (some π) from q.ge) with q1 | q1 | q1
          · exact absurd (q1.trans_lt (lt_step _ _)) q.not_gt
          · exact absurd q1 (ex_lt N hw.2.2.2 _).asymm
          · exact absurd q1.1 (ex_lt N hw.2.2.2 _).ne'
        | ext s0 q' =>
          simp only [sz] at hs
          have cb : c ≤ b := h0.le.trans lb.le
          have ls0 : V Λ rk s0 < V Λ rk (.ext t r) := (lt_step _ _).trans_eq q
          have e : V Λ rk q' = V Λ rk r := by
            rcases star (show V Λ rk s0 + ω ^ (Λ + Λ + 1 + V Λ rk q') ≤ V Λ rk t + ω ^ (Λ + Λ + 1 + V Λ rk r) from l) with q1 | q1 | q1
            · exact absurd (q1.trans_lt (lt_step _ _)) q.not_lt
            · rcases star (show V Λ rk t + ω ^ (Λ + Λ + 1 + V Λ rk r) ≤ V Λ rk s0 + ω ^ (Λ + Λ + 1 + V Λ rk q') from q.ge) with q2 | q2 | q2
              · exact absurd (q2.trans_lt (lt_step _ _)) q.not_gt
              · exact absurd q1 q2.asymm
              · exact absurd q2.1 q1.ne'
            · exact (add_right_inj _).1 q1.1
          obtain ⟨y1, e1, e2⟩ := (ih s0 (by omega) hw.1).2 t r ht.1 ht.2 c y0 b y hl.1 h0 lb hy k ls0
          obtain ⟨y', u1, u2, -⟩ := (ih q' (by omega) hw.2).1 r ht.2 b y (hl.2.mono cb) hy e.le
          exact ⟨y', ⟨y1, b, e1, e2, u1, Q_mid h k u1.ok (v_le.2 u1.le) u2⟩, u2, fun lt => absurd q lt.ne⟩
    exact ⟨first, fun t r ht hr => second t r ht hr (first t ht)⟩

/-- **From each power each way leads somewhere.** -/
theorem exists_ev [WellFoundedLT G] [Small.{0} G] (hS : Gap S) (h : ResP PM R) : ∀ (t : Nm G) (c : Ordinal.{0}), Lab t c → ∃ y, Ev R c y t
  | .o, c, _ => ⟨v c 0, rfl⟩
  | .pos t π, c, hl => by
    obtain ⟨y, hy⟩ := exists_ev hS h t c hl.1
    exact ⟨_, hy.pos_ok hl⟩
  | .ext t r, c, hl => by
    obtain ⟨y0, h0⟩ := exists_ev hS h t c hl.1
    obtain ⟨b, b1, b2⟩ := power_all hS h (blk y0)
    obtain ⟨y, hy⟩ := exists_ev hS h r b (hl.2.mono (h0.le.trans b1.le))
    exact ⟨y, y0, b, h0, b1, hy, b2 y hy.ok (v_le.2 hy.le)⟩

end LogicUnity.CrossRepo.RoadFoothillBase.Lower.Cov
