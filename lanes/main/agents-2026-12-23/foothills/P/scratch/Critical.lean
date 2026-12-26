import Mathlib.SetTheory.Ordinal.Veblen
import LogicUnity.CrossRepo.RoadFoothillsParts

/-!
# Statements about common fixed points only

A term is built from constants (arbitrary ordinals), variables, sums and functions `veblen a`,
`a < m`. The variables run through common fixed points of these functions. `critical`: for two
terms there is a finite set `C` of ordinals, whose size is bounded by the lengths of the terms
alone and not by the constants, such that the comparison of the two values depends only on the
position of the variables among each other and to the members of `C`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsCritical

open Ordinal RoadFoothillsParts

/-- Terms, written as sums from the left. -/
inductive Tm (ι : Type) : Type 1
  | nil : Tm ι
  | const (c : Ordinal.{0}) (T : Tm ι) : Tm ι
  | var (i : ι) (T : Tm ι) : Tm ι
  | phi (a : Ordinal.{0}) (s T : Tm ι) : Tm ι

namespace Tm
variable {ι : Type}

/-- The value. -/
noncomputable def val (w : ι → Ordinal.{0}) : Tm ι → Ordinal.{0}
  | nil => 0
  | const c T => c + T.val w
  | var i T => w i + T.val w
  | phi a s T => veblen a (s.val w) + T.val w

/-- The length; a constant counts as one sign. -/
def size : Tm ι → ℕ
  | nil => 0
  | const _ T => 1 + T.size
  | var _ T => 1 + T.size
  | phi _ s T => 1 + s.size + T.size

/-- Only functions `veblen a` with `a < m` occur. -/
def Low (m : Ordinal.{0}) : Tm ι → Prop
  | nil => True
  | const _ T => T.Low m
  | var _ T => T.Low m
  | phi a s T => a < m ∧ s.Low m ∧ T.Low m

/-- Sums of terms. -/
def app : Tm ι → Tm ι → Tm ι
  | nil, t => t
  | const c T, t => const c (T.app t)
  | var i T, t => var i (T.app t)
  | phi a s T, t => phi a s (T.app t)

theorem val_app (w : ι → Ordinal.{0}) (s t : Tm ι) : (s.app t).val w = s.val w + t.val w := by
  induction s with
  | nil => simp [app, val]
  | const c T ih => simp [app, val, ih, add_assoc]
  | var i T ih => simp [app, val, ih, add_assoc]
  | phi a s T _ ih => simp [app, val, ih, add_assoc]

end Tm

open Tm

/-- The same comparison. -/
def Agree (a b a' b' : Ordinal.{0}) : Prop := (a < b ↔ a' < b') ∧ (a = b ↔ a' = b')

theorem Agree.symm {a b a' b' : Ordinal.{0}} (h : Agree a b a' b') : Agree b a b' a' := by
  refine ⟨?_, by rw [eq_comm, h.2, eq_comm]⟩
  rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq, h.1, h.2]

theorem Agree.le {a b a' b' : Ordinal.{0}} (h : Agree a b a' b') : a ≤ b ↔ a' ≤ b' := by
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h.1, h.2]

theorem agree_lt {a b a' b' : Ordinal.{0}} (h : a < b) (h' : a' < b') : Agree a b a' b' :=
  ⟨iff_of_true h h', iff_of_false h.ne h'.ne⟩

theorem agree_gt {a b a' b' : Ordinal.{0}} (h : b < a) (h' : b' < a') : Agree a b a' b' :=
  (agree_lt h h').symm

/-- `C` does not distinguish `w` and `w'`. -/
def Same {ι : Type} (C : Finset Ordinal.{0}) (w w' : ι → Ordinal.{0}) : Prop :=
  (∀ i, ∀ c ∈ C, Agree (w i) c (w' i) c) ∧ ∀ i j, Agree (w i) (w j) (w' i) (w' j)

theorem Same.mono {ι : Type} {C D : Finset Ordinal.{0}} {w w' : ι → Ordinal.{0}} (h : Same D w w')
    (hs : C ⊆ D) : Same C w w' := ⟨fun i c hc => h.1 i c (hs hc), h.2⟩

/-! ### One step -/

theorem absorb {c p t : Ordinal.{0}} (hp : IsPrincipal (· + ·) p) (h : c < p) (ht : p ≤ t) :
    c + t = t := by
  obtain ⟨r, rfl⟩ := exists_add_of_le ht
  rw [← add_assoc, isPrincipal_add_iff_add_left_eq_self.1 hp c h]

theorem step {X c U T p T' X' c' U' S p' S' : Ordinal.{0}}
    (hc : IsPrincipal (· + ·) c) (hc' : IsPrincipal (· + ·) c')
    (hX : X = c + U) (hX' : X' = c' + U')
    (h1 : c < p → T < p → X < p) (h1' : c' < p' → S < p' → X' < p')
    (h2 : c < p → p ≤ T → X = T) (h2' : c' < p' → p' ≤ S → X' = S)
    (a1 : Agree c p c' p') (a2 : Agree T' c S' c') (a3 : Agree X T' X' S')
    (a4 : Agree T p S p') (a5 : Agree T (p + T') S (p' + S')) (a6 : Agree U T' U' S') :
    Agree X (p + T') X' (p' + S') := by
  rcases lt_trichotomy c p with h | h | h
  · have h' := a1.1.1 h
    rcases lt_or_ge T p with g | g
    · exact agree_lt ((h1 h g).trans_le (le_add_of_nonneg_right zero_le))
        ((h1' h' (a4.1.1 g)).trans_le (le_add_of_nonneg_right zero_le))
    · rw [h2 h g, h2' h' (a4.symm.le.1 g)]; exact a5
  · have h' := a1.2.1 h
    subst h; subst h'
    rw [hX, hX']
    refine ⟨?_, ?_⟩
    · rw [add_lt_add_iff_left, add_lt_add_iff_left]; exact a6.1
    · rw [add_right_inj, add_right_inj]; exact a6.2
  · have h' := a1.symm.1.1 h
    rcases lt_or_ge T' c with g | g
    · refine agree_gt ?_ ?_
      · rw [hX]; exact (hc h g).trans_le (le_add_of_nonneg_right zero_le)
      · rw [hX']; exact (hc' h' (a2.1.1 g)).trans_le (le_add_of_nonneg_right zero_le)
    · rw [absorb hc h g, absorb hc' h' (a2.symm.le.1 g)]; exact a3

section
variable {ι : Type} {m : Ordinal.{0}}

/-- The comparison of `t` and `t'` depends on at most `7 ^ N` critical points. -/
def Dec (ι : Type) (m : Ordinal.{0}) (N : ℕ) (f g : (ι → Ordinal.{0}) → Ordinal.{0}) : Prop :=
  ∃ C : Finset Ordinal.{0}, C.card ≤ 7 ^ N ∧ ∀ w w' : ι → Ordinal.{0},
    (∀ i, Atom m (w i)) → (∀ i, Atom m (w' i)) → Same C w w' → Agree (f w) (g w) (f w') (g w')

theorem Dec.symm {N : ℕ} {f g : (ι → Ordinal.{0}) → Ordinal.{0}} (h : Dec ι m N f g) :
    Dec ι m N g f := by
  obtain ⟨C, h1, h2⟩ := h
  exact ⟨C, h1, fun w w' a b c => (h2 w w' a b c).symm⟩

theorem Dec.of {N : ℕ} {f g f' g' : (ι → Ordinal.{0}) → Ordinal.{0}} (h : Dec ι m N f g)
    (H : ∀ w w' : ι → Ordinal.{0}, (∀ i, Atom m (w i)) → (∀ i, Atom m (w' i)) →
      Agree (f w) (g w) (f w') (g w') → Agree (f' w) (g' w) (f' w') (g' w')) :
    Dec ι m (N + 1) f' g' := by
  obtain ⟨C, h1, h2⟩ := h
  refine ⟨C, h1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N)), fun w w' a b c => ?_⟩
  exact H w w' a b (h2 w w' a b c)

theorem dec_const {N : ℕ} {f g : (ι → Ordinal.{0}) → Ordinal.{0}}
    (H : ∀ w w' : ι → Ordinal.{0}, (∀ i, Atom m (w i)) → (∀ i, Atom m (w' i)) →
      Agree (f w) (g w) (f w') (g w')) : Dec ι m N f g :=
  ⟨∅, by simp, fun w w' a b _ => H w w' a b⟩

theorem atom_principal (hm : 0 < m) {x : Ordinal.{0}} (h : Atom m x) :
    IsPrincipal (· + ·) x ∧ 0 < x := by
  have := h.2 0 hm
  rw [veblen_zero_apply] at this
  rw [← this]
  exact ⟨isPrincipal_add_omega0_opow x, opow_pos _ omega0_pos⟩

theorem veblen_principal (a x : Ordinal.{0}) :
    IsPrincipal (· + ·) (veblen a x) ∧ 0 < veblen a x := by
  obtain ⟨i, hi⟩ := veblen_mem_range_opow a x
  rw [← hi]
  exact ⟨isPrincipal_add_omega0_opow i, opow_pos _ omega0_pos⟩

theorem card_six {α : Type*} [DecidableEq α] {C1 C2 C3 C4 C5 C6 : Finset α} {N : ℕ}
    (b1 : C1.card ≤ 7 ^ N) (b2 : C2.card ≤ 7 ^ N) (b3 : C3.card ≤ 7 ^ N) (b4 : C4.card ≤ 7 ^ N)
    (b5 : C5.card ≤ 7 ^ N) (b6 : C6.card ≤ 7 ^ N) :
    (C1 ∪ (C2 ∪ (C3 ∪ (C4 ∪ (C5 ∪ C6))))).card ≤ 7 ^ (N + 1) := by
  have e1 := Finset.card_union_le C1 (C2 ∪ (C3 ∪ (C4 ∪ (C5 ∪ C6))))
  have e2 := Finset.card_union_le C2 (C3 ∪ (C4 ∪ (C5 ∪ C6)))
  have e3 := Finset.card_union_le C3 (C4 ∪ (C5 ∪ C6))
  have e4 := Finset.card_union_le C4 (C5 ∪ C6)
  have e5 := Finset.card_union_le C5 C6
  rw [pow_succ]
  linarith

/-- A term that begins with an indecomposable value `p` against one that begins with the
indecomposable value `c`, or with a constant whose first summand is `c`. -/
theorem dec_step {N : ℕ} {X c U T p T' : (ι → Ordinal.{0}) → Ordinal.{0}}
    (P : ∀ w : ι → Ordinal.{0}, (∀ i, Atom m (w i)) →
      (IsPrincipal (· + ·) (c w) ∧ 0 < c w) ∧ (IsPrincipal (· + ·) (p w) ∧ 0 < p w) ∧
      X w = c w + U w ∧ (c w < p w → T w < p w → X w < p w) ∧ (c w < p w → p w ≤ T w → X w = T w))
    (a1 : Dec ι m N c p) (a2 : Dec ι m N T' c) (a3 : Dec ι m N X T') (a4 : Dec ι m N T p)
    (a5 : Dec ι m N T (fun w => p w + T' w)) (a6 : Dec ι m N U T') :
    Dec ι m (N + 1) X (fun w => p w + T' w) := by
  classical
  obtain ⟨C1, b1, d1⟩ := a1
  obtain ⟨C2, b2, d2⟩ := a2
  obtain ⟨C3, b3, d3⟩ := a3
  obtain ⟨C4, b4, d4⟩ := a4
  obtain ⟨C5, b5, d5⟩ := a5
  obtain ⟨C6, b6, d6⟩ := a6
  refine ⟨C1 ∪ (C2 ∪ (C3 ∪ (C4 ∪ (C5 ∪ C6)))), ?_, fun w w' a b s => ?_⟩
  · exact card_six b1 b2 b3 b4 b5 b6
  · obtain ⟨p1, p2, p3, p4, p5⟩ := P w a
    obtain ⟨q1, q2, q3, q4, q5⟩ := P w' b
    refine step p1.1 q1.1 p3 q3 p4 q4 p5 q5 (d1 w w' a b (s.mono ?_))
      (d2 w w' a b (s.mono ?_)) (d3 w w' a b (s.mono ?_)) (d4 w w' a b (s.mono ?_))
      (d5 w w' a b (s.mono ?_)) (d6 w w' a b (s.mono ?_))
    all_goals intro z hz; simp only [Finset.mem_union, hz, true_or, or_true]

/-- Two terms that both begin with an indecomposable value. -/
theorem dec_two {N : ℕ} {p T q T' : (ι → Ordinal.{0}) → Ordinal.{0}}
    (P : ∀ w : ι → Ordinal.{0}, (∀ i, Atom m (w i)) →
      (IsPrincipal (· + ·) (p w) ∧ 0 < p w) ∧ (IsPrincipal (· + ·) (q w) ∧ 0 < q w))
    (a1 : Dec ι m N p q) (a2 : Dec ι m N T' p) (a3 : Dec ι m N (fun w => p w + T w) T')
    (a4 : Dec ι m N T q) (a5 : Dec ι m N T (fun w => q w + T' w)) (a6 : Dec ι m N T T') :
    Dec ι m (N + 1) (fun w => p w + T w) (fun w => q w + T' w) :=
  dec_step (fun w a => ⟨(P w a).1, (P w a).2, rfl, fun h h' => (P w a).2.1 h h',
    fun h h' => absorb (P w a).2.1 h h'⟩) a1 a2 a3 a4 a5 a6

/-- A constant that is not `0` against an indecomposable value. -/
theorem dec_left {N : ℕ} {x : Ordinal.{0}} (hx : x ≠ 0) {T q T' : (ι → Ordinal.{0}) → Ordinal.{0}}
    (P : ∀ w : ι → Ordinal.{0}, (∀ i, Atom m (w i)) → (IsPrincipal (· + ·) (q w) ∧ 0 < q w))
    (a1 : Dec ι m N (fun _ => ω ^ log ω x) q) (a2 : Dec ι m N T' (fun _ => ω ^ log ω x))
    (a3 : Dec ι m N (fun w => x + T w) T')
    (a4 : Dec ι m N T q) (a5 : Dec ι m N T (fun w => q w + T' w))
    (a6 : Dec ι m N (fun w => (x - ω ^ log ω x) + T w) T') :
    Dec ι m (N + 1) (fun w => x + T w) (fun w => q w + T' w) := by
  have hle := opow_log_le_self ω hx
  have key : ∀ q : Ordinal.{0}, IsPrincipal (· + ·) q → ω ^ log ω x < q → x < q := by
    intro q hq h
    rcases isPrincipal_add_iff_zero_or_omega0_opow.1 hq with rfl | ⟨i, rfl⟩
    · exact absurd h (not_lt.2 zero_le)
    · have h1 := (opow_lt_opow_iff_right one_lt_omega0).1 h
      exact (lt_opow_succ_log_self one_lt_omega0 x).trans_le
        (opow_le_opow_right omega0_pos (Order.succ_le_of_lt h1))
  refine dec_step (c := fun _ => ω ^ log ω x) (U := fun w => (x - ω ^ log ω x) + T w)
    (fun w a => ⟨⟨isPrincipal_add_omega0_opow _, opow_pos _ omega0_pos⟩, P w a, ?_, ?_, ?_⟩)
    a1 a2 a3 a4 a5 a6
  · rw [← add_assoc, Ordinal.add_sub_cancel_of_le hle]
  · exact fun h h' => (P w a).1 (key _ (P w a).1 h) h'
  · exact fun h h' => absorb (P w a).1 (key _ (P w a).1 h) h'

/-- Comparison of `veblen a` with a constant is comparison of the argument with a constant. -/
theorem agree_const (a c : Ordinal.{0}) : ∃ d : Ordinal.{0}, ∀ x x' : Ordinal.{0},
    Agree x d x' d → Agree (veblen a x) c (veblen a x') c := by
  have hne : {d : Ordinal.{0} | c ≤ veblen a d}.Nonempty := ⟨c, right_le_veblen a c⟩
  refine ⟨sInf {d : Ordinal.{0} | c ≤ veblen a d}, ?_⟩
  set d := sInf {d : Ordinal.{0} | c ≤ veblen a d} with hd
  have h1 : c ≤ veblen a d := csInf_mem hne
  have h2 : ∀ x, veblen a x < c ↔ x < d := by
    intro x
    constructor
    · intro h
      exact (veblen_right_strictMono a).lt_iff_lt.1 (h.trans_le h1)
    · intro h
      by_contra h3
      have h4 : d ≤ x := csInf_le' (show c ≤ veblen a x from not_lt.1 h3)
      exact absurd h4 (not_le.2 h)
  have h3 : ∀ x, veblen a x = c → x = d := by
    intro x h
    refine le_antisymm ?_ ?_
    · exact (veblen_right_strictMono a).le_iff_le.1 (h ▸ h1)
    · exact not_lt.1 fun h4 => absurd h ((h2 x).2 h4).ne
  intro x x' h
  refine ⟨by rw [h2, h2, h.1], ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [h.2.1 (h3 x e), ← h3 x e, e]
  · rw [h.2.2 (h3 x' e), ← h3 x' e, e]

theorem veblen_lt_atom {a x w : Ordinal.{0}} (ha : a < m) (hw : Atom m w) :
    (veblen a x < w ↔ x < w) ∧ (veblen a x = w ↔ x = w) := by
  have h := hw.2 a ha
  constructor
  · conv_lhs => rw [← h]
    exact (veblen_right_strictMono a).lt_iff_lt
  · conv_lhs => rw [← h]
    exact (veblen_right_strictMono a).injective.eq_iff

/-- **Critical points.** The comparison of two terms depends only on the position of the variables
to each other and to a finite set, whose size is bounded by the lengths of the terms. -/
theorem critical_aux (hm : 0 < m) : ∀ (N : ℕ) (t t' : Tm ι), t.Low m → t'.Low m →
    t.size + t'.size ≤ N → Dec ι m N (fun w => t.val w) (fun w => t'.val w) := by
  intro N
  induction N with
  | zero =>
    intro t t' _ _ hs
    have h1 : t = nil := by cases t <;> simp [size] at hs ⊢
    have h2 : t' = nil := by cases t' <;> simp [size] at hs ⊢
    subst h1; subst h2
    exact dec_const fun _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩
  | succ N ih =>
    -- a term whose value is positive, against the empty sum
    have pos : ∀ t : Tm ι, t.Low m → t.size ≤ N + 1 →
        Dec ι m (N + 1) (fun _ => 0) (fun w => t.val w) := by
      intro t ht hs
      cases t with
      | nil => exact dec_const fun _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩
      | const c T =>
        rcases eq_or_ne c 0 with rfl | hc
        · refine (ih nil T trivial ht (by simp only [size] at hs ⊢; omega)).of fun w w' _ _ h => ?_
          simpa only [val, zero_add] using h
        · refine dec_const fun w w' _ _ => agree_lt ?_ ?_ <;>
            exact (pos_iff_ne_zero.2 hc).trans_le (le_add_of_nonneg_right zero_le)
      | var i T =>
        refine dec_const fun w w' a b => agree_lt ?_ ?_
        · exact (atom_principal hm (a i)).2.trans_le (le_add_of_nonneg_right zero_le)
        · exact (atom_principal hm (b i)).2.trans_le (le_add_of_nonneg_right zero_le)
      | phi a s T =>
        refine dec_const fun w w' _ _ => agree_lt ?_ ?_ <;>
          exact (veblen_principal a _).2.trans_le (le_add_of_nonneg_right zero_le)
    -- single terms
    have cv : ∀ (x : Ordinal.{0}) (i : ι), Dec ι m (N + 1) (fun _ => x) (fun w => w i) := by
      intro x i
      refine ⟨{x}, ?_, fun w w' _ _ h => (h.1 i x (by simp)).symm⟩
      rw [Finset.card_singleton]; exact Nat.one_le_pow _ _ (by norm_num)
    have vv : ∀ i j : ι, Dec ι m (N + 1) (fun w => w i) (fun w => w j) := fun i j =>
      ⟨∅, by simp, fun w w' _ _ h => h.2 i j⟩
    have cp : ∀ (x a : Ordinal.{0}) (s : Tm ι), s.Low m → s.size + 1 ≤ N →
        Dec ι m (N + 1) (fun _ => x) (fun w => veblen a (s.val w)) := by
      intro x a s hl hs
      obtain ⟨d, hd⟩ := agree_const a x
      refine (ih s (const d nil) hl trivial (by simp only [size]; omega)).of fun w w' _ _ h => ?_
      simp only [val, add_zero] at h
      exact (hd _ _ h).symm
    have vp : ∀ (i : ι) (a : Ordinal.{0}) (s : Tm ι), a < m → s.Low m → s.size + 1 ≤ N →
        Dec ι m (N + 1) (fun w => w i) (fun w => veblen a (s.val w)) := by
      intro i a s ha hl hs
      refine (ih s (var i nil) hl trivial (by simp only [size]; omega)).of fun w w' h1 h2 h => ?_
      simp only [val, add_zero] at h
      refine Agree.symm ⟨?_, ?_⟩
      · rw [(veblen_lt_atom ha (h1 i)).1, (veblen_lt_atom ha (h2 i)).1]; exact h.1
      · rw [(veblen_lt_atom ha (h1 i)).2, (veblen_lt_atom ha (h2 i)).2]; exact h.2
    have pp : ∀ (a b : Ordinal.{0}) (s s' : Tm ι), a < m → b < m → s.Low m → s'.Low m →
        s.size + s'.size + 1 ≤ N →
        Dec ι m (N + 1) (fun w => veblen a (s.val w)) (fun w => veblen b (s'.val w)) := by
      have lt : ∀ (a b : Ordinal.{0}) (s s' : Tm ι), b < m → s.Low m → s'.Low m →
          s.size + s'.size + 1 ≤ N → a < b →
          Dec ι m (N + 1) (fun w => veblen a (s.val w)) (fun w => veblen b (s'.val w)) := by
        intro a b s s' hb hl hl' hs h
        refine (ih s (phi b s' nil) hl ⟨hb, hl', trivial⟩
          (by simp only [size]; omega)).of fun w w' _ _ h1 => ?_
        simp only [val, add_zero] at h1
        have e : ∀ x y : Ordinal.{0}, (veblen a x < veblen b y ↔ x < veblen b y) ∧
            (veblen a x = veblen b y ↔ x = veblen b y) := by
          intro x y
          rw [veblen_lt_veblen_iff, veblen_eq_veblen_iff]
          simp [h, h.ne, h.not_gt]
        exact ⟨by rw [(e _ _).1, (e _ _).1]; exact h1.1, by rw [(e _ _).2, (e _ _).2]; exact h1.2⟩
      intro a b s s' ha hb hl hl' hs
      rcases lt_trichotomy a b with h | rfl | h
      · exact lt a b s s' hb hl hl' hs h
      · refine (ih s s' hl hl' (by omega)).of fun w w' _ _ h => ?_
        exact ⟨by rw [veblen_lt_veblen_iff_right, veblen_lt_veblen_iff_right]; exact h.1,
          by rw [(veblen_right_strictMono a).injective.eq_iff,
            (veblen_right_strictMono a).injective.eq_iff]; exact h.2⟩
      · exact (lt b a s' s ha hl' hl (by omega) h).symm
    -- two terms that begin with an indecomposable value; `Q` is that value as a term
    have two : ∀ (p q : (ι → Ordinal.{0}) → Ordinal.{0}) (Q Q' T T' : Tm ι),
        (∀ T : Tm ι, T.Low m → (Q.app T).Low m) → (∀ T : Tm ι, T.Low m → (Q'.app T).Low m) →
        (∀ T : Tm ι, (Q.app T).size = Q.size + T.size) →
        (∀ T : Tm ι, (Q'.app T).size = Q'.size + T.size) →
        1 ≤ Q.size → 1 ≤ Q'.size →
        (∀ w, Q.val w = p w) → (∀ w, Q'.val w = q w) →
        (∀ w : ι → Ordinal.{0}, (∀ i, Atom m (w i)) →
          (IsPrincipal (· + ·) (p w) ∧ 0 < p w) ∧ (IsPrincipal (· + ·) (q w) ∧ 0 < q w)) →
        Dec ι m (N + 1) p q → T.Low m → T'.Low m →
        Q.size + T.size + (Q'.size + T'.size) ≤ N + 1 →
        Dec ι m (N + 1) (fun w => p w + T.val w) (fun w => q w + T'.val w) := by
      intro p q Q Q' T T' l l' z z' o o' v v' P base hT hT' hs
      by_cases h0 : T.size + T'.size = 0
      · have h1 : T = nil := by cases T <;> simp [size] at h0 ⊢
        have h2 : T' = nil := by cases T' <;> simp [size] at h0 ⊢
        subst h1; subst h2
        simpa only [val, add_zero] using base
      · have lQ : Q.Low m := by
          have := l nil trivial
          have e : Q.app nil = Q := by
            clear * -; induction Q <;> simp_all [app]
          rwa [e] at this
        have lQ' : Q'.Low m := by
          have := l' nil trivial
          have e : Q'.app nil = Q' := by
            clear * -; induction Q' <;> simp_all [app]
          rwa [e] at this
        have a1 := ih Q Q' lQ lQ' (by omega)
        have a2 := ih T' Q hT' lQ (by omega)
        have a3 := ih (Q.app T) T' (l T hT) hT' (by rw [z]; omega)
        have a4 := ih T Q' hT lQ' (by omega)
        have a5 := ih T (Q'.app T') hT (l' T' hT') (by rw [z']; omega)
        have a6 := ih T T' hT hT' (by omega)
        simp only [val_app, v, v'] at a1 a2 a3 a4 a5
        exact dec_two P a1 a2 a3 a4 a5 a6
    -- a constant against a term that begins with an indecomposable value
    have left : ∀ (x : Ordinal.{0}) (q : (ι → Ordinal.{0}) → Ordinal.{0}) (Q' T T' : Tm ι),
        Q'.Low m → (Q'.app T').Low m → (Q'.app T').size = Q'.size + T'.size → 1 ≤ Q'.size →
        (∀ w, Q'.val w = q w) →
        (∀ w : ι → Ordinal.{0}, (∀ i, Atom m (w i)) → (IsPrincipal (· + ·) (q w) ∧ 0 < q w)) →
        Dec ι m (N + 1) (fun _ => x) q → T.Low m → T'.Low m →
        1 + T.size + (Q'.size + T'.size) ≤ N + 1 →
        Dec ι m (N + 1) (fun w => x + T.val w) (fun w => q w + T'.val w) := by
      intro x q Q' T T' lQ' l' z' o' v' P base hT hT' hs
      by_cases h0 : T.size + T'.size = 0
      · have h1 : T = nil := by cases T <;> simp [size] at h0 ⊢
        have h2 : T' = nil := by cases T' <;> simp [size] at h0 ⊢
        subst h1; subst h2
        simpa only [val, add_zero] using base
      · rcases eq_or_ne x 0 with rfl | hx
        · refine (ih T (Q'.app T') hT l' (by rw [z']; omega)).of fun w w' _ _ h => ?_
          simpa only [val_app, v', zero_add] using h
        · have a1 := ih (const (ω ^ log ω x) nil) Q' trivial lQ' (by simp only [size]; omega)
          have a2 := ih T' (const (ω ^ log ω x) nil) hT' trivial (by simp only [size]; omega)
          have a3 := ih (const x T) T' hT hT' (by simp only [size]; omega)
          have a4 := ih T Q' hT lQ' (by omega)
          have a5 := ih T (Q'.app T') hT l' (by rw [z']; omega)
          have a6 := ih (const (x - ω ^ log ω x) T) T' hT hT' (by simp only [size]; omega)
          simp only [val_app, v', val, add_zero] at a1 a2 a3 a4 a5 a6
          exact dec_left hx P a1 a2 a3 a4 a5 a6
    -- a constant against a constant
    have cc : ∀ (x x' : Ordinal.{0}) (T T' : Tm ι), T.Low m → T'.Low m →
        1 + T.size + (1 + T'.size) ≤ N + 1 → x ≤ x' →
        Dec ι m (N + 1) (fun w => x + T.val w) (fun w => x' + T'.val w) := by
      intro x x' T T' hT hT' hs hx
      refine (ih T (const (x' - x) T') hT hT' (by simp only [size]; omega)).of fun w w' _ _ h => ?_
      have e : ∀ y : Ordinal.{0}, x' + y = x + (x' - x + y) := fun y => by
        rw [← add_assoc, Ordinal.add_sub_cancel_of_le hx]
      simp only [val] at h
      rw [e, e]
      exact ⟨by rw [add_lt_add_iff_left, add_lt_add_iff_left]; exact h.1,
        by rw [add_right_inj, add_right_inj]; exact h.2⟩
    intro t t' ht ht' hs
    cases t with
    | nil => exact pos t' ht' (by simp only [size] at hs; omega)
    | const x T =>
      cases t' with
      | nil => exact (pos _ ht (by simp only [size] at hs ⊢; omega)).symm
      | const x' T' =>
        simp only [size] at hs
        rcases le_total x x' with h | h
        · exact cc x x' T T' ht ht' (by omega) h
        · exact (cc x' x T' T ht' ht (by omega) h).symm
      | var j T' =>
        simp only [size] at hs
        exact left x (fun w => w j) (var j nil) T T' trivial ht' (by simp [app, size])
          (by simp [size]) (fun w => by simp [val]) (fun w a => atom_principal hm (a j))
          (cv x j) ht ht' (by simp only [size]; omega)
      | phi b s' T' =>
        simp only [size] at hs
        by_cases hb : s'.size + 1 ≤ N
        · exact left x (fun w => veblen b (s'.val w)) (phi b s' nil) T T' ⟨ht'.1, ht'.2.1, trivial⟩
            ht' (by simp [app, size]) (by simp [size]) (fun w => by simp [val])
            (fun w _ => veblen_principal _ _) (cp x b s' ht'.2.1 hb) ht ht'.2.2
            (by simp only [size]; omega)
        · omega
    | var i T =>
      cases t' with
      | nil => exact (pos _ ht (by simp only [size] at hs ⊢; omega)).symm
      | const x' T' =>
        simp only [size] at hs
        exact (left x' (fun w => w i) (var i nil) T' T trivial ht (by simp [app, size])
          (by simp [size]) (fun w => by simp [val]) (fun w a => atom_principal hm (a i))
          (cv x' i) ht' ht (by simp only [size]; omega)).symm
      | var j T' =>
        simp only [size] at hs
        exact two (fun w => w i) (fun w => w j) (var i nil) (var j nil) T T' (fun _ h => h)
          (fun _ h => h) (fun _ => by simp [app, size]) (fun _ => by simp [app, size])
          (by simp [size]) (by simp [size]) (fun w => by simp [val]) (fun w => by simp [val])
          (fun w a => ⟨atom_principal hm (a i), atom_principal hm (a j)⟩) (vv i j) ht ht'
          (by simp only [size]; omega)
      | phi b s' T' =>
        simp only [size] at hs
        exact two (fun w => w i) (fun w => veblen b (s'.val w)) (var i nil) (phi b s' nil) T T'
          (fun _ h => h) (fun _ h => ⟨ht'.1, ht'.2.1, h⟩) (fun _ => by simp [app, size])
          (fun _ => by simp [app, size]) (by simp [size]) (by simp [size])
          (fun w => by simp [val]) (fun w => by simp [val])
          (fun w a => ⟨atom_principal hm (a i), veblen_principal _ _⟩)
          (vp i b s' ht'.1 ht'.2.1 (by omega)) ht ht'.2.2 (by simp only [size]; omega)
    | phi a s T =>
      cases t' with
      | nil => exact (pos _ ht (by simp only [size] at hs ⊢; omega)).symm
      | const x' T' =>
        simp only [size] at hs
        exact (left x' (fun w => veblen a (s.val w)) (phi a s nil) T' T ⟨ht.1, ht.2.1, trivial⟩
          ht (by simp [app, size]) (by simp [size]) (fun w => by simp [val])
          (fun w _ => veblen_principal _ _) (cp x' a s ht.2.1 (by omega)) ht' ht.2.2
          (by simp only [size]; omega)).symm
      | var j T' =>
        simp only [size] at hs
        exact two (fun w => veblen a (s.val w)) (fun w => w j) (phi a s nil) (var j nil) T T'
          (fun _ h => ⟨ht.1, ht.2.1, h⟩) (fun _ h => h) (fun _ => by simp [app, size])
          (fun _ => by simp [app, size]) (by simp [size]) (by simp [size])
          (fun w => by simp [val]) (fun w => by simp [val])
          (fun w b => ⟨veblen_principal _ _, atom_principal hm (b j)⟩)
          (vp j a s ht.1 ht.2.1 (by omega)).symm ht.2.2 ht' (by simp only [size]; omega)
      | phi b s' T' =>
        simp only [size] at hs
        exact two (fun w => veblen a (s.val w)) (fun w => veblen b (s'.val w)) (phi a s nil)
          (phi b s' nil) T T' (fun _ h => ⟨ht.1, ht.2.1, h⟩) (fun _ h => ⟨ht'.1, ht'.2.1, h⟩)
          (fun _ => by simp [app, size]) (fun _ => by simp [app, size]) (by simp [size])
          (by simp [size]) (fun w => by simp [val]) (fun w => by simp [val])
          (fun w _ => ⟨veblen_principal _ _, veblen_principal _ _⟩)
          (pp a b s s' ht.1 ht'.1 ht.2.1 ht'.2.1 (by omega)) ht.2.2 ht'.2.2
          (by simp only [size]; omega)

/-- **Critical points.** For two terms with functions `veblen a`, `a < m`, there is a set `C` of at
most `7 ^ (size t + size t')` ordinals with this property: if two choices of common fixed points
for the variables lie in the same way to each other and to `C`, then the values of `t` and `t'`
compare in the same way. The bound does not depend on the constants. -/
theorem critical (hm : 0 < m) (t t' : Tm ι) (ht : t.Low m) (ht' : t'.Low m) :
    ∃ C : Finset Ordinal.{0}, C.card ≤ 7 ^ (t.size + t'.size) ∧ ∀ w w' : ι → Ordinal.{0},
      (∀ i, Atom m (w i)) → (∀ i, Atom m (w' i)) → Same C w w' →
        Agree (t.val w) (t'.val w) (t.val w') (t'.val w') :=
  critical_aux hm _ t t' ht ht' le_rfl

end

end LogicUnity.CrossRepo.RoadFoothillsCritical

#print axioms LogicUnity.CrossRepo.RoadFoothillsCritical.critical
