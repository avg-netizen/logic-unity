import LogicUnity.CrossRepo.RoadFoothillBaseGap

/-!
# The rule M on named points

A foothill (region T, lane E, 26 December 2026); order 1 only, nothing on the systems E and I, nothing on orders 2 and 3.

The points of block `a`, in this order:
* `v a 0`, the *power* of the block, and the *values* `v a x` for the labels `x < a`;
* a mark `w a`;
* the *free points* `z a x d` for `x ≤ a` and `d` in the order `G` of `RoadFoothillBaseGap`. The points `z a x ⊥` with `x > 0`
  are the *codes* of the label `x`; they are free, too;
* a mark `n a`.

`PP`: `p (c, v a 0) = v a (lab c)` for all free points and marks `n` in lower blocks, `p (v a 0, w a) = w a` and
`p (w a, n a) = n a`; so powers and marks can be recognized. And a value is
seen together with each lower code of its label, and nothing at a code tells whether its label is new.

`Q R` is `≤₁` over this base. Values and marks reach nothing (`Q_v`, `Q_w`, `Q_n`); a code reaches the end of its block and no
more (`Q_c`); the other free points reach only points of their own gap, as in the order alone (`Q_z`).
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Lower

open Jump (ResP Cp)
open Region (refl le trans lost region bot_iff)
open Label (On copy_on)
open RoadFoothillsMinimal (Laws laws_of)

inductive Pt (G : Type 1) : Type 1
  | v (a x : Ordinal.{0})
  | w (a : Ordinal.{0})
  | z (a x : Ordinal.{0}) (d : G)
  | n (a : Ordinal.{0})

variable {G : Type 1}

open Pt

/-- The block of a point. -/
@[simp] def blk : Pt G → Ordinal.{0} | v a _ => a | w a => a | z a _ _ => a | n a => a
@[simp] def kd : Pt G → ℕ | v _ _ => 0 | w _ => 1 | z _ _ _ => 2 | n _ => 3
@[simp] def nx : Pt G → Ordinal.{0} | v _ x => x | w _ => 0 | z _ x _ => x | n _ => 0
@[simp] def ok : Pt G → Prop | v a x => x = 0 ∨ x < a | w _ => True | z a x _ => x ≤ a | n _ => True

variable [LinearOrder G] [OrderBot G]

@[simp] def dx : Pt G → G | v _ _ => ⊥ | w _ => ⊥ | z _ _ d => d | n _ => ⊥

def key (p : Pt G) : Ordinal.{0} ×ₗ (ℕ ×ₗ (Ordinal.{0} ×ₗ G)) := toLex (blk p, toLex (kd p, toLex (nx p, dx p)))

theorem key_inj : Function.Injective (key : Pt G → _) := by
  intro p q h
  simp only [key, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases p <;> cases q <;> simp_all

noncomputable instance : LinearOrder (Pt G) := LinearOrder.lift' key key_inj

instance [WellFoundedLT G] : WellFoundedLT (Pt G) := ⟨InvImage.wf key wellFounded_lt⟩

theorem lt_def {p q : Pt G} : p < q ↔ blk p < blk q ∨ blk p = blk q ∧ (kd p < kd q ∨ kd p = kd q ∧
    (nx p < nx q ∨ nx p = nx q ∧ dx p < dx q)) := by
  show key p < key q ↔ _
  simp only [key, Prod.Lex.toLex_lt_toLex]

theorem le_def {p q : Pt G} : p ≤ q ↔ blk p < blk q ∨ blk p = blk q ∧ (kd p < kd q ∨ kd p = kd q ∧
    (nx p < nx q ∨ nx p = nx q ∧ dx p ≤ dx q)) := by
  show key p ≤ key q ↔ _
  simp only [key, Prod.Lex.toLex_le_toLex]

theorem lt_of_blk {p q : Pt G} (h : blk p < blk q) : p < q := lt_def.2 (.inl h)

theorem blk_le {p q : Pt G} (h : p ≤ q) : blk p ≤ blk q := by
  rcases le_def.1 h with h | h
  exacts [h.le, h.1.le]

theorem le_n {p : Pt G} {a : Ordinal.{0}} : p ≤ n a ↔ blk p ≤ a := by
  refine ⟨blk_le, fun h => le_def.2 ?_⟩
  rcases h.lt_or_eq with h | h
  · exact .inl h
  · refine .inr ⟨h, ?_⟩
    cases p <;> simp

theorem v_le {p : Pt G} {a : Ordinal.{0}} : v a 0 ≤ p ↔ a ≤ blk p := by
  refine ⟨blk_le, fun h => le_def.2 ?_⟩
  rcases h.lt_or_eq with h | h
  · exact .inl h
  · refine .inr ⟨h, ?_⟩
    cases p with
    | v a x => rcases eq_or_ne x 0 with rfl | hx <;> simp [pos_iff_ne_zero, *]
    | _ => simp

theorem lt_v {p : Pt G} {a : Ordinal.{0}} : p < v a 0 ↔ blk p < a := by
  rw [← not_le, v_le, not_le]

/-- The label of a point. -/
noncomputable def lab : Pt G → Ordinal.{0}
  | z _ x d => by classical exact if d = ⊥ then x else 0
  | _ => 0

@[simp] theorem lab_v (a x : Ordinal.{0}) : lab (v a x : Pt G) = 0 := rfl
@[simp] theorem lab_w (a : Ordinal.{0}) : lab (w a : Pt G) = 0 := rfl
@[simp] theorem lab_n (a : Ordinal.{0}) : lab (n a : Pt G) = 0 := rfl
@[simp] theorem lab_z (a x : Ordinal.{0}) : lab (z a x ⊥ : Pt G) = x := by simp [lab]
theorem lab_z' (a x : Ordinal.{0}) {d : G} (h : d ≠ ⊥) : lab (z a x d : Pt G) = 0 := by simp [lab, h]

theorem lab_le {p : Pt G} (h : ok p) : lab p ≤ blk p := by
  cases p with
  | z a x d => by_cases hd : d = ⊥ <;> simp_all [lab]
  | _ => simp

/-- The relation of the base. -/
def PP (X Y W : Pt G) : Prop := (∃ a, (2 ≤ kd X ∧ blk X < a) ∧ Y = v a 0 ∧ W = v a (lab X)) ∨ (∃ a, X = v a 0 ∧ Y = w a ∧ W = w a) ∨
  ∃ a, X = w a ∧ Y = n a ∧ W = n a

theorem PP.lt {X Y W : Pt G} (h : PP X Y W) : X < Y := by
  rcases h with ⟨a, h, rfl, -⟩ | ⟨a, rfl, rfl, -⟩ | ⟨a, rfl, rfl, -⟩
  · exact lt_v.2 h.2
  · simp [lt_def]
  · simp [lt_def]

/-- The named points. -/
abbrev Mm (G : Type 1) := {p : Pt G // ok p}
def PM (X Y W : Mm G) : Prop := PP X.1 Y.1 W.1

variable {R : Mm G → Mm G → Prop} {S : G → G → Prop}

/-- `≤₁` as a relation between names. -/
def Q (R : Mm G → Mm G → Prop) (p q : Pt G) : Prop := ∃ hp hq, R ⟨p, hp⟩ ⟨q, hq⟩

theorem Q_refl (h : ResP PM R) {p : Pt G} (hp : ok p) : Q R p p := ⟨hp, hp, refl h _⟩
theorem Q_le (h : ResP PM R) {p q : Pt G} (k : Q R p q) : p ≤ q := by obtain ⟨_, _, k⟩ := k; exact le h k
theorem Q_trans (h : ResP PM R) {p q r : Pt G} (k : Q R p q) (l : Q R q r) : Q R p r := by
  obtain ⟨a, _, k⟩ := k; obtain ⟨_, b, l⟩ := l; exact ⟨a, b, trans h k l⟩
theorem Q_mid (h : ResP PM R) {p q r : Pt G} (k : Q R p r) (hq : ok q) (l1 : p ≤ q) (l2 : q ≤ r) : Q R p q := by
  obtain ⟨a, _, k⟩ := k; exact ⟨a, hq, h.mid k l1 l2⟩

theorem copy (h : ResP PM R) {α β : Pt G} (k : Q R α β) {E : Set (Pt G)} (hE : E.Finite) (hk : ∀ x ∈ E, ok x)
    (hb : ∀ x ∈ E, x < β) : ∃ f : Pt G → Pt G, (∀ x ∈ E, ok (f x)) ∧ (∀ x ∈ E, ∀ y ∈ E, x < y ↔ f x < f y) ∧
      (∀ x ∈ E, ∀ y ∈ E, ∀ z ∈ E, PP x y z ↔ PP (f x) (f y) (f z)) ∧ (∀ x ∈ E, ∀ y ∈ E, Q R x y ↔ Q R (f x) (f y)) ∧
      (∀ x ∈ E, f x < α) ∧ ∀ x ∈ E, x < α → f x = x := by
  classical
  obtain ⟨hα, hβ, k⟩ := k
  obtain ⟨g, g1, g2, g3⟩ := copy_on h k (G := Subtype.val ⁻¹' E) (hE.preimage Subtype.val_injective.injOn) fun x hx => hb x.1 hx
  let f : Pt G → Pt G := fun x => if hx : ok x then (g ⟨x, hx⟩).1 else x
  have e : ∀ x (hx : ok x), f x = (g ⟨x, hx⟩).1 := fun x hx => dif_pos hx
  refine ⟨f, fun x hx => ?_, fun x hx y hy => ?_, fun x hx y hy z hz => ?_, fun x hx y hy => ?_, fun x hx => ?_, fun x hx l => ?_⟩
  · rw [e x (hk x hx)]; exact (g _).2
  · rw [e x (hk x hx), e y (hk y hy)]; exact g1.1 ⟨x, hk x hx⟩ hx ⟨y, hk y hy⟩ hy
  · rw [e x (hk x hx), e y (hk y hy), e z (hk z hz)]; exact g1.2.1 ⟨x, hk x hx⟩ hx ⟨y, hk y hy⟩ hy ⟨z, hk z hz⟩ hz
  · rw [e x (hk x hx), e y (hk y hy)]
    refine (Iff.intro (fun ⟨_, _, q⟩ => q) fun q => ⟨_, _, q⟩).trans ((g1.2.2 ⟨x, hk x hx⟩ hx ⟨y, hk y hy⟩ hy).trans ?_)
    exact ⟨fun q => ⟨_, _, q⟩, fun ⟨_, _, q⟩ => q⟩
  · rw [e x (hk x hx)]; exact g2 ⟨x, hk x hx⟩ hx
  · rw [e x (hk x hx), g3 ⟨x, hk x hx⟩ hx l]

theorem Q_v (h : ResP PM R) {a x : Ordinal.{0}} (hx : x ≠ 0) {y : Pt G} (k : Q R (v a x) y) : y = v a x := by
  obtain ⟨h1, h2, k⟩ := k
  have xa : x < a := h1.resolve_left hx
  refine congrArg Subtype.val (tied h (X := ⟨z x x ⊥, le_rfl⟩) (Y := ⟨v a 0, .inl rfl⟩) (show (z x x ⊥ : Pt G) < v a x from lt_of_blk xa) ?_
    (.inl ⟨a, ⟨le_rfl, xa⟩, rfl, by simp⟩) (fun c' q => ?_) k)
  · exact lt_def.2 (by simp [pos_iff_ne_zero, hx])
  · rcases q with ⟨b, -, e, e'⟩ | ⟨b, e, -⟩ | ⟨b, e, -⟩
    · simp only [Pt.v.injEq, and_true] at e; subst e
      exact Subtype.ext (e'.trans (by simp))
    · cases e
    · cases e

theorem PP_w {a : Ordinal.{0}} {c : Pt G} (q : PP (v a 0) c c) : c = w a := by
  rcases q with ⟨b, l, -⟩ | ⟨b, e, e', -⟩ | ⟨b, e, -⟩
  · simp at l
  · simp only [Pt.v.injEq, and_true] at e; subst e; exact e'
  · cases e

theorem PP_n {a : Ordinal.{0}} {c : Pt G} (q : PP (w a) c c) : c = n a := by
  rcases q with ⟨b, l, -⟩ | ⟨b, e, -⟩ | ⟨b, e, e', -⟩
  · simp at l
  · cases e
  · simp only [Pt.w.injEq] at e; subst e; exact e'

theorem Q_w (h : ResP PM R) {a : Ordinal.{0}} {y : Pt G} (k : Q R (w a) y) : y = w a := by
  obtain ⟨h1, h2, k⟩ := k
  exact congrArg Subtype.val (tied' h (X := ⟨v a 0, .inl rfl⟩) (lt_def.2 (by simp)) (.inr (.inl ⟨a, rfl, rfl, rfl⟩))
    (fun c' q => Subtype.ext (PP_w q)) k)

theorem Q_n (h : ResP PM R) {a : Ordinal.{0}} {y : Pt G} (k : Q R (n a) y) : y = n a := by
  obtain ⟨h1, h2, k⟩ := k
  exact congrArg Subtype.val (tied' h (X := ⟨w a, trivial⟩) (lt_def.2 (by simp)) (.inr (.inr ⟨a, rfl, rfl, rfl⟩))
    (fun c' q => Subtype.ext (PP_n q)) k)

theorem z0_le {a : Ordinal.{0}} {m : Pt G} (hm : w a < m) : z a 0 ⊥ ≤ m := by
  rw [lt_def] at hm; rw [le_def]
  rcases hm with hm | ⟨e, hm⟩
  · exact .inl hm
  · refine .inr ⟨e, ?_⟩
    cases m with
    | z b x d => rcases eq_or_ne x 0 with rfl | hx <;> simp [pos_iff_ne_zero, *]
    | _ => simp at hm ⊢

theorem Q_z0 (h : ResP PM R) {a : Ordinal.{0}} {y : Pt G} (k : Q R (z a 0 ⊥) y) : y = z a 0 ⊥ := by
  obtain ⟨h1, h2, k⟩ := k
  refine congrArg Subtype.val (succ_iso h (c' := ⟨w a, trivial⟩) (lt_def.2 (by simp)) (fun m hm => ?_) k)
  exact z0_le hm

theorem in_gap {a x : Ordinal.{0}} {e : G} {m : Pt G} (l1 : z a x ⊥ ≤ m) (l2 : m ≤ z a x e) : ∃ d, m = z a x d := by
  have eb : blk m = a := le_antisymm (blk_le l2) (blk_le l1)
  rw [le_def] at l1 l2
  cases m with
  | z b y d =>
    simp only [blk] at eb; subst eb
    simp at l1 l2
    have h1 : x ≤ y := l1.elim le_of_lt le_of_eq
    have h2 : y ≤ x := l2.elim le_of_lt fun h => h.1.le
    exact ⟨d, by rw [le_antisymm h1 h2]⟩
  | _ => simp only [blk] at eb; subst eb; simp at l1 l2

/-- Inside a gap `≤₁` is that of the order alone. -/
theorem gap_iff [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) {a x : Ordinal.{0}} (hx : x ≤ a) {d d' : G} (hd : d ≠ ⊥) :
    S d d' ↔ Q R (z a x d) (z a x d') := by
  have H := region h hS.res (fun d => (⟨z a x d, hx⟩ : Mm G)) (fun d d' l => lt_def.2 (by simpa using l)) ?_ ?_
    (fun _ _ _ q => q.lt) ?_ ?_ d' d (bot_lt_iff_ne_bot.2 hd)
  · exact H.trans ⟨fun q => ⟨_, _, q⟩, fun ⟨_, _, q⟩ => q⟩
  · rintro e ⟨m, hm⟩ l1 l2
    obtain ⟨d, rfl⟩ := in_gap (show z a x ⊥ ≤ m from l1) (show m ≤ z a x e from l2)
    exact ⟨d, rfl⟩
  · intro _ _ _
    refine ⟨False.elim, ?_⟩
    rintro (⟨_, -, e, -⟩ | ⟨_, e, -⟩ | ⟨_, e, -⟩) <;> cases e
  · rintro A B C (⟨_, -, e, e'⟩ | ⟨_, -, e, e'⟩ | ⟨_, -, e, e'⟩) (⟨y, hy⟩ | ⟨y, hy⟩) <;> subst hy <;> first | cases e | cases e'
  · intro A _ B C
    refine iff_of_false ?_ ?_ <;> rintro (⟨_, -, e, -⟩ | ⟨_, -, e, -⟩ | ⟨_, -, e, -⟩) <;> cases e

theorem Q_z [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) {a x : Ordinal.{0}} (hx : x ≤ a) {d : G} (hd : d ≠ ⊥) {y : Pt G} :
    Q R (z a x d) y ↔ ∃ d', y = z a x d' ∧ S d d' := by
  refine ⟨fun k => ?_, ?_⟩
  · obtain ⟨e, de, he⟩ := hS.fin d hd
    have ye : y < z a x e := by
      by_contra q
      exact he ((gap_iff h hS hx hd).2 (Q_mid h k hx (lt_def.2 (by simpa using de)).le (not_lt.1 q)))
    obtain ⟨d', rfl⟩ := in_gap ((le_def.2 (by simp)).trans (Q_le h k)) ye.le
    exact ⟨d', rfl, (gap_iff h hS hx hd).2 k⟩
  · rintro ⟨d', rfl, k⟩; exact (gap_iff h hS hx hd).1 k

theorem zone {a x : Ordinal.{0}} {p : Pt G} (h1 : z a x ⊥ ≤ p) (h2 : p < n a) : ∃ y d, p = z a y d := by
  have eb : blk p = a := le_antisymm (blk_le h2.le) (blk_le h1)
  rw [le_def] at h1; rw [lt_def] at h2
  cases p <;> simp at eb <;> subst eb <;> simp at h1 h2
  exact ⟨_, _, rfl⟩

/-- A code reaches the end of its block. -/
theorem code_end [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) {a x : Ordinal.{0}} (hx : x ≤ a) (x0 : x ≠ 0) :
    Q R (z a x ⊥) (n a) := by
  classical
  let α : Mm G := ⟨z a x ⊥, hx⟩
  suffices H : ∀ y : Mm G, α ≤ y → y.1 ≤ n a → R α y from ⟨hx, trivial, H ⟨n a, trivial⟩ (show z a x ⊥ ≤ n a from le_n.2 le_rfl) le_rfl⟩
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
  intro ly yn
  refine (h _ _).2 ⟨ly, fun A _ Z hZ => ?_⟩
  obtain ⟨m, m1, m2, m3⟩ := low_ok h (refl h α) (Set.finite_range Z) ⟨z a 0 ⊥, by simp⟩
    (show z a 0 ⊥ < z a x ⊥ from lt_def.2 (by simp [pos_iff_ne_zero, x0]))
  obtain ⟨m, hm⟩ := m
  have m1 : z a 0 ⊥ ≤ m := m1
  have m2 : m < z a x ⊥ := m2
  obtain ⟨x', d₀, rfl⟩ := zone m1 (m2.trans_le (le_n.2 le_rfl))
  have hx' : x' < x := by rw [lt_def] at m2; simpa using m2
  let ι := {m : Mm G // (∃ i, Z i = m) ∧ α ≤ m}
  haveI : Finite ι := ((Set.finite_range Z).subset (s := Set.range Z) (t := {m | (∃ i, Z i = m) ∧ α ≤ m}) fun m hm => hm.1).to_subtype
  obtain ⟨f, f1, f2, f3⟩ := hS.all (ι := ι) (laws_of h Subtype.val fun _ _ l => l) d₀
  let w : A → Mm G := fun i => if hi : α ≤ Z i then ⟨z a x' (f ⟨Z i, ⟨i, rfl⟩, hi⟩), hm⟩ else Z i
  have wh : ∀ i (hi : α ≤ Z i), w i = ⟨z a x' (f ⟨Z i, ⟨i, rfl⟩, hi⟩), hm⟩ := fun i hi => dif_pos hi
  have wl : ∀ i, ¬ α ≤ Z i → w i = Z i := fun i hi => dif_neg hi
  have low : ∀ i, ¬ α ≤ Z i → (Z i).1 ≤ z a x' d₀ := fun i hi => (m3 _ ⟨i, rfl⟩ (not_le.1 hi)).1
  have wl' : ∀ i, ¬ α ≤ Z i → (w i).1 ≤ z a x' d₀ := fun i hi => by rw [wl i hi]; exact low i hi
  have up : ∀ i, α ≤ Z i → z a x' d₀ < (w i).1 := fun i hi => by rw [wh i hi]; exact lt_def.2 (by simpa using f2 _)
  have wα : ∀ i, w i < α := fun i => by
    by_cases hi : α ≤ Z i
    · rw [wh i hi]; exact lt_def.2 (.inr ⟨rfl, .inr ⟨rfl, .inl hx'⟩⟩)
    · rw [wl i hi]; exact not_le.1 hi
  have fm : ∀ i, α ≤ Z i → ∃ y d, (Z i).1 = z a y d := fun i hi => zone hi ((show (Z i).1 < y.1 from hZ i).trans_le yn)
  have noY : ∀ (X W : Pt G) b y d, ¬ PP X (z b y d) W := by rintro X W b y d (⟨_, -, e, -⟩ | ⟨_, -, e, -⟩ | ⟨_, -, e, -⟩) <;> cases e
  have noW : ∀ (X Y : Pt G) b y d, ¬ PP X Y (z b y d) := by rintro X W b y d (⟨_, -, -, e⟩ | ⟨_, -, -, e⟩ | ⟨_, -, -, e⟩) <;> cases e
  refine ⟨w, ⟨fun i j => ?_, fun i j k => ?_, fun i j => ?_⟩, wα, fun i hi => wl i (not_le.2 hi)⟩
  · by_cases hi : α ≤ Z i <;> by_cases hj : α ≤ Z j
    · rw [wh i hi, wh j hj]
      refine Iff.trans ?_ (lt_def (p := z a x' _) (q := z a x' _)).symm
      simp only [blk, kd, nx, dx, lt_irrefl, false_or, true_and, f1.lt_iff_lt]
      exact Iff.rfl
    · exact iff_of_false (fun q => hj (hi.trans q.le)) fun q => (wl' j hj).not_gt ((up i hi).trans q)
    · exact iff_of_true ((not_le.1 hi).trans_le hj) (show (w i).1 < (w j).1 from lt_of_le_of_lt (wl' i hi) (up j hj))
    · rw [wl i hi, wl j hj]
  · by_cases hj : α ≤ Z j
    · obtain ⟨y1, d1, e1⟩ := fm j hj
      refine iff_of_false (fun q => ?_) fun q => ?_
      · unfold PM at q; rw [e1] at q; exact noY _ _ _ _ _ q
      · unfold PM at q; rw [wh j hj] at q; exact noY _ _ _ _ _ q
    by_cases hk : α ≤ Z k
    · obtain ⟨y1, d1, e1⟩ := fm k hk
      refine iff_of_false (fun q => ?_) fun q => ?_
      · unfold PM at q; rw [e1] at q; exact noW _ _ _ _ _ q
      · unfold PM at q; rw [wh k hk] at q; exact noW _ _ _ _ _ q
    by_cases hi : α ≤ Z i
    · refine iff_of_false (fun q => hj (hi.trans q.lt.le)) fun q => ?_
      exact (wl' j hj).not_gt ((up i hi).trans q.lt)
    · rw [wl i hi, wl j hj, wl k hk]
  · by_cases hi : α ≤ Z i <;> by_cases hj : α ≤ Z j
    · have nb : f ⟨Z i, ⟨i, rfl⟩, hi⟩ ≠ ⊥ := (bot_le.trans_lt (f2 _)).ne'
      rw [wh i hi, wh j hj]
      refine (f3 ⟨Z i, ⟨i, rfl⟩, hi⟩ ⟨Z j, ⟨j, rfl⟩, hj⟩).trans ((gap_iff h hS hm nb).trans ?_)
      exact ⟨fun ⟨_, _, q⟩ => q, fun q => ⟨_, _, q⟩⟩
    · exact iff_of_false (fun q => hj (hi.trans (le h q))) fun q => (wl' j hj).not_gt ((up i hi).trans_le (le h q))
    · have hi' := not_le.1 hi
      refine Iff.trans ⟨fun q => h.mid q hi'.le hj, fun q => trans h q (ih _ (hZ j) hj ((show (Z j).1 < y.1 from hZ j).le.trans yn))⟩ ?_
      rw [wl i hi]
      exact (m3 _ ⟨i, rfl⟩ hi').2 α (w j) le_rfl le_rfl (up j hj) (wα j).le
    · rw [wl i hi, wl j hj]

theorem Q_c [WellFoundedLT G] (h : ResP PM R) (hS : Gap S) {a x : Ordinal.{0}} (hx : x ≤ a) (x0 : x ≠ 0) {y : Pt G} (hy : ok y) :
    Q R (z a x ⊥) y ↔ z a x ⊥ ≤ y ∧ blk y ≤ a := by
  refine ⟨fun k => ⟨Q_le h k, ?_⟩, fun k => Q_mid h (code_end h hS hx x0) hy k.1 (le_n.2 k.2)⟩
  by_contra q
  have l : n a < y := lt_of_blk (not_le.1 q)
  have l2 : (w a : Pt G) < z a x ⊥ := lt_def.2 (by simp)
  have l3 : z a x ⊥ ≤ (n a : Pt G) := le_n.2 le_rfl
  obtain ⟨f, -, -, f3, -, f5, f6⟩ := copy h k (E := {w a, n a}) (by simp) (by simp)
    (by rintro x (rfl | rfl); exacts [l2.trans_le (l3.trans l.le), l])
  have := (f3 (w a) (by simp) (n a) (by simp) (n a) (by simp)).1 (.inr (.inr ⟨a, rfl, rfl, rfl⟩))
  rw [f6 _ (by simp) l2] at this
  have e := f5 (n a) (by simp)
  rw [PP_n this] at e
  exact absurd e (not_lt.2 l3)

end LogicUnity.CrossRepo.RoadFoothillBase.Lower
