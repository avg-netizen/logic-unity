import LogicUnity.CrossRepo.RoadFoothillBase

/-!
# Resemblance of order 1 over one relation that crosses the cut: a collapse

A foothill (region L, lane E, 26 December 2026); nothing on the systems E and I, nothing on orders 2 and 3.

The base is a linear order with one relation `P x y z`, read `z = p (x, y)`. It is defined for all `y` of an unbounded set
and all `x < y`; `y ≤ z`; and `z` grows with `x` for fixed `y`. `ResP P R`: `R` is the relation `≤₁` over this base.

`Tm` are the terms of the ordinals below the next epsilon number after `Ω`, with parameters from `M`: `par x`, `om` for `Ω`,
and `cons a l` for `ω^a + l`. `collapse`: if `α ≤₁ β` for all `β`, there is a map `ϑ` from these terms with parameters
below `α` to the points below `α`, such that the parameters of `b` lie below `ϑ b`, and `a < b` gives `ϑ a < ϑ b` if the
parameters of `a` lie below `ϑ b`. This is a Bachmann–Howard collapse. (What follows for the size of `α` is not in Lean.)
-/

namespace LogicUnity.CrossRepo.RoadFoothillBase.Jump

variable {M : Type*} [LinearOrder M]

/-- Same order, same relation `P`, same relation `R`. -/
def Cp (P : M → M → M → Prop) (R : M → M → Prop) {A : Type} (z w : A → M) : Prop :=
  (∀ a b, z a < z b ↔ w a < w b) ∧ (∀ a b d, P (z a) (z b) (z d) ↔ P (w a) (w b) (w d)) ∧ ∀ a b, R (z a) (z b) ↔ R (w a) (w b)

/-- `R` is the relation `≤₁` over the order with the relation `P`. -/
def ResP (P : M → M → M → Prop) (R : M → M → Prop) : Prop := ∀ α β, R α β ↔ α ≤ β ∧ ∀ (A : Type) [Finite A] (z : A → M),
  (∀ a, z a < β) → ∃ w, Cp P R z w ∧ (∀ a, w a < α) ∧ ∀ a, z a < α → w a = z a

variable {P : M → M → M → Prop} {R : M → M → Prop}

theorem ResP.mid (h : ResP P R) {α β γ : M} (k : R α β) (h1 : α ≤ γ) (h2 : γ ≤ β) : R α γ :=
  (h α γ).2 ⟨h1, fun A _ z hz => ((h α β).1 k).2 A z fun a => (hz a).trans_le h2⟩

theorem Cp.eq {A : Type} {z w : A → M} (h : Cp P R z w) {a b : A} (e : z a = z b) : w a = w b :=
  le_antisymm (not_lt.1 fun l => ((h.1 b a).2 l).ne e.symm) (not_lt.1 fun l => ((h.1 a b).2 l).ne e)

theorem Cp.comp {A B : Type} {z w : A → M} (h : Cp P R z w) (g : B → A) : Cp P R (z ∘ g) (w ∘ g) :=
  ⟨fun _ _ => h.1 _ _, fun _ _ _ => h.2.1 _ _ _, fun _ _ => h.2.2 _ _⟩

/-! ### Terms -/

inductive Tm (M : Type*)
  | par (x : M)
  | om
  | nil
  | cons (a l : Tm M)

/-- The exponents of a sum. -/
def Mem (e : Tm M) : Tm M → Prop
  | .cons a l => e = a ∨ Mem e l
  | _ => False

/-- The order of Cantor normal forms. In `head` the exponents of the rest `l` have to be small, too; for decreasing
exponents this follows from `a < b`. -/
inductive Lt : Tm M → Tm M → Prop
  | par {x y : M} : x < y → Lt (.par x) (.par y)
  | par_om (x : M) : Lt (.par x) .om
  | par_cons (x : M) (a l : Tm M) : Lt (.par x) (.cons a l)
  | om_cons (a l : Tm M) : Lt .om (.cons a l)
  | nil_cons (a l : Tm M) : Lt .nil (.cons a l)
  | tail (a : Tm M) {l l' : Tm M} : Lt l l' → Lt (.cons a l) (.cons a l')
  | head {a b l : Tm M} (l' : Tm M) : Lt a b → (∀ e, Mem e l → Lt e b) → Lt (.cons a l) (.cons b l')

/-- Well-formed, with parameters below `κ`: `false` for terms, `true` for the rest of a sum. -/
def Good (κ : M) : Bool → Tm M → Prop
  | false, .par x => x < κ
  | false, .om => True
  | false, .nil => False
  | false, .cons a l => Good κ false a ∧ Good κ true l
  | true, .par _ => False
  | true, .om => False
  | true, .nil => True
  | true, .cons a l => Good κ false a ∧ Good κ true l

/-- The point `z` stands for the term over `κ`, in the place of `Ω`. A summand `ω^a` is a point `μ ≤₁ p (x, μ)`, where `x`
stands for `a`. With `some m` a rest of a sum is read, beyond `m`. -/
def Re (P : M → M → M → Prop) (R : M → M → Prop) (κ : M) : Option M → Tm M → M → Prop
  | none, .par x, z => z = x ∧ x < κ
  | none, .om, z => z = κ
  | none, .nil, _ => False
  | some _, .par _, _ => False
  | some _, .om, _ => False
  | some m, .nil, z => z = m
  | o, .cons a l, z => ∃ x μ y, Re P R κ none a x ∧ o.getD κ < μ ∧ x < μ ∧ P x μ y ∧ R μ y ∧ Re P R κ (some y) l z

theorem re_cons {κ : M} {o : Option M} {a l : Tm M} {z : M} : Re P R κ o (.cons a l) z ↔
    ∃ x μ y, Re P R κ none a x ∧ o.getD κ < μ ∧ x < μ ∧ P x μ y ∧ R μ y ∧ Re P R κ (some y) l z := by
  cases o <;> exact Iff.rfl

variable (up : ∀ x y z, P x y z → y ≤ z)

include up in
theorem re_ge {κ : M} : ∀ (l : Tm M) (m z : M), Re P R κ (some m) l z → m ≤ z
  | .par _, _, _, h => h.elim
  | .om, _, _, h => h.elim
  | .nil, _, _, h => (show _ = _ from h).ge
  | .cons a l, m, z, h => by
    obtain ⟨x, μ, y, -, h2, -, h4, -, h6⟩ := re_cons.1 h
    exact (h2.le.trans (up _ _ _ h4)).trans (re_ge l y z h6)

include up in
theorem re_gt {κ : M} {o : Option M} {a l : Tm M} {z : M} (h : Re P R κ o (.cons a l) z) : o.getD κ < z := by
  obtain ⟨x, μ, y, -, h2, -, h4, -, h6⟩ := re_cons.1 h
  exact h2.trans_le ((up _ _ _ h4).trans (re_ge up l y z h6))

/-! ### Smaller terms stand lower -/

variable (h : ResP P R) (mono : ∀ x x' y z z', x < x' → P x y z → P x' y z' → z < z')
  (total : ∀ x x' y z, P x y z → x' < y → ∃ z', P x' y z')

include h up mono total in
/-- Below `μ ≤₁ p (b, μ)` all sums with smaller exponents have room. -/
theorem room {κ μ b y : M} (hb : b < μ) (hy : P b μ y) (hR : R μ y) : ∀ (s : Tm M), Good κ true s →
    (∀ e, Mem e s → ∃ x < b, Re P R κ none e x) → ∀ m < μ, ∃ z < μ, Re P R κ (some m) s z
  | .par _, g, _, _, _ => g.elim
  | .om, g, _, _, _ => g.elim
  | .nil, _, _, m, hm => ⟨m, hm, rfl⟩
  | .cons a l, g, H, m, hm => by
    obtain ⟨x, xb, hx⟩ := H a (.inl rfl)
    obtain ⟨y', hy'⟩ := total _ x _ _ hy (xb.trans hb)
    have l1 : y' < y := mono _ _ _ _ _ xb hy' hy
    obtain ⟨w, w1, w2, w3⟩ := ((h μ y).1 hR).2 (Fin 4) ![m, x, μ, y'] (by
      intro i; fin_cases i
      · exact hm.trans_le (up _ _ _ hy)
      · exact (xb.trans hb).trans_le (up _ _ _ hy)
      · exact (up _ _ _ hy').trans_lt l1
      · exact l1)
    have e0 : w 0 = m := w3 0 hm
    have e1 : w 1 = x := w3 1 (xb.trans hb)
    have o1 : m < w 2 := by have := (w1.1 0 2).1 hm; rwa [e0] at this
    have o2 : x < w 2 := by have := (w1.1 1 2).1 (xb.trans hb); rwa [e1] at this
    have p1 : P x (w 2) (w 3) := by have := (w1.2.1 1 2 3).1 hy'; rwa [e1] at this
    have r1 : R (w 2) (w 3) := (w1.2.2 2 3).1 (h.mid hR (up _ _ _ hy') l1.le)
    obtain ⟨z, z1, z2⟩ := room hb hy hR l g.2 (fun e he => H e (.inr he)) (w 3) (w2 3)
    exact ⟨z, z1, re_cons.2 ⟨x, w 2, w 3, hx, o1, o2, p1, r1, z2⟩⟩

theorem good_mem {κ : M} : ∀ (l : Tm M), Good κ true l → ∀ e, Mem e l → Good κ false e
  | .par _, _, _, h => h.elim
  | .om, _, _, h => h.elim
  | .nil, _, _, h => h.elim
  | .cons a l, g, e, h => by
    rcases h with rfl | h
    · exact g.1
    · exact good_mem l g.2 e h

include h up mono total in
theorem lower {κ : M} {a b : Tm M} (l : Lt a b) : ∀ (o : Option M) (z : M), Re P R κ o b z → Good κ o.isSome a →
    ∃ z' < z, Re P R κ o a z' := by
  induction l with
  | par hxy =>
    intro o z hz g
    cases o with
    | none => exact ⟨_, hz.1 ▸ hxy, rfl, g⟩
    | some m => exact g.elim
  | par_om x =>
    intro o z hz g
    cases o with
    | none => exact ⟨x, (show z = κ from hz) ▸ g, rfl, g⟩
    | some m => exact g.elim
  | par_cons x a l =>
    intro o z hz g
    cases o with
    | none => exact ⟨x, lt_trans (show x < κ from g) (re_gt up hz), rfl, g⟩
    | some m => exact g.elim
  | om_cons a l =>
    intro o z hz g
    cases o with
    | none => exact ⟨κ, re_gt up hz, rfl⟩
    | some m => exact g.elim
  | nil_cons a l =>
    intro o z hz g
    cases o with
    | none => exact g.elim
    | some m => exact ⟨m, re_gt up hz, rfl⟩
  | tail a _ ih =>
    intro o z hz g
    obtain ⟨x, μ, y, h1, h2, h3, h4, h5, h6⟩ := re_cons.1 hz
    obtain ⟨z', k1, k2⟩ := ih (some y) z h6 (by cases o <;> exact g.2)
    exact ⟨z', k1, re_cons.2 ⟨x, μ, y, h1, h2, h3, h4, h5, k2⟩⟩
  | @head a b s l' _ _ ih ihs =>
    intro o z hz g
    obtain ⟨x, μ, y, h1, h2, h3, h4, h5, h6⟩ := re_cons.1 hz
    have g' : Good κ true (.cons a s) := by cases o <;> exact g
    obtain ⟨z', k1, k2⟩ := room up h mono total h3 h4 h5 (.cons a s) g' (by
      rintro e (rfl | he)
      · exact ih none x h1 g'.1
      · exact ihs e he none x h1 (good_mem s g'.2 e he)) (o.getD κ) h2
    exact ⟨z', k1.trans_le ((up _ _ _ h4).trans (re_ge up l' y z h6)), (re_cons (o := o)).2 ((re_cons (o := some (o.getD κ))).1 k2)⟩

/-! ### What stands for a term is seen by finitely many points -/

include up in
theorem wit {κ : M} : ∀ (t : Tm M) (o : Option M) (z : M), Re P R κ o t z → ∃ (A : Type) (_ : Finite A) (q : A → M) (i j k : A),
    q i = κ ∧ q j = o.getD κ ∧ q k = z ∧ (∀ a, q a ≤ κ ∨ q a ≤ z) ∧
      ∀ w, Cp P R q w → (∀ a, q a < κ → w a = q a) → Re P R (w i) (o.map fun _ => w j) t (w k)
  | .par x, none, z, h => by
    obtain ⟨rfl, hx⟩ := (show z = x ∧ x < κ from h)
    refine ⟨Bool, inferInstance, fun b => if b then κ else z, true, true, false, rfl, rfl, rfl, ?_, fun w w1 w2 => ?_⟩
    · rintro (_ | _); exacts [.inr le_rfl, .inl le_rfl]
    · have e : w false = z := w2 false hx
      exact ⟨e, by have := (w1.1 false true).1 hx; rwa [e] at this⟩
  | .om, none, z, h => ⟨Unit, inferInstance, fun _ => κ, (), (), (), rfl, rfl, (show z = κ from h).symm, fun _ => .inl le_rfl,
      fun w _ _ => rfl⟩
  | .nil, none, _, h => h.elim
  | .par _, some _, _, h => h.elim
  | .om, some _, _, h => h.elim
  | .nil, some m, z, h => by
    refine ⟨Bool, inferInstance, fun b => if b then κ else z, true, false, false, rfl, (show z = m from h), rfl, ?_, fun w w1 w2 => rfl⟩
    rintro (_ | _); exacts [.inr le_rfl, .inl le_rfl]
  | .cons a l, o, z, h => by
    obtain ⟨x, μ, y, h1, h2, h3, h4, h5, h6⟩ := re_cons.1 h
    obtain ⟨A, _, q, i, j, k, q1, q2, q3, q4, q5⟩ := wit a none x h1
    obtain ⟨A', _, q', i', j', k', q1', q2', q3', q4', q5'⟩ := wit l (some y) z h6
    have yz : y ≤ z := re_ge up l y z h6
    have μz : μ ≤ z := (up _ _ _ h4).trans yz
    refine ⟨(A ⊕ A') ⊕ Bool, inferInstance, Sum.elim (Sum.elim q q') fun b => if b then μ else o.getD κ, .inl (.inl i), .inr false,
      .inl (.inr k'), q1, rfl, q3', ?_, fun w w1 w2 => ?_⟩
    · rintro ((c | c) | (_ | _))
      · exact (q4 c).imp id fun e => e.trans (h3.le.trans μz)
      · exact q4' c
      · exact .inr (h2.le.trans μz)
      · exact .inr μz
    · have r1 := q5 (w ∘ fun c => .inl (.inl c)) (w1.comp fun c => .inl (.inl c)) fun c hc => w2 (.inl (.inl c)) hc
      have r2 := q5' (w ∘ fun c => .inl (.inr c)) (w1.comp fun c => .inl (.inr c)) fun c hc => w2 (.inl (.inr c)) hc
      have ei : w (.inl (.inr i')) = w (.inl (.inl i)) := w1.eq (show q' i' = q i from q1'.trans q1.symm)
      simp only [Function.comp, ei] at r2
      have cx : (Sum.elim (Sum.elim q q') fun b : Bool => if b then μ else o.getD κ) (.inl (.inl k)) = x := q3
      have cy : (Sum.elim (Sum.elim q q') fun b : Bool => if b then μ else o.getD κ) (.inl (.inr j')) = y := q2'
      have cm : (Sum.elim (Sum.elim q q') fun b : Bool => if b then μ else o.getD κ) (.inr true) = μ := rfl
      have cs : (Sum.elim (Sum.elim q q') fun b : Bool => if b then μ else o.getD κ) (.inr false) = o.getD κ := rfl
      have s1 : w (.inr false) < w (.inr true) := (w1.1 _ _).1 (by rw [cs, cm]; exact h2)
      have es : (o.map fun _ => w (.inr false)).getD (w (.inl (.inl i))) = w (.inr false) := by
        cases o with
        | some m => rfl
        | none => exact w1.eq (show q i = κ from q1)
      refine re_cons.2 ⟨w (.inl (.inl k)), w (.inr true), w (.inl (.inr j')), r1, by rw [es]; exact s1, ?_, ?_, ?_, r2⟩
      · exact (w1.1 _ _).1 (by rw [cx, cm]; exact h3)
      · exact (w1.2.1 _ _ _).1 (by rw [cx, cm, cy]; exact h4)
      · exact (w1.2.2 _ _).1 (by rw [cm, cy]; exact h5)

theorem re_good {κ : M} : ∀ (t : Tm M) (o : Option M) (z : M), Re P R κ o t z → Good κ o.isSome t
  | .par _, none, _, h => h.2
  | .om, none, _, _ => trivial
  | .nil, none, _, h => h.elim
  | .par _, some _, _, h => h.elim
  | .om, some _, _, h => h.elim
  | .nil, some _, _, _ => trivial
  | .cons a l, o, z, h => by
    obtain ⟨x, μ, y, h1, -, -, -, -, h6⟩ := re_cons.1 h
    have := And.intro (re_good a none x h1) (re_good l (some y) z h6)
    cases o <;> exact this

/-! ### The collapse -/

/-- `κ` resembles a point that stands for `b` over `κ`, raised by one use of `p`. -/
def Top (P : M → M → M → Prop) (R : M → M → Prop) (κ : M) (b : Tm M) : Prop :=
  ∃ x μ y, Re P R κ none b x ∧ κ < μ ∧ x < μ ∧ P x μ y ∧ R κ y

include h up in
/-- If `κ` goes on to resemble a later point, there is a smaller `κ'` for the same term. -/
theorem descend {κ x μ y β : M} {b : Tm M} (h1 : Re P R κ none b x) (h2 : κ < μ) (h3 : x < μ) (h4 : P x μ y) (h5 : R κ β)
    (h6 : y < β) : ∃ κ' < κ, Top P R κ' b := by
  obtain ⟨A, _, q, i, j, k, q1, q2, q3, q4, q5⟩ := wit up b none x h1
  have μβ : μ < β := (up _ _ _ h4).trans_lt h6
  obtain ⟨w, w1, w2, w3⟩ := ((h κ β).1 h5).2 (A ⊕ Bool) (Sum.elim q fun b => if b then μ else y) (by
    rintro (c | (_ | _))
    · rcases q4 c with e | e
      · exact e.trans_lt (h2.trans μβ)
      · exact e.trans_lt (h3.trans μβ)
    · exact h6
    · exact μβ)
  have r := q5 (w ∘ Sum.inl) (w1.comp Sum.inl) fun c hc => w3 (.inl c) hc
  have ci : (Sum.elim q fun b : Bool => if b then μ else y) (.inl i) = κ := q1
  have ck : (Sum.elim q fun b : Bool => if b then μ else y) (.inl k) = x := q3
  have cm : (Sum.elim q fun b : Bool => if b then μ else y) (.inr true) = μ := rfl
  have cy : (Sum.elim q fun b : Bool => if b then μ else y) (.inr false) = y := rfl
  refine ⟨w (.inl i), w2 _, w (.inl k), w (.inr true), w (.inr false), r, (w1.1 _ _).1 (by rw [ci, cm]; exact h2),
    (w1.1 _ _).1 (by rw [ck, cm]; exact h3), (w1.2.1 _ _ _).1 (by rw [ck, cm, cy]; exact h4), (w1.2.2 _ _).1 ?_⟩
  rw [ci, cy]
  exact h.mid h5 (h2.le.trans (up _ _ _ h4)) h6.le

include h up mono total in
/-- **A relation that shows the parameters in their order gives a Bachmann–Howard collapse.** -/
theorem collapse [WellFoundedLT M]
    (big : ∀ m : M, ∃ μ > m, (∃ x z, P x μ z) ∧ ∀ β, μ ≤ β → R μ β) {α : M} (hα : ∀ β, α ≤ β → R α β) :
    ∃ ϑ : Tm M → M, (∀ b, Good α false b → ϑ b < α ∧ Good (ϑ b) false b) ∧
      ∀ a b, Good α false a → Good α false b → Lt a b → Good (ϑ b) false a → ϑ a < ϑ b := by
  classical
  -- every term has a point that stands for it over `α`
  have ex : ∀ (t : Tm M) (o : Option M), Good α o.isSome t → ∃ z, Re P R α o t z := by
    intro t
    induction t with
    | par x => intro o g; cases o with
      | none => exact ⟨x, rfl, g⟩
      | some m => exact g.elim
    | om => intro o g; cases o with
      | none => exact ⟨α, rfl⟩
      | some m => exact g.elim
    | nil => intro o g; cases o with
      | none => exact g.elim
      | some m => exact ⟨m, rfl⟩
    | cons a l iha ihl =>
      intro o g
      have g' : Good α false a ∧ Good α true l := by cases o <;> exact g
      obtain ⟨x, hx⟩ := iha none g'.1
      obtain ⟨μ, h1, ⟨x', z', h2⟩, h3⟩ := big (max x (o.getD α))
      obtain ⟨y, hy⟩ := total _ x _ _ h2 ((le_max_left _ _).trans_lt h1)
      obtain ⟨z, hz⟩ := ihl (some y) g'.2
      exact ⟨z, re_cons.2 ⟨x, μ, y, hx, (le_max_right _ _).trans_lt h1, (le_max_left _ _).trans_lt h1, hy, h3 _ (up _ _ _ hy), hz⟩⟩
  have small : ∀ b, Good α false b → ∃ κ < α, Top P R κ b := fun b g => by
    obtain ⟨x, hx⟩ := ex b none g
    obtain ⟨μ, h1, ⟨x', z', h2⟩, -⟩ := big (max x α)
    obtain ⟨y, hy⟩ := total _ x _ _ h2 ((le_max_left _ _).trans_lt h1)
    obtain ⟨β, hβ, -⟩ := big y
    have αμ : α < μ := (le_max_right _ _).trans_lt h1
    exact descend up h hx αμ ((le_max_left _ _).trans_lt h1) hy (hα β ((αμ.le.trans (up _ _ _ hy)).trans hβ.le)) hβ
  have least : ∀ b, ∃ κ, (∃ κ, Top P R κ b) → Top P R κ b ∧ ∀ κ', Top P R κ' b → κ ≤ κ' := fun b => by
    by_cases e : ∃ κ, Top P R κ b
    · obtain ⟨m, m1, m2⟩ := (wellFounded_lt (α := M)).has_min {κ | Top P R κ b} e
      exact ⟨m, fun _ => ⟨m1, fun κ' hκ' => not_lt.1 (m2 κ' hκ')⟩⟩
    · exact ⟨α, fun h' => absurd h' e⟩
  choose ϑ hϑ using least
  refine ⟨ϑ, fun b g => ?_, fun a b ga gb l g => ?_⟩
  · obtain ⟨κ, k1, k2⟩ := small b g
    obtain ⟨⟨x, μ, y, t1, -⟩, t2⟩ := hϑ b ⟨κ, k2⟩
    exact ⟨(t2 κ k2).trans_lt k1, re_good b none x t1⟩
  · obtain ⟨κ, -, k2⟩ := small b gb
    obtain ⟨⟨x, μ, y, t1, t2, t3, t4, t5⟩, -⟩ := hϑ b ⟨κ, k2⟩
    obtain ⟨x', l1, l2⟩ := lower up h mono total l none x t1 g
    obtain ⟨y', hy'⟩ := total _ x' _ _ t4 (l1.trans t3)
    obtain ⟨κ', e1, e2⟩ := descend up h l2 t2 (l1.trans t3) hy' t5 (mono _ _ _ _ _ l1 hy' t4)
    exact ((hϑ a ⟨κ', e2⟩).2 κ' e2).trans_lt e1

end LogicUnity.CrossRepo.RoadFoothillBase.Jump
#print axioms LogicUnity.CrossRepo.RoadFoothillBase.Jump.collapse
