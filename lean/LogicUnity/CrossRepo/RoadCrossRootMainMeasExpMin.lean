import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpInd

/-!
# Closed patterns and their least copies

`Fx n`: the facts of `MeasPat*` about n points, and two more: x a is indecomposable, and x a·ω^(ω^j) = x b. The number j is written in the
fact; it is no variable.

`Built P a`: the facts of P show that x a is a sum of indecomposable points of the pattern. `Full P`: this holds for all points, and P decides
the order of the indecomposable points.

* `least_full`: a closed pattern has a least copy along every well-order that carries a copy. The facts x·ω^(ω^j) = y may occur.
* `order_needed`: this fails if the order of the indecomposable points is left open.
* `least_mul`: patterns without sums, with the facts x·ω^(ω^j) = y; for these too the order must be decided (`mul_order_needed`).
-/

namespace LogicUnity.CrossRepo.MainMeasExp
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val Nm nf nlt ren)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- The facts about n points. -/
inductive Fx (n : ℕ)
  | base (f : Ft n)
  | ind (a : Fin n)
  | mul (j : ℕ) (a b : Fin n)
  deriving DecidableEq

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

/-- The fact is true of the points x. -/
def fholds (x : Fin n → (plus r h).Iter I) : Fx n → Prop
  | .base f => holds r h x f
  | .ind a => Ind r h (x a)
  | .mul j a b => imul r h j (x a) = x b

/-- A copy of a list of signed facts. -/
def Cop (P : List (Fx n × Bool)) (x : Fin n → (plus r h).Iter I) : Prop := ∀ f ∈ P, fholds r h x f.1 ↔ f.2 = true

end

section
variable {n : ℕ}

/-- The facts of P show that the point a is a sum of indecomposable points: 0 as x + x = x, an indecomposable point, or a sum. -/
inductive Built (P : List (Fx n × Bool)) : Fin n → Prop
  | zero (a : Fin n) (m : (.base (.sum a a a), true) ∈ P) : Built P a
  | ind (a : Fin n) (m : (.ind a, true) ∈ P) : Built P a
  | sum (a b c : Fin n) (m : (.base (.sum a b c), true) ∈ P) (ha : Built P a) (hb : Built P b) : Built P c

/-- **A closed pattern.** -/
def Full (P : List (Fx n × Bool)) : Prop :=
  (∀ a, Built P a) ∧ ∀ a b, a ≠ b → (.ind a, true) ∈ P → (.ind b, true) ∈ P → ∃ c, (.base (.lt a b), c) ∈ P

/-- The sum that belongs to a point, the same for all copies. -/
theorem Built.word {P : List (Fx n × Bool)} {a : Fin n} (B : Built P a) : ∃ w : List (Fin n), (∀ e ∈ w, (.ind e, true) ∈ P) ∧
    ∀ {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] (x : Fin n → (plus r h).Iter I), Cop r h P x →
      x a = isum r h (w.map x) := by
  induction B with
  | zero a m =>
    refine ⟨[], fun _ h => absurd h List.not_mem_nil, fun r h I _ x H => ?_⟩
    have e : iadd r h (x a) (x a) = x a := (H _ m).mpr rfl
    by_contra ne
    have ne : x a ≠ pt r h [] := ne
    -- a nonzero point is smaller than its double
    obtain ⟨L, eL⟩ := all_named r h (x a)
    rw [← eL, iadd_pt] at e
    obtain ⟨s, g, e⟩ := sample_eq r h _ _ (supp L) e
    rw [ev_append] at e
    have z : ev s L = 0 := add_left_cancel (e.trans (add_zero _).symm)
    rw [← eL] at ne
    refine ne (le_antisymm (not_lt.mp fun c => ?_) (zero_le r h _))
    rw [lt_at r h g (fun t ht => absurd ht List.not_mem_nil) (fun t ht => over_supp L ht), z] at c
    exact lt_irrefl _ c
  | ind a m =>
    refine ⟨[a], fun e he => by rw [List.mem_singleton.mp he]; exact m, fun r h I _ x H => ?_⟩
    obtain ⟨L, eL⟩ := all_named r h (x a)
    change x a = iadd r h (x a) (pt r h [])
    rw [← eL, iadd_pt, List.append_nil]
  | sum a b c m _ _ iha ihb =>
    obtain ⟨w, h1, h2⟩ := iha
    obtain ⟨w', h3, h4⟩ := ihb
    refine ⟨w ++ w', fun e he => (List.mem_append.mp he).elim (h1 e) (h3 e), fun r h I _ x H => ?_⟩
    have e : iadd r h (x a) (x b) = x c := (H _ m).mpr rfl
    rw [← e, List.map_append, isum_append, h2 r h x H, h4 r h x H]

end

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

/-- **Two copies of a closed pattern have a common lower bound that is a copy**: take the minimum of the indecomposable points, and the sums
that belong to the other points. -/
theorem meet {P : List (Fx n × Bool)} (F : Full P) {x y : Fin n → (plus r h).Iter I} (hx : Cop r h P x) (hy : Cop r h P y) :
    ∃ z : Fin n → (plus r h).Iter I, Cop r h P z ∧ (∀ a, z a ≤ x a) ∧ (∀ a, z a ≤ y a) ∧
      ∀ e, (.ind e, true) ∈ P → z e = min (x e) (y e) := by
  choose W W1 W2 using fun a => Built.word.{u, v} (F.1 a)
  have ex (a) := W2 a r h x hx
  have ey (a) := W2 a r h y hy
  let m : Fin n → (plus r h).Iter I := fun a => min (x a) (y a)
  let z : Fin n → (plus r h).Iter I := fun a => isum r h ((W a).map m)
  let E (e : Fin n) : Prop := (.ind e, true) ∈ P
  have ix {e} (he : E e) : Ind r h (x e) := (hx _ he).mpr rfl
  have iy {e} (he : E e) : Ind r h (y e) := (hy _ he).mpr rfl
  have im {e} (he : E e) : Ind r h (m e) := by
    rcases min_choice (x e) (y e) with c | c <;> simp only [m, c]
    exacts [ix he, iy he]
  -- the three tuples have the same order on the indecomposable points
  have oxy {e f} (he : E e) (hf : E f) : x e < x f ↔ y e < y f := by
    by_cases ne : e = f
    · subst ne; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    obtain ⟨c, hc⟩ := F.2 e f ne he hf
    exact (hx _ hc).trans (hy _ hc).symm
  have oxm {e f} (he : E e) (hf : E f) : x e < x f ↔ m e < m f := by
    have o := oxy he hf
    constructor
    · intro l
      exact lt_min ((min_le_left _ _).trans_lt l) ((min_le_right _ _).trans_lt (o.mp l))
    · intro l
      by_contra c
      have c' := mt o.mpr c
      exact absurd l (not_lt.mpr (min_le_min (not_lt.mp c) (not_lt.mp c')))
  have sub {w w' : List (Fin n)} (a : ∀ e ∈ w, E e) (b : ∀ e ∈ w', E e) : ∀ e ∈ w ++ w', E e := fun e he =>
    (List.mem_append.mp he).elim (a e) (b e)
  have Tlt {w w' : List (Fin n)} (a : ∀ e ∈ w, E e) (b : ∀ e ∈ w', E e) := sum_lt r h r h (w := w) (w' := w')
    (fun e he => ix (sub a b e he)) (fun e he => im (sub a b e he)) fun e he f hf => oxm (sub a b e he) (sub a b f hf)
  have Teq {w w' : List (Fin n)} (a : ∀ e ∈ w, E e) (b : ∀ e ∈ w', E e) := sum_eq r h r h (w := w) (w' := w')
    (fun e he => ix (sub a b e he)) (fun e he => im (sub a b e he)) fun e he f hf => oxm (sub a b e he) (sub a b f hf)
  have Teqy {w w' : List (Fin n)} (a : ∀ e ∈ w, E e) (b : ∀ e ∈ w', E e) := sum_eq r h r h (w := w) (w' := w')
    (fun e he => ix (sub a b e he)) (fun e he => iy (sub a b e he)) fun e he f hf => oxy (sub a b e he) (sub a b f hf)
  have one (p : Fin n → (plus r h).Iter I) (e : Fin n) : isum r h ([e].map p) = p e := by
    obtain ⟨L, eL⟩ := all_named r h (p e)
    change iadd r h (p e) (pt r h []) = p e
    rw [← eL, iadd_pt, List.append_nil]
  have sg {e} (he : E e) : ∀ f ∈ [e], E f := fun f hf => by rw [List.mem_singleton.mp hf]; exact he
  have ze {e} (he : E e) : z e = m e := by
    have := (Teq (W1 e) (sg he)).mp (by rw [← ex, one])
    rwa [one] at this
  -- comparisons with a single indecomposable point
  have single (a) {e} (he : E e) : (z a = m e ↔ x a = x e) ∧ (y a = y e ↔ x a = x e) := by
    have a1 := Teq (W1 a) (sg he)
    have a2 := Teqy (W1 a) (sg he)
    rw [one, one, ← ex] at a1
    rw [one, one, ← ex, ← ey] at a2
    exact ⟨a1.symm, a2.symm⟩
  have nil (a) : (z a = pt r h [] ↔ W a = []) ∧ (x a = pt r h [] ↔ W a = []) ∧ (y a = pt r h [] ↔ W a = []) := by
    refine ⟨isum_nil_iff r h fun e he => im (W1 a e he), ?_, ?_⟩
    · rw [ex]; exact isum_nil_iff r h fun e he => ix (W1 a e he)
    · rw [ey]; exact isum_nil_iff r h fun e he => iy (W1 a e he)
  have zi {a} (i : Ind r h (z a)) : ∃ e, E e ∧ z a = m e ∧ x a = x e ∧ y a = y e := by
    obtain ⟨e, he, c⟩ := isum_ind r h i
    have he := W1 a e he
    have s := single a he
    have c' := s.1.mp c
    exact ⟨e, he, c, c', s.2.mpr c'⟩
  have xi {a} (i : Ind r h (x a)) : ∃ e, E e ∧ z a = m e ∧ x a = x e ∧ y a = y e := by
    rw [ex a] at i
    obtain ⟨e, he, c⟩ := isum_ind r h i
    have he := W1 a e he
    rw [← ex a] at c
    have s := single a he
    exact ⟨e, he, s.1.mpr c, c, s.2.mpr c⟩
  -- a property of points that holds only of 0 and of indecomposable points
  have prop (Q : (plus r h).Iter I → Prop) (hQ : ∀ p, Q p → p = pt r h [] ∨ Ind r h p) (a : Fin n) {c : Prop} (h1 : Q (x a) ↔ c)
      (h2 : Q (y a) ↔ c) : Q (z a) ↔ c := by
    by_cases w : W a = []
    · rw [(nil a).1.mpr w, ← h1, (nil a).2.1.mpr w]
    by_cases i : ∃ e, E e ∧ z a = m e ∧ x a = x e ∧ y a = y e
    · obtain ⟨e, -, e1, e2, e3⟩ := i
      rw [e1]
      rcases min_choice (x e) (y e) with k | k <;> simp only [m, k]
      · rw [← e2]; exact h1
      · rw [← e3]; exact h2
    · rw [← h1]
      constructor
      · intro q
        rcases hQ _ q with q | q
        exacts [absurd ((nil a).1.mp q) w, absurd (zi q) i]
      · intro q
        rcases hQ _ q with q | q
        exacts [absurd ((nil a).2.1.mp q) w, absurd (xi q) i]
  refine ⟨z, ?_, fun a => ?_, fun a => ?_, fun e he => ze he⟩
  · rintro ⟨f, c⟩ hf
    have h1 := hx _ hf
    have h2 := hy _ hf
    rcases f with (⟨a, b⟩ | ⟨a, b, d⟩ | a | a) | a | ⟨j, a, b⟩
    · refine Iff.trans ?_ h1
      change z a < z b ↔ x a < x b
      rw [ex a, ex b]; exact (Tlt (W1 a) (W1 b)).symm
    · refine Iff.trans ?_ h1
      change iadd r h (z a) (z b) = z d ↔ iadd r h (x a) (x b) = x d
      have := Teq (sub (W1 a) (W1 b)) (W1 d)
      rw [List.map_append, List.map_append, isum_append, isum_append] at this
      rw [ex a, ex b, ex d]; exact this.symm
    · exact prop (Closed r h) (fun _ c => closed_ind r h c) a h1 h2
    · exact prop (· = pt r h [(none, [])]) (fun p e => .inr (e ▸ ind_pt r h _)) a h1 h2
    · exact prop (Ind r h) (fun _ i => .inr i) a h1 h2
    · change imul r h j (z a) = z b ↔ _
      have h1 : imul r h j (x a) = x b ↔ c = true := h1
      have h2 : imul r h j (y a) = y b ↔ c = true := h2
      by_cases w : W a = []
      · rw [(nil a).1.mpr w, ← h1, (nil a).2.1.mpr w, mul_zero']
        rw [eq_comm, (nil b).1, ← (nil b).2.1, eq_comm]
      -- the largest summand
      have big : ∃ e ∈ W a, ∀ f ∈ W a, x f ≤ x e := by
        obtain ⟨e, he, H⟩ := Finset.exists_max_image (W a).toFinset x ⟨(W a).head w, List.mem_toFinset.mpr (List.head_mem w)⟩
        exact ⟨e, List.mem_toFinset.mp he, fun f hf => H f (List.mem_toFinset.mpr hf)⟩
      obtain ⟨e, he, H⟩ := big
      have Ee := W1 a e he
      have hz : imul r h j (z a) = imul r h j (m e) := mul_lead r h j he (im Ee) fun f hf =>
        not_lt.mp fun l => absurd ((oxm Ee (W1 a f hf)).mpr l) (not_lt.mpr (H f hf))
      have hx' : imul r h j (x a) = imul r h j (x e) := by rw [ex a]; exact mul_lead r h j he (ix Ee) H
      have hy' : imul r h j (y a) = imul r h j (y e) := by
        rw [ey a]
        exact mul_lead r h j he (iy Ee) fun f hf => not_lt.mp fun l => absurd ((oxy Ee (W1 a f hf)).mpr l) (not_lt.mpr (H f hf))
      rw [hz]
      rw [hx'] at h1
      rw [hy'] at h2
      by_cases i : ∃ e, E e ∧ z b = m e ∧ x b = x e ∧ y b = y e
      · obtain ⟨f, Ef, e1, e2, e3⟩ := i
        rw [e2] at h1
        rw [e3] at h2
        rw [e1]
        exact mul_min r h j (oxy Ee Ef) h1 h2
      · refine Iff.trans ?_ h1
        exact iff_of_false (fun k => i (zi (k ▸ mul_ind r h j (ind_ne r h (im Ee))))) fun k =>
          i (xi (k ▸ mul_ind r h j (ind_ne r h (ix Ee))))
  · rw [ex a]; exact isum_mono r h fun e _ => min_le_left _ _
  · rw [ey a]; exact isum_mono r h fun e _ => min_le_right _ _

end

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {n : ℕ}

/-- x is the least copy of P. -/
def IsLeast' {I : Type v} [LinearOrder I] (P : List (Fx n × Bool)) (x : Fin n → (plus r h).Iter I) : Prop :=
  Cop r h P x ∧ ∀ y, Cop r h P y → ∀ a, x a ≤ y a

theorem least_unique {I : Type v} [LinearOrder I] {P : List (Fx n × Bool)} {x y : Fin n → (plus r h).Iter I} (hx : IsLeast' r h P x)
    (hy : IsLeast' r h P y) : x = y := funext fun a => le_antisymm (hx.2 y hy.1 a) (hy.2 x hx.1 a)

/-- **A closed pattern has a least copy** along every well-order that carries a copy. -/
theorem least_full {I : Type u} [LinearOrder I] [WellFoundedLT I] {P : List (Fx n × Bool)} (F : Full P)
    (ex : ∃ x : Fin n → (plus r h).Iter I, Cop r h P x) : ∃ x : Fin n → (plus r h).Iter I, IsLeast' r h P x := by
  obtain ⟨x, hx, m⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n → (plus r h).Iter I)) {x | Cop r h P x} ex
  refine ⟨x, hx, fun y hy a => ?_⟩
  obtain ⟨z, hz, l1, l2, -⟩ := meet r h F hx hy
  have := eq_of_le_of_not_lt (show z ≤ x from l1) (m _ hz)
  exact this ▸ l2 a

/-! ### Without sums -/

/-- The fact is not about a sum. -/
def NoSm : Fx n → Prop
  | .base (.sum _ _ _) => False
  | _ => True

/-- P has no sums, and decides the order of x a and x b whenever it has a fact x a·ω^(ω^j) = x b, true or false. -/
def Plain' (P : List (Fx n × Bool)) : Prop :=
  (∀ f ∈ P, NoSm f.1) ∧ ∀ j a b c, (.mul j a b, c) ∈ P → ∃ d, (.base (.lt a b), d) ∈ P

theorem cop_min {I : Type v} [LinearOrder I] {P : List (Fx n × Bool)} (hP : Plain' P) {x y : Fin n → (plus r h).Iter I}
    (hx : Cop r h P x) (hy : Cop r h P y) : Cop r h P fun a => min (x a) (y a) := by
  rintro ⟨f, b⟩ hf
  have h1 := hx _ hf
  have h2 := hy _ hf
  have h3 := hP.1 _ hf
  rcases f with (⟨a, c⟩ | ⟨a, c, d⟩ | a | a) | a | ⟨j, a, c⟩
  · change x a < x c ↔ b = true at h1
    change y a < y c ↔ b = true at h2
    change min (x a) (y a) < min (x c) (y c) ↔ b = true
    cases b
    · simp only [Bool.false_eq_true, iff_false, not_lt] at h1 h2 ⊢
      exact min_le_min h1 h2
    · simp only [iff_true] at h1 h2 ⊢
      exact lt_min ((min_le_left _ _).trans_lt h1) ((min_le_right _ _).trans_lt h2)
  · exact absurd h3 id
  · change Closed r h (min (x a) (y a)) ↔ b = true
    rcases min_choice (x a) (y a) with e | e <;> rw [e]
    exacts [h1, h2]
  · change min (x a) (y a) = _ ↔ b = true
    rcases min_choice (x a) (y a) with e | e <;> rw [e]
    exacts [h1, h2]
  · change Ind r h (min (x a) (y a)) ↔ b = true
    rcases min_choice (x a) (y a) with e | e <;> rw [e]
    exacts [h1, h2]
  · obtain ⟨d, hd⟩ := hP.2 j a c b hf
    exact mul_min r h j ((hx _ hd).trans (hy _ hd).symm) h1 h2

/-- **Patterns without sums, with the facts x·ω^(ω^j) = y, have a least copy** if the order is decided where such a fact occurs. -/
theorem least_mul {I : Type u} [LinearOrder I] [WellFoundedLT I] {P : List (Fx n × Bool)} (hP : Plain' P)
    (ex : ∃ x : Fin n → (plus r h).Iter I, Cop r h P x) : ∃ x : Fin n → (plus r h).Iter I, IsLeast' r h P x := by
  obtain ⟨x, hx, m⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n → (plus r h).Iter I)) {x | Cop r h P x} ex
  refine ⟨x, hx, fun y hy a => ?_⟩
  have le : (fun a => min (x a) (y a)) ≤ x := fun a => min_le_left _ _
  have := eq_of_le_of_not_lt le (m _ (cop_min r h hP hx hy))
  exact min_eq_left_iff.mp (congrFun this a)

/-! ### The order must be decided -/

/-- x·ω ≠ y alone has no least copy: (0, 1) and (1, 0) are copies, (0, 0) is none. -/
theorem mul_order_needed {I : Type v} [LinearOrder I] : ¬ ∃ x : Fin 2 → (plus r h).Iter I, IsLeast' r h [(.mul 0 0 1, false)] x := by
  rintro ⟨x, H, le⟩
  have cp (y : Fin 2 → (plus r h).Iter I) (e : imul r h 0 (y 0) ≠ y 1) : Cop r h [(.mul 0 0 1, false)] y := by
    intro f hf
    rw [List.mem_singleton.mp hf]
    exact iff_of_false e Bool.false_ne_true
  have a : x 0 ≤ nt r h 0 := le ![nt r h 0, nt r h 1] (cp _ (by
    change imul r h 0 (pt r h []) ≠ nt r h 1
    rw [mul_zero']; exact fun e => absurd ((nt_inj r h (j := 0)).mp e) (by omega))) 0
  have b : x 1 ≤ nt r h 0 := le ![nt r h 1, nt r h 0] (cp _ (by
    change imul r h 0 (nt r h 1) ≠ pt r h []
    exact fun e => ind_ne r h (mul_ind r h 0 (fun e => absurd ((nt_inj r h (k := 0)).mp e) (by omega))) e)) 1
  have : imul r h 0 (x 0) ≠ x 1 := fun e => absurd ((H _ List.mem_cons_self).mp e) (by simp)
  rw [le_antisymm a (nt_zero_le r h _), le_antisymm b (nt_zero_le r h _)] at this
  exact this (mul_zero' r h 0)

/-- The pattern p < x, x = a + b with p, a, b indecomposable and p ≠ 1; the points are p, a, b, x. -/
def openP : List (Fx 4 × Bool) :=
  [(.ind 0, true), (.ind 1, true), (.ind 2, true), (.base (.one 0), false), (.base (.lt 0 3), true), (.base (.sum 1 2 3), true)]

theorem openP_built : ∀ a, Built openP a := by
  have i0 : Built openP 0 := .ind 0 (by decide)
  have i1 : Built openP 1 := .ind 1 (by decide)
  have i2 : Built openP 2 := .ind 2 (by decide)
  intro a
  fin_cases a
  exacts [i0, i1, i2, .sum 1 2 3 (by decide) i1 i2]

/-- **Closed under sums is not enough**: in `openP` the order of the indecomposable points is open, and there is no least copy. (ω, 1, ω^2) and
(ω, ω, 1) are copies, (ω, 1, 1) is none. -/
theorem order_needed {I : Type v} [LinearOrder I] : ¬ ∃ x : Fin 4 → (plus r h).Iter I, IsLeast' r h openP x := by
  rintro ⟨x, H, le⟩
  let q (k : ℕ) : (plus r h).Iter I := pt r h [(none, List.replicate k 0)]
  have qi (k) : Ind r h (q k) := ind_pt r h _
  obtain ⟨s, g⟩ := fine_nonempty (I := I) r h ∅
  have ql {j k : ℕ} : q j < q k ↔ j < k := by
    have o (k : ℕ) : Over ∅ ((none, List.replicate k 0) : Nm I) := fun i hi => absurd hi (by simp)
    refine (one_lt r h g (o j) (o k)).trans ?_
    simp only [ex, val_replicate, Nat.cast_lt]
  have q0 : q 0 = nt r h 1 := rfl
  have cp (y : Fin 4 → (plus r h).Iter I) (h0 : y 0 = q 1) (h1 : Ind r h (y 1)) (h2 : Ind r h (y 2)) (h3 : y 3 = iadd r h (y 1) (y 2))
      (h4 : q 1 < iadd r h (y 1) (y 2)) : Cop r h openP y := by
    intro f hf
    simp only [openP, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact iff_of_true (show Ind r h (y 0) from h0 ▸ qi 1) rfl
    · exact iff_of_true h1 rfl
    · exact iff_of_true h2 rfl
    · refine iff_of_false (fun e => ?_) Bool.false_ne_true
      have e : y 0 = q 0 := e
      rw [h0] at e
      exact absurd (ql.mpr Nat.zero_lt_one) (by rw [e]; exact lt_irrefl _)
    · exact iff_of_true (show y 0 < y 3 by rw [h0, h3]; exact h4) rfl
    · exact iff_of_true (show iadd r h (y 1) (y 2) = y 3 from h3.symm) rfl
  have up (p q : (plus r h).Iter I) (hq : Ind r h q) : p < iadd r h p q := by
    obtain ⟨L, rfl⟩ := all_named r h p
    obtain ⟨t, rfl⟩ := (ind_iff r h q).mp hq
    obtain ⟨s, g⟩ := fine_nonempty r h (supp (L ++ [t]))
    rw [iadd_pt, lt_at r h g (fun x hx => over_supp _ (List.mem_append_left _ hx)) (fun x hx => over_supp _ hx), ev_append]
    refine lt_add_of_pos_right _ ?_
    rw [ev_sm h g fun x hx => over_supp _ (List.mem_append_right _ hx)]
    exact (pw_pos _).trans_le le_self_add
  have a1 : x 1 ≤ q 0 := le ![q 1, q 0, q 2, iadd r h (q 0) (q 2)] (cp _ rfl (qi 0) (qi 2) rfl (by
    refine (ql.mpr (by omega : 1 < 2)).trans_le ?_
    have := add_mono r h (zero_le r h (q 0)) (le_refl (q 2))
    rwa [show iadd r h (pt r h []) (q 2) = q 2 from iadd_pt r h [] _] at this)) 1
  have a2 : x 2 ≤ q 0 := le ![q 1, q 1, q 0, iadd r h (q 1) (q 0)] (cp _ rfl (qi 1) (qi 0) rfl (up _ _ (qi 0))) 2
  have i0 : Ind r h (x 0) := (H (.ind 0, true) (by decide)).mpr rfl
  have n1 : x 0 ≠ q 0 := fun e => absurd ((H (.base (.one 0), false) (by decide)).mp e) (by simp)
  have l : x 0 < x 3 := (H (.base (.lt 0 3), true) (by decide)).mpr rfl
  have e : iadd r h (x 1) (x 2) = x 3 := (H (.base (.sum 1 2 3), true) (by decide)).mpr rfl
  -- so x 0 lies below 2, and is 1
  have l2 : x 0 < nt r h 2 := by
    refine l.trans_le (e ▸ ?_)
    have := add_mono r h a1 a2
    rwa [q0, nt_add] at this
  obtain ⟨j, hj, ej⟩ := nt_cases r h l2
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact ind_ne r h i0 ej
  · exact n1 ej

end

end LogicUnity.CrossRepo.MainMeasExp
