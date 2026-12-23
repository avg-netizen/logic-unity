import LogicUnity.CrossRepo.RoadCrossRootMainMeasPatPress

/-!
# Least copies, minimal copies, and maps that do not keep sums

* `least_without_sums`: a list of signed facts about order, closed points and 1 that has a copy along a well-order has a least one.
* `three_low`, `three_no_least`: three points x < y < z that are not closed, with no sum among them. The natural numbers (2,3,7),
  (2,5,6), (3,4,5) are copies; every copy along every index order lies above one of them; there is no least copy.
* `positive_no_least`: the same failure with positive facts only: y < x, u + v = x.
* `minimal_low`, `minimal_finite`: along ω the minimal copies are among finitely many tables that depend only on the number of points.
* `seeds_needed`: n points may need n seeds.
* `sums_needed`: in `MainMeasSum.recover_plus` sums cannot be left out, even for maps that keep the order.
-/

namespace LogicUnity.CrossRepo.MainMeasPat
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val Nm nf nlt ren)
open LogicUnity.CrossRepo.MainMeasSum
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {n : ℕ}

/-- A copy of a list of signed facts. -/
def Copy (P : List (Ft n × Bool)) (x : Fin n → (plus r h).Iter I) : Prop := ∀ f ∈ P, holds r h x f.1 ↔ f.2 = true

/-! ### Without sums -/

/-- The fact is not about a sum. -/
def NoSum : Ft n → Prop
  | .sum _ _ _ => False
  | _ => True

theorem copy_min {P : List (Ft n × Bool)} (hP : ∀ f ∈ P, NoSum f.1) {x y : Fin n → (plus r h).Iter I} (hx : Copy r h P x)
    (hy : Copy r h P y) : Copy r h P fun a => min (x a) (y a) := by
  rintro ⟨f, b⟩ hf
  have h1 := hx _ hf
  have h2 := hy _ hf
  have h3 := hP _ hf
  rcases f with ⟨a, c⟩ | ⟨a, c, d⟩ | a | a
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

/-- **Without sums there is a least copy**, along every well-order that carries a copy. -/
theorem least_without_sums {I : Type u} [LinearOrder I] [WellFoundedLT I] (P : List (Ft n × Bool)) (hP : ∀ f ∈ P, NoSum f.1)
    (ex : ∃ x : Fin n → (plus r h).Iter I, Copy r h P x) :
    ∃ x : Fin n → (plus r h).Iter I, Copy r h P x ∧ ∀ y : Fin n → (plus r h).Iter I, Copy r h P y → ∀ a, x a ≤ y a := by
  obtain ⟨x, hx, m⟩ := WellFounded.has_min (wellFounded_lt (α := Fin n → (plus r h).Iter I)) {x | Copy r h P x} ex
  refine ⟨x, hx, fun y hy a => ?_⟩
  have le : (fun a => min (x a) (y a)) ≤ x := fun a => min_le_left _ _
  have := eq_of_le_of_not_lt le (m _ (copy_min r h hP hx hy))
  exact min_eq_left_iff.mp (congrFun this a)

/-! ### Natural numbers as points -/

/-- The point k. -/
noncomputable def nt (k : ℕ) : (plus r h).Iter I := pt r h (List.replicate k (none, []))

theorem ev_nt (s : I → Pt θ) (k : ℕ) : ev s (List.replicate k ((none, []) : Nm I)) = k := by
  induction k with
  | zero => simp [ev]
  | succ k ih =>
    rw [List.replicate_succ, ev, ih]
    simp only [term, val, opow_zero]
    rw [Nat.add_comm k 1, Nat.cast_add, Nat.cast_one]

theorem over_nt (k : ℕ) : ∀ t ∈ List.replicate k ((none, []) : Nm I), Over ∅ t := fun t ht i hi => by
  rw [List.eq_of_mem_replicate ht] at hi
  exact absurd hi (by simp)

theorem nt_lt {j k : ℕ} : (nt r h j : (plus r h).Iter I) < nt r h k ↔ j < k := by
  obtain ⟨s, g⟩ := fine_nonempty (I := I) r h ∅
  rw [nt, nt, lt_at r h g (over_nt j) (over_nt k), ev_nt, ev_nt, Nat.cast_lt]

theorem nt_strict : StrictMono (nt r h : ℕ → (plus r h).Iter I) := fun _ _ l => (nt_lt r h).mpr l

theorem nt_inj {j k : ℕ} : (nt r h j : (plus r h).Iter I) = nt r h k ↔ j = k := (nt_strict r h).injective.eq_iff

theorem nt_le {j k : ℕ} : (nt r h j : (plus r h).Iter I) ≤ nt r h k ↔ j ≤ k := (nt_strict r h).le_iff_le

theorem nt_add (j k : ℕ) : iadd r h (nt r h j : (plus r h).Iter I) (nt r h k) = nt r h (j + k) := by
  rw [nt, nt, iadd_pt, nt, List.replicate_add]

/-- There is nothing between k and k + 1. -/
theorem nt_succ {k : ℕ} {x : (plus r h).Iter I} (l : nt r h k < x) : nt r h (k+1) ≤ x := by
  obtain ⟨L, rfl⟩ := all_named r h x
  obtain ⟨s, g⟩ := fine_nonempty r h (supp L)
  have o (k : ℕ) : ∀ t ∈ List.replicate k ((none, []) : Nm I), Over (supp L) t := fun t ht i hi =>
    absurd (over_nt k t ht i hi) (Finset.notMem_empty i)
  have oL : ∀ t ∈ L, Over (supp L) t := fun t ht => over_supp L ht
  rw [nt, lt_at r h g (o k) oL, ev_nt] at l
  rw [nt, ← not_lt, lt_at r h g oL (o _), not_lt, ev_nt, Nat.cast_add, Nat.cast_one]
  exact Order.add_one_le_of_lt l

theorem nt_zero_le (x : (plus r h).Iter I) : nt r h 0 ≤ x := by
  obtain ⟨L, rfl⟩ := all_named r h x
  obtain ⟨s, g⟩ := fine_nonempty r h (supp L)
  rw [nt, ← not_lt, lt_at r h g (fun t ht => over_supp L ht) (fun t ht => absurd ht (by simp))]
  exact not_lt.mpr zero_le

/-- A point below k is a natural number. -/
theorem nt_cases {k : ℕ} {x : (plus r h).Iter I} (l : x < nt r h k) : ∃ j < k, x = nt r h j := by
  induction k with
  | zero => exact absurd l (not_lt.mpr (nt_zero_le r h x))
  | succ k ih =>
    rcases lt_trichotomy x (nt r h k) with c | c | c
    · obtain ⟨j, hj, e⟩ := ih c
      exact ⟨j, by omega, e⟩
    · exact ⟨k, by omega, c⟩
    · exact absurd (nt_succ r h c) (not_le.mpr l)

theorem nt_closed (k : ℕ) : Closed r h (nt r h k : (plus r h).Iter I) ↔ k ≤ 1 := by
  constructor
  · intro c
    obtain ⟨s, g⟩ := fine_nonempty (I := I) r h ∅
    rcases closed_cases r h c with e | ⟨o, e⟩
    · have : (nt r h k : (plus r h).Iter I) = nt r h 0 := e
      rw [nt_inj] at this; omega
    · by_contra big
      -- 1 lies below k, and 1 ≤ the base; so the base is a seed, above all natural numbers
      cases o with
      | none =>
        have : (nt r h k : (plus r h).Iter I) = nt r h 1 := e
        rw [nt_inj] at this; omega
      | some i =>
        obtain ⟨s, g, e⟩ := sample_eq r h _ _ {i} e
        rw [ev_nt] at e
        have e : (k : Ordinal.{u}) = term s (some i, []) + 0 := e
        rw [add_zero, term_seed] at e
        exact absurd ((natCast_lt_omega0 k).trans_le (omega0_le_of_isSuccLimit (g.1 i (Finset.mem_singleton_self i)).limit))
          (by rw [e]; exact lt_irrefl _)
  · intro l
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact closed_zero r h
    · exact closed_base r h none

theorem nt_one (k : ℕ) : (nt r h k : (plus r h).Iter I) = pt r h [(none, [])] ↔ k = 1 := nt_inj r h (k := 1)

/-- The facts about natural numbers, on numbers. -/
def nholds (x : Fin n → ℕ) : Ft n → Prop
  | .lt a b => x a < x b
  | .sum a b c => x a + x b = x c
  | .closed a => x a ≤ 1
  | .one a => x a = 1

instance (x : Fin n → ℕ) (f : Ft n) : Decidable (nholds x f) := by cases f <;> unfold nholds <;> infer_instance

theorem holds_nt (x : Fin n → ℕ) (f : Ft n) : holds r h (fun a => (nt r h (x a) : (plus r h).Iter I)) f ↔ nholds x f := by
  rcases f with ⟨a, b⟩ | ⟨a, b, c⟩ | a | a
  · exact nt_lt r h
  · change iadd r h _ _ = _ ↔ _
    rw [nt_add, nt_inj]; rfl
  · exact nt_closed r h _
  · exact nt_one r h _

/-! ### Three points without a least copy -/

/-- All facts about three points x < y < z that are not closed, with no sum among them. -/
def three (f : Ft 3) : Bool := match f with
  | .lt a b => decide (a < b)
  | _ => false

/-- A copy: exactly the facts of `three` are true. -/
def IsThree (x : Fin 3 → (plus r h).Iter I) : Prop := ∀ f, holds r h x f ↔ three f = true

/-- Three natural numbers as points. -/
noncomputable def tri (a b c : ℕ) : Fin 3 → (plus r h).Iter I := fun i => nt r h (![a, b, c] i)

theorem tri_three {a b c : ℕ} (H : ∀ i j k : Fin 3, (![a, b, c] i < ![a, b, c] j ↔ i < j) ∧ ¬ ![a, b, c] i + ![a, b, c] j = ![a, b, c] k ∧
    ¬ ![a, b, c] i ≤ 1) : IsThree r h (tri r h a b c : Fin 3 → (plus r h).Iter I) := by
  intro f
  refine (holds_nt r h _ f).trans ?_
  rcases f with ⟨i, j⟩ | ⟨i, j, k⟩ | i | i
  · simpa [nholds, three] using (H i j 0).1
  · simpa [nholds, three] using (H i j k).2.1
  · simpa [nholds, three] using (H i 0 0).2.2
  · have := (H i 0 0).2.2
    simp only [nholds, three, Bool.false_eq_true, iff_false]
    omega

theorem three_237 : IsThree r h (tri r h 2 3 7 : Fin 3 → (plus r h).Iter I) := tri_three r h (by decide)
theorem three_256 : IsThree r h (tri r h 2 5 6 : Fin 3 → (plus r h).Iter I) := tri_three r h (by decide)
theorem three_345 : IsThree r h (tri r h 3 4 5 : Fin 3 → (plus r h).Iter I) := tri_three r h (by decide)

theorem tri_le {a b c : ℕ} {x : Fin 3 → (plus r h).Iter I} (h0 : nt r h a ≤ x 0) (h1 : nt r h b ≤ x 1) (h2 : nt r h c ≤ x 2) :
    ∀ i, tri r h a b c i ≤ x i := by intro i; fin_cases i; exacts [h0, h1, h2]

/-- **Every copy lies above one of (2,3,7), (2,5,6), (3,4,5)**, along every index order. -/
theorem three_low {x : Fin 3 → (plus r h).Iter I} (H : IsThree r h x) :
    (∀ i, tri r h 2 3 7 i ≤ x i) ∨ (∀ i, tri r h 2 5 6 i ≤ x i) ∨ ∀ i, tri r h 3 4 5 i ≤ x i := by
  have l01 : x 0 < x 1 := (H (.lt 0 1)).mpr rfl
  have l12 : x 1 < x 2 := (H (.lt 1 2)).mpr rfl
  have ns (a b c : Fin 3) : ¬ iadd r h (x a) (x b) = x c := fun e => absurd ((H (.sum a b c)).mp e) (by simp [three])
  have nc : ¬ Closed r h (x 0) := fun e => absurd ((H (.closed 0)).mp e) (by simp [three])
  have h2 : nt r h 2 ≤ x 0 := by
    refine not_lt.mp fun l => ?_
    obtain ⟨j, hj, e⟩ := nt_cases r h l
    exact nc (e ▸ (nt_closed r h j).mpr (by omega))
  rcases h2.eq_or_lt with e0 | l0
  · have h3 : nt r h 3 ≤ x 1 := nt_succ r h (h2.trans_lt l01)
    rcases h3.eq_or_lt with e1 | l1
    · refine .inl (tri_le r h h2 h3 (not_lt.mp fun l => ?_))
      obtain ⟨j, hj, e⟩ := nt_cases r h l
      have : 3 < j := (nt_lt r h).mp (by rw [← e, e1]; exact l12)
      rcases (by omega : j = 4 ∨ j = 5 ∨ j = 6) with rfl | rfl | rfl
      · exact ns 0 0 2 (by rw [← e0, e, nt_add])
      · exact ns 0 1 2 (by rw [← e0, ← e1, e, nt_add])
      · exact ns 1 1 2 (by rw [← e1, e, nt_add])
    · have h4 := nt_succ r h l1
      have h5 : nt r h 5 ≤ x 1 := nt_succ r h (h4.lt_of_ne fun e => ns 0 0 1 (by rw [← e0, ← e, nt_add]))
      exact .inr (.inl (tri_le r h h2 h5 (nt_succ r h (h5.trans_lt l12))))
  · have h3 := nt_succ r h l0
    have h4 := nt_succ r h (h3.trans_lt l01)
    exact .inr (.inr (tri_le r h h3 h4 (nt_succ r h (h4.trans_lt l12))))

/-- **No least copy**, along any index order. -/
theorem three_no_least : ¬ ∃ x : Fin 3 → (plus r h).Iter I, IsThree r h x ∧
    ∀ y : Fin 3 → (plus r h).Iter I, IsThree r h y → ∀ i, x i ≤ y i := by
  rintro ⟨x, H, le⟩
  have a := le _ (three_237 r h)
  have b := le _ (three_345 r h)
  have a0 : x 0 ≤ nt r h 2 := a 0
  have a1 : x 1 ≤ nt r h 3 := a 1
  have b2 : x 2 ≤ nt r h 5 := b 2
  rcases three_low r h H with c | c | c
  · exact absurd ((c 2).trans b2) (by rw [show tri r h 2 3 7 2 = nt r h 7 from rfl, nt_le]; omega)
  · exact absurd ((c 1).trans a1) (by rw [show tri r h 2 5 6 1 = nt r h 5 from rfl, nt_le]; omega)
  · exact absurd ((c 0).trans a0) (by rw [show tri r h 3 4 5 0 = nt r h 3 from rfl, nt_le]; omega)

/-- **No least copy with positive facts only**: y < x and u + v = x, for the points y, x, u, v. -/
theorem positive_no_least : ¬ ∃ x : Fin 4 → (plus r h).Iter I, Copy r h [(.lt 0 1, true), (.sum 2 3 1, true)] x ∧
    ∀ y : Fin 4 → (plus r h).Iter I, Copy r h [(.lt 0 1, true), (.sum 2 3 1, true)] y → ∀ i, x i ≤ y i := by
  rintro ⟨x, H, le⟩
  have cp (v : Fin 4 → ℕ) (h1 : v 0 < v 1) (h2 : v 2 + v 3 = v 1) :
      Copy r h [(.lt 0 1, true), (.sum 2 3 1, true)] fun a => (nt r h (v a) : (plus r h).Iter I) := by
    intro f hf
    refine (holds_nt r h v f.1).trans ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact iff_of_true h1 rfl
    · exact iff_of_true h2 rfl
  have a : x 2 ≤ nt r h 0 := le _ (cp ![0, 1, 0, 1] (by decide) (by decide)) 2
  have b : x 3 ≤ nt r h 0 := le _ (cp ![0, 1, 1, 0] (by decide) (by decide)) 3
  have l : x 0 < x 1 := (H (.lt 0 1, true) (by simp)).mpr rfl
  have e : iadd r h (x 2) (x 3) = x 1 := (H (.sum 2 3 1, true) (by simp)).mpr rfl
  rw [le_antisymm a (nt_zero_le r h _), le_antisymm b (nt_zero_le r h _), nt_add] at e
  exact absurd (e ▸ l : x 0 < nt r h (0 + 0)) (not_lt.mpr (nt_zero_le r h _))

/-! ### Minimal copies along ω -/

/-- x is a minimal tuple with the property R. -/
def IsMin (R : (Fin n → (plus r h).Iter I) → Prop) (x : Fin n → (plus r h).Iter I) : Prop :=
  R x ∧ ∀ y, R y → (∀ a, y a ≤ x a) → y = x

/-- The property depends only on the facts. -/
def Fact (R : (Fin n → (plus r h).Iter I) → Prop) : Prop := ∀ x y, Same r h r h x y → R x → R y

theorem copy_fact (P : List (Ft n × Bool)) : Fact r h (Copy r h P : (Fin n → (plus r h).Iter I) → Prop) :=
  fun _ _ s H f hf => (s f.1).symm.trans (H f hf)

/-- **Every minimal copy along ω is low.** -/
theorem minimal_low {R : (Fin n → (plus r h).Iter ℕ) → Prop} (hR : Fact r h R) {x : Fin n → (plus r h).Iter ℕ} (m : IsMin r h R x) :
    ∃ G, Low n G ∧ x = ptT r h (tabOf G) := by
  obtain ⟨G, low, -, s, le⟩ := press r h x
  exact ⟨G, low, (m.2 _ (hR _ _ s m.1) le).symm⟩

theorem lists_finite {A : Type*} {S : Set A} (hS : S.Finite) : ∀ k : ℕ, {l : List A | l.length ≤ k ∧ ∀ a ∈ l, a ∈ S}.Finite
  | 0 => (Set.finite_singleton []).subset fun l hl => List.length_eq_zero_iff.mp (Nat.le_zero.mp hl.1)
  | k+1 => by
    refine ((Set.finite_singleton ([] : List A)).union ((hS.prod (lists_finite hS k)).image fun p => p.1 :: p.2)).subset ?_
    rintro (_ | ⟨a, l⟩) ⟨h1, h2⟩
    · exact .inl rfl
    · exact .inr ⟨(a, l), ⟨h2 a List.mem_cons_self, Nat.le_of_succ_le_succ h1, fun b hb => h2 b (List.mem_cons_of_mem _ hb)⟩, rfl⟩

theorem low_finite (n : ℕ) : {G : List ((ℕ × ℕ) × (Fin n → ℕ)) | Low n G}.Finite := by
  let S : Set ((ℕ × ℕ) × (Fin n → ℕ)) := (Set.Iic n ×ˢ Set.Iic (rb n)) ×ˢ {v | ∀ a, v a ∈ Set.Iic (vb n)}
  have fS : S.Finite := ((Set.finite_Iic n).prod (Set.finite_Iic _)).prod (Set.Finite.pi' fun _ => Set.finite_Iic _)
  refine (lists_finite fS (rb n)).subset ?_
  intro G hG
  exact ⟨hG.1, fun y hy => ⟨⟨(hG.2 y hy).1, (hG.2 y hy).2.1⟩, (hG.2 y hy).2.2⟩⟩

/-- **Along ω there are finitely many minimal copies, and one below each copy.** -/
theorem minimal_finite {R : (Fin n → (plus r h).Iter ℕ) → Prop} (hR : Fact r h R) :
    {x | IsMin r h R x}.Finite ∧ ∀ x, R x → ∃ y, IsMin r h R y ∧ ∀ a, y a ≤ x a := by
  have fin : {x | IsMin r h R x}.Finite := ((low_finite n).image fun G => ptT r h (tabOf G)).subset fun x m => by
    obtain ⟨G, low, e⟩ := minimal_low r h hR m
    exact ⟨G, low, e.symm⟩
  refine ⟨fin, fun x hx => ?_⟩
  -- among the finitely many low copies below x take a minimal one
  let S : Set (Fin n → (plus r h).Iter ℕ) := {y | R y ∧ (∀ a, y a ≤ x a) ∧ ∃ G, Low n G ∧ y = ptT r h (tabOf G)}
  have fS : S.Finite := ((low_finite n).image fun G => ptT r h (tabOf G)).subset fun y m => by
    obtain ⟨G, low, e⟩ := m.2.2
    exact ⟨G, low, e.symm⟩
  obtain ⟨G, low, -, s, le⟩ := press r h x
  obtain ⟨y, hy⟩ := fS.exists_minimal ⟨_, hR _ _ s hx, le, G, low, rfl⟩
  refine ⟨y, ⟨hy.prop.1, fun z hz l => ?_⟩, hy.prop.2.1⟩
  obtain ⟨G', low', -, s', le'⟩ := press r h z
  have m : ptT r h (tabOf G') ∈ S := ⟨hR _ _ s' hz, fun a => (le' a).trans ((l a).trans (hy.prop.2.1 a)), G', low', rfl⟩
  have := hy.le_of_le m fun a => (le' a).trans (l a)
  exact funext fun a => le_antisymm (l a) ((this a).trans (le' a))

/-! ### The number of seeds -/

/-- **n points may need n seeds**: a copy of the first n seeds along J needs n elements in J. -/
theorem seeds_needed {J : Type w} [LinearOrder J] (n : ℕ) (y : Fin n → (plus r h).Iter J)
    (S : Same r h r h (fun a : Fin n => (plus r h).seed a) y) : ∃ c : Fin n → J, StrictMono c := by
  have ex (a : Fin n) : ∃ j, y a = (plus r h).seed j := by
    have c : Closed r h (y a) := (S (.closed a)).mp ((closed_iff r h _).mpr (.inr (.inr ⟨a, rfl⟩)))
    have sd (a : Fin n) : (plus r h).seed a = pt r h [(some a, [])] := (pt_seed r h a).symm
    rcases (closed_iff r h _).mp c with e | e | e
    · -- 0 + 0 = 0, but not so for a seed
      have : iadd r h (y a) (y a) = y a := by rw [e, iadd_pt]; rfl
      have : iadd r h ((plus r h).seed a) ((plus r h).seed a) = (plus r h).seed a := (S (.sum a a a)).mpr this
      rw [sd, iadd_pt] at this
      obtain ⟨s, g, e⟩ := sample_eq r h _ _ {a} this
      have e : term s (some a, []) + (term s (some a, []) + 0) = term s (some a, []) + 0 := e
      have := add_left_cancel e
      rw [add_zero, term_seed] at this
      exact absurd this (g.1 a (Finset.mem_singleton_self a)).limit.bot_lt.ne'
    · have := (S (.one a)).mpr e
      have : (plus r h).seed a = pt r h [(none, [])] := this
      rw [sd] at this
      obtain ⟨s, g, e⟩ := sample_eq r h _ _ {a} this
      have e : term s (some a, []) + 0 = term s ((none, []) : Nm (Fin n)) + 0 := e
      rw [add_zero, add_zero, term_seed] at e
      have l := omega0_le_of_isSuccLimit (g.1 a (Finset.mem_singleton_self a)).limit
      rw [e, show term s ((none, []) : Nm (Fin n)) = 1 by simp [term, val]] at l
      exact absurd one_lt_omega0 (not_lt.mpr l)
    · exact e
  choose c hc using ex
  refine ⟨c, fun a b l => ?_⟩
  have : y a < y b := (S (.lt a b)).mp ((plus r h).seed_strict l)
  rw [hc, hc] at this
  exact (plus r h).seed_strict.lt_iff_lt.mp this

/-! ### Recovery without sums -/

/-- A product with ω^(ω^j) is not a natural number other than 0. -/
theorem imul_ne_nt (j k : ℕ) (hk : 1 ≤ k) (p : (plus r h).Iter I) : imul r h j p ≠ nt r h k := by
  intro e
  obtain ⟨L, rfl⟩ := all_named r h p
  obtain ⟨s, m1, m2⟩ := (plus r h).ae_ne (AE.inter (imul_ev r h j L) (nm_ev r h (List.replicate k ((none, []) : Nm I))))
  have m1 : ((plus r h).nm (imul r h j (pt r h L)) s : Ordinal.{u}) = ev s L * ω ^ W j := m1
  have m2 : ((plus r h).nm (nt r h k) s : Ordinal.{u}) = ev s (List.replicate k ((none, []) : Nm I)) := m2
  rw [e, m2, ev_nt] at m1
  have z : ev s L ≠ 0 := fun z => by
    rw [z, zero_mul] at m1
    have : k = 0 := by exact_mod_cast m1
    omega
  have w : ω ≤ (ω : Ordinal.{u}) ^ W j := by
    conv_lhs => rw [← opow_one ω]
    exact opow_le_opow_right omega0_pos (Order.one_le_iff_pos.mpr (W_pos j))
  exact absurd (natCast_lt_omega0 k) (not_lt.mpr (m1 ▸ w.trans (Ordinal.le_mul_right _ (pos_iff_ne_zero.mpr z))))

/-- **Sums are needed for recovery**: a map that keeps the order, the maps `imul j`, 1, the closed points and every seed, and is
not a shift. It moves the natural numbers from 2 on up by one. -/
theorem sums_needed (I : Type v) [LinearOrder I] : ∃ g : (plus r h).Iter I → (plus r h).Iter I, StrictMono g ∧
    (∀ j p, g (imul r h j p) = imul r h j (g p)) ∧ g (pt r h [(none, [])]) = pt r h [(none, [])] ∧
    (∀ i, g ((plus r h).seed i) = (plus r h).seed i) ∧ (∀ p, Closed r h p → Closed r h (g p)) ∧
    ∀ (σ : I → I) (hσ : StrictMono σ), g ≠ (plus r h).ext hσ := by
  classical
  let N (p : (plus r h).Iter I) : Prop := ∃ k, 2 ≤ k ∧ p = nt r h k
  let g : (plus r h).Iter I → (plus r h).Iter I := fun p => if N p then iadd r h p (nt r h 1) else p
  have g1 {k : ℕ} (hk : 2 ≤ k) : g (nt r h k) = nt r h (k+1) := by
    have : N (nt r h k) := ⟨k, hk, rfl⟩
    simp only [g, this, if_true, nt_add]
  have g2 {p} (hp : ¬ N p) : g p = p := if_neg hp
  have cl {p : (plus r h).Iter I} (c : Closed r h p) : ¬ N p := by
    rintro ⟨k, hk, rfl⟩
    have := (nt_closed r h k).mp c; omega
  refine ⟨g, fun p q l => ?_, fun j p => ?_, g2 (cl (closed_base r h none)), fun i => g2 (cl ?_), fun p c => by rw [g2 (cl c)]; exact c, ?_⟩
  · by_cases hp : N p <;> by_cases hq : N q
    · obtain ⟨k, hk, rfl⟩ := hp
      obtain ⟨m, hm, rfl⟩ := hq
      rw [g1 hk, g1 hm]
      have := (nt_lt r h).mp l
      exact (nt_lt r h).mpr (by omega)
    · obtain ⟨k, hk, rfl⟩ := hp
      rw [g1 hk, g2 hq]
      exact (nt_succ r h l).lt_of_ne fun e => hq ⟨k+1, by omega, e.symm⟩
    · obtain ⟨m, hm, rfl⟩ := hq
      rw [g1 hm, g2 hp]
      exact l.trans ((nt_lt r h).mpr (by omega))
    · rw [g2 hp, g2 hq]; exact l
  · rw [g2 (p := imul r h j p) (by rintro ⟨k, hk, e⟩; exact imul_ne_nt r h j k (by omega) p e)]
    by_cases hp : N p
    · obtain ⟨k, hk, rfl⟩ := hp
      rw [g1 hk]
      have dn (k : ℕ) : Down nlt (List.replicate k ((none, []) : Nm I)) := List.pairwise_replicate.mpr (.inr rfl)
      have hd (k : ℕ) : imul r h j (nt r h (k+1)) = pt r h [((none, [] ++ [j]) : Nm I)] :=
        imul_head r h j none [] (List.replicate k (none, [])) (dn (k+1))
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [hd, hd]
    · rw [g2 hp]
  · rw [← pt_seed]; exact closed_base r h (some i)
  · intro σ hσ e
    have e := congrFun e (nt r h 2)
    rw [g1 le_rfl, nt, nt, ext_name] at e
    have : (nt r h 3 : (plus r h).Iter I) = nt r h 2 := e
    rw [nt_inj] at this
    omega

end

end LogicUnity.CrossRepo.MainMeasPat
