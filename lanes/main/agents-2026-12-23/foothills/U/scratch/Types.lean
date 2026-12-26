import Mathlib.Tactic
import Mathlib.ModelTheory.Semantics

/-!
# First-order types of ordered structures with one more relation

A foothill (region U, lane F, 26 December 2026). Order 1 only; nothing on orders 2 and 3, on labelled patterns, or on the systems E and I.

A `Str` is a set with two binary relations `lt` and `r`. `Eqv A B n s`: from the finite partial map `s` one can go back and forth `n` times.

* `eqv_iff`: `Eqv` is equality of types, and there are finitely many types for each `n` (`Tp`).
* `eqv_gsum`, `eqv_add`, `eqv_om`, `eqv_rt`: sums over any index order, `A + B`, `ω` copies of `A`, and "one new point that reaches
  all of `A`" respect `Eqv`.
* `Cl n`: the finite monoid of types of depth `n`, with `w` for `ω` copies and `w (x * y) = x * w (y * x)`.
* `realize_iff`: structures with the same type of depth `n` satisfy the same sentences of quantifier depth at most `n`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsTypes

universe u

/-- A set with two binary relations. -/
structure Str where
  C : Type u
  lt : C → C → Prop
  r : C → C → Prop

variable {A B A' B' D : Str.{u}}

/-- Back and forth, `n` times, from the partial map `s`. -/
def Eqv (A B : Str.{u}) : ℕ → Set (A.C × B.C) → Prop
  | 0, s => ∀ p ∈ s, ∀ q ∈ s, (p.1 = q.1 ↔ p.2 = q.2) ∧ (A.lt p.1 q.1 ↔ B.lt p.2 q.2) ∧ (A.r p.1 q.1 ↔ B.r p.2 q.2)
  | n + 1, s => (∀ a, ∃ b, Eqv A B n (insert (a, b) s)) ∧ ∀ b, ∃ a, Eqv A B n (insert (a, b) s)

theorem Eqv.sub : ∀ {n : ℕ} {s t : Set (A.C × B.C)}, Eqv A B n t → s ⊆ t → Eqv A B n s
  | 0, _, _, h, l => fun p hp q hq => h p (l hp) q (l hq)
  | _ + 1, _, _, h, l => ⟨fun a => (h.1 a).imp fun _ k => k.sub (Set.insert_subset_insert l),
      fun b => (h.2 b).imp fun _ k => k.sub (Set.insert_subset_insert l)⟩

theorem Eqv.down : ∀ {n : ℕ} {s : Set (A.C × B.C)}, Eqv A B (n + 1) s → Eqv A B n s
  | 0, _, h => fun p hp q hq => by
      obtain ⟨b, k⟩ := h.1 p.1
      exact k p (Set.mem_insert_of_mem _ hp) q (Set.mem_insert_of_mem _ hq)
  | _ + 1, _, h => ⟨fun a => (h.1 a).imp fun _ k => k.down, fun b => (h.2 b).imp fun _ k => k.down⟩

/-- Types of depth `n` of `k` points. -/
def Tp : ℕ → ℕ → Type
  | 0, k => Fin k → Fin k → Prop × Prop × Prop
  | n + 1, k => Set (Tp n (k + 1))

theorem fin_tp : ∀ n k, Finite (Tp n k)
  | 0, k => inferInstanceAs (Finite (Fin k → Fin k → Prop × Prop × Prop))
  | n + 1, k => by have := fin_tp n (k + 1); exact inferInstanceAs (Finite (Set (Tp n (k + 1))))

def tp (A : Str.{u}) : ∀ (n : ℕ) {k : ℕ}, (Fin k → A.C) → Tp n k
  | 0, _, z => fun i j => (z i = z j, A.lt (z i) (z j), A.r (z i) (z j))
  | n + 1, _, z => {t | ∃ a, t = tp A n (Fin.snoc z a : Fin (_ + 1) → A.C)}

theorem range_snoc {k : ℕ} (z : Fin k → A.C) (w : Fin k → B.C) (a : A.C) (b : B.C) :
    Set.range (fun i => ((Fin.snoc z a : Fin (k + 1) → A.C) i, (Fin.snoc w b : Fin (k + 1) → B.C) i)) = insert (a, b) (Set.range fun i => (z i, w i)) := by
  ext p; constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · right; exact ⟨j, by simp⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last k, by simp⟩
    · exact ⟨j.castSucc, by simp⟩

/-- Back and forth is equality of types. -/
theorem eqv_iff : ∀ (n : ℕ) {k : ℕ} (z : Fin k → A.C) (w : Fin k → B.C), Eqv A B n (Set.range fun i => (z i, w i)) ↔ tp A n z = tp B n w
  | 0, k, z, w => by
      constructor
      · intro h; funext i j
        obtain ⟨h1, h2, h3⟩ := h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        exact Prod.ext (propext h1) (Prod.ext (propext h2) (propext h3))
      · rintro h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
        have := congrFun (congrFun h i) j
        simp only [tp, Prod.mk.injEq] at this
        exact ⟨this.1.to_iff, this.2.1.to_iff, this.2.2.to_iff⟩
  | n + 1, k, z, w => by
      have ih := fun a b => (range_snoc z w a b ▸ eqv_iff n (Fin.snoc z a : Fin (k + 1) → A.C) (Fin.snoc w b : Fin (k + 1) → B.C))
      constructor
      · intro h; refine Set.ext (α := Tp n (k + 1)) fun t => ?_; constructor
        · rintro ⟨a, rfl⟩; obtain ⟨b, hb⟩ := h.1 a; exact ⟨b, (ih a b).1 hb⟩
        · rintro ⟨b, rfl⟩; obtain ⟨a, ha⟩ := h.2 b; exact ⟨a, ((ih a b).1 ha).symm⟩
      · intro h
        refine ⟨fun a => ?_, fun b => ?_⟩
        · have : ∃ b, tp A n (Fin.snoc z a : Fin (k + 1) → A.C) = tp B n (Fin.snoc w b : Fin (k + 1) → B.C) := (Set.ext_iff (α := Tp n (k + 1)).1 h _).1 ⟨a, rfl⟩
          obtain ⟨b, hb⟩ := this; exact ⟨b, (ih a b).2 hb⟩
        · have : ∃ a, tp B n (Fin.snoc w b : Fin (k + 1) → B.C) = tp A n (Fin.snoc z a : Fin (k + 1) → A.C) := (Set.ext_iff (α := Tp n (k + 1)).1 h _).2 ⟨b, rfl⟩
          obtain ⟨a, ha⟩ := this; exact ⟨a, (ih a b).2 ha.symm⟩

/-- The same type of depth `n`. -/
def Same (n : ℕ) (A B : Str.{u}) : Prop := Eqv A B n ∅

theorem same_iff {n : ℕ} : Same n A B ↔ tp A n Fin.elim0 = tp B n Fin.elim0 := by
  rw [← eqv_iff, Same]; simp

/-! ### Isomorphic structures -/

structure Iso (A B : Str.{u}) where
  f : A.C → B.C
  g : B.C → A.C
  gf : ∀ x, g (f x) = x
  fg : ∀ x, f (g x) = x
  lt : ∀ x y, A.lt x y ↔ B.lt (f x) (f y)
  r : ∀ x y, A.r x y ↔ B.r (f x) (f y)

theorem Iso.eqv (i : Iso A B) : ∀ (n : ℕ) (s : Set (A.C × B.C)), (∀ p ∈ s, i.f p.1 = p.2) → Eqv A B n s
  | 0, s, h => fun p hp q hq => by rw [← h p hp, ← h q hq]; exact ⟨(Function.LeftInverse.injective i.gf).eq_iff.symm, i.lt _ _, i.r _ _⟩
  | n + 1, s, h => ⟨fun a => ⟨i.f a, i.eqv n _ (by rintro p (rfl | hp); exacts [rfl, h p hp])⟩,
      fun b => ⟨i.g b, i.eqv n _ (by rintro p (rfl | hp); exacts [i.fg b, h p hp])⟩⟩

theorem Iso.same (i : Iso A B) (n : ℕ) : Same n A B := i.eqv n ∅ (by simp)

/-! ### Sums -/

/-- The sum over an index order; no relation `r` between different summands. -/
def gsum {I : Type} (l : I → I → Prop) (F : I → Str.{u}) : Str.{u} where
  C := Σ i, (F i).C
  lt x y := l x.1 y.1 ∨ ∃ h : x.1 = y.1, (F y.1).lt (h ▸ x.2) y.2
  r x y := ∃ h : x.1 = y.1, (F y.1).r (h ▸ x.2) y.2

/-- **Sums respect types.** -/
theorem eqv_gsum {I : Type} {l : I → I → Prop} (hl : ∀ i, ¬ l i i) {F G : I → Str.{u}} : ∀ (n : ℕ) (s : ∀ i, Set ((F i).C × (G i).C)), (∀ i, Eqv (F i) (G i) n (s i)) →
    Eqv (gsum l F) (gsum l G) n {p | ∃ i, ∃ q ∈ s i, p = (⟨i, q.1⟩, ⟨i, q.2⟩)}
  | 0, s, h => by
      rintro _ ⟨i, p, hp, rfl⟩ _ ⟨j, q, hq, rfl⟩
      by_cases e : i = j
      · subst e
        obtain ⟨h1, h2, h3⟩ := h i p hp q hq
        refine ⟨by change (⟨i, p.1⟩ : Σ i, (F i).C) = ⟨i, q.1⟩ ↔ (⟨i, p.2⟩ : Σ i, (G i).C) = ⟨i, q.2⟩; simpa using h1, ?_, ?_⟩
        · simp [gsum, hl, h2]
        · simp [gsum, h3]
      · simp [gsum, e]
  | n + 1, s, h => by
      classical
      have key : ∀ i a b, Eqv (F i) (G i) n (insert (a, b) (s i)) → Eqv (gsum l F) (gsum l G) n (insert (⟨i, a⟩, ⟨i, b⟩) {p | ∃ i, ∃ q ∈ s i, p = (⟨i, q.1⟩, ⟨i, q.2⟩)}) := by
        intro i a b k
        refine (eqv_gsum hl n (fun j => {q | q ∈ s j ∨ ∃ h : j = i, q = h ▸ (a, b)}) fun j => ?_).sub ?_
        · by_cases e : j = i
          · subst e; exact k.sub (by rintro q (hq | ⟨_, rfl⟩); exacts [.inr hq, .inl rfl])
          · exact (h j).down.sub (by rintro q (hq | ⟨e', _⟩); exacts [hq, (e e').elim])
        · rintro p (rfl | ⟨j, q, hq, rfl⟩)
          · exact ⟨i, (a, b), .inr ⟨rfl, rfl⟩, rfl⟩
          · exact ⟨j, q, .inl hq, rfl⟩
      refine ⟨fun ⟨i, a⟩ => ?_, fun ⟨i, b⟩ => ?_⟩
      · obtain ⟨b, k⟩ := (h i).1 a; exact ⟨⟨i, b⟩, key i a b k⟩
      · obtain ⟨a, k⟩ := (h i).2 b; exact ⟨⟨i, a⟩, key i a b k⟩

theorem same_gsum {I : Type} {l : I → I → Prop} (hl : ∀ i, ¬ l i i) {F G : I → Str.{u}} {n : ℕ} (h : ∀ i, Same n (F i) (G i)) : Same n (gsum l F) (gsum l G) :=
  (eqv_gsum hl n (fun _ => ∅) h).sub (by simp)

/-- `A` followed by `B`. -/
def add (A B : Str.{u}) : Str.{u} where
  C := A.C ⊕ B.C
  lt := Sum.Lex A.lt B.lt
  r := Sum.LiftRel A.r B.r

/-- `ω` copies. -/
def om (A : Str.{u}) : Str.{u} := gsum (· < · : ℕ → ℕ → Prop) fun _ => A

/-- One new point that reaches all of `A`. -/
def rt (A : Str.{u}) : Str.{u} where
  C := Option A.C
  lt x y := ∃ b, y = some b ∧ ∀ a, x = some a → A.lt a b
  r x y := ∀ a, x = some a → ∃ b, y = some b ∧ A.r a b

theorem eqv_add : ∀ (n : ℕ) (s : Set (A.C × A'.C)) (t : Set (B.C × B'.C)), Eqv A A' n s → Eqv B B' n t →
    Eqv (add A B) (add A' B') n ((fun p => (.inl p.1, .inl p.2)) '' s ∪ (fun p => (.inr p.1, .inr p.2)) '' t)
  | 0, s, t, h, k => by
      rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · simpa [add] using h p hp q hq
      · simp [add]
      · simp [add]
      · simpa [add] using k p hp q hq
  | n + 1, s, t, h, k => by
      refine ⟨?_, ?_⟩
      · rintro (a | a)
        · obtain ⟨b, hb⟩ := h.1 a
          exact ⟨.inl b, (eqv_add n _ t hb k.down).sub (by rw [Set.image_insert_eq, Set.insert_union])⟩
        · obtain ⟨b, hb⟩ := k.1 a
          exact ⟨.inr b, (eqv_add n s _ h.down hb).sub (by rw [Set.image_insert_eq, Set.union_insert])⟩
      · rintro (b | b)
        · obtain ⟨a, ha⟩ := h.2 b
          exact ⟨.inl a, (eqv_add n _ t ha k.down).sub (by rw [Set.image_insert_eq, Set.insert_union])⟩
        · obtain ⟨a, ha⟩ := k.2 b
          exact ⟨.inr a, (eqv_add n s _ h.down ha).sub (by rw [Set.image_insert_eq, Set.union_insert])⟩

theorem same_add {n : ℕ} (h : Same n A A') (k : Same n B B') : Same n (add A B) (add A' B') := (eqv_add n ∅ ∅ h k).sub (by simp)

theorem same_om {n : ℕ} (h : Same n A A') : Same n (om A) (om A') := same_gsum (fun i => lt_irrefl i) fun _ => h

theorem eqv_rt : ∀ (n : ℕ) (s : Set (A.C × A'.C)), Eqv A A' n s → Eqv (rt A) (rt A') n (insert (none, none) ((fun p => (some p.1, some p.2)) '' s))
  | 0, s, h => by
      rintro _ (rfl | ⟨p, hp, rfl⟩) _ (rfl | ⟨q, hq, rfl⟩)
      · simp [rt]
      · simp [rt]
      · simp [rt]
      · simpa [rt] using h p hp q hq
  | n + 1, s, h => by
      refine ⟨?_, ?_⟩
      · rintro (_ | a)
        · exact ⟨none, (eqv_rt n s h.down).sub (by rintro p (rfl | hp); exacts [.inl rfl, hp])⟩
        · obtain ⟨b, hb⟩ := h.1 a
          exact ⟨some b, (eqv_rt n _ hb).sub (by rintro p (rfl | rfl | ⟨q, hq, rfl⟩); exacts [.inr ⟨(a, b), .inl rfl, rfl⟩, .inl rfl, .inr ⟨q, .inr hq, rfl⟩])⟩
      · rintro (_ | b)
        · exact ⟨none, (eqv_rt n s h.down).sub (by rintro p (rfl | hp); exacts [.inl rfl, hp])⟩
        · obtain ⟨a, ha⟩ := h.2 b
          exact ⟨some a, (eqv_rt n _ ha).sub (by rintro p (rfl | rfl | ⟨q, hq, rfl⟩); exacts [.inr ⟨(a, b), .inl rfl, rfl⟩, .inl rfl, .inr ⟨q, .inr hq, rfl⟩])⟩

theorem same_rt {n : ℕ} (h : Same n A A') : Same n (rt A) (rt A') := (eqv_rt n ∅ h).sub (by simp)

def Iso.refl (A : Str.{u}) : Iso A A := ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

def Iso.symm (i : Iso A B) : Iso B A := ⟨i.g, i.f, i.fg, i.gf, fun x y => by rw [i.lt, i.fg, i.fg], fun x y => by rw [i.r, i.fg, i.fg]⟩

def Iso.trans (i : Iso A B) (j : Iso B D) : Iso A D :=
  ⟨j.f ∘ i.f, i.g ∘ j.g, fun x => by simp [j.gf, i.gf], fun x => by simp [j.fg, i.fg], fun x y => (i.lt x y).trans (j.lt _ _), fun x y => (i.r x y).trans (j.r _ _)⟩

noncomputable def Iso.ofBij (f : A.C → B.C) (hf : Function.Bijective f) (lt : ∀ x y, A.lt x y ↔ B.lt (f x) (f y)) (r : ∀ x y, A.r x y ↔ B.r (f x) (f y)) : Iso A B :=
  ⟨f, (Equiv.ofBijective f hf).symm, (Equiv.ofBijective f hf).left_inv, (Equiv.ofBijective f hf).right_inv, lt, r⟩

def isoAdd (i : Iso A A') (j : Iso B B') : Iso (add A B) (add A' B') where
  f := Sum.map i.f j.f
  g := Sum.map i.g j.g
  gf := by rintro (x | x); exacts [congrArg Sum.inl (i.gf x), congrArg Sum.inr (j.gf x)]
  fg := by rintro (x | x); exacts [congrArg Sum.inl (i.fg x), congrArg Sum.inr (j.fg x)]
  lt := by rintro (x | x) (y | y) <;> simp [add, i.lt, j.lt]
  r := by rintro (x | x) (y | y) <;> simp [add, i.r, j.r]

def isoRt (i : Iso A B) : Iso (rt A) (rt B) where
  f := Option.map i.f
  g := Option.map i.g
  gf := by rintro (_ | x); exacts [rfl, congrArg some (i.gf x)]
  fg := by rintro (_ | x); exacts [rfl, congrArg some (i.fg x)]
  lt := by rintro (_ | x) (_ | y) <;> simp [rt, i.lt]
  r := by rintro (_ | x) (_ | y) <;> simp [rt, i.r]

def isoGsum {I : Type} {l : I → I → Prop} {F G : I → Str.{u}} (i : ∀ k, Iso (F k) (G k)) : Iso (gsum l F) (gsum l G) where
  f := fun x => ⟨x.1, (i x.1).f x.2⟩
  g := fun x => ⟨x.1, (i x.1).g x.2⟩
  gf := by rintro ⟨k, x⟩; simp [(i k).gf]
  fg := by rintro ⟨k, x⟩; simp [(i k).fg]
  lt := by
    rintro ⟨k, x⟩ ⟨m, y⟩
    by_cases e : k = m
    · subst e; simp [gsum, (i k).lt x]
    · simp [gsum, e]
  r := by
    rintro ⟨k, x⟩ ⟨m, y⟩
    by_cases e : k = m
    · subst e; simp [gsum, (i k).r x]
    · simp [gsum, e]

/-! ### The finite monoid of types -/

def setoid (n : ℕ) : Setoid Str.{u} where
  r := Same n
  iseqv := ⟨fun _ => same_iff.2 rfl, fun h => same_iff.2 (same_iff.1 h).symm, fun h k => same_iff.2 ((same_iff.1 h).trans (same_iff.1 k))⟩

/-- Types of depth `n`. -/
def Cl (n : ℕ) : Type _ := Quotient (setoid.{u} n)

def cl (n : ℕ) (A : Str.{u}) : Cl n := Quotient.mk (setoid n) A

theorem cl_eq {n : ℕ} : cl n A = cl n B ↔ Same n A B := Quotient.eq (r := setoid n)

instance (n : ℕ) : Finite (Cl.{u} n) := by
  have := fin_tp n 0
  refine Finite.of_injective (Quotient.lift (s := setoid.{u} n) (fun A => tp A n Fin.elim0) fun _ _ h => same_iff.1 h) ?_
  rintro ⟨A⟩ ⟨B⟩ h
  exact Quotient.sound (s := setoid n) (same_iff.2 h)

theorem Iso.cl {n : ℕ} (i : Iso A B) : cl n A = cl n B := cl_eq.2 (i.same n)

def nil : Str.{u} := ⟨PEmpty, fun _ _ => False, fun _ _ => False⟩

def assoc (A B D : Str.{u}) : Iso (add (add A B) D) (add A (add B D)) where
  f := fun | .inl (.inl a) => .inl a | .inl (.inr b) => .inr (.inl b) | .inr d => .inr (.inr d)
  g := fun | .inl a => .inl (.inl a) | .inr (.inl b) => .inl (.inr b) | .inr (.inr d) => .inr d
  gf := by rintro ((x | x) | x) <;> rfl
  fg := by rintro (x | (x | x)) <;> rfl
  lt := by rintro ((x | x) | x) ((y | y) | y) <;> simp [add]
  r := by rintro ((x | x) | x) ((y | y) | y) <;> simp [add]

def nilAdd (A : Str.{u}) : Iso (add nil A) A where
  f := fun | .inl a => a.elim | .inr b => b
  g := .inr
  gf := by rintro (x | x); exacts [x.elim, rfl]
  fg := fun _ => rfl
  lt := by rintro (x | x) (y | y); exacts [x.elim, x.elim, y.elim, by simp [add]]
  r := by rintro (x | x) (y | y); exacts [x.elim, x.elim, y.elim, by simp [add]]

def addNil (A : Str.{u}) : Iso (add A nil) A where
  f := fun | .inl a => a | .inr b => b.elim
  g := .inl
  gf := by rintro (x | x); exacts [rfl, x.elim]
  fg := fun _ => rfl
  lt := by rintro (x | x) (y | y); exacts [by simp [add], y.elim, x.elim, x.elim]
  r := by rintro (x | x) (y | y); exacts [by simp [add], y.elim, x.elim, x.elim]

/-- `ω` copies of `A + B` are `A` and then `ω` copies of `B + A`. -/
def omShift (A B : Str.{u}) : Iso (om (add A B)) (add A (om (add B A))) where
  f := fun | ⟨0, .inl a⟩ => .inl a | ⟨n + 1, .inl a⟩ => .inr ⟨n, .inr a⟩ | ⟨n, .inr b⟩ => .inr ⟨n, .inl b⟩
  g := fun | .inl a => ⟨0, .inl a⟩ | .inr ⟨n, .inr a⟩ => ⟨n + 1, .inl a⟩ | .inr ⟨n, .inl b⟩ => ⟨n, .inr b⟩
  gf := by rintro ⟨_ | n, a | b⟩ <;> rfl
  fg := by rintro (a | ⟨_ | n, b | a⟩) <;> rfl
  lt := by
    rintro ⟨_ | n, a | b⟩ ⟨_ | m, c | d⟩ <;> simp [add, om, gsum] <;> grind
  r := by
    rintro ⟨_ | n, a | b⟩ ⟨_ | m, c | d⟩ <;> simp [add, om, gsum]

noncomputable instance (n : ℕ) : Monoid (Cl.{u} n) where
  mul := Quotient.map₂ (sa := setoid n) (sb := setoid n) (sc := setoid n) add fun _ _ h _ _ k => same_add h k
  one := cl n nil
  mul_assoc := by rintro ⟨A⟩ ⟨B⟩ ⟨D⟩; exact cl_eq.2 ((assoc A B D).same n)
  one_mul := by rintro ⟨A⟩; exact cl_eq.2 ((nilAdd A).same n)
  mul_one := by rintro ⟨A⟩; exact cl_eq.2 ((addNil A).same n)

def w (n : ℕ) : Cl.{u} n → Cl.{u} n := Quotient.map (sa := setoid n) (sb := setoid n) om fun _ _ h => same_om h

theorem cl_add (n : ℕ) (A B : Str.{u}) : cl n (add A B) = cl n A * cl n B := rfl
theorem cl_om (n : ℕ) (A : Str.{u}) : cl n (om A) = w n (cl n A) := rfl

theorem w_mul (n : ℕ) (x y : Cl.{u} n) : w n (x * y) = x * w n (y * x) := by
  obtain ⟨A⟩ := x; obtain ⟨B⟩ := y; exact cl_eq.2 ((omShift A B).same n)

/-! ### Sentences -/

open FirstOrder

/-- The language with two binary relations, `true` for `lt` and `false` for `r`. -/
def L2 : Language := ⟨fun _ => Empty, fun n => {_b : Bool // n = 2}⟩

instance (A : Str.{u}) : L2.Structure A.C where
  funMap f := f.elim
  RelMap {n} R x := if R.1 then A.lt (x ⟨0, by have := R.2; omega⟩) (x ⟨1, by have := R.2; omega⟩) else A.r (x ⟨0, by have := R.2; omega⟩) (x ⟨1, by have := R.2; omega⟩)

/-- The quantifier depth. -/
def depth : ∀ {k : ℕ}, L2.BoundedFormula Empty k → ℕ
  | _, .falsum => 0
  | _, .equal _ _ => 0
  | _, .rel _ _ => 0
  | _, .imp f g => max (depth f) (depth g)
  | _, .all f => depth f + 1

theorem tm {k : ℕ} (t : L2.Term (Empty ⊕ Fin k)) : ∃ i : Fin k, t = .var (.inr i) := by
  cases t with
  | var x => rcases x with x | i; exacts [x.elim, ⟨i, rfl⟩]
  | func f _ => exact f.elim

theorem Eqv.le {n m : ℕ} (l : m ≤ n) {s : Set (A.C × B.C)} (h : Eqv A B n s) : Eqv A B m s := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih h.down

theorem realize_iff : ∀ {k : ℕ} (φ : L2.BoundedFormula Empty k) (z : Fin k → A.C) (v : Fin k → B.C), Eqv A B (depth φ) (Set.range fun i => (z i, v i)) →
    (φ.Realize (default : Empty → A.C) z ↔ φ.Realize (default : Empty → B.C) v)
  | _, .falsum, _, _, _ => Iff.rfl
  | _, .equal t₁ t₂, z, v, h => by
      obtain ⟨i, rfl⟩ := tm t₁; obtain ⟨j, rfl⟩ := tm t₂
      exact (h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩).1
  | _, .rel (l := l) ⟨b, hb⟩ ts, z, v, h => by
      subst hb
      obtain ⟨i, hi⟩ := tm (ts 0); obtain ⟨j, hj⟩ := tm (ts 1)
      obtain ⟨-, h2, h3⟩ := h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      simp only [Language.BoundedFormula.Realize, Language.Structure.RelMap]
      cases b
      · simpa [hi, hj] using h3
      · simpa [hi, hj] using h2
  | _, .imp f g, z, v, h => imp_congr (realize_iff f z v (h.le (le_max_left _ _))) (realize_iff g z v (h.le (le_max_right _ _)))
  | k, .all f, z, v, h => by
      constructor
      · intro H b; obtain ⟨a, ha⟩ := h.2 b
        exact (realize_iff f _ _ (by rw [range_snoc]; exact ha)).1 (H a)
      · intro H a; obtain ⟨b, hb⟩ := h.1 a
        exact (realize_iff f _ _ (by rw [range_snoc]; exact hb)).2 (H b)

/-- Structures with the same type of depth `n` satisfy the same sentences of depth at most `n`. -/
theorem sentence_iff {n : ℕ} (h : Same n A B) (φ : L2.Sentence) (hφ : depth φ ≤ n) : A.C ⊨ φ ↔ B.C ⊨ φ := by
  have := realize_iff φ (default : Fin 0 → A.C) (default : Fin 0 → B.C) ((h.le hφ).sub (by simp))
  exact this

#print axioms sentence_iff
#print axioms w_mul
end LogicUnity.CrossRepo.RoadFoothillsTypes
