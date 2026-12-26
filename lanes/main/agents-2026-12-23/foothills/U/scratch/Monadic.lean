import LogicUnity.CrossRepo.RoadFoothillsFamily

/-!
# Quantifiers over sets: a finite check decides the monadic sentences of depth `n` in `(ε₀, <, ≤₁)`

A foothill (region U, lane F, 26 December 2026). Order 1 only, over the order alone; nothing on orders 2 and 3, on labelled patterns, or
on the systems E and I.

`MF k` are the monadic second-order formulas in `<` and `r` with `k` free variables. All variables are sets of points; a point is a set with one element
(`sing`), and `exP` is the quantifier over points. `mtp A n z` is the type of depth `n` of a `k`-tuple `z` of sets.

* `mtp_iso`, `mtp_gsum`, `mtp_add`, `mtp_rt`: isomorphisms, sums over any index order, `A + B`, and "one new point that reaches all" respect these types.
  A set in a sum is the family of its parts, and one answers part by part; Ramsey's theorem is not used.
* `real_iff`: tuples with the same type of depth `n` satisfy the same formulas of depth `≤ n`.
* `real_tr`, `dep_tr`: first-order formulas are among them, with the same depth.
* `monadic`: these types form a `Cong`. `sentences`, `certificate`: **the statements of `RoadFoothillsTower` and `RoadFoothillsCertificate` hold for sentences
  with quantifiers over sets.**

Not in Lean: that the operations on types and the finite data at each step of the tower can be computed.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsMonadic
open Ordinal hiding add
open Set RoadFoothillsRule RoadFoothillsTypes RoadFoothillsTower RoadFoothillsFamily RoadFoothillBase.Jump
open RoadFoothillsCertificate (tower tower_succ tower_lt tower_mono upto)

universe u
variable {A B A' B' : Str.{u}}

/-! ### Atoms -/

def Emp {α : Type u} (X : Set α) : Prop := ∀ x, x ∉ X
def Sing {α : Type u} (X : Set α) : Prop := ∃ a, ∀ x, x ∈ X ↔ x = a
/-- Some point of `X` is before some point of `Y`; for points this is `<`. -/
def Lt (A : Str.{u}) (X Y : Set A.C) : Prop := ∃ x ∈ X, ∃ y ∈ Y, A.lt x y
/-- Some point of `X` reaches some point of `Y`; for points this is `r`. -/
def Re (A : Str.{u}) (X Y : Set A.C) : Prop := ∃ x ∈ X, ∃ y ∈ Y, A.r x y

/-! ### Types -/

/-- Possible types of depth `n` of `k`-tuples of sets. -/
def MTp : ℕ → ℕ → Type
  | 0, k => Fin k → Fin k → Prop × Prop × Prop × Prop × Prop
  | n + 1, k => Set (MTp n (k + 1))

theorem fin_mtp : ∀ n k, Finite (MTp n k)
  | 0, k => inferInstanceAs (Finite (Fin k → Fin k → Prop × Prop × Prop × Prop × Prop))
  | n + 1, k => by have := fin_mtp n (k + 1); exact inferInstanceAs (Finite (Set (MTp n (k + 1))))

abbrev Tup (A : Str.{u}) (k : ℕ) := Fin k → Set A.C
def ext {k : ℕ} (z : Tup A k) (X : Set A.C) : Tup A (k + 1) := Fin.snoc (α := fun _ => Set A.C) z X

@[simp] theorem ext_last {k : ℕ} (z : Tup A k) (X : Set A.C) : ext z X (Fin.last k) = X := Fin.snoc_last ..
@[simp] theorem ext_cast {k : ℕ} (z : Tup A k) (X : Set A.C) (i : Fin k) : ext z X i.castSucc = z i := Fin.snoc_castSucc ..

def mtp (A : Str.{u}) : ∀ (n : ℕ) {k : ℕ}, Tup A k → MTp n k
  | 0, _, z => fun i j => (Emp (z i), Sing (z i), z i ⊆ z j, Lt A (z i) (z j), Re A (z i) (z j))
  | n + 1, _, z => {t | ∃ X, t = mtp A n (ext z X)}

/-- The atoms agree. -/
def At {k : ℕ} (z : Tup A k) (v : Tup B k) : Prop := ∀ i j, (Emp (z i) ↔ Emp (v i)) ∧ (Sing (z i) ↔ Sing (v i)) ∧ (z i ⊆ z j ↔ v i ⊆ v j) ∧
  (Lt A (z i) (z j) ↔ Lt B (v i) (v j)) ∧ (Re A (z i) (z j) ↔ Re B (v i) (v j))

theorem mtp_zero {k : ℕ} {z : Tup A k} {v : Tup B k} : mtp A 0 z = mtp B 0 v ↔ At z v := by
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [mtp, Prod.mk.injEq, eq_iff_iff] at this
    exact this
  · intro h; funext i j
    obtain ⟨h1, h2, h3, h4, h5⟩ := h i j
    simp only [mtp, h1, h2, h3, h4, h5]

theorem forth {n k : ℕ} {z : Tup A k} {v : Tup B k} (h : mtp A (n + 1) z = mtp B (n + 1) v) (X : Set A.C) : ∃ Y, mtp A n (ext z X) = mtp B n (ext v Y) := by
  have h' : ({t | ∃ X, t = mtp A n (ext z X)} : Set (MTp n (k + 1))) = {t | ∃ X, t = mtp B n (ext v X)} := h
  have : mtp A n (ext z X) ∈ {t | ∃ X, t = mtp A n (ext z X)} := ⟨X, rfl⟩
  rw [h'] at this; exact this

/-- Back and forth is symmetric, so one direction is enough. -/
theorem step {n k : ℕ} {z : Tup A k} {v : Tup B k} (h1 : ∀ X, ∃ Y, mtp A n (ext z X) = mtp B n (ext v Y)) (h2 : ∀ Y, ∃ X, mtp B n (ext v Y) = mtp A n (ext z X)) :
    mtp A (n + 1) z = mtp B (n + 1) v := by
  apply Set.ext; intro t; constructor
  · rintro ⟨X, rfl⟩; exact h1 X
  · rintro ⟨Y, rfl⟩; exact h2 Y

theorem atoms : ∀ {n k : ℕ} {z : Tup A k} {v : Tup B k}, mtp A n z = mtp B n v → At z v
  | 0, _, _, _, h => mtp_zero.1 h
  | _ + 1, _, z, v, h => fun i j => by
      obtain ⟨Y, hY⟩ := forth h ∅
      have := atoms hY i.castSucc j.castSucc
      simpa only [ext_cast] using this

/-! ### Isomorphic structures -/

theorem mtp_iso (i : Iso A B) : ∀ (n : ℕ) {k : ℕ} (z : Tup A k), mtp A n z = mtp B n fun j => i.g ⁻¹' z j
  | 0, k, z => mtp_zero.2 fun a b => by
      have hs : ∀ {p : B.C → Prop}, (∀ y, p y) ↔ ∀ x, p (i.f x) := fun {p} => ⟨fun h x => h _, fun h y => by have := h (i.g y); rwa [i.fg] at this⟩
      have he : ∀ {p : B.C → Prop}, (∃ y, p y) ↔ ∃ x, p (i.f x) := fun {p} => ⟨fun ⟨y, h⟩ => ⟨i.g y, by rwa [i.fg]⟩, fun ⟨x, h⟩ => ⟨_, h⟩⟩
      have inj : ∀ x y, i.f x = i.f y ↔ x = y := fun x y => (Function.LeftInverse.injective i.gf).eq_iff
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Emp, hs, mem_preimage, i.gf]
      · simp only [Sing, he, hs, mem_preimage, i.gf, inj]
      · simp only [Set.subset_def, hs, mem_preimage, i.gf]
      · simp only [Lt, he, mem_preimage, i.gf, i.lt]
      · simp only [Re, he, mem_preimage, i.gf, i.r]
  | n + 1, k, z => by
      have key : ∀ X, mtp A n (ext z X) = mtp B n (ext (fun j => i.g ⁻¹' z j) (i.g ⁻¹' X)) := fun X => by
        rw [mtp_iso i n (ext z X)]; congr 1; funext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
      refine step (fun X => ⟨_, key X⟩) fun Y => ⟨i.f ⁻¹' Y, ?_⟩
      rw [key]; congr 2; ext y; simp [i.fg]

/-! ### Sums over an index order, part by part -/

/-- The set in the sum with the given parts. -/
def join {I : Type} {l : I → I → Prop} {F : I → Str.{u}} (X : ∀ i, Set (F i).C) : Set (gsum l F).C := {x | x.2 ∈ X x.1}

section
variable {I : Type} {l : I → I → Prop} {F G : I → Str.{u}}

theorem emp_join (X : ∀ i, Set (F i).C) : Emp (join (l := l) X) ↔ ∀ i, Emp (X i) := ⟨fun h i x hx => h ⟨i, x⟩ hx, fun h x hx => h x.1 x.2 hx⟩

theorem sing_join (X : ∀ i, Set (F i).C) : Sing (join (l := l) X) ↔ ∃ i, Sing (X i) ∧ ∀ j, j ≠ i → Emp (X j) := by
  constructor
  · rintro ⟨⟨i, a⟩, h⟩
    refine ⟨i, ⟨a, fun x => ?_⟩, fun j hj x hx => hj (congrArg Sigma.fst ((h ⟨j, x⟩).1 hx))⟩
    have := h ⟨i, x⟩
    exact this.trans ⟨fun e => eq_of_heq (Sigma.mk.inj e).2, fun e => by rw [e]⟩
  · rintro ⟨i, ⟨a, h⟩, k⟩
    refine ⟨⟨i, a⟩, ?_⟩
    rintro ⟨j, x⟩
    by_cases hj : j = i
    · subst hj; exact (h x).trans ⟨fun e => by rw [e], fun e => eq_of_heq (Sigma.mk.inj e).2⟩
    · exact ⟨fun hx => absurd hx (k j hj x), fun e => absurd (congrArg Sigma.fst e) hj⟩

theorem sub_join (X Y : ∀ i, Set (F i).C) : join (l := l) X ⊆ join Y ↔ ∀ i, X i ⊆ Y i := ⟨fun h i x hx => h (a := ⟨i, x⟩) hx, fun h x hx => h x.1 hx⟩

theorem lt_join (X Y : ∀ i, Set (F i).C) :
    Lt (gsum l F) (join X) (join Y) ↔ (∃ i j, l i j ∧ ¬ Emp (X i) ∧ ¬ Emp (Y j)) ∨ ∃ i, Lt (F i) (X i) (Y i) := by
  constructor
  · rintro ⟨⟨i, x⟩, hx, ⟨j, y⟩, hy, h | ⟨e, h⟩⟩
    · exact .inl ⟨i, j, h, fun k => k x hx, fun k => k y hy⟩
    · obtain rfl : i = j := e
      exact .inr ⟨i, x, hx, y, hy, h⟩
  · rintro (⟨i, j, h, h1, h2⟩ | ⟨i, x, hx, y, hy, h⟩)
    · simp only [Emp, not_forall, not_not] at h1 h2
      obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
      exact ⟨⟨i, x⟩, hx, ⟨j, y⟩, hy, .inl h⟩
    · exact ⟨⟨i, x⟩, hx, ⟨i, y⟩, hy, .inr ⟨rfl, h⟩⟩

theorem re_join (X Y : ∀ i, Set (F i).C) : Re (gsum l F) (join X) (join Y) ↔ ∃ i, Re (F i) (X i) (Y i) := by
  constructor
  · rintro ⟨⟨i, x⟩, hx, ⟨j, y⟩, hy, e, h⟩
    obtain rfl : i = j := e
    exact ⟨i, x, hx, y, hy, h⟩
  · rintro ⟨i, x, hx, y, hy, h⟩; exact ⟨⟨i, x⟩, hx, ⟨i, y⟩, hy, rfl, h⟩

theorem ext_join {k : ℕ} (z : ∀ i, Tup (F i) k) (X : ∀ i, Set (F i).C) :
    ext (A := gsum l F) (fun j => join fun i => z i j) (join X) = fun j => join fun i => ext (z i) (X i) j := by
  funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

/-- **Sums respect types with quantifiers over sets**: a set of the sum is the family of its parts, and one answers part by part. -/
theorem mtp_gsum : ∀ (n : ℕ) {F G : I → Str.{u}} {k : ℕ} (z : ∀ i, Tup (F i) k) (v : ∀ i, Tup (G i) k), (∀ i, mtp (F i) n (z i) = mtp (G i) n (v i)) →
    mtp (gsum l F) n (fun j => join fun i => z i j) = mtp (gsum l G) n (fun j => join fun i => v i j)
  | 0, F, G, k, z, v, h => mtp_zero.2 fun a b => by
      have q := fun i => mtp_zero.1 (h i)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [emp_join, fun i => (q i a b).1]
      · simp only [sing_join, fun i => (q i a b).1, fun i => (q i a b).2.1]
      · simp only [sub_join, fun i => (q i a b).2.2.1]
      · simp only [lt_join, fun i => (q i a b).1, fun i => (q i b a).1, fun i => (q i a b).2.2.2.1]
      · simp only [re_join, fun i => (q i a b).2.2.2.2]
  | n + 1, F, G, k, z, v, h => by
      have key : ∀ {F G : I → Str.{u}} (z : ∀ i, Tup (F i) k) (v : ∀ i, Tup (G i) k), (∀ i, mtp (F i) (n + 1) (z i) = mtp (G i) (n + 1) (v i)) →
          ∀ X, ∃ Y, mtp (gsum l F) n (ext (fun j => join fun i => z i j) X) = mtp (gsum l G) n (ext (fun j => join fun i => v i j) Y) := by
        intro F G z v h X
        choose Y hY using fun i => forth (h i) {x | (⟨i, x⟩ : (gsum l F).C) ∈ X}
        refine ⟨join Y, ?_⟩
        have e : X = join fun i => {x | (⟨i, x⟩ : (gsum l F).C) ∈ X} := rfl
        conv_lhs => rw [e]
        rw [ext_join, ext_join]
        exact mtp_gsum n _ _ hY
      exact step (key z v h) (key v z fun i => (h i).symm)
end

/-! ### `A + B` -/

def two (X : Set A.C) (Y : Set B.C) : Set (add A B).C := {x | Sum.elim (· ∈ X) (· ∈ Y) x}

@[simp] theorem inl_two {X : Set A.C} {Y : Set B.C} {x : A.C} : (Sum.inl x : (add A B).C) ∈ two X Y ↔ x ∈ X := Iff.rfl
@[simp] theorem inr_two {X : Set A.C} {Y : Set B.C} {y : B.C} : (Sum.inr y : (add A B).C) ∈ two X Y ↔ y ∈ Y := Iff.rfl

theorem ext_two {k : ℕ} (z : Tup A k) (v : Tup B k) (X : Set A.C) (Y : Set B.C) :
    ext (A := add A B) (fun j => two (z j) (v j)) (two X Y) = fun j => two (ext z X j) (ext v Y j) := by
  funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

theorem at_two (X X' : Set A.C) (Y Y' : Set B.C) :
    (Emp (two X Y) ↔ Emp X ∧ Emp Y) ∧ (Sing (two X Y) ↔ (Sing X ∧ Emp Y) ∨ (Emp X ∧ Sing Y)) ∧ (two X Y ⊆ two X' Y' ↔ X ⊆ X' ∧ Y ⊆ Y') ∧
    (Lt (add A B) (two X Y) (two X' Y') ↔ (Lt A X X' ∨ Lt B Y Y') ∨ (¬ Emp X ∧ ¬ Emp Y')) ∧ (Re (add A B) (two X Y) (two X' Y') ↔ Re A X X' ∨ Re B Y Y') := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun h => ⟨fun x hx => h (.inl x) hx, fun y hy => h (.inr y) hy⟩, fun h => by rintro (x | y) hx; exacts [h.1 x hx, h.2 y hx]⟩
  · constructor
    · rintro ⟨a | b, h⟩
      · exact .inl ⟨⟨a, fun x => (h (.inl x)).trans Sum.inl.inj_iff⟩, fun y hy => by have := (h (.inr y)).1 hy; cases this⟩
      · exact .inr ⟨fun x hx => (by have := (h (.inl x)).1 hx; cases this), ⟨b, fun y => (h (.inr y)).trans Sum.inr.inj_iff⟩⟩
    · rintro (⟨⟨a, h⟩, k⟩ | ⟨k, ⟨b, h⟩⟩)
      · refine ⟨.inl a, ?_⟩; rintro (x | y)
        exacts [(h x).trans Sum.inl.inj_iff.symm, ⟨fun hy => absurd hy (k y), fun e => by cases e⟩]
      · refine ⟨.inr b, ?_⟩; rintro (x | y)
        exacts [⟨fun hx => absurd hx (k x), fun e => by cases e⟩, (h y).trans Sum.inr.inj_iff.symm]
  · exact ⟨fun h => ⟨fun x hx => h (a := .inl x) hx, fun y hy => h (a := .inr y) hy⟩, fun h => by rintro (x | y) hx; exacts [h.1 hx, h.2 hx]⟩
  · constructor
    · rintro ⟨x | x, hx, y | y, hy, h⟩
      · exact .inl (.inl ⟨x, hx, y, hy, Sum.lex_inl_inl.1 h⟩)
      · exact .inr ⟨fun k => k x hx, fun k => k y hy⟩
      · exact absurd h Sum.lex_inr_inl
      · exact .inl (.inr ⟨x, hx, y, hy, Sum.lex_inr_inr.1 h⟩)
    · rintro ((⟨x, hx, y, hy, h⟩ | ⟨x, hx, y, hy, h⟩) | ⟨h1, h2⟩)
      · exact ⟨.inl x, hx, .inl y, hy, Sum.lex_inl_inl.2 h⟩
      · exact ⟨.inr x, hx, .inr y, hy, Sum.lex_inr_inr.2 h⟩
      · simp only [Emp, not_forall, not_not] at h1 h2
        obtain ⟨x, hx⟩ := h1; obtain ⟨y, hy⟩ := h2
        exact ⟨.inl x, hx, .inr y, hy, Sum.Lex.sep _ _⟩
  · constructor
    · rintro ⟨x | x, hx, y | y, hy, h⟩
      · exact .inl ⟨x, hx, y, hy, Sum.liftRel_inl_inl.1 h⟩
      · cases h
      · cases h
      · exact .inr ⟨x, hx, y, hy, Sum.liftRel_inr_inr.1 h⟩
    · rintro (⟨x, hx, y, hy, h⟩ | ⟨x, hx, y, hy, h⟩)
      · exact ⟨.inl x, hx, .inl y, hy, .inl h⟩
      · exact ⟨.inr x, hx, .inr y, hy, .inr h⟩

theorem mtp_add : ∀ (n : ℕ) {A A' B B' : Str.{u}} {k : ℕ} (z : Tup A k) (z' : Tup A' k) (v : Tup B k) (v' : Tup B' k), mtp A n z = mtp A' n z' → mtp B n v = mtp B' n v' →
    mtp (add A B) n (fun j => two (z j) (v j)) = mtp (add A' B') n (fun j => two (z' j) (v' j))
  | 0, A, A', B, B', k, z, z', v, v', h, h' => mtp_zero.2 fun a b => by
      have p := mtp_zero.1 h a b; have q := mtp_zero.1 h' a b; have q' := mtp_zero.1 h' b a
      have e := at_two (z a) (z b) (v a) (v b); have e' := at_two (z' a) (z' b) (v' a) (v' b)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [e.1, e'.1, p.1, q.1]
      · rw [e.2.1, e'.2.1, p.1, q.1, p.2.1, q.2.1]
      · rw [e.2.2.1, e'.2.2.1, p.2.2.1, q.2.2.1]
      · rw [e.2.2.2.1, e'.2.2.2.1, p.2.2.2.1, q.2.2.2.1, p.1, q'.1]
      · rw [e.2.2.2.2, e'.2.2.2.2, p.2.2.2.2, q.2.2.2.2]
  | n + 1, A, A', B, B', k, z, z', v, v', h, h' => by
      have key : ∀ {A B A' B' : Str.{u}} (z : Tup A k) (z' : Tup A' k) (v : Tup B k) (v' : Tup B' k), mtp A (n + 1) z = mtp A' (n + 1) z' →
          mtp B (n + 1) v = mtp B' (n + 1) v' → ∀ X, ∃ Y, mtp (add A B) n (ext (fun j => two (z j) (v j)) X) = mtp (add A' B') n (ext (fun j => two (z' j) (v' j)) Y) := by
        intro A B A' B' z z' v v' h h' X
        obtain ⟨Y, hY⟩ := forth h (Sum.inl ⁻¹' X); obtain ⟨Y', hY'⟩ := forth h' (Sum.inr ⁻¹' X)
        refine ⟨two Y Y', ?_⟩
        have e : X = two (A := A) (B := B) (Sum.inl ⁻¹' X) (Sum.inr ⁻¹' X) := by ext (x | x) <;> rfl
        conv_lhs => rw [e]
        rw [ext_two, ext_two]
        exact mtp_add n _ _ _ _ hY hY'
      exact step (key z z' v v' h h') (key z' z v' v h.symm h'.symm)

/-! ### One new point that reaches all -/

/-- The set `X`, with the new point if `P`. -/
def new (P : Prop) (X : Set A.C) : Set (rt A).C := {x | (x = none ∧ P) ∨ ∃ a ∈ X, x = some a}

@[simp] theorem none_new {P : Prop} {X : Set A.C} : (none : (rt A).C) ∈ new P X ↔ P := by
  change ((none : Option A.C) = none ∧ P) ∨ (∃ a ∈ X, (none : Option A.C) = some a) ↔ P; simp
@[simp] theorem some_new {P : Prop} {X : Set A.C} {a : A.C} : (some a : (rt A).C) ∈ new P X ↔ a ∈ X := by
  change ((some a : Option A.C) = none ∧ P) ∨ (∃ b ∈ X, (some a : Option A.C) = some b) ↔ a ∈ X; simp

theorem ext_new {k : ℕ} (P : Fin k → Prop) (z : Tup A k) (Q : Prop) (X : Set A.C) :
    ext (A := rt A) (fun j => new (P j) (z j)) (new Q X) = fun j => new ((Fin.snoc (α := fun _ => Prop) P Q : Fin (k + 1) → Prop) j) (ext z X j) := by
  funext j; refine Fin.lastCases ?_ (fun j => ?_) j <;> simp

theorem at_new (P Q : Prop) (X Y : Set A.C) :
    (Emp (new P X) ↔ ¬ P ∧ Emp X) ∧ (Sing (new P X) ↔ (P ∧ Emp X) ∨ (¬ P ∧ Sing X)) ∧ (new P X ⊆ new Q Y ↔ (P → Q) ∧ X ⊆ Y) ∧
    (Lt (rt A) (new P X) (new Q Y) ↔ (P ∧ ¬ Emp Y) ∨ Lt A X Y) ∧ (Re (rt A) (new P X) (new Q Y) ↔ (P ∧ (Q ∨ ¬ Emp Y)) ∨ Re A X Y) := by
  have all : ∀ {p : (rt A).C → Prop}, (∀ x, p x) ↔ p none ∧ ∀ a, p (some a) := fun {p} => ⟨fun h => ⟨h _, fun a => h _⟩, fun h x => by cases x; exacts [h.1, h.2 _]⟩
  have ne : ∀ {Z : Set A.C}, ¬ Emp Z ↔ ∃ a, a ∈ Z := fun {Z} => by simp [Emp]
  have l1 : ∀ x, (rt A).lt x none ↔ False := fun x => by simp [rt]
  have l2 : ∀ a, (rt A).lt none (some a) ↔ True := fun a => by simp [rt]
  have l3 : ∀ a b, (rt A).lt (some a) (some b) ↔ A.lt a b := fun a b => by simp [rt]
  have r1 : ∀ x, (rt A).r none x ↔ True := fun x => by simp [rt]
  have r2 : ∀ a, (rt A).r (some a) none ↔ False := fun a => by simp [rt]
  have r3 : ∀ a b, (rt A).r (some a) (some b) ↔ A.r a b := fun a b => by simp [rt]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Emp, all]; exact and_congr (not_congr none_new) (forall_congr' fun a => not_congr some_new)
  · constructor
    · rintro ⟨a | a, h⟩
      · exact .inl ⟨none_new.1 ((h none).2 rfl), fun x hx => by have := (h (some x)).1 (some_new.2 hx); cases this⟩
      · exact .inr ⟨fun p => (by have := (h none).1 (none_new.2 p); cases this), a, fun x => some_new.symm.trans ((h (some x)).trans Option.some_inj)⟩
    · rintro (⟨p, h⟩ | ⟨p, a, h⟩)
      · refine ⟨none, ?_⟩; rintro (_ | x)
        exacts [⟨fun _ => rfl, fun _ => none_new.2 p⟩, ⟨fun hx => absurd (some_new.1 hx) (h x), fun e => by cases e⟩]
      · refine ⟨some a, ?_⟩; rintro (_ | x)
        exacts [⟨fun hx => absurd (none_new.1 hx) p, fun e => by cases e⟩, some_new.trans ((h x).trans Option.some_inj.symm)]
  · rw [Set.subset_def, all]; exact and_congr (imp_congr none_new none_new) (forall_congr' fun a => imp_congr some_new some_new)
  · constructor
    · rintro ⟨_ | x, hx, _ | y, hy, h⟩
      · exact ((l1 _).1 h).elim
      · exact .inl ⟨none_new.1 hx, fun k => k y (some_new.1 hy)⟩
      · exact ((l1 _).1 h).elim
      · exact .inr ⟨x, some_new.1 hx, y, some_new.1 hy, (l3 x y).1 h⟩
    · rintro (⟨p, h⟩ | ⟨x, hx, y, hy, h⟩)
      · obtain ⟨y, hy⟩ := ne.1 h; exact ⟨none, none_new.2 p, some y, some_new.2 hy, (l2 y).2 trivial⟩
      · exact ⟨some x, some_new.2 hx, some y, some_new.2 hy, (l3 x y).2 h⟩
  · constructor
    · rintro ⟨_ | x, hx, _ | y, hy, h⟩
      · exact .inl ⟨none_new.1 hx, .inl (none_new.1 hy)⟩
      · exact .inl ⟨none_new.1 hx, .inr fun k => k y (some_new.1 hy)⟩
      · exact ((r2 _).1 h).elim
      · exact .inr ⟨x, some_new.1 hx, y, some_new.1 hy, (r3 x y).1 h⟩
    · rintro (⟨p, q | h⟩ | ⟨x, hx, y, hy, h⟩)
      · exact ⟨none, none_new.2 p, none, none_new.2 q, (r1 _).2 trivial⟩
      · obtain ⟨y, hy⟩ := ne.1 h; exact ⟨none, none_new.2 p, some y, some_new.2 hy, (r1 _).2 trivial⟩
      · exact ⟨some x, some_new.2 hx, some y, some_new.2 hy, (r3 x y).2 h⟩

theorem mtp_rt : ∀ (n : ℕ) {A A' : Str.{u}} {k : ℕ} (P : Fin k → Prop) (z : Tup A k) (v : Tup A' k), mtp A n z = mtp A' n v →
    mtp (rt A) n (fun j => new (P j) (z j)) = mtp (rt A') n (fun j => new (P j) (v j))
  | 0, A, A', k, P, z, v, h => mtp_zero.2 fun a b => by
      have p := mtp_zero.1 h a b; have p' := mtp_zero.1 h b a
      have e := at_new (P a) (P b) (z a) (z b); have e' := at_new (P a) (P b) (v a) (v b)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [e.1, e'.1, p.1]
      · rw [e.2.1, e'.2.1, p.1, p.2.1]
      · rw [e.2.2.1, e'.2.2.1, p.2.2.1]
      · rw [e.2.2.2.1, e'.2.2.2.1, p.2.2.2.1, p'.1]
      · rw [e.2.2.2.2, e'.2.2.2.2, p.2.2.2.2, p'.1]
  | n + 1, A, A', k, P, z, v, h => by
      have key : ∀ {A A' : Str.{u}} (z : Tup A k) (v : Tup A' k), mtp A (n + 1) z = mtp A' (n + 1) v →
          ∀ X, ∃ Y, mtp (rt A) n (ext (fun j => new (P j) (z j)) X) = mtp (rt A') n (ext (fun j => new (P j) (v j)) Y) := by
        intro A A' z v h X
        obtain ⟨Y, hY⟩ := forth h (some ⁻¹' X)
        refine ⟨new (none ∈ X) Y, ?_⟩
        have e : X = new (A := A) (none ∈ X) (some ⁻¹' X) := by
          apply Set.ext; rintro (_ | x)
          exacts [none_new.symm, (some_new (X := some ⁻¹' X)).symm]
        conv_lhs => rw [e]
        rw [ext_new, ext_new]
        exact mtp_rt n _ _ _ hY
      exact step (key z v h) (key v z h.symm)

/-! ### Formulas -/

/-- Monadic second-order formulas in `<` and `r`; all variables are sets. -/
inductive MF : ℕ → Type
  | fls {k} : MF k
  | emp {k} (i : Fin k) : MF k
  | sing {k} (i : Fin k) : MF k
  | sub {k} (i j : Fin k) : MF k
  | lt {k} (i j : Fin k) : MF k
  | re {k} (i j : Fin k) : MF k
  | neg {k} (φ : MF k) : MF k
  | and {k} (φ ψ : MF k) : MF k
  | ex {k} (φ : MF (k + 1)) : MF k

/-- Truth of a formula. -/
def Real (A : Str.{u}) : ∀ {k : ℕ}, MF k → Tup A k → Prop
  | _, .fls, _ => False
  | _, .emp i, z => Emp (z i)
  | _, .sing i, z => Sing (z i)
  | _, .sub i j, z => z i ⊆ z j
  | _, .lt i j, z => Lt A (z i) (z j)
  | _, .re i j, z => Re A (z i) (z j)
  | _, .neg φ, z => ¬ Real A φ z
  | _, .and φ ψ, z => Real A φ z ∧ Real A ψ z
  | _, .ex φ, z => ∃ X : Set A.C, Real A φ (ext z X)

/-- Quantifier depth. -/
def dep : ∀ {k : ℕ}, MF k → ℕ
  | _, .fls => 0
  | _, .emp _ => 0
  | _, .sing _ => 0
  | _, .sub _ _ => 0
  | _, .lt _ _ => 0
  | _, .re _ _ => 0
  | _, .neg φ => dep φ
  | _, .and φ ψ => max (dep φ) (dep ψ)
  | _, .ex φ => dep φ + 1

theorem real_iff : ∀ {k : ℕ} (φ : MF k) {n : ℕ} (_ : dep φ ≤ n) {z : Tup A k} {v : Tup B k}, mtp A n z = mtp B n v → (Real A φ z ↔ Real B φ v)
  | _, .fls, _, _, _, _, _ => Iff.rfl
  | _, .emp i, _, _, _, _, h => (atoms h i i).1
  | _, .sing i, _, _, _, _, h => (atoms h i i).2.1
  | _, .sub i j, _, _, _, _, h => (atoms h i j).2.2.1
  | _, .lt i j, _, _, _, _, h => (atoms h i j).2.2.2.1
  | _, .re i j, _, _, _, _, h => (atoms h i j).2.2.2.2
  | _, .neg φ, _, l, _, _, h => not_congr (real_iff φ l h)
  | _, .and φ ψ, _, l, _, _, h => and_congr (real_iff φ ((le_max_left _ _).trans l) h) (real_iff ψ ((le_max_right _ _).trans l) h)
  | _, .ex φ, 0, l, _, _, _ => absurd l (Nat.not_succ_le_zero _)
  | _, .ex φ, n + 1, l, z, v, h => by
      have l' : dep φ ≤ n := Nat.succ_le_succ_iff.1 l
      constructor
      · rintro ⟨X, hX⟩; obtain ⟨Y, hY⟩ := forth h X; exact ⟨Y, (real_iff φ l' hY).1 hX⟩
      · rintro ⟨Y, hY⟩; obtain ⟨X, hX⟩ := forth h.symm Y; exact ⟨X, (real_iff φ l' hX.symm).2 hY⟩

/-! ### Points, and first-order formulas -/

theorem sing_iff {α : Type u} {X : Set α} : Sing X ↔ ∃ a, X = {a} := exists_congr fun a => by rw [Set.ext_iff]; rfl

/-- "There is a point". -/
def exP {k : ℕ} (φ : MF (k + 1)) : MF k := .ex (.and (.sing (Fin.last k)) φ)

theorem real_exP {k : ℕ} (φ : MF (k + 1)) (z : Tup A k) : Real A (exP φ) z ↔ ∃ a, Real A φ (ext z {a}) := by
  constructor
  · rintro ⟨X, h1, h2⟩
    change Sing (ext z X (Fin.last k)) at h1
    rw [ext_last] at h1
    obtain ⟨a, rfl⟩ := sing_iff.1 h1; exact ⟨a, h2⟩
  · rintro ⟨a, h⟩; exact ⟨{a}, by change Sing (ext z {a} (Fin.last k)); rw [ext_last]; exact sing_iff.2 ⟨a, rfl⟩, h⟩

theorem lt_pt {a b : A.C} : Lt A {a} {b} ↔ A.lt a b := by simp [Lt]
theorem re_pt {a b : A.C} : Re A {a} {b} ↔ A.r a b := by simp [Re]
theorem mem_pt {a : A.C} {X : Set A.C} : ({a} : Set A.C) ⊆ X ↔ a ∈ X := Set.singleton_subset_iff

open FirstOrder

def va {k : ℕ} : L2.Term (Empty ⊕ Fin k) → Fin k
  | .var (.inr i) => i
  | .var (.inl x) => x.elim
  | .func f _ => f.elim

/-- A first-order formula as a monadic one: points become sets with one element. -/
def tr : ∀ {k : ℕ}, L2.BoundedFormula Empty k → MF k
  | _, .falsum => .fls
  | _, .equal s t => .sub (va s) (va t)
  | _, .rel (l := _) R ts => if R.1 then .lt (va (ts ⟨0, by have := R.2; omega⟩)) (va (ts ⟨1, by have := R.2; omega⟩))
      else .re (va (ts ⟨0, by have := R.2; omega⟩)) (va (ts ⟨1, by have := R.2; omega⟩))
  | _, .imp φ ψ => .neg (.and (tr φ) (.neg (tr ψ)))
  | _, .all φ => .neg (exP (.neg (tr φ)))

theorem real_va {k : ℕ} (t : L2.Term (Empty ⊕ Fin k)) (z : Fin k → A.C) : t.realize (Sum.elim (default : Empty → A.C) z) = z (va t) := by
  obtain ⟨i, rfl⟩ := tm t; rfl

theorem real_tr : ∀ {k : ℕ} (φ : L2.BoundedFormula Empty k) (z : Fin k → A.C), Real A (tr φ) (fun i => {z i}) ↔ φ.Realize (default : Empty → A.C) z
  | _, .falsum, _ => Iff.rfl
  | _, .equal s t, z => by
      change ({z (va s)} : Set A.C) ⊆ {z (va t)} ↔ s.realize _ = t.realize _
      rw [real_va, real_va, mem_pt, mem_singleton_iff]
  | _, .rel (l := l) R ts, z => by
      obtain ⟨b, hb⟩ := R
      subst hb
      cases b
      · change Re A {z (va (ts 0))} {z (va (ts 1))} ↔ A.r ((ts 0).realize _) ((ts 1).realize _)
        rw [re_pt, real_va, real_va]
      · change Lt A {z (va (ts 0))} {z (va (ts 1))} ↔ A.lt ((ts 0).realize _) ((ts 1).realize _)
        rw [lt_pt, real_va, real_va]
  | _, .imp φ ψ, z => by
      change ¬ (Real A (tr φ) _ ∧ ¬ Real A (tr ψ) _) ↔ (φ.Realize _ z → ψ.Realize _ z)
      rw [real_tr φ, real_tr ψ, not_and_not_right]
  | k, .all φ, z => by
      change ¬ Real A (exP (.neg (tr φ))) _ ↔ ∀ a, φ.Realize _ (Fin.snoc z a)
      rw [real_exP, not_exists]
      refine forall_congr' fun a => ?_
      have e : ext (A := A) (fun i => {z i}) {a} = fun i => {(Fin.snoc z a : Fin (k + 1) → A.C) i} := by
        funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      change ¬ ¬ Real A (tr φ) _ ↔ _
      rw [not_not, e, real_tr φ]

theorem dep_tr : ∀ {k : ℕ} (φ : L2.BoundedFormula Empty k), dep (tr φ) = depth φ
  | _, .falsum => rfl
  | _, .equal _ _ => rfl
  | _, .rel R _ => by
      obtain ⟨b, hb⟩ := R
      cases b <;> rfl
  | _, .imp φ ψ => by change max (dep (tr φ)) (dep (tr ψ)) = max (depth φ) (depth ψ); rw [dep_tr φ, dep_tr ψ]
  | _, .all φ => by change max 0 (dep (tr φ)) + 1 = depth φ + 1; rw [dep_tr φ, Nat.zero_max]

/-! ### The results -/

theorem none_fun {α : Type*} (z v : Fin 0 → α) : z = v := funext fun i => i.elim0

/-- Types with quantifiers over sets, of depth `n`. -/
def monadic (n : ℕ) : Cong where
  E := ⟨fun A B => mtp A n (default : Tup A 0) = mtp B n (default : Tup B 0), fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩
  fin := by
    have := fin_mtp n 0
    refine Finite.of_injective (Quotient.lift (fun A : Str.{1} => mtp A n (default : Tup A 0)) fun _ _ h => h) ?_
    rintro ⟨A⟩ ⟨B⟩ h
    exact Quotient.sound h
  iso' i := (mtp_iso i n _).trans (congrArg _ (none_fun _ _))
  add' h k := by
    have := mtp_add n _ _ _ _ h k
    exact (congrArg _ (none_fun _ _)).trans (this.trans (congrArg _ (none_fun _ _)))
  sum' h := by
    have := mtp_gsum (l := (· < ·)) n _ _ h
    exact (congrArg _ (none_fun _ _)).trans (this.trans (congrArg _ (none_fun _ _)))
  rt' h := by
    have := mtp_rt n default _ _ h
    exact (congrArg _ (none_fun _ _)).trans (this.trans (congrArg _ (none_fun _ _)))

/-- A monadic sentence is true in `A`. -/
def Holds (A : Str.{u}) (φ : MF 0) : Prop := Real A φ default

theorem holds_iff {n : ℕ} {A B : Str.{1}} (h : (monadic n).E.r A B) (φ : MF 0) (hφ : dep φ ≤ n) : Holds A φ ↔ Holds B φ := real_iff φ hφ h

variable {R : O → O → Prop}

/-- **A finite check decides the monadic sentences of depth `n` in `(ε₀, <, ≤₁)`.** For each `n` the check succeeds at some step `k` of the tower
`0, 1, ω, ω ^ ω, …`; and wherever it succeeds, each sentence in `<` and `≤₁` with quantifiers over points and sets, of depth at most `n`, is true in
`(ε₀, <, ≤₁)` iff it is true in `(tower (k + 1), <, ≤₁)`, and iff it is true in `(ω ^ a, <, ≤₁)` for any `a` with `tower k ≤ a ≤ ε₀`. -/
theorem certificate (h : ResP (fun _ _ _ => False) R) (n : ℕ) :
    (∃ k, (monadic n).Cert (tower k)) ∧ ∀ k, (monadic n).Cert (tower k) → ∀ φ : MF 0, dep φ ≤ n →
      (Holds (upto R ε₀) φ ↔ Holds (upto R (tower (k + 1))) φ) ∧
      ∀ a, tower k ≤ a → a ≤ ε₀ → (Holds (upto R ε₀) φ ↔ Holds (upto R (ω ^ a)) φ) := by
  refine ⟨(monadic n).exists_cert.imp fun k hk => hk k le_rfl, fun k H φ hφ => ?_⟩
  have key : ∀ a, tower k ≤ a → a ≤ ε₀ → (Holds (upto R ε₀) φ ↔ Holds (upto R (ω ^ a)) φ) := fun a h1 h2 =>
    (holds_iff ((monadic n).same_of_cert h (tower_lt k) H h1 h2) φ hφ).symm
  refine ⟨?_, key⟩
  rw [tower_succ]; exact key _ le_rfl (tower_lt k).le

/-- **Each monadic sentence in `<` and `≤₁` has the same truth value in `(ω ^ a, <, ≤₁)` for all large `a ≤ ε₀`.** -/
theorem sentences (h : ResP (fun _ _ _ => False) R) (φ : MF 0) :
    ∃ c < (ε₀ : O), ∀ a, c ≤ a → a ≤ ε₀ → (Holds (upto R (ω ^ a)) φ ↔ Holds (upto R ε₀) φ) := by
  obtain ⟨⟨k, hk⟩, H⟩ := certificate h (dep φ)
  exact ⟨tower k, tower_lt k, fun a h1 h2 => ((H k hk φ le_rfl).2 a h1 h2).symm⟩

#print axioms certificate
#print axioms sentences
#print axioms real_tr
end LogicUnity.CrossRepo.RoadFoothillsMonadic
