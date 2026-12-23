import Mathlib.Computability.Halting
import Mathlib.Computability.Primrec.List
import Mathlib.Order.Minimal
import Mathlib.Order.Monotone.Basic

/-!
# The benchmark test as one statement

The roadmap says when a level counts as finished: a recursive finite calculus with (1) a decision which finite
patterns occur, (2) unique pointwise least copies, (3) a computable comparison of names, (4) agreement between
different hierarchies on the patterns they share, and (5) a theorem saying which embeddings the patterns recover.
Here these five parts are definitions for an arbitrary calculus `Level`.

* `Level`: codes of patterns, the worlds in which patterns occur (hierarchies, index orders, iterates), the points
  of a world, the copies of a pattern, and the embeddings between worlds. The embeddings are part of the data, so
  that recovery is a theorem about them and not their definition.
* `Occ`, `Least`, `Compare`, `Agree`, `Recover`: the five parts. `Passes`: all five, for all worlds.
* `Front`: the second score of decision 3, a computable finite list of the minimal copies. It is not part of `Passes`.
* `Common`: any two worlds embed in one world. This is a proposal for "comparison under iteration", not part of `Passes`.

Not expressed here: strength bounds, and the use in a proof. `Passes` does not say that a calculus is of interest
(`RoadCrossRootMainBenchGuard.point_passes`).

Warning: `Passes` does not look at which copies a level uses, and that names are pointed patterns does not help. With
constants as patterns (one point, one copy, its value) every computable presentation of a linear order passes (audit 26).
So a level is of interest only for its copies, and these have to be judged separately. `RoadCrossRootMainBenchSumLang` has a
condition that excludes constants of this kind (`Level.OfLang`), and shows that it does not stop the trick.

Readings that were chosen:
* A name is a pointed pattern (p, i); its value in a world is the i-th point of the least copy of p. So `Compare`
  and `Agree` say that least copies exist, and are not true for the reason that there are none (`agree_self`).
* A test may depend on the world. `Uniform` is one test for all worlds; it gives `Compare` and `Agree`.
* In `Front` the entries of the lists have names with a computable comparison.
-/

namespace LogicUnity.CrossRepo.MainBench

set_option autoImplicit false

universe a b

set_option linter.checkUnivs false in
/-- A calculus of finite patterns. -/
structure Level where
  /-- Codes of patterns. -/
  Pat : Type
  [code : Primcodable Pat]
  /-- The number of points of a pattern. -/
  size : Pat → ℕ
  size_comp : Computable size
  /-- Where patterns occur. -/
  World : Type a
  Pt : World → Type b
  [ord : ∀ w, LinearOrder (Pt w)]
  /-- The tuple is a copy of the pattern in the world. -/
  Copy : (p : Pat) → (w : World) → (Fin (size p) → Pt w) → Prop
  /-- The embeddings that the patterns should recover. -/
  Emb : (w w' : World) → (Pt w → Pt w') → Prop

attribute [instance] Level.code Level.ord

/-- A computable comparison of names a with a value x, `den a x`, for the names with `ok`. Every such name has a value. -/
def CompareBy {N X : Type*} [Primcodable N] [LE X] (ok : N → Prop) (den : N → X → Prop) : Prop :=
  ∃ t : N × N → Bool, Computable t ∧ ∀ a b, ok a → ok b → ∃ x y, den a x ∧ den b y ∧ (t (a, b) = true ↔ x ≤ y)

namespace Level
variable (L : Level.{a, b})

/-- The pattern occurs in the world. -/
def Occurs (p : L.Pat) (w : L.World) : Prop := ∃ c, L.Copy p w c

/-- c is a copy that is pointwise below all copies. -/
def LeastCopy (p : L.Pat) (w : L.World) (c : Fin (L.size p) → L.Pt w) : Prop :=
  L.Copy p w c ∧ ∀ d, L.Copy p w d → c ≤ d

/-- **Part 1**: which patterns occur is decidable. -/
def Occ (w : L.World) : Prop := ComputablePred fun p => L.Occurs p w

/-- **Part 2**: every pattern that occurs has a pointwise least copy. It is unique (`least_unique`). -/
def Least (w : L.World) : Prop := ∀ p, L.Occurs p w → ∃ c, L.LeastCopy p w c

/-- The test t compares the values of the names (p, i) in the world. -/
def Tests (t : (L.Pat × ℕ) × (L.Pat × ℕ) → Bool) (w : L.World) : Prop :=
  ∀ p q, L.Occurs p w → L.Occurs q w → ∃ c d, L.LeastCopy p w c ∧ L.LeastCopy q w d ∧
    ∀ i j, t ((p, i.val), (q, j.val)) = true ↔ c i ≤ d j

/-- **Part 3**: the order of the values of names is computable. -/
def Compare (w : L.World) : Prop := ∃ t, Computable t ∧ L.Tests t w

/-- One test for all worlds. -/
def Uniform : Prop := ∃ t, Computable t ∧ ∀ w, L.Tests t w

/-- **Part 4**: names of patterns that occur in both worlds have the same order in both. -/
def Agree (w w' : L.World) : Prop :=
  ∀ p q, L.Occurs p w → L.Occurs p w' → L.Occurs q w → L.Occurs q w' →
    ∃ c d c' d', L.LeastCopy p w c ∧ L.LeastCopy q w d ∧ L.LeastCopy p w' c' ∧ L.LeastCopy q w' d' ∧
      ∀ i j, c i ≤ d j ↔ c' i ≤ d' j

/-- The map carries copies to copies. -/
def Carries (w w' : L.World) (g : L.Pt w → L.Pt w') : Prop := ∀ p c, L.Copy p w c → L.Copy p w' (g ∘ c)

/-- **Part 5**: the maps that carry copies to copies are the embeddings. -/
def Recover (w w' : L.World) : Prop := ∀ g, L.Carries w w' g ↔ L.Emb w w' g

/-- **The test**, first score. -/
def Passes : Prop :=
  (∀ w, L.Occ w) ∧ (∀ w, L.Least w) ∧ (∀ w, L.Compare w) ∧ (∀ w w', L.Agree w w') ∧ ∀ w w', L.Recover w w'

/-- The list v of names names the tuple c. -/
def Names {L : Level.{a, b}} {w : L.World} {N : Type} (ν : N → Option (L.Pt w)) (v : List N) {n : ℕ}
    (c : Fin n → L.Pt w) : Prop :=
  v.map ν = (List.ofFn c).map some

/-- **The second score**: a program lists, for every pattern, exactly its minimal copies, by names whose order is
computable, and every copy is above a minimal one. -/
def Front (w : L.World) : Prop :=
  ∃ (N : Type) (_ : Primcodable N) (ν : N → Option (L.Pt w)) (le : N × N → Bool) (F : L.Pat → List (List N)),
    Computable le ∧ Computable F ∧
    (∀ a b x y, ν a = some x → ν b = some y → (le (a, b) = true ↔ x ≤ y)) ∧
    ∀ p, (∀ v ∈ F p, ∃ c, Minimal (L.Copy p w) c ∧ Names ν v c) ∧
      ∀ d, L.Copy p w d → ∃ c ≤ d, Minimal (L.Copy p w) c ∧ ∃ v ∈ F p, Names ν v c

/-- Any two worlds embed in one world. -/
def Common : Prop := ∀ w w', ∃ v g g', L.Emb w v g ∧ L.Emb w' v g'

/-! ### How the parts are related -/

theorem _root_.LogicUnity.CrossRepo.MainBench.computablePred_of {A : Type} [Primcodable A] {p : A → Prop} {f : A → Bool}
    (hf : Computable f) (h : ∀ x, f x = true ↔ p x) : ComputablePred p :=
  ⟨fun x => decidable_of_iff _ (h x), hf.of_eq fun x => by
    rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (_)]; exact h x⟩

variable {L}

theorem least_unique {p : L.Pat} {w : L.World} {c d : Fin (L.size p) → L.Pt w} (h : L.LeastCopy p w c)
    (h' : L.LeastCopy p w d) : c = d := le_antisymm (h.2 d h'.1) (h'.2 c h.1)

/-- If there is a least copy, it is the only minimal copy. -/
theorem LeastCopy.minimal_iff {p : L.Pat} {w : L.World} {c d : Fin (L.size p) → L.Pt w} (h : L.LeastCopy p w c) :
    Minimal (L.Copy p w) d ↔ d = c := by
  constructor
  · intro m
    exact le_antisymm (m.le_of_le h.1 (h.2 d m.prop)) (h.2 d m.prop)
  · rintro rfl
    exact ⟨h.1, fun e he _ => h.2 e he⟩

/-- Agreement of a world with itself is the existence of least copies. -/
theorem agree_self (w : L.World) : L.Agree w w ↔ L.Least w := by
  constructor
  · intro h p hp
    obtain ⟨c, -, -, -, hc, -⟩ := h p p hp hp hp hp
    exact ⟨c, hc⟩
  · intro h p q hp _ hq _
    obtain ⟨c, hc⟩ := h p hp
    obtain ⟨d, hd⟩ := h q hq
    exact ⟨c, d, c, d, hc, hd, hc, hd, fun _ _ => Iff.rfl⟩

theorem Compare.least {w : L.World} (h : L.Compare w) : L.Least w := by
  obtain ⟨t, -, H⟩ := h
  intro p hp
  obtain ⟨c, -, hc, -⟩ := H p p hp hp
  exact ⟨c, hc⟩

/-- `Compare` in terms of names: least copies exist, and the order of the values of the pointed patterns is computable. -/
theorem compare_iff (w : L.World) : L.Compare w ↔ L.Least w ∧
    CompareBy (fun n : L.Pat × ℕ => L.Occurs n.1 w ∧ n.2 < L.size n.1)
      fun n x => ∃ c i, L.LeastCopy n.1 w c ∧ i.val = n.2 ∧ c i = x := by
  constructor
  · intro h
    refine ⟨h.least, ?_⟩
    obtain ⟨t, ht, H⟩ := h
    refine ⟨t, ht, ?_⟩
    rintro ⟨p, i⟩ ⟨q, j⟩ ⟨hp, hi⟩ ⟨hq, hj⟩
    obtain ⟨c, d, hc, hd, e⟩ := H p q hp hq
    exact ⟨_, _, ⟨c, ⟨i, hi⟩, hc, rfl, rfl⟩, ⟨d, ⟨j, hj⟩, hd, rfl, rfl⟩, e ⟨i, hi⟩ ⟨j, hj⟩⟩
  · rintro ⟨h, t, ht, H⟩
    refine ⟨t, ht, fun p q hp hq => ?_⟩
    obtain ⟨c, hc⟩ := h p hp
    obtain ⟨d, hd⟩ := h q hq
    refine ⟨c, d, hc, hd, fun i j => ?_⟩
    obtain ⟨_, _, ⟨c', i', hc', ei, rfl⟩, ⟨d', j', hd', ej, rfl⟩, e⟩ := H (p, i.val) (q, j.val) ⟨hp, i.2⟩ ⟨hq, j.2⟩
    obtain rfl := least_unique hc hc'
    obtain rfl := least_unique hd hd'
    have hi : i' = i := Fin.ext ei
    have hj : j' = j := Fin.ext ej
    rw [hi, hj] at e
    exact e

theorem Uniform.compare (h : L.Uniform) (w : L.World) : L.Compare w := by
  obtain ⟨t, ht, H⟩ := h
  exact ⟨t, ht, H w⟩

theorem Uniform.agree (h : L.Uniform) (w w' : L.World) : L.Agree w w' := by
  obtain ⟨t, -, H⟩ := h
  intro p q hp hp' hq hq'
  obtain ⟨c, d, hc, hd, e⟩ := H w p q hp hq
  obtain ⟨c', d', hc', hd', e'⟩ := H w' p q hp' hq'
  exact ⟨c, d, c', d', hc, hd, hc', hd', fun i j => (e i j).symm.trans (e' i j)⟩

/-- Three parts are enough if the comparison is uniform. -/
theorem passes_of (h1 : ∀ w, L.Occ w) (h2 : L.Uniform) (h3 : ∀ w w', L.Recover w w') : L.Passes :=
  ⟨h1, fun w => (h2.compare w).least, h2.compare, h2.agree, h3⟩

/-- The second score decides which patterns occur. -/
theorem Front.occ {w : L.World} (h : L.Front w) : L.Occ w := by
  obtain ⟨N, _, ν, le, F, -, hF, -, H⟩ := h
  have c : Computable fun p => (F p).length := Computable.list_length.comp hF
  have d : Computable fun p => decide (0 < (F p).length) :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.id).decide.to_comp.comp c
  refine computablePred_of d fun p => ?_
  rw [decide_eq_true_iff, List.length_pos_iff_exists_mem]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨c, hc, -⟩ := (H p).1 v hv
    exact ⟨c, hc.prop⟩
  · rintro ⟨d, hd⟩
    obtain ⟨-, -, -, v, hv, -⟩ := (H p).2 d hd
    exact ⟨v, hv⟩

/-- **The first score gives the second**: the list then has one entry. -/
theorem Front.of_least {w : L.World} (h1 : L.Occ w) (h3 : L.Compare w) : L.Front w := by
  classical
  have h2 := h3.least
  obtain ⟨t, ht, T⟩ := h3
  obtain ⟨D, hD⟩ := h1
  let ν (n : L.Pat × ℕ) : Option (L.Pt w) :=
    if h : L.Occurs n.1 w then if k : n.2 < L.size n.1 then some ((h2 n.1 h).choose ⟨n.2, k⟩) else none else none
  let F (p : L.Pat) : List (List (L.Pat × ℕ)) :=
    bif decide (L.Occurs p w) then [(List.range (L.size p)).map fun i => (p, i)] else []
  have hν {p : L.Pat} (h : L.Occurs p w) (i : Fin (L.size p)) : ν (p, i) = some ((h2 p h).choose i) := by
    simp only [ν, dif_pos h, dif_pos i.2]
  have name {p : L.Pat} (h : L.Occurs p w) :
      Names ν ((List.range (L.size p)).map fun i => (p, i)) (h2 p h).choose := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi : i < L.size p := by simpa using hi
    simpa using hν h ⟨i, hi⟩
  refine ⟨L.Pat × ℕ, inferInstance, ν, t, F, ht, ?_, ?_, fun p => ⟨?_, ?_⟩⟩
  · have r : Computable fun p : L.Pat => (List.range (L.size p)).map fun i => (p, i) := by
      have : Primrec₂ fun (p : L.Pat) (n : ℕ) => (List.range n).map fun i => (p, i) :=
        Primrec.list_map (Primrec.list_range.comp Primrec.snd)
          (Primrec₂.pair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
      exact this.to_comp.comp Computable.id L.size_comp
    have hD : Computable fun p => decide (L.Occurs p w) := hD.of_eq fun p => by congr
    exact Computable.cond hD (Computable.list_cons.comp r (Computable.const [])) (Computable.const [])
  · rintro ⟨p, i⟩ ⟨q, j⟩ x y hx hy
    have go {p : L.Pat} {i : ℕ} {x : L.Pt w} (hx : ν (p, i) = some x) :
        ∃ (h : L.Occurs p w) (k : i < L.size p), x = (h2 p h).choose ⟨i, k⟩ := by
      by_cases h : L.Occurs p w
      · by_cases k : i < L.size p
        · simp only [ν, dif_pos h, dif_pos k] at hx
          exact ⟨h, k, (Option.some.inj hx).symm⟩
        · simp [ν, dif_pos h, dif_neg k] at hx
      · simp [ν, dif_neg h] at hx
    obtain ⟨hp, ki, rfl⟩ := go hx
    obtain ⟨hq, kj, rfl⟩ := go hy
    obtain ⟨c, d, hc, hd, e⟩ := T p q hp hq
    rw [least_unique (h2 p hp).choose_spec hc, least_unique (h2 q hq).choose_spec hd]
    exact e ⟨i, ki⟩ ⟨j, kj⟩
  · intro v hv
    by_cases h : L.Occurs p w
    · simp only [F, h, decide_true, cond_true, List.mem_singleton] at hv
      exact ⟨_, (h2 p h).choose_spec.minimal_iff.mpr rfl, hv ▸ name h⟩
    · simp [F, h] at hv
  · intro d hd
    have h : L.Occurs p w := ⟨d, hd⟩
    exact ⟨_, (h2 p h).choose_spec.2 d hd, (h2 p h).choose_spec.minimal_iff.mpr rfl, _,
      by simp [F, h], name h⟩

theorem Passes.front (h : L.Passes) (w : L.World) : L.Front w := .of_least (h.1 w) (h.2.2.1 w)

end Level

end LogicUnity.CrossRepo.MainBench
