import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdCmp
import LogicUnity.CrossRepo.RoadCrossRootMainMeasPrdTerm

/-!
# Patterns with order, sums, products and powers by marks

A pattern is a number n of points with finitely many signed facts, coded by (k, a, b, c):
k = 0: x a < x b; 1: x a + x b = x c; 2: x a · x b = x c; 3: x a is indecomposable for sums; 4: x a is indecomposable for products; 5: x a is closed;
6: x a ^ x b = x c for a letter x a and a mark x b. The letters are the infinite points that are indecomposable for products, ω^(ω^f); the marks are
the first letters ω^(ω^j), j < ω.

* `wrd`, `wo`: the word of a point, a sum of products of letters of the pattern, found in n rounds.
* `Good`: the patterns that are used: every point gets a word (the pattern is decomposed for sums and for products), the order of the letters is decided, "closed" and
  powers are for letters only, exponents are given as marks, and if there is a fact on powers then the first three points are given by
  x 0 ^ x 0 = x 1, x 0 ^ x 1 = x 2. This says that x 0 = ω (`LT.first` in `RoadCrossRootMainMeasPrdMin`).
* `Stat`: order, sums, products and indecomposability of the points agree with the words. This is decided with the ranks of the letters.
* `kv`: the numbers j of the marks ω^(ω^j) in a minimal copy.
* `tr`: a pattern for the exponents of the letters in the old language of order, addition and x ↦ x·ω^(ω^j).
-/

namespace LogicUnity.CrossRepo.MainMeasPrd
open LogicUnity.CrossRepo.MainMeasSum (Tm)
open LogicUnity.CrossRepo.MainMeasPat (Dat Cd In)
open LogicUnity.CrossRepo.MainMeasExp (IsFull isFull_iff patx mem_patx factx Built Full Fx)
open LogicUnity.CrossRepo.MainMeasCalc (Nm)
open LogicUnity.CrossRepo.MainMeasFin (Lt)

set_option autoImplicit false

universe u v w

/-- Words: sums of products of letters, the letters given by numbers. -/
abbrev Wd := List (List ℕ)

/-- The name of a word if the letters are given by terms. -/
def sub {I : Type v} (t : ℕ → Nm I) (W : Wd) : Tx I := W.map (List.map t)

/-- The point is a letter. -/
def Lr (D : Dat) (a : ℕ) : Prop := ((3, a, a, a), true) ∈ D.2 ∧ ((4, a, a, a), true) ∈ D.2

instance (D : Dat) (a : ℕ) : Decidable (Lr D a) := by unfold Lr; infer_instance

/-- The order of a and b is decided. -/
def Dc (D : Dat) (a b : ℕ) : Prop := ∃ f ∈ D.2, f.1.1 = 0 ∧ f.1.2.1 = a ∧ f.1.2.2.1 = b

instance (D : Dat) (a b : ℕ) : Decidable (Dc D a b) := by unfold Dc; infer_instance

/-- The point is given as a mark. -/
def Mk (D : Dat) (a : ℕ) : Prop := ∃ f ∈ D.2, f.2 = true ∧ f.1.1 = 6 ∧ f.1.2.2.1 = a

instance (D : Dat) (a : ℕ) : Decidable (Mk D a) := by unfold Mk; infer_instance

/-! ### Words -/

/-- The words that need no other point. -/
def w0 (D : Dat) (a : ℕ) : List Wd :=
  (if Lr D a then [[[a]]] else []) ++ ((if ((1, a, a, a), true) ∈ D.2 then [[]] else []) ++
    if ((2, a, a, a), true) ∈ D.2 ∧ ((3, a, a, a), true) ∈ D.2 then [[[]]] else [])

/-- The word from a fact on a sum or on a product. -/
def w1 (v : List (List Wd)) (a : ℕ) (f : Cd × Bool) : List Wd :=
  if f.2 = true ∧ f.1.2.2.2 = a then
    (if f.1.1 = 1 then (v.getD f.1.2.1 []).flatMap fun W => (v.getD f.1.2.2.1 []).map fun W' => W ++ W'
      else if f.1.1 = 2 then (v.getD f.1.2.1 []).flatMap fun W => (v.getD f.1.2.2.1 []).flatMap fun W' =>
        if W.length = 1 ∧ W'.length = 1 then [[W.flatten ++ W'.flatten]] else []
      else [])
  else []

/-- The rounds. The list for a point has at most one word. -/
def wrd (D : Dat) : ℕ → List (List Wd)
  | 0 => []
  | t+1 => (List.range D.1).map fun a => (w0 D a ++ D.2.flatMap (w1 (wrd D t) a)).take 1

/-- **The word of a point.** -/
def wo (D : Dat) (a : ℕ) : Wd := ((wrd D D.1).getD a []).headD []

/-! ### The order of the letters and the static facts -/

/-- The number of smaller letters. -/
def rl (D : Dat) (a : ℕ) : ℕ := ((List.range D.1).filter fun b => Lr D b ∧ Lt D b a).length

/-- The name of a point if the letters are replaced by the first ones. -/
def nw (D : Dat) (a : ℕ) : Tx ℕ := sub (fun b => fn (rl D b)) (wo D a)

/-- The test for "indecomposable for sums" on names. -/
def isA {I : Type v} [LinearOrder I] (N : Tx I) : Prop := ∃ L ∈ N, eqx N [L] = true

/-- The test for "indecomposable for products" on names. -/
def isM {I : Type v} [LinearOrder I] (N : Tx I) : Prop := eqx N [[], []] = true ∨ ∃ L ∈ N, ∃ t ∈ L, eqx N [[t]] = true

instance {I : Type v} [LinearOrder I] (N : Tx I) : Decidable (isA N) := by unfold isA; infer_instance
instance {I : Type v} [LinearOrder I] (N : Tx I) : Decidable (isM N) := by unfold isM; infer_instance

/-- The test of a fact on names, for k < 5. -/
def tst {I : Type v} [LinearOrder I] (N : ℕ → Tx I) (c : Cd) : Prop :=
  if c.1 = 0 then cmpx (N c.2.1) (N c.2.2.1) = true else if c.1 = 1 then eqx (addx (N c.2.1) (N c.2.2.1)) (N c.2.2.2) = true
    else if c.1 = 2 then eqx (mulx (N c.2.1) (N c.2.2.1)) (N c.2.2.2) = true else if c.1 = 3 then isA (N c.2.1) else isM (N c.2.1)

instance {I : Type v} [LinearOrder I] (N : ℕ → Tx I) (c : Cd) : Decidable (tst N c) := by unfold tst; infer_instance

/-- **The facts agree with the words.** -/
def Stat (D : Dat) : Prop := ∀ f ∈ D.2, f.1.1 < 5 → (tst (nw D) f.1 ↔ f.2 = true)

instance (D : Dat) : Decidable (Stat D) := by unfold Stat; infer_instance

/-! ### The patterns -/

/-- The conditions for a single fact. -/
def Okx (D : Dat) (f : Cd × Bool) : Prop := f.1.1 < 7 ∧ In D.1 f.1 ∧ (f.1.1 = 5 → Lr D f.1.2.1) ∧
  (f.1.1 = 6 → (Lr D f.1.2.1 ∧ Lr D f.1.2.2.1 ∧ Lr D f.1.2.2.2) ∧ Mk D f.1.2.2.1 ∧ ((6, 0, 0, 1), true) ∈ D.2 ∧ ((6, 0, 1, 2), true) ∈ D.2)

instance (D : Dat) (f : Cd × Bool) : Decidable (Okx D f) := by unfold Okx; infer_instance

/-- **The patterns.** -/
def Good (D : Dat) : Prop := (∀ a < D.1, (wrd D D.1).getD a [] ≠ []) ∧ (∀ a < D.1, ∀ b < D.1, Lr D a → Lr D b → a ≠ b → Dc D a b) ∧ ∀ f ∈ D.2, Okx D f

instance (D : Dat) : Decidable (Good D) :=
  have : Decidable (∀ a < D.1, ∀ b < D.1, Lr D a → Lr D b → a ≠ b → Dc D a b) := inferInstance
  have : Decidable (∀ f ∈ D.2, Okx D f) := inferInstance
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-! ### The numbers of the marks -/

/-- The pattern does not say that a and b are different. -/
def Eqq (D : Dat) (a b : ℕ) : Prop := ¬ Lt D a b ∧ ¬ Lt D b a

instance (D : Dat) (a b : ℕ) : Decidable (Eqq D a b) := by unfold Eqq; infer_instance

/-- The pattern says that b is not a^ω. -/
def Nx (D : Dat) (a b : ℕ) : Prop := ∃ f ∈ D.2, f.2 = false ∧ f.1.1 = 6 ∧ Eqq D f.1.2.1 a ∧ Eqq D f.1.2.2.1 0 ∧ Eqq D f.1.2.2.2 b

instance (D : Dat) (a b : ℕ) : Decidable (Nx D a b) := by unfold Nx; infer_instance

/-- What a says about the number of b, if a has the number k. -/
def wt (D : Dat) (k a b : ℕ) : ℕ := if Lr D a ∧ Lt D a b then (if Nx D a b then k + 2 else k + 1) else 0

/-- One round. -/
def rd (D : Dat) (v : List ℕ) : List ℕ := (List.range D.1).map fun b => ((List.range D.1).map fun a => wt D (v.getD a 0) a b).foldr max 0

def vt (D : Dat) : ℕ → List ℕ
  | 0 => []
  | t+1 => rd D (vt D t)

/-- **The number of a mark**, as the pattern fixes it for minimal copies. -/
def kv (D : Dat) (a : ℕ) : ℕ := (vt D D.1).getD a 0

/-- A number larger than those of all given marks; 0 if there are none. -/
def kp (D : Dat) : ℕ := (((List.range D.1).filter fun a => Mk D a).map fun a => kv D a + 1).foldr max 0

/-- The letter is at most a given mark. -/
def Un (D : Dat) (a : ℕ) : Prop := ∃ m < D.1, Mk D m ∧ ¬ Lt D m a

instance (D : Dat) (a : ℕ) : Decidable (Un D a) := by unfold Un; infer_instance

/-! ### The translation -/

/-- The point is a letter, or it is not used and set to 0. -/
def t1 (D : Dat) (a : ℕ) : List (Cd × Bool) := if Lr D a then [((4, a, a, a), true)] else [((1, a, a, a), true)]

/-- The facts on letters. -/
def t2 (D : Dat) (f : Cd × Bool) : List (Cd × Bool) :=
  if f.1.1 = 0 ∧ Lr D f.1.2.1 ∧ Lr D f.1.2.2.1 then [((0, f.1.2.1, f.1.2.2.1, f.1.2.1), f.2)]
    else if f.1.1 = 5 then [((2, f.1.2.1, f.1.2.1, f.1.2.1), f.2)]
    else if f.1.1 = 6 then [((5 + kv D f.1.2.2.1, f.1.2.1, f.1.2.2.2, f.1.2.1), f.2)] else []

/-- The added points: the exponents 1, ω, ω², … of the first letters. -/
def t3 (D : Dat) (i : ℕ) : List (Cd × Bool) :=
  [((4, D.1 + i, D.1 + i, D.1 + i), true), if i = 0 then ((3, D.1, D.1, D.1), true) else ((5, D.1 + (i - 1), D.1 + i, D.1 + i), true)] ++
    (List.range (kp D)).map fun j => ((0, D.1 + i, D.1 + j, D.1 + i), decide (i < j))

/-- The places of the letters between the added points. -/
def t4 (D : Dat) (a i : ℕ) : List (Cd × Bool) :=
  if Lr D a then [((0, a, D.1 + i, a), decide (Un D a ∧ kv D a < i)), ((0, D.1 + i, a, a), decide (Un D a → i < kv D a))] else []

/-- **The pattern of the exponents.** It has no copies if the facts do not agree with the words. -/
def tr (D : Dat) : Dat := (D.1 + kp D, (List.range D.1).flatMap (t1 D) ++ (D.2.flatMap (t2 D) ++ ((List.range (kp D)).flatMap (t3 D) ++
  (((List.range D.1).flatMap fun a => (List.range (kp D)).flatMap (t4 D a)) ++ if Stat D then [] else [((0, 0, 0, 0), true)]))))

theorem mem_tr {D : Dat} {g : Cd × Bool} : g ∈ (tr D).2 ↔ (∃ a < D.1, g ∈ t1 D a) ∨ (∃ f ∈ D.2, g ∈ t2 D f) ∨ (∃ i < kp D, g ∈ t3 D i) ∨
    (∃ a < D.1, ∃ i < kp D, g ∈ t4 D a i) ∨ (¬ Stat D ∧ g = ((0, 0, 0, 0), true)) := by
  by_cases c : Stat D <;> simp [tr, c, List.mem_flatMap, List.mem_append]

/-- **The translation is decomposed.** -/
theorem tr_full {D : Dat} (G : Good D) : IsFull (tr D) := by
  rw [isFull_iff]
  have fact {c : Cd} {b : Bool} (m : (c, b) ∈ (tr D).2) (hc : In (tr D).1 c) : (factx c hc, b) ∈ patx (tr D) := mem_patx.mpr ⟨_, m, hc, rfl⟩
  -- the facts "indecomposable" are for letters and added points
  have ind {a : Fin (tr D).1} (m : (.ind a, true) ∈ patx (tr D)) : (a.1 < D.1 ∧ Lr D a.1) ∨ ∃ i < kp D, a.1 = D.1 + i := by
    obtain ⟨g, hg, hc, e⟩ := mem_patx.mp m
    have k : g.1.1 = 4 ∧ g.1.2.1 = a.1 := by
      have e1 := (Prod.mk.inj e).1
      unfold factx at e1
      split_ifs at e1 with c1 c2
      exact ⟨c2, (congrArg Fin.val (Fx.ind.inj e1)).symm⟩
    rw [mem_tr] at hg
    rcases hg with ⟨a', ha, hg⟩ | ⟨f, hf, hg⟩ | ⟨i, hi, hg⟩ | ⟨a', ha, i, hi, hg⟩ | ⟨-, hg⟩
    · unfold t1 at hg
      split_ifs at hg with c <;> rw [List.mem_singleton.mp hg] at k <;> simp only at k
      · rw [← k.2]; exact .inl ⟨ha, c⟩
      · omega
    · unfold t2 at hg
      split_ifs at hg with c c c
      · rw [List.mem_singleton.mp hg] at k; simp only at k; omega
      · rw [List.mem_singleton.mp hg] at k; simp only at k; omega
      · rw [List.mem_singleton.mp hg] at k; simp only at k; omega
      · exact absurd hg List.not_mem_nil
    · unfold t3 at hg
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_cons.mp hg with hg | hg
        · rw [hg] at k; exact .inr ⟨i, hi, k.2.symm⟩
        · rw [List.mem_singleton.mp hg] at k
          split_ifs at k <;> simp only at k <;> omega
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
        simp only at k; omega
    · unfold t4 at hg
      split_ifs at hg
      · rcases List.mem_cons.mp hg with hg | hg
        · rw [hg] at k; simp only at k; omega
        · rw [List.mem_singleton.mp hg] at k; simp only at k; omega
      · exact absurd hg List.not_mem_nil
    · rw [hg] at k; simp only at k; omega
  refine ⟨fun a => ?_, fun a b ne ha hb => ?_⟩
  · by_cases l : a.1 < D.1
    · have m : ∀ g ∈ t1 D a.1, g ∈ (tr D).2 := fun g hg => mem_tr.mpr (.inl ⟨_, l, hg⟩)
      by_cases c : Lr D a.1
      · exact .ind a (fact (c := (4, a.1, a.1, a.1)) (m _ (by rw [t1, if_pos c]; exact List.mem_singleton_self _)) ⟨a.2, a.2, a.2⟩)
      · exact .zero a (fact (c := (1, a.1, a.1, a.1)) (m _ (by rw [t1, if_neg c]; exact List.mem_singleton_self _)) ⟨a.2, a.2, a.2⟩)
    · obtain ⟨i, e⟩ : ∃ i, a.1 = D.1 + i := ⟨a.1 - D.1, by omega⟩
      have hi : i < kp D := by have := a.2; change a.1 < D.1 + kp D at this; omega
      refine .ind a (fact (c := (4, a.1, a.1, a.1)) (mem_tr.mpr (.inr (.inr (.inl ⟨i, hi, ?_⟩)))) ⟨a.2, a.2, a.2⟩)
      unfold t3; rw [e]; exact List.mem_append_left _ List.mem_cons_self
  · have lt {s : Bool} {c : ℕ} (hc : c < (tr D).1) (m : ((0, a.1, b.1, c), s) ∈ (tr D).2) : ∃ c, (.base (.lt a b), c) ∈ patx (tr D) :=
      ⟨s, fact m ⟨a.2, b.2, hc⟩⟩
    have ne : a.1 ≠ b.1 := fun e => ne (Fin.ext e)
    rcases ind ha with ⟨la, ca⟩ | ⟨i, hi, ea⟩ <;> rcases ind hb with ⟨lb, cb⟩ | ⟨j, hj, eb⟩
    · obtain ⟨f, hf, f1, f2, f3⟩ := G.2.1 _ la _ lb ca cb ne
      refine lt (s := f.2) a.2 (mem_tr.mpr (.inr (.inl ⟨f, hf, ?_⟩)))
      rw [t2, if_pos ⟨f1, f2 ▸ ca, f3 ▸ cb⟩, f2, f3]; exact List.mem_singleton_self _
    · refine lt (s := decide (Un D a ∧ kv D a < j)) a.2 (mem_tr.mpr (.inr (.inr (.inr (.inl ⟨_, la, j, hj, ?_⟩)))))
      rw [t4, if_pos ca, eb]; exact List.mem_cons_self
    · refine lt (s := decide (Un D b → i < kv D b)) b.2 (mem_tr.mpr (.inr (.inr (.inr (.inl ⟨_, lb, i, hi, ?_⟩)))))
      rw [t4, if_pos cb, ea]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · refine lt (s := decide (i < j)) a.2 (mem_tr.mpr (.inr (.inr (.inl ⟨i, hi, ?_⟩))))
      unfold t3; rw [ea, eb]; exact List.mem_append_right _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

end LogicUnity.CrossRepo.MainMeasPrd
