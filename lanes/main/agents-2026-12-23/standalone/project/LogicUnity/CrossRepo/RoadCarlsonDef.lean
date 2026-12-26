-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCarlsonDef; 73 of 363 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadWallsAddCore

/-! (Text of the whole file in the library; not everything it names is kept here.)

# Carlson's Definition 5.3 (*Patterns of resemblance of order 2*, 2009)

`a ∞₁ b` and `a ∞₂ b` for the ordinals with `0`, `+`, `≤` and two relations `S 1`, `S 2`; the universe may be all ordinals or an ordinal closed
under `+`, since only points below `b` and `S 1 · b` occur.

* `Covers`: covering of a finite structure (Definition 5.2). `Inf₁`, `Inf₂`: the definition as printed.
* `Refl₁`, `Refl₂`, `Up`: the same with the covering as a map; `inf₁_iff`, `inf₂_iff`.

One word differs from the print: clause 2 for `k = 2` ends there with "cofinally many closed subsets `Y` below `b` such that `X ∪ Y` is closed".
Here `Y` is finite and `X ∪ Y` closed, as in the premise of the clause and in his proofs. See `not_literal`.
-/

namespace LogicUnity.CrossRepo.RoadCarlson

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddCore

abbrev O := Ordinal.{0}

variable {S T : Rows} {X Y Z U : Finset O} {a b : O} {h : O → O} {n : ℕ}

/-- `U` is a covering of the finite structure with the points `Z`, the order and the sums of ordinals, and the relations `T 1`, `T 2`. -/
def Covers (S : Rows) (U Z : Finset O) (T : Rows) : Prop := ∃ h : O → O, (∀ x ∈ Z, ∀ y ∈ Z, x < y → h x < h y) ∧ Z.image h = U ∧
  (∀ x ∈ Z, ∀ y ∈ Z, ∀ z ∈ Z, h x + h y = h z ↔ x + y = z) ∧ (∀ x ∈ Z, h x = 0 ↔ x = 0) ∧
  ∀ x ∈ Z, ∀ y ∈ Z, ∀ k, 1 ≤ k → k ≤ 2 → T k x y → S k (h x) (h y)

/-- For cofinally many `Y` below `c`, `X ∪ Y` is closed and a covering of the structure `(Z, T)`. -/
def Cof (S : Rows) (X Z : Finset O) (T : Rows) (c : O) : Prop := ∀ δ < c, ∃ Y : Finset O, (∀ y ∈ Y, δ < y ∧ y < c) ∧
  AddClosed ((X ∪ Y : Finset O) : Set O) ∧ Covers S (X ∪ Y) Z T

/-- Clause 2 for `k = 2`. A finite structure that has a covering is, up to isomorphism, a closed set `Z` of ordinals with relations `T`. -/
def Up (S : Rows) (a b : O) : Prop := ∀ (X Z : Finset O) (T : Rows), (∀ x ∈ X, x < a) → AddClosed (Z : Set O) →
  Cof S X Z T a → Cof S X Z T b

/-- Clause 1 with the covering as a map; the marks `y ≤₁ b` are kept if `m`. -/
def Rf (m : Prop) (S : Rows) (a b : O) : Prop := a ≤ b ∧ ∀ X Y : Finset O, (∀ x ∈ X, x < a) → (∀ y ∈ Y, a ≤ y ∧ y < b) →
  AddClosed ((X ∪ Y : Finset O) : Set O) → ∃ h : O → O, ACov S 2 (X ∪ Y) h ∧ (∀ x ∈ X, h x = x) ∧
    ∀ y ∈ Y, (∀ x ∈ X, x < h y) ∧ h y < a ∧ (m → S 1 y b → S 1 (h y) a)

/-! ### Coverings as maps -/

lemma zero_iff (hZ : AddClosed (Z : Set O)) (c : ACov S n Z h) {x : O} (hx : x ∈ Z) : h x = 0 ↔ x = 0 := by
  have := add_iff hZ c hx hx hx
  simpa using this

lemma image_closed (hZ : AddClosed (Z : Set O)) (c : ACov S n Z h) : AddClosed ((Z.image h : Finset O) : Set O) := by
  intro z hz d
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
  have h0 : x ≠ 0 := fun e => by
    obtain ⟨a, _, l, -⟩ := d
    rw [(zero_iff hZ c hx).2 e] at l; exact absurd l not_lt_zero
  have ni : ¬ Ind x := fun hi => by
    obtain ⟨a, b, l1, l2, e⟩ := d
    exact Ind.not_split (c.ind x hx hi) l1 l2 e
  obtain ⟨a, ha, b, hb, l1, l2, e⟩ := hZ x hx (split h0 ni)
  have mem : ∀ {x}, x ∈ Z → h x ∈ ((Z.image h : Finset O) : Set O) := fun h' => Finset.mem_coe.2 (Finset.mem_image_of_mem h h')
  exact ⟨_, mem ha, _, mem hb, c.mono a ha x hx l1, c.mono b hb x hx l2, c.add a ha b hb x hx e⟩

/-- A covering, as a map that keeps order, sums and indecomposable points. -/
theorem covers_iff (hZ : AddClosed (Z : Set O)) : (AddClosed (U : Set O) ∧ Covers S U Z T) ↔
    ∃ h, ACov S 0 Z h ∧ Z.image h = U ∧ ∀ x ∈ Z, ∀ y ∈ Z, ∀ k, 1 ≤ k → k ≤ 2 → T k x y → S k (h x) (h y) := by
  constructor
  · rintro ⟨hU, h, m, rfl, s, z, r⟩
    have back : ∀ x ∈ Z, ∀ y ∈ Z, h x < h y → x < y := fun x hx y hy l => by
      by_contra q
      rcases (not_lt.1 q).eq_or_lt with rfl | q
      · exact l.false
      · exact (m y hy x hx q).not_gt l
    refine ⟨h, ⟨m, fun h0 => (z 0 h0).2 rfl, fun x hx y hy z hz => (s x hx y hy z hz).2, fun x hx hi => ?_, fun _ _ _ _ k h1 h2 => by omega⟩, rfl, r⟩
    by_contra no
    have h0 : h x ≠ 0 := fun e => hi.1 ((z x hx).1 e)
    obtain ⟨p, hp, q, hq, l1, l2, e⟩ := hU _ (Finset.mem_coe.2 (Finset.mem_image_of_mem h hx)) (split h0 no)
    obtain ⟨p, hp', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    obtain ⟨q, hq', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    exact Ind.not_split hi (back _ hp' _ hx l1) (back _ hq' _ hx l2) ((s p hp' q hq' x hx).1 e)
  · rintro ⟨h, c, rfl, r⟩
    exact ⟨image_closed hZ c, h, c.mono, rfl, fun x hx y hy z hz => add_iff hZ c hx hy hz, fun x hx => zero_iff hZ c hx, r⟩

lemma acov_two (c : ACov S 0 Z h) (r : ∀ x ∈ Z, ∀ y ∈ Z, ∀ k, 1 ≤ k → k ≤ 2 → S k x y → S k (h x) (h y)) : ACov S 2 Z h :=
  ⟨c.mono, c.zero, c.add, c.ind, r⟩

lemma acov_zero (c : ACov S 2 Z h) : ACov S 0 Z h := ⟨c.mono, c.zero, c.add, c.ind, fun _ _ _ _ k h1 h2 => by omega⟩

/-- A covering of `X ∪ Y` onto `X ∪ Y'` is the identity on `X`. -/
lemma fix {Y' : Finset O} (m : ∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, x < y → h x < h y) (e : (X ∪ Y).image h = X ∪ Y') (l : ∀ x ∈ X, ∀ y ∈ Y, x < y)
    (l' : ∀ x ∈ X, ∀ y ∈ Y', x < y) : ∀ x ∈ X, h x = x := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro hx
    have hx' : x ∈ X ∪ Y := Finset.mem_union_left _ hx
    have le : h x ≤ x := by
      have : x ∈ (X ∪ Y).image h := e ▸ Finset.mem_union_left _ hx
      obtain ⟨z, hz, ez⟩ := Finset.mem_image.1 this
      rcases lt_trichotomy z x with q | rfl | q
      · have zX : z ∈ X := (Finset.mem_union.1 hz).resolve_right fun hy => (l x hx z hy).not_gt q
        exact absurd (ez.symm.trans (ih z q zX)) q.ne'
      · exact ez.le
      · exact ((m x hx' z hz q).trans_eq ez).le
    by_contra ne
    have lt := lt_of_le_of_ne le ne
    have : h x ∈ X ∪ Y' := e ▸ Finset.mem_image_of_mem h hx'
    have hX : h x ∈ X := (Finset.mem_union.1 this).resolve_right fun hy => (l' x hx _ hy).not_gt lt
    exact (m _ (Finset.mem_union_left _ hX) _ hx' lt).ne (ih _ lt hX)

end LogicUnity.CrossRepo.RoadCarlson
