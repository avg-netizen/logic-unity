import LogicUnity.CrossRepo.RoadWallsAddCore
import LogicUnity.CrossRepo.RoadWallsAddTwo

/-!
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

/-- `a ∞₁ b`, as printed. -/
def Inf₁ (S : Rows) (a b : O) : Prop := a ≤ b ∧ ∀ X Y : Finset O, (∀ x ∈ X, x < a) → (∀ y ∈ Y, a ≤ y ∧ y < b) →
  AddClosed ((X ∪ Y : Finset O) : Set O) → ∃ Y' : Finset O, (∀ y ∈ Y', y < a) ∧ (∀ x ∈ X, ∀ y ∈ Y', x < y) ∧
    AddClosed ((X ∪ Y' : Finset O) : Set O) ∧ Covers S (X ∪ Y') (X ∪ Y) S

/-- For cofinally many `Y` below `c`, `X ∪ Y` is closed and a covering of the structure `(Z, T)`. -/
def Cof (S : Rows) (X Z : Finset O) (T : Rows) (c : O) : Prop := ∀ δ < c, ∃ Y : Finset O, (∀ y ∈ Y, δ < y ∧ y < c) ∧
  AddClosed ((X ∪ Y : Finset O) : Set O) ∧ Covers S (X ∪ Y) Z T

/-- Clause 2 for `k = 2`. A finite structure that has a covering is, up to isomorphism, a closed set `Z` of ordinals with relations `T`. -/
def Up (S : Rows) (a b : O) : Prop := ∀ (X Z : Finset O) (T : Rows), (∀ x ∈ X, x < a) → AddClosed (Z : Set O) →
  Cof S X Z T a → Cof S X Z T b

/-- `a ∞₂ b`, as printed. -/
def Inf₂ (S : Rows) (a b : O) : Prop := (a ≤ b ∧ ∀ X Y : Finset O, (∀ x ∈ X, x < a) → (∀ y ∈ Y, a ≤ y ∧ y < b) →
  AddClosed ((X ∪ Y : Finset O) : Set O) → ∃ Y' : Finset O, (∀ y ∈ Y', y < a) ∧ (∀ x ∈ X, ∀ y ∈ Y', x < y) ∧
    AddClosed ((X ∪ Y' : Finset O) : Set O) ∧ Covers S (X ∪ Y') (X ∪ Y) S ∧
    ∀ (i : ℕ) (hi : i < Y.card) (hi' : i < Y'.card), S 1 (Y.orderEmbOfFin rfl ⟨i, hi⟩) b → S 1 (Y'.orderEmbOfFin rfl ⟨i, hi'⟩) a) ∧ Up S a b

/-- Clause 1 with the covering as a map; the marks `y ≤₁ b` are kept if `m`. -/
def Rf (m : Prop) (S : Rows) (a b : O) : Prop := a ≤ b ∧ ∀ X Y : Finset O, (∀ x ∈ X, x < a) → (∀ y ∈ Y, a ≤ y ∧ y < b) →
  AddClosed ((X ∪ Y : Finset O) : Set O) → ∃ h : O → O, ACov S 2 (X ∪ Y) h ∧ (∀ x ∈ X, h x = x) ∧
    ∀ y ∈ Y, (∀ x ∈ X, x < h y) ∧ h y < a ∧ (m → S 1 y b → S 1 (h y) a)

abbrev Refl₁ := Rf False
abbrev Refl₂ := Rf True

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

lemma image_right {Y' : Finset O} (m : ∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, x < y → h x < h y) (e : (X ∪ Y).image h = X ∪ Y') (l : ∀ x ∈ X, ∀ y ∈ Y, x < y)
    (l' : ∀ x ∈ X, ∀ y ∈ Y', x < y) : Y.image h = Y' := by
  have id := fix m e l l'
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    have : h y ∈ X ∪ Y' := e ▸ Finset.mem_image_of_mem h (Finset.mem_union_right _ hy)
    refine (Finset.mem_union.1 this).resolve_left fun hX => ?_
    have := m _ (Finset.mem_union_left _ hX) _ (Finset.mem_union_right _ hy) (l _ hX _ hy)
    rw [id _ hX] at this; exact this.false
  · intro hz
    have : z ∈ (X ∪ Y).image h := e ▸ Finset.mem_union_right _ hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 this
    refine Finset.mem_image_of_mem h ((Finset.mem_union.1 hy).resolve_left fun hX => ?_)
    have := l' _ hX _ hz
    rw [id _ hX] at this; exact this.false

/-- The `i`-th element of the image is the image of the `i`-th element. -/
lemma nth {Y' : Finset O} (m : ∀ x ∈ Y, ∀ y ∈ Y, x < y → h x < h y) (e : Y.image h = Y') (i : ℕ) (hi : i < Y.card) (hi' : i < Y'.card) :
    Y'.orderEmbOfFin rfl ⟨i, hi'⟩ = h (Y.orderEmbOfFin rfl ⟨i, hi⟩) := by
  have c : Y'.card = Y.card := by
    rw [← e]; exact Finset.card_image_of_injOn fun x hx y hy q => by
      rcases lt_trichotomy x y with l | l | l
      · exact absurd q (m x hx y hy l).ne
      · exact l
      · exact absurd q (m y hy x hx l).ne'
  have := Finset.orderEmbOfFin_unique (s := Y') (k := Y.card) c (f := fun j => h (Y.orderEmbOfFin rfl j))
    (fun j => e ▸ Finset.mem_image_of_mem h (Finset.orderEmbOfFin_mem _ _ _))
    (fun j j' l => m _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _) ((Y.orderEmbOfFin rfl).strictMono l))
  have t := congrFun this ⟨i, hi⟩
  refine Eq.trans ?_ t.symm
  clear this t
  revert hi hi'
  generalize Y.card = q at c
  subst c
  intro hi hi'; rfl

theorem inf₁_iff : Inf₁ S a b ↔ Refl₁ S a b := by
  refine and_congr_right fun _ => forall_congr' fun X => forall_congr' fun Y => forall_congr' fun hX => forall_congr' fun hY =>
    forall_congr' fun hc => ?_
  have l : ∀ x ∈ X, ∀ y ∈ Y, x < y := fun x hx y hy => (hX x hx).trans_le (hY y hy).1
  constructor
  · rintro ⟨Y', h1, h2, h3, h4⟩
    obtain ⟨h, c, e, r⟩ := (covers_iff hc).1 ⟨h3, h4⟩
    have e' := image_right c.mono e l h2
    refine ⟨h, acov_two c r, fix c.mono e l h2, fun y hy => ?_⟩
    have : h y ∈ Y' := e' ▸ Finset.mem_image_of_mem h hy
    exact ⟨fun x hx => h2 x hx _ this, h1 _ this, False.elim⟩
  · rintro ⟨h, c, i, r⟩
    have e : (X ∪ Y).image h = X ∪ Y.image h := by
      rw [Finset.image_union]; congr 1
      ext z; simp only [Finset.mem_image]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ (i x hx).symm ▸ hx, fun hz => ⟨z, hz, i z hz⟩⟩
    obtain ⟨h3, h4⟩ := (covers_iff (T := S) hc).2 ⟨h, acov_zero c, e, c.row⟩
    refine ⟨Y.image h, fun y hy => ?_, fun x hx y hy => ?_, h3, h4⟩ <;> obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy
    · exact (r y hy').2.1
    · exact (r y hy').1 x hx

theorem inf₂_iff : Inf₂ S a b ↔ Refl₂ S a b ∧ Up S a b := by
  refine and_congr_left fun _ => and_congr_right fun _ => forall_congr' fun X => forall_congr' fun Y => forall_congr' fun hX =>
    forall_congr' fun hY => forall_congr' fun hc => ?_
  have l : ∀ x ∈ X, ∀ y ∈ Y, x < y := fun x hx y hy => (hX x hx).trans_le (hY y hy).1
  constructor
  · rintro ⟨Y', h1, h2, h3, h4, h5⟩
    obtain ⟨h, c, e, r⟩ := (covers_iff hc).1 ⟨h3, h4⟩
    have e' := image_right c.mono e l h2
    refine ⟨h, acov_two c r, fix c.mono e l h2, fun y hy => ?_⟩
    have hy' : h y ∈ Y' := e' ▸ Finset.mem_image_of_mem h hy
    refine ⟨fun x hx => h2 x hx _ hy', h1 _ hy', fun _ s => ?_⟩
    have : y ∈ Set.range (Y.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hy
    obtain ⟨⟨i, hi⟩, rfl⟩ := this
    have m : ∀ x ∈ Y, ∀ y ∈ Y, x < y → h x < h y := fun x hx y hy =>
      c.mono x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)
    have hi' : i < Y'.card := by
      rw [← e', Finset.card_image_of_injOn]
      · exact hi
      · intro x hx y hy q
        rcases lt_trichotomy x y with l | l | l
        · exact absurd q (m x hx y hy l).ne
        · exact l
        · exact absurd q (m y hy x hx l).ne'
    rw [← nth m e' i hi hi']; exact h5 i hi hi' s
  · rintro ⟨h, c, i, r⟩
    have e : (X ∪ Y).image h = X ∪ Y.image h := by
      rw [Finset.image_union]; congr 1
      ext z; simp only [Finset.mem_image]
      exact ⟨fun ⟨x, hx, e⟩ => e ▸ (i x hx).symm ▸ hx, fun hz => ⟨z, hz, i z hz⟩⟩
    obtain ⟨h3, h4⟩ := (covers_iff (T := S) hc).2 ⟨h, acov_zero c, e, c.row⟩
    refine ⟨Y.image h, fun y hy => ?_, fun x hx y hy => ?_, h3, h4, fun j hj hj' s => ?_⟩
    · obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy; exact (r y hy').2.1
    · obtain ⟨y, hy', rfl⟩ := Finset.mem_image.1 hy; exact (r y hy').1 x hx
    · rw [nth (fun x hx y hy => c.mono x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)) rfl j hj hj']
      exact (r _ (Finset.orderEmbOfFin_mem _ _ _)).2.2 trivial s

/-! ### The misprint -/

lemma ind_one : Ind (1 : O) := ⟨one_ne_zero, isPrincipal_add_one⟩

/-- The sums among `1, p, p + 1`. -/
lemma sums {p x y z : O} (hp : Ind p) (p1 : 1 < p) (hx : x = 1 ∨ x = p ∨ x = p + 1) (hy : y = 1 ∨ y = p ∨ y = p + 1)
    (hz : z = 1 ∨ z = p ∨ z = p + 1) (e : x + y = z) : (x = 1 ∧ y = p ∧ z = p) ∨ (x = p ∧ y = 1 ∧ z = p + 1) ∨ (x = 1 ∧ y = p + 1 ∧ z = p + 1) := by
  have pp : p < p + 1 := by simp
  have p0 : (0 : O) < p := zero_lt_one.trans p1
  have x1 : 1 ≤ x := by rcases hx with rfl | rfl | rfl; exacts [le_rfl, p1.le, (p1.trans pp).le]
  have y1 : 1 ≤ y := by rcases hy with rfl | rfl | rfl; exacts [le_rfl, p1.le, (p1.trans pp).le]
  have lx : x < z := e ▸ (lt_add_iff_pos_right x).2 (zero_lt_one.trans_le y1)
  have ly : y ≤ z := e ▸ le_add_self
  rcases hz with rfl | rfl | rfl
  · exact absurd lx x1.not_gt
  · have hx1 : x = 1 := by
      rcases hx with h | h | h
      · exact h
      · exact absurd lx (h ▸ lt_irrefl _)
      · exact absurd lx (h ▸ pp.not_gt)
    rcases hy with h | h | h
    · rw [h, hx1] at e; exact absurd e (Ind.not_split hp p1 p1)
    · exact .inl ⟨hx1, h, rfl⟩
    · exact absurd ly (h ▸ pp).not_ge
  · rcases hy with h | h | h
    · rw [h] at e; exact .inr (.inl ⟨by simpa using e, h, rfl⟩)
    · exfalso
      rw [h] at e
      rcases hx with g | g | g
      · rw [g, hp.absorb p1] at e; exact pp.ne e
      · rw [g] at e; exact p1.ne' (add_left_cancel e)
      · exact absurd lx (g ▸ lt_irrefl _)
    · rcases hx with g | g | g
      · exact .inr (.inr ⟨g, h, rfl⟩)
      · exfalso; rw [g, h] at e; exact (p1.trans pp).ne' (add_left_cancel e)
      · exact absurd lx (g ▸ lt_irrefl _)

/-- **With "`Y` closed" in the conclusion, as printed, clause 2 would hold for no `a` that is a limit of indecomposable points**: `X = {1}` and the
pattern of `1, ω, ω + 1`. -/
theorem not_literal (ha : ∀ δ < a, ∃ p, δ < p ∧ p < a ∧ Ind p) (h1 : 1 < a) (ab : a ≤ b) :
    ¬ ∀ (X Z : Finset O) (T : Rows), (∀ x ∈ X, x < a) → AddClosed (Z : Set O) → Cof S X Z T a →
      ∀ δ < b, ∃ Y : Finset O, (∀ y ∈ Y, δ < y ∧ y < b) ∧ AddClosed (Y : Set O) ∧ AddClosed ((X ∪ Y : Finset O) : Set O) ∧ Covers S (X ∪ Y) Z T := by
  have cl : ∀ {p : O}, Ind p → 1 < p → AddClosed (({1, p, p + 1} : Finset O) : Set O) := by
    intro p hp p1 x hx d
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with h | h | h
    · obtain ⟨u, v, hu, hv, e⟩ := d; exact absurd e (Ind.not_split (h ▸ ind_one) hu hv)
    · obtain ⟨u, v, hu, hv, e⟩ := d; exact absurd e (Ind.not_split (h ▸ hp) hu hv)
    · rw [h]; exact ⟨p, .inr (.inl rfl), 1, .inl rfl, by simp, p1.trans (by simp), rfl⟩
  have lim : ∀ {p : O}, Ind p → 1 < p → ∀ x < p, x + 1 < p := fun hp p1 x hx => hp.2 hx p1
  have w1 : (1 : O) < ω := one_lt_omega0
  have iw : Ind (ω : O) := ⟨omega0_ne_zero, isPrincipal_add_omega0⟩
  have ww : (ω : O) < ω + 1 := by simp
  have n1 : (ω : O) ≠ 1 := w1.ne'
  have n2 : (ω : O) + 1 ≠ 1 := (w1.trans ww).ne'
  have n3 : (ω : O) + 1 ≠ ω := ww.ne'
  intro H
  have cof : Cof S {1} {1, ω, ω + 1} (fun _ _ _ => False) a := by
    intro δ hδ
    obtain ⟨p, p1, p2, hp⟩ := ha (max δ 1) (max_lt hδ h1)
    obtain ⟨q, q1, q2, hq⟩ := ha p p2
    have p0 : 1 < p := (le_max_right _ _).trans_lt p1
    have pd : δ < p := (le_max_left _ _).trans_lt p1
    have pp : p < p + 1 := by simp
    have pa : p + 1 < a := (lim hq (p0.trans q1) p q1).trans q2
    have e : ({1} ∪ {p, p + 1} : Finset O) = {1, p, p + 1} := by ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨{p, p + 1}, fun y hy => ?_, e ▸ cl hp p0, ?_⟩
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨pd, p2⟩
      · rw [Finset.mem_singleton.1 hy]; exact ⟨pd.trans pp, pa⟩
    rw [e]
    let g : O → O := fun x => if x = 1 then 1 else if x = ω then p else p + 1
    have g1 : g 1 = 1 := by simp [g]
    have g2 : g ω = p := by simp [g, n1]
    have g3 : g (ω + 1) = p + 1 := by simp only [g, if_neg n2, if_neg n3]
    refine ((covers_iff (T := fun _ _ _ => False) (cl iw w1)).2 ⟨g, ⟨?_, ?_, ?_, ?_, fun _ _ _ _ k h1 h2 => by omega⟩, ?_, fun _ _ _ _ _ _ _ h => h.elim⟩).2
    · intro x hx y hy l
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with h | h | h <;> rcases hy with h' | h' | h' <;> rw [h, h'] at l ⊢
      · exact absurd l (lt_irrefl _)
      · rw [g1, g2]; exact p0
      · rw [g1, g3]; exact p0.trans pp
      · exact absurd l w1.not_gt
      · exact absurd l (lt_irrefl _)
      · rw [g2, g3]; exact pp
      · exact absurd l (w1.trans ww).not_gt
      · exact absurd l ww.not_gt
      · exact absurd l (lt_irrefl _)
    · intro h0
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with h | h | h
      · exact absurd h zero_ne_one
      · exact absurd h.symm omega0_ne_zero
      · exact absurd h (zero_lt_one.trans (w1.trans ww)).ne
    · intro x hx y hy z hz e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      rcases sums iw w1 hx hy hz e with ⟨h, h', h''⟩ | ⟨h, h', h''⟩ | ⟨h, h', h''⟩ <;> rw [h, h', h'']
      · rw [g1, g2]; exact hp.absorb p0
      · rw [g1, g2, g3]
      · rw [g1, g3, ← add_assoc, hp.absorb p0]
    · intro x hx hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h <;> rw [h] at hi ⊢
      · rw [g1]; exact ind_one
      · rw [g2]; exact hp
      · exact absurd rfl (Ind.not_split hi ww (w1.trans ww))
    · rw [Finset.image_insert, Finset.image_insert, Finset.image_singleton, g1, g2, g3]
  obtain ⟨Y, h2, h3, -, h, m, e, s, -, -⟩ := H {1} {1, ω, ω + 1} _ (by simpa using h1) (cl iw w1) cof 1 (h1.trans_le ab)
  have mem : ∀ {x}, x ∈ ({1, ω, ω + 1} : Finset O) → h x ∈ ({1} ∪ Y : Finset O) := fun hx => e ▸ Finset.mem_image_of_mem h hx
  have o1 : (1 : O) ∈ ({1, ω, ω + 1} : Finset O) := by simp
  have o2 : (ω : O) ∈ ({1, ω, ω + 1} : Finset O) := by simp
  have o3 : (ω : O) + 1 ∈ ({1, ω, ω + 1} : Finset O) := by simp
  have pre : ∀ u ∈ ({1} ∪ Y : Finset O), u = h 1 ∨ u = h ω ∨ u = h (ω + 1) := fun u hu => by
    rw [← e] at hu
    obtain ⟨x, hx, ex⟩ := Finset.mem_image.1 hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with q | q | q <;> rw [← ex, q] <;> simp
  have m1 := m 1 o1 ω o2 w1
  have m2 := m ω o2 (ω + 1) o3 ww
  have big : ∀ u ∈ Y, 1 < u := fun u hu => (h2 u hu).1
  have ge : 1 ≤ h 1 := by
    rcases Finset.mem_union.1 (mem o1) with q | q
    · exact (Finset.mem_singleton.1 q).ge
    · exact (big _ q).le
  have h11 : h 1 = 1 := by
    rcases pre 1 (by simp) with q | q | q
    · exact q.symm
    · rw [← q] at m1; exact absurd m1 ge.not_gt
    · rw [← q] at m2; exact absurd (m1.trans m2) ge.not_gt
  rw [h11] at m1
  have sm : h ω + 1 = h (ω + 1) := by have := (s ω o2 1 o1 (ω + 1) o3).2 rfl; rwa [h11] at this
  have my : h (ω + 1) ∈ Y := (Finset.mem_union.1 (mem o3)).resolve_left fun q => (m1.trans m2).ne' (Finset.mem_singleton.1 q)
  obtain ⟨u, hu, v, hv, l1, l2, e2⟩ := h3 _ (Finset.mem_coe.2 my) ⟨h ω, 1, m2, m1.trans m2, sm⟩
  have only : ∀ u ∈ Y, u < h (ω + 1) → u = h ω := fun u hu l => by
    rcases pre u (Finset.mem_union_right _ hu) with q | q | q
    · exact absurd (big u hu) (by rw [q, h11]; exact lt_irrefl _)
    · exact q
    · exact absurd l (q ▸ lt_irrefl _)
  rw [only u hu l1, only v hv l2, ← sm] at e2
  exact absurd (add_left_cancel e2) m1.ne'

#print axioms not_literal
#print axioms inf₁_iff
#print axioms inf₂_iff

end LogicUnity.CrossRepo.RoadCarlson
