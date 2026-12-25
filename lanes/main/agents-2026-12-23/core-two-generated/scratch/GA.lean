import LogicUnity.CrossRepo.RoadCarlsonElem

/-!
# Reflection inside a set of ordinals, and the comparison of two reflecting sets

`H` is a set of ordinals. `Rl m S H a b` is clause 1 of `a ∞ₖ b` with all points taken in `H` (with the marks `y ≤₁ b` if `m`), `Ul S H a b` is
clause 2. They speak of the part of `H` below `b` only. So in two sets in which the relations are given by these clauses (`Gen`), the relations
are determined by the order type, by recursion: an isomorphism onto an initial segment (`Ini`) keeps sums (`Ini.add`) and relations (`Ini.row`).
-/

namespace LogicUnity.CrossRepo.RoadCoreGen

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddCore

abbrev O := Ordinal.{0}

variable {S T : Rows} {H H' : Set O} {X Y Z Z₀ Z₁ U V : Finset O} {a b a' b' : O} {h e r r' : O → O} {m : Prop}

/-- `h` covers the finite structure on `Z` with the relations `T`. -/
def PCov (S : Rows) (Z : Finset O) (T : Rows) (h : O → O) : Prop := ACov S 0 Z h ∧
  ∀ x ∈ Z, ∀ y ∈ Z, ∀ k, 1 ≤ k → k ≤ 2 → T k x y → S k (h x) (h y)

/-- Clause 1 inside `H`. -/
def Rl (m : Prop) (S : Rows) (H : Set O) (a b : O) : Prop := ∀ X Y : Finset O, (∀ x ∈ X, x ∈ H ∧ x < a) →
  (∀ y ∈ Y, y ∈ H ∧ a ≤ y ∧ y < b) → AddClosed ((X ∪ Y : Finset O) : Set O) → ∃ h : O → O, ACov S 2 (X ∪ Y) h ∧ (∀ x ∈ X, h x = x) ∧
    ∀ y ∈ Y, h y ∈ H ∧ (∀ x ∈ X, x < h y) ∧ h y < a ∧ (m → S 1 y b → S 1 (h y) a)

/-- The structure `T` on `Z₀ ∪ Z₁` has coverings in `H` that are `e` on `Z₀` and put `Z₁` below `c`, above each point of `H` below `c`. -/
def Cf (S : Rows) (H : Set O) (Z₀ Z₁ : Finset O) (T : Rows) (e : O → O) (c : O) : Prop := ∀ δ ∈ H, δ < c → ∃ h : O → O,
  PCov S (Z₀ ∪ Z₁) T h ∧ (∀ z ∈ Z₀, h z = e z) ∧ ∀ z ∈ Z₁, h z ∈ H ∧ δ < h z ∧ h z < c

/-- Clause 2 inside `H`. Relations of row one from `Z₀` to `Z₁` are not asked for: they follow from `x ≤₁ b` by betweenness where they are needed. -/
def Ul (S : Rows) (H : Set O) (a b : O) : Prop := ∀ (Z₀ Z₁ : Finset O) (T : Rows) (e : O → O), AddClosed ((Z₀ ∪ Z₁ : Finset O) : Set O) →
  (∀ x ∈ Z₀, ∀ y ∈ Z₁, ¬ T 1 x y) → (∀ z ∈ Z₀, e z ∈ H ∧ e z < a) → Cf S H Z₀ Z₁ T e a → Cf S H Z₀ Z₁ T e b

/-- Closed under sums and terms. -/
structure Cl (H : Set O) : Prop where
  zero : (0 : O) ∈ H
  add : ∀ x ∈ H, ∀ y ∈ H, x + y ∈ H
  sub : ∀ x ∈ H, ∀ d, x + d ∈ H → d ∈ H
  spl : ∀ x ∈ H, x ≠ 0 → ¬ Ind x → ∃ p ∈ H, ∃ q ∈ H, p < x ∧ q < x ∧ p + q = x

/-- The relations between points of `H` are those given by reflection in `H`. -/
structure Gen (S : Rows) (H : Set O) : Prop extends Cl H where
  one : ∀ a ∈ H, ∀ b ∈ H, a < b → (S 1 a b ↔ Rl False S H a b)
  two : ∀ a ∈ H, ∀ b ∈ H, a < b → (S 2 a b ↔ Rl True S H a b ∧ Ul S H a b)

/-! ### Partial isomorphisms -/

/-- `r` and `r'` are isomorphisms between the parts of `H` below `b` and of `H'` below `b'`. -/
structure PI (S : Rows) (H H' : Set O) (r r' : O → O) (b b' : O) : Prop where
  m : ∀ x ∈ H, x < b → r x ∈ H' ∧ r x < b' ∧ r' (r x) = x
  m' : ∀ x ∈ H', x < b' → r' x ∈ H ∧ r' x < b ∧ r (r' x) = x
  mono : ∀ x ∈ H, ∀ y ∈ H, x < b → y < b → x < y → r x < r y
  mono' : ∀ x ∈ H', ∀ y ∈ H', x < b' → y < b' → x < y → r' x < r' y
  add : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < b → y < b → z < b → x + y = z → r x + r y = r z
  add' : ∀ x ∈ H', ∀ y ∈ H', ∀ z ∈ H', x < b' → y < b' → z < b' → x + y = z → r' x + r' y = r' z
  ind : ∀ x ∈ H, x < b → Ind x → Ind (r x)
  ind' : ∀ x ∈ H', x < b' → Ind x → Ind (r' x)
  row : ∀ x ∈ H, ∀ y ∈ H, x < b → y < b → ∀ k, 1 ≤ k → k ≤ 2 → S k x y → S k (r x) (r y)
  row' : ∀ x ∈ H', ∀ y ∈ H', x < b' → y < b' → ∀ k, 1 ≤ k → k ≤ 2 → S k x y → S k (r' x) (r' y)

namespace PI
variable (p : PI S H H' r r' b b')
include p

lemma symm : PI S H' H r' r b' b := ⟨p.m', p.m, p.mono', p.mono, p.add', p.add, p.ind', p.ind, p.row', p.row⟩

lemma lt_iff {x y : O} (hx : x ∈ H) (hy : y ∈ H) (xb : x < b) (yb : y < b) : r x < r y ↔ x < y := by
  refine ⟨fun l => ?_, p.mono x hx y hy xb yb⟩
  by_contra no
  rcases (not_lt.1 no).eq_or_lt with rfl | l'
  · exact l.false
  · exact l.not_gt (p.mono y hy x hx yb xb l')

lemma zero (h0 : (0 : O) ∈ H) (b0 : 0 < b) : r 0 = 0 := by
  have := p.add 0 h0 0 h0 0 h0 b0 b0 b0 (add_zero 0)
  exact add_left_cancel (this.trans (add_zero _).symm)

lemma closed (hW : ∀ x ∈ Z, x ∈ H' ∧ x < b') (hc : AddClosed (Z : Set O)) : AddClosed ((Z.image r' : Finset O) : Set O) := by
  intro x hx ex
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  obtain ⟨u, v, l1, l2, e⟩ := ex
  have ni : ¬ Ind y := fun hi => Ind.not_split (p.ind' y (hW y hy).1 (hW y hy).2 hi) l1 l2 e
  have n0 : y ≠ 0 := by
    rintro rfl
    have b0 := (hW 0 hy).2
    rw [p.symm.zero (hW 0 hy).1 b0] at l1
    exact not_lt_zero l1
  obtain ⟨c, hc', d, hd, l3, l4, e'⟩ := hc y hy (split n0 ni)
  have C := hW c hc'; have D := hW d hd; have Y := hW y hy
  exact ⟨r' c, by exact_mod_cast Finset.mem_image_of_mem r' hc', r' d, by exact_mod_cast Finset.mem_image_of_mem r' hd,
    p.mono' _ C.1 _ Y.1 C.2 Y.2 l3, p.mono' _ D.1 _ Y.1 D.2 Y.2 l4, p.add' _ C.1 _ D.1 _ Y.1 C.2 D.2 Y.2 e'⟩

/-- Clause 1 passes along `r`. -/
theorem rl (aH : a ∈ H) (ab : a < b) (mk : m → ∀ y ∈ H', y < b' → S 1 y b' → S 1 (r' y) b) (q : Rl m S H a b) : Rl m S H' (r a) b' := by
  intro X Y hX hY hc
  have ra := p.m a aH ab
  have hX' : ∀ x ∈ X, x ∈ H' ∧ x < b' := fun x hx => ⟨(hX x hx).1, (hX x hx).2.trans ra.2.1⟩
  have hY' : ∀ x ∈ Y, x ∈ H' ∧ x < b' := fun x hx => ⟨(hY x hx).1, (hY x hx).2.2⟩
  have hU : ∀ x ∈ X ∪ Y, x ∈ H' ∧ x < b' := fun x hx => (Finset.mem_union.1 hx).elim (hX' x) (hY' x)
  have up : ∀ x ∈ H', x < b' → x < r a → r' x < a := fun x hx xb l => by
    have := p.mono' x hx (r a) ra.1 xb ra.2.1 l; rwa [ra.2.2] at this
  obtain ⟨h, c, hid, hh⟩ := q (X.image r') (Y.image r') (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨(p.m' y (hX' y hy).1 (hX' y hy).2).1, up y (hX' y hy).1 (hX' y hy).2 (hX y hy).2⟩) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      have := p.m' y (hY' y hy).1 (hY' y hy).2
      refine ⟨this.1, not_lt.1 fun l => ?_, this.2.1⟩
      have := p.mono _ this.1 a aH this.2.1 ab l
      rw [(p.m' y (hY' y hy).1 (hY' y hy).2).2.2] at this
      exact this.not_ge (hY y hy).2.1) (by rw [← Finset.image_union]; exact p.closed hU hc)
  rw [← Finset.image_union] at c
  have im : ∀ x ∈ X ∪ Y, r' x ∈ (X ∪ Y).image r' := fun x hx => Finset.mem_image_of_mem r' hx
  have hh' : ∀ x ∈ X ∪ Y, h (r' x) ∈ H ∧ h (r' x) < b := fun x hx => by
    rcases Finset.mem_union.1 hx with q | q
    · rw [hid _ (Finset.mem_image_of_mem r' q)]
      have := p.m' x (hX' x q).1 (hX' x q).2; exact ⟨this.1, this.2.1⟩
    · have := hh _ (Finset.mem_image_of_mem r' q); exact ⟨this.1, this.2.2.1.trans ab⟩
  have idX : ∀ x ∈ X, r (h (r' x)) = x := fun x hx => by
    rw [hid _ (Finset.mem_image_of_mem r' hx)]; exact (p.m' x (hX' x hx).1 (hX' x hx).2).2.2
  refine ⟨fun x => r (h (r' x)), ⟨?_, fun h0 => ?_, ?_, ?_, ?_⟩, idX, fun y hy => ?_⟩
  · intro x hx y hy l
    exact p.mono _ (hh' x hx).1 _ (hh' y hy).1 (hh' x hx).2 (hh' y hy).2
      (c.mono _ (im x hx) _ (im y hy) (p.mono' x (hU x hx).1 y (hU y hy).1 (hU x hx).2 (hU y hy).2 l))
  · have e0 := p.symm.zero (hU 0 h0).1 (hU 0 h0).2
    have m0 := im 0 h0
    have := hh' 0 h0
    show r (h (r' 0)) = 0
    rw [e0] at m0 this ⊢; rw [c.zero m0] at this ⊢
    exact p.zero this.1 this.2
  · intro x hx y hy z hz e
    exact p.add _ (hh' x hx).1 _ (hh' y hy).1 _ (hh' z hz).1 (hh' x hx).2 (hh' y hy).2 (hh' z hz).2
      (c.add _ (im x hx) _ (im y hy) _ (im z hz) (p.add' x (hU x hx).1 y (hU y hy).1 z (hU z hz).1 (hU x hx).2 (hU y hy).2 (hU z hz).2 e))
  · intro x hx i
    exact p.ind _ (hh' x hx).1 (hh' x hx).2 (c.ind _ (im x hx) (p.ind' x (hU x hx).1 (hU x hx).2 i))
  · intro x hx y hy k k1 k2 s
    exact p.row _ (hh' x hx).1 _ (hh' y hy).1 (hh' x hx).2 (hh' y hy).2 k k1 k2
      (c.row _ (im x hx) _ (im y hy) k k1 k2 (p.row' x (hU x hx).1 y (hU y hy).1 (hU x hx).2 (hU y hy).2 k k1 k2 s))
  · have hy' := Finset.mem_union_right X hy
    obtain ⟨h1, h2, h3, h4⟩ := hh _ (Finset.mem_image_of_mem r' hy)
    refine ⟨(p.m _ h1 (h3.trans ab)).1, fun x hx => ?_, p.mono _ h1 _ aH (h3.trans ab) ab h3, fun hm s => ?_⟩
    · have := h2 _ (Finset.mem_image_of_mem r' hx)
      have q := p.m' x (hX' x hx).1 (hX' x hx).2
      have := p.mono _ q.1 _ h1 q.2.1 (h3.trans ab) this
      rwa [q.2.2] at this
    · exact p.row _ h1 _ aH (h3.trans ab) ab 1 le_rfl one_le_two (h4 hm (mk hm y (hY' y hy).1 (hY' y hy).2 s))

omit p in
/-- Cofinal copies pass along `r`. -/
lemma cf (p : PI S H H' r r' b b') (h0 : (0 : O) ∈ H) {c c' : O} (cb : c ≤ b)
    (hc : ∀ x ∈ H, x < c → r x < c') (hc' : ∀ x ∈ H', x < c' → x < b' ∧ r' x < c)
    (he : ∀ z ∈ Z₀, e z ∈ H ∧ e z < c) (q : Cf S H Z₀ Z₁ T e c) : Cf S H' Z₀ Z₁ T (r ∘ e) c' := by
  intro δ hδ δc
  have d := hc' δ hδ δc
  have dm := p.m' δ hδ d.1
  obtain ⟨h, ⟨c1, c2⟩, h1, h2⟩ := q (r' δ) dm.1 d.2
  have hh : ∀ z ∈ Z₀ ∪ Z₁, h z ∈ H ∧ h z < b := fun z hz => by
    rcases Finset.mem_union.1 hz with q | q
    · rw [h1 z q]; exact ⟨(he z q).1, (he z q).2.trans_le cb⟩
    · exact ⟨(h2 z q).1, (h2 z q).2.2.trans_le cb⟩
  refine ⟨fun x => r (h x), ⟨⟨?_, fun q0 => ?_, ?_, ?_, fun _ _ _ _ k k1 k2 => by omega⟩, ?_⟩, fun z hz => by simp [h1 z hz], fun z hz => ?_⟩
  · exact fun x hx y hy l => p.mono _ (hh x hx).1 _ (hh y hy).1 (hh x hx).2 (hh y hy).2 (c1.mono x hx y hy l)
  · have := hh 0 q0
    show r (h 0) = 0
    rw [c1.zero q0] at this ⊢; exact p.zero h0 this.2
  · exact fun x hx y hy z hz l => p.add _ (hh x hx).1 _ (hh y hy).1 _ (hh z hz).1 (hh x hx).2 (hh y hy).2 (hh z hz).2 (c1.add x hx y hy z hz l)
  · exact fun x hx i => p.ind _ (hh x hx).1 (hh x hx).2 (c1.ind x hx i)
  · exact fun x hx y hy k k1 k2 t => p.row _ (hh x hx).1 _ (hh y hy).1 (hh x hx).2 (hh y hy).2 k k1 k2 (c2 x hx y hy k k1 k2 t)
  · obtain ⟨q1, q2, q3⟩ := h2 z hz
    refine ⟨(p.m _ q1 (q3.trans_le cb)).1, ?_, hc _ q1 q3⟩
    have := p.mono _ dm.1 _ q1 dm.2.1 (q3.trans_le cb) q2
    rwa [dm.2.2] at this

/-- Clause 2 passes along `r`. -/
theorem ul (h0 : (0 : O) ∈ H) (h0' : (0 : O) ∈ H') (aH : a ∈ H) (ab : a < b) (q : Ul S H a b) : Ul S H' (r a) b' := by
  intro Z₀ Z₁ T e hc hT he c
  have ra := p.m a aH ab
  have he' : ∀ z ∈ Z₀, r' (e z) ∈ H ∧ r' (e z) < a := fun z hz => by
    have l := (he z hz).2.trans ra.2.1
    refine ⟨(p.m' _ (he z hz).1 l).1, ?_⟩
    have := p.mono' _ (he z hz).1 _ ra.1 l ra.2.1 (he z hz).2
    rwa [ra.2.2] at this
  have low : Cf S H Z₀ Z₁ T (r' ∘ e) a := PI.cf p.symm h0' ra.2.1.le
    (fun x hx l => by have := p.mono' x hx _ ra.1 (l.trans ra.2.1) ra.2.1 l; rwa [ra.2.2] at this)
    (fun x hx l => ⟨l.trans ab, p.mono x hx a aH (l.trans ab) ab l⟩) he c
  have up := q Z₀ Z₁ T (r' ∘ e) hc hT he' low
  have := PI.cf p h0 (c' := b') le_rfl (fun x hx l => (p.m x hx l).2.1) (fun x hx l => ⟨l, (p.m' x hx l).2.1⟩)
    (fun z hz => ⟨(he' z hz).1, (he' z hz).2.trans ab⟩) up
  intro δ hδ l
  obtain ⟨h, h1, h2, h3⟩ := this δ hδ l
  exact ⟨h, h1, fun z hz => (h2 z hz).trans (p.m' _ (he z hz).1 ((he z hz).2.trans ra.2.1)).2.2, h3⟩

end PI

/-! ### Initial segments -/

/-- `r` maps `H` onto an initial segment of `H'` and keeps the order. -/
structure Ini (H H' : Set O) (r : O → O) : Prop where
  map : ∀ x ∈ H, r x ∈ H'
  mono : ∀ x ∈ H, ∀ y ∈ H, x < y → r x < r y
  init : ∀ x ∈ H, ∀ y ∈ H', y < r x → ∃ w ∈ H, w < x ∧ r w = y

namespace Ini
variable (i : Ini H H' r)
include i

lemma inj {x y : O} (hx : x ∈ H) (hy : y ∈ H) (e : r x = r y) : x = y := by
  rcases lt_trichotomy x y with l | l | l
  · exact absurd e (i.mono x hx y hy l).ne
  · exact l
  · exact absurd e (i.mono y hy x hx l).ne'

lemma lt_iff {x y : O} (hx : x ∈ H) (hy : y ∈ H) : r x < r y ↔ x < y := by
  refine ⟨fun l => ?_, i.mono x hx y hy⟩
  by_contra no
  rcases (not_lt.1 no).eq_or_lt with rfl | l'
  · exact l.false
  · exact l.not_gt (i.mono y hy x hx l')

lemma mono' {x y : O} (hx : x ∈ H) (hy : y ∈ H) (l : x ≤ y) : r x ≤ r y := by
  rcases l.eq_or_lt with rfl | l
  · exact le_rfl
  · exact (i.mono x hx y hy l).le

/-- Every map that keeps the order lies above `r`. -/
lemma least {g : O → O} (hg : ∀ x ∈ H, g x ∈ H') (gm : ∀ x ∈ H, ∀ y ∈ H, x < y → g x < g y) : ∀ x ∈ H, r x ≤ g x := by
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro hx
    by_contra no
    obtain ⟨w, hw, wx, e⟩ := i.init x hx _ (hg x hx) (not_le.1 no)
    exact ((ih w wx hw).trans_lt (gm w hw x hx wx)).ne e

/-- `r` keeps sums. -/
theorem add (c : Cl H) (c' : Cl H') {x : O} (hx : x ∈ H) : ∀ y ∈ H, r (x + y) = r x + r y := by
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro hy
    have hxy := c.add x hx y hy
    have m := c'.add _ (i.map x hx) _ (i.map y hy)
    refine le_antisymm (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)
    · obtain ⟨w, hw, wl, ew⟩ := i.init _ hxy _ m l
      have xw : x ≤ w := by
        by_contra no
        have := i.mono w hw x hx (not_le.1 no)
        rw [ew] at this; exact this.not_ge le_self_add
      obtain ⟨d, rfl⟩ := exists_add_of_le xw
      have hd := c.sub x hx d hw
      have dy : d < y := lt_of_add_lt_add_left wl
      rw [ih d dy hd] at ew
      exact absurd (add_left_cancel ew) (i.mono d hd y hy dy).ne
    · obtain ⟨d, e⟩ := exists_add_of_le (i.mono' hx hxy le_self_add)
      rw [e] at l
      have hd : d ∈ H' := c'.sub _ (i.map x hx) d (e ▸ i.map _ hxy)
      obtain ⟨w, hw, wy, rfl⟩ := i.init y hy d hd (lt_of_add_lt_add_left l)
      rw [← ih w wy hw] at e
      exact absurd (add_left_cancel (i.inj hxy (c.add x hx w hw) e)) wy.ne'

theorem zero (c : Cl H) (c' : Cl H') : r 0 = 0 := by
  have := i.add c c' c.zero 0 c.zero
  rw [add_zero] at this
  exact add_left_cancel (this.symm.trans (add_zero _).symm)

theorem ind (c : Cl H) (c' : Cl H') {x : O} (hx : x ∈ H) : Ind (r x) ↔ Ind x := by
  constructor
  · intro h
    by_contra no
    have x0 : x ≠ 0 := by rintro rfl; exact h.1 (i.zero c c')
    obtain ⟨p, hp, q, hq, l1, l2, e⟩ := c.spl x hx x0 no
    refine Ind.not_split h (i.mono p hp x hx l1) (i.mono q hq x hx l2) ?_
    rw [← i.add c c' hp q hq, e]
  · intro h
    by_contra no
    have x0 : r x ≠ 0 := fun e => h.1 (i.inj hx c.zero (e.trans (i.zero c c').symm))
    obtain ⟨p, hp, q, hq, l1, l2, e⟩ := c'.spl _ (i.map x hx) x0 no
    obtain ⟨u, hu, l3, rfl⟩ := i.init x hx p hp l1
    obtain ⟨v, hv, l4, rfl⟩ := i.init x hx q hq l2
    rw [← i.add c c' hu v hv] at e
    exact Ind.not_split h l3 l4 (i.inj (c.add u hu v hv) hx e)

/-- **The relations are determined by the order type.** -/
theorem row (hS : presents (· ≤ 2) true S) (g : Gen S H) (g' : Gen S H') :
    ∀ b ∈ H, ∀ a ∈ H, ∀ k, 1 ≤ k → k ≤ 2 → (S k a b ↔ S k (r a) (r b)) := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro hb a ha k k1 k2
    have rb := i.map b hb
    rcases lt_trichotomy a b with ab | rfl | ba
    swap
    · exact iff_of_true (RnHardWall.rows_refl_of_allowed hS k1 k2 _) (RnHardWall.rows_refl_of_allowed hS k1 k2 _)
    swap
    · exact iff_of_false (fun s => (presented_row_le hS k2 s).not_gt ba)
        fun s => (presented_row_le hS k2 s).not_gt (i.mono b hb a ha ba)
    let r' : O → O := fun y => if q : ∃ w, w ∈ H ∧ r w = y then q.choose else y
    have er : ∀ w ∈ H, r' (r w) = w := fun w hw => by
      have q : ∃ v, v ∈ H ∧ r v = r w := ⟨w, hw, rfl⟩
      have e : r' (r w) = q.choose := by simp only [r', dif_pos q]
      rw [e]; exact i.inj q.choose_spec.1 hw q.choose_spec.2
    have back : ∀ y ∈ H', y < r b → r' y ∈ H ∧ r' y < b ∧ r (r' y) = y := fun y hy l => by
      obtain ⟨w, hw, wb, rfl⟩ := i.init b hb y hy l
      rw [er w hw]; exact ⟨hw, wb, rfl⟩
    have p : PI S H H' r r' b (r b) := by
      refine ⟨fun x hx l => ⟨i.map x hx, i.mono x hx b hb l, er x hx⟩, back, fun x hx y hy _ _ => i.mono x hx y hy, ?_, ?_, ?_,
        fun x hx _ => (i.ind g.toCl g'.toCl hx).2, ?_, fun x hx y hy _ yb k k1 k2 => (ih y yb hy x hx k k1 k2).1, ?_⟩
      · intro x hx y hy xb yb l
        obtain ⟨h1, -, h2⟩ := back x hx xb; obtain ⟨h3, -, h4⟩ := back y hy yb
        rw [← i.lt_iff h1 h3, h2, h4]; exact l
      · rintro x hx y hy z hz _ _ _ rfl
        exact (i.add g.toCl g'.toCl hx y hy).symm
      · intro x hx y hy z hz xb yb zb e
        obtain ⟨h1, -, h2⟩ := back x hx xb; obtain ⟨h3, -, h4⟩ := back y hy yb; obtain ⟨h5, -, h6⟩ := back z hz zb
        refine i.inj (g.add _ h1 _ h3) h5 ?_
        rw [i.add g.toCl g'.toCl h1 _ h3, h2, h4, h6, e]
      · intro x hx xb l
        obtain ⟨h1, -, h2⟩ := back x hx xb
        rw [← i.ind g.toCl g'.toCl h1, h2]; exact l
      · intro x hx y hy xb yb k k1 k2 s
        obtain ⟨h1, -, h2⟩ := back x hx xb; obtain ⟨h3, h3', h4⟩ := back y hy yb
        rw [ih _ h3' h3 _ h1 k k1 k2, h2, h4]; exact s
    have p' : PI S H' H r' r (r b) b := p.symm
    have one : ∀ a ∈ H, a < b → (S 1 a b ↔ S 1 (r a) (r b)) := fun a ha ab => by
      rw [g.one a ha b hb ab, g'.one _ (i.map a ha) _ rb (i.mono a ha b hb ab)]
      constructor
      · intro q
        exact p.rl ha ab False.elim q
      · intro q
        have := p'.rl (i.map a ha) (i.mono a ha b hb ab) False.elim q
        rwa [er a ha] at this
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact one a ha ab
    rw [g.two a ha b hb ab, g'.two _ (i.map a ha) _ rb (i.mono a ha b hb ab)]
    constructor
    · rintro ⟨q1, q2⟩
      refine ⟨p.rl ha ab (fun _ y hy yb s => ?_) q1, p.ul g.zero g'.zero ha ab q2⟩
      obtain ⟨h1, h2, h3⟩ := back y hy yb
      rw [one _ h1 h2, h3]; exact s
    · rintro ⟨q1, q2⟩
      have := p'.rl (i.map a ha) (i.mono a ha b hb ab) (fun _ y hy yb s => (one y hy yb).1 s) q1
      have h2 := p'.ul g'.zero g.zero (i.map a ha) (i.mono a ha b hb ab) q2
      rw [er a ha] at this h2
      exact ⟨this, h2⟩

end Ini

#print axioms Ini.row

end LogicUnity.CrossRepo.RoadCoreGen
