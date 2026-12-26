import LogicUnity.CrossRepo.RoadLabelledPatterns

/-!
# Labelled patterns of order 2: one ≤₁-chain with leaves

The points of kind A form one ≤₁-chain, with any forest for ≤₂. The other points are ≤₁-maximal and hang on this chain (leaves).

* `alt_wqo`: if the alternation is bounded (`T N`), then these are well-quasi-ordered under coverings, with labels from any
  well-quasi-order on all points.
* `spine_wqo`: with no bound at all, if the labels do not matter.
* `left_spine_wqo`, `right_spine_wqo`: the same for coded patterns with the labels 0 (chain) and 1 (leaf), where the leaves come directly
  after their place, or all after the chain.

Open here: two kinds of leaves, or two labels on the chain, with no bound on the alternation.
-/

namespace LogicUnity.CrossRepo.RoadLabelledSpine
open RoadLabelledPatterns (Pat min_bad H_zero)

/-! ### 1. Words with a forest -/

/-- A finite set X of points in order. Points with A are on the chain, the others are leaves. r is the strict relation ≤₂. -/
structure Wd (L : Type) where
  X : Finset ℕ
  A : ℕ → Prop
  r : ℕ → ℕ → Prop
  lab : ℕ → L
  ra : ∀ {x y}, r x y → A x
  lt : ∀ {x y}, r x y → x < y
  tr : ∀ {x y z}, r x y → r y z → r x z
  cv : ∀ {x y z}, x < y → y < z → A y → r x z → r x y

variable {L : Type}

def IsW [LE L] (P Q : Wd L) (f : ℕ → ℕ) : Prop :=
  ∀ x ∈ P.X, f x ∈ Q.X ∧ P.lab x ≤ Q.lab (f x) ∧ (P.A x ↔ Q.A (f x)) ∧ ∀ y ∈ P.X, (x < y → f x < f y) ∧ (P.r x y → Q.r (f x) (f y))

/-- Covering: the order, the kind of each point, r, and the labels up to ≤. -/
def WCov [LE L] (P Q : Wd L) : Prop := ∃ f, IsW P Q f

instance [Preorder L] : IsPreorder (Wd L) WCov where
  refl P := ⟨id, fun x hx => ⟨hx, le_rfl, Iff.rfl, fun _ _ => ⟨id, id⟩⟩⟩
  trans := by
    rintro P Q R ⟨f, hf⟩ ⟨g, hg⟩
    refine ⟨g ∘ f, fun x hx => ?_⟩
    obtain ⟨a, b, k, c⟩ := hf x hx
    obtain ⟨a', b', k', c'⟩ := hg _ a
    exact ⟨a', b.trans b', k.trans k', fun y hy => ⟨(c' _ (hf y hy).1).1 ∘ (c y hy).1, (c' _ (hf y hy).1).2 ∘ (c y hy).2⟩⟩

instance wdPre [Preorder L] : Preorder (Wd L) where
  le := WCov
  le_refl := _root_.refl
  le_trans _ _ _ := _root_.trans

def Wd.on (P : Wd L) (Y : Finset ℕ) : Wd L := { P with X := Y }
def Wd.re {L' : Type} (P : Wd L) (g : ℕ → L') : Wd L' := { P with lab := g }

theorem wcov_on [Preorder L] (P : Wd L) {Y : Finset ℕ} (h : Y ⊆ P.X) : WCov (P.on Y) P :=
  ⟨id, fun _ hx => ⟨h hx, le_rfl, Iff.rfl, fun _ _ => ⟨id, id⟩⟩⟩

/-! ### 2. A chain, what is complete between its points, and the rest -/

/-- C is a chain for r, Z is an end piece. A point outside both is above all of C before it if it is in A, and above nothing of C if it is a leaf;
and it is r-below nothing outside its place. -/
structure Dec (P : Wd L) (C Z : Finset ℕ) : Prop where
  c : ∀ x ∈ C, x ∈ P.X ∧ P.A x
  ch : ∀ x ∈ C, ∀ y ∈ C, x < y → P.r x y
  z : ∀ w ∈ Z, w ∈ P.X ∧ ∀ v ∈ P.X, v ∉ Z → v < w
  no : ∀ x ∈ C, x ∉ Z
  bot : ∀ w ∈ P.X, w ∉ C → w ∉ Z → ∃ x ∈ C, x < w
  up : ∀ w ∈ P.X, w ∉ C → w ∉ Z → P.A w → ∀ x ∈ C, x < w → P.r x w
  lf : ∀ w ∈ P.X, w ∉ C → w ∉ Z → ¬P.A w → ∀ x ∈ C, ¬P.r x w
  cl : ∀ w ∈ P.X, w ∉ C → w ∉ Z → ∀ v ∈ P.X, P.r w v → v ∉ C ∧ v ∉ Z ∧ ∀ x ∈ C, w < x → v < x

open Classical in
/-- The points between x and the next point of C. -/
noncomputable def J (P : Wd L) (C Z : Finset ℕ) (x : ℕ) : Finset ℕ := P.X.filter fun w => w ∉ C ∧ w ∉ Z ∧ x < w ∧ ∀ y ∈ C, y ≤ w → y ≤ x

theorem mem_J {P : Wd L} {C Z : Finset ℕ} {x w : ℕ} : w ∈ J P C Z x ↔ w ∈ P.X ∧ w ∉ C ∧ w ∉ Z ∧ x < w ∧ ∀ y ∈ C, y ≤ w → y ≤ x := by
  classical simp [J]

/-- The chain as a word. The letter of x is its label with the piece after x. -/
noncomputable def word (P : Wd L) (C Z : Finset ℕ) : Pat (L × Wd L) where
  X := C
  r1 _ _ := False
  r2 _ _ := False
  lab x := (P.lab x, P.on (J P C Z x))
  lt := False.elim
  t1 := fun h => h.elim
  c1 := fun _ _ h => h
  s := id
  t2 := fun h => h.elim
  c2 := fun h => h.elim

open Classical in
/-- The end piece. A point has as label also the part of the chain that is below it. -/
noncomputable def zed (P : Wd L) (C Z : Finset ℕ) : Wd (L × Pat (L × Wd L)) :=
  (P.on Z).re fun w => (P.lab w, (word P C Z).on (C.filter fun x => P.r x w))

theorem Dec.place {P : Wd L} {C Z : Finset ℕ} (d : Dec P C Z) {w : ℕ} (hw : w ∈ P.X) (h1 : w ∉ C) (h2 : w ∉ Z) : ∃ x ∈ C, w ∈ J P C Z x := by
  classical
  obtain ⟨x, hx, l⟩ := d.bot w hw h1 h2
  have ne : (C.filter fun y => y ≤ w).Nonempty := ⟨x, Finset.mem_filter.2 ⟨hx, l.le⟩⟩
  have m := Finset.mem_filter.1 (Finset.max'_mem _ ne)
  exact ⟨_, m.1, mem_J.2 ⟨hw, h1, h2, lt_of_le_of_ne m.2 fun e => h1 (e ▸ m.1), fun y hy l => Finset.le_max' _ y (Finset.mem_filter.2 ⟨hy, l⟩)⟩⟩

/-- **The parts give the whole.** The chain goes to the least places that its beginnings allow. -/
theorem glue [Preorder L] {P Q : Wd L} {C Z C' Z' : Finset ℕ} (d : Dec P C Z) (d' : Dec Q C' Z') (k : word P C Z ≤ word Q C' Z')
    (h : zed P C Z ≤ zed Q C' Z') : WCov P Q := by
  classical
  let E : ℕ → ℕ → Prop := fun x y => ∃ e, RoadLabelledPatterns.IsCov ((word P C Z).on (C.filter fun a => a ≤ x)) (word Q C' Z') e ∧ e x = y
  have hE : ∀ x, ∃ y, E x y := fun x => by
    obtain ⟨e, he⟩ := k
    exact ⟨_, e, fun a ha => ⟨(he a (Finset.mem_filter.1 ha).1).1, (he a (Finset.mem_filter.1 ha).1).2.1, fun b hb => (he a (Finset.mem_filter.1 ha).1).2.2 b (Finset.mem_filter.1 hb).1⟩, rfl⟩
  let θ : ℕ → ℕ := fun x => Nat.find (hE x)
  have θm : ∀ {x y}, E x y → θ x ≤ y := fun {x y} e => Nat.find_min' (hE x) e
  have θs : ∀ x, E x (θ x) := fun x => Nat.find_spec (hE x)
  have θC : ∀ x ∈ C, θ x ∈ C' ∧ P.lab x ≤ Q.lab (θ x) ∧ WCov (P.on (J P C Z x)) (Q.on (J Q C' Z' (θ x))) := fun x hx => by
    obtain ⟨e, he, e'⟩ := θs x
    have := he x (Finset.mem_filter.2 ⟨hx, le_rfl⟩)
    rw [e'] at this
    exact ⟨this.1, this.2.1.1, this.2.1.2⟩
  have θl : ∀ x ∈ C, ∀ y ∈ C, x < y → θ x < θ y := fun x hx y hy l => by
    obtain ⟨e, he, e'⟩ := θs y
    have a : E x (e x) := ⟨e, fun a ha => by
      have h := fun b (hb : b ∈ C.filter fun a => a ≤ x) => (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb).1, (Finset.mem_filter.1 hb).2.trans l.le⟩ : b ∈ C.filter fun a => a ≤ y)
      exact ⟨(he a (h a ha)).1, (he a (h a ha)).2.1, fun b hb => (he a (h a ha)).2.2 b (h b hb)⟩, rfl⟩
    have b := ((he x (Finset.mem_filter.2 ⟨hx, l.le⟩)).2.2 y (Finset.mem_filter.2 ⟨hy, le_rfl⟩)).1 l
    rw [e'] at b
    exact (θm a).trans_lt b
  have θle : ∀ x ∈ C, ∀ y ∈ C, x ≤ y → θ x ≤ θ y := fun x hx y hy l => by
    rcases l.lt_or_eq with l | rfl
    · exact (θl x hx y hy l).le
    · exact le_rfl
  choose! j hj using fun x (hx : x ∈ C) => (θC x hx).2.2
  choose! b hb hJ using fun w (hw : w ∈ P.X ∧ w ∉ C ∧ w ∉ Z) => d.place hw.1 hw.2.1 hw.2.2
  obtain ⟨g, hg⟩ := h
  have jm : ∀ w, w ∈ P.X ∧ w ∉ C ∧ w ∉ Z → j (b w) w ∈ J Q C' Z' (θ (b w)) := fun w hw => (hj _ (hb w hw) w (hJ w hw)).1
  refine ⟨fun w => if w ∈ C then θ w else if w ∈ Z then g w else j (b w) w, fun w hw => ?_⟩
  by_cases c : w ∈ C
  · have t := θC w c
    simp only [c, if_true]
    refine ⟨(d'.c _ t.1).1, t.2.1, iff_of_true (d.c w c).2 (d'.c _ t.1).2, fun v hv => ?_⟩
    by_cases c' : v ∈ C
    · simp only [c', if_true]
      exact ⟨θl w c v c', fun r => d'.ch _ t.1 _ (θC v c').1 (θl w c v c' (P.lt r))⟩
    by_cases z' : v ∈ Z
    · simp only [c', z', if_true, if_false]
      have gv := hg v z'
      have gz : g v ∈ Z' := gv.1
      refine ⟨fun _ => (d'.z _ gz).2 _ (d'.c _ t.1).1 (d'.no _ t.1), fun r => ?_⟩
      obtain ⟨e, he⟩ := gv.2.1.2
      have mem : ∀ a ∈ C.filter (fun a => a ≤ w), a ∈ C.filter fun x => P.r x v := fun a ha => by
        obtain ⟨a1, a2⟩ := Finset.mem_filter.1 ha
        rcases a2.lt_or_eq with l | rfl
        · exact Finset.mem_filter.2 ⟨a1, P.tr (d.ch a a1 w c l) r⟩
        · exact Finset.mem_filter.2 ⟨a1, r⟩
      have hem : ∀ a ∈ C.filter (fun x => P.r x v), e a ∈ C' ∧ Q.r (e a) (g v) := fun a ha => Finset.mem_filter.1 (he a ha).1
      have le : θ w ≤ e w := θm ⟨e, fun a ha => ⟨(hem a (mem a ha)).1, (he a (mem a ha)).2.1, fun b hb => (he a (mem a ha)).2.2 b (mem b hb)⟩, rfl⟩
      have ew := hem w (mem w (Finset.mem_filter.2 ⟨c, le_rfl⟩))
      rcases le.lt_or_eq with l | l
      · exact Q.tr (d'.ch _ t.1 _ ew.1 l) ew.2
      · rw [l]; exact ew.2
    · simp only [c', z', if_false]
      have v' := And.intro hv (And.intro c' z')
      have jv := mem_J.1 (jm v v')
      have bv := mem_J.1 (hJ v v')
      have lt : w < v → θ w < j (b v) v := fun l => (θle w c _ (hb v v') (bv.2.2.2.2 w c l.le)).trans_lt jv.2.2.2.1
      refine ⟨lt, fun r => d'.up _ jv.1 jv.2.1 jv.2.2.1 ?_ _ t.1 (lt (P.lt r))⟩
      have av : P.A v := by_contra fun n => d.lf v hv c' z' n w c r
      exact (hj _ (hb v v') v (hJ v v')).2.2.1.1 av
  by_cases z : w ∈ Z
  · simp only [c, z, if_true, if_false]
    have gw := hg w z
    refine ⟨(d'.z _ gw.1).1, gw.2.1.1, gw.2.2.1, fun v hv => ?_⟩
    by_cases z' : v ∈ Z
    · have c' : v ∉ C := fun c' => d.no v c' z'
      simp only [c', z', if_true, if_false]
      exact gw.2.2.2 v z'
    · have := (d.z w z).2 v hv z'
      exact ⟨fun l => absurd l this.not_gt, fun r => absurd (P.lt r) this.not_gt⟩
  · simp only [c, z, if_false]
    have w' := And.intro hw (And.intro c z)
    have jw' := hj _ (hb w w') w (hJ w w')
    have jw := mem_J.1 (jm w w')
    have bw := mem_J.1 (hJ w w')
    refine ⟨jw.1, jw'.2.1, jw'.2.2.1, fun v hv => ?_⟩
    have next : ∀ x ∈ C, b w < x → j (b w) w < θ x := fun x hx l => by
      by_contra n
      exact absurd (jw.2.2.2.2 _ (θC x hx).1 (not_lt.1 n)) (θl _ (hb w w') x hx l).not_ge
    by_cases c' : v ∈ C
    · simp only [c', if_true]
      exact ⟨fun l => next v c' (bw.2.2.2.1.trans l), fun r => absurd c' (d.cl w hw c z v hv r).1⟩
    by_cases z' : v ∈ Z
    · simp only [c', z', if_true, if_false]
      exact ⟨fun _ => (d'.z _ (hg v z').1).2 _ jw.1 jw.2.2.1, fun r => absurd z' (d.cl w hw c z v hv r).2.1⟩
    · simp only [c', z', if_false]
      have v' := And.intro hv (And.intro c' z')
      have bv := mem_J.1 (hJ v v')
      have jv := mem_J.1 (jm v v')
      have same : b w = b v → (w < v → j (b w) w < j (b v) v) ∧ (P.r w v → Q.r (j (b w) w) (j (b v) v)) := fun e => by
        have := jw'.2.2.2 v (by rw [e]; exact hJ v v')
        rw [← e]; exact this
      refine ⟨fun l => ?_, fun r => (same ?_).2 r⟩
      · rcases (bv.2.2.2.2 _ (hb w w') (bw.2.2.2.1.trans l).le).lt_or_eq with l' | e
        · exact (next _ (hb v v') l').trans jv.2.2.2.1
        · exact (same e).1 l
      · refine le_antisymm (bv.2.2.2.2 _ (hb w w') (bw.2.2.2.1.trans (P.lt r)).le) (not_lt.1 fun l => ?_)
        have : w < b v := by
          by_contra n
          exact absurd (bw.2.2.2.2 _ (hb v v') (not_lt.1 n)) l.not_ge
        exact absurd ((d.cl w hw c z v hv r).2.2 _ (hb v v') this) bv.2.2.2.1.not_gt

/-! ### 3. Bounded alternation -/

/-- Each point of A has a number below N. It does not fall along r; and if x and y have the same number, r x y, then no leaf between them is r-above x. -/
def T (N : ℕ) (P : Wd L) : Prop := ∃ t : ℕ → ℕ, ∀ x ∈ P.X, P.A x → t x < N ∧ ∀ y ∈ P.X, P.A y → P.r x y → t x ≤ t y ∧
  (t x = t y → ∀ w ∈ P.X, ¬P.A w → x < w → w < y → ¬P.r x w)

theorem T.on {N : ℕ} {P : Wd L} (h : T N P) {Y : Finset ℕ} (hY : Y ⊆ P.X) : T N (P.on Y) := by
  obtain ⟨t, h⟩ := h
  refine ⟨t, fun x hx a => ⟨(h x (hY hx) a).1, fun y hy b r => ?_⟩⟩
  have := (h x (hY hx) a).2 y (hY hy) b r
  exact ⟨this.1, fun e w hw => this.2 e w (hY hw)⟩

theorem T.re {N : ℕ} {P : Wd L} (h : T N P) {L' : Type} (g : ℕ → L') : T N (P.re g) := h

/-- **A tree with bounded alternation has a chain, and the end piece has a smaller bound.** -/
theorem dec_exists {N : ℕ} {P : Wd L} (hT : T (N + 1) P) {o : ℕ} (ho : o ∈ P.X) (ao : P.A o) (mn : ∀ x ∈ P.X, o ≤ x) (tree : ∀ x ∈ P.X, P.A x → x ≠ o → P.r o x) :
    ∃ C Z, Dec P C Z ∧ T N (P.on Z) := by
  classical
  by_cases ex : ∃ y, y ∈ P.X ∧ ¬P.A y ∧ P.r o y
  swap
  · push Not at ex
    refine ⟨{o}, ∅, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => 0, fun x hx => absurd hx (Finset.notMem_empty x)⟩
    · intro x hx; rw [Finset.mem_singleton.1 hx]; exact ⟨ho, ao⟩
    · intro x hx y hy l; rw [Finset.mem_singleton.1 hx, Finset.mem_singleton.1 hy] at l; exact absurd l (lt_irrefl _)
    · intro w hw; exact absurd hw (Finset.notMem_empty w)
    · intro x _; exact Finset.notMem_empty x
    · intro w hw c _; exact ⟨o, Finset.mem_singleton_self o, lt_of_le_of_ne (mn w hw) fun e => c (Finset.mem_singleton.2 e.symm)⟩
    · intro w hw c _ a x hx l; rw [Finset.mem_singleton.1 hx]; exact tree w hw a fun e => c (Finset.mem_singleton.2 e)
    · intro w hw _ _ a x hx; rw [Finset.mem_singleton.1 hx]; exact ex w hw a
    · intro w hw c _ v hv r
      refine ⟨fun e => ?_, Finset.notMem_empty v, fun x hx l => ?_⟩
      · rw [Finset.mem_singleton.1 e] at r; exact absurd (P.lt r) (mn w hw).not_gt
      · rw [Finset.mem_singleton.1 hx] at l; exact absurd l (mn w hw).not_gt
  obtain ⟨t, ht⟩ := hT
  obtain ⟨y1, y2, y3⟩ := Nat.find_spec ex
  have ym : ∀ w ∈ P.X, w < Nat.find ex → ¬P.A w → ¬P.r o w := fun w hw l a r => Nat.find_min ex l ⟨hw, a, r⟩
  generalize Nat.find ex = y0 at y1 y2 y3 ym
  have oy := P.lt y3
  have or : ∀ x ∈ P.X, P.A x → ∀ w, P.r x w → P.r o w := fun x hx a w r => by
    by_cases e : x = o
    · rwa [e] at r
    · exact P.tr (tree x hx a e) r
  have tmin : ∀ x ∈ P.X, P.A x → t o ≤ t x := fun x hx a => by
    by_cases e : x = o
    · rw [e]
    · exact ((ht o ho ao).2 x hx a (tree x hx a e)).1
  let al : ℕ → Prop := fun x => x ∈ P.X ∧ P.A x ∧ x < y0 ∧ ∀ p ∈ P.X, P.A p → p < y0 → x < p → P.r x p
  have al_of : ∀ w ∈ P.X, w < y0 → ∀ q, al q → P.r w q → al w := fun w hw l q hq r =>
    ⟨hw, P.ra r, l, fun p hp ap lp wp => by
      rcases lt_trichotomy p q with h | h | h
      · exact P.cv wp h ap r
      · rwa [h]
      · exact P.tr r (hq.2.2.2 p hp ap lp h)⟩
  let C := P.X.filter fun x => al x ∧ t x = t o
  let Z := P.X.filter fun w => ∃ z, (z = y0 ∨ al z ∧ t z ≠ t o) ∧ z ≤ w
  have mC : ∀ {x}, x ∈ C ↔ x ∈ P.X ∧ al x ∧ t x = t o := Finset.mem_filter
  have mZ : ∀ {x}, x ∈ Z ↔ x ∈ P.X ∧ ∃ z, (z = y0 ∨ al z ∧ t z ≠ t o) ∧ z ≤ x := Finset.mem_filter
  have oC : o ∈ C := mC.2 ⟨ho, ⟨ho, ao, oy, fun p hp ap _ l => tree p hp ap (by omega)⟩, rfl⟩
  have no : ∀ x ∈ C, x ∉ Z := fun x hx hz => by
    obtain ⟨x1, x2, x3⟩ := mC.1 hx
    obtain ⟨_, z, rfl | ⟨z1, z2⟩, l⟩ := mZ.1 hz
    · exact absurd x2.2.2.1 l.not_gt
    · have : z ≠ x := fun e => z2 (e ▸ x3)
      have a := ((ht z z1.1 z1.2.1).2 x x1 x2.2.1 (z1.2.2.2 x x1 x2.2.1 x2.2.2.1 (by omega))).1
      have b := tmin z z1.1 z1.2.1
      omega
  have low : ∀ w ∈ P.X, w ∉ Z → w < y0 := fun w hw z => by
    by_contra n; exact z (mZ.2 ⟨hw, y0, .inl rfl, not_lt.1 n⟩)
  have nal : ∀ w ∈ P.X, w ∉ C → w ∉ Z → ¬al w := fun w hw c z a => by
    by_cases e : t w = t o
    · exact c (mC.2 ⟨hw, a, e⟩)
    · exact z (mZ.2 ⟨hw, w, .inr ⟨a, e⟩, le_rfl⟩)
  refine ⟨C, Z, ⟨fun x hx => ⟨(mC.1 hx).1, (mC.1 hx).2.1.2.1⟩, fun x hx y hy l => ?_, fun w hw => ⟨(mZ.1 hw).1, fun v hv n => ?_⟩, no, fun w hw c _ => ?_, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨y1, y2, _⟩ := mC.1 hy
    exact (mC.1 hx).2.1.2.2.2 y y1 y2.2.1 y2.2.2.1 l
  · obtain ⟨_, z, z1, z2⟩ := mZ.1 hw
    by_contra l
    exact n (mZ.2 ⟨hv, z, z1, z2.trans (not_lt.1 l)⟩)
  · exact ⟨o, oC, lt_of_le_of_ne (mn w hw) fun e => c (e ▸ oC)⟩
  · intro w hw _ z a x hx l
    exact (mC.1 hx).2.1.2.2.2 w hw a (low w hw z) l
  · intro w hw _ z a x hx r
    exact ym w hw (low w hw z) a (or x (mC.1 hx).1 (P.ra r) w r)
  · intro w hw c z v hv r
    have na := nal w hw c z
    have lw := low w hw z
    have nq : ∀ q, al q → ¬P.r w q := fun q hq r => na (al_of w hw lw q hq r)
    refine ⟨fun h => nq v (mC.1 h).2.1 r, fun h => ?_, fun x hx l => ?_⟩
    · obtain ⟨_, q, rfl | ⟨q1, q2⟩, l⟩ := mZ.1 h
      · refine na ⟨hw, P.ra r, lw, fun p _ ap lp wp => P.cv wp (lp.trans_le l) ap r⟩
      · have wq : w < q := by
          by_contra n; exact z (mZ.2 ⟨hw, q, .inr ⟨q1, q2⟩, not_lt.1 n⟩)
        rcases l.lt_or_eq with l | rfl
        · exact nq q q1 (P.cv wq l q1.2.1 r)
        · exact nq q q1 r
    · by_contra n
      have hx := (mC.1 hx).2.1
      rcases (not_lt.1 n).lt_or_eq with n | rfl
      · exact nq x hx (P.cv l n hx.2.1 r)
      · exact nq x hx r
  · have big : ∀ w ∈ Z, P.A w → t o < t w := fun w hw a => by
      obtain ⟨w1, z, hz, l⟩ := mZ.1 hw
      have wo : w ≠ o := fun e => no o oC (e ▸ hw)
      refine lt_of_le_of_ne (tmin w w1 a) fun e => ?_
      rcases lt_trichotomy w y0 with h | h | h
      · rcases hz with rfl | ⟨z1, z2⟩
        · omega
        · rcases l.lt_or_eq with l | rfl
          · have := ((ht z z1.1 z1.2.1).2 w w1 a (z1.2.2.2 w w1 a h l)).1
            have := tmin z z1.1 z1.2.1
            omega
          · exact z2 e.symm
      · exact y2 (h ▸ a)
      · exact ((ht o ho ao).2 w w1 a (tree w w1 a wo)).2 e y0 y1 y2 oy h y3
    refine ⟨fun w => t w - (t o + 1), fun x hx a => ?_⟩
    have hx' := (mZ.1 hx).1
    have h1 := big x hx a
    have h2 := ht x hx' a
    refine ⟨show t x - (t o + 1) < N by omega, fun y hy b r => ?_⟩
    have h3 := big y hy b
    have h4 := h2.2 y (mZ.1 hy).1 b r
    exact ⟨show t x - (t o + 1) ≤ t y - (t o + 1) by omega, fun (e : t x - (t o + 1) = t y - (t o + 1)) w hw => h4.2 (by omega) w (mZ.1 hw).1⟩

/-! ### 4. The induction -/

/-- What the end piece satisfies. -/
def Tp : ℕ → Wd L → Prop
  | 0, P => P.X = ∅
  | N + 1, P => T N P

theorem join [Preorder L] {P Q : Wd L} {Y Y' : Finset ℕ} (hY' : Y' ⊆ Q.X) (up : ∀ w ∈ Y, ∀ v ∈ P.X, v ∉ Y → v < w)
    (up' : ∀ w ∈ Y', ∀ v ∈ Q.X, v ∉ Y' → v < w) (nr : ∀ v ∈ P.X, v ∉ Y → ∀ w ∈ Y, ¬P.r v w)
    (a : WCov (P.on (P.X \ Y)) (Q.on (Q.X \ Y'))) (b : WCov (P.on Y) (Q.on Y')) : WCov P Q := by
  classical
  obtain ⟨f, hf⟩ := a
  obtain ⟨g, hg⟩ := b
  refine ⟨fun x => if x ∈ Y then g x else f x, fun x hx => ?_⟩
  by_cases c : x ∈ Y
  · have gx := hg x c
    simp only [c, if_true]
    refine ⟨hY' gx.1, gx.2.1, gx.2.2.1, fun y hy => ?_⟩
    by_cases c' : y ∈ Y
    · simp only [c', if_true]; exact gx.2.2.2 y c'
    · have := up x c y hy c'
      exact ⟨fun l => absurd l this.not_gt, fun r => absurd (P.lt r) this.not_gt⟩
  · have fx := hf x (Finset.mem_sdiff.2 ⟨hx, c⟩)
    have fx' := Finset.mem_sdiff.1 fx.1
    simp only [c, if_false]
    refine ⟨fx'.1, fx.2.1, fx.2.2.1, fun y hy => ?_⟩
    by_cases c' : y ∈ Y
    · simp only [c', if_true]
      exact ⟨fun _ => up' _ (hg y c').1 _ fx'.1 fx'.2, fun r => absurd r (nr x hx c y c')⟩
    · simp only [c', if_false]; exact fx.2.2.2 y (Finset.mem_sdiff.2 ⟨hy, c'⟩)

theorem parts {N : ℕ} {P : Wd L} (hT : T N P) {o : ℕ} (ho : o ∈ P.X) (mn : ∀ x ∈ P.X, o ≤ x) :
    ∃ Y C Z : Finset ℕ, Y ⊆ P.X ∧ o ∉ Y ∧ (∀ w ∈ Y, ∀ v ∈ P.X, v ∉ Y → v < w) ∧ (∀ v ∈ P.X, v ∉ Y → ∀ w ∈ Y, ¬P.r v w) ∧
      (¬P.A o → P.X \ Y = {o}) ∧ (P.A o → Dec (P.on (P.X \ Y)) C Z) ∧ C ⊆ P.X ∧ Z ⊆ P.X ∧ Tp N (P.on Z) := by
  classical
  by_cases a : P.A o
  swap
  · refine ⟨P.X.erase o, ∅, ∅, Finset.erase_subset _ _, Finset.notMem_erase _ _, fun w hw v hv n => ?_, fun v hv n w _ r => ?_, fun _ => ?_, fun h => absurd h a,
      Finset.empty_subset _, Finset.empty_subset _, ?_⟩
    · have : v = o := by_contra fun c => n (Finset.mem_erase.2 ⟨c, hv⟩)
      have h := Finset.mem_erase.1 hw
      have := mn w h.2
      omega
    · have : v = o := by_contra fun c => n (Finset.mem_erase.2 ⟨c, hv⟩)
      exact a (this ▸ P.ra r)
    · ext w
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]
      exact ⟨fun h => by_contra fun c => h.2 c h.1, fun h => ⟨h ▸ ho, fun c => absurd h c⟩⟩
    · cases N with
      | zero => rfl
      | succ N => exact ⟨fun _ => 0, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  obtain ⟨N, rfl⟩ : ∃ M, N = M + 1 := by
    obtain ⟨t, ht⟩ := hT
    exact ⟨N - 1, by have := (ht o ho a).1; omega⟩
  let Y := P.X.filter fun w => ∃ e ∈ P.X, P.A e ∧ e ≠ o ∧ ¬P.r o e ∧ e ≤ w
  have mY : ∀ {w}, w ∈ Y ↔ w ∈ P.X ∧ ∃ e ∈ P.X, P.A e ∧ e ≠ o ∧ ¬P.r o e ∧ e ≤ w := Finset.mem_filter
  have oY : o ∉ Y := fun h => by
    obtain ⟨_, e, e1, _, e3, _, e5⟩ := mY.1 h
    have := mn e e1
    omega
  have hs : P.X \ Y ⊆ P.X := Finset.sdiff_subset
  obtain ⟨C, Z, d, tz⟩ := dec_exists (P := P.on (P.X \ Y)) (hT.on hs) (Finset.mem_sdiff.2 ⟨ho, oY⟩) a (fun x hx => mn x (hs hx)) fun x hx ax ne => by
    by_contra r
    exact (Finset.mem_sdiff.1 hx).2 (mY.2 ⟨hs hx, x, hs hx, ax, ne, r, le_rfl⟩)
  refine ⟨Y, C, Z, Finset.filter_subset _ _, oY, fun w hw v hv n => ?_, fun v hv n w hw r => ?_, fun h => absurd a h, fun _ => d,
    fun x hx => hs (d.c x hx).1, fun x hx => hs (d.z x hx).1, tz⟩
  · obtain ⟨_, e, e1, e2, e3, e4, e5⟩ := mY.1 hw
    by_contra l
    exact n (mY.2 ⟨hv, e, e1, e2, e3, e4, e5.trans (not_lt.1 l)⟩)
  · obtain ⟨_, e, e1, e2, e3, e4, e5⟩ := mY.1 hw
    have ve : v < e := by
      by_contra l; exact n (mY.2 ⟨hv, e, e1, e2, e3, e4, not_lt.1 l⟩)
    have re : P.r v e := by
      rcases e5.lt_or_eq with l | rfl
      · exact P.cv ve l e2 r
      · exact r
    by_cases vo : v = o
    · exact e4 (vo ▸ re)
    · have rv : P.r o v := by
        by_contra c; exact n (mY.2 ⟨hv, v, hv, P.ra r, vo, c, le_rfl⟩)
      exact e4 (P.tr rv re)

def G (N : ℕ) : Prop := ∀ (L : Type) [Preorder L] (W : Set L), W.PartiallyWellOrderedOn (· ≤ ·) →
  {P : Wd L | T N P ∧ ∀ x ∈ P.X, P.lab x ∈ W}.PartiallyWellOrderedOn WCov

theorem step {N : ℕ} (ih : ∀ (L : Type) [Preorder L] (W : Set L), W.PartiallyWellOrderedOn (· ≤ ·) →
    {P : Wd L | Tp N P ∧ ∀ x ∈ P.X, P.lab x ∈ W}.PartiallyWellOrderedOn WCov) : G N := by
  classical
  intro L _ W hW
  by_contra bad
  obtain ⟨f, h1, h2, h3⟩ := min_bad (α := Wd L) WCov (fun P => P.X.card) _ bad
  set S := {y : Wd L | y ∈ {P : Wd L | T N P ∧ ∀ x ∈ P.X, P.lab x ∈ W} ∧ ∃ n, WCov y (f n) ∧ y.X.card < (f n).X.card} with hS
  have ne : ∀ n, (f n).X.Nonempty := fun n => by
    by_contra c
    rw [Finset.not_nonempty_iff_eq_empty] at c
    exact h2 n (n + 1) n.lt_succ_self ⟨id, fun x hx => by rw [c] at hx; exact absurd hx (Finset.notMem_empty x)⟩
  let o : ℕ → ℕ := fun n => (f n).X.min' (ne n)
  have ho : ∀ n, o n ∈ (f n).X := fun n => Finset.min'_mem _ _
  have hm : ∀ n, ∀ x ∈ (f n).X, o n ≤ x := fun n x hx => Finset.min'_le _ x hx
  have small : ∀ n (Y : Finset ℕ), Y ⊆ (f n).X → o n ∉ Y → (f n).on Y ∈ S := fun n Y hY no =>
    ⟨⟨(h1 n).1.on hY, fun x hx => (h1 n).2 x (hY hx)⟩, n, wcov_on _ hY, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hY, fun e => no (by have := ho n; rwa [← show Y = (f n).X from e] at this)⟩)⟩
  choose Y C Z hY oY up nr sB sA hC hZ tz using fun n => parts (h1 n).1 (ho n) (hm n)
  let R : ℕ → Wd L := fun n => (f n).on ((f n).X \ Y n)
  have hV : (W ×ˢ S : Set (L × Wd L)).PartiallyWellOrderedOn (· ≤ ·) := hW.prod h3
  have hK : (RoadLabelledPatterns.Cl 0 (W ×ˢ S)).PartiallyWellOrderedOn (· ≤ ·) := H_zero (L × Wd L) _ hV
  have wK : ∀ n (D : Finset ℕ), D ⊆ C n → (word (R n) (C n) (Z n)).on D ∈ RoadLabelledPatterns.Cl 0 (W ×ˢ S) := fun n D hD =>
    ⟨⟨fun _ => 0, fun x _ => ⟨le_rfl, fun _ _ _ => ⟨id, id⟩, fun _ _ h => h.elim⟩⟩, fun x hx => ⟨(h1 n).2 x (hC n (hD hx)),
      small n _ (fun w hw => (Finset.mem_sdiff.1 (mem_J.1 hw).1).1) fun h => absurd (hm n x (hC n (hD hx))) (mem_J.1 h).2.2.2.1.not_ge⟩⟩
  have hp : (Set.univ : Set (Prop × Prop)).PartiallyWellOrderedOn (· ≤ ·) := (Set.toFinite _).partiallyWellOrderedOn
  have hz : {P : Wd (L × Pat (L × Wd L)) | Tp N P ∧ ∀ x ∈ P.X, P.lab x ∈ W ×ˢ RoadLabelledPatterns.Cl 0 (W ×ˢ S)}.PartiallyWellOrderedOn (· ≤ ·) :=
    ih _ _ (hW.prod hK)
  have hTp : ∀ (P : Wd L) (g : ℕ → L × Pat (L × Wd L)), Tp N P → Tp N (P.re g) := fun P g h => by
    cases N with
    | zero => exact h
    | succ N => exact h
  obtain ⟨m, n, mn, ⟨p1, p2⟩, l, s, k, z⟩ := (hp.prod (hW.prod (Set.PartiallyWellOrderedOn.prod h3 (hK.prod hz)))).exists_lt
    (f := fun n => (((f n).A (o n), ¬(f n).A (o n)), (f n).lab (o n), (f n).on (Y n), word (R n) (C n) (Z n), zed (R n) (C n) (Z n)))
    fun n => ⟨trivial, (h1 n).2 _ (ho n), small n _ (hY n) (oY n), wK n _ (Finset.Subset.refl _), hTp _ _ (tz n), fun x hx =>
      ⟨(h1 n).2 x (hZ n hx), wK n _ (Finset.filter_subset _ _)⟩⟩
  refine h2 m n mn (join (hY n) (up m) (up n) (nr m) ?_ s)
  by_cases a : (f m).A (o m)
  · exact glue (sA m a) (sA n (p1 a)) k z
  · have a' : ¬(f n).A (o n) := p2 a
    rw [sB m a, sB n a']
    refine ⟨fun _ => o n, fun x hx => ?_⟩
    obtain rfl := Finset.mem_singleton.1 hx
    refine ⟨Finset.mem_singleton_self _, l, iff_of_false a a', fun y hy => ?_⟩
    obtain rfl := Finset.mem_singleton.1 hy
    exact ⟨fun l => absurd l (lt_irrefl _), fun r => absurd ((f m).lt r) (lt_irrefl _)⟩

/-- **Bounded alternation, with labels from any well-quasi-order on all points.** -/
theorem alt_wqo (N : ℕ) : G N := by
  induction N with
  | zero =>
    refine step fun L _ W _ => Set.partiallyWellOrderedOn_iff_exists_lt.2 fun g hg => ⟨0, 1, one_pos, id, fun x hx => ?_⟩
    rw [show (g 0).X = ∅ from (hg 0).1] at hx
    exact absurd hx (Finset.notMem_empty x)
  | succ N ih => exact step ih

/-! ### 5. Unbounded alternation covers everything without labels -/

/-- x is the end of a chain with n places where a leaf that is above the chain so far lies between two points. -/
inductive Ch (P : Wd L) : ℕ → ℕ → Prop
  | zero {x} : x ∈ P.X → P.A x → Ch P 0 x
  | succ {n x y x'} : Ch P n x → x' ∈ P.X → P.A x' → P.r x x' → y ∈ P.X → ¬P.A y → x < y → y < x' → P.r x y → Ch P (n + 1) x'

theorem Ch.mem {P : Wd L} {n x : ℕ} (h : Ch P n x) : x ∈ P.X ∧ P.A x := by
  cases h with
  | zero a b => exact ⟨a, b⟩
  | succ _ a b => exact ⟨a, b⟩

theorem Ch.up {P : Wd L} {n x z : ℕ} (h : Ch P n x) (hz : z ∈ P.X) (a : P.A z) (r : P.r x z) : Ch P n z := by
  cases h with
  | zero _ _ => exact .zero hz a
  | succ h _ _ r' y1 y2 l l' ry => exact .succ h hz a (P.tr r' r) y1 y2 l (l'.trans (P.lt r)) ry

theorem t_of_not_ch {P : Wd L} {N : ℕ} (h : ∀ x, ¬Ch P N x) : T N P := by
  classical
  refine ⟨fun x => Nat.findGreatest (fun n => Ch P n x) N, fun x hx a => ?_⟩
  have sp : ∀ z ∈ P.X, P.A z → Ch P (Nat.findGreatest (fun n => Ch P n z) N) z := fun z hz b =>
    Nat.findGreatest_spec (P := fun n => Ch P n z) (Nat.zero_le N) (.zero hz b)
  have lt : ∀ z ∈ P.X, P.A z → Nat.findGreatest (fun n => Ch P n z) N < N := fun z hz b =>
    lt_of_le_of_ne (Nat.findGreatest_le _) fun e => h z (by have := sp z hz b; rwa [e] at this)
  refine ⟨lt x hx a, fun y hy b r => ⟨Nat.le_findGreatest (lt x hx a).le ((sp x hx a).up hy b r), fun e w hw c l l' r' => ?_⟩⟩
  have e : Nat.findGreatest (fun n => Ch P n x) N = Nat.findGreatest (fun n => Ch P n y) N := e
  have := Nat.le_findGreatest (P := fun n => Ch P n y) (lt x hx a) (.succ (sp x hx a) hy b r hw c l l' r')
  omega

/-- **A long chain with alternation covers each pattern**, if labels do not matter. -/
theorem cov_of_ch [Preorder L] (tot : ∀ a b : L, a ≤ b) {Q : Wd L} : ∀ (n : ℕ) {x : ℕ}, Ch Q n x → ∀ P : Wd L, P.X.card ≤ n →
    ∃ f, IsW P Q f ∧ ∀ v ∈ P.X, f v < x ∧ (P.A v → Q.r (f v) x) := by
  intro n
  induction n with
  | zero =>
    intro x _ P hP
    rw [Nat.le_zero, Finset.card_eq_zero] at hP
    exact ⟨id, fun v hv => by rw [hP] at hv; exact absurd hv (Finset.notMem_empty v), fun v hv => by rw [hP] at hv; exact absurd hv (Finset.notMem_empty v)⟩
  | succ n ih =>
    intro x' h P hP
    classical
    cases h with
    | @succ _ x y _ h hx' ax' rx y1 y2 l l' ry =>
    by_cases e : P.X = ∅
    · exact ⟨id, fun v hv => by rw [e] at hv; exact absurd hv (Finset.notMem_empty v), fun v hv => by rw [e] at hv; exact absurd hv (Finset.notMem_empty v)⟩
    have ne := Finset.nonempty_iff_ne_empty.2 e
    set w := P.X.max' ne with hw
    have wX : w ∈ P.X := Finset.max'_mem _ _
    have wm : ∀ v ∈ P.X, v ≤ w := fun v hv => Finset.le_max' _ v hv
    obtain ⟨f, f1, f2⟩ := ih h (P.on (P.X.erase w)) (by
      show (P.X.erase w).card ≤ n
      rw [Finset.card_erase_of_mem wX]; omega)
    have xm := h.mem
    let u := if P.A w then x else y
    have u1 : u ∈ Q.X := by dsimp only [u]; split_ifs; exacts [xm.1, y1]
    have u2 : P.A w ↔ Q.A u := by
      dsimp only [u]; split_ifs with c
      · exact iff_of_true c xm.2
      · exact iff_of_false c y2
    have xu : ∀ v ∈ P.X.erase w, f v < u ∧ (P.A v → Q.r (f v) u) := fun v hv => by
      have := f2 v hv
      dsimp only [u]; split_ifs
      · exact this
      · exact ⟨this.1.trans l, fun a => Q.tr (this.2 a) ry⟩
    have ux : u < x' ∧ (P.A w → Q.r u x') := by
      dsimp only [u]; split_ifs with c
      · exact ⟨l.trans l', fun _ => rx⟩
      · exact ⟨l', fun a => absurd a c⟩
    refine ⟨fun v => if v = w then u else f v, fun v hv => ?_, fun v hv => ?_⟩
    · by_cases c : v = w
      · subst c
        simp only [if_true]
        refine ⟨u1, tot _ _, u2, fun z hz => ⟨fun l => absurd l (wm z hz).not_gt, fun r => absurd (P.lt r) (wm z hz).not_gt⟩⟩
      · have hv' := Finset.mem_erase.2 ⟨c, hv⟩
        have := f1 v hv'
        simp only [c, if_false]
        refine ⟨this.1, tot _ _, this.2.2.1, fun z hz => ?_⟩
        by_cases c' : z = w
        · simp only [c', if_true]
          exact ⟨fun _ => (xu v hv').1, fun r => (xu v hv').2 (P.ra r)⟩
        · simp only [c', if_false]
          exact this.2.2.2 z (Finset.mem_erase.2 ⟨c', hz⟩)
    · by_cases c : v = w
      · subst c; simpa only [if_true] using ux
      · have := f2 v (Finset.mem_erase.2 ⟨c, hv⟩)
        simp only [c, if_false]
        exact ⟨this.1.trans (l.trans l'), fun a => Q.tr (this.2 a) rx⟩

/-- **Points of the chain without labels, leaves without labels, no bound.** -/
theorem spine_wqo [Preorder L] (tot : ∀ a b : L, a ≤ b) (f : ℕ → Wd L) : ∃ i j, i < j ∧ WCov (f i) (f j) := by
  by_contra bad
  push Not at bad
  have h : ∀ n, T (f 0).X.card (f (n + 1)) := fun n => t_of_not_ch fun x hx => by
    obtain ⟨g, hg, _⟩ := cov_of_ch tot _ hx (f 0) le_rfl
    exact bad 0 (n + 1) n.succ_pos ⟨g, hg⟩
  obtain ⟨i, j, ij, r⟩ := (alt_wqo (f 0).X.card L Set.univ (Set.partiallyWellOrderedOn_iff_exists_lt.2 fun g _ => ⟨0, 1, one_pos, tot _ _⟩)).exists_lt
    (f := fun n => f (n + 1)) fun n => ⟨h n, fun _ _ => trivial⟩
  exact bad _ _ (by omega) r

#print axioms alt_wqo
#print axioms spine_wqo

/-! ### 6. The coded patterns of order 2 -/

section Codes
open OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnRespectingForestWQO
open LogicUnity.CrossRepo.RnOrderNPatternWQO (LabeledCodeCoversN)

/-- Points with label 0 are ≤₁-below all later points; points with label 1 are ≤₁-maximal. So the points 0 form one ≤₁-chain, and each
point 1 hangs on it, before the next point 0. -/
def LeftSpine (c : ℕ) (lab : ℕ → Fin 2) : Prop :=
  ∀ i j, i < j → j < size c → (lab i = 0 → rel c 1 i j) ∧ (lab i ≠ 0 → ¬rel c 1 i j)

theorem r1_of_r2 {c : ℕ} (hc : pattern 2 c) {x y : ℕ} (hx : x < size c) (hy : y < size c) (n : x ≠ y) (r : rel c 2 x y) : x < y ∧ rel c 1 x y :=
  ⟨lt_of_le_of_ne (pat1_le (pat2_to_pat1 hc) hx hy (pat2_sub1 hc hx hy r)) n, pat2_sub1 hc hx hy r⟩

def leftWd (c : ℕ) (hc : pattern 2 c) (lab : ℕ → Fin 2) (h : LeftSpine c lab) : Wd Unit where
  X := Finset.range (size c)
  A x := lab x = 0
  r x y := x < size c ∧ y < size c ∧ x ≠ y ∧ rel c 2 x y
  lab _ := ()
  ra := fun {x y} ⟨a, b, n, r⟩ => by
    have := r1_of_r2 hc a b n r
    by_contra e
    exact (h x y this.1 b).2 e this.2
  lt := fun ⟨a, b, n, r⟩ => (r1_of_r2 hc a b n r).1
  tr := fun {x y z} ⟨a, b, n, r⟩ ⟨_, b', n', r'⟩ => by
    have h1 := (r1_of_r2 hc a b n r).1
    have h2 := (r1_of_r2 hc b b' n' r').1
    exact ⟨a, b', by omega, pat2_trans hc a b b' r r'⟩
  cv := fun {x y z} l l' ay ⟨a, b, n, r⟩ => by
    have hy := l'.trans b
    have ax : lab x = 0 := by
      by_contra e
      exact (h x z (l.trans l') b).2 e (r1_of_r2 hc a b n r).2
    exact ⟨a, hy, l.ne, pat2_respect hc a hy b ((h x y l hy).1 ax) ((h y z l' b).1 ay) r⟩

theorem fin2 {a b : Fin 2} (h : a = 0 ↔ b = 0) : a = b := by omega

theorem rel_refl {c : ℕ} (hc : pattern 2 c) {x k : ℕ} (hx : x < size c) (h1 : 1 ≤ k) (h2 : k ≤ 2) : rel c k x x := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  exact (hc.2 k (by omega) x hx x hx x hx).1

/-- **One ≤₁-chain with leaves before the next point of the chain**: any two-relation structure, no bound, two labels kept exactly. -/
theorem left_spine_wqo (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n)) (lab : ℕ → ℕ → Fin 2) (h : ∀ n, LeftSpine (c n) (lab n)) :
    ∃ i j, i < j ∧ LabeledCodeCoversN 2 2 (c i) (c j) (fun x => lab i x) (fun x => lab j x) := by
  obtain ⟨i, j, ij, f, hf⟩ := spine_wqo (fun _ _ => le_rfl) fun n => leftWd (c n) (hc n) (lab n) (h n)
  have hf := fun x (hx : x < size (c i)) => hf x (Finset.mem_range.2 hx)
  have sz := fun x (hx : x < size (c i)) => Finset.mem_range.1 (hf x hx).1
  refine ⟨i, j, ij, fun x => ⟨f x, sz x x.2⟩, fun x y l => ((hf x x.2).2.2.2 y (Finset.mem_range.2 y.2)).1 l, fun x => (fin2 (hf x x.2).2.2.1).symm, fun k k1 k2 x y r => ?_⟩
  by_cases e : x = y
  · subst e; exact rel_refl (hc j) (sz x x.2) k1 k2
  have ne : (x : ℕ) ≠ y := fun h => e (Fin.ext h)
  have a := (hf x x.2).2.2.2 y (Finset.mem_range.2 y.2)
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · have l := lt_of_le_of_ne (pat1_le (pat2_to_pat1 (hc i)) x.2 y.2 r) ne
    have ax : lab i x = 0 := by_contra fun n => (h i x y l y.2).2 n r
    exact (h j _ _ (a.1 l) (sz y y.2)).1 ((hf x x.2).2.2.1.1 ax)
  · exact (a.2 ⟨x.2, y.2, ne, r⟩).2.2.2

/-- The points 0 form one ≤₁-chain and come first; the points 1 are ≤₁-maximal, come after them, and may hang at any place of the chain. -/
def RightSpine (c : ℕ) (lab : ℕ → Fin 2) : Prop :=
  ∀ i j, i < j → j < size c → (lab i = 0 → lab j = 0 → rel c 1 i j) ∧ (lab i ≠ 0 → lab j ≠ 0 ∧ ¬rel c 1 i j)

open Classical in
/-- The points of the chain that are ≤₁-below y. -/
noncomputable def base (c : ℕ) (lab : ℕ → Fin 2) (y : ℕ) : Finset ℕ := (Finset.range (size c)).filter fun i => lab i = 0 ∧ rel c 1 i y

open Classical in
/-- New places: a leaf goes directly after the last point of the chain below it, and later leaves go first. -/
noncomputable def pos (c : ℕ) (lab : ℕ → Fin 2) (x : ℕ) : ℕ :=
  if lab x = 0 then (x + 1) * (size c + 1) else (base c lab x).card * (size c + 1) + (size c - x)

section Right
variable {c : ℕ} {lab : ℕ → Fin 2}

theorem mem_base {i y : ℕ} : i ∈ base c lab y ↔ i < size c ∧ lab i = 0 ∧ rel c 1 i y := by classical simp [base]

theorem pos_aa {x y : ℕ} (hx : lab x = 0) (hy : lab y = 0) : pos c lab x < pos c lab y ↔ x < y := by
  simp only [pos, hx, hy, if_true]
  exact ⟨fun h => by have := lt_of_mul_lt_mul_right h (Nat.zero_le _); omega, fun h => Nat.mul_lt_mul_of_pos_right (by omega) (by omega)⟩

theorem pos_ab (hc : pattern 2 c) (h : RightSpine c lab) {x y : ℕ} (hx : x < size c) (hy : y < size c) (ax : lab x = 0) (ay : lab y ≠ 0) :
    pos c lab x < pos c lab y ↔ rel c 1 x y := by
  have hc1 := pat2_to_pat1 hc
  simp only [pos, ax, ay, if_true, if_false]
  constructor
  · intro l
    by_contra n
    have : base c lab y ⊆ Finset.range x := fun i hi => by
      obtain ⟨i1, i2, i3⟩ := mem_base.1 hi
      refine Finset.mem_range.2 (not_le.1 fun l => ?_)
      rcases l.lt_or_eq with l | rfl
      · exact n (pat1_trans hc1 hx i1 hy ((h x i l i1).1 ax i2) i3)
      · exact n i3
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    have := Nat.mul_le_mul_right (size c + 1) this
    rw [Nat.succ_mul] at l
    omega
  · intro r
    have : Finset.range (x + 1) ⊆ base c lab y := fun i hi => by
      have hi := Finset.mem_range.1 hi
      rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with l | rfl
      · have ai : lab i = 0 := by_contra fun n => ((h i x l hx).2 n).1 ax
        exact mem_base.2 ⟨by omega, ai, pat1_trans hc1 (by omega) hx hy ((h i x l hx).1 ai ax) r⟩
      · exact mem_base.2 ⟨hx, ax, r⟩
    have := Finset.card_le_card this
    rw [Finset.card_range] at this
    have := Nat.mul_le_mul_right (size c + 1) this
    omega

theorem pos_bb (hc : pattern 2 c) (h : RightSpine c lab) {x y : ℕ} (hy : y < size c) (l : x < y) (ax : lab x ≠ 0) (ay : lab y ≠ 0) :
    pos c lab y < pos c lab x := by
  have hc1 := pat2_to_pat1 hc
  simp only [pos, ax, ay, if_false]
  have : base c lab y ⊆ base c lab x := fun i hi => by
    obtain ⟨i1, i2, i3⟩ := mem_base.1 hi
    have ix : i < x := by
      by_contra n
      rcases (not_lt.1 n).lt_or_eq with l | rfl
      · exact ((h x i l i1).2 ax).1 i2
      · exact ax i2
    exact mem_base.2 ⟨i1, i2, pat1_convex hc1 i1 (l.trans hy) hy ix.le l.le i3⟩
  have := Nat.mul_le_mul_right (size c + 1) (Finset.card_le_card this)
  omega

theorem pos_inj (hc : pattern 2 c) (h : RightSpine c lab) {x y : ℕ} (hx : x < size c) (hy : y < size c) (e : pos c lab x = pos c lab y) : x = y := by
  have mix : ∀ {x y}, x < size c → y < size c → lab x = 0 → lab y ≠ 0 → pos c lab x ≠ pos c lab y := fun {x y} hx hy ax ay e => by
    simp only [pos, ax, ay, if_true, if_false] at e
    rcases Nat.lt_or_ge x (base c lab y).card with l | l
    · have := Nat.mul_le_mul_right (size c + 1) (Nat.succ_le_of_lt l)
      rw [Nat.succ_eq_add_one] at this
      omega
    · have := Nat.mul_le_mul_right (size c + 1) (Nat.succ_le_succ l)
      rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.succ_mul] at this
      omega
  by_cases ax : lab x = 0 <;> by_cases ay : lab y = 0
  · rcases lt_trichotomy x y with l | l | l
    · exact absurd e ((pos_aa ax ay).2 l).ne
    · exact l
    · exact absurd e ((pos_aa ay ax).2 l).ne'
  · exact absurd e (mix hx hy ax ay)
  · exact absurd e.symm (mix hy hx ay ax)
  · rcases lt_trichotomy x y with l | l | l
    · exact absurd e (pos_bb hc h hy l ax ay).ne'
    · exact l
    · exact absurd e (pos_bb hc h hx l ay ax).ne

theorem lab_of_r2 (hc : pattern 2 c) (h : RightSpine c lab) {x y : ℕ} (hx : x < size c) (hy : y < size c) (n : x ≠ y) (r : rel c 2 x y) :
    lab x = 0 ∧ pos c lab x < pos c lab y := by
  have r1 := r1_of_r2 hc hx hy n r
  have ax : lab x = 0 := by_contra fun e => ((h x y r1.1 hy).2 e).2 r1.2
  refine ⟨ax, ?_⟩
  by_cases ay : lab y = 0
  · exact (pos_aa ax ay).2 r1.1
  · exact (pos_ab hc h hx hy ax ay).2 r1.2

noncomputable def rightWd (c : ℕ) (hc : pattern 2 c) (lab : ℕ → Fin 2) (h : RightSpine c lab) : Wd Unit where
  X := (Finset.range (size c)).image (pos c lab)
  A u := ∃ x < size c, lab x = 0 ∧ pos c lab x = u
  r u v := ∃ x < size c, ∃ y < size c, x ≠ y ∧ rel c 2 x y ∧ pos c lab x = u ∧ pos c lab y = v
  lab _ := ()
  ra := by
    rintro _ _ ⟨x, hx, y, hy, n, r, rfl, rfl⟩
    exact ⟨x, hx, (lab_of_r2 hc h hx hy n r).1, rfl⟩
  lt := by
    rintro _ _ ⟨x, hx, y, hy, n, r, rfl, rfl⟩
    exact (lab_of_r2 hc h hx hy n r).2
  tr := by
    rintro _ _ _ ⟨x, hx, y, hy, n, r, rfl, rfl⟩ ⟨y', hy', z, hz, n', r', e, rfl⟩
    obtain rfl := pos_inj hc h hy' hy e
    have h1 := (r1_of_r2 hc hx hy n r).1
    have h2 := (r1_of_r2 hc hy hz n' r').1
    exact ⟨x, hx, z, hz, by omega, pat2_trans hc hx hy hz r r', rfl, rfl⟩
  cv := by
    rintro _ _ _ l l' ⟨y, hy, ay, rfl⟩ ⟨x, hx, z, hz, n, r, rfl, rfl⟩
    have ax := (lab_of_r2 hc h hx hz n r).1
    have xy := (pos_aa ax ay).1 l
    have yz : rel c 1 y z := by
      by_cases az : lab z = 0
      · exact (h y z ((pos_aa ay az).1 l') hz).1 ay az
      · exact (pos_ab hc h hy hz ay az).1 l'
    exact ⟨x, hx, y, hy, xy.ne, pat2_respect hc hx hy hz ((h x y xy hy).1 ax ay) yz r, rfl, rfl⟩

end Right

/-- **One ≤₁-chain with all leaves after it.** -/
theorem right_spine_wqo (c : ℕ → ℕ) (hc : ∀ n, pattern 2 (c n)) (lab : ℕ → ℕ → Fin 2) (h : ∀ n, RightSpine (c n) (lab n)) :
    ∃ i j, i < j ∧ LabeledCodeCoversN 2 2 (c i) (c j) (fun x => lab i x) (fun x => lab j x) := by
  obtain ⟨i, j, ij, f, hf⟩ := spine_wqo (fun _ _ => le_rfl) fun n => rightWd (c n) (hc n) (lab n) (h n)
  have hf := fun x (hx : x < size (c i)) => hf (pos (c i) (lab i) x) (Finset.mem_image.2 ⟨x, Finset.mem_range.2 hx, rfl⟩)
  have ex : ∀ x, ∃ y, x < size (c i) → y < size (c j) ∧ pos (c j) (lab j) y = f (pos (c i) (lab i) x) := fun x => by
    by_cases hx : x < size (c i)
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.1 (hf x hx).1
      exact ⟨y, fun _ => ⟨Finset.mem_range.1 hy, e⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose g hg using ex
  have lb : ∀ x, x < size (c i) → (lab i x = 0 ↔ lab j (g x) = 0) := fun x hx => by
    have k := (hf x hx).2.2.1
    constructor
    · intro a
      obtain ⟨y, hy, ay, e⟩ := k.1 ⟨x, hx, a, rfl⟩
      rwa [pos_inj (hc j) (h j) hy (hg x hx).1 (e.trans (hg x hx).2.symm)] at ay
    · intro a
      obtain ⟨y, hy, ay, e⟩ := k.2 ⟨g x, (hg x hx).1, a, (hg x hx).2⟩
      rwa [pos_inj (hc i) (h i) hy hx e] at ay
  have od : ∀ x y, x < size (c i) → y < size (c i) → pos (c i) (lab i) x < pos (c i) (lab i) y → pos (c j) (lab j) (g x) < pos (c j) (lab j) (g y) :=
    fun x y hx hy l => by
      rw [(hg x hx).2, (hg y hy).2]
      exact ((hf x hx).2.2.2 _ (Finset.mem_image.2 ⟨y, Finset.mem_range.2 hy, rfl⟩)).1 l
  have mono : ∀ x y, x < y → y < size (c i) → g x < g y := fun x y l hy => by
    have hx := l.trans hy
    by_cases ax : lab i x = 0 <;> by_cases ay : lab i y = 0
    · exact (pos_aa ((lb x hx).1 ax) ((lb y hy).1 ay)).1 (od x y hx hy ((pos_aa ax ay).2 l))
    · by_contra n
      have a := (lb x hx).1 ax
      have b := fun e => ay ((lb y hy).2 e)
      rcases (not_lt.1 n).lt_or_eq with n | e
      · exact ((h j _ _ n (hg x hx).1).2 b).1 a
      · exact b (e ▸ a)
    · exact absurd ay ((h i x y l hy).2 ax).1
    · have a := fun e => ax ((lb x hx).2 e)
      have b := fun e => ay ((lb y hy).2 e)
      have o := od y x hy hx (pos_bb (hc i) (h i) hy l ax ay)
      by_contra n
      rcases (not_lt.1 n).lt_or_eq with n | e
      · exact absurd o (pos_bb (hc j) (h j) (hg x hx).1 n b a).not_gt
      · rw [e] at o; exact absurd o (lt_irrefl _)
  refine ⟨i, j, ij, fun x => ⟨g x, (hg x x.2).1⟩, fun x y l => mono x y l y.2, fun x => (fin2 (lb x x.2)).symm, fun k k1 k2 x y r => ?_⟩
  by_cases e : x = y
  · subst e; exact rel_refl (hc j) (hg x x.2).1 k1 k2
  have ne : (x : ℕ) ≠ y := fun h => e (Fin.ext h)
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · have l := lt_of_le_of_ne (pat1_le (pat2_to_pat1 (hc i)) x.2 y.2 r) ne
    have ax : lab i x = 0 := by_contra fun n => ((h i x y l y.2).2 n).2 r
    by_cases ay : lab i y = 0
    · exact (h j _ _ (mono x y l y.2) (hg y y.2).1).1 ((lb x x.2).1 ax) ((lb y y.2).1 ay)
    · exact (pos_ab (hc j) (h j) (hg x x.2).1 (hg y y.2).1 ((lb x x.2).1 ax) fun e => ay ((lb y y.2).2 e)).1
        (od x y x.2 y.2 ((pos_ab (hc i) (h i) x.2 y.2 ax ay).2 r))
  · obtain ⟨x', hx', y', hy', _, r', e1, e2⟩ := ((hf x x.2).2.2.2 _ (Finset.mem_image.2 ⟨y, Finset.mem_range.2 y.2, rfl⟩)).2 ⟨x, x.2, y, y.2, ne, r, rfl, rfl⟩
    rw [pos_inj (hc j) (h j) hx' (hg x x.2).1 (e1.trans (hg x x.2).2.symm), pos_inj (hc j) (h j) hy' (hg y y.2).1 (e2.trans (hg y y.2).2.symm)] at r'
    exact r'

end Codes

#print axioms left_spine_wqo
#print axioms right_spine_wqo

end LogicUnity.CrossRepo.RoadLabelledSpine
