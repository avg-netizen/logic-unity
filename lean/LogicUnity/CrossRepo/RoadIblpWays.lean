import LogicUnity.CrossRepo.RoadIblpFacts

/-! Tools for the ladder lemma: renamed rows, ways, what `between` contains, and all pairs of a member
of the family of a medium row. -/
namespace LogicUnity.CrossRepo.RoadIblpWays

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan RoadIblpFacts

theorem cnt_image {f : ℕ → ℕ} (m : StrictMono f) (A : Finset ℕ) (x : ℕ) : cnt (A.image f) (f x) = cnt A x := by
  unfold cnt
  rw [filter_image, card_image_of_injective _ m.injective]
  congr 1; ext z; simp only [mem_filter, m.lt_iff_lt]

theorem mapR_pair {f : ℕ → ℕ} (m : StrictMono f) {r : DRow} {x y : ℕ} (h : Pair r x y) :
    Pair (mapR f r) (f x) (f y) :=
  ⟨mem_image_of_mem f h.1, mem_image_of_mem f h.2.1, by
    change cnt (r.pts.image f) _ = cnt (r.pts.image f) _ + r.step
    rw [cnt_image m, cnt_image m]; exact h.2.2⟩

theorem mapR_pair_inv {f : ℕ → ℕ} (m : StrictMono f) {r : DRow} {x y : ℕ} (h : Pair (mapR f r) x y) :
    ∃ x' y', x = f x' ∧ y = f y' ∧ Pair r x' y' := by
  obtain ⟨x', hx, rfl⟩ := mem_image.mp h.1
  obtain ⟨y', hy, rfl⟩ := mem_image.mp h.2.1
  refine ⟨x', y', rfl, rfl, hx, hy, ?_⟩
  have := h.2.2
  change cnt (r.pts.image f) _ = cnt (r.pts.image f) _ + r.step at this
  rwa [cnt_image m, cnt_image m] at this

theorem mapR_card {f : ℕ → ℕ} (m : StrictMono f) (r : DRow) : (mapR f r).pts.card = r.pts.card :=
  card_image_of_injective _ m.injective

theorem mapR_first {f : ℕ → ℕ} (m : StrictMono f) {r : DRow} {a : ℕ} (h : First r a) : First (mapR f r) (f a) := by
  refine ⟨mem_image_of_mem f h.1, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  exact m.monotone (h.2 y hy)

theorem mapR_shape {f : ℕ → ℕ} (m : StrictMono f) {r : DRow} {N : ℕ} (h : Shape r N) : Shape (mapR f r) (f N) := by
  refine ⟨⟨mem_image_of_mem f h.top.1, fun x hx => ?_⟩, h.pos, ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_image.mp hx; exact m.monotone (h.top.2 y hy)
  · rw [mapR_card m]; exact h.len
  · rw [mapR_card m]; exact h.kind

theorem _root_.LogicUnity.CrossRepo.RoadIblpNative.First.uniq {r : DRow} {a b : ℕ} (h : First r a) (k : First r b) : a = b :=
  le_antisymm (h.2 b k.1) (k.2 a h.1)

theorem exists_first {r : DRow} {N : ℕ} (h : N ∈ r.pts) : ∃ m, First r m :=
  ⟨r.pts.min' ⟨N, h⟩, min'_mem _ _, fun x hx => min'_le _ x hx⟩

/-- pivot and next point as points -/
theorem _root_.LogicUnity.CrossRepo.RoadIblpFacts.Shape.pivot {r : DRow} {N : ℕ} (h : Shape r N) :
    Row.pivot r ∈ r.pts ∧ cnt r.pts (Row.pivot r) = r.step := by
  obtain ⟨x, hx, c⟩ := exists_cnt h.len
  rw [Row.pivot, nth_eq hx c]; exact ⟨hx, c⟩

theorem _root_.LogicUnity.CrossRepo.RoadIblpFacts.Shape.lim {r : DRow} {N : ℕ} (h : Shape r N) :
    Row.lim r ∈ r.pts ∧ cnt r.pts (Row.lim r) = r.step - 1 := by
  obtain ⟨x, hx, c⟩ := exists_cnt (show r.step - 1 < _ from lt_of_le_of_lt (Nat.sub_le _ _) h.len)
  rw [Row.lim, nth_eq hx c]; exact ⟨hx, c⟩

theorem _root_.LogicUnity.CrossRepo.RoadIblpFacts.Shape.pivot_lim {r : DRow} {N : ℕ} (h : Shape r N) : Row.pivot r < Row.lim r :=
  lt_of_cnt (A := r.pts) (by have := h.pivot.2; have := h.lim.2; have := h.pos; omega)

theorem _root_.LogicUnity.CrossRepo.RoadIblpFacts.Shape.pivot_pair {r : DRow} {N : ℕ} (h : Shape r N) : Pair r (Row.pivot r) N :=
  ⟨h.pivot.1, h.top.1, by rw [h.pivot.2, cnt_top h.top.2]; omega⟩

theorem _root_.LogicUnity.CrossRepo.RoadIblpFacts.Shape.lim_lt {r : DRow} {N : ℕ} (h : Shape r N) (two : 2 ≤ r.step) : Row.lim r < N := by
  refine lt_of_le_of_ne (h.top.2 _ h.lim.1) fun e => ?_
  have := h.lim.2; rw [e, cnt_top h.top.2] at this; omega

/-! ### Ways -/

theorem _root_.LogicUnity.CrossRepo.RoadIblpDiagram.OnWay.le {X : Diagram} (t : Tops X) {v y : ℕ} (h : OnWay X v y) : y ≤ v := by
  induction h with
  | here => exact le_rfl
  | step a b _ ih => exact ih.trans (father_lt t a b).le

theorem _root_.LogicUnity.CrossRepo.RoadIblpDiagram.OnWay.trans {X : Diagram} {v y z : ℕ} (h : OnWay X v y) (k : OnWay X y z) : OnWay X v z := by
  induction h with
  | here => exact k
  | step a b _ ih => exact .step a b (ih k)

theorem _root_.LogicUnity.CrossRepo.RoadIblpDiagram.OnWay.between {X : Diagram} (t : Tops X) {v x y : ℕ} (hx : OnWay X v x) (hy : OnWay X v y) (l : x ≤ y) :
    OnWay X y x := by
  induction hy with
  | here => exact hx
  | step a b p ih =>
    cases hx with
    | here => have := p.le t; have := father_lt t a b; omega
    | step _ _ q => exact ih q l

theorem mem_between {X : Diagram} (t : Tops X) (stop : ℕ) : ∀ f x, x ≤ f → x ≤ X.length → ∀ y,
    (y ∈ between X stop f x ↔ stop < y ∧ y < x ∧ OnWay X x y) := by
  intro f
  induction f with
  | zero => intro x a _ y; simp only [between, notMem_empty, false_iff]; omega
  | succ f ih =>
    intro x a b y
    simp only [between]
    rcases Nat.eq_zero_or_pos x with e | pos
    · subst e
      split
      · simp only [notMem_empty, false_iff]; omega
      · next k =>
        exfalso
        rcases Nat.eq_zero_or_pos X.length with e | pos
        · have : X = [] := List.length_eq_zero_iff.mp e
          subst this
          exact k (by simp [row, Row.father, nth])
        · have h1 := father_lt t (v := 1) (by omega) pos
          have : row X 0 = row X 1 := rfl
          rw [this] at k; omega
    have fl := father_lt t pos b
    split
    · next k =>
      simp only [notMem_empty, false_iff]
      rintro ⟨h1, h2, h3⟩
      cases h3 with
      | here => omega
      | step _ _ p => have := p.le t; omega
    · next k =>
      rw [mem_insert, ih _ (by omega) (by omega)]
      constructor
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨by omega, fl, .step pos b (.here _)⟩
        · exact ⟨h1, by omega, .step pos b h3⟩
      · rintro ⟨h1, h2, h3⟩
        cases h3 with
        | here => omega
        | step _ _ p =>
          rcases Nat.eq_or_lt_of_le (p.le t) with e | l
          · exact .inl e
          · exact .inr ⟨h1, l, p⟩

/-- what a native completion inserts -/
theorem mem_native {X : Diagram} (t : Tops X) {r : DRow} {N : ℕ} (h : Shape r N) (two : 2 ≤ r.step)
    (N1 : N ≤ X.length + 1) (y : ℕ) :
    y ∈ native X r ↔ Row.pivot r < y ∧ y < Row.lim r ∧ OnWay X (Row.lim r) y := by
  have := h.lim_lt two
  unfold native
  rw [if_neg (by have := h.kind; omega)]
  exact mem_between t _ _ _ le_rfl (by omega) y

/-! ### All pairs of a member of the family of a medium row -/

theorem _root_.LogicUnity.CrossRepo.RoadIblpNative.Site.targets {N : ℕ} {s : DRow} {T : Finset ℕ} {p a : ℕ} (h : Site N s T p a)
    (med : s.pts.card = 2 * s.step) {i : ℕ} (hi : i ≤ T.card) {x y : ℕ} (q : Pair (member N s T i) x y) :
    Pair s x y ∨ ∃ j, j < i ∧ x ∈ T ∧ (T.filter (· < x)).card = j ∧ y = N + (j + 1) := by
  set A := (member N s T i).pts with hA
  set l := (member N s T i).step with hl
  have cm := h.card_member hi
  have pos : 0 < l := by
    have := h.step; have := h.notLong; have := card_pos.mpr ⟨x, q.1⟩; rw [← hl] at cm
    split at cm <;> omega
  have uni : ∀ x', Pair (member N s T i) x' y → x' = x := fun x' q' =>
    cnt_inj q'.1 q.1 (by have := q.2.2; have := q'.2.2; omega)
  -- the targets of the member
  set old := s.pts.filter fun z => cnt s.pts z < s.step with hold
  have co : old.card = s.step := by
    have : old = s.pts.filter (p < ·) := by
      ext z; simp only [hold, mem_filter]
      refine and_congr_right fun hz => ⟨fun c => ?_, fun c => ?_⟩
      · exact lt_of_cnt (A := s.pts) (by have := h.piv.2; omega)
      · have := cnt_lt c hz; have := h.piv.2; omega
    rw [this]; exact h.piv.2
  have src : ∀ z ∈ old, ∃ w, Pair s w z := by
    intro z hz
    obtain ⟨hz, c⟩ := mem_filter.mp hz
    obtain ⟨w, hw, cw⟩ := exists_cnt (A := s.pts) (k := cnt s.pts z + s.step) (by omega)
    exact ⟨w, hw, hz, cw⟩
  have pt : ∀ j < i, ∃ t ∈ T, (T.filter (· < t)).card = j := fun j hj => exists_place T (by omega)
  have sub : old ∪ Ioc N (N + i) ⊆ A.filter fun z => cnt A z < A.card - l := by
    intro z hz
    have : ∃ w, Pair (member N s T i) w z := by
      rcases mem_union.mp hz with k | k
      · obtain ⟨w, hw⟩ := src z k; exact ⟨w, h.old_pair hi hw⟩
      · rw [mem_Ioc] at k
        obtain ⟨t, ht, pl⟩ := pt (z - N - 1) (by omega)
        refine ⟨t, ?_⟩
        have := h.new_pair hi ht pl (by omega)
        rwa [show N + (z - N - 1 + 1) = z by omega] at this
    obtain ⟨w, hw⟩ := this
    have h1 := cnt_lt_card hw.1; have h2 := hw.2.2
    rw [← hA] at h1 h2; rw [← hl] at h2
    exact mem_filter.mpr ⟨hw.2.1, by omega⟩
  have cr : (A.filter fun z => cnt A z < A.card - l).card = A.card - l := by
    have inj : Set.InjOn (cnt A) (A.filter fun z => cnt A z < A.card - l) := fun x hx y hy e =>
      cnt_inj (mem_filter.mp hx).1 (mem_filter.mp hy).1 e
    rw [← card_image_of_injOn inj]
    have : (A.filter fun z => cnt A z < A.card - l).image (cnt A) = range (A.card - l) := by
      ext k; simp only [mem_image, mem_filter, mem_range]
      constructor
      · rintro ⟨z, ⟨_, c⟩, rfl⟩; exact c
      · intro hk
        obtain ⟨z, hz, c⟩ := exists_cnt (A := A) (k := k) (by omega)
        exact ⟨z, ⟨hz, by omega⟩, c⟩
    rw [this, card_range]
  have cs : (old ∪ Ioc N (N + i)).card = s.step + i := by
    rw [card_union_of_disjoint, co, Nat.card_Ioc]
    · omega
    · rw [disjoint_left]; intro z hz hw
      rw [mem_Ioc] at hw; have := h.top.2 z (mem_filter.mp hz).1; omega
  have eqs := eq_of_subset_of_card_le sub (by
    rw [cr, cs]
    have st : l = (if s.pts.card < 2 * s.step ∨ i = T.card then s.step else s.step + 1) + i := rfl
    rw [← hA, ← hl] at cm
    by_cases e : i = T.card
    · rw [if_neg (by tauto)] at cm; rw [if_pos (.inr e)] at st; omega
    · rw [if_pos ⟨med, e⟩] at cm; rw [if_neg (by omega)] at st; omega)
  have hy : y ∈ old ∪ Ioc N (N + i) := by
    rw [eqs, mem_filter]
    have h1 := cnt_lt_card q.1; have h2 := q.2.2
    rw [← hA] at h1 h2; rw [← hl] at h2
    exact ⟨q.2.1, by omega⟩
  rcases mem_union.mp hy with k | k
  · obtain ⟨w, hw⟩ := src y k
    have := uni w (h.old_pair hi hw); subst this
    exact .inl hw
  · rw [mem_Ioc] at k
    obtain ⟨t, ht, pl⟩ := pt (y - N - 1) (by omega)
    have := h.new_pair hi ht pl (by omega)
    rw [show N + (y - N - 1 + 1) = y by omega] at this
    have := uni t this; subst this
    exact .inr ⟨y - N - 1, by omega, ht, pl, by omega⟩

end LogicUnity.CrossRepo.RoadIblpWays
