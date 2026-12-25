import TwrRule

/-!
# The values of the diagrams: the rule gives the towered action

* `least_with_marks`: a covering of the pattern of a diagram over ℕ that sends no mark k below `post n k` is nowhere below `val`.
  `pict_least`: **if the marks 0, …, k−1 are all present, `val` is the least copy.**
* `val_move`: the value of a moved point in the new diagram is `shove h` of its old value.
* `tower_rule`: the three together, for every strictly increasing h.
* `low_value`, `block_value`: every ordinal below `block n`, and every ordinal in the block of a mark, is a value. So the rule describes the
  action on all points that it moves.
* `shove_least`: `shove h` is the least strictly increasing map that sends mark k to mark h(k) for all k.
* `pair_moves`: for n ≥ 1 the diagram with the pair 0 ≤₂ 1 behind each mark; both points of the pair move.
* `tower_laws`: which laws hold for `towered n H`, and that "every name becomes a mark" fails, for every n.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Alexander313.Carlson Ordinal

open Chain

namespace Twr

/-- The least copy with positive points. -/
theorem Piece.least_pos {n : ℕ} (A : Piece n) {g : ℚ → Ordinal.{0}} (h : A.P.CoveringR g) (pos : ∀ q ∈ A.P.U, 0 < g q)
    {q : ℚ} (m : q ∈ A.P.U) : 1 + A.lab q ≤ g q := by
  have sp {q} (m : q ∈ A.P.U) : 1 + (g q - 1) = g q := add_split (one_le_of (pos q m))
  have cov : A.P.CoveringR fun q => g q - 1 := by
    refine ⟨fun x hx y hy l => ?_,fun x hx y hy r => ?_,fun x hx y hy r => ?_⟩
    · have := h.1 x hx y hy l
      rw [← sp hx,← sp hy] at this
      exact (add_lt_add_iff_left _).mp this
    · have := h.2.1 x hx y hy r
      rw [← sp hx,← sp hy] at this
      exact (one_add_rel _ _).1.mp this
    · have := h.2.2 x hx y hy r
      rw [← sp hx,← sp hy] at this
      exact (one_add_rel _ _).2.mp this
  rw [← sp m]
  exact (add_le_add_iff_left _).mpr (A.lab_least cov m)

section
variable {n : ℕ} {D : Tower n ℕ} {S : Finset ℕ} {c : Spot n ℕ → Ordinal.{0}}

theorem cover_tail (h : (pict D S).CoveringR c) (i : Fin (n+2)) : ends n i ≤ c (.tail i) :=
  ends_least (c := fun i => c (.tail i)) (fun _ _ l => h.1 _ in_tail _ in_tail (Spot.tail_tail.mpr l))
    (fun _ _ l => h.2.2 _ in_tail _ in_tail l) i

/-- A covering sends each mark to a mark, or above all marks. -/
theorem cover_post (h : (pict D S).CoveringR c) {k : ℕ} (hk : k ∈ S) :
    (∃ m, c (.mark k) = post n m) ∨ ∀ m, post n m ≤ c (.mark k) := by
  have r : R1 (c (.mark k)) (c (.tail (Fin.last _))) := h.2.1 _ (in_mark.mpr hk) _ in_tail trivial
  have t : tip n ≤ c (.tail (Fin.last _)) := ends_last n ▸ cover_tail h _
  rcases spots (n := n) (c (.mark k)) with l|⟨m,ρ,l,e⟩|l
  · exact (under_free n l ((block_lt_tip n).le.trans t) r).elim
  · rcases zero_or ρ with p|rfl
    · rw [e] at r
      exact (inside_free n m p l ((post_lt n _).le.trans t) r).elim
    · exact Or.inl ⟨m,by rw [e,add_zero]⟩
  · exact Or.inr l

/-- **With the marks as constants `val` is least.** -/
theorem least_with_marks (h : (pict D S).CoveringR c) (hm : ∀ k ∈ S, post n k ≤ c (.mark k)) {a : Spot n ℕ}
    (ha : a ∈ (pict D S).U) : val id D a ≤ c a := by
  classical
  cases a with
  | low q =>
    have m := in_low.mp ha
    refine Piece.lab_least (g := fun q => c (.low q)) D.low ⟨fun x hx y hy l => ?_,fun x hx y hy r => ?_,fun x hx y hy r => ?_⟩ m
    · exact h.1 _ (in_low.mpr hx) _ (in_low.mpr hy) (by simpa using l)
    · exact h.2.1 _ (in_low.mpr hx) _ (in_low.mpr hy) r
    · exact h.2.2 _ (in_low.mpr hx) _ (in_low.mpr hy) r
  | mark k => exact hm k (in_mark.mp ha)
  | tail i => exact cover_tail h i
  | inner k q =>
    obtain ⟨hk,hq⟩ := in_inner.mp ha
    let A := (D.block k).P
    have pat : A.IsPattern := (D.block k).pat
    have inU {p} (hp : p ∈ A.U) : (.inner k p : Spot n ℕ) ∈ (pict D S).U := in_inner.mpr ⟨hk,hp⟩
    have up {p} (hp : p ∈ A.U) : c (.mark k) < c (.inner k p) := h.1 _ (in_mark.mpr hk) _ (inU hp) (by simp)
    have lt : val id D (.inner k q) < post n (k+1) := inner_next (Piece.lab_block hq)
    rcases lt_or_ge (c (.inner k q)) (post n (k+1)) with t|t
    swap
    · exact lt.le.trans t
    have at' {p} (hp : p ∈ A.U) : post n k < c (.inner k p) := (hm k hk).trans_lt (up hp)
    let d : ℚ → Ordinal.{0} := fun p => c (.inner k p) - post n k
    have sp {p} (hp : p ∈ A.U) : post n k + d p = c (.inner k p) := add_split (at' hp).le
    have dpos {p} (hp : p ∈ A.U) : 0 < d p := sub_pos' (at' hp)
    have dlt {p} (hp : p ∈ A.U) (l : c (.inner k p) < post n (k+1)) : d p < block n := by
      rw [← sp hp,post_succ] at l
      exact (add_lt_add_iff_left _).mp l
    have dm {p p'} (hp : p ∈ A.U) (hp' : p' ∈ A.U) (l : p < p') : c (.inner k p) < c (.inner k p') :=
      h.1 _ (inU hp) _ (inU hp') (by simpa using l)
    -- the points that leave the block are covered in the block, above the others
    let V := A.U.filter fun p => ¬ c (.inner k p) < post n (k+1)
    let W := A.U.filter fun p => c (.inner k p) < post n (k+1)
    have hξ : W.sup d < block n := (Finset.sup_lt_iff (block_pos n)).mpr fun p hp =>
      dlt (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
    obtain ⟨g,G⟩ := low_cover n pat (D.block k).low hξ
    let f : ℚ → Ordinal.{0} := fun p => if c (.inner k p) < post n (k+1) then d p else g p
    have f₁ {p} (l : c (.inner k p) < post n (k+1)) : f p = d p := if_pos l
    have f₂ {p} (l : ¬ c (.inner k p) < post n (k+1)) : f p = g p := if_neg l
    have dr {x y} (hx : x ∈ A.U) (hy : y ∈ A.U) (l : x < y) :
        (R1 (c (.inner k x)) (c (.inner k y)) ↔ R1 (d x) (d y)) ∧ (R2 (c (.inner k x)) (c (.inner k y)) ↔ R2 (d x) (d y)) := by
      have m := dm hx hy l
      rw [← sp hx,← sp hy] at m ⊢
      exact move_iff (post_wall n k) (dpos hx) ((add_lt_add_iff_left _).mp m).le
    have key {x y} (hx : x ∈ A.U) (hy : y ∈ A.U) (r : A.r₁ x y) (kx : c (.inner k x) < post n (k+1)) :
        c (.inner k y) < post n (k+1) := by
      by_contra ky
      have r' : R1 (c (.inner k x)) (c (.inner k y)) := h.2.1 _ (inU hx) _ (inU hy) ⟨rfl,r⟩
      rw [← sp hx] at r'
      exact inside_free n k (dpos hx) (dlt hx kx) (not_lt.mp ky) r'
    have cov : A.CoveringR f := by
      refine ⟨fun x hx y hy l => ?_,fun x hx y hy r => ?_,fun x hx y hy r => ?_⟩
      · have m := dm hx hy l
        by_cases ky : c (.inner k y) < post n (k+1)
        · rw [f₁ ky,f₁ (m.trans ky)]
          rw [← sp hx,← sp hy] at m
          exact (add_lt_add_iff_left _).mp m
        · by_cases kx : c (.inner k x) < post n (k+1)
          · rw [f₁ kx,f₂ ky]
            exact (Finset.le_sup (f := d) (Finset.mem_filter.mpr ⟨hx,kx⟩)).trans_lt (G.above y hy)
          · rw [f₂ kx,f₂ ky]; exact G.mono x hx y hy l
      · rcases (pat.le₁ x hx y hy r).lt_or_eq with l|rfl
        swap
        · exact R1_refl _
        by_cases kx : c (.inner k x) < post n (k+1)
        · rw [f₁ kx,f₁ (key hx hy r kx)]
          exact (dr hx hy l).1.mp (h.2.1 _ (inU hx) _ (inU hy) ⟨rfl,r⟩)
        · rw [f₂ kx,f₂ fun t => kx ((dm hx hy l).trans t)]; exact G.one x hx y hy r
      · have r₁ := pat.sub₂ x hx y hy r
        rcases (pat.le₁ x hx y hy r₁).lt_or_eq with l|rfl
        swap
        · exact R2_refl _
        by_cases kx : c (.inner k x) < post n (k+1)
        · rw [f₁ kx,f₁ (key hx hy r₁ kx)]
          exact (dr hx hy l).2.mp (h.2.2 _ (inU hx) _ (inU hy) ⟨rfl,r⟩)
        · rw [f₂ kx,f₂ fun t => kx ((dm hx hy l).trans t)]; exact G.two x hx y hy r
    have pos : ∀ p ∈ A.U, 0 < f p := by
      intro p hp
      by_cases l : c (.inner k p) < post n (k+1)
      · rw [f₁ l]; exact dpos hp
      · rw [f₂ l]; exact (bot_le : (0 : Ordinal.{0}) ≤ _).trans_lt (G.above p hp)
    have e := (D.block k).least_pos cov pos hq
    rw [f₁ t] at e
    rw [← sp hq]
    exact (add_le_add_iff_left _).mpr e

end

/-- **The least copy of a diagram with the marks 0, …, k−1** is `val`: the marks take care of themselves. -/
theorem pict_least {n : ℕ} {D : Tower n ℕ} {k : ℕ} {c : Spot n ℕ → Ordinal.{0}} (h : (pict D (Finset.range k)).CoveringR c)
    {a : Spot n ℕ} (ha : a ∈ (pict D (Finset.range k)).U) : val id D a ≤ c a := by
  refine least_with_marks h (fun j => ?_) ha
  have M := post_mono n
  induction j with
  | zero =>
    intro hj
    rcases cover_post h hj with ⟨m,e⟩|l
    · rw [e]; exact M.monotone (Nat.zero_le m)
    · exact l 0
  | succ j ih =>
    intro hj
    have hj' : j ∈ Finset.range k := Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
    have l := (ih hj').trans_lt (h.1 _ (in_mark.mpr hj') _ (in_mark.mpr hj) (by simp))
    rcases cover_post h hj with ⟨m,e⟩|l'
    · rw [e] at l ⊢; exact M.monotone (M.lt_iff_lt.mp l)
    · exact l' _

/-- **The value of a moved point** is the moved value. -/
theorem val_move {n : ℕ} (h : ℕ ↪o ℕ) {D : Tower n ℕ} {S : Finset ℕ} {a : Spot n ℕ} (ha : a ∈ (pict D S).U) :
    val id (D.map h) (a.map h) = shove n h (val id D a) := by
  have M := post_mono n
  cases a with
  | low q =>
    have l : D.low.lab q < post n 0 := by rw [post_zero]; exact Piece.lab_block (in_low.mp ha)
    have e : val id D (.low q) = D.low.lab q := rfl
    have e' : val id (D.map h) (Spot.map h (.low q)) = D.low.lab q := rfl
    rw [e,e']
    exact (go_low (h := h) M l).symm
  | mark k => exact (go_mark M k).symm
  | inner k q =>
    have e : val id D (.inner k q) = post n k + (1 + (D.block k).lab q) := rfl
    have e' : val id (D.map h) (Spot.map h (.inner k q)) = post n (h k) + (1 + ((D.map h).block (h k)).lab q) := rfl
    rw [e,e',Tower.map_block]
    exact (shove_at k (one_add_block (Piece.lab_block (in_inner.mp ha).2))).symm
  | tail i => exact (go_high M fun k => (post_ends k i).le).symm

/-- **The rule acts on finite patterns and on their least copies.** h is strictly increasing and sends the numbers below k below l. The
rule turns the pattern of D on the marks 0, …, k−1 into a pattern on the marks 0, …, l−1. Both patterns have `val` as least copy, the
old points keep their relations, and the values of the old points move by `shove n h`. -/
theorem tower_rule {n : ℕ} (h : ℕ ↪o ℕ) (D : Tower n ℕ) {k l : ℕ} (hk : ∀ j < k, h j < l) :
    (∀ (E : Tower n ℕ) (m : ℕ), (pict E (Finset.range m)).IsPattern ∧
      Str.IsIso (pict E (Finset.range m)) (Str.ofOrdinals ((pict E (Finset.range m)).U.image (val id E))) (val id E) ∧
      ∀ c, (pict E (Finset.range m)).CoveringR c → ∀ a ∈ (pict E (Finset.range m)).U, val id E a ≤ c a) ∧
    (∀ a b, ((D.map h).one (a.map h) (b.map h) ↔ D.one a b) ∧ ((D.map h).two (a.map h) (b.map h) ↔ D.two a b)) ∧
    ∀ a ∈ (pict D (Finset.range k)).U, a.map h ∈ (pict (D.map h) (Finset.range l)).U ∧
      val id (D.map h) (a.map h) = shove n h (val id D a) :=
  ⟨fun E m => ⟨(pict_isPattern E _).1,pict_iso (fun _ _ _ _ l => l),fun _ c _ m => pict_least c m⟩,rel_map h D,fun _ m =>
    ⟨in_map h D (fun j hj => Finset.mem_range.mpr (hk j (Finset.mem_range.mp hj))) m,val_move h m⟩⟩

/-! ### Every point that moves is a value -/

/-- Every ordinal below `block n` is a value of a piece. -/
theorem low_value {n : ℕ} {a : Ordinal.{0}} (h : a < block n) : ∃ A : Piece n, ∃ q ∈ A.P.U, A.lab q = a := by
  classical
  obtain ⟨U,ha,iU⟩ := (isominimal_core_iff_lt a).mpr (h.trans ((block_lt_tip n).trans (tip_core n)))
  let V := U.filter (· < block n)
  have sub : V ⊆ U := Finset.filter_subset _ _
  have low : ∀ x ∈ U, ∀ y ∈ V, x ≤ y → x ∈ V := fun x hx y hy l =>
    Finset.mem_filter.mpr ⟨hx,l.trans_lt (Finset.mem_filter.mp hy).2⟩
  have iV : IsominimalOrdinalSet V := iU.of_initial_correct sub low ((Str.kCorrect_one_iff_no_crossing sub low).mpr
    fun x hx y hy r => by
      refine Finset.mem_filter.mpr ⟨hy,?_⟩
      by_contra t
      exact under_free n (Finset.mem_filter.mp hx).2 (not_lt.mp t) r)
  obtain ⟨g,mg⟩ := numbering V
  let f : Ordinal.{0} → ℚ := fun x => g x
  have mf : ∀ x ∈ V, ∀ y ∈ V, x < y → f x < f y := fun x hx y hy l => Nat.cast_lt.mpr (mg hx hy l)
  have inj : Set.InjOn f V := by
    intro x hx y hy e
    rcases lt_trichotomy x y with l|l|l
    · exact absurd e (mf x hx y hy l).ne
    · exact l
    · exact absurd e (mf y hy x hx l).ne'
  have e := Str.map_isIso (Str.ofOrdinals V) f mf
  let i : ℚ → Ordinal.{0} := Function.invFunOn f V
  have iv {x} (hx : x ∈ V) : i (f x) = x := inj (Function.invFunOn_mem ⟨x,hx,rfl⟩) hx (Function.invFunOn_eq ⟨x,hx,rfl⟩)
  have pre {q} (hq : q ∈ ((Str.ofOrdinals V).map f).U) : ∃ x ∈ V, f x = q := Finset.mem_image.mp hq
  let A : Piece n := ⟨(Str.ofOrdinals V).map f,e.isPattern (Str.ofOrdinals_isPattern V),by
    intro Y hY line
    by_contra t
    have m : ∀ x ∈ Y, ∀ y ∈ Y, x < y → i x < i y := by
      intro x hx y hy l
      obtain ⟨u,hu,rfl⟩ := pre (hY hx)
      obtain ⟨v,hv,rfl⟩ := pre (hY hy)
      rw [iv hu,iv hv]; exact (e.lt_iff hu hv).mp l
    refine tip_least n (Long.less (n := Y.card) ⟨Y.image i,card_image_of_mono Y i m,?_,?_⟩ (by omega))
    · intro y hy
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨x,hx,rfl⟩ := pre (hY hq)
      rw [iv hx]; exact (Finset.mem_filter.mp hx).2.trans (block_lt_tip n)
    · intro x hx y hy l
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
      have pq : p ≤ q := by
        by_contra t
        exact absurd (m q hq p hp (not_le.mp t)) (not_lt.mpr l)
      have r := line p hp q hq pq
      obtain ⟨u,hu,rfl⟩ := pre (hY hp)
      obtain ⟨v,hv,rfl⟩ := pre (hY hq)
      rw [iv hu,iv hv]; exact (e.2.2 u hu v hv).2.mpr r⟩
  have av : a ∈ V := Finset.mem_filter.mpr ⟨ha,h⟩
  refine ⟨A,f a,e.mem av,le_antisymm ?_ ?_⟩
  · have cov : A.P.CoveringR i := by
      refine ⟨?_,?_,?_⟩ <;> intro p hp q hq r <;> obtain ⟨x,hx,rfl⟩ := pre hp <;>
        obtain ⟨y,hy,rfl⟩ := pre hq <;> rw [iv hx,iv hy]
      · exact (e.lt_iff hx hy).mp r
      · exact (e.2.2 x hx y hy).1.mpr r
      · exact (e.2.2 x hx y hy).2.mpr r
    exact (A.lab_least cov (e.mem av)).trans (iv av).le
  · refine iV.le_covering (g := fun x => A.lab (f x)) ⟨fun x hx y hy l => ?_,fun x hx y hy r => ?_,fun x hx y hy r => ?_⟩ av
    · exact Piece.lab_lt (e.mem hx) (e.mem hy) (mf x hx y hy l)
    · exact (Piece.lab_one (e.mem hx) (e.mem hy)).mp ((e.2.2 x hx y hy).1.mp r)
    · exact (Piece.lab_two (e.mem hx) (e.mem hy)).mp ((e.2.2 x hx y hy).2.mp r)

/-- **Every ordinal in the block of a mark is the value of a point of a diagram.** -/
theorem block_value {n : ℕ} (k : ℕ) {ρ : Ordinal.{0}} (h : ρ < block n) : ∃ (D : Tower n ℕ) (a : Spot n ℕ),
    a ∈ (pict D (Finset.range (k+1))).U ∧ val id D a = post n k + ρ := by
  have hk : k ∈ Finset.range (k+1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  rcases zero_or ρ with p|rfl
  · have e := add_split (one_le_of p)
    obtain ⟨A,q,hq,t⟩ := low_value (lt_of_le_of_lt (Ordinal.sub_le_self ρ 1) h)
    refine ⟨⟨A,fun _ => A⟩,.inner k q,in_inner.mpr ⟨hk,hq⟩,?_⟩
    change post n k + (1 + A.lab q) = _
    rw [t,e]
  · exact ⟨⟨bare n,fun _ => bare n⟩,.mark k,in_mark.mpr hk,(add_zero _).symm⟩

/-- **A point that is moved by some h is a value.** -/
theorem moved_value {n : ℕ} {h : ℕ → ℕ} {x : Ordinal.{0}} (m : shove n h x ≠ x) : ∃ (D : Tower n ℕ) (k : ℕ) (a : Spot n ℕ),
    a ∈ (pict D (Finset.range k)).U ∧ val id D a = x := by
  rcases spots (n := n) x with l|⟨k,ρ,l,rfl⟩|l
  · exact (m (go_low (post_mono n) (by rwa [post_zero]))).elim
  · obtain ⟨D,a,ha,e⟩ := block_value k l; exact ⟨D,_,a,ha,e⟩
  · exact (m (go_high (post_mono n) l)).elim

/-! ### Least, and the laws -/

/-- **The least extension.** A strictly increasing map that sends mark k to mark h(k) for all k is nowhere below `shove n h`. No relation
has to be kept by it. -/
theorem shove_least {n : ℕ} {h : ℕ → ℕ} {g : Ordinal.{0} → Ordinal.{0}} (m : StrictMono g) (e : ∀ k, g (post n k) = post n (h k))
    (x : Ordinal.{0}) : shove n h x ≤ g x :=
  go_least (post_mono n) (L := max (tip n) (Order.succ x)) (fun k => (post_lt n k).trans_le (le_max_left _ _))
    (fun _ _ _ _ l => m l) e ((Order.lt_succ x).trans_le (le_max_right _ _))

/-- The pair 0 ≤₂ 1. -/
def pair (n : ℕ) (p : 0 < n) : Piece n where
  P := ⟨{0,1},fun x y => x ≤ y,fun x y => x ≤ y⟩
  pat := ⟨fun _ _ _ _ h => h,fun _ _ _ _ h => h,fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ _ _ _ _ _ h k => le_trans h k,
    fun _ _ _ _ _ _ h k => le_trans h k,fun _ _ _ _ _ _ h _ _ => h,fun _ _ _ _ _ _ h _ _ _ => h⟩
  low := fun Y hY _ => by
    have := Finset.card_le_card hY
    have : ({0,1} : Finset ℚ).card ≤ 2 := Finset.card_le_two
    change Y.card ≤ ({0,1} : Finset ℚ).card at *
    omega

/-- **Both points of a pair in the relation R₂ move, by the rule.** The diagram has the pair 0 ≤₂ 1 behind each mark. If h moves k, then
both points behind mark k get new values, and the new ones are in the relation R₂. -/
theorem pair_moves {n : ℕ} (p : 0 < n) (h : ℕ ↪o ℕ) {k : ℕ} (m : h k ≠ k) :
    let D : Tower n ℕ := ⟨bare n,fun _ => pair n p⟩
    let x : Spot n ℕ := .inner k 0
    let y : Spot n ℕ := .inner k 1
    x < y ∧ D.two x y ∧ (D.map h).two (x.map h) (y.map h) ∧ R2 (val id D x) (val id D y) ∧
      R2 (val id (D.map h) (x.map h)) (val id (D.map h) (y.map h)) ∧
      val id D x < val id (D.map h) (x.map h) ∧ val id D y < val id (D.map h) (y.map h) := by
  intro D x y
  have hk : k ∈ Finset.range (k+1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have xU : x ∈ (pict D (Finset.range (k+1))).U := in_inner.mpr ⟨hk,by simp [D,pair]⟩
  have yU : y ∈ (pict D (Finset.range (k+1))).U := in_inner.mpr ⟨hk,by simp [D,pair]⟩
  have xy : x < y := by simp [x,y]
  have r : D.two x y := ⟨rfl,by change (0 : ℚ) ≤ 1; norm_num⟩
  have R := (val_rel (g := id) (S := Finset.range (k+1)) (fun _ _ _ _ l => l) xU yU xy).2.mp r
  have up {z : Spot n ℕ} {q : ℚ} (e : z = .inner k q) (zU : z ∈ (pict D (Finset.range (k+1))).U) :
      val id D z < val id (D.map h) (z.map h) := by
    rw [val_move h zU]
    refine lt_of_le_of_ne (shove_mono (n := n) h.strictMono).le_apply fun t => m ?_
    subst e
    have l := one_add_block (Piece.lab_block (in_inner.mp zU).2)
    change post n k + (1 + _) = shove n h (post n k + (1 + _)) at t
    rw [shove_at k l] at t
    have G (j : ℕ) : 1 + (D.block k).lab q < gap (post n) j := by rw [post_gap]; exact l
    exact (cell_inj (post_mono n) (G _) (G _) t).1.symm
  refine ⟨xy,r,(rel_map h D x y).2.mpr r,R,?_,up rfl xU,up rfl yU⟩
  rw [val_move h xU,val_move h yU]
  exact (shove_rel h.strictMono _ _).2.mpr R

/-! ### The laws -/

variable (H : Leveled)

/-- Only the marks become marks. -/
theorem towered_reached (n : ℕ) (x : PointedPattern) : (towered n H).Reached x ↔ (towered n H).Marked x := by
  obtain ⟨T,-,C⟩ := towered_new n H
  constructor
  · rintro ⟨w,m,e⟩
    have key : ∀ (w : List ℕ), (towered n H).Marked ((towered n H).skips w x) → (towered n H).Marked x := by
      intro w
      induction w with
      | nil => exact id
      | cons i w ih => exact fun h => ih (C _ (Or.inr ⟨i,rfl⟩) _ h)
    exact key w ⟨m,e⟩
  · rintro ⟨m,e⟩; exact ⟨[],m,e⟩

/-- **Which laws hold for the towered action**: all of `Laws` except "every name becomes a mark" (`Frame` is this list, with "arrows of words respect
the order" added); this one fails, since only the marks become marks and there is a name just behind the first mark. The arrows are least for their
values on the marks, and they keep both relations. -/
theorem tower_laws (n : ℕ) : Frame H (towered n H) ∧ Least (towered n H) ∧ (∀ x, (towered n H).Reached x ↔ (towered n H).Marked x) ∧
    (∃ x, ¬ (towered n H).Reached x ∧ ∃ i, ((towered n H).skip i x).iota ≠ x.iota) ∧ ¬ Laws H (towered n H) := by
  obtain ⟨T,l,-⟩ := towered_new n H
  have one : (1 : Ordinal.{0}) < block n := by simpa using one_add_block (block_pos n)
  obtain ⟨x,hx⟩ := named (((in_block 0 one).trans (post_lt n 1)).trans (tip_core n))
  have no : ¬ (towered n H).Reached x := by
    rw [towered_reached]
    rintro ⟨m,e⟩
    have e : x.iota = ((towered n H).mark m).iota := e
    rw [hx,towered_mark,← add_zero (post n m)] at e
    exact one_ne_zero (cell_inj (post_mono n) (by rwa [post_gap]) (by rw [post_gap]; exact block_pos n) e).2
  refine ⟨T,l,towered_reached H n,⟨x,no,0,?_⟩,fun L => no (L.reached x)⟩
  rw [towered_moves n H one hx,hx]
  exact ((in_block 0 one).trans_le ((post_mono n).monotone (slot_zero (H := H) 0) |>.trans le_self_add)).ne'

end Twr

end LogicUnity.CrossRepo.MainTrack
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.tower_rule
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.moved_value
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.shove_least
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.pair_moves
#print axioms LogicUnity.CrossRepo.MainTrack.Twr.tower_laws
