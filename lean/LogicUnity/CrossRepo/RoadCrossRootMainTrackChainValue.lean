import LogicUnity.CrossRepo.RoadCrossRootMainTrackChainDiagram

/-!
# The values of diagrams, and the action on them

* `least_of_marks`: a covering of the pattern of a diagram over ℕ that sends no mark n below mark n is nowhere below
  `lab`. So with the marks as constants the value of every point is the one of `lab`.
* `full_least`: **if the marks 0, …, k−1 are all present, `lab` is the least copy**; no constants are needed.
* `lab_move`: for an order-keeping h the value of a moved point in the new diagram is `slide h` of its old value.
* `rule_action`: the three together. The rule, applied to finite patterns, gives patterns whose least copies are moved by
  `slide h`.
* `low_named`, `block_named`: every ordinal below `first`, and every ordinal in the block of a mark, is a value.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open Alexander313.Carlson Ordinal

namespace Chain

theorem one_le_of {a : Ordinal.{0}} (h : 0 < a) : 1 ≤ a := by
  simpa using Order.add_one_le_of_lt h

/-- The least copy with positive points. -/
theorem Small.least_pos (A : Small) {g : ℚ → Ordinal.{0}} (h : A.P.CoveringR g) (pos : ∀ q ∈ A.P.U, 0 < g q)
    {q : ℚ} (m : q ∈ A.P.U) : 1 + A.lab q ≤ g q := by
  have sp {q} (m : q ∈ A.P.U) : 1 + (g q - 1) = g q := add_split (one_le_of (pos q m))
  have cov : A.P.CoveringR fun q => g q - 1 := by
    refine ⟨fun x hx y hy l => ?_,fun x hx y hy r => ?_,fun x hx y hy r => ?_⟩
    · have := h.1 x hx y hy l
      rw [← sp hx,← sp hy] at this
      exact (add_lt_add_iff_left _).mp this
    · have := h.2.1 x hx y hy r
      rw [← sp hx,← sp hy] at this
      exact (one_add_one _ _).mp this
    · rw [A.disc x hx y hy r]; exact R2_refl _
  rw [← sp m]
  exact (add_le_add_iff_left _).mpr (A.lab_least cov m)

section
variable {D : Diag ℕ} {S : Finset ℕ} {c : Pt ℕ → Ordinal.{0}}

theorem cover_top (h : (full D S).CoveringR c) : top ≤ c .top :=
  top_le (h.1 _ mem_base _ mem_top (by simp)) (h.2.2 _ mem_base _ mem_top (Or.inr ⟨rfl,rfl⟩))

theorem cover_base (h : (full D S).CoveringR c) : base ≤ c .base :=
  base_le (h.1 _ mem_base _ mem_top (by simp)) (h.2.2 _ mem_base _ mem_top (Or.inr ⟨rfl,rfl⟩))

/-- A covering sends each mark to a mark, or above all marks. -/
theorem cover_mark (h : (full D S).CoveringR c) {n : ℕ} (hn : n ∈ S) :
    (∃ m, c (.mark n) = mark m) ∨ ∀ m, mark m ≤ c (.mark n) := by
  have r : R1 (c (.mark n)) (c .top) := h.2.1 _ (mem_mark.mpr hn) _ mem_top trivial
  have t := cover_top h
  rcases places (c (.mark n)) with l|⟨m,ρ,l,e⟩|l
  · exact (low_free l ((first_base.trans base_top).le.trans t) r).elim
  · rcases zero_or ρ with p|rfl
    · rw [e] at r
      exact (inner_free m p l ((mark_top_lt _).le.trans t) r).elim
    · exact Or.inl ⟨m,by rw [e,add_zero]⟩
  · exact Or.inr l

/-- **With the marks as constants `lab` is least.** -/
theorem least_of_marks (h : (full D S).CoveringR c) (hm : ∀ n ∈ S, mark n ≤ c (.mark n)) {a : Pt ℕ}
    (ha : a ∈ (full D S).U) : lab id D a ≤ c a := by
  cases a with
  | low q =>
    have m := mem_low.mp ha
    refine Small.lab_least (g := fun q => c (.low q)) D.low ⟨fun x hx y hy l => ?_,fun x hx y hy r => ?_,fun x hx y hy r => ?_⟩ m
    · exact h.1 _ (mem_low.mpr hx) _ (mem_low.mpr hy) (by simpa using l)
    · exact h.2.1 _ (mem_low.mpr hx) _ (mem_low.mpr hy) r
    · rw [D.low.disc x hx y hy r]; exact R2_refl _
  | mark n => exact hm n (mem_mark.mp ha)
  | base => exact cover_base h
  | top => exact cover_top h
  | inner n q =>
    obtain ⟨hn,hq⟩ := mem_inner.mp ha
    have inU {p} (hp : p ∈ (D.block n).P.U) : (.inner n p : Pt ℕ) ∈ (full D S).U := mem_inner.mpr ⟨hn,hp⟩
    have up {p} (hp : p ∈ (D.block n).P.U) : c (.mark n) < c (.inner n p) :=
      h.1 _ (mem_mark.mpr hn) _ (inU hp) (by simp)
    have lt : lab id D (.inner n q) < mark (n+1) := inner_lt (Small.lab_first hq)
    rcases lt_or_ge (c (.inner n q)) (mark (n+1)) with k|k
    swap
    · exact lt.le.trans k
    have at' {p} (hp : p ∈ (D.block n).P.U) : mark n < c (.inner n p) := (hm n hn).trans_lt (up hp)
    let d : ℚ → Ordinal.{0} := fun p => c (.inner n p) - mark n
    have sp {p} (hp : p ∈ (D.block n).P.U) : mark n + d p = c (.inner n p) := add_split (at' hp).le
    have dpos {p} (hp : p ∈ (D.block n).P.U) : 0 < d p := by
      have := at' hp
      rw [← sp hp] at this
      exact (lt_add_iff_pos_right _).mp this
    have dlt {p} (hp : p ∈ (D.block n).P.U) (l : c (.inner n p) < mark (n+1)) : d p < first := by
      rw [← sp hp,mark_succ] at l
      exact (add_lt_add_iff_left _).mp l
    have dm {p p'} (hp : p ∈ (D.block n).P.U) (hp' : p' ∈ (D.block n).P.U) (l : p < p') :
        c (.inner n p) < c (.inner n p') := h.1 _ (inU hp) _ (inU hp') (by simpa using l)
    obtain ⟨g,mg⟩ := numbering (D.block n).P.U
    classical
    let f : ℚ → Ordinal.{0} := fun p => if c (.inner n p) < mark (n+1) then d p else mark (g p)
    have f₁ {p} (l : c (.inner n p) < mark (n+1)) : f p = d p := if_pos l
    have f₂ {p} (l : ¬ c (.inner n p) < mark (n+1)) : f p = mark (g p) := if_neg l
    have cov : (D.block n).P.CoveringR f := by
      refine ⟨fun x hx y hy l => ?_,fun x hx y hy r => ?_,fun x hx y hy r => ?_⟩
      · have m := dm hx hy l
        by_cases ky : c (.inner n y) < mark (n+1)
        · rw [f₁ ky,f₁ (m.trans ky)]
          rw [← sp hx,← sp hy] at m
          exact (add_lt_add_iff_left _).mp m
        · by_cases kx : c (.inner n x) < mark (n+1)
          · rw [f₁ kx,f₂ ky]; exact (dlt hx kx).trans_le (first_mark _)
          · rw [f₂ kx,f₂ ky]; exact mark_mono (mg hx hy l)
      · have xy := (D.block n).pat.le₁ x hx y hy r
        rcases xy.lt_or_eq with l|rfl
        swap
        · exact R1_refl _
        have m := dm hx hy l
        have r' : R1 (c (.inner n x)) (c (.inner n y)) := h.2.1 _ (inU hx) _ (inU hy) ⟨rfl,r⟩
        by_cases ky : c (.inner n y) < mark (n+1)
        · rw [f₁ ky,f₁ (m.trans ky)]
          rw [← sp hx,← sp hy] at m r'
          exact (inner_iff n (dpos hx) ((add_lt_add_iff_left _).mp m).le (dlt hy ky)).mp r'
        · by_cases kx : c (.inner n x) < mark (n+1)
          · rw [← sp hx] at r'
            exact (inner_free n (dpos hx) (dlt hx kx) (not_lt.mp ky) r').elim
          · rw [f₂ kx,f₂ ky]; exact marks_chain (mg hx hy l).le
      · rw [(D.block n).disc x hx y hy r]; exact R2_refl _
    have pos : ∀ p ∈ (D.block n).P.U, 0 < f p := by
      intro p hp
      by_cases l : c (.inner n p) < mark (n+1)
      · rw [f₁ l]; exact dpos hp
      · rw [f₂ l]; exact mark_pos _
    have e := (D.block n).least_pos cov pos hq
    rw [f₁ k] at e
    rw [← sp hq]
    exact (add_le_add_iff_left _).mpr e

end

/-- **The least copy of a diagram with the marks 0, …, k−1** is `lab`: the marks take care of themselves. -/
theorem full_least {D : Diag ℕ} {k : ℕ} {c : Pt ℕ → Ordinal.{0}} (h : (full D (Finset.range k)).CoveringR c)
    {a : Pt ℕ} (ha : a ∈ (full D (Finset.range k)).U) : lab id D a ≤ c a := by
  refine least_of_marks h (fun n => ?_) ha
  induction n with
  | zero =>
    intro hn
    rcases cover_mark h hn with ⟨m,e⟩|l
    · rw [e]; exact mark_mono.monotone (Nat.zero_le m)
    · exact l 0
  | succ n ih =>
    intro hn
    have hn' : n ∈ Finset.range k := Finset.mem_range.mpr (by have := Finset.mem_range.mp hn; omega)
    have l := (ih hn').trans_lt (h.1 _ (mem_mark.mpr hn') _ (mem_mark.mpr hn) (by simp))
    rcases cover_mark h hn with ⟨m,e⟩|l'
    · rw [e] at l ⊢; exact mark_mono.monotone (mark_mono.lt_iff_lt.mp l)
    · exact l' _

/-- **The value of a moved point** is the moved value. -/
theorem lab_move (h : ℕ ↪o ℕ) {D : Diag ℕ} {S : Finset ℕ} {a : Pt ℕ} (ha : a ∈ (full D S).U) :
    lab id (D.map h) (a.map h) = slide h (lab id D a) := by
  cases a with
  | low q => exact (slide_low (Small.lab_first (mem_low.mp ha))).symm
  | mark n => exact (slide_mark n).symm
  | inner n q =>
    change mark (h n) + (1 + ((D.map h).block (h n)).lab q) = slide h (mark n + _)
    rw [Diag.map_block,slide_at n (one_add_first (Small.lab_first (mem_inner.mp ha).2))]
  | base => exact (slide_high fun n => (mark_base n).le).symm
  | top => exact (slide_high fun n => (mark_top_lt n).le).symm

/-- **The rule acts on finite patterns and on their least copies.** Let h send the numbers below k below l. The rule
turns the pattern of D on the marks 0, …, k−1 into a pattern on the marks 0, …, l−1; the new pattern has `lab` as least copy;
and the values of the old points move by `slide h`. That the old pattern has `lab` as least copy is `full_least`; that the
old points keep their relations is `rule_map`. -/
theorem rule_action (h : ℕ ↪o ℕ) (D : Diag ℕ) {k l : ℕ} (hk : ∀ n < k, h n < l) :
    (full (D.map h) (Finset.range l)).IsPattern ∧
    Str.IsIso (full (D.map h) (Finset.range l))
      (Str.ofOrdinals ((full (D.map h) (Finset.range l)).U.image (lab id (D.map h)))) (lab id (D.map h)) ∧
    (∀ c, (full (D.map h) (Finset.range l)).CoveringR c → ∀ a ∈ (full (D.map h) (Finset.range l)).U,
      lab id (D.map h) a ≤ c a) ∧
    ∀ a ∈ (full D (Finset.range k)).U, a.map h ∈ (full (D.map h) (Finset.range l)).U ∧
      lab id (D.map h) (a.map h) = slide h (lab id D a) :=
  ⟨(full_isPattern _ _).1,full_iso (fun _ _ _ _ l => l),fun _ c _ m => full_least c m,fun _ m =>
    ⟨mem_map h D (fun n hn => Finset.mem_range.mpr (hk n (Finset.mem_range.mp hn))) m,lab_move h m⟩⟩

/-- Every ordinal below `first` is a value of a small pattern. -/
theorem low_named {a : Ordinal.{0}} (h : a < first) : ∃ A : Small, ∃ q ∈ A.P.U, A.lab q = a := by
  classical
  obtain ⟨U,ha,iU⟩ := (isominimal_core_iff_lt a).mpr (h.trans ((first_base.trans base_top).trans top_core))
  let V := U.filter (· < first)
  have sub : V ⊆ U := Finset.filter_subset _ _
  have low : ∀ x ∈ U, ∀ y ∈ V, x ≤ y → x ∈ V := fun x hx y hy l =>
    Finset.mem_filter.mpr ⟨hx,l.trans_lt (Finset.mem_filter.mp hy).2⟩
  have iV : IsominimalOrdinalSet V := iU.of_initial_correct sub low ((Str.kCorrect_one_iff_no_crossing sub low).mpr
    fun x hx y hy r => by
      refine Finset.mem_filter.mpr ⟨hy,?_⟩
      by_contra t
      exact low_free (Finset.mem_filter.mp hx).2 (not_lt.mp t) r)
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
  let A : Small := ⟨(Str.ofOrdinals V).map f,e.isPattern (Str.ofOrdinals_isPattern V),by
    intro p hp q hq r
    obtain ⟨x,hx,rfl⟩ := e.preimage hp
    obtain ⟨y,hy,rfl⟩ := e.preimage hq
    have r' : R2 x y := (e.2.2 x hx y hy).2.mpr r
    rcases (R2_le r').lt_or_eq with l|rfl
    · exact (noTwo_first x y l (Finset.mem_filter.mp hy).2 r').elim
    · rfl⟩
  have av : a ∈ V := Finset.mem_filter.mpr ⟨ha,h⟩
  refine ⟨A,f a,e.mem av,le_antisymm ?_ ?_⟩
  · let i : ℚ → Ordinal.{0} := Function.invFunOn f V
    have iv {x} (hx : x ∈ V) : i (f x) = x := inj (Function.invFunOn_mem ⟨x,hx,rfl⟩) hx (Function.invFunOn_eq ⟨x,hx,rfl⟩)
    have cov : A.P.CoveringR i := by
      refine ⟨?_,?_,?_⟩ <;> intro p hp q hq r <;> obtain ⟨x,hx,rfl⟩ := e.preimage hp <;>
        obtain ⟨y,hy,rfl⟩ := e.preimage hq <;> rw [iv hx,iv hy]
      · exact (e.lt_iff hx hy).mp r
      · exact (e.2.2 x hx y hy).1.mpr r
      · exact (e.2.2 x hx y hy).2.mpr r
    exact (A.lab_least cov (e.mem av)).trans (iv av).le
  · refine iV.le_covering (g := fun x => A.lab (f x)) ⟨fun x hx y hy l => ?_,fun x hx y hy r => ?_,fun x hx y hy r => ?_⟩ av
    · exact Small.lab_lt (e.mem hx) (e.mem hy) (mf x hx y hy l)
    · exact (Small.lab_one (e.mem hx) (e.mem hy)).mp ((e.2.2 x hx y hy).1.mp r)
    · have q := A.disc _ (e.mem hx) _ (e.mem hy) ((e.2.2 x hx y hy).2.mp r)
      change R2 (A.lab (f x)) (A.lab (f y))
      rw [q]; exact R2_refl _

/-- A diagram whose blocks all are A. -/
def constant {X : Type} (A : Small) : Diag X := ⟨A,fun _ => A⟩

/-- **Every ordinal in the block of a mark is the value of a point of a diagram.** -/
theorem block_named (n : ℕ) {ρ : Ordinal.{0}} (h : ρ < first) : ∃ (D : Diag ℕ) (a : Pt ℕ),
    a ∈ (full D (Finset.range (n+1))).U ∧ lab id D a = mark n + ρ := by
  have hn : n ∈ Finset.range (n+1) := Finset.mem_range.mpr (Nat.lt_succ_self n)
  rcases zero_or ρ with p|rfl
  · have e := add_split (one_le_of p)
    obtain ⟨A,q,hq,k⟩ := low_named (lt_of_le_of_lt (Ordinal.sub_le_self ρ 1) h)
    refine ⟨constant A,.inner n q,mem_inner.mpr ⟨hn,hq⟩,?_⟩
    change mark n + (1 + A.lab q) = _
    rw [k,e]
  · exact ⟨constant none,.mark n,mem_mark.mpr hn,(add_zero _).symm⟩

end Chain

end LogicUnity.CrossRepo.MainTrack
