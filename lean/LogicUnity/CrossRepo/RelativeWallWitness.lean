import LogicUnity.CrossRepo.DotRelativeWitnessedRecurrence

/-! Every bounded wall of a relative minimum is witnessed; the relative recurrence at all indices.

`rel1 ρ`, `rel2 ρ` are Carlson's relative rows.  A wall `w` is *witnessed* (`RelWitnessed ρ w`)
when a finite closed set with greatest element `w` has no covering that moves `w` down.  The
relative κ/wall recurrence (A-R1575) needs a witness for every earlier wall, and at the indices
`i = ρ·ω^i` (the epsilon numbers above `ρ`) the recurrence gives no formula for the wall, so no
witness could be computed there.  This module shows that no computation is needed.

* `relWitnessed_wall`: if `K` is a relative minimum divisible by `ρ`, `W` is its greatest reach,
  and below `K` there are divisible relative minima `d` above any given point with `d + t < K`,
  then `W` is witnessed.  The witness is the upper part of any finite set that refutes
  `K ≤₁ W + 1`: a covering moving `W` down would land below `W`, be pulled below `K` by
  `K ≤₁ W`, and be translated above the lower part, contradicting the choice of the set.
* `reach_add`: if below `K` there are divisible relative minima `d` with `d ≤₁ d + t` for every
  `t < K`, then `K ≤₁ s` implies `K ≤₁ K + s`.  So the wall `W` of `K` satisfies `W = K + W`.
* `recData_exception`: at an index `i = ρ·ω^i`, given the recurrence data at all smaller indices
  and a bounded reach, the recurrence data hold at `i`.
* `recData_of_bounded`: **the relative κ/wall recurrence with witnessed walls holds at every
  index `ξ` such that every exceptional index `i ≤ ξ` has bounded reach.**  No hypothesis on the
  position of `ξ` relative to the epsilon numbers above `ρ` remains. -/

namespace LogicUnity.CrossRepo.RelativeWallWitness

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O Cover Pull rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le rel2_le_rel1
  rel1_refl rel1_between)
open RnKappaIndex (Min1 Wall IsLh BoundedReach)
open RnCarlson2016Part1Sec2 (AddIndec fOp fOp_zero fOp_eq_iff_rem
  IsRhoClosed IsRhoEmb IsRhoCovering lemma_2_2_3_f0 lemma_2_9_1 lemma_2_9_3)
open LogicUnity.CrossRepo.DotWilkenHeight (rel2_refl relative_fOp_shift_grid
  relative_grid_tail_closed_iff)
open LogicUnity.CrossRepo.RelativeMinShift (rel2_eq_of_min1 no_rel1_across_min1
  no_rel2_across_min1 min1_shift rel1_zero_eq)
open RelativeKappaWallRecurrence
open DotRelativeWitnessedRecurrence (RecData WitnessedExceptions master_with_witnessed_exceptions)

/-! ### Cells, translation and padding -/

/-- The base of the cell of a point above a multiple of `ρ` is above that multiple. -/
theorem cellBase_ge {ρ K y : O} (p : 0 < ρ) (D : ρ ∣ K) (h : K ≤ y) : K ≤ ρ * (y / ρ) := by
  obtain ⟨k, rfl⟩ := D
  exact (Ordinal.isNormal_mul_right p).strictMono.monotone ((Ordinal.mul_le_iff_le_div p.ne').1 h)

/-- The cell operations do not connect a point below a multiple `K` of `ρ` with a point at or
above `K`. -/
theorem fOp_ne_across {ρ K a b ξ : O} (p : 0 < ρ) (D : ρ ∣ K) (hξ : ξ < ρ) (ha : a < K)
    (hb : K ≤ b) : fOp ρ ξ a ≠ b ∧ fOp ρ ξ b ≠ a := by
  constructor
  · intro e
    rcases (fOp_eq_iff_rem p hξ).1 e with ⟨-, h⟩ | ⟨-, h⟩
    · exact (ha.trans_le (cellBase_ge p D hb)).ne h
    · exact (ha.trans_le hb).not_ge (h.le.trans (Ordinal.mul_div_le a ρ))
  · intro e
    rcases (fOp_eq_iff_rem p hξ).1 e with ⟨-, h⟩ | ⟨-, h⟩
    · exact (ha.trans_le hb).not_ge (h.le.trans (Ordinal.mul_div_le a ρ))
    · exact (ha.trans_le (cellBase_ge p D hb)).ne h

/-- Translation by a divisible relative minimum preserves both rows. -/
theorem shift_rel {ρ d : O} (p : 0 < ρ) (D : ρ ∣ d) (M : Min1 (rel1 ρ) d) (a b : O) :
    (rel1 ρ a b → rel1 ρ (d + a) (d + b)) ∧ (rel2 ρ a b → rel2 ρ (d + a) (d + b)) := by
  rcases eq_zero_or_pos a with rfl | apos
  · constructor
    · intro r
      rw [rel1_zero_eq p r]
      exact rel1_refl ρ _
    · intro r
      rw [rel1_zero_eq p (rel2_le_rel1 r)]
      exact rel2_refl ρ _
  · exact ⟨(min1_shift p D M b a apos).1.2, (min1_shift p D M b a apos).2.2⟩

/-- Translation by a divisible relative minimum is a covering of every closed set. -/
theorem shift_cover {ρ d : O} (p : 0 < ρ) (D : ρ ∣ d) (M : Min1 (rel1 ρ) d) {Z : Set O}
    (cl : IsRhoClosed ρ Z) : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) Z (fun z => d + z) := by
  refine ⟨cl, ⟨fun x _ y _ xy => (add_lt_add_iff_left d).2 xy, ?_⟩,
    fun x _ y _ => shift_rel p D M x y⟩
  intro x _ y _ i _
  rw [relative_fOp_shift_grid p D]
  exact ⟨fun e => by rw [e], fun e => add_left_cancel e⟩

/-- The identity below `K`, and `f` from `K` on. -/
noncomputable def pad (K : O) (f : O → O) (z : O) : O := if z < K then z else f z

theorem pad_lt {K z : O} {f : O → O} (h : z < K) : pad K f z = z := if_pos h

theorem pad_ge {K z : O} {f : O → O} (h : K ≤ z) : pad K f z = f z := if_neg (not_lt.2 h)

/-- **Padding.**  Let `K` be a divisible relative minimum, `X` below `K` and `Y` at or above `K`
with closed union.  A covering of `Y` with values at or above a multiple `d` of `ρ` that lies
above `X`, extended by the identity on `X`, is a covering of `X ∪ Y` fixing `X`. -/
theorem pad_cover {ρ K d : O} (p : 0 < ρ) (D : ρ ∣ K) (M : Min1 (rel1 ρ) K) (Dd : ρ ∣ d)
    {X Y : Finset O} (hX : ∀ x ∈ X, x < K) (hY : ∀ y ∈ Y, K ≤ y)
    (cl : IsRhoClosed ρ (↑(X ∪ Y) : Set O)) (xd : ∀ x ∈ X, x < d)
    {f : O → O} (F : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y : Set O) f)
    (lo : ∀ y ∈ Y, d ≤ f y) :
    Cover ρ (rel1 ρ) (rel2 ρ) X Y (pad K f) := by
  have eX (x : O) (hx : x ∈ X) : pad K f x = x := pad_lt (hX x hx)
  have eY (y : O) (hy : y ∈ Y) : pad K f y = f y := pad_ge (hY y hy)
  refine ⟨⟨cl, ⟨?_, ?_⟩, ?_⟩, fun x hx => eX x hx⟩
  · intro a ha b hb ab
    rcases Finset.mem_union.1 (Finset.mem_coe.1 ha) with ha | ha <;>
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hb) with hb | hb
    · rw [eX a ha, eX b hb]
      exact ab
    · rw [eX a ha, eY b hb]
      exact (xd a ha).trans_le (lo b hb)
    · exact absurd ab (not_lt.2 ((hX b hb).le.trans (hY a ha)))
    · rw [eY a ha, eY b hb]
      exact F.2.1.1 (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) ab
  · intro α hα β hβ ξ hξ
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hα) with hα | hα <;>
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hβ) with hβ | hβ
    · rw [eX α hα, eX β hβ]
    · rw [eX α hα, eY β hβ]
      exact ⟨fun e => absurd e (fOp_ne_across p D hξ (hX α hα) (hY β hβ)).1,
        fun e => absurd e (fOp_ne_across p Dd hξ (xd α hα) (lo β hβ)).1⟩
    · rw [eY α hα, eX β hβ]
      exact ⟨fun e => absurd e (fOp_ne_across p D hξ (hX β hβ) (hY α hα)).2,
        fun e => absurd e (fOp_ne_across p Dd hξ (xd β hβ) (lo α hα)).2⟩
    · rw [eY α hα, eY β hβ]
      exact F.2.1.2 α (Finset.mem_coe.2 hα) β (Finset.mem_coe.2 hβ) ξ hξ
  · intro α hα β hβ
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hα) with hα | hα <;>
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hβ) with hβ | hβ
    · rw [eX α hα, eX β hβ]
      exact ⟨id, id⟩
    · exact ⟨fun r => absurd r (no_rel1_across_min1 M (hX α hα) (hY β hβ)),
        fun r => absurd r (no_rel2_across_min1 M (hX α hα) (hY β hβ))⟩
    · exact ⟨fun r => absurd (rel1_le r) (not_le.2 ((hX β hβ).trans_le (hY α hα))),
        fun r => absurd (rel2_le r) (not_le.2 ((hX β hβ).trans_le (hY α hα)))⟩
    · rw [eY α hα, eY β hβ]
      exact F.2.2 α (Finset.mem_coe.2 hα) β (Finset.mem_coe.2 hβ)

/-- The part at or above a multiple `K` of `ρ` of a closed set is closed. -/
theorem closed_upper {ρ K : O} (p : 0 < ρ) (D : ρ ∣ K) {X Y : Finset O}
    (hX : ∀ x ∈ X, x < K) (hY : ∀ y ∈ Y, K ≤ y)
    (cl : IsRhoClosed ρ (↑(X ∪ Y) : Set O)) : IsRhoClosed ρ (↑Y : Set O) := by
  refine (lemma_2_2_3_f0 p).2 fun y hy => ?_
  have hy' : y ∈ Y := Finset.mem_coe.1 hy
  have m := (lemma_2_2_3_f0 p).1 cl y (Finset.mem_coe.2 (Finset.mem_union_right X hy'))
  rcases Finset.mem_union.1 (Finset.mem_coe.1 m) with mx | my
  · exact absurd (hX _ mx) (not_lt.2 (by rw [fOp_zero]; exact cellBase_ge p D (hY y hy')))
  · exact Finset.mem_coe.2 my

/-! ### The wall of a relative minimum is witnessed -/

/-- **Every bounded wall is witnessed.**  `K` is a relative minimum divisible by `ρ` with greatest
reach `W`, and divisible relative minima `d` with `d + t < K` exist above every point below `K`,
for every `t < K`.  Then a finite closed set with greatest element `W` has no covering moving `W`
down. -/
theorem relWitnessed_wall {ρ K W : O} (p : 0 < ρ) (D : ρ ∣ K) (M : Min1 (rel1 ρ) K) (K0 : 0 < K)
    (reach : rel1 ρ K W) (stop : ¬ rel1 ρ K (W + 1))
    (cof : ∀ x < K, ∀ t < K, ∃ d, ρ ∣ d ∧ Min1 (rel1 ρ) d ∧ x < d ∧ d + t < K) :
    RelWitnessed ρ W := by
  have KW := rel1_le reach
  obtain ⟨X, Y, hX, hY, cl, bad⟩ : ∃ X Y : Finset O, (∀ x ∈ X, x < K) ∧
      (∀ y ∈ Y, K ≤ y ∧ y < W + 1) ∧ IsRhoClosed ρ (↑(X ∪ Y) : Set O) ∧
      ¬ ∃ h : O → O, Cover ρ (rel1 ρ) (rel2 ρ) X Y h ∧ (∀ x ∈ X, ∀ y ∈ Y, x < h y) ∧
        (∀ y ∈ Y, h y < K) ∧ (∀ y ∈ Y, True) := by
    by_contra no
    refine stop (rel1_spec.2 ⟨KW.trans le_self_add, fun X Y hx hy cl => ?_⟩)
    by_contra nh
    exact no ⟨X, Y, hx, hy, cl, nh⟩
  have leW : ∀ y ∈ Y, y ≤ W := fun y hy => Order.lt_add_one_iff.1 (hY y hy).2
  have clY : IsRhoClosed ρ (↑Y : Set O) := closed_upper p D hX (fun y hy => (hY y hy).1) cl
  have WY : W ∈ Y := by
    by_contra nW
    obtain ⟨h, c, a, b, -⟩ := (rel1_spec.1 reach).2 X Y hX
      (fun y hy => ⟨(hY y hy).1, lt_of_le_of_ne (leW y hy) (fun e => nW (e ▸ hy))⟩) cl
    exact bad ⟨h, c, a, b, fun _ _ => trivial⟩
  refine ⟨Y, clY, WY, leW, fun g G => ?_⟩
  by_contra lt
  have lt : g W < W := not_le.1 lt
  have mono : ∀ y ∈ Y, g y ≤ g W := fun y hy =>
    G.2.1.1.monotoneOn (Finset.mem_coe.2 hy) (Finset.mem_coe.2 WY) (leW y hy)
  let Z := Y.image g
  let A := Z.filter (· < K)
  let B := Z.filter (K ≤ ·)
  have AB : (↑(A ∪ B) : Set O) = g '' (↑Y : Set O) := by
    ext z
    simp only [A, B, Z, Finset.coe_union, Finset.coe_filter, Finset.mem_image, Set.mem_union,
      Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      rcases lt_or_ge z K with zl | zg
      · exact Or.inl ⟨h, zl⟩
      · exact Or.inr ⟨h, zg⟩
  have clAB : IsRhoClosed ρ (↑(A ∪ B) : Set O) := by
    rw [AB]
    exact lemma_2_9_3 p G
  obtain ⟨h, ⟨Hc, fixA⟩, -, hB, -⟩ := (rel1_spec.1 reach).2 A B
    (fun z hz => (Finset.mem_filter.1 hz).2)
    (fun z hz => by
      obtain ⟨zm, zK⟩ := Finset.mem_filter.1 hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 zm
      exact ⟨zK, (mono y hy).trans_lt lt⟩) clAB
  have C : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y : Set O) (h ∘ g) := lemma_2_9_1 G AB.ge Hc
  have cK : ∀ y ∈ Y, h (g y) < K := by
    intro y hy
    have zm : g y ∈ Z := Finset.mem_image_of_mem g hy
    rcases lt_or_ge (g y) K with l | ge
    · rw [fixA (g y) (Finset.mem_filter.2 ⟨zm, l⟩)]
      exact l
    · exact hB (g y) (Finset.mem_filter.2 ⟨zm, ge⟩)
  have cmono : ∀ y ∈ Y, h (g y) ≤ h (g W) := fun y hy =>
    C.2.1.1.monotoneOn (Finset.mem_coe.2 hy) (Finset.mem_coe.2 WY) (leW y hy)
  have x0 : X.sup id < K :=
    (Finset.sup_lt_iff (by rw [Ordinal.bot_eq_zero]; exact K0)).2 fun x hx => hX x hx
  obtain ⟨d, Dd, Md, xd, dt⟩ := cof _ x0 _ (cK W WY)
  have xd' : ∀ x ∈ X, x < d := fun x hx => (Finset.le_sup (f := id) hx).trans_lt xd
  have F : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y : Set O) ((fun z => d + z) ∘ (h ∘ g)) :=
    lemma_2_9_1 C (le_refl _) (shift_cover p Dd Md (lemma_2_9_3 p C))
  refine bad ⟨pad K ((fun z => d + z) ∘ (h ∘ g)),
    pad_cover p D M Dd hX (fun y hy => (hY y hy).1) cl xd' F (fun y _ => le_self_add),
    ?_, ?_, fun _ _ => trivial⟩
  · intro x hx y hy
    rw [pad_ge (hY y hy).1]
    exact (xd' x hx).trans_le le_self_add
  · intro y hy
    rw [pad_ge (hY y hy).1]
    exact ((add_le_add_iff_left d).2 (cmono y hy)).trans_lt dt

/-! ### The reach of a relative minimum is closed under adding the minimum on the left -/

/-- **`K ≤₁ s` implies `K ≤₁ K + s`**, when below `K` there are divisible relative minima `d`,
above any given point, with `d ≤₁ d + t` and `d + t < K`, for every `t < K`. -/
theorem reach_add {ρ K s : O} (p : 0 < ρ) (D : ρ ∣ K) (M : Min1 (rel1 ρ) K) (K0 : 0 < K)
    (roots : ∀ x < K, ∀ t < K, ∃ d, ρ ∣ d ∧ Min1 (rel1 ρ) d ∧ x < d ∧ rel1 ρ d (d + t) ∧ d + t < K)
    (r : rel1 ρ K s) : rel1 ρ K (K + s) := by
  refine rel1_spec.2 ⟨le_self_add, fun X Y hX hY cl => ?_⟩
  have clY : IsRhoClosed ρ (↑Y : Set O) := closed_upper p D hX (fun y hy => (hY y hy).1) cl
  have back (y : O) (hy : y ∈ Y) : K + (y - K) = y := Ordinal.add_sub_cancel_of_le (hY y hy).1
  let Y₀ := Y.image (fun y => y - K)
  have mem0 (y : O) (hy : y ∈ Y) : y - K ∈ Y₀ := Finset.mem_image_of_mem _ hy
  have Y0lt : ∀ a ∈ Y₀, a < s := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 ha
    exact (add_lt_add_iff_left K).1 (by rw [back y hy]; exact (hY y hy).2)
  have img : (fun x => K + x) '' (↑Y₀ : Set O) = ↑Y := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
      show K + (y - K) ∈ (↑Y : Set O)
      rw [back y hy]
      exact Finset.mem_coe.2 hy
    · intro hz
      exact ⟨z - K, Finset.mem_coe.2 (mem0 z (Finset.mem_coe.1 hz)), back z (Finset.mem_coe.1 hz)⟩
  have cl0 : IsRhoClosed ρ (↑Y₀ : Set O) :=
    (relative_grid_tail_closed_iff p D _).1 (by rw [img]; exact clY)
  let A := Y₀.filter (· < K)
  let B := Y₀.filter (K ≤ ·)
  have AB : (↑(A ∪ B) : Set O) = ↑Y₀ := by
    ext z
    simp only [A, B, Finset.coe_union, Finset.coe_filter, Set.mem_union, Set.mem_setOf_eq,
      Finset.mem_coe]
    constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
    · intro h
      rcases lt_or_ge z K with zl | zg
      · exact Or.inl ⟨h, zl⟩
      · exact Or.inr ⟨h, zg⟩
  obtain ⟨h, ⟨Hc, fixA⟩, -, hB, -⟩ := (rel1_spec.1 r).2 A B
    (fun z hz => (Finset.mem_filter.1 hz).2)
    (fun z hz => ⟨(Finset.mem_filter.1 hz).2, Y0lt z (Finset.mem_filter.1 hz).1⟩)
    (by rw [AB]; exact cl0)
  have H0 : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y₀ : Set O) h := by
    rw [← AB]
    exact Hc
  have hK : ∀ a ∈ Y₀, h a < K := by
    intro a ha
    rcases lt_or_ge a K with l | ge
    · rw [fixA a (Finset.mem_filter.2 ⟨ha, l⟩)]
      exact l
    · exact hB a (Finset.mem_filter.2 ⟨ha, ge⟩)
  have tK : (Y₀.image h).sup id < K :=
    (Finset.sup_lt_iff (by rw [Ordinal.bot_eq_zero]; exact K0)).2 fun z hz => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
      exact hK a ha
  have ht : ∀ a ∈ Y₀, h a ≤ (Y₀.image h).sup id := fun a ha =>
    Finset.le_sup (f := id) (Finset.mem_image_of_mem h ha)
  have x0 : X.sup id < K :=
    (Finset.sup_lt_iff (by rw [Ordinal.bot_eq_zero]; exact K0)).2 fun x hx => hX x hx
  obtain ⟨d, Dd, Md, xd, dr, dt⟩ := roots _ x0 _ tK
  have xd' : ∀ x ∈ X, x < d := fun x hx => (Finset.le_sup (f := id) hx).trans_lt xd
  let f : O → O := fun y => d + h (y - K)
  have F : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Y : Set O) f := by
    refine ⟨clY, ⟨?_, ?_⟩, ?_⟩
    · intro a ha b hb ab
      have ha' := Finset.mem_coe.1 ha
      have hb' := Finset.mem_coe.1 hb
      have lt : a - K < b - K := by
        rw [← back a ha', ← back b hb'] at ab
        exact (add_lt_add_iff_left K).1 ab
      exact (add_lt_add_iff_left d).2
        (H0.2.1.1 (Finset.mem_coe.2 (mem0 a ha')) (Finset.mem_coe.2 (mem0 b hb')) lt)
    · intro α hα β hβ ξ hξ
      have hα' := Finset.mem_coe.1 hα
      have hβ' := Finset.mem_coe.1 hβ
      have e1 : fOp ρ ξ α = β ↔ fOp ρ ξ (α - K) = β - K := by
        conv_lhs => rw [← back α hα', ← back β hβ', relative_fOp_shift_grid p D]
        exact ⟨fun e => add_left_cancel e, fun e => by rw [e]⟩
      show fOp ρ ξ α = β ↔ fOp ρ ξ (d + h (α - K)) = d + h (β - K)
      rw [e1, relative_fOp_shift_grid p Dd,
        H0.2.1.2 (α - K) (Finset.mem_coe.2 (mem0 α hα')) (β - K) (Finset.mem_coe.2 (mem0 β hβ')) ξ hξ]
      exact ⟨fun e => by rw [e], fun e => add_left_cancel e⟩
    · intro α hα β hβ
      have hα' := Finset.mem_coe.1 hα
      have hβ' := Finset.mem_coe.1 hβ
      have ma := Finset.mem_coe.2 (mem0 α hα')
      have mb := Finset.mem_coe.2 (mem0 β hβ')
      rcases eq_zero_or_pos (α - K) with a0 | apos
      · have αK : α = K := by rw [← back α hα', a0, add_zero]
        have z0 : (0 : O) ∈ Y₀ := a0 ▸ mem0 α hα'
        have h0 : h 0 = 0 := fixA 0 (Finset.mem_filter.2 ⟨z0, K0⟩)
        constructor
        · intro _
          show rel1 ρ (d + h (α - K)) (d + h (β - K))
          rw [a0, h0, add_zero]
          exact rel1_between le_self_add ((add_le_add_iff_left d).2 (ht _ (mem0 β hβ'))) dr
        · intro r2
          have e : α = β := rel2_eq_of_min1 p (αK ▸ M) r2
          subst e
          exact rel2_refl ρ _
      · have S := min1_shift p D M (β - K) (α - K) apos
        rw [back α hα', back β hβ'] at S
        exact ⟨fun r => (shift_rel p Dd Md _ _).1 ((H0.2.2 _ ma _ mb).1 (S.1.1 r)),
          fun r => (shift_rel p Dd Md _ _).2 ((H0.2.2 _ ma _ mb).2 (S.2.1 r))⟩
  refine ⟨pad K f, pad_cover p D M Dd hX (fun y hy => (hY y hy).1) cl xd' F
    (fun y _ => le_self_add), ?_, ?_, fun _ _ => trivial⟩
  · intro x hx y hy
    rw [pad_ge (hY y hy).1]
    exact (xd' x hx).trans_le le_self_add
  · intro y hy
    rw [pad_ge (hY y hy).1]
    exact ((add_le_add_iff_left d).2 (ht _ (mem0 y hy))).trans_lt dt

/-! ### The exceptional indices -/

/-- **The recurrence data at an exceptional index.**  Let `i = ρ·ω^i`.  If the recurrence data
hold at every smaller index and the `i`-th relative minimum has bounded reach, they hold at `i`:
its wall is witnessed, and it satisfies `W = κ + W`. -/
theorem recData_exception {ρ i : O} (hρ : AddIndec ρ) (fix : ρ * (ω : O) ^ i = i)
    (below : ∀ η < i, RecData ρ η)
    (bdd : HasRelKappa ρ i → BoundedReach (rel1 ρ) (relKappa ρ i)) : RecData ρ i := by
  have p := hρ.pos
  have ipos : 0 < i := by
    have h : 0 < ρ * (ω : O) ^ i := mul_pos p (Ordinal.opow_pos _ Ordinal.omega0_pos)
    rwa [fix] at h
  have eps : (ω : O) ^ i = i :=
    ((Ordinal.le_mul_right _ p).trans_eq fix).antisymm
      (Ordinal.right_le_opow _ Ordinal.one_lt_omega0)
  have lim : Order.IsSuccLimit i := by
    have := Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 ipos.ne'
    rwa [eps] at this
  have hasBelow : ∀ η < i, HasRelKappa ρ η := fun η h => (below η h).1
  have H : HasRelKappa ρ i := hasRelKappa_limit lim hasBelow
  have hb := bdd H
  set K := relKappa ρ i with hK
  have M : Min1 (rel1 ρ) K := relKappa_min1 H
  have D : ρ ∣ K := (relKappa_dvd_iff hρ i H).2 ⟨(ω : O) ^ i, fix.symm⟩
  have K0 : 0 < K := ipos.trans_le (le_relKappa H)
  have below_lt : ∀ x < K, ∃ η < i, x < relKappa ρ η := by
    intro x hx
    by_contra no
    have no' : ∀ η < i, relKappa ρ η ≤ x := fun η h => not_lt.1 fun l => no ⟨η, h, l⟩
    have : K ≤ x := by
      rw [hK, relKappa_limit lim hasBelow]
      exact Ordinal.iSup_le fun η => no' η.1 η.2
    exact (not_lt.2 this) hx
  -- long divisible relative minima below `K`
  have roots : ∀ x < K, ∀ t < K,
      ∃ d, ρ ∣ d ∧ Min1 (rel1 ρ) d ∧ x < d ∧ rel1 ρ d (d + t) ∧ d + t < K := by
    intro x hx t ht
    obtain ⟨η₁, h₁, x₁⟩ := below_lt x hx
    obtain ⟨η₂, h₂, t₂⟩ := below_lt t ht
    let β := max η₁ η₂ + 1
    have βi : β < i := lim.add_one_lt (max_lt h₁ h₂)
    have βpos : 0 < β := by positivity
    let η := ρ * (ω : O) ^ β
    have ηi : η < i := by
      have : ρ * (ω : O) ^ β < ρ * (ω : O) ^ i :=
        (Ordinal.isNormal_mul_right p).strictMono
          ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 βi)
      rwa [fix] at this
    have βη : β ≤ η :=
      (Ordinal.right_le_opow β Ordinal.one_lt_omega0).trans (Ordinal.le_mul_right _ p)
    obtain ⟨Hη, bη, -, -, rec⟩ := below η ηi
    have Hβ : HasRelKappa ρ β := hasBelow β βi
    have bβ : BoundedReach (rel1 ρ) (relKappa ρ β) := (below β βi).2.1
    have e : relLh ρ (relKappa ρ η) = relKappa ρ η + relLh ρ (relKappa ρ β) := rec β rfl
    have x_lt : x < relKappa ρ η :=
      x₁.trans_le (relKappa_mono Hη ((le_max_left η₁ η₂).trans (le_self_add.trans βη)))
    have t_lt : t < relLh ρ (relKappa ρ β) :=
      (t₂.trans_le (relKappa_mono Hβ ((le_max_right η₁ η₂).trans le_self_add))).trans_le
        (relKappa_le_relLh p bβ)
    have le_wall : relKappa ρ η + t ≤ relLh ρ (relKappa ρ η) := by
      rw [e]
      exact (add_le_add_iff_left _).2 t_lt.le
    exact ⟨relKappa ρ η, (relKappa_dvd_iff hρ η Hη).2 ⟨_, rfl⟩, relKappa_min1 Hη, x_lt,
      rel1_between le_self_add le_wall (relLh_spec p bη).1,
      le_wall.trans_lt (relLh_lt_relKappa_of_lt p H ηi)⟩
  have L := relLh_spec p hb
  have stop : ¬ rel1 ρ K (relLh ρ K + 1) := fun r =>
    (lt_add_one (relLh ρ K)).not_ge (L.2 r)
  have wit : RelWitnessed ρ (relLh ρ K) :=
    relWitnessed_wall p D M K0 L.1 stop fun x hx t ht => by
      obtain ⟨d, a, b, c, -, e⟩ := roots x hx t ht
      exact ⟨d, a, b, c, e⟩
  have absorb : relLh ρ K = K + relLh ρ K :=
    le_antisymm le_add_self (L.2 (reach_add p D M K0 roots L.1))
  -- the exponent of an exceptional index is the index itself
  have expo : ∀ q₀ β : O, i = ρ * (q₀ + (ω : O) ^ β) → β = i := by
    intro q₀ β e
    have e' : q₀ + (ω : O) ^ β = (ω : O) ^ i := by
      have : ρ * (q₀ + (ω : O) ^ β) = ρ * (ω : O) ^ i := by rw [← e, fix]
      exact (Ordinal.isNormal_mul_right p).strictMono.injective this
    have βle : β ≤ i :=
      (Ordinal.opow_le_opow_iff_right Ordinal.one_lt_omega0).1 (le_add_self.trans_eq e')
    rcases βle.lt_or_eq with βlt | rfl
    · exfalso
      have q₀lt : q₀ < (ω : O) ^ i := by
        refine lt_of_le_of_ne (le_self_add.trans_eq e') fun q => ?_
        rw [q] at e'
        have : (ω : O) ^ i < (ω : O) ^ i + (ω : O) ^ β :=
          (lt_add_iff_pos_right _).2 (Ordinal.opow_pos _ Ordinal.omega0_pos)
        exact this.ne' e'
      have := Ordinal.isPrincipal_add_omega0_opow i q₀lt
        ((Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 βlt)
      exact this.ne e'
    · rfl
  refine ⟨H, hb, wit, fun q₀ β _ e => ?_, fun β e => ?_⟩
  · rw [expo q₀ β e]
    exact absorb
  · have : β = i := expo 0 β (by rw [zero_add]; exact e)
    rw [this]
    exact absorb

/-! ### The recurrence at every index with bounded exceptional reaches -/

/-- Every exceptional index `i ≤ ξ` (`i = ρ·ω^i`) at which a relative minimum exists has bounded
reach. -/
def BoundedExceptions (ρ ξ : O) : Prop :=
  ∀ i ≤ ξ, ρ * (ω : O) ^ i = i → HasRelKappa ρ i → BoundedReach (rel1 ρ) (relKappa ρ i)

/-- **The relative κ/wall recurrence at every index.**  If every exceptional index up to `ξ` has
bounded reach, then at `ξ`: the `ξ`-th relative minimum exists, its reach is bounded, its wall is
witnessed by a finite set, and Carlson's recurrence `lh(κ_(ρ(q₀+ω^β))) = κ + lh(κ_β)` holds. -/
theorem recData_of_bounded {ρ : O} (hρ : AddIndec ρ) :
    ∀ ξ, BoundedExceptions ρ ξ → RecData ρ ξ := by
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro hb
    have below : ∀ η < ξ, RecData ρ η := fun η h =>
      ih η h fun i hi => hb i (hi.trans h.le)
    by_cases fix : ρ * (ω : O) ^ ξ = ξ
    · exact recData_exception hρ fix below (hb ξ le_rfl fix)
    · refine master_with_witnessed_exceptions hρ ξ fun i hi fi => ?_
      rcases hi.lt_or_eq with lt | rfl
      · exact below i lt
      · exact absurd fi fix

/-- The exceptional hypothesis of Dot's master theorem holds wherever the exceptional reaches are
bounded. -/
theorem witnessedExceptions_of_bounded {ρ ξ : O} (hρ : AddIndec ρ)
    (hb : BoundedExceptions ρ ξ) : WitnessedExceptions ρ ξ :=
  fun i hi _ => recData_of_bounded hρ i fun j hj => hb j (hj.trans hi)

/-- **Every wall is witnessed**: at every index up to which the exceptional reaches are bounded,
the wall of the relative minimum is the greatest element of a finite closed set that no covering
moves down. -/
theorem relWitnessed_of_bounded {ρ ξ : O} (hρ : AddIndec ρ) (hb : BoundedExceptions ρ ξ) :
    RelWitnessed ρ (relLh ρ (relKappa ρ ξ)) :=
  (recData_of_bounded hρ ξ hb).2.2.1

end LogicUnity.CrossRepo.RelativeWallWitness

#print axioms LogicUnity.CrossRepo.RelativeWallWitness.relWitnessed_wall
#print axioms LogicUnity.CrossRepo.RelativeWallWitness.reach_add
#print axioms LogicUnity.CrossRepo.RelativeWallWitness.recData_exception
#print axioms LogicUnity.CrossRepo.RelativeWallWitness.recData_of_bounded
#print axioms LogicUnity.CrossRepo.RelativeWallWitness.relWitnessed_of_bounded
