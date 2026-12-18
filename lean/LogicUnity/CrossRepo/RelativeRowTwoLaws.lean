import LogicUnity.CrossRepo.RelativeMinShift

/-! # Relative row two: Carlson's basic laws for `≤₂^ρ`, uniformly in `ρ`

Carlson, *Structural Properties of `R₂`, Part I* (arXiv:1603.02100), §3, for the relative rows
`rel1 ρ`, `rel2 ρ` of `DotAnswerCoreWallRelative` and every `0 < ρ`.  The pure versions are in
`RnCarlson2016BasicLemmas` and `R3FirstLaws`; Dot's `DotWilkenHeightRelativeLaws` has the
relative row-one laws and transitivity of row two.

* `rel2_respects` (Lemma 3.7.2): `a ≤ b`, `a ≤₂ c`, `b ≤₁ c` give `a ≤₂ b`.
* `rel2_limit` (Lemma 3.8.1/3.8.3, `k = 2`): the reach of `≤₂` is closed under limits.
* `relLh2_isGreatest`: `max₂(a)` exists whenever the `≤₂`-reach of `a` is bounded.
* `rel2_strict_incoming` (Lemma 3.6.1): below a point with a proper `≤₂`-edge, `≤₁`-sources
  of that point are cofinal.
* `rel2Root`: the least `≤₂`-source of a point; it is `≤₂`-minimal (`Min2`).
* `no_rel2_into_reach_of_min2`: nothing below a `≤₂`-minimal point `ν` is `≤₂`-related to a
  point in the `≤₁`-reach of `ν`. -/

namespace LogicUnity.CrossRepo.RelativeRowTwoLaws

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O Cover Pull Cof Up rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le
  rel2_le_rel1 rel1_refl proper_rel1_dvd)
open RnKappaIndex (Min1 Wall IsLh)
open RnCarlson2016Part1Sec2
open LogicUnity.CrossRepo.DotWilkenHeight
open LogicUnity.CrossRepo.RelativeMinShift

/-- The closure of a point: `{u, ρ·⌊u/ρ⌋}` is `ρ`-closed. -/
theorem floor_pair_closed {ρ : O} (p : 0<ρ) (u : O) :
    IsRhoClosed ρ (↑({u, fOp ρ 0 u} : Finset O) : Set O) := by
  apply (lemma_2_2_3_f0 p).2
  intro z hz
  have d : ρ ∣ fOp ρ 0 u := ⟨u/ρ, fOp_zero ρ u⟩
  have e : z = u ∨ z = fOp ρ 0 u := by simpa using hz
  rcases e with rfl | rfl
  · simp
  · simp [(fOp_zero_eq_self_iff_dvd p).2 d]

/-- A divisible point is a closed singleton. -/
theorem single_closed {ρ a : O} (p : 0<ρ) (d : ρ ∣ a) :
    IsRhoClosed ρ (↑({a} : Finset O) : Set O) := by
  apply (lemma_2_2_3_f0 p).2
  intro z hz
  have e : z = a := by simpa using hz
  subst e
  simp [(fOp_zero_eq_self_iff_dvd p).2 d]

/-- **Lemma 3.7.2 (`≤₂` respects `≤₁`).** -/
theorem rel2_respects {ρ a b c : O} (p : 0<ρ) (ab : a ≤ b) (r : rel2 ρ a c)
    (t : rel1 ρ b c) : rel2 ρ a b := by
  obtain ⟨_, U, P⟩ := rel2_spec.1 r
  refine rel2_spec.2 ⟨ab, ?_, ?_⟩
  · intro X Y xa ya cx cy xy cof
    have C := U X Y xa ya cx cy xy cof
    rcases (rel1_le t).lt_or_eq with bc | bc
    swap
    · subst bc; exact C
    intro u ub
    obtain ⟨h, H, hY⟩ := C b bc
    let X' : Finset O := X ∪ {u, fOp ρ 0 u}
    let Y' : Finset O := Y.image h
    have x'b : ∀ x ∈ X', x < b := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (xa x hx).trans_le ab
      · have e : x = u ∨ x = fOp ρ 0 u := by simpa using hx
        rcases e with rfl | rfl
        · exact ub
        · exact (fOp_zero_le ρ u).trans_lt ub
    have y'b : ∀ y ∈ Y', b ≤ y ∧ y < c := by
      intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨(hY z hz).1.le, (hY z hz).2⟩
    have img : (↑(X ∪ Y) : Set O).image h = ↑(X ∪ Y') := by
      ext z
      simp only [Set.mem_image, Finset.coe_union, Set.mem_union, Finset.mem_coe, Y',
        Finset.coe_image]
      constructor
      · rintro ⟨w, hw | hw, rfl⟩
        · left; rw [H.2 w hw]; exact hw
        · right; exact ⟨w, hw, rfl⟩
      · rintro (hz | ⟨w, hw, rfl⟩)
        · exact ⟨z, Or.inl hz, H.2 z hz⟩
        · exact ⟨w, Or.inr hw, rfl⟩
    have cl0 : IsRhoClosed ρ (↑(X ∪ Y') : Set O) := img ▸ lemma_2_9_3 p H.1
    have cl : IsRhoClosed ρ (↑(X' ∪ Y') : Set O) := by
      have e : (↑(X' ∪ Y') : Set O) = ↑(X ∪ Y') ∪ ↑({u, fOp ρ 0 u} : Finset O) := by
        ext z; simp only [X', Finset.coe_union, Set.mem_union, Finset.mem_coe]; tauto
      rw [e]
      exact lemma_2_2_4_union cl0 (floor_pair_closed p u)
    obtain ⟨g, G, gxy, gb, -⟩ := (rel1_spec.1 t).2 X' Y' x'b y'b cl
    have sub : (↑(X ∪ Y) : Set O).image h ⊆ ↑(X' ∪ Y') := by
      rw [img]
      intro z hz
      simp only [X', Finset.coe_union, Set.mem_union, Finset.mem_coe] at hz ⊢
      tauto
    refine ⟨g ∘ h, ⟨lemma_2_9_1 H.1 sub G.1, ?_⟩, ?_⟩
    · intro x hx
      change g (h x) = x
      rw [H.2 x hx]
      exact G.2 x (Finset.mem_union_left _ hx)
    · intro y hy
      have hy' : h y ∈ Y' := Finset.mem_image_of_mem h hy
      exact ⟨gxy u (Finset.mem_union_right _ (by simp)) (h y) hy', gb (h y) hy'⟩
  · intro X Y xa yb cl
    obtain ⟨h, hc, hxy, hb, hq⟩ :=
      P X Y xa (fun y hy => ⟨(yb y hy).1, (yb y hy).2.trans_le (rel1_le t)⟩) cl
    exact ⟨h, hc, hxy, hb, fun y hy s => hq y hy (relative_first_trans p s t)⟩

/-- **Lemma 3.8 for `k = 2`: the `≤₂`-reach of a point is closed under limits.** -/
theorem rel2_limit {ρ a L : O} (aL : a ≤ L)
    (r : ∀ x < L, ∃ y, x < y ∧ y < L ∧ rel2 ρ a y) : rel2 ρ a L := by
  classical
  rcases aL.lt_or_eq with aL | rfl
  swap
  · exact rel2_refl ρ a
  refine rel2_spec.2 ⟨aL.le, ?_, ?_⟩
  · intro X Y xa ya cx cy xy cof u uL
    obtain ⟨y, uy, yL, ry⟩ := r u uL
    obtain ⟨h, H, hy⟩ := (rel2_spec.1 ry).2.1 X Y xa ya cx cy xy cof u uy
    exact ⟨h, H, fun z hz => ⟨(hy z hz).1, (hy z hz).2.trans yL⟩⟩
  · intro X Y xa yL cl
    have lt : Y.sup id < L := (Finset.sup_lt_iff (bot_le.trans_lt aL)).2 fun z hz => (yL z hz).2
    obtain ⟨y, sy, yL', ry⟩ := r _ lt
    obtain ⟨h, hc, hxy, hb, hq⟩ := (rel2_spec.1 ry).2.2 X Y xa
      (fun z hz => ⟨(yL z hz).1, (Finset.le_sup (f := id) hz).trans_lt sy⟩) cl
    refine ⟨h, hc, hxy, hb, fun z hz s => hq z hz ?_⟩
    exact relative_first_between ((Finset.le_sup (f := id) hz).trans sy.le) yL'.le s

/-- The `≤₂`-reach `max₂(x)`, as a supremum. -/
noncomputable def relLh2 (ρ x : O) : O := sSup {y : O | rel2 ρ x y}

/-- **`max₂` exists for bounded reach.** -/
theorem relLh2_isGreatest {ρ a B : O} (bd : ∀ y, rel2 ρ a y → y ≤ B) :
    IsGreatest {y : O | rel2 ρ a y} (relLh2 ρ a) := by
  let S := {y : O | rel2 ρ a y}
  have ne : S.Nonempty := ⟨a, rel2_refl ρ a⟩
  have bb : BddAbove S := ⟨B, fun y hy => bd y hy⟩
  refine ⟨?_, fun y hy => le_csSup bb hy⟩
  by_cases hs : sSup S ∈ S
  · exact hs
  · apply rel2_limit (le_csSup bb (rel2_refl ρ a))
    intro x xs
    obtain ⟨y, hy, xy⟩ := exists_lt_of_lt_csSup ne xs
    exact ⟨y, xy, lt_of_le_of_ne (le_csSup bb hy) (fun e => hs (e ▸ hy)), hy⟩

/-- If the `≤₁`-reach of `a` is bounded by `B`, so is its `≤₂`-reach, and `max₂(a)` exists. -/
theorem relLh2_isGreatest_of_rel1 {ρ a B : O} (bd : ∀ y, rel1 ρ a y → y ≤ B) :
    IsGreatest {y : O | rel2 ρ a y} (relLh2 ρ a) :=
  relLh2_isGreatest fun y hy => bd y (rel2_le_rel1 hy)

/-- **Lemma 3.6.1.** If `a <₂ b`, the `≤₁`-sources of `a` are cofinal below `a`. -/
theorem rel2_strict_incoming {ρ a b u : O} (p : 0<ρ) (ab : a < b) (r : rel2 ρ a b)
    (ua : u < a) : ∃ w, u < w ∧ w < a ∧ rel1 ρ w a := by
  classical
  have d : ρ ∣ a := proper_rel1_dvd p ab (rel2_le_rel1 r)
  let X : Finset O := {u, fOp ρ 0 u}
  let Y : Finset O := {a}
  have xa : ∀ x ∈ X, x < a := by
    intro x hx
    have e : x = u ∨ x = fOp ρ 0 u := by simpa [X] using hx
    rcases e with rfl | rfl
    · exact ua
    · exact (fOp_zero_le ρ u).trans_lt ua
  have cl : IsRhoClosed ρ (↑(X ∪ Y) : Set O) := by
    rw [Finset.coe_union]
    exact lemma_2_2_4_union (floor_pair_closed p u) (single_closed p d)
  obtain ⟨h, -, hxy, hb, side⟩ := (rel2_spec.1 r).2.2 X Y xa (by simpa [Y] using ab) cl
  exact ⟨h a, hxy u (by simp [X]) a (by simp [Y]), hb a (by simp [Y]),
    side a (by simp [Y]) (rel2_le_rel1 r)⟩

/-- `≤₂`-minimality. -/
def Min2 (ρ ν : O) : Prop := ∀ u < ν, ¬ rel2 ρ u ν

/-- A `≤₁`-minimal point is `≤₂`-minimal. -/
theorem min2_of_min1 {ρ ν : O} (m : Min1 (rel1 ρ) ν) : Min2 ρ ν :=
  fun u uν r => m u uν (rel2_le_rel1 r)

/-- The least `≤₂`-source of `δ`. -/
noncomputable def rel2Root (ρ δ : O) : O := sInf {x : O | rel2 ρ x δ}

theorem rel2Root_mem (ρ δ : O) : rel2 ρ (rel2Root ρ δ) δ :=
  csInf_mem (s := {x : O | rel2 ρ x δ}) ⟨δ, rel2_refl ρ δ⟩

theorem rel2Root_le {ρ x δ : O} (r : rel2 ρ x δ) : rel2Root ρ δ ≤ x :=
  csInf_le (OrderBot.bddBelow _) r

theorem rel2Root_le_self (ρ δ : O) : rel2Root ρ δ ≤ δ := rel2Root_le (rel2_refl ρ δ)

theorem rel2Root_min2 {ρ : O} (p : 0<ρ) (δ : O) : Min2 ρ (rel2Root ρ δ) :=
  fun u ur r => ur.not_ge (rel2Root_le (relative_second_trans p r (rel2Root_mem ρ δ)))

/-- **No `≤₂` edge enters the `≤₁`-reach of a `≤₂`-minimal point from below.** -/
theorem no_rel2_into_reach_of_min2 {ρ ν τ σ : O} (p : 0<ρ) (m : Min2 ρ ν) (τν : τ < ν)
    (νσ : rel1 ρ ν σ) : ¬ rel2 ρ τ σ :=
  fun r => m τ τν (rel2_respects p τν.le r νσ)

end LogicUnity.CrossRepo.RelativeRowTwoLaws

#print axioms LogicUnity.CrossRepo.RelativeRowTwoLaws.rel2_respects
#print axioms LogicUnity.CrossRepo.RelativeRowTwoLaws.rel2_limit
#print axioms LogicUnity.CrossRepo.RelativeRowTwoLaws.relLh2_isGreatest
#print axioms LogicUnity.CrossRepo.RelativeRowTwoLaws.rel2_strict_incoming
#print axioms LogicUnity.CrossRepo.RelativeRowTwoLaws.rel2Root_min2
#print axioms LogicUnity.CrossRepo.RelativeRowTwoLaws.no_rel2_into_reach_of_min2
