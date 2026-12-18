import LogicUnity.CrossRepo.RelativeRowTwoReach

/-! # Carlson's Theorem 8.1 (Recurrence Theorem for Small Intervals), relative rows

Carlson, *Structural Properties of `R₂`, Part I* (arXiv:1603.02100), Theorem 8.1, for
`rel1 ρ`, `rel2 ρ` and every `0 < ρ`:  for a divisible relative `≤₁`-minimal `κ` with
`κ ≤₁ κ + κ`, if **witnessed points are cofinal below `κ`**, then for every multiple `δ` of `κ`

1. no `≤₂` edge goes from `[0, δ]` into `(δ, δ + κ)` (`noAcross_of_witnesses`), and
2. `x ↦ δ + x` is an isomorphism of `[1, κ]` onto `[δ + 1, δ + κ]` (from 1 and the relative
   Main Structural Lemma `RelativeRowTwoMSL.na_shiftB`).

A point `w` is *witnessed* (`RelWitness ρ w`) if some finite closed `S` with maximum `w` has
`w ≤ g w` for every covering `g` of `S`.  This replaces Carlson's use of incompressible sets
(Lemma 6.6) in the proof of Theorem 8.1; the copies below multiples of `κ` (his Lemma 6.1) are
built here from `κ ≤₁ κ + κ` and translation at `κ` (link 1).  The pure counterpart of the
witness hypothesis is the incompressibility machinery of `RnCarlsonIncompressible`; for the
relative rows below the first relative epsilon number it is link 2's `RelWitnessed`
(`_Inbox/gemini/logic-unity/2026-12-18-RelativeKappaWallRecurrence.lean`, not imported).

`blockLaws_of_witnesses` then gives the whole row-two skeleton (`RelativeRowTwoSkeleton`) of the
component `[κ, L]` from: `ρ ∣ κ`, `κ` relative `≤₁`-minimal with reach `L ≥ κ + κ`, and
witnessed points cofinal below `κ`. -/

namespace LogicUnity.CrossRepo.RelativeRowTwoSmallIntervals

open Classical Ordinal
open scoped Ordinal
open DotAnswerCoreWall (O BinaryRow Cover Cof Up rel1 rel2 rel1_spec rel2_spec rel1_le rel2_le
  rel2_le_rel1 rel1_refl)
open RnKappaIndex (Min1 IsLh)
open RnCarlson2016Part1Sec2
open LogicUnity.CrossRepo.DotWilkenHeight (rel2_refl relative_first_between strict_rel1_pos
  relative_fOp_shift_grid relative_cofinal_rebase)
open LogicUnity.CrossRepo.RelativeMinShift (min1_shift rel1_zero_eq)
open LogicUnity.CrossRepo.RelativeRowTwoLaws (floor_pair_closed)
open LogicUnity.CrossRepo.RelativeRowTwoMSL (NoAcrossB na_shiftB)
open LogicUnity.CrossRepo.RelativeRowTwoSkeleton (RelSmallIntervals RelBlockLaws)
open LogicUnity.CrossRepo.RelativeRowTwoReach (restrict_cover next_multiple_le dvd_mul_left_of
  blockLaws_of_smallIntervals)

/-- `w` is witnessed: a finite closed `S` with maximum `w` that no covering moves below `w`. -/
def RelWitness (ρ w : O) : Prop :=
  ∃ S : Finset O, IsRhoClosed ρ (↑S : Set O) ∧ w ∈ S ∧ (∀ s ∈ S, s ≤ w) ∧
    ∀ g : O → O, IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) g → w ≤ g w

/-- Translation by `δ` is a covering of a closed subset of `(0, c]`, given the isomorphism. -/
theorem shift_cover_of_iso {ρ δ c : O} (p : 0 < ρ) (rd : ρ ∣ δ)
    (iso : ∀ a b, 0 < a → a ≤ b → b ≤ c →
      (rel1 ρ (δ + a) (δ + b) ↔ rel1 ρ a b) ∧ (rel2 ρ (δ + a) (δ + b) ↔ rel2 ρ a b))
    {Z : Set O} (cl : IsRhoClosed ρ Z) (pos : ∀ z ∈ Z, 0 < z) (lt : ∀ z ∈ Z, z ≤ c) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) Z (fun z => δ + z) := by
  refine ⟨cl, ⟨fun x _ y _ xy => (add_lt_add_iff_left δ).2 xy, ?_⟩, ?_⟩
  · intro x _ y _ i _
    rw [relative_fOp_shift_grid p rd]
    exact ⟨fun e => by rw [e], fun e => add_left_cancel e⟩
  · intro x hx y hy
    rcases le_or_gt x y with xy | yx
    · have S := iso x y (pos x hx) xy (lt y hy)
      exact ⟨S.1.2, S.2.2⟩
    · exact ⟨fun r => absurd (rel1_le r) (not_le.2 yx), fun r => absurd (rel2_le r) (not_le.2 yx)⟩

/-- A covering with values in `(δ, δ + c]`, moved down by `δ`, is a covering. -/
theorem unshift_cover {ρ δ c : O} (p : 0 < ρ) (rd : ρ ∣ δ)
    (iso : ∀ a b, 0 < a → a ≤ b → b ≤ c →
      (rel1 ρ (δ + a) (δ + b) ↔ rel1 ρ a b) ∧ (rel2 ρ (δ + a) (δ + b) ↔ rel2 ρ a b))
    {S : Set O} {f : O → O} (F : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) S f)
    (lo : ∀ s ∈ S, δ < f s) (hi : ∀ s ∈ S, f s ≤ δ + c) :
    IsRhoCovering ρ (rel1 ρ) (rel2 ρ) S (fun s => f s - δ) := by
  have e (s : O) (hs : s ∈ S) : δ + (f s - δ) = f s := Ordinal.add_sub_cancel_of_le (lo s hs).le
  have pos (s : O) (hs : s ∈ S) : 0 < f s - δ :=
    (add_lt_add_iff_left δ).1 (by rw [add_zero, e s hs]; exact lo s hs)
  have le (s : O) (hs : s ∈ S) : f s - δ ≤ c :=
    (add_le_add_iff_left δ).1 (by rw [e s hs]; exact hi s hs)
  refine ⟨F.1, ⟨?_, ?_⟩, ?_⟩
  · intro x hx y hy xy
    apply (add_lt_add_iff_left δ).1
    change δ + (f x - δ) < δ + (f y - δ)
    rw [e x hx, e y hy]
    exact F.2.1.1 hx hy xy
  · intro x hx y hy i hi
    refine (F.2.1.2 x hx y hy i hi).trans ?_
    obtain ⟨a, ha⟩ : ∃ a, f x = δ + a := ⟨_, (e x hx).symm⟩
    obtain ⟨b, hb⟩ : ∃ b, f y = δ + b := ⟨_, (e y hy).symm⟩
    simp only [ha, hb, Ordinal.add_sub_cancel, relative_fOp_shift_grid p rd, add_right_inj]
  · intro x hx y hy
    rcases lt_trichotomy x y with xy | rfl | yx
    · have m : f x - δ ≤ f y - δ := by
        apply (add_le_add_iff_left δ).1
        rw [e x hx, e y hy]
        exact (F.2.1.1 hx hy xy).le
      have I := iso _ _ (pos x hx) m (le y hy)
      rw [e x hx, e y hy] at I
      exact ⟨fun r => I.1.1 ((F.2.2 x hx y hy).1 r), fun r => I.2.1 ((F.2.2 x hx y hy).2 r)⟩
    · exact ⟨fun _ => rel1_refl _ _, fun _ => rel2_refl _ _⟩
    · exact ⟨fun r => absurd (rel1_le r) (not_le.2 yx), fun r => absurd (rel2_le r) (not_le.2 yx)⟩

/-- **Lemma 3.5.1.**  If `u ≤₁ v`, a closed `Z ⊆ [u, v)` has coverings in `(t, u)` for every
`t < u`. -/
theorem pull_cofinal {ρ u v t : O} (p : 0 < ρ) (r : rel1 ρ u v) {Z : Finset O}
    (Zcl : IsRhoClosed ρ (↑Z : Set O)) (Zin : ∀ z ∈ Z, u ≤ z ∧ z < v) (tu : t < u) :
    ∃ h : O → O, IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑Z : Set O) h ∧
      ∀ z ∈ Z, t < h z ∧ h z < u := by
  classical
  let X₀ : Finset O := {t, fOp ρ 0 t}
  have x0 : ∀ x ∈ X₀, x < u := by
    intro x hx
    have e : x = t ∨ x = fOp ρ 0 t := by simpa [X₀] using hx
    rcases e with rfl | rfl
    · exact tu
    · exact (fOp_zero_le ρ t).trans_lt tu
  have cl : IsRhoClosed ρ (↑(X₀ ∪ Z) : Set O) := by
    rw [Finset.coe_union]; exact lemma_2_2_4_union (floor_pair_closed p t) Zcl
  obtain ⟨h, H, hxy, hb, -⟩ := (rel1_spec.1 r).2 X₀ Z x0 Zin cl
  refine ⟨h, restrict_cover H.1 (by rw [Finset.coe_union]; exact Set.subset_union_right) Zcl,
    fun z hz => ⟨hxy t (by simp [X₀]) z hz, hb z hz⟩⟩

/-- **Copies below `κ`** (the use of Lemma 6.1): if `κ` is a divisible relative minimum with
`κ ≤₁ κ + κ`, every closed `S ⊆ [0, κ)` has coverings cofinal below `κ`. -/
theorem copies_below_kappa {ρ κ : O} (p : 0 < ρ) (rk : ρ ∣ κ) (K : Min1 (rel1 ρ) κ)
    (dbl : rel1 ρ κ (κ + κ)) {S : Finset O} (Scl : IsRhoClosed ρ (↑S : Set O))
    (Sk : ∀ s ∈ S, s < κ) {t : O} (tk : t < κ) :
    ∃ h : O → O, IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) h ∧
      ∀ s ∈ S, t < h s ∧ h s < κ := by
  classical
  have σ : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) (fun z => κ + z) := by
    refine ⟨Scl, ⟨fun x _ y _ xy => (add_lt_add_iff_left κ).2 xy, ?_⟩, ?_⟩
    · intro x _ y _ i _
      rw [relative_fOp_shift_grid p rk]
      exact ⟨fun e => by rw [e], fun e => add_left_cancel e⟩
    · intro x _ y _
      rcases eq_zero_or_pos x with x0 | xp
      · subst x0
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [rel1_zero_eq p h]; exact rel1_refl _ _
        · rw [rel1_zero_eq p (rel2_le_rel1 h)]; exact rel2_refl _ _
      · exact ⟨(min1_shift p rk K y x xp).1.2, (min1_shift p rk K y x xp).2.2⟩
  let Z := S.image (fun z => κ + z)
  have Zcl : IsRhoClosed ρ (↑Z : Set O) := by
    rw [Finset.coe_image]; exact lemma_2_9_3 p σ
  have Zin : ∀ z ∈ Z, κ ≤ z ∧ z < κ + κ := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨le_self_add, (add_lt_add_iff_left κ).2 (Sk s hs)⟩
  obtain ⟨h, H, hb⟩ := pull_cofinal p dbl Zcl Zin tk
  refine ⟨h ∘ (fun z => κ + z), lemma_2_9_1 σ (by rw [Finset.coe_image]) H,
    fun s hs => hb _ (Finset.mem_image_of_mem _ hs)⟩

/-- **Theorem 8.1(1), relative.**  For a divisible relative `≤₁`-minimal `κ > 0` with
`κ ≤₁ κ + κ` and witnessed points cofinal below `κ`: for every multiple `δ` of `κ`, no `≤₂`
edge goes from `[0, δ]` into `(δ, δ + κ)`. -/
theorem noAcross_of_witnesses {ρ κ : O} (p : 0 < ρ) (rk : ρ ∣ κ) (kp : 0 < κ)
    (K : Min1 (rel1 ρ) κ) (dbl : rel1 ρ κ (κ + κ))
    (wit : ∀ γ < κ, ∃ w, γ < w ∧ w < κ ∧ RelWitness ρ w) :
    ∀ δ, κ ∣ δ → NoAcrossB ρ δ κ := by
  classical
  intro δ
  induction δ using WellFoundedLT.induction with
  | ind δ ihδ =>
  intro kd
  have δd : ρ ∣ δ := dvd_trans rk kd
  have copies : ∀ S : Finset O, IsRhoClosed ρ (↑S : Set O) → (∀ s ∈ S, s < κ) →
      ∀ t < δ, ∃ h : O → O, IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) h ∧
        ∀ s ∈ S, t < h s ∧ h s < δ := by
    intro S Scl Sk t tδ
    set δ₀ := κ * (t / κ)
    have et : δ₀ + t % κ = t := Ordinal.div_add_mod t κ
    have δ₀t : δ₀ ≤ t := le_self_add.trans_eq et
    have nx : δ₀ + κ ≤ δ := next_multiple_le kd (δ₀t.trans_lt tδ)
    obtain ⟨h₁, H₁, b₁⟩ := copies_below_kappa p rk K dbl Scl Sk (Ordinal.mod_lt t kp.ne')
    have N₀ : NoAcrossB ρ δ₀ κ := ihδ δ₀ (δ₀t.trans_lt tδ) ⟨t / κ, rfl⟩
    have Sh : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (h₁ '' ↑S) (fun z => δ₀ + z) := by
      apply shift_cover_of_iso p (dvd_mul_left_of rk) (na_shiftB p (dvd_mul_left_of rk) N₀)
        (lemma_2_9_3 p H₁)
      · rintro _ ⟨s, hs, rfl⟩; exact bot_le.trans_lt (b₁ s hs).1
      · rintro _ ⟨s, hs, rfl⟩; exact (b₁ s hs).2.le
    refine ⟨(fun z => δ₀ + z) ∘ h₁, lemma_2_9_1 H₁ subset_rfl Sh, fun s hs => ⟨?_, ?_⟩⟩
    · change t < δ₀ + h₁ s
      rw [← et]; exact (add_lt_add_iff_left _).2 (b₁ s hs).1
    · change δ₀ + h₁ s < δ
      exact ((add_lt_add_iff_left _).2 (b₁ s hs).2).trans_le nx
  suffices inner : ∀ γ, γ ≤ κ → NoAcrossB ρ δ γ from inner κ le_rfl
  intro γ
  induction γ using WellFoundedLT.induction with
  | ind γ ihγ =>
  intro γκ u uδ y δy yγ r
  set γ' := y - δ
  have ey : δ + γ' = y := Ordinal.add_sub_cancel_of_le δy.le
  have γ'γ : γ' < γ := (add_lt_add_iff_left δ).1 (by rw [ey]; exact yγ)
  have Nγ' : NoAcrossB ρ δ γ' := ihγ γ' γ'γ (γ'γ.le.trans γκ)
  obtain ⟨w, γ'w, wκ, S, Scl, wS, Sw, Swit⟩ := wit γ' (γ'γ.trans_le γκ)
  have Sk : ∀ s ∈ S, s < κ := fun s hs => (Sw s hs).trans_lt wκ
  have uy : u < y := uδ.trans_lt δy
  have r1 : rel1 ρ u y := rel2_le_rel1 r
  have up : 0 < u := strict_rel1_pos p uy r1
  have C : Cof ρ (rel1 ρ) (rel2 ρ) ∅ S u := by
    intro t tu
    have get : ∃ h : O → O, IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) h ∧
        ∀ s ∈ S, t < h s ∧ h s < u := by
      rcases uδ.lt_or_eq with uδ' | ue
      · obtain ⟨h₁, H₁, b₁⟩ := copies S Scl Sk u uδ'
        have Zcl : IsRhoClosed ρ (↑(S.image h₁) : Set O) := by
          rw [Finset.coe_image]; exact lemma_2_9_3 p H₁
        obtain ⟨h₂, H₂, b₂⟩ := pull_cofinal p r1 Zcl (fun z hz => by
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
          exact ⟨(b₁ s hs).1.le, (b₁ s hs).2.trans δy⟩) tu
        exact ⟨h₂ ∘ h₁, lemma_2_9_1 H₁ (by rw [Finset.coe_image]) H₂,
          fun s hs => b₂ _ (Finset.mem_image_of_mem _ hs)⟩
      · rw [ue] at tu ⊢
        exact copies S Scl Sk t tu
    obtain ⟨h, H, b⟩ := get
    exact ⟨h, ⟨by rw [Finset.empty_union]; exact H, fun x hx => by simp at hx⟩, b⟩
  obtain ⟨g₀, G₀, gb₀, Gcl₀, C₂⟩ := relative_cofinal_rebase p Scl C up
  have cl0 : IsRhoClosed ρ (↑(∅ : Finset O) : Set O) := by
    intro a ha; simp at ha
  have U' := (rel2_spec.1 r).2.1 ∅ (S.image g₀) (by simp)
    (fun z hz => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      exact (gb₀ s hs).2) cl0 Gcl₀ (by simp) C₂
  obtain ⟨h₃, H₃, b₃⟩ := U' δ δy
  have G₀' : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) g₀ := by
    have := G₀.1; rwa [Finset.empty_union] at this
  have H₃' : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑(S.image g₀) : Set O) h₃ := by
    have := H₃.1; rwa [Finset.empty_union] at this
  have F : IsRhoCovering ρ (rel1 ρ) (rel2 ρ) (↑S : Set O) (h₃ ∘ g₀) :=
    lemma_2_9_1 G₀' (by rw [Finset.coe_image]) H₃'
  have lo : ∀ s ∈ (↑S : Set O), δ < (h₃ ∘ g₀) s :=
    fun s hs => (b₃ _ (Finset.mem_image_of_mem g₀ hs)).1
  have hi : ∀ s ∈ (↑S : Set O), (h₃ ∘ g₀) s ≤ δ + γ' :=
    fun s hs => ((b₃ _ (Finset.mem_image_of_mem g₀ hs)).2.trans_eq ey.symm).le
  have Uc := unshift_cover p δd (na_shiftB p δd Nγ') F lo hi
  have wle : w ≤ (h₃ ∘ g₀) w - δ := Swit _ Uc
  have small : (h₃ ∘ g₀) w - δ < γ' := by
    apply (add_lt_add_iff_left δ).1
    rw [Ordinal.add_sub_cancel_of_le (lo w wS).le, ey]
    exact (b₃ _ (Finset.mem_image_of_mem g₀ wS)).2
  exact lt_irrefl _ ((γ'w.trans_le wle).trans small)

/-- **Theorem 8.1, relative** (both parts). -/
theorem smallIntervals_of_witnesses {ρ κ : O} (p : 0 < ρ) (rk : ρ ∣ κ) (kp : 0 < κ)
    (K : Min1 (rel1 ρ) κ) (dbl : rel1 ρ κ (κ + κ))
    (wit : ∀ γ < κ, ∃ w, γ < w ∧ w < κ ∧ RelWitness ρ w) : RelSmallIntervals ρ κ :=
  ⟨fun δ kd => noAcross_of_witnesses p rk kp K dbl wit δ kd,
    fun δ kd a b ap ab bκ =>
      na_shiftB p (dvd_trans rk kd) (noAcross_of_witnesses p rk kp K dbl wit δ kd) a b ap ab bκ⟩

/-- **The relative row-two skeleton from witnesses.**  For a divisible relative `≤₁`-minimal
`κ > 0` with `≤₁`-reach `L ≥ κ + κ`, if witnessed points are cofinal below `κ`, the component
`[κ, L]` satisfies `RelBlockLaws`, hence every result of `RelativeRowTwoSkeleton`. -/
theorem blockLaws_of_witnesses {ρ κ L : O} (p : 0 < ρ) (rk : ρ ∣ κ) (kp : 0 < κ)
    (K : Min1 (rel1 ρ) κ) (R : IsLh (rel1 ρ) κ L) (dbl : κ + κ ≤ L)
    (wit : ∀ γ < κ, ∃ w, γ < w ∧ w < κ ∧ RelWitness ρ w) : RelBlockLaws ρ κ L :=
  blockLaws_of_smallIntervals p rk K R ((lt_add_of_pos_right κ kp).trans_le dbl)
    (smallIntervals_of_witnesses p rk kp K (relative_first_between le_self_add dbl R.1) wit)

end LogicUnity.CrossRepo.RelativeRowTwoSmallIntervals

#print axioms LogicUnity.CrossRepo.RelativeRowTwoSmallIntervals.unshift_cover
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSmallIntervals.copies_below_kappa
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSmallIntervals.noAcross_of_witnesses
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSmallIntervals.smallIntervals_of_witnesses
#print axioms LogicUnity.CrossRepo.RelativeRowTwoSmallIntervals.blockLaws_of_witnesses
