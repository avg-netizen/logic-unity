import LogicUnity.CrossRepo.RoadCrossRootMainTrackPair

/-!
# Moving a block up, with a wall that reaches only to the end of the block

`WallTo μ l`: no pair in the relation R₂ goes from a point up to μ to a point between μ and l.

* `move_below`: **x ↦ μ + x preserves and reflects R₁ and R₂ on the positive ordinals x with μ + x ≤ l.** This is `move_iff` with a weaker
  hypothesis. The proofs are those of `RoadCrossRootMainTrackTwo`, where the wall is used only for points below the end of the block.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open Alexander313.Carlson Ordinal

namespace Chain

/-- No pair in the relation R₂ goes from a point up to μ to a point between μ and l. -/
def WallTo (μ l : Ordinal.{0}) : Prop := ∀ z ≤ μ, ∀ w, μ < w → w < l → ¬ R2 z w

theorem Wall.to {μ : Ordinal.{0}} (W : Wall μ) (l : Ordinal.{0}) : WallTo μ l := fun z hz w hw _ => W z hz w hw

section
variable {μ σ : Ordinal.{0}}

/-- A copy below ρ, moved up. -/
theorem copy_up_to (M : Moves μ σ) (W : WallTo μ (μ+σ)) {ρ : Ordinal.{0}} (pρ : 0 < ρ) (ρσ : ρ ≤ σ) {F T : Finset Ordinal.{0}}
    (hF : ∀ z ∈ F, z < μ + σ) (mT : ∀ z ∈ F, μ < z → z - μ ∈ T) {f : Ordinal.{0} → Ordinal.{0}}
    (k : CoveringCopy R1 R2 T f ρ) (pos : ∀ τ ∈ T, 0 < τ → 0 < f τ) : CoveringCopy R1 R2 F (lift μ f) (μ+ρ) := by
  obtain ⟨k₁,k₂,k₃,k₄,k₅⟩ := k
  have fle {τ} (h : τ ∈ T) : f τ ≤ τ := by
    rcases lt_or_ge τ ρ with l|l
    · rw [k₂ τ h l]
    · exact (k₁ τ h).le.trans l
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro z hz
    rcases le_or_gt z μ with l|l
    · rw [lift_low l]; exact l.trans_lt (lt_add_of_pos_right _ pρ)
    · rw [lift_high l]; exact (add_lt_add_iff_left μ).mpr (k₁ _ (mT z hz l))
  · intro z hz k
    rcases le_or_gt z μ with l|l
    · exact lift_low l
    · rw [lift_high l,k₂ _ (mT z hz l) (sub_lt' l.le k),add_split l.le]
  · intro z hz w hw zw
    rcases le_or_gt w μ with lw|lw
    · rwa [lift_low lw,lift_low (zw.le.trans lw)]
    · rcases le_or_gt z μ with lz|lz
      · rw [lift_low lz,lift_high lw]
        exact lz.trans_lt (lt_add_of_pos_right _ (pos _ (mT w hw lw) (sub_pos' lw)))
      · rw [lift_high lz,lift_high lw]
        exact (add_lt_add_iff_left μ).mpr (k₃ _ (mT z hz lz) _ (mT w hw lw) (sub_lt_sub' lz.le zw))
  · intro z hz w hw q
    have zw := R1_le q
    rcases le_or_gt w μ with lw|lw
    · rwa [lift_low lw,lift_low (zw.trans lw)]
    · rcases le_or_gt z μ with lz|lz
      · rw [lift_low lz,lift_high lw]
        exact R1_between q (lz.trans le_self_add)
          (((add_le_add_iff_left μ).mpr (fle (mT w hw lw))).trans (add_split lw.le).le)
      · rw [lift_high lz,lift_high lw]
        exact M.up1 ((k₁ _ (mT w hw lw)).trans_le ρσ) (k₄ _ (mT z hz lz) _ (mT w hw lw)
          ((M.down lz lw (sub_lt' lw.le (hF w hw))).1 q))
  · intro z hz w hw q
    have zw := R2_le q
    rcases le_or_gt w μ with lw|lw
    · rwa [lift_low lw,lift_low (zw.trans lw)]
    · rcases le_or_gt z μ with lz|lz
      · exact (W z lz w lw (hF w hw) q).elim
      · rw [lift_high lz,lift_high lw]
        exact M.up2 ((k₁ _ (mT w hw lw)).trans_le ρσ) (k₅ _ (mT z hz lz) _ (mT w hw lw)
          ((M.down lz lw (sub_lt' lw.le (hF w hw))).2 q))

theorem moves_one_to (M : Moves μ σ) (W : WallTo μ (μ+σ)) {ρ : Ordinal.{0}} (pρ : 0 < ρ) (ρσ : ρ ≤ σ) :
    R1 (μ+ρ) (μ+σ) ↔ R1 ρ σ := by
  classical
  have pσ : 0 < σ := pρ.trans_le ρσ
  constructor
  · intro r
    refine R1_of_copies ρσ fun T hT => ?_
    obtain ⟨f,k⟩ := R1_copy' r (insert μ (T.image (μ + ·))) (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact lt_add_of_pos_right _ pσ
      · obtain ⟨τ,h,rfl⟩ := Finset.mem_image.mp hz
        exact (add_lt_add_iff_left μ).mpr (hT τ h))
    exact ⟨_,(copy_down M pρ ρσ hT k).1⟩
  · intro r
    refine R1_of_copies ((add_le_add_iff_left μ).mpr ρσ) fun F hF => ?_
    let T := (F.filter (μ < ·)).image (· - μ)
    have mT : ∀ z ∈ F, μ < z → z - μ ∈ T := fun z hz l =>
      Finset.mem_image_of_mem (· - μ) (Finset.mem_filter.mpr ⟨hz,l⟩)
    obtain ⟨f,k,k'⟩ := R1_copy r T (by
      intro τ h
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hz,l⟩ := Finset.mem_filter.mp hz
      exact sub_lt' l.le (hF z hz)) 0 pρ
    refine ⟨_,copy_up_to M W pρ ρσ hF mT k fun τ h p => ?_⟩
    rcases lt_or_ge τ ρ with l|l
    · rwa [k.2.1 τ h l]
    · exact k' τ h l

theorem moves_two_to (M : Moves μ σ) (W : WallTo μ (μ+σ)) {ρ : Ordinal.{0}} (pρ : 0 < ρ) (ρσ : ρ < σ) :
    R2 (μ+ρ) (μ+σ) ↔ R2 ρ σ := by
  classical
  have pσ : 0 < σ := pρ.trans ρσ
  have lt : μ + ρ < μ + σ := (add_lt_add_iff_left μ).mpr ρσ
  have one {x : Ordinal.{0}} (p : 0 < x) (l : x ≤ σ) := moves_one_to M W p l
  constructor
  · intro r
    refine R2_of_maps ρσ.le pρ (fun T hT => ?_) fun X Y S₁ S₂ hX hY hXY s₁ s₂ c => ?_
    · obtain ⟨f,k,k'⟩ := R2_copy r (insert μ (T.image (μ + ·))) (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact lt_add_of_pos_right _ pσ
        · obtain ⟨τ,h,rfl⟩ := Finset.mem_image.mp hz
          exact (add_lt_add_iff_left μ).mpr (hT τ h)) μ (lt_add_of_pos_right _ pρ)
      refine ⟨_,(copy_down M pρ ρσ.le hT k).1,fun τ h l q => ?_⟩
      have m : μ + τ ∈ insert μ (T.image (μ + ·)) := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
      have l' := (add_le_add_iff_left μ).mpr l
      have a := k'.2 _ m l' ((one (pρ.trans_le l) (hT τ h).le).mpr q)
      have := (M.down (k'.1 _ m l') (lt_add_of_pos_right _ pρ) (by rwa [Ordinal.add_sub_cancel])).1 a
      rwa [Ordinal.add_sub_cancel] at this
    · let S₁' : Ordinal.{0} → Ordinal.{0} → Prop := fun z w => S₁ (z-μ) (w-μ)
      let S₂' : Ordinal.{0} → Ordinal.{0} → Prop := fun z w => S₂ (z-μ) (w-μ)
      have un {A B : Finset Ordinal.{0}} : A.image (μ + ·) ∪ B.image (μ + ·) = (A ∪ B).image (μ + ·) :=
        (Finset.image_union _ _).symm
      have C : Cof (μ+ρ) (X.image (μ + ·)) (Y.image (μ + ·)) S₁' S₂' := by
        intro ξ hξ
        have q : ξ - μ < ρ := by
          rcases lt_or_ge ξ μ with l|l
          · rwa [Ordinal.sub_eq_zero_iff_le.mpr l.le]
          · exact sub_lt' l hξ
        obtain ⟨g,g₁,g₂,g₃,g₄⟩ := c _ q
        have gb {x} (hx : x ∈ X ∪ Y) : g x < σ := by
          rcases Finset.mem_union.mp hx with h|h
          · rw [g₁ x h]; exact (hX x h).trans ρσ
          · exact (g₂ x h).2.trans ρσ
        refine ⟨fun z => μ + g (z-μ),?_,?_,?_,?_⟩
        · intro z hz
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
          change μ + g (μ + x - μ) = μ + x
          rw [Ordinal.add_sub_cancel,g₁ x hx]
        · intro z hz
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
          change ξ < μ + g (μ + y - μ) ∧ μ + g (μ + y - μ) < μ + ρ
          rw [Ordinal.add_sub_cancel]
          exact ⟨(Ordinal.le_add_sub ξ μ).trans_lt ((add_lt_add_iff_left μ).mpr (g₂ y hy).1),
            (add_lt_add_iff_left μ).mpr (g₂ y hy).2⟩
        · rw [un]
          intro z hz w hw l
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
          change μ + g (μ + x - μ) < μ + g (μ + y - μ)
          rw [Ordinal.add_sub_cancel,Ordinal.add_sub_cancel]
          exact (add_lt_add_iff_left μ).mpr (g₃ x hx y hy ((add_lt_add_iff_left μ).mp l))
        · rw [un]
          intro z hz w hw
          obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
          change (S₁ (μ + x - μ) (μ + y - μ) → R1 (μ + g (μ + x - μ)) (μ + g (μ + y - μ))) ∧
            (S₂ (μ + x - μ) (μ + y - μ) → R2 (μ + g (μ + x - μ)) (μ + g (μ + y - μ)))
          rw [Ordinal.add_sub_cancel,Ordinal.add_sub_cancel]
          exact ⟨fun h => M.up1 (gb hy) ((g₄ x hx y hy).1 h),fun h => M.up2 (gb hy) ((g₄ x hx y hy).2 h)⟩
      have D := R2_maps r (by
        intro z hz
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
        exact (add_lt_add_iff_left μ).mpr (hX x hx)) (by
        intro z hz w hw
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
        exact (add_lt_add_iff_left μ).mpr (hXY x hx y hy)) (pρ.trans_le (le_add_self)) C
      intro ξ hξ
      obtain ⟨g,g₁,g₂,g₃,g₄⟩ := D (μ+ξ) ((add_lt_add_iff_left μ).mpr hξ)
      rw [un] at g₃ g₄
      have mX {x} (h : x ∈ X) : g (μ+x) = μ+x := g₁ _ (Finset.mem_image_of_mem _ h)
      have mY {y} (h : y ∈ Y) := g₂ _ (Finset.mem_image_of_mem (μ + ·) h)
      have ge {x} (h : x ∈ X ∪ Y) : μ ≤ g (μ+x) := by
        rcases Finset.mem_union.mp h with h|h
        · rw [mX h]; exact le_self_add
        · exact le_self_add.trans (mY h).1.le
      have gt {x} (h : x ∈ X ∪ Y) (p : 0 < x) : μ < g (μ+x) := by
        rcases Finset.mem_union.mp h with h|h
        · rw [mX h]; exact lt_add_of_pos_right _ p
        · exact le_self_add.trans_lt (mY h).1
      have lt' {x} (h : x ∈ X ∪ Y) : g (μ+x) - μ < σ := by
        refine sub_lt' (ge h) ?_
        rcases Finset.mem_union.mp h with h|h
        · rw [mX h]; exact (add_lt_add_iff_left μ).mpr ((hX x h).trans ρσ)
        · exact (mY h).2
      refine ⟨fun x => g (μ+x) - μ,?_,?_,?_,?_⟩
      · intro x h; change g (μ+x) - μ = x; rw [mX h,Ordinal.add_sub_cancel]
      · intro y h
        refine ⟨?_,lt' (Finset.mem_union_right _ h)⟩
        have := sub_lt_sub' (μ := μ) le_self_add (mY h).1
        rwa [Ordinal.add_sub_cancel] at this
      · exact fun x hx y hy l => sub_lt_sub' (ge hx) (g₃ _ (Finset.mem_image_of_mem _ hx) _
          (Finset.mem_image_of_mem _ hy) ((add_lt_add_iff_left μ).mpr l))
      · intro x hx y hy
        have G := g₄ _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)
        simp only [S₁',S₂',Ordinal.add_sub_cancel] at G
        constructor
        · intro s
          rcases (R1_le (s₁ x y s)).lt_or_eq with l|rfl
          swap
          · exact R1_refl _
          rcases zero_or x with p|rfl
          · exact (M.down (gt hx p) (gt hy (p.trans l)) (lt' hy)).1 (G.1 s)
          · exact (zero_free l (s₁ _ _ s)).elim
        · intro s
          rcases (R2_le (s₂ x y s)).lt_or_eq with l|rfl
          swap
          · exact R2_refl _
          rcases zero_or x with p|rfl
          · exact (M.down (gt hx p) (gt hy (p.trans l)) (lt' hy)).2 (G.2 s)
          · exact (zero_free l (R2_R1 (s₂ _ _ s))).elim
  · intro r
    refine R2_of_maps lt.le (lt_add_of_pos_right μ pρ) (fun F hF => ?_) fun X Y S₁ S₂ hX hY hXY s₁ s₂ c => ?_
    · let T := (F.filter (μ < ·)).image (· - μ)
      have mT : ∀ z ∈ F, μ < z → z - μ ∈ T := fun z hz l =>
        Finset.mem_image_of_mem (· - μ) (Finset.mem_filter.mpr ⟨hz,l⟩)
      obtain ⟨f,k,k',k''⟩ := R2_copy r T (by
        intro τ h
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hz,l⟩ := Finset.mem_filter.mp hz
        exact sub_lt' l.le (hF z hz)) 0 pρ
      refine ⟨_,copy_up_to M W pρ ρσ.le hF mT k fun τ h p => ?_,fun z hz l q => ?_⟩
      · rcases lt_or_ge τ ρ with l|l
        · rwa [k.2.1 τ h l]
        · exact k' τ h l
      · have l' : μ < z := (lt_add_of_pos_right μ pρ).trans_le l
        have e := add_split l'.le
        rw [lift_high l']
        refine M.up1 ρσ (k'' _ (mT z hz l') ?_ ?_)
        · rw [← e] at l; exact (add_le_add_iff_left μ).mp l
        · refine (one (sub_pos' l') (sub_lt' l'.le (hF z hz)).le).mp ?_
          rwa [e]
    · let X' := (X.filter (μ < ·)).image (· - μ)
      let Y' := Y.image (· - μ)
      have iX {x} (h : x ∈ X) (l : μ < x) : x - μ ∈ X' :=
        Finset.mem_image_of_mem (· - μ) (Finset.mem_filter.mpr ⟨h,l⟩)
      have iY {y} (h : y ∈ Y) : y - μ ∈ Y' := Finset.mem_image_of_mem (· - μ) h
      have oX {x} (h : x ∈ X') : μ + x ∈ X ∧ 0 < x := by
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hz,l⟩ := Finset.mem_filter.mp hz
        exact ⟨by rw [add_split l.le]; exact hz,sub_pos' l⟩
      have oY {y} (h : y ∈ Y') : μ + y ∈ Y ∧ 0 < y := by
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
        exact ⟨by rw [add_split (hY z hz).1.le]; exact hz,sub_pos' (hY z hz).1⟩
      have o {x} (h : x ∈ X' ∪ Y') : μ + x ∈ X ∪ Y := by
        rcases Finset.mem_union.mp h with h|h
        · exact Finset.mem_union_left _ (oX h).1
        · exact Finset.mem_union_right _ (oY h).1
      have i {x} (h : x ∈ X ∪ Y) (l : μ < x) : x - μ ∈ X' ∪ Y' := by
        rcases Finset.mem_union.mp h with h|h
        · exact Finset.mem_union_left _ (iX h l)
        · exact Finset.mem_union_right _ (iY h)
      have C : Cof ρ X' Y' (fun z w => S₁ (μ+z) (μ+w)) (fun z w => S₂ (μ+z) (μ+w)) := by
        intro ξ hξ
        obtain ⟨g,g₁,g₂,g₃,g₄⟩ := c (μ+ξ) ((add_lt_add_iff_left μ).mpr hξ)
        have gt {x} (h : x ∈ X' ∪ Y') : μ < g (μ+x) := by
          rcases Finset.mem_union.mp h with h|h
          · rw [g₁ _ (oX h).1]; exact lt_add_of_pos_right _ (oX h).2
          · exact le_self_add.trans_lt (g₂ _ (oY h).1).1
        have lt' {x} (h : x ∈ X' ∪ Y') : g (μ+x) - μ < ρ := by
          refine sub_lt' (gt h).le ?_
          rcases Finset.mem_union.mp h with h|h
          · rw [g₁ _ (oX h).1]; exact hX _ (oX h).1
          · exact (g₂ _ (oY h).1).2
        refine ⟨fun x => g (μ+x) - μ,?_,?_,?_,?_⟩
        · intro x h; change g (μ+x) - μ = x; rw [g₁ _ (oX h).1,Ordinal.add_sub_cancel]
        · intro y h
          refine ⟨?_,lt' (Finset.mem_union_right _ h)⟩
          have := sub_lt_sub' (μ := μ) le_self_add (g₂ _ (oY h).1).1
          rwa [Ordinal.add_sub_cancel] at this
        · exact fun x hx y hy l => sub_lt_sub' (gt hx).le (g₃ _ (o hx) _ (o hy) ((add_lt_add_iff_left μ).mpr l))
        · intro x hx y hy
          have d := M.down (gt hx) (gt hy) ((lt' hy).trans ρσ)
          exact ⟨fun s => d.1 ((g₄ _ (o hx) _ (o hy)).1 s),fun s => d.2 ((g₄ _ (o hx) _ (o hy)).2 s)⟩
      have D := R2_maps r (by
        intro x h
        have := hX _ (oX h).1
        exact (add_lt_add_iff_left μ).mp this) (by
        intro x hx y hy
        exact (add_lt_add_iff_left μ).mp (hXY _ (oX hx).1 _ (oY hy).1)) pρ C
      have lim : ∀ d < μ + ρ, d + 1 < μ + ρ := by
        intro d hd
        have q : d - μ < ρ := by
          rcases lt_or_ge d μ with l|l
          · rwa [Ordinal.sub_eq_zero_iff_le.mpr l.le]
          · exact sub_lt' l hd
        obtain ⟨e,e₁,e₂,-⟩ := linked ρσ r _ q
        refine (Order.add_one_le_of_lt ((Ordinal.le_add_sub d μ).trans_lt ((add_lt_add_iff_left μ).mpr e₁))).trans_lt ?_
        exact (add_lt_add_iff_left μ).mpr e₂
      -- a relation of a low point to a point of Y holds to all points up to μ + σ
      have low {z w} (hz : z ∈ X) (l : z ≤ μ) (hw : w ∈ Y) (s : S₁ z w) : R1 z (μ+σ) := by
        refine R1_trans (R1_limit (l.trans_lt (lt_add_of_pos_right _ pρ)) lim fun v hv zv => ?_) ((one pρ ρσ.le).mpr (R2_R1 r))
        obtain ⟨g,g₁,g₂,-,g₄⟩ := c v hv
        have q := (g₄ z (Finset.mem_union_left _ hz) w (Finset.mem_union_right _ hw)).1 s
        rw [g₁ z hz] at q
        exact R1_between q zv (g₂ w hw).1.le
      intro ξ hξ
      have q : ξ - μ < σ := by
        rcases lt_or_ge ξ μ with l|l
        · rwa [Ordinal.sub_eq_zero_iff_le.mpr l.le]
        · exact sub_lt' l hξ
      obtain ⟨g,g₁,g₂,g₃,g₄⟩ := D _ q
      have gX {x} (h : x ∈ X) : lift μ g x = x := by
        rcases le_or_gt x μ with l|l
        · exact lift_low l
        · rw [lift_high l,g₁ _ (iX h l),add_split l.le]
      have gY {y} (h : y ∈ Y) : ξ < lift μ g y ∧ lift μ g y < μ + σ := by
        rw [lift_high (hY y h).1]
        exact ⟨(Ordinal.le_add_sub ξ μ).trans_lt ((add_lt_add_iff_left μ).mpr (g₂ _ (iY h)).1),
          (add_lt_add_iff_left μ).mpr (g₂ _ (iY h)).2⟩
      have gp {x} (h : x ∈ X ∪ Y) (l : μ < x) : 0 < g (x-μ) ∧ g (x-μ) < σ := by
        rcases Finset.mem_union.mp h with h|h
        · rw [g₁ _ (iX h l)]; exact ⟨sub_pos' l,(sub_lt' l.le (hX x h)).trans ρσ⟩
        · exact ⟨(bot_le : (0 : Ordinal.{0}) ≤ ξ - μ).trans_lt (g₂ _ (iY h)).1,(g₂ _ (iY h)).2⟩
      have inX {x} (h : x ∈ X ∪ Y) (l : x ≤ μ) : x ∈ X :=
        (Finset.mem_union.mp h).resolve_right fun k => absurd (hY x k).1 (not_lt.mpr l)
      refine ⟨lift μ g,fun x => gX,fun y => gY,?_,?_⟩
      · intro x hx y hy l
        rcases le_or_gt y μ with ly|ly
        · rwa [lift_low ly,lift_low (l.le.trans ly)]
        · rcases le_or_gt x μ with lx|lx
          · rw [lift_low lx,lift_high ly]; exact lx.trans_lt (lt_add_of_pos_right _ (gp hy ly).1)
          · rw [lift_high lx,lift_high ly]
            exact (add_lt_add_iff_left μ).mpr (g₃ _ (i hx lx) _ (i hy ly) (sub_lt_sub' lx.le l))
      · intro x hx y hy
        constructor
        · intro s
          have xy := R1_le (s₁ x y s)
          rcases le_or_gt x μ with lx|lx
          · have hx' := inX hx lx
            rw [gX hx']
            rcases Finset.mem_union.mp hy with h|h
            · rw [gX h]; exact s₁ x y s
            · refine R1_between (low hx' lx h s) ?_ (gY h).2.le
              rw [lift_high (hY y h).1]; exact lx.trans le_self_add
          · have ly := lx.trans_le xy
            rw [lift_high lx,lift_high ly]
            refine M.up1 (gp hy ly).2 ((g₄ _ (i hx lx) _ (i hy ly)).1 ?_)
            change S₁ (μ + (x-μ)) (μ + (y-μ))
            rwa [add_split lx.le,add_split ly.le]
        · intro s
          have xy := R2_le (s₂ x y s)
          rcases le_or_gt x μ with lx|lx
          · rcases le_or_gt y μ with ly|ly
            · rw [lift_low lx,lift_low ly]; exact s₂ x y s
            · exact (W x lx y ly ((Finset.mem_union.mp hy).elim (fun h => (hX y h).trans lt)
                fun h => (hY y h).2.trans lt) (s₂ x y s)).elim
          · have ly := lx.trans_le xy
            rw [lift_high lx,lift_high ly]
            refine M.up2 (gp hy ly).2 ((g₄ _ (i hx lx) _ (i hy ly)).2 ?_)
            change S₂ (μ + (x-μ)) (μ + (y-μ))
            rwa [add_split lx.le,add_split ly.le]

/-- **Moving up by μ preserves and reflects both relations up to l**, if no R₂-pair goes from a point up to μ to a point between μ and l. -/
theorem move_below {l : Ordinal.{0}} (W : WallTo μ l) {x y : Ordinal.{0}} (p : 0 < x) (xy : x ≤ y) (h : μ + y ≤ l) :
    (R1 (μ+x) (μ+y) ↔ R1 x y) ∧ (R2 (μ+x) (μ+y) ↔ R2 x y) := by
  have all : ∀ σ, (∀ y < σ, μ + y ≤ l) → Moves μ σ := by
    intro σ
    induction σ using WellFoundedLT.induction with
    | ind σ ih =>
      intro hσ y hy x p xy
      have M := ih y hy fun z hz => hσ z (hz.trans hy)
      have W' : WallTo μ (μ+y) := fun z hz w hw k => W z hz w hw (k.trans_le (hσ y hy))
      refine ⟨moves_one_to M W' p xy,?_⟩
      rcases xy.lt_or_eq with k|rfl
      · exact moves_two_to M W' p k
      · exact iff_of_true (R2_refl _) (R2_refl _)
  exact all (y+1) (fun z hz => ((add_le_add_iff_left μ).mpr (Order.lt_add_one_iff.mp hz)).trans h) y
    (Order.lt_add_one_iff.mpr le_rfl) x p xy

end

end Chain

end LogicUnity.CrossRepo.MainTrack
