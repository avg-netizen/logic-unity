import LogicUnity.CrossRepo.RoadCrossRootMainTrackExtFive

/-!
# Moving a block up, for both relations

* `Cof a X Y S₁ S₂`: above each bound there are copies of Y below a that extend the identity of X and carry S₁, S₂ to
  R₁, R₂. `R2_maps`, `R2_of_maps`: the second clause of R₂ in this form.
* `Wall μ`: no pair in the relation R₂ goes from a point up to μ to a point above μ.
* `move_iff`: **above a wall, x ↦ μ + x is an embedding of the positive ordinals for both relations.**
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open Alexander313.Carlson Ordinal

namespace Chain

/-! ### The second clause of R₂ with maps -/

/-- Copies of Y below a, above each bound, that extend the identity of X. -/
def Cof (a : Ordinal.{0}) (X Y : Finset Ordinal.{0}) (S₁ S₂ : Ordinal.{0} → Ordinal.{0} → Prop) : Prop :=
  ∀ ξ < a, ∃ g : Ordinal.{0} → Ordinal.{0}, (∀ x ∈ X, g x = x) ∧ (∀ y ∈ Y, ξ < g y ∧ g y < a) ∧
    (∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, x < y → g x < g y) ∧
    ∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, (S₁ x y → R1 (g x) (g y)) ∧ (S₂ x y → R2 (g x) (g y))

/-- Two finite sets of the same size that begin with X are matched by a map that fixes X. -/
theorem match_sets {X Y Z : Finset Ordinal.{0}} (hY : ∀ x ∈ X, ∀ y ∈ Y, x < y) (hZ : ∀ x ∈ X, ∀ z ∈ Z, x < z)
    {n : ℕ} (c : (X ∪ Y).card = n) (d : (X ∪ Z).card = n) :
    ∃ g : Ordinal.{0} → Ordinal.{0}, (∀ x ∈ X, g x = x) ∧ (∀ y ∈ Y, g y ∈ Z) ∧
      (∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, x < y → g x < g y) ∧
      ∀ i, g ((X ∪ Y).orderEmbOfFin c i) = (X ∪ Z).orderEmbOfFin d i := by
  classical
  let e : (X ∪ Y : Finset _) ≃o (X ∪ Z : Finset _) :=
    ((X ∪ Y).orderIsoOfFin c).symm.trans ((X ∪ Z).orderIsoOfFin d)
  let g : Ordinal.{0} → Ordinal.{0} := fun z => if m : z ∈ X ∪ Y then (e ⟨z,m⟩).val else z
  have at' {z} (m : z ∈ X ∪ Y) : g z = (e ⟨z,m⟩).val := dif_pos m
  have mem {z} (m : z ∈ X ∪ Y) : g z ∈ X ∪ Z := by rw [at' m]; exact (e _).property
  have mono : ∀ x ∈ X ∪ Y, ∀ y ∈ X ∪ Y, x < y → g x < g y := by
    intro x hx y hy l
    rw [at' hx,at' hy]; exact e.strictMono (show (⟨x,hx⟩ : (X ∪ Y : Finset _)) < ⟨y,hy⟩ from l)
  have inj {x y} (hx : x ∈ X ∪ Y) (hy : y ∈ X ∪ Y) (q : g x = g y) : x = y := by
    rcases lt_trichotomy x y with l|l|l
    · exact absurd q (mono x hx y hy l).ne
    · exact l
    · exact absurd q (mono y hy x hx l).ne'
  have fix : ∀ x, x ∈ X → g x = x := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hx
      have hx' := Finset.mem_union_left Y hx
      rcases lt_trichotomy (g x) x with l|l|l
      · have k : g x ∈ X := (Finset.mem_union.mp (mem hx')).resolve_right fun h => absurd l (not_lt.mpr (hZ x hx _ h).le)
        exact inj (Finset.mem_union_left _ k) hx' (ih _ l k)
      · exact l
      · let y := e.symm ⟨x,Finset.mem_union_left Z hx⟩
        have q : g y.val = x := by rw [at' y.property]; simp [y]
        have l' : y.val < x := by
          by_contra t
          rcases (not_lt.mp t).lt_or_eq with t|t
          · exact absurd (l.trans (mono x hx' _ y.property t)) (by rw [q]; exact lt_irrefl _)
          · exact absurd (t ▸ q) l.ne'
        have k : y.val ∈ X := (Finset.mem_union.mp y.property).resolve_right fun h =>
          absurd l' (not_lt.mpr (hY x hx _ h).le)
        exact absurd ((ih _ l' k).symm.trans q) l'.ne
  refine ⟨g,fix,fun y hy => ?_,mono,fun i => ?_⟩
  · have hy' := Finset.mem_union_right X hy
    refine (Finset.mem_union.mp (mem hy')).resolve_left fun h => ?_
    have := inj (Finset.mem_union_left _ h) hy' (fix _ h)
    exact absurd (hY _ h y hy) (by rw [this]; exact lt_irrefl _)
  · rw [at' (Finset.orderEmbOfFin_mem _ c i)]
    have : (⟨(X ∪ Y).orderEmbOfFin c i,Finset.orderEmbOfFin_mem _ c i⟩ : (X ∪ Y : Finset _)) =
      (X ∪ Y).orderIsoOfFin c i := rfl
    simp only [e,OrderIso.trans_apply]
    rw [this,OrderIso.symm_apply_apply]
    rfl

section
variable {a b : Ordinal.{0}} {X Y : Finset Ordinal.{0}} {S₁ S₂ : Ordinal.{0} → Ordinal.{0} → Prop}

theorem R2_maps (h : R2 a b) (hX : ∀ x ∈ X, x < a) (hXY : ∀ x ∈ X, ∀ y ∈ Y, x < y) (p : 0 < a) (c : Cof a X Y S₁ S₂) :
    Cof b X Y S₁ S₂ := by
  classical
  let e := (X ∪ Y).orderEmbOfFin rfl
  have cof : CofinalCopies R1 R2 X (fun i j => S₁ (e i) (e j)) (fun i j => S₂ (e i) (e j)) a := by
    intro ξ hξ
    obtain ⟨g,g₁,g₂,g₃,g₄⟩ := c ξ hξ
    refine ⟨Y.image g,fun y hy => ?_,?_⟩
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy; exact g₂ z hz
    · have im : (X ∪ Y).image g = X ∪ Y.image g := by
        rw [Finset.image_union]
        congr 1
        ext z
        rw [Finset.mem_image]
        exact ⟨fun ⟨x,hx,q⟩ => by rw [← q,g₁ x hx]; exact hx,fun hz => ⟨z,hz,g₁ z hz⟩⟩
      have d : ((X ∪ Y).image g).card = (X ∪ Y).card := card_image_of_mono _ g g₃
      rw [← im]
      refine ⟨d,fun i j => ?_⟩
      rw [orderEmbOfFin_image _ g g₃ rfl d i,orderEmbOfFin_image _ g g₃ rfl d j]
      exact g₄ _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _)
  intro ξ hξ
  have pb : 0 < b := p.trans_le (R2_le h)
  obtain ⟨Z,hZ,d,k⟩ := R2_cofinal h X hX _ _ cof (max ξ (X.sup id)) (max_lt hξ ((Finset.sup_lt_iff pb).mpr
    fun x hx => (hX x hx).trans_le (R2_le h)))
  obtain ⟨g,g₁,g₂,g₃,g₄⟩ := match_sets hXY (fun x hx z hz =>
    (Finset.le_sup (f := id) hx).trans_lt ((le_max_right _ _).trans_lt (hZ z hz).1)) rfl d
  refine ⟨g,g₁,fun y hy => ⟨(le_max_left _ _).trans_lt (hZ _ (g₂ y hy)).1,(hZ _ (g₂ y hy)).2⟩,g₃,fun x hx y hy => ?_⟩
  have ex {x} (hx : x ∈ X ∪ Y) : ∃ i, e i = x := by
    have : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    exact this
  obtain ⟨i,rfl⟩ := ex hx
  obtain ⟨j,rfl⟩ := ex hy
  rw [g₄,g₄]
  exact k i j

/-- R₂ from linked copies and from the second clause in the form with maps; Y may be taken above a given bound. -/
theorem R2_of_maps (hab : a ≤ b) {β : Ordinal.{0}} (hβ : β < a)
    (linked : ∀ F : Finset Ordinal.{0}, (∀ z ∈ F, z < b) →
      ∃ f, CoveringCopy R1 R2 F f a ∧ ∀ z ∈ F, a ≤ z → R1 z b → R1 (f z) a)
    (cof : ∀ (X Y : Finset Ordinal.{0}) (S₁ S₂ : Ordinal.{0} → Ordinal.{0} → Prop), (∀ x ∈ X, x < a) →
      (∀ y ∈ Y, β < y ∧ y < a) → (∀ x ∈ X, ∀ y ∈ Y, x < y) → (∀ x y, S₁ x y → R1 x y) → (∀ x y, S₂ x y → R2 x y) →
      Cof a X Y S₁ S₂ → Cof b X Y S₁ S₂) : R2 a b := by
  classical
  refine R2_of_global hab linked fun X hX n P₁ P₂ c => ?_
  have p : 0 < a := (bot_le : (0 : Ordinal.{0}) ≤ β).trans_lt hβ
  have sX : X.sup id < a := (Finset.sup_lt_iff p).mpr hX
  have ab {Z : Finset Ordinal.{0}} {ζ : Ordinal.{0}} (h : ∀ z ∈ Z, max ζ (X.sup id) < z) : ∀ x ∈ X, ∀ z ∈ Z, x < z :=
    fun x hx z hz => (Finset.le_sup (f := id) hx).trans_lt ((le_max_right _ _).trans_lt (h z hz))
  obtain ⟨Y,hY,d,k⟩ := c (max β (X.sup id)) (max_lt hβ sX)
  let e := (X ∪ Y).orderEmbOfFin d
  let S₁ : Ordinal.{0} → Ordinal.{0} → Prop := fun x y => ∃ i j, e i = x ∧ e j = y ∧ P₁ i j
  let S₂ : Ordinal.{0} → Ordinal.{0} → Prop := fun x y => ∃ i j, e i = x ∧ e j = y ∧ P₂ i j
  have hXY := ab fun z hz => (hY z hz).1
  have C : Cof b X Y S₁ S₂ := by
    refine cof X Y S₁ S₂ hX (fun y hy => ⟨(le_max_left _ _).trans_lt (hY y hy).1,(hY y hy).2⟩) hXY ?_ ?_ ?_
    · rintro x y ⟨i,j,rfl,rfl,q⟩; exact (k i j).1 q
    · rintro x y ⟨i,j,rfl,rfl,q⟩; exact (k i j).2 q
    · intro ξ hξ
      obtain ⟨Z,hZ,d',k'⟩ := c (max ξ (X.sup id)) (max_lt hξ sX)
      obtain ⟨g,g₁,g₂,g₃,g₄⟩ := match_sets hXY (ab fun z hz => (hZ z hz).1) d d'
      refine ⟨g,g₁,fun y hy => ⟨(le_max_left _ _).trans_lt (hZ _ (g₂ y hy)).1,(hZ _ (g₂ y hy)).2⟩,g₃,
        fun x _ y _ => ⟨?_,?_⟩⟩
      · rintro ⟨i,j,rfl,rfl,q⟩; rw [g₄,g₄]; exact (k' i j).1 q
      · rintro ⟨i,j,rfl,rfl,q⟩; rw [g₄,g₄]; exact (k' i j).2 q
  intro ξ hξ
  obtain ⟨g,g₁,g₂,g₃,g₄⟩ := C ξ hξ
  refine ⟨Y.image g,fun y hy => ?_,?_⟩
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy; exact g₂ z hz
  · have im : (X ∪ Y).image g = X ∪ Y.image g := by
      rw [Finset.image_union]
      congr 1
      ext z
      rw [Finset.mem_image]
      exact ⟨fun ⟨x,hx,q⟩ => by rw [← q,g₁ x hx]; exact hx,fun hz => ⟨z,hz,g₁ z hz⟩⟩
    have d' : ((X ∪ Y).image g).card = n := (card_image_of_mono _ g g₃).trans d
    rw [← im]
    refine ⟨d',fun i j => ?_⟩
    rw [orderEmbOfFin_image _ g g₃ d d' i,orderEmbOfFin_image _ g g₃ d d' j]
    have q := g₄ _ (Finset.orderEmbOfFin_mem _ d i) _ (Finset.orderEmbOfFin_mem _ d j)
    exact ⟨fun h => q.1 ⟨i,j,rfl,rfl,h⟩,fun h => q.2 ⟨i,j,rfl,rfl,h⟩⟩

end

/-! ### Walls -/

/-- No pair in the relation R₂ goes from a point up to μ to a point above μ. -/
def Wall (μ : Ordinal.{0}) : Prop := ∀ z ≤ μ, ∀ w, μ < w → ¬ R2 z w

theorem wall_zero : Wall 0 := fun z hz w l r => by
  have e : z = 0 := le_antisymm hz bot_le
  subst e
  exact zero_free l (R2_R1 r)

theorem sub_pos' {μ z : Ordinal.{0}} (l : μ < z) : 0 < z - μ := by
  have := l
  rw [← add_split l.le] at this
  exact (lt_add_iff_pos_right μ).mp this

theorem sub_lt' {μ z ρ : Ordinal.{0}} (h : μ ≤ z) (l : z < μ + ρ) : z - μ < ρ := by
  rw [← add_split h] at l
  exact (add_lt_add_iff_left μ).mp l

theorem sub_lt_sub' {μ z w : Ordinal.{0}} (h : μ ≤ z) (l : z < w) : z - μ < w - μ :=
  sub_lt' h (by rwa [add_split (h.trans l.le)])

section
variable {μ : Ordinal.{0}}

/-- The statement of `move_iff` for upper points below σ. -/
def Moves (μ σ : Ordinal.{0}) : Prop := ∀ y < σ, ∀ x, 0 < x → x ≤ y →
  (R1 (μ+x) (μ+y) ↔ R1 x y) ∧ (R2 (μ+x) (μ+y) ↔ R2 x y)

variable {σ : Ordinal.{0}}

theorem Moves.up1 (M : Moves μ σ) {x y : Ordinal.{0}} (h : y < σ) (r : R1 x y) : R1 (μ+x) (μ+y) := by
  rcases zero_or x with p|rfl
  · exact (M y h x p (R1_le r)).1.mpr r
  · rcases zero_or y with q|rfl
    · exact (zero_free q r).elim
    · exact R1_refl _

theorem Moves.up2 (M : Moves μ σ) {x y : Ordinal.{0}} (h : y < σ) (r : R2 x y) : R2 (μ+x) (μ+y) := by
  rcases zero_or x with p|rfl
  · exact (M y h x p (R2_le r)).2.mpr r
  · rcases zero_or y with q|rfl
    · exact (zero_free q (R2_R1 r)).elim
    · exact R2_refl _

theorem Moves.down (M : Moves μ σ) {z w : Ordinal.{0}} (hz : μ < z) (hw : μ < w) (h : w - μ < σ) :
    (R1 z w → R1 (z-μ) (w-μ)) ∧ (R2 z w → R2 (z-μ) (w-μ)) := by
  have k (l : z ≤ w) : z - μ ≤ w - μ := by
    rcases l.lt_or_eq with l|rfl
    · exact (sub_lt_sub' hz.le l).le
    · exact le_rfl
  constructor <;> intro r
  · have m := M _ h _ (sub_pos' hz) (k (R1_le r))
    rw [add_split hz.le,add_split hw.le] at m
    exact m.1.mp r
  · have m := M _ h _ (sub_pos' hz) (k (R2_le r))
    rw [add_split hz.le,add_split hw.le] at m
    exact m.2.mp r

/-- A copy below μ + ρ, moved down. -/
theorem copy_down (M : Moves μ σ) {ρ : Ordinal.{0}} (pρ : 0 < ρ) (ρσ : ρ ≤ σ) {T : Finset Ordinal.{0}}
    (hT : ∀ τ ∈ T, τ < σ) {f : Ordinal.{0} → Ordinal.{0}}
    (k : CoveringCopy R1 R2 (insert μ (T.image (μ + ·))) f (μ+ρ)) :
    CoveringCopy R1 R2 T (fun τ => f (μ+τ) - μ) ρ ∧ ∀ τ ∈ T, μ ≤ f (μ+τ) := by
  classical
  obtain ⟨k₁,k₂,k₃,k₄,k₅⟩ := k
  have mF : μ ∈ insert μ (T.image (μ + ·)) := Finset.mem_insert_self _ _
  have mT {τ} (h : τ ∈ T) : μ + τ ∈ insert μ (T.image (μ + ·)) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ h)
  have fμ : f μ = μ := k₂ μ mF (lt_add_of_pos_right _ pρ)
  have gt {τ} (h : τ ∈ T) (p : 0 < τ) : μ < f (μ+τ) :=
    fμ.symm.le.trans_lt (k₃ μ mF _ (mT h) (lt_add_of_pos_right _ p))
  have ge {τ} (h : τ ∈ T) : μ ≤ f (μ+τ) := by
    rcases zero_or τ with p|p
    · exact (gt h p).le
    · rw [p,add_zero,fμ]
  have lt {τ} (h : τ ∈ T) : f (μ+τ) - μ < ρ := sub_lt' (ge h) (k₁ _ (mT h))
  refine ⟨⟨fun τ h => lt h,?_,?_,?_,?_⟩,fun τ h => ge h⟩
  · intro τ h l
    have := k₂ _ (mT h) ((add_lt_add_iff_left μ).mpr l)
    change f (μ+τ) - μ = τ
    rw [this,Ordinal.add_sub_cancel]
  · exact fun τ h υ h' l => sub_lt_sub' (ge h) (k₃ _ (mT h) _ (mT h') ((add_lt_add_iff_left μ).mpr l))
  · intro τ h υ h' q
    rcases (R1_le q).lt_or_eq with l|rfl
    swap
    · exact R1_refl _
    rcases zero_or τ with p|rfl
    · exact (M.down (gt h p) (gt h' (p.trans l)) ((lt h').trans_le ρσ)).1 (k₄ _ (mT h) _ (mT h') (M.up1 (hT υ h') q))
    · exact (zero_free l q).elim
  · intro τ h υ h' q
    rcases (R2_le q).lt_or_eq with l|rfl
    swap
    · exact R2_refl _
    rcases zero_or τ with p|rfl
    · exact (M.down (gt h p) (gt h' (p.trans l)) ((lt h').trans_le ρσ)).2 (k₅ _ (mT h) _ (mT h') (M.up2 (hT υ h') q))
    · exact (zero_free l (R2_R1 q)).elim

open Classical in
/-- z up to μ stays, μ + τ goes to μ + f(τ). -/
noncomputable def lift (μ : Ordinal.{0}) (f : Ordinal.{0} → Ordinal.{0}) (z : Ordinal.{0}) : Ordinal.{0} :=
  if z ≤ μ then z else μ + f (z - μ)

theorem lift_low {f : Ordinal.{0} → Ordinal.{0}} {z : Ordinal.{0}} (l : z ≤ μ) : lift μ f z = z := if_pos l
theorem lift_high {f : Ordinal.{0} → Ordinal.{0}} {z : Ordinal.{0}} (l : μ < z) : lift μ f z = μ + f (z - μ) :=
  if_neg (not_le.mpr l)

/-- A copy below ρ, moved up. -/
theorem copy_up (M : Moves μ σ) (W : Wall μ) {ρ : Ordinal.{0}} (pρ : 0 < ρ) (ρσ : ρ ≤ σ) {F T : Finset Ordinal.{0}}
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
      · exact (W z lz w lw q).elim
      · rw [lift_high lz,lift_high lw]
        exact M.up2 ((k₁ _ (mT w hw lw)).trans_le ρσ) (k₅ _ (mT z hz lz) _ (mT w hw lw)
          ((M.down lz lw (sub_lt' lw.le (hF w hw))).2 q))

theorem moves_one (M : Moves μ σ) (W : Wall μ) {ρ : Ordinal.{0}} (pρ : 0 < ρ) (ρσ : ρ ≤ σ) :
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
    refine ⟨_,copy_up M W pρ ρσ hF mT k fun τ h p => ?_⟩
    rcases lt_or_ge τ ρ with l|l
    · rwa [k.2.1 τ h l]
    · exact k' τ h l

theorem moves_two (M : Moves μ σ) (W : Wall μ) {ρ : Ordinal.{0}} (pρ : 0 < ρ) (ρσ : ρ < σ) :
    R2 (μ+ρ) (μ+σ) ↔ R2 ρ σ := by
  classical
  have pσ : 0 < σ := pρ.trans ρσ
  have lt : μ + ρ < μ + σ := (add_lt_add_iff_left μ).mpr ρσ
  have one {x : Ordinal.{0}} (p : 0 < x) (l : x ≤ σ) := moves_one M W p l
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
      refine ⟨_,copy_up M W pρ ρσ.le hF mT k fun τ h p => ?_,fun z hz l q => ?_⟩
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
            · exact (W x lx y ly (s₂ x y s)).elim
          · have ly := lx.trans_le xy
            rw [lift_high lx,lift_high ly]
            refine M.up2 (gp hy ly).2 ((g₄ _ (i hx lx) _ (i hy ly)).2 ?_)
            change S₂ (μ + (x-μ)) (μ + (y-μ))
            rwa [add_split lx.le,add_split ly.le]

/-- **Above a wall, moving up by μ preserves and reflects both relations.** -/
theorem move_iff (W : Wall μ) {x y : Ordinal.{0}} (p : 0 < x) (l : x ≤ y) :
    (R1 (μ+x) (μ+y) ↔ R1 x y) ∧ (R2 (μ+x) (μ+y) ↔ R2 x y) := by
  have all : ∀ σ, Moves μ σ := by
    intro σ
    induction σ using WellFoundedLT.induction with
    | ind σ ih =>
      intro y hy x p l
      refine ⟨moves_one (ih y hy) W p l,?_⟩
      rcases l.lt_or_eq with l|rfl
      · exact moves_two (ih y hy) W p l
      · exact iff_of_true (R2_refl _) (R2_refl _)
  exact all (y+1) y (Order.lt_add_one_iff.mpr le_rfl) x p l

end

end Chain

end LogicUnity.CrossRepo.MainTrack
