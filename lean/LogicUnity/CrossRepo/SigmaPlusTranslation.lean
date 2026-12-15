import LogicUnity.CrossRepo.SigmaPlusOverlapExist
import LogicUnity.CrossRepo.SigmaPlusDiagramOverlap

/-! # Σ₁⁺ suitable facts are never translations: strict spacing in D⁺

A high overlap `f` (fixes below `a`, `a ↦ e`, `e ↦ c`) pulls its own cap row
`[a, e, c]/1` back four times (`extension_of_overlap`) and finds points
`y₁ < y₂ < y₃ < y₄ < a` with `[y₂, a, e]/1` and `[y₁, y₃, y₄]/1`. The low
map of `[y₂, a, e]/1` carries `[y₁, y₃, y₄]/1` to a step-one row
`[y, v, w]/1` that **straddles** the head: `y < a < v < w < e`
(`straddle_of_overlap`). Its image `[y, f v, f w]/1` must satisfy the
step-one spacing law `x₁ + (x₁ - x₀) ≤ x₂` (`stepOne_spacing`), which
forces `f w` beyond `e + (e - y)`. Hence:

* `overlap_strict_spacing`, `suitable_strict_spacing`: `e + (e - y) < c`
  for some `y` in any interval `(p, a)`; in particular the spacing law of
  `SigmaPlusOverlapExist` is **strict**: `e + (e - a) < c`.
* `suitable_spacing_omega`: with `ω^(ω+1) ∣ a`, even
  `e + (ω^(ω+1) + (e - a)) < c`.
* `translation_not_posMap`: no high Σ₁⁺ map of D⁺ fixes `[0,a)` and sends
  `a + ξ ↦ e + ξ` on `[a, e]`, for any `a < e` and any cap.
* `overlap_discontinuous`: every overlap map (so every suitable fact) has a
  limit point `x` with `a < x < e` at which it is not continuous; via
  `le_shift_of_cont` (continuity on `(b, t]` bounds `f (b + ξ)` by
  `f b + ξ`). So the remark of A-R1014 ("continuous limit answers force the
  translation") cannot produce a suitable fact. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram
namespace Translation

open ReflectionCompletion Ordinal Order Exist

/-! ## Spacing of step-one rows -/

/-- **Step-one spacing.** A three-entry step-one fact `[x₀, x₁, x₂]/1` has
`x₁ + (x₁ - x₀) ≤ x₂`. -/
theorem stepOne_spacing {x₀ x₁ x₂ : Ordinal.{0}} (A : Fact [x₀, x₁, x₂] 1) :
    x₁ + (x₁ - x₀) ≤ x₂ := by
  obtain ⟨a, e, c, hd, hc, he, ae, _, _, _, f, pins⟩ := fact_unpack A
  have aa : x₀ = a := Option.some.inj hd
  have ee : x₁ = e := Option.some.inj he
  have cc : x₂ = c := Option.some.inj hc
  subst aa ee cc
  have m0 : (f.fn ⟨x₀, ae⟩).val = x₁ := pins.row 0 _ _ rfl rfl
  have h : x₀ + (x₁ - x₀) ≤ x₁ := (Ordinal.add_sub_cancel_of_le ae).le
  have key := shift_le f.mono ae (x₁ - x₀) h
  have top : (⟨x₀ + (x₁ - x₀), h⟩ : Point x₁) = ⟨x₁, show x₁ ≤ x₁ from le_rfl⟩ :=
    Subtype.ext (Ordinal.add_sub_cancel_of_le ae)
  rw [top, pins.cap, m0] at key
  exact key

/-! ## The straddling row -/

section Overlap

variable {a e c : Ordinal.{0}}

theorem head_pos (ae : a < e) (f : Map Fact e c true)
    (hit : (f.fn ⟨a, ae.le⟩).val = e) : 0 < a := by
  apply pos_iff_ne_zero.mpr
  rintro rfl
  have z := map_zero f
  rw [hit] at z
  exact (ne_of_gt ae) z

/-- **A step-one row straddling the head.** Below any `p < a` there are
`y < a < v < w < e` with `[y, v, w]/1`. -/
theorem straddle_of_overlap (ae : a < e) (ec : e < c) (f : Map Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a, ae.le⟩).val = e) (cap : (f.fn ⟨e, Set.self_mem_Iic⟩).val = c)
    {p : Ordinal.{0}} (pa : p < a) :
    ∃ y v w, p < y ∧ y < a ∧ a < v ∧ v < w ∧ w < e ∧ Fact [y, v, w] 1 := by
  classical
  have X := extension_of_overlap ae ec f fixed hit cap
  obtain ⟨y₁, py₁, y₁a, -, m₁, -, -⟩ := X p pa ∅ (by simp) (by simp)
  obtain ⟨y₂, y₁y₂, y₂a, -, m₂, -, -⟩ := X y₁ y₁a {y₁} (by simpa using y₁a) (by simpa using m₁)
  obtain ⟨y₃, y₂y₃, y₃a, -, m₃, t₃, -⟩ := X y₂ y₂a {y₁}
    (by simpa using y₁a) (by simpa using m₁)
  have t13 : Fact [y₁, y₃, a] 1 := t₃ y₁ (by simp)
  obtain ⟨y₄, y₃y₄, y₄a, -, -, -, r₄⟩ := X y₃ y₃a {y₁, y₃}
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
    (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
  have T : Fact [y₁, y₃, y₄] 1 := r₄ y₁ (by simp) y₃ (by simp) t13
  -- the low map of `[y₂, a, e]/1`
  have m₂' : Fact [y₂, a, e] 1 := m₂
  obtain ⟨a', e', c', hd, hc, he, a'e', _, _, _, g, pins⟩ := fact_unpack m₂'
  have aa : y₂ = a' := Option.some.inj hd
  have ee : a = e' := Option.some.inj he
  have cc : e = c' := Option.some.inj hc
  subst aa ee cc
  have g0 : (g.fn ⟨y₂, a'e'⟩).val = a := pins.row 0 _ _ rfl rfl
  have y13 : y₁ < y₃ := y₁y₂.trans y₂y₃
  have inside : ∀ x ∈ [y₁, y₃, y₄], x ≤ a := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact y₁a.le
    · exact y₃a.le
    · exact y₄a.le
  have vis : Vis Fact a ((1 : ℕ) != 1) [y₁, y₃, y₄] 1 := by
    refine ⟨T, Or.inl ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact y₁a
    · exact y₃a
    · exact y₄a
  have out := (fwd_ambient g [y₁, y₃, y₄] 1 inside vis).1
  have e1 : ext g y₁ = y₁ :=
    (ext_apply g ⟨y₁, y₁a.le⟩).trans (pins.fixed ⟨y₁, y₁a.le⟩ y₁y₂)
  have e3 : ext g y₃ = (g.fn ⟨y₃, y₃a.le⟩).val := ext_apply g ⟨y₃, y₃a.le⟩
  have e4 : ext g y₄ = (g.fn ⟨y₄, y₄a.le⟩).val := ext_apply g ⟨y₄, y₄a.le⟩
  simp only [List.map_cons, List.map_nil, e1, e3, e4] at out
  refine ⟨y₁, _, _, py₁, y₁a, ?_, ?_, ?_, out⟩
  · have := g.mono (show (⟨y₂, a'e'⟩ : Point a) < ⟨y₃, y₃a.le⟩ from y₂y₃)
    change (g.fn ⟨y₂, a'e'⟩).val < _ at this
    rwa [g0] at this
  · exact g.mono (show (⟨y₃, y₃a.le⟩ : Point a) < ⟨y₄, y₄a.le⟩ from y₃y₄)
  · have := g.mono (show (⟨y₄, y₄a.le⟩ : Point a) < ⟨a, Set.self_mem_Iic⟩ from y₄a)
    change _ < (g.fn ⟨a, Set.self_mem_Iic⟩).val at this
    rwa [pins.cap] at this

/-! ## Strict spacing -/

/-- `(e + η) - y = (e - y) + η` for `y ≤ e`. -/
theorem sub_shift {e y : Ordinal.{0}} (η : Ordinal.{0}) (ye : y ≤ e) :
    (e + η) - y = (e - y) + η := by
  have : y + ((e - y) + η) = e + η := by
    rw [← add_assoc, Ordinal.add_sub_cancel_of_le ye]
  rw [← this, Ordinal.add_sub_cancel]

/-- The straddling row, pushed forward: its image stretches past
`e + (e - y)`. Returned with the two image points for later use. -/
theorem image_row (ae : a < e) (ec : e < c) (f : Map Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a, ae.le⟩).val = e) (cap : (f.fn ⟨e, Set.self_mem_Iic⟩).val = c)
    {p : Ordinal.{0}} (pa : p < a) :
    ∃ y v w, ∃ hv : v ≤ e, ∃ hw : w ≤ e, p < y ∧ y < a ∧ a < v ∧ v < w ∧ w < e ∧
      e < (f.fn ⟨v, hv⟩).val ∧ (f.fn ⟨w, hw⟩).val < c ∧
      (f.fn ⟨v, hv⟩).val + ((f.fn ⟨v, hv⟩).val - y) ≤ (f.fn ⟨w, hw⟩).val := by
  obtain ⟨y, v, w, py, ya, av, vw, we, R⟩ := straddle_of_overlap ae ec f fixed hit cap pa
  have hv : v ≤ e := (vw.trans we).le
  have hw : w ≤ e := we.le
  have ye : y ≤ e := (ya.trans ae).le
  have vis : Vis Fact e true [y, v, w] 1 := ⟨R, Or.inr ⟨rfl, rfl⟩⟩
  have inside : ∀ x ∈ [y, v, w], x ≤ e := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ye
    · exact hv
    · exact hw
  have out := (fwd_ambient f [y, v, w] 1 inside vis).1
  have ey : ext f y = y := (ext_apply f ⟨y, ye⟩).trans (fixed ⟨y, ye⟩ ya)
  have ev : ext f v = (f.fn ⟨v, hv⟩).val := ext_apply f ⟨v, hv⟩
  have ew : ext f w = (f.fn ⟨w, hw⟩).val := ext_apply f ⟨w, hw⟩
  simp only [List.map_cons, List.map_nil, ey, ev, ew] at out
  refine ⟨y, v, w, hv, hw, py, ya, av, vw, we, ?_, ?_, stepOne_spacing out⟩
  · have := f.mono (show (⟨a, ae.le⟩ : Point e) < ⟨v, hv⟩ from av)
    change (f.fn ⟨a, ae.le⟩).val < _ at this
    rwa [hit] at this
  · have := f.mono (show (⟨w, hw⟩ : Point e) < ⟨e, Set.self_mem_Iic⟩ from we)
    change _ < (f.fn ⟨e, Set.self_mem_Iic⟩).val at this
    rwa [cap] at this

/-- If `e < V` and `y ≤ e`, then `e + (e - y) < V + (V - y)`. -/
theorem stretch_lt {e y V : Ordinal.{0}} (ye : y ≤ e) (eV : e < V) :
    e + (e - y) < V + (V - y) := by
  obtain ⟨η, rfl⟩ : ∃ η, V = e + η := ⟨V - e, (Ordinal.add_sub_cancel_of_le eV.le).symm⟩
  have η0 : 0 < η := by
    apply pos_iff_ne_zero.mpr
    rintro rfl
    simp at eV
  rw [sub_shift η ye, add_assoc]
  calc e + (e - y) < e + ((e - y) + η) :=
        (add_lt_add_iff_left e).mpr (lt_add_of_pos_right _ η0)
    _ ≤ e + (η + ((e - y) + η)) :=
        (add_le_add_iff_left e).mpr le_add_self

/-- **Strict spacing for overlaps.** Inside any `(p, a)` there is `y` with
`e + (e - y) < c`. -/
theorem overlap_strict_spacing (ae : a < e) (ec : e < c) (f : Map Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a, ae.le⟩).val = e) (cap : (f.fn ⟨e, Set.self_mem_Iic⟩).val = c)
    {p : Ordinal.{0}} (pa : p < a) :
    ∃ y, p < y ∧ y < a ∧ e + (e - y) < c := by
  obtain ⟨y, v, w, hv, hw, py, ya, -, -, -, eV, Wc, sp⟩ :=
    image_row ae ec f fixed hit cap pa
  exact ⟨y, py, ya, ((stretch_lt (ya.trans ae).le eV).trans_le sp).trans Wc⟩

theorem sub_anti {e y a : Ordinal.{0}} (ya : y ≤ a) : e - a ≤ e - y := by
  rw [Ordinal.sub_le]
  rcases le_total y e with ye | ey
  · calc e = y + (e - y) := (Ordinal.add_sub_cancel_of_le ye).symm
      _ ≤ a + (e - y) := add_le_add_left ya _
  · have : e - y = 0 := Ordinal.sub_eq_zero_iff_le.mpr ey
    rw [this, add_zero]
    exact ey.trans ya

/-- **The spacing law is strict**: `e + (e - a) < c` for every overlap. -/
theorem overlap_spacing_lt (ae : a < e) (ec : e < c) (f : Map Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a, ae.le⟩).val = e) (cap : (f.fn ⟨e, Set.self_mem_Iic⟩).val = c) :
    e + (e - a) < c := by
  obtain ⟨y, -, ya, h⟩ := overlap_strict_spacing ae ec f fixed hit cap (head_pos ae f hit)
  exact (add_le_add_iff_left e |>.mpr (sub_anti ya.le)).trans_lt h

/-! ## Translations are never Σ₁⁺ maps -/

/-- **No translation.** For `a < e` and any cap `c`, no high Σ₁⁺ map of D⁺
from the view at `e` fixes `[0, a)` and sends `a + ξ ↦ e + ξ` on `[a, e]`. -/
theorem translation_not_posMap (ae : a < e) (f : Map Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (shift : ∀ ξ (h : a + ξ ≤ e), (f.fn ⟨a + ξ, h⟩).val = e + ξ) : False := by
  set d := e + (e - a) with hd
  have he : a + (e - a) ≤ e := (Ordinal.add_sub_cancel_of_le ae.le).le
  have pe : (⟨a + (e - a), he⟩ : Point e) = ⟨e, Set.self_mem_Iic⟩ :=
    Subtype.ext (Ordinal.add_sub_cancel_of_le ae.le)
  have top : (f.fn ⟨e, Set.self_mem_Iic⟩).val = d := by rw [← pe]; exact shift _ he
  have h0 : a + 0 ≤ e := by rw [add_zero]; exact ae.le
  have pa : (⟨a + 0, h0⟩ : Point e) = ⟨a, ae.le⟩ := Subtype.ext (add_zero a)
  have hit₀ : (f.fn ⟨a, ae.le⟩).val = e := by rw [← pa, shift 0 h0, add_zero]
  have pos : 0 < e - a := by
    apply pos_iff_ne_zero.mpr
    intro h
    exact absurd (Ordinal.sub_eq_zero_iff_le.mp h) (not_le.mpr ae)
  have ed : e < d := lt_add_of_pos_right _ pos
  let g : Map Fact e d true := clip f ⟨e, Set.self_mem_Iic⟩ d top true
  have gfix : ∀ x : Point e, x.val < a → (g.fn x).val = x.val := by
    intro x hx
    change (f.fn (lift ⟨e, Set.self_mem_Iic⟩ x)).val = x.val
    exact fixed _ hx
  have ghit : (g.fn ⟨a, ae.le⟩).val = e := by
    change (f.fn (lift ⟨e, Set.self_mem_Iic⟩ ⟨a, ae.le⟩)).val = e
    exact hit₀
  have gcap : (g.fn ⟨e, Set.self_mem_Iic⟩).val = d := by
    change (f.fn (lift ⟨e, Set.self_mem_Iic⟩ ⟨e, Set.self_mem_Iic⟩)).val = d
    exact top
  exact lt_irrefl d (hd ▸ overlap_spacing_lt ae ed g gfix ghit gcap)

/-! ## Some limit answer must jump -/

/-- Continuity at the non-successor points of `(b, t]` bounds the map by the
translation from `b`. -/
theorem le_shift_of_cont {e c : Ordinal.{0}} {R₀ : Data (Point e)} {R₁ : Data (Point c)}
    (f : PosMap R₀ R₁) {b t : Ordinal.{0}} (bt : b ≤ t) (te : t ≤ e)
    (cont : ∀ x : Point e, b < x.val → x.val ≤ t → (∀ u, x.val ≠ u + 1) →
      ∀ z < (f.fn x).val, ∃ y : Point e, y < x ∧ z < (f.fn y).val) :
    ∀ ξ (h : b + ξ ≤ t),
      (f.fn ⟨b + ξ, h.trans te⟩).val ≤ (f.fn ⟨b, bt.trans te⟩).val + ξ := by
  intro ξ
  induction ξ using WellFoundedLT.induction with
  | _ ξ ih =>
    intro h
    set B := (f.fn ⟨b, bt.trans te⟩).val
    by_cases z : ξ = 0
    · subst z
      have : (⟨b + 0, h.trans te⟩ : Point e) = ⟨b, bt.trans te⟩ := Subtype.ext (add_zero b)
      rw [this, add_zero]
    by_cases s : ∃ ζ, ξ = ζ + 1
    · obtain ⟨ζ, rfl⟩ := s
      have hζ : b + ζ ≤ t := (add_le_add_iff_left b).mpr (lt_add_one ζ).le |>.trans h
      have hs : b + ζ + 1 ≤ e := by rw [add_assoc]; exact h.trans te
      have p : (⟨b + (ζ + 1), h.trans te⟩ : Point e) = ⟨b + ζ + 1, hs⟩ :=
        Subtype.ext (add_assoc b ζ 1).symm
      rw [p, map_succ f hs, ← add_assoc]
      have := ih ζ (lt_add_one ζ) hζ
      exact add_le_add_left this 1
    push Not at s
    have notSucc : ∀ u, b + ξ ≠ u + 1 := by
      intro u hu
      rcases lt_or_ge u b with ub | bu
      · have : b + ξ ≤ b := hu ▸ add_one_le_iff.mpr ub
        have : ξ ≤ 0 := (add_le_add_iff_left b).mp (by rwa [add_zero])
        exact z (le_antisymm this zero_le)
      · have : b + ξ = b + ((u - b) + 1) := by
          rw [hu, ← add_assoc, Ordinal.add_sub_cancel_of_le bu]
        exact s (u - b) ((add_right_inj b).mp this)
    have bx : b < b + ξ := lt_add_of_pos_right _ (pos_iff_ne_zero.mpr z)
    apply le_of_forall_lt
    intro w hw
    obtain ⟨y, yx, wy⟩ := cont ⟨b + ξ, h.trans te⟩ bx h notSucc w hw
    rcases lt_or_ge y.val b with yb | by'
    · have : (f.fn y).val < B := f.mono (show y < ⟨b, bt.trans te⟩ from yb)
      exact wy.trans (this.trans_le le_self_add)
    · have yx' : y.val < b + ξ := yx
      have eq : b + (y.val - b) = y.val := Ordinal.add_sub_cancel_of_le by'
      have lt : y.val - b < ξ := by
        have yx'' : b + (y.val - b) < b + ξ := by rw [eq]; exact yx'
        exact (add_lt_add_iff_left b).mp yx''
      have hy : b + (y.val - b) ≤ t := by rw [eq]; exact yx'.le.trans h
      have pt : (⟨b + (y.val - b), hy.trans te⟩ : Point e) = y := Subtype.ext eq
      have bound := ih _ lt hy
      rw [pt] at bound
      exact (wy.trans_le bound).trans ((add_lt_add_iff_left B).mpr lt)

/-- **Some limit answer jumps.** Every overlap map is discontinuous at some
non-successor point strictly between `a` and `e`. -/
theorem overlap_discontinuous (ae : a < e) (ec : e < c) (f : Map Fact e c true)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (hit : (f.fn ⟨a, ae.le⟩).val = e) (cap : (f.fn ⟨e, Set.self_mem_Iic⟩).val = c) :
    ∃ x : Point e, a < x.val ∧ x.val < e ∧ (∀ u, x.val ≠ u + 1) ∧
      ∃ z < (f.fn x).val, ∀ y : Point e, y < x → (f.fn y).val ≤ z := by
  by_contra none
  push Not at none
  obtain ⟨y, v, w, hv, hw, -, ya, av, vw, we, eV, -, sp⟩ :=
    image_row ae ec f fixed hit cap (head_pos ae f hit)
  have cont : ∀ x : Point e, v < x.val → x.val ≤ w → (∀ u, x.val ≠ u + 1) →
      ∀ z < (f.fn x).val, ∃ y : Point e, y < x ∧ z < (f.fn y).val := by
    intro x vx xw ns z hz
    exact none x (av.trans vx) (xw.trans_lt we) ns z hz
  have eq : v + (w - v) = w := Ordinal.add_sub_cancel_of_le vw.le
  have hb := le_shift_of_cont f vw.le hw cont (w - v) eq.le
  have pt : (⟨v + (w - v), eq.le.trans hw⟩ : Point e) = ⟨w, hw⟩ := Subtype.ext eq
  rw [pt] at hb
  set V := (f.fn ⟨v, hv⟩).val
  -- `V - y ≤ w - v`
  have le1 : V - y ≤ w - v := (add_le_add_iff_left V).mp (sp.trans hb)
  -- but `w - v ≤ e - a ≤ e - y < V - y`
  have wv : w - v ≤ e - a := by
    rw [Ordinal.sub_le]
    calc w ≤ e := hw
      _ = a + (e - a) := (Ordinal.add_sub_cancel_of_le ae.le).symm
      _ ≤ v + (e - a) := add_le_add_left av.le _
  have ye : y ≤ e := (ya.trans ae).le
  obtain ⟨η, hη⟩ : ∃ η, V = e + η := ⟨V - e, (Ordinal.add_sub_cancel_of_le eV.le).symm⟩
  have η0 : 0 < η := by
    apply pos_iff_ne_zero.mpr
    rintro rfl
    rw [add_zero] at hη
    exact absurd hη (ne_of_gt eV)
  have lt2 : e - y < V - y := by
    rw [hη, sub_shift η ye]
    exact lt_add_of_pos_right _ η0
  exact absurd le1 (not_le.mpr (((wv.trans (sub_anti ya.le)).trans_lt lt2)))

end Overlap

/-! ## Suitable facts -/

theorem suitable_overlap {a a₁ e e₁ c : Ordinal.{0}} (S : Fact [a, a₁, e, e₁, c] 2) :
    ∃ (ae : a < e), e < c ∧ ∃ f : Map Fact e c true,
      (∀ x : Point e, x.val < a → (f.fn x).val = x.val) ∧
      (f.fn ⟨a, ae.le⟩).val = e ∧ (f.fn ⟨e, Set.self_mem_Iic⟩).val = c := by
  obtain ⟨a', e', c', hd, hc, he, ae, ec, ⟨sorted, _, _⟩, _, f, pins⟩ := fact_unpack S
  have aa : a = a' := Option.some.inj hd
  have ee : e = e' := Option.some.inj he
  have cc : c = c' := Option.some.inj hc
  subst aa ee cc
  revert f pins
  rw [show ((2 : ℕ) != 1) = true from rfl]
  intro f pins
  have ae' : a < e := lt_of_idx sorted (i := 0) (j := 2) rfl rfl (by norm_num)
  exact ⟨ae', ec, f, pins.fixed, pins.row 0 _ _ rfl rfl, pins.cap⟩

/-- **Strict spacing for suitable facts.** -/
theorem suitable_strict_spacing {a a₁ e e₁ c : Ordinal.{0}} (S : Fact [a, a₁, e, e₁, c] 2)
    {p : Ordinal.{0}} (pa : p < a) : ∃ y, p < y ∧ y < a ∧ e + (e - y) < c := by
  obtain ⟨ae, ec, f, fixed, hit, cap⟩ := suitable_overlap S
  exact overlap_strict_spacing ae ec f fixed hit cap pa

theorem suitable_spacing_lt {a a₁ e e₁ c : Ordinal.{0}} (S : Fact [a, a₁, e, e₁, c] 2) :
    e + (e - a) < c := by
  obtain ⟨ae, ec, f, fixed, hit, cap⟩ := suitable_overlap S
  exact overlap_spacing_lt ae ec f fixed hit cap

/-- **No suitable fact at the translation cap.** -/
theorem not_suitable_translation_cap {a a₁ e e₁ : Ordinal.{0}} :
    ¬ Fact [a, a₁, e, e₁, e + (e - a)] 2 :=
  fun S => lt_irrefl _ (suitable_spacing_lt S)

/-- The natural family `a, 2a, 3a` (any `a₁`, `e₁`): never a suitable fact. -/
theorem not_suitable_multiples (a a₁ e₁ : Ordinal.{0}) :
    ¬ Fact [a, a₁, a + a, e₁, a + a + a] 2 := by
  have h : a + a + a = (a + a) + ((a + a) - a) := by rw [Ordinal.add_sub_cancel]
  rw [h]
  exact not_suitable_translation_cap

theorem suitable_discontinuous {a a₁ e e₁ c : Ordinal.{0}} (S : Fact [a, a₁, e, e₁, c] 2) :
    ∃ (ae : a ≤ e) (f : Map Fact e c true),
      (∀ x : Point e, x.val < a → (f.fn x).val = x.val) ∧
      (f.fn ⟨a, ae⟩).val = e ∧ (f.fn ⟨e, Set.self_mem_Iic⟩).val = c ∧
      ∃ x : Point e, a < x.val ∧ x.val < e ∧ (∀ u, x.val ≠ u + 1) ∧
        ∃ z < (f.fn x).val, ∀ y : Point e, y < x → (f.fn y).val ≤ z := by
  obtain ⟨ae, ec, f, fixed, hit, cap⟩ := suitable_overlap S
  exact ⟨ae.le, f, fixed, hit, cap, overlap_discontinuous ae ec f fixed hit cap⟩

/-! ## The `ω^(ω+1)` form -/

/-- If `b` is additively principal and divides `a`, every `y < a` has
`b ≤ a - y`. -/
theorem le_sub_of_dvd {a b y : Ordinal.{0}} (hb : IsPrincipal (· + ·) b) (b0 : 0 < b)
    (d : b ∣ a) (ya : y < a) : b ≤ a - y := by
  by_contra lt
  push Not at lt
  obtain ⟨k, rfl⟩ := d
  have hy : b * (y / b) + y % b = y := Ordinal.div_add_mod y b
  have r : y % b < b := Ordinal.mod_lt y b0.ne'
  have small : y % b + (b * k - y) < b := hb r lt
  have q : y / b < k := by
    have : b * (y / b) < b * k := (le_self_add.trans_eq hy).trans_lt ya
    exact (mul_lt_mul_iff_right₀ b0).mp this
  have total : y + (b * k - y) = b * k := Ordinal.add_sub_cancel_of_le ya.le
  have : b * k < b * (y / b) + b := by
    calc b * k = y + (b * k - y) := total.symm
      _ = (b * (y / b) + y % b) + (b * k - y) := by rw [hy]
      _ = b * (y / b) + (y % b + (b * k - y)) := add_assoc _ _ _
      _ < b * (y / b) + b := (add_lt_add_iff_left _).mpr small
  have : b * k < b * (y / b + 1) := by rwa [mul_add, mul_one]
  have : k < y / b + 1 := (mul_lt_mul_iff_right₀ b0).mp this
  exact absurd (lt_add_one_iff.mp this) (not_le.mpr q)

/-- **Spacing with the head bound.** A suitable fact has
`e + (ω^(ω+1) + (e - a)) < c`. -/
theorem suitable_spacing_omega {a a₁ e e₁ c : Ordinal.{0}} (S : Fact [a, a₁, e, e₁, c] 2) :
    e + (ω ^ (ω + 1) + (e - a)) < c := by
  obtain ⟨d, ge⟩ := suitable_head_ge_omega_pow S
  rw [omega_pow_omega_mul_omega] at d ge
  have a0 : 0 < a := (opow_pos _ omega0_pos).trans_le ge
  obtain ⟨ae, -, -, -, -, -⟩ := suitable_overlap S
  obtain ⟨y, -, ya, h⟩ := suitable_strict_spacing S a0
  have hb : ω ^ (ω + 1) ≤ a - y :=
    le_sub_of_dvd (isPrincipal_add_omega0_opow _) (opow_pos _ omega0_pos) d ya
  have split : e - y = (a - y) + (e - a) := by
    have : y + ((a - y) + (e - a)) = e := by
      rw [← add_assoc, Ordinal.add_sub_cancel_of_le ya.le, Ordinal.add_sub_cancel_of_le ae.le]
    calc e - y = (y + ((a - y) + (e - a))) - y := by rw [this]
      _ = (a - y) + (e - a) := Ordinal.add_sub_cancel _ _
  refine lt_of_le_of_lt ?_ h
  rw [split]
  exact (add_le_add_iff_left e).mpr (add_le_add_left hb _)

end Translation
end LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram

open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Translation in
#print axioms stepOne_spacing
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Translation in
#print axioms straddle_of_overlap
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Translation in
#print axioms overlap_spacing_lt
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Translation in
#print axioms translation_not_posMap
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Translation in
#print axioms overlap_discontinuous
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Translation in
#print axioms not_suitable_translation_cap
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Translation in
#print axioms suitable_discontinuous
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Translation in
#print axioms not_suitable_multiples
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Translation in
#print axioms suitable_strict_spacing
open LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.Translation in
#print axioms suitable_spacing_omega
