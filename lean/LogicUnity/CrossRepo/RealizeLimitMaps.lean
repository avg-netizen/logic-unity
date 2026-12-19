import LogicUnity.CrossRepo.RealizeLimitRegular

/-!
# Regular profiles are exactly the closed slot maps

The image of k is the last level at which the row still reads at most
k input bits. No regular point requires a choice of approximating words.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit

open LogicUnity.TrackA LaverFBridge AppDyadicCritical RealizeDyadicSlots
open RealizeDyadicApplication RealizeClosedShifts RealizeQiComparison Filter

variable {x y : Point} (h : Regular x) (g : Regular y)

noncomputable def image (h : Regular x) (k : ℕ) := by
  classical
  exact Nat.find (h k) - 1

theorem image_spec (k n : ℕ) : n ≤ image h k ↔ width x n ≤ k := by
  classical
  change n ≤ Nat.find (h k) - 1 ↔ _
  have a := Nat.find_spec (h k)
  have b := a.trans_le (width_le x _)
  constructor
  · intro e
    exact not_lt.mp (Nat.find_min (h k) (show n < Nat.find (h k) by omega))
  · intro e
    by_contra! bad
    exact a.not_ge ((width_mono x (show Nat.find (h k) ≤ n by omega)).trans e)

theorem image_ge (k : ℕ) : k ≤ image h k := (image_spec h k _).mpr (width_le x k)

theorem width_image (k : ℕ) : width x (image h k) = k := by
  have l := (image_spec h k _).mp le_rfl
  have u := mt (image_spec h k (image h k+1)).mpr (by omega)
  have := width_succ x (image h k)
  omega

theorem image_mono : StrictMono (image h) := by
  intro a b l
  have e := width_succ x (image h a)
  rw [width_image] at e
  exact (image_spec h _ _).mpr (e.trans l)

theorem image_comp (k : ℕ) : image (h.comp g) k = image h (image g k) := by
  have u (n) : n ≤ image (h.comp g) k ↔ n ≤ image h (image g k) := by
    rw [image_spec,width_comp,image_spec h,image_spec g]
  exact le_antisymm ((u _).mp le_rfl) ((u _).mpr le_rfl)

theorem image_app (k : ℕ) : image ((regular_app h).mpr g) (image h k) =
    image h (image g k) := by
  have a (n) : n ≤ image ((regular_app h).mpr g) (image h k) ↔
      n ≤ image h (image g k) := by
    rw [image_spec,image_spec h,width_app,image_spec h,image_spec g]
  exact le_antisymm ((a _).mp le_rfl) ((a _).mpr le_rfl)

theorem image_word (H : Leveled) (w : LTerm) (k : ℕ) :
    image (regular_word H w) k = action H w k := by
  have a (n) : n ≤ image (regular_word H w) k ↔ n ≤ action H w k := by
    rw [image_spec,←image_at]
    exact sig_zero H (.dot w (dyadic k)) n
  exact le_antisymm ((a _).mp le_rfl) ((a _).mpr le_rfl)

noncomputable def render (h : Regular x) (i : ℕ) :=
  let n := image h (level i)
  start n + (2^n - (app x (word (label i))).val n)

theorem render_word (H : Leveled) (w : LTerm) : render (regular_word H w) = move H w := by
  funext i
  simp only [render,image_word H w]
  rfl

theorem image_eq_of_read {i n : ℕ} (e : x.val n = y.val n) (b : image h i < n) :
    image h i = image g i := by
  have v (j) (l : j ≤ n) : j ≤ image h i ↔ j ≤ image g i := by
    rw [image_spec,image_spec,width_congr x y (earlier x y l e)]
  have hi := (v _ b.le).mp le_rfl
  have hg := mt (v _ (show image h i + 1 ≤ n from b)).mpr (by omega)
  omega

theorem render_eq_of_read {i n : ℕ} (e : x.val n = y.val n) (b : image h (level i) < n) :
    render h i = render g i := by
  have u := image_eq_of_read h g e b
  simp only [render,←u,app_at,earlier x y b.le e]

theorem render_converges (H : Leveled) : Converges H (sample x) (render h) := by
  intro i
  filter_upwards [eventually_gt_atTop (image h (level i))] with n b
  rw [←render_word]
  exact render_eq_of_read h _ (sample_eq x le_rfl).symm b

theorem closed (H : Leveled) : Closed H (render h) := ⟨_,render_converges h H⟩

theorem render_table (H : Leveled) (n : ℕ) : table (render h) n = x.val n := by
  obtain ⟨j,a,b⟩ := (((render_converges h H).table_eq n).and (eventually_ge_atTop n)).exists
  exact a.trans (sample_eq x b)

theorem faithful (H : Leveled) : render h = render g ↔ x = y := by
  constructor
  · intro e
    exact ext _ _ fun n => by rw [← render_table h H,← render_table g H,e]
  · rintro rfl
    rfl

theorem render_top (H : Leveled) : render regular_top = id :=
  (closed regular_top H).ext (unit H) (fun n => (render_table _ H n).trans (table_id n).symm)

theorem render_app (H : Leveled) :
    render ((regular_app h).mpr g) = query (render h) (render g) := by
  apply (closed _ H).ext ((closed h H).product (closed g H))
  intro n
  rw [render_table _ H,(closed h H).table_product (closed g H),render_table h H,render_table g H]
  rfl

theorem render_comp (H : Leveled) : render (h.comp g) = render h ∘ render g := by
  apply (closed _ H).ext ((closed h H).comp (closed g H))
  intro n
  rw [render_table _ H,comp_at,←render_table h H,←render_table g H,
    ←(closed h H).table_comp (closed g H)]
  exact prev_first (((closed h H).comp (closed g H)).table_range _)

theorem coherent_table {H : Leveled} {f : Map} (c : Closed H f) : Coherent (table f) := by
  obtain ⟨a,u⟩ := c
  intro n
  obtain ⟨j,b⟩ := (eventually_all_finset (Finset.range (n+1))).mpr
    (fun i _ => u.table_eq i) |>.exists
  exact ⟨a j,fun i h => (b i (by simp;omega)).symm⟩

theorem regular_table {H : Leveled} {f : Map} (c : Closed H f) :
    Regular ⟨table f,coherent_table c⟩ := by
  apply regular_iff_no_pin.mpr
  intro k e
  let v := move H (dyadic k)
  have d : Closed H v := RealizeClosedShifts.word _ _
  have q : query f v = id := by
    apply (c.product d).ext (unit H)
    intro n
    rw [c.table_product d,table_id,show table v n = _ from table_move H (dyadic k) n]
    exact congrArg (fun t : Point => t.val n) e
  have i := (first_word H (dyadic k))
  have r := c.first_product d i
  exact r.ne q

theorem exact_range {H : Leveled} {f : Map} :
    Closed H f ↔ ∃ x : Point, ∃ u : Regular x, render u = f := by
  constructor
  · intro c
    refine ⟨_,regular_table c,(closed _ H).ext c (fun n => render_table _ H n)⟩
  · rintro ⟨x,u,rfl⟩
    exact closed _ H

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.image_app
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.render_converges
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.faithful
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.render_app
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.render_comp
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.exact_range
