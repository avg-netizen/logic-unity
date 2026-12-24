import LogicUnity.CrossRepo.RoadClosureEWalls
import LogicUnity.CrossRepo.JointPinsOpusRestart
/-! Second reading of `RoadClosureEWalls`. Scratch, no module: `wall_add` and `gap_stuck` in other words, derived from them; empty cases. -/
set_option autoImplicit false
namespace LogicUnity.CrossRepo.ReadWalls
open JointPins JointPinsCoreLocation JointPinsStageOne RoadELeast RoadClosureETwoPins RoadClosureEWalls Ordinal
open JointPinsCoreHardWalls (HardWallE)
universe u
section General
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- g is increasing on V and sends rows over V to rows. -/
def Forward (V : Finset Ω) (g : Ω → Ω) : Prop :=
  (∀ x ∈ V, ∀ y ∈ V, x < y → g x < g y) ∧
    ∀ n u v, E n u v → (∀ i ≤ n, u i ∈ V ∧ v i ∈ V) → E n (g ∘ u) (g ∘ v)
/-- Some finite set of points up to p contains p, and no such map lowers p. -/
def Held (p : Ω) : Prop := ∃ V : Finset Ω, p ∈ V ∧ (∀ z ∈ V, z ≤ p) ∧ ∀ g, Forward V g → p ≤ g p
/-- p is a wall, in plain words. -/
def PlainWall (p : Ω) : Prop := Held p ∧ ∀ n x y, E n x y → p < y n → ∀ i ≤ n, y i ≤ p → x i = y i

theorem forward_iff {V : Finset Ω} {g : Ω → Ω} : Forward V g ↔ PosMap V g := ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩
theorem held_iff {p : Ω} : Held p ↔ Guard p p :=
  ⟨fun ⟨V,a,b,c⟩ => ⟨V,a,b,fun g h => c g (forward_iff.mpr h)⟩,fun ⟨V,a,b,c⟩ => ⟨V,a,b,fun g h => c g (forward_iff.mp h)⟩⟩
theorem wall_iff' {p : Ω} : PlainWall p ↔ Wall p :=
  ⟨fun ⟨g,d⟩ => ⟨held_iff.mp g,fun n x y e l i j => d n x y e l i j.le⟩,fun ⟨g,d⟩ => ⟨held_iff.mpr g,fun n x y e l i j k =>
      d n x y e l i (j.lt_of_ne fun h => ((h ▸ l).not_ge k)) k⟩⟩

/-- The least point is a wall. -/
theorem wall_least {l : Ω} (h : ∀ z, l ≤ z) : Wall l :=
  ⟨⟨{l},by simp,by simp,fun _ _ => h _⟩,fun _ _ _ r _ i hi le => le_antisymm (r.shape.le i hi.le) (le.trans (h _))⟩

/-- Held points are cofinal below S. -/
theorem held_cofinal (hreg : OmegaRegular Ω) : ∀ e < (iterCore hreg 1).1, ∃ t, e ≤ t ∧ t < (iterCore hreg 1).1 ∧ Held t := by
  classical
  intro e l
  obtain ⟨t,w,⟨k,Q,⟨v,hv,top⟩,least⟩,et,tw,wS⟩ := JointPinsOpusRestart.limitOfTops_stageOne hreg e l
  refine ⟨t,et,tw.trans wS,held_iff.mpr ⟨Finset.univ.image v,top ▸ Finset.mem_image_of_mem v (Finset.mem_univ _),fun z hz => ?_,fun g hg => ?_⟩⟩
  · obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hz
    exact top ▸ hv.1.monotone (Fin.le_last j)
  · have := least (g ∘ v) (hv.map (fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)) hg.mono hg.keep)
    simpa [Function.comp,top] using this

/-- **`gap_stuck` in other words**, with what follows at once about l: it is neither the least point nor a successor, and it is not held. -/
theorem mine_stuck (hreg : OmegaRegular Ω) (gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ l < (iterCore hreg 1).1, (∃ e, e < l) ∧ (∀ e < l, ∃ w, e < w ∧ w < l ∧ PlainWall w) ∧
      (∀ t, l ≤ t → t < (iterCore hreg 1).1 → ¬PlainWall t) ∧ ¬Held l ∧
      (∃ t, l ≤ t ∧ t < (iterCore hreg 1).1 ∧ Held t) ∧
      ∀ t, l ≤ t → t < (iterCore hreg 1).1 → Held t →
        ∃ n x y i, E n x y ∧ i < n ∧ t < y n ∧ l ≤ x i ∧ x i < y i ∧ y i < t := by
  obtain ⟨l,lS,cof,h⟩ := gap_stuck hreg gap
  have nw : ¬Wall l := (h l lS le_rfl).1
  refine ⟨l,lS,?_,fun e el => ?_,fun t a b w => (h t b a).1 (wall_iff'.mp w),fun g => ?_,held_cofinal hreg l lS,
    fun t a b g => (h t b a).2 (held_iff.mp g)⟩
  · by_contra! n
    exact nw (wall_least n)
  · obtain ⟨w,ew,wl,W⟩ := cof e el
    rcases ew.lt_or_eq with k | rfl
    · exact ⟨w,k,wl,wall_iff'.mpr W⟩
    · -- a wall e is followed by its successor, which is a wall and not l
      have ⟨b,eb,bl⟩ : ∃ b, e < b ∧ b < l := by
        by_contra! n
        exact nw (wall_succ W ⟨el,fun z a b => (n z a).not_gt b⟩)
      obtain ⟨w',bw,wl',W'⟩ := cof b bl
      exact ⟨w',eb.trans_le bw,wl',wall_iff'.mpr W'⟩
  · obtain ⟨_,x,y,i,-,-,-,a,b,c⟩ := (h l lS le_rfl).2 (held_iff.mp g)
    exact (a.trans_lt (b.trans c)).false
end General

/-- **`wall_add` in other words** (ordinals). -/
theorem mine_add {p : Ordinal.{0}} (W : PlainWall p) (q : Ordinal.{0}) : PlainWall ((p + 1) + q) ↔ PlainWall q :=
  wall_iff'.trans ((wall_add (wall_iff'.mp W)).trans wall_iff'.symm)

/-- **`wall_shift` in other words**: a pair of lists with all entries from p+1 on is a row iff the lists with p+1 taken off on the left are one. -/
theorem mine_shift {p : Ordinal.{0}} (W : PlainWall p) {n : ℕ} {x y : ℕ → Ordinal.{0}}
    (hx : ∀ i ≤ n, p < x i) (hy : ∀ i ≤ n, p < y i) :
    E n x y ↔ E n (fun i => x i - (p + 1)) fun i => y i - (p + 1) := by
  have e {z : Ordinal.{0}} (h : p < z) : p + 1 + (z - (p + 1)) = z := Ordinal.add_sub_cancel_of_le (Order.add_one_le_iff.mpr h)
  refine Iff.trans ?_ (wall_shift (wall_iff'.mp W) n _ _)
  exact ⟨fun r => r.congr (fun i h => (e (hx i h)).symm) fun i h => (e (hy i h)).symm,
    fun r => r.congr (fun i h => e (hx i h)) fun i h => e (hy i h)⟩

/-- Below (ε₀·ω+3)·ω walls and hard walls for `Reach` are the same points, not only below ε₀·ω+3. -/
theorem same_points (n : ℕ) {r : Ordinal.{0}} (hr : r ≤ JointPinsZfcEps0Calibration.eps0 * ω + 2) :
    Wall ((JointPinsZfcEps0Calibration.eps0 * ω + 2 + 1) * (n : Ordinal.{0}) + r) ↔
      HardWallE ((JointPinsZfcEps0Calibration.eps0 * ω + 2 + 1) * (n : Ordinal.{0}) + r) := by
  refine ⟨hardWall_of_wall,fun H => (wall_iff n hr).mpr fun u ur c rc R => ?_⟩
  exact H _ ((add_le_add_iff_left _).mpr ur) _ ((add_lt_add_iff_left _).mpr rc)
    ((JointPinsCutClosureAlgebra.shiftIsoE_mul_nat (wall_shift wall_eps0_mul_omega_add_two) n 0 _ _).mpr R)

#print axioms mine_stuck
#print axioms held_cofinal
#print axioms mine_add
#print axioms mine_shift
#print axioms same_points
end LogicUnity.CrossRepo.ReadWalls
