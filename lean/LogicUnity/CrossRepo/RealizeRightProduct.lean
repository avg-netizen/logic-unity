import LogicUnity.CrossRepo.RealizeLimitPowers

/-!
# Infinite products formed by appending factors on the right

Every product converges. At level n there can be at most n changes,
as every change strictly decreases the logarithmic period. The limit
is regular exactly for regular factors tending to the identity.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit

open Filter Topology

theorem same_width_iff (x y : Point) (n : ℕ) :
    width (comp x y) n = width x n ↔ (comp x y).val n = x.val n := by
  rw [width_comp,width_full,comp_self_iff,app_top_iff]

theorem tends_iff_reads {f : ℕ → Point} {x : Point} :
    Tendsto f atTop (𝓝 x) ↔ ∀ n, ∀ᶠ i in atTop, (f i).val n = x.val n := by
  refine ⟨fun h n => h.eventually ((clopen_cylinder x n).isOpen.eventually_mem rfl),?_⟩
  intro h
  exact tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun i => tendsto_nhds_of_eventually_eq (h i))

theorem limit_of_reads (f : ℕ → Point)
    (h : ∀ n, ∃ a, ∀ᶠ i in atTop, (f i).val n = a) : ∃ x, Tendsto f atTop (𝓝 x) := by
  obtain ⟨U,l⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  refine ⟨lim U f,tends_iff_reads.mpr (fun n => ?_)⟩
  obtain ⟨a,e⟩ := h n
  rwa [(read_lim U f n a).mpr (l e)]

def right (f : ℕ → Point) : ℕ → Point
  | 0 => top
  | i+1 => comp (right f i) (f i)

variable (f : ℕ → Point)

theorem right_anti (n : ℕ) : Antitone (fun i => width (right f i) n) := by
  apply antitone_nat_of_succ_le
  intro i
  rw [right,width_comp]
  exact width_le _ _

theorem right_hold (n : ℕ) {i j : ℕ} (l : i ≤ j)
    (e : width (right f i) n = width (right f j) n) :
    (right f i).val n = (right f j).val n := by
  induction j,l using Nat.le_induction with
  | base => rfl
  | succ j l ih =>
    have a : width (right f j) n ≤ width (right f i) n := right_anti _ _ l
    have b : width (right f (j+1)) n ≤ width (right f j) n := right_anti _ _ (Nat.le_succ j)
    exact (ih (by omega)).trans ((same_width_iff (right f j) (f j) n).mp
      (show width (right f (j+1)) n = width (right f j) n by omega)).symm

theorem right_exists : ∃ x, Tendsto (right f) atTop (𝓝 x) := by
  classical
  apply limit_of_reads
  intro n
  have t : ∃ k, ∃ i, width (right f i) n = k := ⟨_,0,rfl⟩
  obtain ⟨i,h⟩ := Nat.find_spec t
  refine ⟨(right f i).val n,?_⟩
  filter_upwards [eventually_ge_atTop i] with j l
  have b := Nat.find_min' t (m:=width (right f j) n) ⟨j,rfl⟩
  exact (right_hold f n l (le_antisymm (h.le.trans b) (right_anti f n l))).symm

noncomputable def productR := (right_exists f).choose

theorem tends_right : Tendsto (right f) atTop (𝓝 (productR f)) := (right_exists f).choose_spec

theorem right_read (n : ℕ) : ∀ᶠ i in atTop, (right f i).val n = (productR f).val n :=
  tends_iff_reads.mp (tends_right f) n

theorem right_inf (n : ℕ) (k : ℕ) :
    k ≤ width (productR f) n ↔ ∀ i, k ≤ width (right f i) n := by
  constructor
  · intro h i
    obtain ⟨j,e,l⟩ := ((right_read f n).and (eventually_ge_atTop i)).exists
    exact (h.trans (width_congr _ _ e).ge).trans (right_anti _ _ l)
  · intro h
    obtain ⟨j,e⟩ := (right_read f n).exists
    exact (h j).trans_eq (width_congr _ _ e)

theorem right_factor_regular (r : Regular (productR f)) (i : ℕ) : Regular (f i) := by
  have s : Regular (right f (i+1)) := by
    intro k
    obtain ⟨n,l⟩ := r k
    exact ⟨n,(right_inf f n (k+1)).mp l _⟩
  rw [right,regular_comp] at s
  exact s.2

theorem right_tends_top (r : Regular (productR f)) : Tendsto f atTop (𝓝 top) := by
  apply tends_iff_reads.mpr
  intro k
  obtain ⟨n,l⟩ := r k
  obtain ⟨i,h⟩ := eventually_atTop.1 (right_read f n)
  filter_upwards [eventually_ge_atTop i] with j b
  have eq : (comp (right f j) (f j)).val n = (right f j).val n :=
    (h (j+1) (by omega)).trans (h j b).symm
  have a := (app_top_iff _ _ _).mp ((comp_self_iff _ _ _).mp eq)
  have e := width_congr _ _ (h j b)
  exact earlier _ top (show k ≤ width (right f j) n by omega) a

theorem right_regular_iff :
    Regular (productR f) ↔ (∀ i, Regular (f i)) ∧ Tendsto f atTop (𝓝 top) := by
  refine ⟨fun h => ⟨right_factor_regular f h,right_tends_top f h⟩,?_⟩
  rintro ⟨r,t⟩ k
  obtain ⟨i,h⟩ := eventually_atTop.1 (tends_iff_reads.mp t (k+1))
  have s (j) : Regular (right f j) := by
    induction j with
    | zero => exact regular_top
    | succ j ih => exact ih.comp (r j)
  obtain ⟨n,l⟩ := s i k
  refine ⟨n,(right_inf _ _ _).mpr (fun j => ?_)⟩
  rcases le_total j i with b|b
  · exact le_trans l (right_anti f n b)
  induction j,b using Nat.le_induction with
  | base => exact l
  | succ j b ih =>
    rw [right,width_comp]
    have e := (width_full (f j) (k+1)).mpr (h j b)
    exact e.ge.trans (width_mono (f j) ih)

theorem right_top_iff (n : ℕ) : (productR f).val n = 2^n ↔ ∀ i, (f i).val n = 2^n := by
  have g : (productR f).val n = 2^n ↔ ∀ i, (right f i).val n = 2^n := by
    simp_rw [←width_full,le_antisymm_iff, and_iff_right (width_le _ _)]
    exact right_inf _ _ _
  rw [g]
  constructor
  · intro h i
    exact ((comp_at_top _ _ n).mp (h (i+1))).2
  · intro h i
    induction i with
    | zero => rfl
    | succ i ih => exact (comp_at_top _ _ n).mpr ⟨ih,h i⟩



end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.right_hold
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.tends_right
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.right_inf
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.right_regular_iff
