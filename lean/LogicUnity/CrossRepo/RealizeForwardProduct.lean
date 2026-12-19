import LogicUnity.CrossRepo.RealizeRightProduct
import LogicUnity.CrossRepo.RealizeLimitMaps

/-!
# Forward iteration and bounded propagation

At time i the first i maps have been applied in temporal order.
For each input level we ask for a single finite output level that
still reads that input after every number of steps. This is equivalent
to convergence to a regular point and to a regular cocone.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit
open Filter Topology

variable (f : ℕ → Point)

def forward (s : ℕ) : ℕ → Point
  | 0 => top
  | i+1 => comp (f (s+i)) (forward s i)

theorem forward_split (s i j : ℕ) :
    forward f s (i+j) = comp (forward f (s+i) j) (forward f s i) := by
  induction j with
  | zero => rw [Nat.add_zero,forward,top_comp]
  | succ j ih =>
    rw [Nat.add_succ,forward,forward,ih,assoc,add_assoc s i j]

theorem forward_anti (s n : ℕ) : Antitone fun i => width (forward f s i) n := by
  apply antitone_nat_of_succ_le
  intro i
  rw [forward,width_comp]
  exact width_mono _ (width_le _ _)

def Bounded := ∀ k, ∃ n, ∀ i, k < width (forward f 0 i) n

variable {f}

theorem Bounded.tail (b : Bounded f) (s k : ℕ) :
    ∃ n, ∀ i, k < width (forward f s i) n := by
  obtain ⟨n,h⟩ := b k
  refine ⟨n,fun i => ?_⟩
  have e := h (s+i)
  rw [forward_split,zero_add,width_comp] at e
  exact e.trans_le (width_le _ _)

theorem Bounded.prefix (b : Bounded f) (s i : ℕ) :
    Regular (forward f s i) := fun k => by
  obtain ⟨n,e⟩ := b.tail s k
  exact ⟨n,e i⟩

theorem Bounded.factor (b : Bounded f) (s : ℕ) : Regular (f s) := by
  have h := b.prefix s 1
  rwa [forward,forward,comp_top,add_zero] at h

theorem Bounded.vanish (b : Bounded f) : Tendsto f atTop (𝓝 top) := by
  classical
  apply tends_iff_reads.mpr
  intro k
  let n := Nat.find (b k)
  have h : ∀ i, k < width (forward f 0 i) n := Nat.find_spec (b k)
  have l : k < n := (h 0).trans_le (width_le _ _)
  have t : ¬∀ i, k < width (forward f 0 i) (n-1) :=
    Nat.find_min (b k) (m:=n-1) (show n-1 < n by omega)
  push Not at t
  obtain ⟨i,g⟩ := t
  filter_upwards [eventually_ge_atTop i] with j a
  have d : width (forward f 0 j) (n-1) ≤ k :=
    (forward_anti f 0 (n-1) a).trans g
  have e := h (j+1)
  rw [forward,zero_add,width_comp] at e
  by_contra v
  have r : (f j).val n ≠ 2^n := fun u => v (earlier _ top l.le u)
  have z := width_lt (f j) r
  exact e.not_ge ((width_mono _ (show width (f j) n ≤ n-1 by omega)).trans d)

theorem forward_early {s i n : ℕ} (h : ∀ j ≥ s, (f j).val n = 2^n) :
    (forward f s i).val n = 2^n := by
  induction i with
  | zero => rfl
  | succ i ih => exact (comp_at_top _ _ _).mpr ⟨h _ (Nat.le_add_right _ _),ih⟩

theorem forward_stable (t : Tendsto f atTop (𝓝 top)) (s n : ℕ) :
    ∃ a, ∀ᶠ i in atTop, (forward f s i).val n = a := by
  obtain ⟨m,e⟩ := eventually_atTop.mp (tends_iff_reads.mp t n)
  refine ⟨(forward f s m).val n,?_⟩
  filter_upwards [eventually_ge_atTop m] with i l
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [forward_split]
  exact comp_eq_of_top _ _ (forward_early (fun a b => e a (by omega)))

theorem forward_exists (t : Tendsto f atTop (𝓝 top)) (s : ℕ) :
    ∃ x, Tendsto (forward f s) atTop (𝓝 x) :=
  limit_of_reads _ (forward_stable t s)

theorem forward_width {x : Point} {s : ℕ}
    (t : Tendsto (forward f s) atTop (𝓝 x)) (n k : ℕ) :
    k < width x n ↔ ∀ i, k < width (forward f s i) n := by
  have e := tends_iff_reads.mp t n
  constructor
  · intro h i
    obtain ⟨j,v,l⟩ := (e.and (eventually_ge_atTop i)).exists
    exact (h.trans_eq (width_congr _ _ v).symm).trans_le (forward_anti f s n l)
  · intro h
    obtain ⟨j,v⟩ := e.exists
    exact (h j).trans_eq (width_congr _ _ v)

noncomputable def leg (b : Bounded f) (s : ℕ) := (forward_exists b.vanish s).choose

theorem towards (b : Bounded f) (s : ℕ) :
    Tendsto (forward f s) atTop (𝓝 (leg b s)) := (forward_exists b.vanish s).choose_spec

theorem leg_regular (b : Bounded f) (s : ℕ) : Regular (leg b s) := by
  intro k
  obtain ⟨n,e⟩ := b.tail s k
  exact ⟨n,(forward_width (towards b s) n k).mpr e⟩

theorem regular_limit_iff : (∃ x, Regular x ∧ Tendsto (forward f 0) atTop (𝓝 x)) ↔ Bounded f := by
  refine ⟨?_,fun b => ⟨_,leg_regular b 0,towards b 0⟩⟩
  rintro ⟨x,h,t⟩ k
  obtain ⟨n,e⟩ := h k
  exact ⟨n,(forward_width t n k).mp e⟩

theorem leg_prefix (b : Bounded f) (s i : ℕ) :
    comp (leg b (s+i)) (forward f s i) = leg b s := by
  apply ext
  intro n
  obtain ⟨m,g⟩ := eventually_atTop.mp (tends_iff_reads.mp (towards b s) n)
  obtain ⟨j,h,l⟩ := ((tends_iff_reads.mp (towards b (s+i)) n).and (eventually_ge_atTop m)).exists
  have a := g (i+j) (by omega)
  rw [forward_split,comp_at,h] at a
  exact a

theorem leg_step (b : Bounded f) (s : ℕ) : comp (leg b (s+1)) (f s) = leg b s := by
  have e := leg_prefix b s 1
  rwa [forward,forward,comp_top,add_zero] at e

theorem tends_leg (b : Bounded f) : Tendsto (leg b) atTop (𝓝 top) := by
  apply tends_iff_reads.mpr
  intro n
  obtain ⟨m,h⟩ := eventually_atTop.mp (tends_iff_reads.mp b.vanish n)
  filter_upwards [eventually_ge_atTop m] with s l
  obtain ⟨i,e⟩ := (tends_iff_reads.mp (towards b s) n).exists
  exact e.symm.trans (forward_early (fun j r => h j (l.trans r)))

theorem regular_cocone_iff :
    (∃ g : ℕ → Point, Regular (g 0) ∧ ∀ i, comp (g (i+1)) (f i) = g i) ↔ Bounded f := by
  refine ⟨?_,fun b => ⟨leg b,leg_regular b 0,leg_step b⟩⟩
  rintro ⟨g,r,h⟩ k
  obtain ⟨n,e⟩ := r k
  refine ⟨n,fun i => ?_⟩
  have eq : comp (g i) (forward f 0 i) = g 0 := by
    induction i with
    | zero => rw [forward,comp_top]
    | succ i ih => rw [forward,zero_add,←assoc,h,ih]
  rw [←eq,width_comp] at e
  exact e.trans_le (width_mono _ (width_le _ _))

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.Bounded.vanish
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.regular_limit_iff
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.leg_step
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.tends_leg
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.regular_cocone_iff
