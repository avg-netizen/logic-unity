import LogicUnity.CrossRepo.RealizeLimitFresh

/-!
# Composition powers, exact finite stopping and the F criterion

A nonunit's powers converge to the idempotent of its critical level.
The powers are all distinct exactly for regular nonunits. Otherwise
a finite power is already the limit.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit
open Filter Topology LaverDoughertyJech

def power (x : Point) : ℕ → Point
  | 0 => top
  | m+1 => comp (power x m) x

variable (x : Point)

@[simp] theorem power_zero : power x 0 = top := rfl
@[simp] theorem power_one : power x 1 = x := top_comp _
theorem power_succ (n : ℕ) : power x (n+1) = comp (power x n) x := rfl

theorem power_add (m n : ℕ) : power x (m+n) = comp (power x m) (power x n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ,power_succ,ih,assoc,power_succ]

theorem power_left (n : ℕ) : power x (n+1) = comp x (power x n) := by
  rw [Nat.add_comm,power_add,power_one]

theorem width_power (t n : ℕ) : width (power x t) n = (width x)^[t] n := by
  induction t with
  | zero => rw [power_zero,width_top,Function.iterate_zero_apply]
  | succ t ih => rw [power_succ,width_comp,ih,Function.iterate_succ_apply']

variable {x} {k : ℕ}

theorem At.power_succ_at (h : At x k) (t : ℕ) : At (power x (t+1)) k := by
  induction t with
  | zero => rwa [power_one]
  | succ t ih => rw [power_succ];simpa only [min_self] using ih.comp h

theorem At.bound (h : At x k) (t n : ℕ) :
    width (power x t) n ≤ k ∨ width (power x t) n + t ≤ n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [power_succ,width_comp]
    have a := width_le x (width (power x t) n)
    by_cases b : width (power x t) n ≤ k
    · exact .inl (a.trans b)
    · have c := width_lt x (mt (h _).mp b)
      omega

theorem At.stopped (h : At x k) (t n : ℕ) :
    (power x (t+1)).val n = (power x t).val n ↔ width (power x t) n ≤ k := by
  rw [power_succ,comp_self_iff,h.app_top]

theorem At.reached (h : At x k) (t n : ℕ) :
    (power x t).val n = (edge k).val n ↔ width (power x t) n ≤ k := by
  constructor
  · intro e
    rw [width_congr _ _ e,width_edge]
    exact min_le_right _ _
  · intro b
    rcases le_or_gt n k with l|l
    · rw [(edge_at k n).mpr l]
      cases t with
      | zero => rfl
      | succ t => exact (h.power_succ_at t n).mpr l
    · cases t with
      | zero => rw [power_zero,width_top] at b;omega
      | succ t =>
        have a := h.power_succ_at t
        have f := a.width_lower n
        rw [min_eq_right l.le] at f
        have := (a.last l).mp (le_antisymm b f)
        have := edge_late l
        omega

theorem At.stable (h : At x k) {n t : ℕ} (b : n ≤ k + t) :
    (power x t).val n = (edge k).val n := by
  rw [h.reached]
  have := h.bound t n
  omega

theorem At.converges (h : At x k) : Tendsto (power x) atTop (𝓝 (edge k)) := by
  rw [tendsto_def]
  intro s hs
  obtain ⟨t,r,o,p⟩ := mem_nhds_iff.mp hs
  obtain ⟨n,e⟩ := cylinder_basis o p
  filter_upwards [eventually_ge_atTop n] with m hm
  exact r (e (show power x m ∈ cylinder (edge k) n from h.stable (by omega)))

theorem At.limit (h : At x k) {U : Ultrafilter ℕ} (t : (U : Filter ℕ) ≤ atTop) :
    lim U (power x) = edge k := tendsto_nhds_unique (tends_lim _ _) (h.converges.mono_left t)

theorem At.finite_stop (h : At x k) {b : ℕ} (w : ∀ n, width x n ≤ b)
    {t : ℕ} (u : b ≤ k + t) : power x (t+1) = edge k := by
  apply ext
  intro n
  rw [h.reached,power_left,width_comp]
  exact (h.reached t _).mp (h.stable ((w n).trans u))

theorem At.power_ne (h : At x k) (r : Regular x) {m n : ℕ} (l : m < n) :
    power x m ≠ power x n := by
  have u (i : ℕ) : Regular (power x i) := by
    induction i with
    | zero => exact regular_top
    | succ i ih => exact ih.comp r
  have e : n = m + (n-m-1+1) := by omega
  intro g
  rw [e,power_add] at g
  exact (h.power_succ_at (n-m-1)).ne ((u m).comp_inj (g.symm.trans (comp_top _).symm))

theorem At.injective_iff (h : At x k) : Function.Injective (power x) ↔ Regular x := by
  constructor
  · intro j
    by_contra! f
    unfold Regular at f
    push Not at f
    obtain ⟨b,w⟩ := f
    have t := h.finite_stop w (t:=b) (by omega)
    have s := h.finite_stop w (t:=b+1) (by omega)
    have := j (t.trans s.symm)
    omega
  · intro r i j e
    exact le_antisymm (le_of_not_gt fun a => h.power_ne r a e.symm)
      (le_of_not_gt fun a => h.power_ne r a e)

theorem infinite_cyclic : FTotal ↔ ∃ x, Function.Injective (power x) := by
  rw [criterion]
  constructor
  · rintro ⟨x,a,r⟩
    obtain ⟨k,h⟩ := at_of_ne a
    exact ⟨x,h.injective_iff.mpr r⟩
  · rintro ⟨x,j⟩
    have e : x ≠ top := by
      rintro rfl
      exact Nat.zero_ne_one (j (by rw [power_zero,power_one]))
    obtain ⟨k,h⟩ := at_of_ne e
    exact ⟨x,e,h.injective_iff.mp j⟩

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.At.reached
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.At.converges
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.At.finite_stop
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.infinite_cyclic
