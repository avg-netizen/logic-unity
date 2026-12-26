import LogicUnity.CrossRepo.RoadFoothillsTwoPlaces

/-!
# The part of a point below a common fixed point, in plain terms

`mul_iff_tails`: with quantifiers over common fixed points `w`, order, sums, `ω ^ x` and the parts
`x % w` of given points, multiplication is defined on the first common fixed points. A point
`∑ ω ^ (w + p w)` holds an arbitrary map `p` with `p w ≤ w`, and `p w = v` is a comparison of
`x % w'` with `ω ^ (w + v)`, where `w'` is the neighbour of `w`. No leading exponents are used.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsTails

open Ordinal RoadFoothillsParts RoadFoothillsOneGenerator RoadFoothillsTwoPlaces

/-- The map held by `x` sends `w` to `v`; `w'` is the next common fixed point after `w`. -/
def Sends (m x w w' v : Ordinal.{0}) : Prop :=
  Prev m w w' ∧ Atom m v ∧ ω ^ (w + v) ≤ x % w' ∧ x % w' < ω ^ (w + v + 1)

theorem sends_unique {m x w w' v u : Ordinal.{0}} (h : Sends m x w w' v) (h' : Sends m x w w' u) :
    v = u := by
  have a : ∀ {v u : Ordinal.{0}}, Sends m x w w' v → Sends m x w w' u → v ≤ u := by
    intro v u h h'
    have h1 := (opow_lt_opow_iff_right one_lt_omega0).1 (h.2.2.1.trans_lt h'.2.2.2)
    rw [add_assoc, add_lt_add_iff_left] at h1
    simpa using h1
  exact le_antisymm (a h h') (a h' h)

/-- Two counters over the common fixed points up to `e`: `c` counts up to `b` and begins again,
`a` counts how often. All quantifiers run through common fixed points. -/
def Clock (m b e c a : Ordinal.{0}) : Prop :=
  (∀ w, Prev m (at' m 0) w → Sends m c (at' m 0) w (at' m 0) ∧ Sends m a (at' m 0) w (at' m 0)) ∧
    ∀ w w' w'' v v' u, Prev m w w' → Prev m w' w'' → w' ≤ e → Prev m v v' →
      Sends m c w w' v → Sends m a w w' u →
      (v' ≠ b → Sends m c w' w'' v' ∧ Sends m a w' w'' u) ∧
      (v' = b → Sends m c w' w'' (at' m 0) ∧ ∀ u', Prev m u u' → Sends m a w' w'' u')

section
variable {m : Ordinal.{0}} (hm : 0 < m)
include hm

theorem next_eq {i : ℕ} {w : Ordinal.{0}} (h : Prev m (at' m i) w) : w = at' m (i + 1) := by
  obtain ⟨g1, g2, g3, g4⟩ := prev_succ hm i
  apply le_antisymm
  · exact (h.2.2.2 _ g2).resolve_left (not_le.2 g3)
  · exact (g4 _ h.2.1).resolve_left (not_le.2 h.2.2.1)

theorem clock_val {n k : ℕ} (hn : 1 ≤ n) {c a : Ordinal.{0}}
    (h : Clock m (at' m n) (at' m k) c a) (i : ℕ) (hi : i ≤ k) :
    Sends m c (at' m i) (at' m (i + 1)) (at' m (i % n)) ∧
      Sends m a (at' m i) (at' m (i + 1)) (at' m (i / n)) := by
  have hinj := (at_strictMono (m := m)).injective
  induction i with
  | zero => simpa using h.1 _ (prev_succ hm 0)
  | succ i ih =>
    obtain ⟨i1, i2⟩ := ih (Nat.le_of_succ_le hi)
    have h1 := h.2 _ _ _ _ _ _ (prev_succ hm i) (prev_succ hm (i + 1))
      (at_strictMono.monotone hi) (prev_succ hm (i % n)) i1 i2
    have hlt := Nat.mod_lt i hn
    have e := Nat.div_add_mod i n
    by_cases hb : i % n + 1 = n
    · obtain ⟨h2, h3⟩ := h1.2 (by rw [hb])
      have e1 : i + 1 = n * (i / n + 1) := by rw [Nat.mul_succ]; omega
      have e2 : (i + 1) % n = 0 := by rw [e1]; exact Nat.mul_mod_right _ _
      have e3 : (i + 1) / n = i / n + 1 := by rw [e1]; exact Nat.mul_div_cancel_left _ hn
      rw [e2, e3]
      exact ⟨h2, h3 _ (prev_succ hm _)⟩
    · have h2 := h1.1 fun h3 => hb (hinj h3)
      have e1 : i + 1 = (i % n + 1) + n * (i / n) := by omega
      have e2 : (i + 1) % n = i % n + 1 := by
        rw [e1, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
      have e3 : (i + 1) / n = i / n := by
        rw [e1, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [e2, e3]
      exact h2

/-- Every map `p` with `p i ≤ i` is held by a point. -/
theorem exists_point (p : ℕ → ℕ) (hp : ∀ i, p i ≤ i) (L : ℕ) :
    ∃ x, ∀ i ≤ L, Sends m x (at' m i) (at' m (i + 1)) (at' m (p i)) := by
  set f : ℕ → Ordinal.{0} := fun i => at' m i + at' m (p i) with hfd
  have hlt : ∀ i, f i < at' m (i + 1) := fun i =>
    add_lt_next hm (at_strictMono (Nat.lt_succ_of_le (hp i)))
  have hle : ∀ i, at' m i ≤ f i := fun i => le_add_of_nonneg_right zero_le
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun i => (hlt i).trans_le (hle _)
  refine ⟨chain f L, fun i hi => ⟨prev_succ hm i, at_atom hm _, ?_⟩⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  have h1 := chain_mod hf i (hlt i) (hle (i + 1)) d
  rw [atom_opow_eq hm (at_atom hm (i + 1))] at h1
  rw [h1]
  refine ⟨?_, chain_lt hf i (lt_add_one _)⟩
  cases i with
  | zero => exact le_rfl
  | succ i => exact le_add_of_nonneg_right zero_le

/-- **Parts below a generator, in plain terms, define multiplication** on the first common fixed
points. -/
theorem mul_iff_tails {n : ℕ} (hn : 1 ≤ n) (k l : ℕ) : k = n * l ↔ ∃ c a,
    Clock m (at' m n) (at' m k) c a ∧ ∀ w, Prev m (at' m k) w →
      Sends m c (at' m k) w (at' m 0) ∧ Sends m a (at' m k) w (at' m l) := by
  have hinj := (at_strictMono (m := m)).injective
  constructor
  · rintro rfl
    obtain ⟨c, hc⟩ := exists_point hm (fun i => i % n) (fun i => Nat.mod_le i n) (n * l)
    obtain ⟨a, ha⟩ := exists_point hm (fun i => i / n) (fun i => Nat.div_le_self i n) (n * l)
    refine ⟨c, a, ⟨fun w hw => ?_, ?_⟩, fun w hw => ?_⟩
    · rw [next_eq hm hw]
      exact ⟨by simpa using hc 0 (Nat.zero_le _), by simpa using ha 0 (Nat.zero_le _)⟩
    · intro w w' w'' v v' u h1 h2 h3 h4 h5 h6
      obtain ⟨j, hj⟩ := (atom_iff hm).1 h2.1
      have hj' : j ≤ ((n * l : ℕ) : Ordinal.{0}) :=
        (veblen_right_strictMono m).le_iff_le.1 (hj ▸ h3)
      obtain ⟨i, rfl⟩ := lt_omega0.1 (hj'.trans_lt (natCast_lt_omega0 _))
      have hi : i ≤ n * l := by exact_mod_cast hj'
      obtain ⟨i, rfl⟩ : ∃ t, i = t + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero ?_
        rintro rfl
        exact absurd (h1.2.2.1.trans_eq hj) (not_lt.2 (at_zero_le hm h1.1))
      change w' = at' m (i + 1) at hj
      subst hj
      obtain rfl := prev_eq hm h1
      obtain rfl := next_eq hm h2
      obtain rfl := sends_unique h5 (hc i (Nat.le_of_succ_le hi))
      obtain rfl := sends_unique h6 (ha i (Nat.le_of_succ_le hi))
      obtain rfl := next_eq hm h4
      have hlt := Nat.mod_lt i hn
      have e := Nat.div_add_mod i n
      refine ⟨fun hb => ?_, fun hb => ?_⟩
      · have hb' : i % n + 1 ≠ n := fun h => hb (by rw [h])
        have e1 : i + 1 = (i % n + 1) + n * (i / n) := by omega
        have e2 : (i + 1) % n = i % n + 1 := by
          rw [e1, Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
        have e3 : (i + 1) / n = i / n := by
          rw [e1, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (by omega), Nat.zero_add]
        have c1 := hc _ hi
        have a1 := ha _ hi
        simp only [e2, e3] at c1 a1
        exact ⟨c1, a1⟩
      · have hb' : i % n + 1 = n := hinj hb
        have e1 : i + 1 = n * (i / n + 1) := by rw [Nat.mul_succ]; omega
        have e2 : (i + 1) % n = 0 := by rw [e1]; exact Nat.mul_mod_right _ _
        have e3 : (i + 1) / n = i / n + 1 := by rw [e1]; exact Nat.mul_div_cancel_left _ hn
        have c1 := hc _ hi
        have a1 := ha _ hi
        simp only [e2, e3] at c1 a1
        refine ⟨c1, fun u' hu => ?_⟩
        rw [next_eq hm hu]; exact a1
    · rw [next_eq hm hw]
      have c1 := hc _ le_rfl
      have a1 := ha _ le_rfl
      simp only [Nat.mul_mod_right, Nat.mul_div_cancel_left l hn] at c1 a1
      exact ⟨c1, a1⟩
  · rintro ⟨c, a, h, hend⟩
    obtain ⟨h1, h2⟩ := clock_val hm hn h k le_rfl
    obtain ⟨h3, h4⟩ := hend _ (prev_succ hm k)
    have e1 := hinj (sends_unique h1 h3)
    have e2 := hinj (sends_unique h2 h4)
    have e := Nat.div_add_mod k n
    rw [e1, e2, Nat.add_zero] at e
    exact e.symm

end

end LogicUnity.CrossRepo.RoadFoothillsTails

#print axioms LogicUnity.CrossRepo.RoadFoothillsTails.mul_iff_tails
