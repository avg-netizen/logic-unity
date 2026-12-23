import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumRec
import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpInd

/-!
# Finite sets of ordinals with similar gaps

`Sim μ g g'`: the ordinals g, g' leave the same rest below ω^μ, and one is smaller than ω^μ iff the other one is. `Near μ Z`: Z is a finite list of pairs of
ordinals, among them (0, 0), and the gaps between the first members are similar to the gaps between the second members. So Z is a finite map that keeps the order.
* `Near.block`: any finite number of points can be added on the left with a loss of 1 in μ. They are added from below to above (`Far.step`).
This is the analysis of the order of ordinals by games in which a move is a finite set of points of any size.
-/

namespace LogicUnity.CrossRepo.MainMeasFin
open Ordinal Set

set_option autoImplicit false

universe u

/-- Similar gaps. -/
def Sim (μ g g' : Ordinal.{u}) : Prop := ∃ p p' q, q < ω ^ μ ∧ g = ω ^ μ * p + q ∧ g' = ω ^ μ * p' + q ∧ (p = 0 ↔ p' = 0)

variable {μ ν g g' k k' : Ordinal.{u}}

theorem w_pos (μ : Ordinal.{u}) : 0 < ω ^ μ := opow_pos _ omega0_pos

theorem Sim.refl (μ g : Ordinal.{u}) : Sim μ g g :=
  ⟨g / ω ^ μ, g / ω ^ μ, g % ω ^ μ, Ordinal.mod_lt _ (w_pos μ).ne', (Ordinal.div_add_mod _ _).symm, (Ordinal.div_add_mod _ _).symm, Iff.rfl⟩

theorem Sim.symm : Sim μ g g' → Sim μ g' g := fun ⟨p, p', q, a, b, c, d⟩ => ⟨p', p, q, a, c, b, d.symm⟩

theorem Sim.zero (s : Sim μ g g') : g = 0 ↔ g' = 0 := by
  obtain ⟨p, p', q, -, rfl, rfl, e⟩ := s
  simp only [Ordinal.add_eq_zero_iff, mul_eq_zero, (w_pos μ).ne', false_or, e]

theorem Sim.mono (s : Sim μ g g') (l : ν ≤ μ) : Sim ν g g' := by
  obtain ⟨p, p', q, hq, rfl, rfl, e⟩ := s
  obtain ⟨ρ, rfl⟩ := exists_add_of_le l
  have re (p : Ordinal.{u}) : ω ^ (ν + ρ) * p + q = ω ^ ν * (ω ^ ρ * p + q / ω ^ ν) + q % ω ^ ν := by
    rw [opow_add, mul_assoc, mul_add, add_assoc, Ordinal.div_add_mod]
  refine ⟨_, _, _, Ordinal.mod_lt _ (w_pos ν).ne', re p, re p', ?_⟩
  simp only [Ordinal.add_eq_zero_iff, mul_eq_zero, (w_pos ρ).ne', false_or, e]

theorem Sim.add (s : Sim μ g g') (t : Sim μ k k') : Sim μ (g + k) (g' + k') := by
  obtain ⟨p, p', q, hq, rfl, rfl, e⟩ := s
  obtain ⟨c, c', d, hd, rfl, rfl, f⟩ := t
  by_cases z : c = 0
  · have z' := f.mp z
    subst z; subst z'
    refine ⟨p, p', q + d, isPrincipal_add_omega0_opow μ hq hd, ?_, ?_, e⟩ <;> simp only [mul_zero, zero_add, add_assoc]
  · have z' := fun x => z (f.mpr x)
    have re {p c : Ordinal.{u}} (z : c ≠ 0) : ω ^ μ * p + q + (ω ^ μ * c + d) = ω ^ μ * (p + c) + d := by
      rw [add_assoc, ← add_assoc q, (isPrincipal_add_omega0_opow μ).add_eq_right_of_le hq (Ordinal.le_mul_left _ (pos_iff_ne_zero.mpr z)),
        ← add_assoc, mul_add]
    exact ⟨p + c, p' + c', d, hd, re z, re z', iff_of_false (fun h => z (Ordinal.add_eq_zero_iff.mp h).2) fun h => z' (Ordinal.add_eq_zero_iff.mp h).2⟩

/-- **A gap that is cut in two**: only the left part loses 1. -/
theorem Sim.split {a b : Ordinal.{u}} (s : Sim (μ+1) (a + b) g') : ∃ a' b', g' = a' + b' ∧ Sim μ a a' ∧ Sim (μ+1) b b' := by
  obtain ⟨p, p', q, hq, e, rfl, z⟩ := s
  have le : μ ≤ μ + 1 := le_self_add
  by_cases hp : p = 0
  · have hp' := z.mp hp
    subst hp; subst hp'
    exact ⟨a, b, by rw [e], Sim.refl _ _, Sim.refl _ _⟩
  have hp' : p' ≠ 0 := fun x => hp (z.mpr x)
  rcases lt_or_ge a (ω ^ (μ+1) * p) with c | c
  · -- the cut lies in the large part
    have u := (Ordinal.lt_mul_iff_div_lt (w_pos (μ+1)).ne').mp c
    obtain ⟨p1, e1⟩ := exists_add_of_le u.le
    have hv := Ordinal.mod_lt a (w_pos (μ+1)).ne'
    have hp1 : p1 ≠ 0 := by rintro rfl; rw [add_zero] at e1; exact u.ne e1.symm
    have big (x : Ordinal.{u}) (hx : x ≠ 0) : ω ^ (μ+1) ≤ ω ^ (μ+1) * x := Ordinal.le_mul_left _ (pos_iff_ne_zero.mpr hx)
    have eb : b = ω ^ (μ+1) * p1 + q := by
      refine add_left_cancel (a := a) (e.trans ?_)
      conv_rhs => rw [← Ordinal.div_add_mod a (ω ^ (μ+1))]
      rw [add_assoc, ← add_assoc (a % _), (isPrincipal_add_omega0_opow (μ+1)).add_eq_right_of_le hv (big _ hp1), ← add_assoc, ← mul_add, ← e1]
    -- the first part is replaced by a small one
    let m : Ordinal.{u} := if a / ω ^ μ = 0 then 0 else 1
    have small : ω ^ μ * m + a % ω ^ μ < ω ^ (μ+1) := by
      have h1 : m ≤ 1 := by unfold m; split <;> simp
      have h2 := Ordinal.mod_lt a (w_pos μ).ne'
      calc ω ^ μ * m + a % ω ^ μ < ω ^ μ * m + ω ^ μ := (add_lt_add_iff_left _).mpr h2
        _ = ω ^ μ * (m + 1) := by rw [mul_add, mul_one]
        _ ≤ ω ^ μ * 2 := mul_le_mul_right (by rw [← one_add_one_eq_two]; exact add_le_add h1 le_rfl) _
        _ < ω ^ μ * ω := (mul_lt_mul_iff_right₀ (w_pos μ)).mpr (by exact_mod_cast natCast_lt_omega0 2)
        _ = ω ^ (μ+1) := by rw [opow_add, opow_one]
    refine ⟨ω ^ μ * m + a % ω ^ μ, ω ^ (μ+1) * p' + q, ?_, ⟨a / ω ^ μ, m, a % ω ^ μ, Ordinal.mod_lt _ (w_pos μ).ne',
      (Ordinal.div_add_mod _ _).symm, rfl, ?_⟩, ?_⟩
    · rw [← add_assoc, (isPrincipal_add_omega0_opow (μ+1)).add_eq_right_of_le small (big _ hp')]
    · unfold m; split
      · next h => simp [h]
      · next h => simp [h]
    · exact ⟨p1, p', q, hq, eb, rfl, by simp only [hp1, hp']⟩
  · -- the cut lies in the rest
    obtain ⟨v, rfl⟩ := exists_add_of_le c
    have ev : v + b = q := add_left_cancel (a := ω ^ (μ+1) * p) (by rw [← add_assoc]; exact e)
    refine ⟨ω ^ (μ+1) * p' + v, b, by rw [add_assoc, ev], ?_, Sim.refl _ _⟩
    exact Sim.mono ⟨p, p', v, lt_of_le_of_lt (ev ▸ le_self_add) hq, rfl, rfl, by simp only [hp, hp']⟩ le

/-! ### Finite maps -/

/-- The gaps are similar. -/
def Near (μ : Ordinal.{u}) (Z : List (Ordinal.{u} × Ordinal.{u})) : Prop := (0, 0) ∈ Z ∧
  ∀ y ∈ Z, ∀ z ∈ Z, y.1 ≤ z.1 → ∃ g g', z.1 = y.1 + g ∧ z.2 = y.2 + g' ∧ Sim μ g g'

variable {Z : List (Ordinal.{u} × Ordinal.{u})}

theorem Near.mono (H : Near μ Z) (l : ν ≤ μ) : Near ν Z := ⟨H.1, fun y hy z hz c => by
  obtain ⟨g, g', a, b, s⟩ := H.2 y hy z hz c
  exact ⟨g, g', a, b, s.mono l⟩⟩

theorem Near.lt (H : Near μ Z) {y z : Ordinal.{u} × Ordinal.{u}} (hy : y ∈ Z) (hz : z ∈ Z) : y.1 < z.1 ↔ y.2 < z.2 := by
  have go {y z : Ordinal.{u} × Ordinal.{u}} (hy : y ∈ Z) (hz : z ∈ Z) (c : y.1 ≤ z.1) : y.2 ≤ z.2 ∧ (y.1 < z.1 → y.2 < z.2) := by
    obtain ⟨g, g', a, b, s⟩ := H.2 y hy z hz c
    refine ⟨b ▸ le_self_add, fun l => ?_⟩
    have n : g ≠ 0 := by rintro rfl; rw [add_zero] at a; exact l.ne' a
    rw [b]; exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr fun x => n (s.zero.mpr x))
  constructor
  · intro l; exact (go hy hz l.le).2 l
  · intro l
    by_contra c
    exact absurd l (not_lt.mpr (go hz hy (not_lt.mp c)).1)

theorem Near.swap (H : Near μ Z) : Near μ (Z.map Prod.swap) := by
  refine ⟨List.mem_map.mpr ⟨_, H.1, rfl⟩, ?_⟩
  intro y1 hy1 z1 hz1 c
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy1
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz1
  obtain ⟨g, g', a, b, s⟩ := H.2 y hy z hz (not_lt.mp ((H.lt hz hy).not.mpr (not_lt.mpr c)))
  exact ⟨g', g, b, a, s.symm⟩

/-- A list with a member that has a property has one with the largest first member. -/
theorem exists_top (P : Ordinal.{u} × Ordinal.{u} → Prop) (ex : ∃ z ∈ Z, P z) : ∃ z ∈ Z, P z ∧ ∀ y ∈ Z, P y → y.1 ≤ z.1 := by
  classical
  obtain ⟨z, hz, pz⟩ := ex
  obtain ⟨t, ht, H⟩ := Finset.exists_max_image (Z.toFinset.filter P) Prod.fst ⟨z, by simp [hz, pz]⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at ht H
  exact ⟨t, ht.1, ht.2, fun y hy py => H y ⟨hy, py⟩⟩

theorem exists_bot (P : Ordinal.{u} × Ordinal.{u} → Prop) (ex : ∃ z ∈ Z, P z) : ∃ z ∈ Z, P z ∧ ∀ y ∈ Z, P y → z.1 ≤ y.1 := by
  classical
  obtain ⟨z, hz, pz⟩ := ex
  obtain ⟨t, ht, H⟩ := Finset.exists_min_image (Z.toFinset.filter P) Prod.fst ⟨z, by simp [hz, pz]⟩
  simp only [Finset.mem_filter, List.mem_toFinset] at ht H
  exact ⟨t, ht.1, ht.2, fun y hy py => H y ⟨hy, py⟩⟩

/-- The gaps behind c are similar for μ + 1. -/
def Far (μ c : Ordinal.{u}) (Z : List (Ordinal.{u} × Ordinal.{u})) : Prop := Near μ Z ∧ (∃ z ∈ Z, z.1 = c) ∧
  ∀ y ∈ Z, ∀ z ∈ Z, c ≤ y.1 → y.1 ≤ z.1 → ∃ g g', z.1 = y.1 + g ∧ z.2 = y.2 + g' ∧ Sim (μ+1) g g'

/-- **One more point** a behind c. The new second member is below some old one, or it is an old one plus an ordinal that is at most a. -/
theorem Far.step {c₀ : Ordinal.{u}} (H : Far μ c₀ Z) (a : Ordinal.{u}) (ca : c₀ ≤ a) :
    ∃ a', Far μ a ((a, a') :: Z) ∧ ((∃ z ∈ Z, a' ≤ z.2) ∨ ∃ z ∈ Z, ∃ b ≤ a, a' = z.2 + b) := by
  obtain ⟨H0, ⟨w, hw, ew⟩, H⟩ := H
  have le : μ ≤ μ + 1 := le_self_add
  obtain ⟨z0, h0, l0, m0⟩ := exists_top (Z := Z) (fun z => z.1 ≤ a) ⟨_, H0.1, by simp⟩
  have cz0 : c₀ ≤ z0.1 := ew ▸ m0 w hw (ew ▸ ca)
  obtain ⟨c, rfl⟩ := exists_add_of_le l0
  have old {z : Ordinal.{u} × Ordinal.{u}} (hz : z ∈ Z) (e : z0.1 + c = z.1) : c = 0 := by
    have : z0.1 + c ≤ z0.1 := e.le.trans (m0 z hz e.ge)
    by_contra n
    exact absurd (lt_add_of_pos_right z0.1 (pos_iff_ne_zero.mpr n)) (not_lt.mpr this)
  -- it is enough to find the similar parts
  have done (c' : Ordinal.{u}) (s : Sim μ c c') (up : ∀ z ∈ Z, z0.1 + c < z.1 → ∃ g g', z.1 = z0.1 + c + g ∧ z.2 = z0.2 + c' + g' ∧ Sim (μ+1) g g') :
      Far μ (z0.1 + c) ((z0.1 + c, z0.2 + c') :: Z) := by
    have new (z) (hz : z ∈ Z) (l : z0.1 + c ≤ z.1) : ∃ g g', z.1 = z0.1 + c + g ∧ z.2 = z0.2 + c' + g' ∧ Sim (μ+1) g g' := by
      rcases l.lt_or_eq with l | e
      · exact up z hz l
      · have cz := old hz e
        have cz' := s.zero.mp cz
        rw [cz, cz', add_zero, add_zero]
        exact H z0 h0 z hz cz0 (by rw [← e]; exact le_self_add)
    refine ⟨⟨List.mem_cons_of_mem _ H0.1, fun y hy z hz l => ?_⟩, ⟨_, List.mem_cons_self, rfl⟩, fun y hy z hz k l => ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy' <;> rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨0, 0, (add_zero _).symm, (add_zero _).symm, Sim.refl _ _⟩
      · obtain ⟨g, g', a, b, t⟩ := new z hz' l
        exact ⟨g, g', a, b, t.mono le⟩
      · obtain ⟨g, g', a, b, t⟩ := H0.2 y hy' z0 h0 (m0 y hy' l)
        exact ⟨g + c, g' + c', by rw [← add_assoc, ← a], by rw [← add_assoc, ← b], t.add s⟩
      · exact H0.2 y hy' z hz' l
    · rcases List.mem_cons.mp hy with rfl | hy' <;> rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨0, 0, (add_zero _).symm, (add_zero _).symm, Sim.refl _ _⟩
      · exact new z hz' l
      · have cz := old hy' (le_antisymm k l)
        have cz' := s.zero.mp cz
        obtain ⟨g, g', a, b, t⟩ := H y hy' z0 h0 (cz0.trans (le_self_add.trans k)) (m0 y hy' l)
        exact ⟨g, g', by simpa only [cz, add_zero] using a, by simpa only [cz', add_zero] using b, t⟩
      · exact H y hy' z hz' (cz0.trans (le_self_add.trans k)) l
  by_cases ex : ∃ z ∈ Z, z0.1 + c < z.1
  · obtain ⟨z1, h1, l1, m1⟩ := exists_bot (Z := Z) (fun z => z0.1 + c < z.1) ex
    obtain ⟨d, ed⟩ := exists_add_of_le l1.le
    obtain ⟨g, g', a1, a2, s⟩ := H z0 h0 z1 h1 cz0 (le_self_add.trans l1.le)
    have : g = c + d := add_left_cancel (a := z0.1) (by rw [← a1, ed, add_assoc])
    subst this
    obtain ⟨c', d', rfl, s1, s2⟩ := s.split
    refine ⟨z0.2 + c', done c' s1 fun z hz l => ?_, .inl ⟨z1, h1, by rw [a2, ← add_assoc]; exact le_self_add⟩⟩
    obtain ⟨k, k', b1, b2, t⟩ := H z1 h1 z hz (ca.trans l1.le) (m1 z hz l)
    exact ⟨d + k, d' + k', by rw [b1, ed, add_assoc], by rw [b2, a2, add_assoc, add_assoc, add_assoc], s2.add t⟩
  · push Not at ex
    exact ⟨z0.2 + c, done c (Sim.refl _ _) fun z hz l => absurd l (not_lt.mpr (ex z hz)), .inr ⟨z0, h0, c, le_add_self, rfl⟩⟩

theorem Far.block {Λ : Ordinal.{u}} (hΛ : IsPrincipal (· + ·) Λ) : ∀ (A : List Ordinal.{u}) {c : Ordinal.{u}}
    {Z : List (Ordinal.{u} × Ordinal.{u})}, A.Pairwise (· ≤ ·) → (∀ a ∈ A, c ≤ a) → Far μ c Z → (∀ z ∈ Z, z.2 < Λ) → (∀ a ∈ A, a < Λ) →
    ∃ Z', Near μ Z' ∧ (∀ z ∈ Z, z ∈ Z') ∧ (∀ a ∈ A, ∃ a', (a, a') ∈ Z') ∧ (∀ z ∈ Z', z.2 < Λ) ∧ ∀ z ∈ Z', z ∈ Z ∨ z.1 ∈ A
  | [], _, Z, _, _, H, hZ, _ => ⟨Z, H.1, fun _ h => h, fun _ h => absurd h List.not_mem_nil, hZ, fun _ h => .inl h⟩
  | a :: A, c, Z, so, hc, H, hZ, hA => by
    obtain ⟨a', H', b⟩ := H.step a (hc a List.mem_cons_self)
    have la : a' < Λ := by
      rcases b with ⟨z, hz, l⟩ | ⟨z, hz, b, l, rfl⟩
      · exact l.trans_lt (hZ z hz)
      · exact hΛ (hZ z hz) (l.trans_lt (hA a List.mem_cons_self))
    obtain ⟨so1, so2⟩ := List.pairwise_cons.mp so
    obtain ⟨Z', h1, h2, h3, h4, h5⟩ := Far.block hΛ A so2 so1 H' (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      exacts [la, hZ z hz]) fun x hx => hA x (List.mem_cons_of_mem _ hx)
    refine ⟨Z', h1, fun z hz => h2 z (List.mem_cons_of_mem _ hz), fun x hx => ?_, h4, fun z hz => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨a', h2 _ List.mem_cons_self⟩
      · exact h3 x hx
    · rcases h5 z hz with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr List.mem_cons_self
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem _ h)

/-- **Finitely many more points at once**, with a loss of 1 for all of them. The bound Λ is closed under sums. -/
theorem Near.block {Λ : Ordinal.{u}} (hΛ : IsPrincipal (· + ·) Λ) (H : Near (μ+1) Z) (hZ : ∀ z ∈ Z, z.2 < Λ) (A : List Ordinal.{u})
    (hA : ∀ a ∈ A, a < Λ) :
    ∃ Z', Near μ Z' ∧ (∀ z ∈ Z, z ∈ Z') ∧ (∀ a ∈ A, ∃ a', (a, a') ∈ Z') ∧ (∀ z ∈ Z', z.2 < Λ) ∧ ∀ z ∈ Z', z ∈ Z ∨ z.1 ∈ A := by
  classical
  have m (a : Ordinal.{u}) : a ∈ A.insertionSort (· ≤ ·) ↔ a ∈ A := (List.perm_insertionSort _ A).mem_iff
  obtain ⟨Z', h1, h2, h3, h4, h5⟩ := Far.block hΛ (A.insertionSort (· ≤ ·)) (c := 0) (List.pairwise_insertionSort _ A) (fun _ _ => zero_le)
    ⟨H.mono le_self_add, ⟨_, H.1, rfl⟩, fun y hy z hz _ l => H.2 y hy z hz l⟩ hZ fun a ha => hA a ((m a).mp ha)
  exact ⟨Z', h1, h2, fun a ha => h3 a ((m a).mpr ha), h4, fun z hz => (h5 z hz).imp_right (m _).mp⟩

/-- **A last point with large similar gaps.** -/
theorem Near.last (H : Near μ Z) {x x' : Ordinal.{u}} (hx : ω ^ x = x) (hx' : ω ^ x' = x') (m : μ < x) (m' : μ < x') (l : ∀ z ∈ Z, z.1 < x)
    (l' : ∀ z ∈ Z, z.2 < x') : Near μ ((x, x') :: Z) := by
  have big {x : Ordinal.{u}} (hx : ω ^ x = x) (m : μ < x) : ∃ p, p ≠ 0 ∧ x = ω ^ μ * p := by
    obtain ⟨ρ, e⟩ := exists_add_of_le m.le
    refine ⟨ω ^ ρ, (w_pos ρ).ne', ?_⟩
    rw [← opow_add, ← e, hx]
  have abs {x a : Ordinal.{u}} (hx : ω ^ x = x) (l : a < x) : a + x = x := by
    have := isPrincipal_add_omega0_opow x
    rw [hx] at this
    exact this.add_eq_right_of_le l le_rfl
  refine ⟨List.mem_cons_of_mem _ H.1, fun y hy z hz c => ?_⟩
  rcases List.mem_cons.mp hy with rfl | hy <;> rcases List.mem_cons.mp hz with rfl | hz
  · exact ⟨0, 0, (add_zero _).symm, (add_zero _).symm, Sim.refl _ _⟩
  · exact absurd (l z hz) (not_lt.mpr c)
  · obtain ⟨p, p0, e⟩ := big hx m
    obtain ⟨p', p0', e'⟩ := big hx' m'
    exact ⟨x, x', (abs hx (l y hy)).symm, (abs hx' (l' y hy)).symm, p, p', 0, w_pos μ, by rw [add_zero, ← e], by rw [add_zero, ← e'],
      by simp only [p0, p0']⟩
  · exact H.2 y hy z hz c

end LogicUnity.CrossRepo.MainMeasFin
