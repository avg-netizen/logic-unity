import LogicUnity.CrossRepo.RoadCrossRootMainBenchRpcAbs

/-!
# The first point that x cannot reach, with maps that respect S

`Stop` uses all strictly increasing maps of the points into the ordinals. Here only the maps that respect S(x) = ω·x are allowed, in two readings.

* `emb_all`, `emb_infinite`: with the **embeddings** of `rep S` a closed set that contains 0 and a point y contains every natural number below y. So for y ≥ ω all closed sets around {0, y} are infinite.
* `mov_small`: with the **strictly increasing maps σ with σ(ω·x) = ω·σ(x)** the set {0, 1, 2, ω} is closed, in the world ω + 1. So the infinite hulls belong to the first reading.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set

set_option autoImplicit false
universe u

variable {α : Ordinal.{u}}

/-- z is the first point where x cannot go while y stays; R says where it can go. -/
def StopBy (R : Iio α → Iio α → Iio α → Prop) (x y z : Iio α) : Prop := IsLeast {z : Iio α | x ≤ z ∧ z ≤ y ∧ ¬ R x y z} z

/-- Closed under these points. -/
def ClBy (R : Iio α → Iio α → Iio α → Prop) (A : Set (Iio α)) : Prop := ∀ x ∈ A, ∀ y ∈ A, x < y → ∀ z, StopBy R x y z → z ∈ A

/-- With all strictly increasing maps this is `Cl`. -/
theorem clBy_reach (A : Set (Iio α)) : ClBy Reach A ↔ Cl A := Iff.rfl

/-- x goes to z and y stays, by an embedding of `rep S`. -/
def ByEmb (S : Ordinal.{u} → Ordinal.{u}) (x y z : Iio α) : Prop := ∃ (γ : Ordinal.{u}) (g : Iio α → Iio γ), (rep S).Emb α γ g ∧ (g x : Ordinal.{u}) = z ∧ (g y : Ordinal.{u}) = y

/-- x goes to z and y stays, by a strictly increasing map that respects S. -/
def ByMov (S : Ordinal.{u} → Ordinal.{u}) (x y z : Iio α) : Prop := ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ (∀ x y : Iio α, S x = y → S (σ x) = σ y) ∧ σ x = z ∧ σ y = y

/-- **With embeddings a closed set contains the next point**, below ω^ω. -/
theorem emb_next {A : Set (Iio α)} (cA : ClBy (ByEmb fun x : Ordinal.{u} => ω * x) A) {x y : Iio α} (hx : x ∈ A) (hy : y ∈ A) (l : x < y) (lx : (x : Ordinal.{u}) < ω ^ (ω : Ordinal.{u})) :
    ∃ z ∈ A, (z : Ordinal.{u}) = x + 1 := by
  have le : (x : Ordinal.{u}) + 1 ≤ y := Order.succ_le_of_lt (show (x : Ordinal.{u}) < y from l)
  refine ⟨⟨x + 1, Set.mem_Iio.mpr (le.trans_lt y.2)⟩, cA x hx y hy l _ ⟨⟨?_, le, ?_⟩, ?_⟩, rfl⟩
  · exact Subtype.coe_le_coe.mp le_self_add
  · rintro ⟨γ, g, hg, e, -⟩
    rw [mul_emb_fix hg x lx] at e
    exact absurd e (ne_of_lt (lt_add_of_pos_right _ zero_lt_one))
  · rintro z ⟨h1, -, h3⟩
    refine Subtype.coe_le_coe.mp (Order.succ_le_of_lt (lt_of_le_of_ne h1 fun e => h3 ?_))
    refine ⟨α, id, ⟨⟨id, fun _ _ _ _ l => l, fun _ _ _ => rfl⟩, fun _ h => h, fun _ _ h => h, fun _ h => h⟩, e, rfl⟩

/-- **All natural numbers below y.** -/
theorem emb_all {A : Set (Iio α)} (cA : ClBy (ByEmb fun x : Ordinal.{u} => ω * x) A) {y : Iio α} (hy : y ∈ A) (h0 : ∀ x : Iio α, (x : Ordinal.{u}) = 0 → x ∈ A) (n : ℕ) (hn : (n : Ordinal.{u}) < y) :
    ∃ x ∈ A, (x : Ordinal.{u}) = n := by
  induction n with
  | zero => exact ⟨⟨0, Set.mem_Iio.mpr (zero_le.trans_lt (show (y : Ordinal.{u}) < α from y.2))⟩, h0 _ rfl, by simp⟩
  | succ n ih =>
    have l : (n : Ordinal.{u}) < ((n + 1 : ℕ) : Ordinal.{u}) := by exact_mod_cast Nat.lt_succ_self n
    obtain ⟨x, hx, e⟩ := ih (l.trans hn)
    have big : (n : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := (natCast_lt_omega0 n).trans (by
      conv_lhs => rw [← opow_one ω]
      exact (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0)
    obtain ⟨z, hz, k⟩ := emb_next cA hx hy (Subtype.coe_lt_coe.mp (by rw [e]; exact l.trans hn)) (by rw [e]; exact big)
    exact ⟨z, hz, by rw [k, e]; push_cast; rfl⟩

/-- **No finite hulls with embeddings**: closed sets with 0 and a point y ≥ ω are infinite. -/
theorem emb_infinite {A : Set (Iio α)} (cA : ClBy (ByEmb fun x : Ordinal.{u} => ω * x) A) {y : Iio α} (hy : y ∈ A) (h0 : ∀ x : Iio α, (x : Ordinal.{u}) = 0 → x ∈ A) (big : ω ≤ (y : Ordinal.{u})) : A.Infinite := by
  choose f h1 h2 using fun n : ℕ => emb_all cA hy h0 n ((natCast_lt_omega0 n).trans_le big)
  refine Set.infinite_of_injective_forall_mem (f := f) (fun a b e => ?_) h1
  have := h2 a
  rw [e, h2 b] at this
  exact_mod_cast this.symm

/-- **With strictly increasing maps that respect ξ ↦ ω·ξ there is a finite closed set around {0, ω}**: {0, 1, 2, ω}. -/
theorem mov_small : ClBy (ByMov fun x : Ordinal.{u} => ω * x) {x : Iio (ω + 1 : Ordinal.{u}) | (x : Ordinal.{u}) = 0 ∨ (x : Ordinal.{u}) = 1 ∨ (x : Ordinal.{u}) = 2 ∨ (x : Ordinal.{u}) = ω} := by
  have ω1 : ω < (ω + 1 : Ordinal.{u}) := lt_add_of_pos_right _ zero_lt_one
  have one1 : (1 : Ordinal.{u}) < ω + 1 := one_lt_omega0.trans ω1
  have l2 : (2 : Ordinal.{u}) < ω := natCast_lt_omega0 2
  -- below 2
  have low {x : Ordinal.{u}} (h : x ≤ 2) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = ω := by
    obtain ⟨m, rfl⟩ := lt_omega0.mp (h.trans_lt l2)
    have : m ≤ 2 := by exact_mod_cast h
    interval_cases m <;> simp
  -- 1 stays when ω stays
  have fix {σ : Iio (ω + 1 : Ordinal.{u}) → Ordinal.{u}} (r : ∀ x y : Iio (ω + 1 : Ordinal.{u}), ω * (x : Ordinal.{u}) = y → ω * σ x = σ y) {y : Iio (ω + 1 : Ordinal.{u})} (ey : (y : Ordinal.{u}) = ω) (e : σ y = y) : σ ⟨1, one1⟩ = 1 := by
    have := r ⟨1, one1⟩ y (by rw [ey]; exact mul_one _)
    rw [e, ey] at this
    exact (mul_right_inj' omega0_ne_zero).mp (this.trans (mul_one ω).symm)
  rintro x hx y hy l z ⟨⟨h1, h2, h3⟩, h4⟩
  have l : (x : Ordinal.{u}) < y := l
  have h2 : (z : Ordinal.{u}) ≤ y := h2
  rcases hy with k | k | k | k
  · exact low (h2.trans (by rw [k]; simp))
  · exact low (h2.trans (by rw [k]; exact one_le_two))
  · exact low (h2.trans k.le)
  · rcases hx with q | q | q | q
    · -- 0 cannot go to 1
      refine low ((show (z : Ordinal.{u}) ≤ 1 from h4 (a := ⟨1, one1⟩) ⟨?_, ?_, ?_⟩).trans one_le_two)
      · exact Subtype.coe_le_coe.mp (by rw [q]; exact zero_le)
      · exact Subtype.coe_le_coe.mp (by rw [k]; exact one_lt_omega0.le)
      · rintro ⟨σ, hσ, r, e1, e2⟩
        have a := fix r k e2
        have b := hσ (show x < ⟨1, one1⟩ from Subtype.coe_lt_coe.mp (by rw [q]; exact zero_lt_one))
        rw [a, e1] at b
        exact lt_irrefl _ b
    · -- 1 cannot go to 2
      refine low (show (z : Ordinal.{u}) ≤ 2 from h4 (a := ⟨2, l2.trans ω1⟩) ⟨?_, ?_, ?_⟩)
      · exact Subtype.coe_le_coe.mp (by rw [q]; exact one_le_two)
      · exact Subtype.coe_le_coe.mp (by rw [k]; exact l2.le)
      · rintro ⟨σ, hσ, r, e1, e2⟩
        have a := fix r k e2
        rw [show x = ⟨1, one1⟩ from Subtype.ext q, a] at e1
        exact absurd e1 (by simp)
    · -- 2 can go to every natural number from 2 on
      refine Or.inr (Or.inr (Or.inr (le_antisymm (h2.trans k.le) (not_lt.mp fun lz => h3 ?_))))
      obtain ⟨m, hm⟩ := lt_omega0.mp lz
      have m2 : 2 ≤ m := by
        have : (x : Ordinal.{u}) ≤ z := h1
        rw [q, hm] at this; exact_mod_cast this
      let f : ℕ → ℕ := fun n => if n < 2 then n else n - 2 + m
      have hf : StrictMono f := fun a b l => by dsimp only [f]; split_ifs <;> omega
      let σ : Iio (ω + 1 : Ordinal.{u}) → Ordinal.{u} := fun v => bar f v
      have s (n : ℕ) (v : Iio (ω + 1 : Ordinal.{u})) (h : (v : Ordinal.{u}) = n) : σ v = f n := by change bar f v = _; rw [h, bar_nat]
      refine ⟨σ, fun a b l => bar_strict hf l, fun a b e => ?_, ?_, ?_⟩
      · have e : ω * (a : Ordinal.{u}) = b := e
        by_cases a0 : (a : Ordinal.{u}) = 0
        · have b0 : (b : Ordinal.{u}) = 0 := by rw [← e, a0, mul_zero]
          rw [s 0 a (by rw [a0]; simp), s 0 b (by rw [b0]; simp)]; simp [f]
        · have a1 : (a : Ordinal.{u}) = 1 := by
            by_contra n1
            have two : (1 : Ordinal.{u}) + 1 ≤ a := Order.succ_le_of_lt (lt_of_le_of_ne (Order.one_le_iff_ne_zero.mpr a0) (Ne.symm n1))
            have : ω * (1 + 1) ≤ (b : Ordinal.{u}) := by rw [← e]; exact mul_le_mul_right two _
            rw [mul_add, mul_one] at this
            exact absurd (this.trans (Order.lt_succ_iff.mp (show (b : Ordinal.{u}) < Order.succ ω from b.2))) (not_le.mpr (lt_add_of_pos_right _ omega0_pos))
          have bω : (b : Ordinal.{u}) = ω := by rw [← e, a1, mul_one]
          rw [s 1 a (by rw [a1]; simp)]
          change _ = bar f b
          rw [bω, bar_big _ le_rfl]; simp [f]
      · rw [s 2 x (by rw [q]; simp), hm]; simp [f]
      · change bar f y = y
        rw [k, bar_big _ le_rfl]
    · exact absurd l (by rw [q, k]; exact lt_irrefl _)

end LogicUnity.CrossRepo.MainBenchMrp
