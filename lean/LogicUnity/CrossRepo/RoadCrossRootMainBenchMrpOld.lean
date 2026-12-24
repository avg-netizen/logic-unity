import LogicUnity.CrossRepo.RoadCrossRootMainBenchMrpSub
import LogicUnity.CrossRepo.RoadCrossRootMainBenchContDef
import LogicUnity.CrossRepo.RoadCrossRootMainCoitPartStructure

/-!
# The intended structure, and the older level of closed patterns with movers

* `shift_iff`: **movers are the maps between iterates.** For every measured structure M: finitely many pairs of indices belong to a mover iff some map M_α → M_γ that follows an increasing map
  of the indices takes the critical points with the first indices to those with the second ones.
* `closedMovers_few`: **the level `closedMovers` has finitely many kinds of patterns for each size.**
* `old_all`: every finite set of indices is a copy of a pattern with the condition `Closed`. So `Closed` is a condition on patterns and gives no kind of closed sets.
* `old_blind`: every pattern with movers that has the copy 0, ω, ω + 1 has the copy 0, 1, 2. So no pattern of the older level says that a set is the closed set 0, ω, ω + 1.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (pl Closed Gaps closedMovers)
open LogicUnity.CrossRepo.MainCoitPart (Measured)
open LogicUnity.CrossRepo.MainBench (Level)

set_option autoImplicit false

universe u v w

/-! ### Movers and the maps between iterates -/

/-- **Movers are the maps between iterates that follow the indices**, seen on the critical points. -/
theorem shift_iff {Ω : Type w} [LinearOrder Ω] (M : Measured Ω) {α : Ordinal.{u}} {κ : Type v} (x : κ → Iio α) (y : κ → Ordinal.{u}) :
    (∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ ∀ k, σ (x k) = y k) ↔
      ∃ (γ : Ordinal.{u}) (τ : Iio α → Iio γ) (h : StrictMono τ) (b : ∀ k, y k < γ), ∀ k, M.ext h (M.seed (x k)) = M.seed (⟨y k, b k⟩ : Iio γ) := by
  constructor
  · rintro ⟨σ, hσ, H⟩
    obtain ⟨B, hB⟩ := Ordinal.bddAbove_of_small (s := Set.range σ)
    have l (z : Iio α) : σ z < Order.succ B := Order.lt_succ_of_le (hB ⟨z, rfl⟩)
    refine ⟨Order.succ B, fun z => ⟨σ z, l z⟩, fun _ _ h => hσ h, fun k => H k ▸ l _, fun k => ?_⟩
    rw [Measured.ext_seed]; exact congrArg _ (Subtype.ext (H k))
  · rintro ⟨γ, τ, h, b, H⟩
    refine ⟨fun z => τ z, fun _ _ l => h l, fun k => ?_⟩
    have := H k
    rw [Measured.ext_seed] at this
    exact congrArg Subtype.val (M.seed_strict.injective this)

/-! ### The older level -/

/-- **Finitely many kinds for each size.** A copy depends only on the set of partial maps of the pattern. -/
theorem closedMovers_few : closedMovers.{u}.Few := by
  intro n
  let f (A : Set (Fin n → Fin n → Prop)) (w : closedMovers.{u}.World) : Set (Fin n → Iio w.1) :=
    {c | StrictMono c ∧ ∀ R ∈ A, ∃ σ : Iio w.1 → Iio w.1, StrictMono σ ∧ ∀ i j, R i j → σ (c i) = c j}
  refine (Set.finite_range f).subset ?_
  rintro C ⟨⟨⟨k, l⟩, h⟩, e, rfl⟩
  have e : k = n := e
  subst e
  refine ⟨Set.range (rel (k, l)), funext fun w => Set.ext fun c => ?_⟩
  exact and_congr_right fun _ => ⟨fun H a => H _ ⟨a, rfl⟩, fun H R ⟨a, e⟩ => e ▸ H a⟩

/-- The pattern without maps is closed. -/
theorem closed_free (m : ℕ) : Closed (m, []) := by
  refine ⟨List.replicate (m-1) 0, mem_box.mpr ⟨by simp, fun x hx => ?_⟩, by simp, fun i _ => .inl ?_, ?_⟩
  · obtain ⟨h0, rfl⟩ := List.mem_replicate.mp hx
    change 0 < m; omega
  · simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  · intro l hl; exact absurd hl List.not_mem_nil

/-- **Every finite set of indices is a copy of a pattern with the condition `Closed`.** -/
theorem old_all (w : closedMovers.{u}.World) {S : Set (closedMovers.{u}.Pt w)} (hS : S.Finite) :
    ∃ (D : closedMovers.{u}.Pat) (c : Fin (closedMovers.size D) → closedMovers.{u}.Pt w), closedMovers.Copy D w c ∧ Set.range c = S := by
  obtain ⟨n, x, hx, e⟩ := exists_tuple (α := w.1) hS
  exact ⟨⟨(n, []), closed_free n⟩, x, ⟨hx, fun a => absurd a.2 List.not_mem_nil⟩, e⟩

section
variable {α : Ordinal.{u}}

/-- **Every pattern with movers that has the copy 0, ω, ω + 1 has the copy 0, 1, 2.** -/
theorem old_blind {ι : Type v} {G : ι → Fin 3 → Fin 3 → Prop} {ρ τ : Fin 3 → Iio α} (h0 : (ρ 0 : Ordinal.{u}) = 0) (h1 : (ρ 1 : Ordinal.{u}) = ω) (h2 : (ρ 2 : Ordinal.{u}) = ω + 1)
    (ht : ∀ i, (τ i : Ordinal.{u}) = i.val) (E : Ext G ρ) : StrictMono τ ∧ Ext G τ := by
  have hτ : StrictMono τ := fun i j l => Subtype.coe_lt_coe.mp (by rw [ht, ht]; exact Nat.cast_lt.mpr l)
  have hρ : StrictMono ρ := by
    have a : ρ 0 < ρ 1 := Subtype.coe_lt_coe.mp (by rw [h0, h1]; exact omega0_pos)
    have b : ρ 1 < ρ 2 := Subtype.coe_lt_coe.mp (by rw [h1, h2]; exact lt_add_of_pos_right _ one_pos)
    refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
    fin_cases i
    exacts [a, b]
  have ωα : ω ≤ α := h1 ▸ (ρ 1).2.le
  refine ⟨hτ, (ext_iff hτ).mpr fun a i j g => ?_⟩
  obtain ⟨k1, -, k3⟩ := (ext_iff hρ).mp E a i j g
  refine ⟨k1, ?_, fun i' j' g' l => ?_⟩
  · rw [ht, ht]; exact (add_le_add_right (Ordinal.sub_le_self _ _) _).trans (nat_add_omega ωα _).le
  · have k := k3 i' j' g' l
    have jj : j ≤ j' := hρ.le_iff_le.mp (Subtype.coe_le_coe.mp (le_self_add.trans k))
    have st : i < i' → j < j' := fun l => hρ.lt_iff_lt.mp (Subtype.coe_lt_coe.mp ((lt_add_of_pos_right _ (pos_iff_ne_zero.mpr (sub_pos' (hρ l)))).trans_le k))
    rw [ht, ht, ht, ht, ← Ordinal.natCast_sub, ← Nat.cast_add, Nat.cast_le]
    by_cases two : i = 0 ∧ i' = 2
    · obtain ⟨rfl, rfl⟩ := two
      rw [h0, h2, Ordinal.sub_zero] at k
      have n1 : j' ≠ 1 := by
        rintro rfl
        rw [h1] at k
        exact absurd (le_add_self.trans k) (not_le.mpr (lt_add_of_pos_right _ one_pos))
      have n2 : j ≠ 1 := by
        rintro rfl
        have : j' = 2 := by have := st (by decide); omega
        rw [this, h1, h2, add_le_add_iff_left] at k
        exact absurd (le_self_add.trans k) (not_le.mpr one_lt_omega0)
      have := st (by decide)
      omega
    · rcases l.eq_or_lt with rfl | l
      · omega
      · have := st l; omega

end

end LogicUnity.CrossRepo.MainBenchMrp
