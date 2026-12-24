import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpAct
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMrpOld
import LogicUnity.CrossRepo.RoadCrossRootMainCoitCldStage

/-!
# The calculus `mrp` along the iterates of one measure

* `iter_copy`: **only the order of the indices matters.** Define the relations of the patterns from the maps M_α → M_γ of a measured structure M and the critical points. The copies among the
  critical points of M_α are then the copies in the world α, the same for every M.
* `iter_maps`: **which maps keep the patterns.** The map M_α → M_β that belongs to an increasing σ takes copies to copies iff σ is an embedding (`Scales`). `not_scales`: not every map does.
* `stage_scales`, `stage_movers`, `stage_copy`: **a stage of a stage gives the same patterns.** The indices α + j behave like the indices j, also if only the maps are allowed that fix all
  indices below α. `stage_points`: these are the indices of the critical points of the iterate of the stage M_α along β, seen in M_{α+β}.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb)
open LogicUnity.CrossRepo.MainCoitPart (Measured)
open LogicUnity.CrossRepo.MainBench (Level)

set_option autoImplicit false

universe u v w

/-! ### The relations in the iterates -/

section
variable {Ω : Type w} [LinearOrder Ω] (M : Measured Ω) {α β : Ordinal.{u}}

/-- Some map M_α → M_γ takes the critical point x to z and x' to at most z'. -/
def Goes (x x' : Iio α) (z z' : Ordinal.{u}) : Prop := ∃ (γ : Ordinal.{u}) (τ : Iio α → Iio γ) (h : StrictMono τ) (b : z < γ) (b' : z' < γ),
  M.ext h (M.seed x) = M.seed (⟨z, b⟩ : Iio γ) ∧ M.ext h (M.seed x') ≤ M.seed (⟨z', b'⟩ : Iio γ)

theorem goes_iff (x x' : Iio α) (z z' : Ordinal.{u}) : Goes M x x' z z' ↔ ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = z ∧ σ x' ≤ z' := by
  constructor
  · rintro ⟨γ, τ, h, b, b', e, l⟩
    rw [Measured.ext_seed] at e l
    exact ⟨fun z => τ z, fun _ _ l => h l, congrArg Subtype.val (M.seed_strict.injective e), (by have l' := M.seed_strict.le_iff_le.mp l; exact l')⟩
  · rintro ⟨σ, hσ, e, l⟩
    obtain ⟨B, hB⟩ := Ordinal.bddAbove_of_small (s := Set.range σ)
    have lt (z : Iio α) : σ z < Order.succ (max B z') := Order.lt_succ_of_le ((hB ⟨z, rfl⟩).trans (le_max_left _ _))
    refine ⟨Order.succ (max B z'), fun z => ⟨σ z, lt z⟩, fun _ _ h => hσ h, e ▸ lt x, Order.lt_succ_of_le (le_max_right _ _), ?_, ?_⟩
    · rw [Measured.ext_seed]; exact congrArg _ (Subtype.ext e)
    · rw [Measured.ext_seed]; exact M.seed_strict.monotone l

/-- `Easier`, by the maps between the iterates. -/
def ItEasier (x x' y y' : Iio α) : Prop := ∀ z z' : Ordinal.{u}, (x : Ordinal.{u}) ≤ z →
  Goes M y y' z z' → Goes M x x' z z'

/-- `Tight`, by the maps between the iterates. -/
def ItTight (x y : Iio α) : Prop := M.seed x < M.seed y ∧ ∀ z : Iio α, M.seed x ≤ M.seed z → M.seed z < M.seed y →
  ∃ (γ : Ordinal.{u}) (τ : Iio α → Iio γ) (h : StrictMono τ) (b : (z : Ordinal.{u}) < γ) (b' : (y : Ordinal.{u}) < γ),
    M.ext h (M.seed x) = M.seed (⟨z, b⟩ : Iio γ) ∧ M.ext h (M.seed y) = M.seed (⟨y, b'⟩ : Iio γ)

theorem itEasier_iff (x x' y y' : Iio α) : ItEasier M x x' y y' ↔ Easier x x' y y' := by
  refine forall₂_congr fun z z' => ?_
  rw [goes_iff, goes_iff]

theorem itTight_iff (x y : Iio α) : ItTight M x y ↔ Tight x y := by
  refine and_congr M.seed_strict.lt_iff_lt (forall_congr' fun z => ?_)
  rw [M.seed_strict.le_iff_le, M.seed_strict.lt_iff_lt]
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨γ, τ, h, b, b', e1, e2⟩
    refine ⟨fun z => τ z, fun _ _ l => h l, ?_, ?_⟩
    · rw [Measured.ext_seed] at e1; exact congrArg Subtype.val (M.seed_strict.injective e1)
    · rw [Measured.ext_seed] at e2; exact congrArg Subtype.val (M.seed_strict.injective e2)
  · rintro ⟨σ, hσ, e1, e2⟩
    obtain ⟨γ, τ, h, b, H⟩ := (shift_iff M (κ := Bool) (fun b => bif b then x else y) fun b => bif b then (z : Ordinal.{u}) else y).mp ⟨σ, hσ, fun b => by cases b <;> assumption⟩
    exact ⟨γ, τ, h, b true, b false, H true, H false⟩

/-- **Copies among the critical points of M_α**, with the relations defined from the maps between the iterates of M. -/
def ItCopy (D : Dat) (p : Fin D.1 → M.Iter (Iio α)) : Prop := ∃ c : Fin D.1 → Iio α, p = M.seed ∘ c ∧ StrictMono p ∧
  (∀ i j k l, i ≤ j → k ≤ l → ((i.val, j.val, k.val, l.val) ∈ D.2.1 ↔ ItEasier M (c i) (c j) (c k) (c l))) ∧ ∀ i j, i < j → ((i.val, j.val) ∈ D.2.2 ↔ ItTight M (c i) (c j))

/-- **Only the order of the indices matters**: the copies in M_α are the images of the copies in the world α, for every measured structure M. -/
theorem iter_copy (D : Dat) (c : Fin D.1 → Iio α) : ItCopy M D (M.seed ∘ c) ↔ Copy D c := by
  simp only [ItCopy, itEasier_iff, itTight_iff]
  constructor
  · rintro ⟨d, e, h, H⟩
    obtain rfl : c = d := funext fun i => M.seed_strict.injective (congrFun e i)
    exact ⟨fun i j l => M.seed_strict.lt_iff_lt.mp (h l), H⟩
  · rintro ⟨h, H⟩
    exact ⟨c, rfl, M.seed_strict.comp h, H⟩

/-- **Which maps between the iterates keep the patterns**: those that belong to embeddings of the indices. -/
theorem iter_maps {σ : Iio α → Iio β} (hσ : StrictMono σ) :
    (∀ D, Good D → ∀ p : Fin D.1 → M.Iter (Iio α), ItCopy M D p → ItCopy M D (M.ext hσ ∘ p)) ↔ Scales σ := by
  have e {n : ℕ} (c : Fin n → Iio α) : M.ext hσ ∘ (M.seed ∘ c) = M.seed ∘ (σ ∘ c) := funext fun i => M.ext_seed hσ (c i)
  rw [scales_iff]
  constructor
  · intro H D G c hc
    have := H D G _ ((iter_copy M D c).mpr hc)
    rw [e] at this
    exact (iter_copy M D _).mp this
  · rintro H D G _ h
    obtain ⟨c, rfl, -⟩ := id h
    rw [e]
    exact (iter_copy M D _).mpr (H D G c ((iter_copy M D c).mp h))

end

/-! ### Not every map keeps the patterns -/

/-- 0 ↦ 0, n ↦ n + 1. -/
noncomputable def hop (x : Iio (ω : Ordinal.{u})) : Iio (ω : Ordinal.{u}) := if (x : Ordinal.{u}) = 0 then x else ⟨x + 1, isSuccLimit_omega0.add_one_lt x.2⟩

/-- **An increasing map that is no embedding.** So some elementary maps between iterates do not keep the patterns. -/
theorem not_scales : StrictMono hop.{u} ∧ ¬ Scales hop.{u} := by
  constructor
  · intro x y l
    have l' : (x : Ordinal.{u}) < y := l
    refine Subtype.coe_lt_coe.mp ?_
    unfold hop
    have hy : (y : Ordinal.{u}) ≠ 0 := (zero_le.trans_lt l').ne'
    rw [if_neg hy]
    split_ifs with h
    · exact l'.trans (lt_add_of_pos_right _ one_pos)
    · change (x : Ordinal.{u}) + 1 < y + 1
      rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one]; exact Order.succ_lt_succ l'
  · rintro ⟨h, -, H⟩
    have o : (0 : Ordinal.{u}) + ω ^ (0 : Ordinal.{u}) < ω := by rw [zero_add, opow_zero]; exact one_lt_omega0
    have o' : (1 : Ordinal.{u}) + ω ^ (0 : Ordinal.{u}) < ω := by rw [opow_zero, one_add_one_eq_two]; exact_mod_cast natCast_lt_omega0 2
    have a := H ⟨0, omega0_pos⟩ 0 o
    have b := H ⟨1, one_lt_omega0⟩ 0 o'
    have h0 : (hop.{u} ⟨0, omega0_pos⟩ : Ordinal.{u}) = 0 := by simp [hop]
    have h1 : (hop.{u} ⟨0 + ω ^ (0 : Ordinal.{u}), o⟩ : Ordinal.{u}) = 2 := by simp [hop, one_add_one_eq_two]
    have h2 : (hop.{u} ⟨1 + ω ^ (0 : Ordinal.{u}), o'⟩ : Ordinal.{u}) = 3 := by
      simp only [hop, opow_zero, one_add_one_eq_two]
      rw [if_neg (by simp)]; exact two_add_one_eq_three
    have h3 : (hop.{u} ⟨1, one_lt_omega0⟩ : Ordinal.{u}) = 2 := by simp [hop, one_add_one_eq_two]
    rw [h1, h0, zero_add] at a
    rw [h2, h3, ← a] at b
    exact absurd b (by exact_mod_cast (show (3 : ℕ) ≠ 2 + 2 by decide))

/-! ### Stages of stages -/

section
variable {α β : Ordinal.{u}}

/-- The index α + j. -/
def shiftBy (α : Ordinal.{u}) (x : Iio β) : Iio (α + β) := ⟨α + x, (add_lt_add_iff_left α).mpr x.2⟩

/-- **The indices of the second stage are embedded.** -/
theorem stage_scales : Scales (shiftBy (β := β) α) :=
  ⟨id, fun _ _ _ _ l => l, fun x ε _ => (add_assoc α (x : Ordinal.{u}) (ω ^ ε)).symm⟩

/-- **The patterns of the second stage are the same.** -/
theorem stage_copy {D : Dat} (G : Good D) (c : Fin D.1 → Iio β) : Copy D (shiftBy α ∘ c) ↔ Copy D c := ⟨scales_reflect stage_scales, scales_copy stage_scales G⟩

/-- **The movers of the second stage**: a partial map of β belongs to a mover iff its shift by α belongs to a mover of α + β that fixes all indices below α. -/
theorem stage_movers {κ : Type v} (x : κ → Iio β) (y : κ → Ordinal.{u}) : (∃ σ : Iio β → Ordinal.{u}, Mover σ ∧ ∀ k, σ (x k) = y k) ↔
    ∃ σ : Iio (α + β) → Ordinal.{u}, Mover σ ∧ (∀ z : Iio (α + β), (z : Ordinal.{u}) < α → σ z = z) ∧ ∀ k, σ (shiftBy α (x k)) = α + y k := by
  constructor
  · rintro ⟨σ, hσ, H⟩
    have low (z : Iio (α + β)) (h : ¬ (z : Ordinal.{u}) < α) : (z : Ordinal.{u}) - α < β := by
      rw [← add_lt_add_iff_left α, Ordinal.add_sub_cancel_of_le (not_lt.mp h)]; exact z.2
    refine ⟨fun z => if h : (z : Ordinal.{u}) < α then z else α + σ ⟨z - α, low z h⟩, fun z z' l => ?_, fun z h => dif_pos h, fun k => ?_⟩
    · have l' : (z : Ordinal.{u}) < z' := l
      dsimp only
      split_ifs with h h' h'
      · exact l'
      · exact h.trans_le le_self_add
      · exact absurd (l'.trans h') h
      · refine (add_lt_add_iff_left α).mpr (hσ (Subtype.mk_lt_mk.mpr ?_))
        rw [← add_lt_add_iff_left α, Ordinal.add_sub_cancel_of_le (not_lt.mp h), Ordinal.add_sub_cancel_of_le (not_lt.mp h')]; exact l'
    · have h : ¬ (shiftBy α (x k) : Ordinal.{u}) < α := not_lt.mpr le_self_add
      dsimp only
      rw [dif_neg h, ← H k]
      exact congrArg (fun z => α + σ z) (Subtype.ext (Ordinal.add_sub_cancel α _))
  · rintro ⟨σ, hσ, -, H⟩
    have up (z : Iio β) : α ≤ σ (shiftBy α z) := le_self_add.trans (mover_ge hσ (shiftBy α z))
    refine ⟨fun z => σ (shiftBy α z) - α, fun z z' l => ?_, fun k => by dsimp only; rw [H k, Ordinal.add_sub_cancel]⟩
    rw [← add_lt_add_iff_left α, Ordinal.add_sub_cancel_of_le (up z), Ordinal.add_sub_cancel_of_le (up z')]
    exact hσ (Subtype.mk_lt_mk.mpr ((add_lt_add_iff_left α).mpr l))

end

/-! ### The critical points of the iterate of a stage -/

section
open LogicUnity.CrossRepo.MainCoitPart.Dir.Cld
open LogicUnity.CrossRepo.MainCoitPart.Dir (cst dS)
open LogicUnity.CrossRepo.MainCoitPart
open LogicUnity.CrossRepo.MainCoitPart.Stg (il ir il_mono ir_mono sum_cases)

variable {A : Type (u+1)} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u+1}}
variable (hE : Omc (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- **The iterate of the stage M_α along β is M_{α+β}**, and its critical point with index j is the critical point of M_{α+β} with index α + j. Here (L_δ[V], ∈, V) is a level with a normal
measure and ω·δ = δ, δ the type of A. -/
theorem stage_points (α β : Ordinal.{u}) (S : Stg hE H (Iio α)) : ∃ i : Str.Iso (dS S.omc.lims S.nor (Iio β)) (dS hE.lims H (Iio (α + β))),
    ∀ j : Iio β, i.e (pt S.omc S.nor j) = pt hE H (shiftBy α j) := by
  let r : (Iio α ⊕ₗ Iio β) → Iio (α + β) := fun x => match ofLex x with
    | .inl a => ⟨a, lt_of_lt_of_le (show (a : Ordinal.{u}) < α from a.2) le_self_add⟩
    | .inr b => shiftBy α b
  have hr : StrictMono r := by
    intro x y l
    rcases sum_cases (Iio α) x with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;> rcases sum_cases (Iio α) y with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · exact (by have l' := (il_mono (Iio α) (Iio β)).lt_iff_lt.mp l; exact l')
    · exact Subtype.mk_lt_mk.mpr (lt_of_lt_of_le (show (a : Ordinal.{u}) < α from a.2) le_self_add)
    · exact absurd l (not_lt.mpr (Sum.Lex.inl_lt_inr a' b).le)
    · exact (by have l' := (ir_mono (I := Iio α) (J := Iio β)).lt_iff_lt.mp l; exact Subtype.mk_lt_mk.mpr ((add_lt_add_iff_left α).mpr l'))
  have sr : Function.Surjective r := by
    intro z
    by_cases h : (z : Ordinal.{u}) < α
    · exact ⟨il (Iio α) (Iio β) ⟨z, h⟩, rfl⟩
    · refine ⟨ir ⟨z - α, ?_⟩, Subtype.ext (Ordinal.add_sub_cancel_of_le (not_lt.mp h))⟩
      change (z : Ordinal.{u}) - α < β
      rw [← add_lt_add_iff_left α, Ordinal.add_sub_cancel_of_le (not_lt.mp h)]; exact z.2
  obtain ⟨i, -, hi⟩ := stage_add hE H (Iio α) S (Iio β)
  obtain ⟨k, hk⟩ := iso_of_surj hE H hr sr
  refine ⟨i.trans k, fun j => ?_⟩
  change k.e (i.e _) = _
  rw [hi, hk]; rfl

end

end LogicUnity.CrossRepo.MainBenchMrp
