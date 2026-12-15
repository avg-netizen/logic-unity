import LogicUnity.CrossRepo.Gain2ClosedTypes

/-! **Closed types indexed by ordinals**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-TRANSFINITE-CLOSED-TYPES-draft.md`).

`TF α` enumerates the points of closed type `α`:
* `TF 0 = F₀`;
* for `α ≠ 0`, `TF α` enumerates `{w | ∀ β < α, ClosedOver (TF β) w}`.

So the successor type is the next closed type over the previous one (`range_TF_succ`),
and a limit type is the common range of the earlier types (`range_TF_limit`).
`TF_nat` identifies `TF k` with A-R1013's `Fk k`.

* `TF_cal`: every `TF α` is calibrated by the marker over its next-point function.
* `f0 α = TF α 0` is a normal function (`f0_normal`); its fixed points are the
  *diagonal* points `w ∈ range (TF w)` (`fixed_iff_mem_range_self`).
-/
namespace LogicUnity.CrossRepo.TransfiniteClosedTypes

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA5 (NextRange calibrate_next)
open LogicUnity.CrossRepo DepthHierarchy DepthLimits DeepCalibration Gain2Calibration
open LogicUnity.CrossRepo.Gain2ClosedTypes

private abbrev O := Ordinal.{0}

/-- The closed types indexed by ordinals. -/
noncomputable def TF (α : O) : Op :=
  if α = 0 then F0 else enumOrd {w : O | ∀ β (_ : β < α), ClosedOver (TF β) w}
termination_by α

theorem TF_zero : TF 0 = F0 := by rw [TF]; simp

/-- The points of the type `α ≠ 0`. -/
def S (α : O) : Set O := {w : O | ∀ β (_ : β < α), ClosedOver (TF β) w}

theorem TF_ne {α : O} (h : α ≠ 0) : TF α = enumOrd (S α) := by
  rw [TF]; simp [h]; rfl

theorem S_closed {α : O} (cal : ∀ β<α, Calibrates (TF β) (Delta (nxt (TF β)))) :
    ∀ t ⊆ S α,t.Nonempty → BddAbove t → sSup t ∈ S α := by
  intro t ht ne bdd β hβ
  exact closedOver_sSup (cal β hβ) t (fun w hw => ht hw β hβ) ne bdd

theorem S_unbounded {α : O} (hα : α ≠ 0) (cal : ∀ β<α, Calibrates (TF β) (Delta (nxt (TF β)))) :
    ¬ BddAbove (S α) := by
  rintro ⟨b,hb⟩
  have pos : (0:O)<α := pos_iff_ne_zero.2 hα
  let h : Op := fun x => ⨆ β : Set.Iio α, supE (ω^(x+1)) (Delta (nxt (TF β.1))) x
  have lim : ∀ x : O, IsSuccLimit ((ω:O)^(x+1)) :=
    fun x => Gain2ExactClosed1.omega_opow_limit (zero_le.trans_lt (lt_add_one x))
  have hh : Exp h := fun x =>
    (lt_supE (cal 0 pos) (lim x) x).trans_le
      (Ordinal.le_iSup (fun β : Set.Iio α => supE (ω^(x+1)) (Delta (nxt (TF β.1))) x) ⟨0,pos⟩)
  have mem : ∀ β (_ : β<α), ClosedOver (TF β) (Hier h 1 b) := by
    intro β hβ
    have step : ∀ x, 0<x → supE (ω^x) (Delta (nxt (TF β))) x ≤ h x := fun x _ =>
      (supE_le_supE (opow_le_opow_right omega0_pos le_self_add) _ x).trans
        (Ordinal.le_iSup (fun β : Set.Iio α => supE (ω^(x+1)) (Delta (nxt (TF β.1))) x) ⟨β,hβ⟩)
    exact (closedType_of_hier (cal β hβ) hh step b).2
  have sz := (closedType_of_hier (cal 0 pos) hh (fun x _ =>
    (supE_le_supE (opow_le_opow_right omega0_pos le_self_add) _ x).trans
      (Ordinal.le_iSup (fun β : Set.Iio α => supE (ω^(x+1)) (Delta (nxt (TF β.1))) x) ⟨0,pos⟩))
    b).1
  exact (hb mem).not_gt sz

/-- **Every closed type is calibrated.** -/
theorem TF_cal : ∀ α : O, Calibrates (TF α) (Delta (nxt (TF α))) := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    by_cases hα : α = 0
    · subst hα; rw [TF_zero]; exact cal_nxt calibrates_F0
    · have pos : (0:O)<α := pos_iff_ne_zero.2 hα
      have e := TF_ne hα
      have hn : Order.IsNormal (TF α) := by
        rw [e]; exact isNormal_enumOrd (S_closed ih) (S_unbounded hα ih)
      have rng : ∀ w, w ∈ Set.range (TF α) ↔ w ∈ S α := by
        intro w; rw [e,range_enumOrd (S_unbounded hα ih)]
      refine calibrate_next hn ?_ ?_ (nextRange_nxt hn)
      · exact Proofs.N61.epsilon_pos (((rng _).1 ⟨0,rfl⟩) 0 pos).1
      · intro θ hθ; exact (((rng θ).1 ⟨θ,hθ⟩) 0 pos).1

theorem TF_normal (α : O) : Order.IsNormal (TF α) := (TF_cal α).normal

/-- **The points of type `α ≠ 0`.** -/
theorem range_TF {α : O} (hα : α ≠ 0) (w : O) :
    w ∈ Set.range (TF α) ↔ ∀ β<α, ClosedOver (TF β) w := by
  rw [TF_ne hα,range_enumOrd (S_unbounded hα fun β _ => TF_cal β)]; rfl

theorem TF_eps (α i : O) : (ω:O)^(TF α i) = TF α i := by
  by_cases hα : α = 0
  · subst hα; rw [TF_zero]; exact ((mem_range_F0 (F0 i)).1 ⟨i,rfl⟩).1
  · exact ((range_TF hα _).1 ⟨i,rfl⟩ 0 (pos_iff_ne_zero.2 hα)).1

/-- A point closed over `TF α` is a point of type `α`. -/
theorem mem_of_closedOver {α w : O} (h : ClosedOver (TF α) w) : w ∈ Set.range (TF α) :=
  ⟨w,(good_depth 0).down (TF_cal α) _ (h.2 0 (Proofs.N61.epsilon_pos h.1))⟩

/-- Types are nested. -/
theorem range_TF_anti {β α : O} (hβ : β ≤ α) : Set.range (TF α) ⊆ Set.range (TF β) := by
  intro w hw
  rcases hβ.lt_or_eq with lt|rfl
  · exact mem_of_closedOver ((range_TF (pos_iff_ne_zero.1 (zero_le.trans_lt lt)) w).1 hw β lt)
  · exact hw

theorem S_succ_iff (α w : O) : (∀ β<α+1, ClosedOver (TF β) w) ↔ ClosedOver (TF α) w := by
  refine ⟨fun h => h α (lt_add_one α),fun h β hβ => ?_⟩
  rcases (Order.lt_add_one_iff.1 hβ).lt_or_eq with lt|rfl
  · exact (range_TF (pos_iff_ne_zero.1 (zero_le.trans_lt lt)) w).1 (mem_of_closedOver h) β lt
  · exact h

/-- **Successor types:** a point of type `α+1` is a point closed over `TF α`. -/
theorem range_TF_succ (α w : O) : w ∈ Set.range (TF (α+1)) ↔ ClosedOver (TF α) w := by
  rw [range_TF (by simp)]; exact S_succ_iff α w

/-- **Limit types:** the common points of the earlier types. -/
theorem range_TF_limit {l : O} (hl : IsSuccLimit l) (w : O) :
    w ∈ Set.range (TF l) ↔ ∀ β<l, w ∈ Set.range (TF β) := by
  refine ⟨fun h β hβ => range_TF_anti hβ.le h,fun h => ?_⟩
  rw [range_TF hl.ne_bot]
  intro β hβ
  have hs := hl.succ_lt hβ
  rw [Order.succ_eq_add_one] at hs
  exact (range_TF_succ β w).1 (h _ hs)

/-- `TF` extends A-R1013's finite closed types. -/
theorem TF_nat : ∀ k : ℕ, TF (k : O) = Fk k
  | 0 => by rw [Nat.cast_zero,TF_zero]; rfl
  | k+1 => by
    rw [Nat.cast_succ,TF_ne (by simp)]
    change _ = enumOrd {w | ClosedOver (Fk k) w}
    congr 1
    ext w
    change (∀ β<(k:O)+1, ClosedOver (TF β) w) ↔ _
    rw [S_succ_iff,TF_nat k]; rfl

/-! ### The first values `f0 α = TF α 0` -/

/-- The least point of each type. -/
noncomputable def f0 (α : O) : O := TF α 0

theorem TF_zero_le (α b : O) : f0 α ≤ TF α b := (TF_normal α).monotone zero_le

theorem f0_mem (α : O) : f0 α ∈ Set.range (TF α) := ⟨0,rfl⟩

theorem f0_strictMono : StrictMono f0 := by
  intro β α h
  have m := range_TF_anti (Order.add_one_le_of_lt h) (f0_mem α)
  have c := (range_TF_succ β _).1 m
  obtain ⟨b,hb⟩ := mem_of_closedOver c
  have pos : (0:O)<f0 α := Proofs.N61.epsilon_pos c.1
  calc f0 β = TF β 0 := rfl
    _ < TF β (f0 α) := (TF_normal β).strictMono pos
    _ = f0 α := (good_depth 0).down (TF_cal β) _ (c.2 0 pos)

theorem le_f0 (α : O) : α ≤ f0 α := f0_strictMono.le_apply

/-- The supremum of points of type `β` is a point of type `β`. -/
theorem iSup_mem {β : O} {ι : Type 1} [Small.{0} ι] [Nonempty ι] (u : ι → O) (hu : ∀ i, u i ∈ Set.range (TF β)) :
    (⨆ i, u i) ∈ Set.range (TF β) := by
  choose b hb using hu
  refine ⟨⨆ i, b i,?_⟩
  rw [(TF_normal β).map_iSup Ordinal.bddAbove_of_small]
  simp only [hb]

theorem f0_limit {l : O} (hl : IsSuccLimit l) {y : O} (hy : ∀ β<l, f0 β ≤ y) : f0 l ≤ y := by
  have pos : (0:O)<l := pos_iff_ne_zero.2 hl.ne_bot
  haveI : Nonempty (Set.Iio l) := ⟨⟨0,pos⟩⟩
  let s := ⨆ β : Set.Iio l, f0 β.1
  have mem : s ∈ Set.range (TF l) := by
    rw [range_TF_limit hl]
    intro β hβ
    have e : s = ⨆ γ : Set.Iio l, f0 (max β γ.1) := by
      apply le_antisymm
      · exact Ordinal.iSup_le fun γ : Set.Iio l => (f0_strictMono.monotone (le_max_right β γ.1)).trans
          (Ordinal.le_iSup (fun γ : Set.Iio l => f0 (max β γ.1)) γ)
      · exact Ordinal.iSup_le fun γ : Set.Iio l => Ordinal.le_iSup (fun γ : Set.Iio l => f0 γ.1)
          ⟨max β γ.1,max_lt hβ γ.2⟩
    rw [e]
    exact iSup_mem (fun γ : Set.Iio l => f0 (max β γ.1)) fun γ => range_TF_anti (le_max_left β γ.1) (f0_mem _)
  obtain ⟨b,hb⟩ := mem
  calc f0 l ≤ TF l b := TF_zero_le l b
    _ = s := hb
    _ ≤ y := Ordinal.iSup_le fun β => hy β.1 β.2

/-- **`α ↦ F_α(0)` is normal.** -/
theorem f0_normal : Order.IsNormal f0 :=
  isNormal_iff.2 ⟨f0_strictMono,fun _ hl _ hy => f0_limit hl hy⟩

/-- **Diagonal points.** `w` is a fixed point of `α ↦ F_α(0)` iff `w` is a point of type `w`. -/
theorem fixed_iff_mem_range_self (w : O) : f0 w = w ↔ w ∈ Set.range (TF w) := by
  refine ⟨fun h => by have m := f0_mem w; rwa [h] at m,fun ⟨b,hb⟩ => ?_⟩
  have h1 : f0 w ≤ w := (TF_zero_le w b).trans_eq hb
  exact le_antisymm h1 (le_f0 w)

end LogicUnity.CrossRepo.TransfiniteClosedTypes

#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypes.TF_cal
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypes.range_TF_succ
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypes.range_TF_limit
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypes.TF_nat
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypes.f0_normal
#print axioms LogicUnity.CrossRepo.TransfiniteClosedTypes.fixed_iff_mem_range_self
