import LogicUnity.CrossRepo.RoadWeakBaseOmrSen
import LogicUnity.CrossRepo.RoadWeakBaseOmrRep
/-! Second reading of `RoadWeakBaseOmr*`: controls. -/
universe u
namespace LogicUnity.CrossRepo.WeakBase.Omr.Ctl
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Res LogicUnity.CrossRepo.WeakBase.Reb LogicUnity.CrossRepo.WeakBase.Omc LogicUnity.CrossRepo.WeakBase.Std LogicUnity.CrossRepo.WeakBase.Omr Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp (rep ClS IsoS HasType)
set_option autoImplicit false

/-- 1. The worlds with names, below: each countable order type κ is one of a pair (D, L), and this pair is a well-order. -/
theorem world_ex (κ : Ordinal.{0}) (h : κ.card ≤ Cardinal.aleph0) : ∃ D L φ, WO (𝔐 := standard) D L ∧ Rk D L φ κ := by
  classical
  have c : Cardinal.mk κ.ToType ≤ Cardinal.aleph0 := by rw [Cardinal.mk_toType]; exact h
  obtain ⟨f⟩ : Nonempty (κ.ToType ↪ ℕ) := by
    have := Cardinal.mk_le_aleph0_iff.mp c
    exact ⟨⟨_, (exists_injective_nat κ.ToType).choose_spec⟩⟩
  let D : Set ℕ := range f
  let L : Set ℕ := {e | ∃ x y, x < y ∧ e = pr (f x) (f y)}
  have lt (x y : κ.ToType) : Lt L (f x) (f y) ↔ x < y := by
    constructor
    · rintro ⟨x', y', h, e⟩
      obtain ⟨e1, e2⟩ := RCA0.pair_inj (𝔐 := standard) e
      rwa [f.injective e1, f.injective e2]
    · intro h; exact ⟨x, y, h, rfl⟩
  have C : Cod κ.ToType f D L := ⟨fun n => Iff.rfl, fun x y => lt x y⟩
  have w : WO (𝔐 := standard) D L := (wo_true C).mpr ⟨wellFounded_lt⟩
  let φ (n : ℕ) : Ordinal.{0} := if h : ∃ x, f x = n then typein (α := κ.ToType) (· < ·) h.choose else 0
  have hφ (x : κ.ToType) : φ (f x) = typein (α := κ.ToType) (· < ·) x := by
    have h : ∃ y, f y = f x := ⟨x, rfl⟩
    show (if h : ∃ y, f y = f x then _ else _) = _
    rw [dif_pos h, f.injective h.choose_spec]
  refine ⟨D, L, φ, w, fun a b ha hb => ?_, fun o => ⟨?_, fun ho => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := ha; obtain ⟨y, rfl⟩ := hb
    rw [hφ, hφ, typein_lt_typein]; exact lt x y
  · rintro ⟨a, ⟨x, rfl⟩, rfl⟩
    rw [hφ]; have := typein_lt_type (α := κ.ToType) (· < ·) x; rwa [type_toType] at this
  · obtain ⟨x, rfl⟩ := typein_surj (α := κ.ToType) (· < ·) (o := o) (by rwa [type_toType])
    exact ⟨f x, ⟨x, rfl⟩, hφ x⟩

/-- 2. Above: a world with names has a countable order type. -/
theorem world_ct {D L : Set ℕ} {φ : ℕ → Ordinal.{0}} {κ : Ordinal.{0}} (R : Rk D L φ κ) : κ.card ≤ Cardinal.aleph0 := by
  have s : Iio κ ⊆ range φ := fun o ho => by obtain ⟨a, -, e⟩ := (R.on o).mpr ho; exact ⟨a, e⟩
  have := (Set.countable_range φ).mono s
  have h := Cardinal.mk_le_aleph0_iff.mpr this.to_subtype
  rwa [Ordinal.mk_Iio_ordinal, ← Cardinal.lift_aleph0.{1,0}, Cardinal.lift_le] at h

section
variable {𝔐 : Model.{u}} [RCA0 𝔐]
/-- 3. The types in `ResB` are the types for β = 0 (the head of `Rep` says so). -/
theorem typ_zero (D L : Set 𝔐.N) (s t : 𝔐.N) : Typ D L s t ↔ TypB D L 0 s t := Iff.rfl
theorem minP_zero (D L Θ : Set 𝔐.N) (m s : 𝔐.N) : MinP D L m Θ s ↔ MinB D L 0 m Θ s := Iff.rfl
theorem lea_zero (D L : Set 𝔐.N) (m t s : 𝔐.N) : Lea D L m t s ↔ LeaT D L 0 m t s := Iff.rfl
end

/-- 4. `InvS` is the hypothesis `inv` of `closed_parts`: the theorem takes it as it stands. -/
theorem invS_parts {S : Ordinal.{0} → Ordinal.{0}} (h : MainBenchMrp.Shift S) {m : ℕ} (hm : 0 < m) (Φ : ∀ α : Ordinal.{0}, (Fin m → Iio α) → Prop) (inv : Sys.InvS S m Φ) :
    ∃ T : Set (Σ P : (rep S).Pat, Fin m → Fin ((rep S).size P)), T.Finite ∧
      ∀ (α : Ordinal.{0}) (ρ : Fin m → Iio α), Minimal (Φ α) ρ ↔ ∃ q ∈ T, ∃ c : Fin ((rep S).size q.1) → Iio α, (rep S).LeastCopy q.1 α c ∧ ρ = c ∘ q.2 := by
  obtain ⟨T, a, -, b, -⟩ := MainBenchMrp.closed_parts h hm Φ inv
  exact ⟨T, a, b⟩

end LogicUnity.CrossRepo.WeakBase.Omr.Ctl

namespace LogicUnity.CrossRepo.WeakBase.Omr
#print axioms Ctl.world_ex
#print axioms Ctl.world_ct
#print axioms Ctl.invS_parts
#print axioms leaFM_iff
#print axioms leaFM_iff_fst
#print axioms closedM_true
#print axioms copM_true
#print axioms keepM_emb
#print axioms keepB_emb
#print axioms typM_true
#print axioms typB_true
#print axioms leaM_true
#print axioms leaT_true
#print axioms partsM_true
#print axioms partsB_true
#print axioms leaFM_prv
#print axioms fstM_prv
#print axioms isoM_prv
#print axioms isoB_prv
#print axioms repM_prv
#print axioms repB_prv
end LogicUnity.CrossRepo.WeakBase.Omr
