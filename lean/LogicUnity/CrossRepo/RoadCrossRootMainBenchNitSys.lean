import LogicUnity.CrossRepo.RoadCrossRootMainBenchNitBase
import LogicUnity.CrossRepo.RoadCrossRootMainBenchMmpIter

/-!
# A named map along iterates: what holds for every system of iterates

`Its`: structures X_α for the ordinals α, a map X_α → X_γ for each increasing map of the indices, and points κ_x, x < α, that the maps take to points in the same way. The iterates of a level with one
normal measure are such a system (`RoadCrossRootMainBenchNitLev`).

* `takes_iff`: **the fact S x = y on the indices is the fact that the map X_α → X_γ given by S takes κ_x to κ_y**, for one γ, or for all γ that are long enough.
* `its_copy`: define copies among the points of X_α by the maps between the structures. They are the copies of `fam S` on the indices. So any two systems have the same patterns, at the same indices (`its_same`).
* `its_maps`: the map given by σ keeps copies iff σ is an embedding of `fam S`. `its_self`: the map given by S itself keeps them iff S 0 = 0, for S that takes steps to steps.
* `above_iff`, `above_shift`, `above_mul`: **what changes above an index β**: the copies that start at κ_β, with the same S, are the copies moved by β iff S β = β + S 0; for ξ ↦ ω·ξ iff ω·β = β.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb Right sm_lt)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc plc_succ cast_strict lnorm exists_sum right_nl sm_app)
open LogicUnity.CrossRepo.MainBench (Level)

set_option autoImplicit false
universe u w

/-- **Structures along the ordinals, with points and maps.** -/
structure Its where
  X : Ordinal.{u} → Type w
  lt : ∀ {α : Ordinal.{u}}, X α → X α → Prop
  map : ∀ {α γ : Ordinal.{u}} (σ : Iio α → Iio γ), StrictMono σ → X α → X γ
  pt : ∀ {α : Ordinal.{u}}, Iio α → X α
  lt_iff : ∀ {α : Ordinal.{u}} (x y : Iio α), lt (pt x) (pt y) ↔ x < y
  map_pt : ∀ {α γ : Ordinal.{u}} (σ : Iio α → Iio γ) (h : StrictMono σ) (x : Iio α), map σ h (pt x) = pt (σ x)

/-- The indices below α are indices below γ. -/
def inc {α γ : Ordinal.{u}} (h : α ≤ γ) (x : Iio α) : Iio γ := ⟨x, lt_of_lt_of_le (iio_lt x) h⟩

theorem inc_strict {α γ : Ordinal.{u}} (h : α ≤ γ) : StrictMono (inc h) := fun _ _ l => l

/-- S as a map of the indices below α to the indices below γ. -/
def res (S : Ordinal.{u} → Ordinal.{u}) {α γ : Ordinal.{u}} (h : ∀ x < α, S x < γ) (x : Iio α) : Iio γ := ⟨S x, h x (iio_lt x)⟩

theorem res_strict {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S) {α γ : Ordinal.{u}} (h : ∀ x < α, S x < γ) : StrictMono (res S h) := fun _ _ l => hS l

theorem exists_long (S : Ordinal.{u} → Ordinal.{u}) (α : Ordinal.{u}) : ∃ γ, α ≤ γ ∧ ∀ x < α, S x < γ := by
  obtain ⟨B, hB⟩ := Ordinal.bddAbove_of_small (s := Set.range fun x : Iio α => S x)
  exact ⟨max α (Order.succ B), le_max_left _ _, fun x hx => (Order.lt_succ_of_le (hB ⟨⟨x, hx⟩, rfl⟩)).trans_le (le_max_right _ _)⟩

namespace Its
variable (M : Its.{u, w}) {α β γ : Ordinal.{u}}

theorem pt_inj {x y : Iio α} (h : M.pt x = M.pt y) : x = y := by
  rcases lt_trichotomy x y with l | e | l
  · have := (M.lt_iff x y).mpr l; rw [h] at this; exact absurd ((M.lt_iff y y).mp this) (lt_irrefl _)
  · exact e
  · have := (M.lt_iff y x).mpr l; rw [h] at this; exact absurd ((M.lt_iff y y).mp this) (lt_irrefl _)

/-! ### The named map -/

variable {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S)

/-- **The map given by S takes p to q**: in some X_γ the image of p under the map X_α → X_γ given by S is the image of q under the map given by the inclusion of the indices. -/
def Takes (p q : M.X α) : Prop := ∃ (γ : Ordinal.{u}) (l : α ≤ γ) (h : ∀ x < α, S x < γ), M.map (res S h) (res_strict hS h) p = M.map (inc l) (inc_strict l) q

/-- **S x = y iff the map given by S takes κ_x to κ_y**, seen in any X_γ that is long enough. -/
theorem takes_at (l : α ≤ γ) (h : ∀ x < α, S x < γ) (x y : Iio α) : M.map (res S h) (res_strict hS h) (M.pt x) = M.map (inc l) (inc_strict l) (M.pt y) ↔ S x = y := by
  rw [M.map_pt, M.map_pt]
  exact ⟨fun e => congrArg Subtype.val (M.pt_inj e), fun e => congrArg M.pt (Subtype.ext e)⟩

theorem takes_iff (x y : Iio α) : M.Takes hS (M.pt x) (M.pt y) ↔ S x = y := by
  constructor
  · rintro ⟨γ, l, h, e⟩; exact (M.takes_at hS l h x y).mp e
  · intro e
    obtain ⟨γ, l, h⟩ := exists_long S α
    exact ⟨γ, l, h, (M.takes_at hS l h x y).mpr e⟩

/-! ### Copies, defined by the maps -/

/-- Some map X_α → X_γ takes the point x to z and x' to at most z'. -/
def Goes (x x' : Iio α) (z z' : Ordinal.{u}) : Prop := ∃ (γ : Ordinal.{u}) (τ : Iio α → Iio γ) (h : StrictMono τ) (b : z < γ) (b' : z' < γ),
  M.map τ h (M.pt x) = M.pt ⟨z, b⟩ ∧ ¬ M.lt (M.pt ⟨z', b'⟩) (M.map τ h (M.pt x'))

theorem goes_iff (x x' : Iio α) (z z' : Ordinal.{u}) : M.Goes x x' z z' ↔ ∃ σ : Iio α → Ordinal.{u}, Mover σ ∧ σ x = z ∧ σ x' ≤ z' := by
  constructor
  · rintro ⟨γ, τ, h, b, b', e, l⟩
    rw [M.map_pt] at e l
    rw [M.lt_iff, not_lt] at l
    exact ⟨fun z => τ z, fun _ _ l => h l, congrArg Subtype.val (M.pt_inj e), l⟩
  · rintro ⟨σ, hσ, e, l⟩
    obtain ⟨B, hB⟩ := Ordinal.bddAbove_of_small (s := Set.range σ)
    have lt (z : Iio α) : σ z < Order.succ (max B z') := Order.lt_succ_of_le ((hB ⟨z, rfl⟩).trans (le_max_left _ _))
    refine ⟨Order.succ (max B z'), fun z => ⟨σ z, lt z⟩, fun _ _ h => hσ h, e ▸ lt x, Order.lt_succ_of_le (le_max_right _ _), ?_, ?_⟩
    · rw [M.map_pt]; exact congrArg _ (Subtype.ext e)
    · rw [M.map_pt, M.lt_iff, not_lt]; exact l

/-- `Easier`, by the maps between the structures. -/
def Eas (x x' y y' : Iio α) : Prop := ∀ z z' : Ordinal.{u}, (x : Ordinal.{u}) ≤ z → M.Goes y y' z z' → M.Goes x x' z z'

/-- `Tight`, by the maps between the structures. -/
def Tgt (x y : Iio α) : Prop := M.lt (M.pt x) (M.pt y) ∧ ∀ z : Iio α, ¬ M.lt (M.pt z) (M.pt x) → M.lt (M.pt z) (M.pt y) →
  ∃ (γ : Ordinal.{u}) (τ : Iio α → Iio γ) (h : StrictMono τ) (b : (z : Ordinal.{u}) < γ) (b' : (y : Ordinal.{u}) < γ), M.map τ h (M.pt x) = M.pt ⟨z, b⟩ ∧ M.map τ h (M.pt y) = M.pt ⟨y, b'⟩

theorem eas_iff (x x' y y' : Iio α) : M.Eas x x' y y' ↔ Easier x x' y y' := by
  refine forall₂_congr fun z z' => ?_
  rw [goes_iff, goes_iff]

theorem tgt_iff (x y : Iio α) : M.Tgt x y ↔ Tight x y := by
  refine and_congr (M.lt_iff x y) (forall_congr' fun z => ?_)
  rw [M.lt_iff, M.lt_iff, not_lt]
  refine imp_congr_right fun _ => imp_congr_right fun _ => ?_
  constructor
  · rintro ⟨γ, τ, h, b, b', e1, e2⟩
    rw [M.map_pt] at e1 e2
    exact ⟨fun z => τ z, fun _ _ l => h l, congrArg Subtype.val (M.pt_inj e1), congrArg Subtype.val (M.pt_inj e2)⟩
  · rintro ⟨σ, hσ, e1, e2⟩
    obtain ⟨B, hB⟩ := Ordinal.bddAbove_of_small (s := Set.range σ)
    have lt (z : Iio α) : σ z < Order.succ B := Order.lt_succ_of_le (hB ⟨z, rfl⟩)
    refine ⟨Order.succ B, fun z => ⟨σ z, lt z⟩, fun _ _ h => hσ h, e1 ▸ lt x, e2 ▸ lt y, ?_, ?_⟩
    · rw [M.map_pt]; exact congrArg _ (Subtype.ext e1)
    · rw [M.map_pt]; exact congrArg _ (Subtype.ext e2)

/-- **Copies among the points of X_α**, with all relations defined by the maps between the structures: order, `Easier`, `Tight`, "the first point is the least point", and "the map given by S takes this
point to that one". -/
def ItCopy (P : Nam) (p : Fin P.1.1 → M.X α) : Prop := ∃ c : Fin P.1.1 → Iio α, p = M.pt ∘ c ∧ (∀ i j, i < j → M.lt (p i) (p j)) ∧
  (∀ i j k l, i ≤ j → k ≤ l → ((i.val, j.val, k.val, l.val) ∈ P.1.2.1 ↔ M.Eas (c i) (c j) (c k) (c l))) ∧ (∀ i j, i < j → ((i.val, j.val) ∈ P.1.2.2 ↔ M.Tgt (c i) (c j))) ∧
  (∀ i, i.val = 0 → ∀ z : Iio α, ¬ M.lt (M.pt z) (p i)) ∧ ∀ i j, gr P.2 i j → M.Takes hS (p i) (p j)

/-- **The copies in X_α are the copies of `fam S` on the indices.** -/
theorem its_copy (P : Nam) (c : Fin P.1.1 → Iio α) : M.ItCopy hS P (M.pt ∘ c) ↔ CopyN S P c := by
  have z0 (x : Iio α) : (∀ z : Iio α, ¬ M.lt (M.pt z) (M.pt x)) ↔ (x : Ordinal.{u}) = 0 := by
    simp only [M.lt_iff, not_lt]
    constructor
    · intro h; exact le_antisymm (h ⟨0, zero_le.trans_lt (iio_lt x)⟩) zero_le
    · intro h z; exact Subtype.coe_le_coe.mp (by rw [h]; exact zero_le)
  simp only [ItCopy, eas_iff, tgt_iff]
  constructor
  · rintro ⟨d, e, h1, h2, h3, h4, h5⟩
    obtain rfl : c = d := funext fun i => M.pt_inj (congrFun e i)
    exact ⟨⟨⟨fun i j l => (M.lt_iff _ _).mp (h1 i j l), h2, h3⟩, fun i hi => (z0 _).mp (h4 i hi)⟩, fun i j r => (M.takes_iff hS _ _).mp (h5 i j r)⟩
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    exact ⟨c, rfl, fun i j l => (M.lt_iff _ _).mpr (h1 l), h2, h3, fun i hi => (z0 _).mpr (h4 i hi), fun i j r => (M.takes_iff hS _ _).mpr (h5 i j r)⟩

theorem ItCopy.pts {P : Nam} {p : Fin P.1.1 → M.X α} (h : M.ItCopy hS P p) : ∃ c : Fin P.1.1 → Iio α, p = M.pt ∘ c ∧ CopyN S P c := by
  obtain ⟨c, rfl, -⟩ := id h; exact ⟨c, rfl, (M.its_copy hS P c).mp h⟩

/-- **Two systems have the same patterns**, at the same indices. Nothing is assumed about how they are related. -/
theorem its_same (M' : Its.{u, w}) (P : Nam) (c : Fin P.1.1 → Iio α) : M.ItCopy hS P (M.pt ∘ c) ↔ M'.ItCopy hS P (M'.pt ∘ c) :=
  (M.its_copy hS P c).trans (M'.its_copy hS P c).symm

/-- **Which maps between the structures keep the patterns.** -/
theorem its_maps {σ : Iio α → Iio β} (hσ : StrictMono σ) : (∀ P, GoodN P → ∀ p : Fin P.1.1 → M.X α, M.ItCopy hS P p → M.ItCopy hS P (M.map σ hσ ∘ p)) ↔ (fam S).Emb α β σ := by
  have e {n : ℕ} (c : Fin n → Iio α) : M.map σ hσ ∘ (M.pt ∘ c) = M.pt ∘ (σ ∘ c) := funext fun i => M.map_pt σ hσ (c i)
  refine Iff.trans ?_ (fam_recover S α β σ)
  constructor
  · intro H P c hc
    have := H P.1 P.2 _ ((M.its_copy hS P.1 c).mpr hc)
    exact (M.its_copy hS P.1 (σ ∘ c)).mp (e (n := P.1.1.1) c ▸ this)
  · intro H P g _ h
    obtain ⟨c, rfl, hc⟩ := h.pts
    rw [e]
    exact (M.its_copy hS P _).mpr (H ⟨P, g⟩ c hc)

/-- **The map given by S keeps the patterns that name S iff S 0 = 0**, for S that takes steps to steps. So it does for ξ ↦ ω·ξ, and does not for ξ ↦ β + ξ, β > 0. -/
theorem its_self {f : Ordinal.{u} → Ordinal.{u}} (H : StepMap S f) (α0 : 0 < α) (h : ∀ x < α, S x < γ) :
    (∀ P, GoodN P → ∀ p : Fin P.1.1 → M.X α, M.ItCopy hS P p → M.ItCopy hS P (M.map (res S h) (res_strict hS h) ∘ p)) ↔ S 0 = 0 :=
  (M.its_maps hS (res_strict hS h)).trans (self_emb H α0 h)

end Its

/-! ### Above an index β -/

section
variable {α β : Ordinal.{u}} (S : Ordinal.{u} → Ordinal.{u})

/-- A copy that starts at β in place of 0. -/
def CopyA (β : Ordinal.{u}) (P : Nam) {γ : Ordinal.{u}} (x : Fin P.1.1 → Iio γ) : Prop :=
  (Copy P.1 x ∧ ∀ i : Fin P.1.1, i.val = 0 → (x i : Ordinal.{u}) = β) ∧ ∀ i j : Fin P.1.1, gr P.2 i j → S (x i) = x j

/-- S seen from β: the map j ↦ S j on the indices β + j. -/
noncomputable def conj (β x : Ordinal.{u}) : Ordinal.{u} := β + S (x - β)

theorem conj_add (x : Ordinal.{u}) : conj S β (β + x) = β + S x := by rw [conj, Ordinal.add_sub_cancel]

/-- **Above β the patterns are the same with S seen from β.** -/
theorem above_conj {P : Nam} (g : Good P.1) (c : Fin P.1.1 → Iio α) : CopyA (conj S β) β P (shiftBy β ∘ c) ↔ CopyN S P c := by
  refine and_congr (and_congr (stage_copy g c) (forall₂_congr fun i _ => ?_)) (forall₂_congr fun i j => imp_congr_right fun _ => ?_)
  · change β + (c i : Ordinal.{u}) = β ↔ _
    exact ⟨fun e => (add_right_inj β).mp (e.trans (add_zero β).symm), fun e => by rw [e, add_zero]⟩
  · change conj S β (β + c i) = β + c j ↔ _
    rw [conj_add, add_right_inj]

variable {S}

/-- S commutes with the shift by β iff S β = β + S 0. -/
theorem commute_iff {f : Ordinal.{u} → Ordinal.{u}} (H : StepMap S f) : (∀ x, S (β + x) = β + S x) ↔ S β = β + S 0 := by
  constructor
  · intro h; simpa using h 0
  · intro h x
    have e : S (β + x) = S β + lift f x := by
      rw [(stepMap_iff H.1).mp H (β + x), (stepMap_iff H.1).mp H β, add_assoc]
      congr 1
      obtain ⟨L, rfl⟩ := exists_sum β
      obtain ⟨M, rfl⟩ := exists_sum x
      rw [← smA_app, lift_sm H.1, lift_sm H.1, lift_sm H.1, smA_app]
    rw [e, h, add_assoc, ← (stepMap_iff H.1).mp H x]

/-- **With the same S the patterns above β are the same iff S β = β + S 0.** -/
theorem above_iff {f : Ordinal.{u} → Ordinal.{u}} (H : StepMap S f) :
    (∀ (α : Ordinal.{u}) (P : Nam), GoodN P → ∀ c : Fin P.1.1 → Iio α, CopyA S β P (shiftBy β ∘ c) ↔ CopyN S P c) ↔ S β = β + S 0 := by
  constructor
  · intro h
    let α := Order.succ (S 0)
    have a0 : (0 : Ordinal.{u}) < α := zero_le.trans_lt (Order.lt_succ (S 0))
    obtain ⟨P, c, hc, sub, full⟩ := fam_full S (α := α) (Set.toFinite {(⟨0, a0⟩ : Iio α), ⟨S 0, Order.lt_succ (S 0)⟩})
    obtain ⟨i, hi⟩ := sub (Or.inl rfl)
    obtain ⟨j, hj⟩ := sub (Or.inr rfl)
    have := ((h α P.1 P.2 c).mpr hc).2 i j (full i j (by rw [hi, hj]))
    change S (β + c i) = β + c j at this
    rw [hi, hj] at this
    simpa using this
  · intro h α P g c
    have k := (commute_iff H).mpr h
    refine Iff.trans ?_ (above_conj S (β := β) g.1 c)
    refine and_congr_right fun _ => forall₂_congr fun i j => imp_congr_right fun _ => ?_
    change S (β + c i) = β + c j ↔ conj S β (β + c i) = β + c j
    rw [conj_add, k]

/-- For ξ ↦ β' + ξ: iff β' and β commute. For ξ ↦ ω·ξ: iff ω·β = β. -/
theorem above_shift (β' β : Ordinal.{u}) : (∀ (α : Ordinal.{u}) (P : Nam), GoodN P → ∀ c : Fin P.1.1 → Iio α, CopyA (fun x => β' + x) β P (shiftBy β ∘ c) ↔ CopyN (fun x => β' + x) P c) ↔
    β' + β = β + β' := by
  have H : StepMap (fun x => β' + x) id := ⟨strictMono_id, fun x ε => (add_assoc _ _ _).symm⟩
  simpa using above_iff (β := β) H

theorem above_mul (β : Ordinal.{u}) : (∀ (α : Ordinal.{u}) (P : Nam), GoodN P → ∀ c : Fin P.1.1 → Iio α, CopyA (fun x => ω * x) β P (shiftBy β ∘ c) ↔ CopyN (fun x => ω * x) P c) ↔ ω * β = β := by
  have H : StepMap (fun x : Ordinal.{u} => ω * x) (bar Nat.succ) := by
    have := mv_step [] (h := Nat.succ) fun _ _ h => Nat.succ_lt_succ h
    rwa [mv_mul] at this
  simpa using above_iff (β := β) H

end

end LogicUnity.CrossRepo.MainBenchMrp
