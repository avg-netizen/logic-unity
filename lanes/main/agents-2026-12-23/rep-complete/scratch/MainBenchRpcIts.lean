import LogicUnity.CrossRepo.RoadCrossRootMainBenchNitTwo
import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpExt

/-!
# The patterns of closed sets along iterates

The patterns of `rep S` say more than those of `fam S`: a point without a named preimage is no value of S. Along a system of iterates (`Its`) this is said by the maps: no point is taken to it by the map
given by S.

* `its_copyE`: the copies defined by the maps are the copies of `rep S` on the indices; `its_sameE`, `two_sameE`: so all systems, and any two levels, have the same patterns at the same indices.
* `its_mapsE`: the map given by σ keeps them iff σ is an embedding of `rep S`.
* `its_selfE`: **the map given by S itself keeps them iff S x = x for all x < α.** This differs from `fam S`, where S 0 = 0 is enough.
* `above_conjE`, `above_iffE`, `stage_patternsE`: above an index β the patterns are those of β + j ↦ β + S j, and those of S itself iff S β = β + S 0, **if only values S z with z ≥ β are counted**. `above_below`:
  for ξ ↦ β + ξ the point β is the value of a point below β, so the clause is needed.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb Right sm_lt)
open LogicUnity.CrossRepo.MainCoitPart
open LogicUnity.CrossRepo.MainCoitPart.Dir
open LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open LogicUnity.CrossRepo.MainCoitPart.Rel

set_option autoImplicit false
universe u w

namespace Its
variable (M : Its.{u, w}) {α β γ : Ordinal.{u}} {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S)

/-- **Copies with "is no value"**: no point is taken to p_j by the map given by S, unless this is named. -/
def ItCopyE (P : Nam) (p : Fin P.1.1 → M.X α) : Prop := M.ItCopy hS P p ∧ ∀ j, (∃ z : Iio α, M.Takes hS (M.pt z) (p j)) → ∃ i, gr P.2 i j

/-- **They are the copies of `rep S` on the indices.** -/
theorem its_copyE (P : Nam) (c : Fin P.1.1 → Iio α) : M.ItCopyE hS P (M.pt ∘ c) ↔ CopyE S P c := by
  refine and_congr (M.its_copy hS P c) (forall_congr' fun j => imp_congr_left ?_)
  constructor
  · rintro ⟨z, h⟩; exact ⟨z, (M.takes_iff hS _ _).mp h⟩
  · rintro ⟨z, h⟩; exact ⟨⟨z, (hS.le_apply.trans_eq h).trans_lt (c j).2⟩, (M.takes_iff hS _ _).mpr h⟩

theorem its_sameE (M' : Its.{u, w}) (P : Nam) (c : Fin P.1.1 → Iio α) : M.ItCopyE hS P (M.pt ∘ c) ↔ M'.ItCopyE hS P (M'.pt ∘ c) :=
  (M.its_copyE hS P c).trans (M'.its_copyE hS P c).symm

/-- **Which maps between the structures keep the patterns of closed sets.** -/
theorem its_mapsE {σ : Iio α → Iio β} (hσ : StrictMono σ) : (∀ P, GoodN P → ∀ p : Fin P.1.1 → M.X α, M.ItCopyE hS P p → M.ItCopyE hS P (M.map σ hσ ∘ p)) ↔ (rep S).Emb α β σ := by
  have e {n : ℕ} (c : Fin n → Iio α) : M.map σ hσ ∘ (M.pt ∘ c) = M.pt ∘ (σ ∘ c) := funext fun i => M.map_pt σ hσ (c i)
  refine Iff.trans ?_ (rep_recover hS α β σ)
  constructor
  · intro H P c hc
    have := H P.1 P.2 _ ((M.its_copyE hS P.1 c).mpr hc)
    exact (M.its_copyE hS P.1 (σ ∘ c)).mp (e (n := P.1.1.1) c ▸ this)
  · intro H P g _ h
    obtain ⟨c, rfl, -⟩ := h.1.pts
    rw [e]
    exact (M.its_copyE hS P _).mpr (H ⟨P, g⟩ c ((M.its_copyE hS P c).mp h))

/-- **The map given by S itself keeps them only if S is the identity below α.** Each S y is a value, so each y has to be one. -/
theorem its_selfE {f : Ordinal.{u} → Ordinal.{u}} (H : StepMap S f) (h : ∀ x < α, S x < γ) :
    (∀ P, GoodN P → ∀ p : Fin P.1.1 → M.X α, M.ItCopyE hS P p → M.ItCopyE hS P (M.map (res S h) (res_strict hS h) ∘ p)) ↔ ∀ x < α, S x = x := by
  refine (M.its_mapsE hS (res_strict hS h)).trans ⟨fun E => ?_, fun E => ?_⟩
  · intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hx
      obtain ⟨z, e⟩ := E.2.2.2 ⟨x, hx⟩ ⟨x, rfl⟩
      have e : S z = x := e
      rcases (hS.le_apply.trans_eq e : z ≤ x).eq_or_lt with q | q
      · rwa [q] at e
      · exact absurd ((ih z q (q.trans hx)).symm.trans e) q.ne
  · refine ⟨⟨f, fun _ _ _ _ l => H.1 l, fun x ε k => H.2 x ε⟩, fun x hx => ?_, fun x y e => congrArg S e, fun y _ => ⟨y, E y y.2⟩⟩
    change S x = 0
    rw [E x x.2, hx]

end Its

/-! ### Above an index -/

section
variable {α β : Ordinal.{u}} (S : Ordinal.{u} → Ordinal.{u})

/-- A copy that starts at β, with "is no value S z with z ≥ β". -/
def CopyAE (β : Ordinal.{u}) (P : Nam) {γ : Ordinal.{u}} (x : Fin P.1.1 → Iio γ) : Prop := CopyA S β P x ∧ ∀ j, (∃ z, β ≤ z ∧ S z = x j) → ∃ i, gr P.2 i j

/-- **Above β the patterns are the same with S seen from β.** -/
theorem above_conjE {P : Nam} (g : Good P.1) (c : Fin P.1.1 → Iio α) : CopyAE (conj S β) β P (shiftBy β ∘ c) ↔ CopyE S P c := by
  refine and_congr (above_conj S g c) (forall_congr' fun j => imp_congr_left ?_)
  change (∃ z, β ≤ z ∧ conj S β z = β + c j) ↔ _
  constructor
  · rintro ⟨z, l, e⟩
    exact ⟨z - β, (add_right_inj β).mp e⟩
  · rintro ⟨z, e⟩; exact ⟨β + z, le_self_add, by rw [conj_add, e]⟩

variable {S}

/-- **With the same S the patterns above β are the same iff S β = β + S 0**, as for `fam S`. -/
theorem above_iffE {f : Ordinal.{u} → Ordinal.{u}} (H : StepMap S f) (hS : StrictMono S) :
    (∀ (α : Ordinal.{u}) (P : Nam), GoodN P → ∀ c : Fin P.1.1 → Iio α, CopyAE S β P (shiftBy β ∘ c) ↔ CopyE S P c) ↔ S β = β + S 0 := by
  constructor
  · intro h
    let α := Order.succ (S 0)
    have a0 : (0 : Ordinal.{u}) < α := zero_le.trans_lt (Order.lt_succ (S 0))
    obtain ⟨P, (c : Fin P.1.1.1 → Iio α), s, hc, e, -⟩ := hull_copyE hS (m := 2) (by omega) ![(⟨0, a0⟩ : Iio α), ⟨S 0, Order.lt_succ (S 0)⟩]
    have hc : CopyE S P.1 c := hc
    have h0 : (c (s 0) : Ordinal.{u}) = 0 := (congrArg Subtype.val (congrFun e 0)).symm
    have h1 : (c (s 1) : Ordinal.{u}) = S 0 := (congrArg Subtype.val (congrFun e 1)).symm
    have := ((h α P.1 P.2 c).mpr hc).1.2 (s 0) (s 1) ((copyE_iff hS hc _ _).mp (by rw [h0, h1]))
    change S (β + c (s 0)) = β + c (s 1) at this
    rwa [h0, h1, add_zero] at this
  · intro h α P g c
    have k := (commute_iff H).mpr h
    refine Iff.trans ?_ (above_conjE S (β := β) g.1 c)
    refine and_congr (and_congr_right fun _ => forall₂_congr fun i j => imp_congr_right fun _ => ?_) (forall_congr' fun j => imp_congr_left (exists_congr fun z => and_congr_right fun l => ?_))
    · change S (β + c i) = β + c j ↔ conj S β (β + c i) = β + c j
      rw [conj_add, k]
    · rw [conj, ← k, Ordinal.add_sub_cancel_of_le l]

/-- For ξ ↦ β + ξ and the index β itself: β is a value, but of no point from β on. So with values of all points the patterns above β are not the same, though S β = β + S 0. -/
theorem above_below (h : β ≠ 0) : (∃ z, β + z = β) ∧ ¬ ∃ z, β ≤ z ∧ β + z = β := by
  refine ⟨⟨0, add_zero β⟩, ?_⟩
  rintro ⟨z, l, e⟩
  obtain rfl : z = 0 := (add_right_inj β).mp (e.trans (add_zero β).symm)
  exact h (le_antisymm l zero_le)

end

/-! ### Levels -/

section
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}} (hE : Order.IsSuccLimit (typeLT A)) (H : NormalAt V (place c) (typeLT A))

/-- **Two levels have the same patterns of closed sets**, along every α, at the same indices. -/
theorem two_sameE {B : Type u} [LinearOrder B] [WellFoundedLT B] {c' : B} {V' : Set ZFSet.{u}} (hE' : Order.IsSuccLimit (typeLT B)) (H' : NormalAt V' (place c') (typeLT B))
    {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S) {α : Ordinal.{u}} (P : Nam) (x : Fin P.1.1 → Iio α) :
    (aleIts hE H).ItCopyE hS P (kpt hE H ∘ x) ↔ (aleIts hE' H').ItCopyE hS P (kpt hE' H' ∘ x) := (aleIts hE H).its_sameE hS (aleIts hE' H') P x

/-- **The iterate of a stage** has the same patterns at its own indices. At the indices of the first level they start at β, and S becomes β + j ↦ β + S j. -/
theorem stage_patternsE {β : Ordinal.{u}} (T : Stg hE H β.ToType) {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S) (α : Ordinal.{u}) : ∃ i : Str.Iso (dS T.omc T.nor α.ToType) (dS hE H (β + α).ToType),
    ∀ (P : Nam), GoodN P → ∀ x : Fin P.1.1 → Iio α, (∀ t, i.e (kpt T.omc T.nor (x t)) = kpt hE H (shiftBy β (x t))) ∧
      ((aleIts T.omc T.nor).ItCopyE hS P (kpt T.omc T.nor ∘ x) ↔ (aleIts hE H).ItCopyE hS P (kpt hE H ∘ x)) ∧
      ((aleIts T.omc T.nor).ItCopyE hS P (kpt T.omc T.nor ∘ x) ↔ CopyAE (conj S β) β P (shiftBy β ∘ x)) := by
  obtain ⟨i, -, h2⟩ := stage_ord hE H T α
  exact ⟨i, fun P g x => ⟨fun t => h2 _, (aleIts T.omc T.nor).its_sameE hS (aleIts hE H) P x, ((aleIts T.omc T.nor).its_copyE hS P x).trans (above_conjE S g.1 x).symm⟩⟩

end

end LogicUnity.CrossRepo.MainBenchMrp
