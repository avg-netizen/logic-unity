import LogicUnity.CrossRepo.GeminiRecoverMultiPoints

/-!
# RECOVER: Unconditional All-`n` Multi-Point Invariance for Band-Separated Composition-Power Families

Advances Row 12 (`RECOVER`, `OPEN-TARGETS.md` §7) of `BLOCKED-OPUS56.md` with a general,
stage-independent (`∀ n`) multi-point invariance theorem for **arbitrary finite index sets `I`**,
**arbitrary (possibly infinite) code sets `W : Set Code` with finitely many distinct critical
points**, and **arbitrarily many active bands** where each active band may contain **arbitrarily
many composition powers of a single generator** (with arbitrary bracketings), while passive bands
may contain arbitrarily many unrelated codes:

1. **Band separation (`hband`)**: Every cross-point edge `P.move w i j` (`w ∈ W`,
   `P.lt i j ∨ P.lt j i`) has both endpoints fixed by every higher-critical code `v ∈ W`.
2. **Per-band composition-power closure (`hpow`)**: For every active code `w ∈ W` (having a
   cross-point edge in `P`), there exists a generator `g : Code` such that every code `v ∈ W`
   sharing `crit(eval z w)` is a composition power `IsCompPower g v d` (`d ≥ 1`).

This strictly unifies both single-generator infinite composition-power invariance (`m = 1`) and
multi-band unique-active-code invariance (`d = 1`), unconditionally (no `Leveled`, no stage bound).
-/

namespace LogicUnity.CrossRepo.GeminiRecoverBandSeparatedPowers

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables AppDyadicCritical
open RealizeLaverLists RoadRecover
open DotRecoverFullOrbitAtlas DotRecoverFullActualOrbitIff GeminiRecoverAtlasBridge
open GeminiRecoverTwoPoints GeminiRecoverMultiPoints
open GeminiRecoverUnrelatedMovers2 hiding Letters Signature sig output Atlas
open scoped Classical

universe u v w

/-! ## Section 1. Composition-Power Semigroup Laws -/

/-- `IsCompPower w u d` means `u` is a `d`-fold composition of `w` with arbitrary bracketings. -/
inductive IsCompPower (w : Code) : Code → ℕ → Prop
  | base : IsCompPower w w 1
  | comp {u₁ u₂ : Code} {d₁ d₂ : ℕ} :
      IsCompPower w u₁ d₁ → IsCompPower w u₂ d₂ → IsCompPower w (.comp u₁ u₂) (d₁ + d₂)

theorem isCompPower_pos {w u : Code} {d : ℕ} (h : IsCompPower w u d) : 1 ≤ d := by
  induction h with
  | base => exact le_rfl
  | comp _ _ ih₁ ih₂ => omega

section CompPowerSemantics

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho

theorem isCompPower_eval_act (z : Self ho) {w u : Code} {d : ℕ} (h : IsCompPower w u d)
    (x : Set.Iio o) :
    (Alg).act (RealizeQiSource.eval Cmp z u) x =
      ((Alg).act (RealizeQiSource.eval Cmp z w))^[d] x := by
  induction h generalizing x with
  | base => simp
  | comp _ _ ih₁ ih₂ =>
    change (Alg).act ((Cmp).comp (RealizeQiSource.eval Cmp z _) (RealizeQiSource.eval Cmp z _)) x = _
    rw [(Cmp).act_comp, ih₁, ih₂, Function.iterate_add_apply]

theorem isCompPower_crit (z : Self ho) {w u : Code} {d : ℕ} (h : IsCompPower w u d) :
    (Alg).crit (RealizeQiSource.eval Cmp z u) = (Alg).crit (RealizeQiSource.eval Cmp z w) := by
  induction h with
  | base => rfl
  | comp _ _ ih₁ ih₂ =>
    change (Alg).crit ((Cmp).comp (RealizeQiSource.eval Cmp z _) (RealizeQiSource.eval Cmp z _)) = _
    rw [(Cmp).crit_comp, ih₁, ih₂, min_self]

end CompPowerSemantics

/-! ## Section 2. Universal Ordinal-Arithmetic & Mover Laws -/

section MoverLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

theorem nat_lt_crit (g : Self ho) (n : ℕ) : (n : Ordinal.{u}) < ((Alg).crit g).val :=
  (Ordinal.natCast_lt_omega0 n).trans (Strong.above_omega (a := g.val) g.prop)

theorem nat_lt_o (g : Self ho) (n : ℕ) : (n : Ordinal.{u}) < o :=
  (nat_lt_crit g n).trans ((Alg).crit g).prop

theorem act_nat (g : Self ho) (n : ℕ) (hn : (n : Ordinal.{u}) < o) :
    ((Alg).act g ⟨(n : Ordinal.{u}), hn⟩).val = (n : Ordinal.{u}) := by
  have hlt : (⟨(n : Ordinal.{u}), hn⟩ : Set.Iio o) < (Alg).crit g :=
    Subtype.coe_lt_coe.mp (nat_lt_crit g n)
  exact congrArg Subtype.val ((Alg).crit_fix g _ hlt)

theorem kappa_isCrit (g : Self ho) : ∀ r : ℕ, ∃ u : Self ho, (Alg).crit u = kappa Alg g r
  | 0 => ⟨g, rfl⟩
  | r + 1 => by
    obtain ⟨u, hu⟩ := kappa_isCrit g r
    refine ⟨(Alg).app g u, ?_⟩
    rw [(Alg).crit_app g u, hu]
    rfl

theorem act_isCrit (h g : Self ho) : ∃ u : Self ho, (Alg).crit u = (Alg).act h ((Alg).crit g) :=
  ⟨(Alg).app h g, (Alg).crit_app h g⟩

theorem act_crit_isCrit (h : Self ho) {c : Set.Iio o} (hc : ∃ u : Self ho, (Alg).crit u = c) :
    ∃ u : Self ho, (Alg).crit u = (Alg).act h c := by
  obtain ⟨v, rfl⟩ := hc
  exact act_isCrit h v

theorem act_kappa_isCrit (h g : Self ho) (r : ℕ) :
    ∃ u : Self ho, (Alg).crit u = (Alg).act h (kappa Alg g r) :=
  act_crit_isCrit h (kappa_isCrit g r)

theorem add_lt_of_isCrit {c : Set.Iio o} (hc : ∃ u : Self ho, (Alg).crit u = c)
    {α β : Set.Iio o} (hα : α < c) (hβ : β < c) : α.val + β.val < c.val := by
  obtain ⟨u, rfl⟩ := hc
  exact add_lt_crit u hα hβ

theorem add_lt_of_isCrit_val {c : Set.Iio o} (hc : ∃ u : Self ho, (Alg).crit u = c)
    {α β : Ordinal.{u}} (hα : α < c.val) (hβ : β < c.val) : α + β < c.val :=
  add_lt_of_isCrit hc (α := ⟨α, hα.trans c.prop⟩) (β := ⟨β, hβ.trans c.prop⟩)
    (Subtype.coe_lt_coe.mp hα) (Subtype.coe_lt_coe.mp hβ)

theorem prelimit_of_isCrit {c : Set.Iio o} (hc : ∃ u : Self ho, (Alg).crit u = c) :
    IsSuccPrelimit c.val := by
  obtain ⟨u, rfl⟩ := hc
  exact Strong.prelimit u.prop

theorem pos_of_isCrit {c : Set.Iio o} (hc : ∃ u : Self ho, (Alg).crit u = c) :
    (0 : Ordinal.{u}) < c.val := by
  obtain ⟨u, rfl⟩ := hc
  exact omega0_pos.trans (Strong.above_omega (a := u.val) u.prop)

theorem kappa_strictMono (g : Self ho) : StrictMono (kappa Alg g) := by
  apply strictMono_nat_of_lt_succ
  intro n
  induction n with
  | zero => exact (Alg).crit_lt g
  | succ k ih => exact (Alg).act_strictMono g ih

theorem kappa_ge_crit (g : Self ho) (r : ℕ) : (Alg).crit g ≤ kappa Alg g r :=
  (kappa_strictMono g).monotone (Nat.zero_le r)

theorem act_iterate_strictMono (g : Self ho) : ∀ s : ℕ, StrictMono (((Alg).act g)^[s])
  | 0 => strictMono_id
  | s + 1 => by
    intro a b hab
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (Alg).act_strictMono g (act_iterate_strictMono g s hab)

theorem act_gt_of_crit_le (g : Self ho) {x : Set.Iio o} (hx : (Alg).crit g ≤ x) :
    x < (Alg).act g x :=
  lt_of_le_of_ne ((Alg).act_strictMono g).le_apply
    (fun hfix => hx.not_gt ((RoadRecover.fixed_iff g x).mp hfix.symm))

theorem kappa_eq_iterate (g : Self ho) : ∀ s : ℕ, kappa Alg g s = ((Alg).act g)^[s] ((Alg).crit g)
  | 0 => rfl
  | s + 1 => by
    rw [Function.iterate_succ_apply', ← kappa_eq_iterate g s]
    rfl

theorem act_iterate_kappa (g : Self ho) (r : ℕ) :
    ∀ d : ℕ, ((Alg).act g)^[d] (kappa Alg g r) = kappa Alg g (r + d)
  | 0 => by simp
  | d + 1 => by
    rw [Function.iterate_succ_apply', act_iterate_kappa g r d, ← Nat.add_assoc]
    rfl

theorem act_iterate_kappa_add_of_lt_crit (g : Self ho) {δ : Set.Iio o}
    (hδ : δ < (Alg).crit g) (r : ℕ) :
    ∀ d : ℕ, ∀ (h0 : (kappa Alg g r).val + δ.val < o),
      (((Alg).act g)^[d] ⟨(kappa Alg g r).val + δ.val, h0⟩).val =
        (kappa Alg g (r + d)).val + δ.val
  | 0, _ => by simp
  | d + 1, h0 => by
    have hlt_d : (kappa Alg g (r + d)).val + δ.val < o := by
      have h1 : (kappa Alg g (r + d)).val + δ.val < (kappa Alg g (r + d + 1)).val :=
        add_lt_of_isCrit_val (kappa_isCrit g (r + d + 1))
          (Subtype.coe_lt_coe.mpr (kappa_strictMono g (Nat.lt_succ_self _)))
          (Subtype.coe_lt_coe.mpr (hδ.trans_le (kappa_ge_crit g (r + d + 1))))
      exact h1.trans (kappa Alg g (r + d + 1)).prop
    have hstep : (((Alg).act g)^[d] ⟨(kappa Alg g r).val + δ.val, h0⟩) =
        ⟨(kappa Alg g (r + d)).val + δ.val, hlt_d⟩ :=
      Subtype.ext (act_iterate_kappa_add_of_lt_crit g hδ r d h0)
    rw [Function.iterate_succ_apply', hstep,
        act_add g (kappa Alg g (r + d)) δ hlt_d,
        congrArg Subtype.val ((Alg).crit_fix g δ hδ)]
    rfl

theorem ord_add_nat_cancel_right {α β : Ordinal.{u}} :
    ∀ n : ℕ, α + (n : Ordinal.{u}) = β + (n : Ordinal.{u}) → α = β
  | 0, h => by simpa using h
  | n + 1, h => by
    have h' : Order.succ (α + (n : Ordinal.{u})) = Order.succ (β + (n : Ordinal.{u})) := by
      rw [Order.succ_eq_add_one, Order.succ_eq_add_one]
      simpa [Nat.cast_succ, add_assoc] using h
    exact ord_add_nat_cancel_right n (Order.succ_eq_succ_iff.mp h')

theorem prelimit_add_nat_inj {L₁ L₂ : Ordinal.{u}}
    (h₁ : IsSuccPrelimit L₁) (h₂ : IsSuccPrelimit L₂) {a b : ℕ}
    (heq : L₁ + (a : Ordinal.{u}) = L₂ + (b : Ordinal.{u})) : L₁ = L₂ ∧ a = b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exfalso
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, b = (d + 1) + a := ⟨b - a - 1, by omega⟩
    have h1 : L₁ + (a : Ordinal.{u}) = (L₂ + ((d + 1 : ℕ) : Ordinal.{u})) + (a : Ordinal.{u}) := by
      simpa [Nat.cast_add, add_assoc] using heq
    have h2 : L₁ = L₂ + ((d + 1 : ℕ) : Ordinal.{u}) := ord_add_nat_cancel_right a h1
    have h3 : L₁ = Order.succ (L₂ + (d : Ordinal.{u})) := by
      rw [Order.succ_eq_add_one]
      simpa [Nat.cast_succ, add_assoc] using h2
    rw [h3] at h₁
    exact Order.not_isSuccPrelimit_succ _ h₁
  · exact ⟨ord_add_nat_cancel_right a heq, rfl⟩
  · exfalso
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, a = (d + 1) + b := ⟨a - b - 1, by omega⟩
    have h1 : (L₁ + ((d + 1 : ℕ) : Ordinal.{u})) + (b : Ordinal.{u}) = L₂ + (b : Ordinal.{u}) := by
      simpa [Nat.cast_add, add_assoc] using heq
    have h2 : L₁ + ((d + 1 : ℕ) : Ordinal.{u}) = L₂ := ord_add_nat_cancel_right b h1
    have h3 : L₂ = Order.succ (L₁ + (d : Ordinal.{u})) := by
      rw [Order.succ_eq_add_one]
      simpa [Nat.cast_succ, add_assoc] using h2.symm
    rw [h3] at h₂
    exact Order.not_isSuccPrelimit_succ _ h₂

theorem isSuccPrelimit_add_of_pos {α β : Ordinal.{u}} (hβ : IsSuccPrelimit β) (hβ0 : 0 < β) :
    IsSuccPrelimit (α + β) := by
  intro b hb
  have hlt : b < α + β := hb.lt
  rcases lt_or_ge b α with hba | hab
  · have hle : Order.succ b ≤ α := Order.succ_le_of_lt hba
    have hα_lt : α < α + β := by simpa using (add_lt_add_iff_left α).mpr hβ0
    exact hb.2 (Order.lt_succ b) (hle.trans_lt hα_lt)
  · obtain ⟨y, rfl⟩ := exists_add_of_le hab
    have hy : y < β := (add_lt_add_iff_left α).mp hlt
    have hsy : Order.succ y < β := hβ.succ_lt hy
    have hlt1 : α + y < α + Order.succ y := (add_lt_add_iff_left α).mpr (Order.lt_succ y)
    have hlt2 : α + Order.succ y < α + β := (add_lt_add_iff_left α).mpr hsy
    exact hb.2 hlt1 hlt2

theorem kappa_add_lt_crit_inj (g : Self ho) {c : Set.Iio o} (hc : c < (Alg).crit g)
    {r₁ r₂ : ℕ} (h : (kappa Alg g r₁).val + c.val = (kappa Alg g r₂).val + c.val) :
    r₁ = r₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (kappa Alg g r₁).val + c.val < (kappa Alg g r₂).val :=
      add_lt_of_isCrit_val (kappa_isCrit g r₂)
        (Subtype.coe_lt_coe.mpr (kappa_strictMono g hlt))
        (Subtype.coe_lt_coe.mpr (hc.trans_le (kappa_ge_crit g r₂)))
    exact (h1.trans_le le_self_add).ne h
  · have h1 : (kappa Alg g r₂).val + c.val < (kappa Alg g r₁).val :=
      add_lt_of_isCrit_val (kappa_isCrit g r₁)
        (Subtype.coe_lt_coe.mpr (kappa_strictMono g hgt))
        (Subtype.coe_lt_coe.mpr (hc.trans_le (kappa_ge_crit g r₁)))
    exact (h1.trans_le le_self_add).ne h.symm

theorem act_kappa_add_lower_crit_ne (g h : Self ho) {c : Set.Iio o}
    (hch : (Alg).crit h ≤ c) (hcg : c < (Alg).crit g)
    (r₁ r₂ : ℕ) :
    ((Alg).act h (kappa Alg g r₁)).val + ((Alg).act h c).val ≠
      (kappa Alg g r₂).val + c.val := by
  intro heq
  have hc_lt_act : c.val < ((Alg).act h c).val :=
    Subtype.coe_lt_coe.mpr (act_gt_of_crit_le h hch)
  have hact_c_lt_kappa : ((Alg).act h c).val < ((Alg).act h (kappa Alg g r₁)).val :=
    Subtype.coe_lt_coe.mpr ((Alg).act_strictMono h (hcg.trans_le (kappa_ge_crit g r₁)))
  have hc_lt_kappa2 : c.val < (kappa Alg g r₂).val :=
    Subtype.coe_lt_coe.mpr (hcg.trans_le (kappa_ge_crit g r₂))
  rcases lt_trichotomy ((Alg).act h (kappa Alg g r₁)).val (kappa Alg g r₂).val with hlt | hkeq | hgt
  · have hsum : ((Alg).act h (kappa Alg g r₁)).val + ((Alg).act h c).val < (kappa Alg g r₂).val :=
      add_lt_of_isCrit_val (kappa_isCrit g r₂) hlt (hact_c_lt_kappa.trans hlt)
    exact (hsum.trans_le le_self_add).ne heq
  · rw [hkeq] at heq
    have hceq : ((Alg).act h c).val = c.val := (add_right_inj _).mp heq
    exact hc_lt_act.ne' hceq
  · have hsum : (kappa Alg g r₂).val + c.val < ((Alg).act h (kappa Alg g r₁)).val :=
      add_lt_of_isCrit_val (act_kappa_isCrit h g r₁) hgt (hc_lt_kappa2.trans hgt)
    exact (hsum.trans_le le_self_add).ne heq.symm

/-- Code realizing `kappa (eval z w) t` as its critical point. -/
def kappaCode (w : Code) : ℕ → Code
  | 0 => w
  | t + 1 => .app w (kappaCode w t)

theorem kappaCode_crit (z : Self ho) (w : Code) :
    ∀ t : ℕ, (Alg).crit (RealizeQiSource.eval Cmp z (kappaCode w t)) =
      kappa Alg (RealizeQiSource.eval Cmp z w) t
  | 0 => rfl
  | t + 1 => by
    change (Alg).crit ((Alg).app (RealizeQiSource.eval Cmp z w)
      (RealizeQiSource.eval Cmp z (kappaCode w t))) = _
    rw [(Alg).crit_app, kappaCode_crit z w t]
    rfl

theorem crit_lt_transfer (z : Self ho) (z' : Self ho') (a b : Code)
    (h : (Alg).crit (RealizeQiSource.eval Cmp z a) < (Alg).crit (RealizeQiSource.eval Cmp z b)) :
    (Alg').crit (RealizeQiSource.eval Cmp' z' a) < (Alg').crit (RealizeQiSource.eval Cmp' z' b) := by
  have H := levelled z
  rw [RealizeQiUniversality.critical H z (universeLaws ho) a,
      RealizeQiUniversality.critical H z (universeLaws ho) b,
      (RealizeAbstractTables.strict Alg z).lt_iff_lt] at h
  rw [RealizeQiUniversality.critical H z' (universeLaws ho') a,
      RealizeQiUniversality.critical H z' (universeLaws ho') b,
      (RealizeAbstractTables.strict Alg' z').lt_iff_lt]
  exact h

theorem crit_eq_transfer (z : Self ho) (z' : Self ho') (a b : Code)
    (h : (Alg).crit (RealizeQiSource.eval Cmp z a) = (Alg).crit (RealizeQiSource.eval Cmp z b)) :
    (Alg').crit (RealizeQiSource.eval Cmp' z' a) = (Alg').crit (RealizeQiSource.eval Cmp' z' b) := by
  have H := levelled z
  rw [RealizeQiUniversality.critical H z (universeLaws ho) a,
      RealizeQiUniversality.critical H z (universeLaws ho) b,
      (RealizeAbstractTables.strict Alg z).injective.eq_iff] at h
  rw [RealizeQiUniversality.critical H z' (universeLaws ho') a,
      RealizeQiUniversality.critical H z' (universeLaws ho') b,
      (RealizeAbstractTables.strict Alg' z').injective.eq_iff]
  exact h

theorem kappa_lt_crit_iff (z : Self ho) (z' : Self ho') (w v : Code) (t : ℕ) :
    kappa Alg (RealizeQiSource.eval Cmp z w) t < (Alg).crit (RealizeQiSource.eval Cmp z v) ↔
      kappa Alg' (RealizeQiSource.eval Cmp' z' w) t < (Alg').crit (RealizeQiSource.eval Cmp' z' v) := by
  rw [← kappaCode_crit z w t, ← kappaCode_crit z' w t]
  exact ⟨crit_lt_transfer z z' (kappaCode w t) v, crit_lt_transfer z' z (kappaCode w t) v⟩

theorem crit_le_kappa_iff (z : Self ho) (z' : Self ho') (w v : Code) (t : ℕ) :
    (Alg).crit (RealizeQiSource.eval Cmp z v) ≤ kappa Alg (RealizeQiSource.eval Cmp z w) t ↔
      (Alg').crit (RealizeQiSource.eval Cmp' z' v) ≤ kappa Alg' (RealizeQiSource.eval Cmp' z' w) t := by
  rw [← not_lt, ← not_lt, kappa_lt_crit_iff z z' w v t]

end MoverLaws

/-! ## Section 3. Finite Band Indexing & Rank Helpers -/

section BandHelpers

noncomputable def bandOf {α : Type*} [LinearOrder α] {m : ℕ} (c : Fin m → α) (y : α) : ℕ :=
  (Finset.univ.filter (fun j : Fin m => c j ≤ y)).card

theorem bandOf_le {α : Type*} [LinearOrder α] {m : ℕ} (c : Fin m → α) (y : α) :
    bandOf c y ≤ m := by
  unfold bandOf
  have h := Finset.card_le_card (Finset.filter_subset (fun j : Fin m => c j ≤ y) Finset.univ)
  simpa using h

theorem bandOf_mono {α : Type*} [LinearOrder α] {m : ℕ} (c : Fin m → α) :
    Monotone (bandOf c) := by
  intro y₁ y₂ hle
  unfold bandOf
  apply Finset.card_le_card
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨Finset.mem_univ j, hj.2.trans hle⟩

theorem le_iff_lt_bandOf {α : Type*} [LinearOrder α] {m : ℕ} {c : Fin m → α}
    (hc : StrictMono c) (y : α) (j : Fin m) :
    c j ≤ y ↔ j.val < bandOf c y := by
  unfold bandOf
  let S := Finset.univ.filter (fun i : Fin m => c i ≤ y)
  constructor
  · intro hle
    have hsub : Finset.univ.filter (fun i : Fin m => i.val ≤ j.val) ⊆ S := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ i, (hc.monotone (Fin.le_def.mpr hi.2)).trans hle⟩
    have hcard : (Finset.univ.filter (fun i : Fin m => i.val ≤ j.val)).card = j.val + 1 := by
      have hbij : (Finset.univ.filter (fun i : Fin m => i.val ≤ j.val)).card =
          (Finset.range (j.val + 1)).card := by
        apply Finset.card_bij (fun i _ => i.val)
        · intro i hi
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_range]; omega
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro n hn
          rw [Finset.mem_range] at hn
          refine ⟨⟨n, by omega⟩, ?_, rfl⟩
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp; omega⟩
      rw [hbij, Finset.card_range]
    have hle_card : (Finset.univ.filter (fun i : Fin m => i.val ≤ j.val)).card ≤ S.card :=
      Finset.card_le_card hsub
    change j.val < S.card
    omega
  · intro hlt
    by_contra hnot
    have hy_lt : y < c j := not_le.mp hnot
    have hsub : S ⊆ Finset.univ.filter (fun i : Fin m => i.val < j.val) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      by_contra hge
      have hle_ij : j ≤ i := Fin.le_def.mpr (not_lt.mp hge)
      exact hy_lt.not_ge ((hc.monotone hle_ij).trans hi.2)
    have hcard : (Finset.univ.filter (fun i : Fin m => i.val < j.val)).card = j.val := by
      have hbij : (Finset.univ.filter (fun i : Fin m => i.val < j.val)).card =
          (Finset.range j.val).card := by
        apply Finset.card_bij (fun i _ => i.val)
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact Finset.mem_range.mpr hi.2
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro n hn
          rw [Finset.mem_range] at hn
          refine ⟨⟨n, by omega⟩, ?_, rfl⟩
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hn⟩
      rw [hbij, Finset.card_range]
    have hle_card : S.card ≤ (Finset.univ.filter (fun i : Fin m => i.val < j.val)).card :=
      Finset.card_le_card hsub
    change j.val < S.card at hlt
    omega

theorem lt_iff_bandOf_le {α : Type*} [LinearOrder α] {m : ℕ} {c : Fin m → α}
    (hc : StrictMono c) (y : α) (j : Fin m) :
    y < c j ↔ bandOf c y ≤ j.val := by
  rw [← not_le, le_iff_lt_bandOf hc, not_lt]

theorem tail_inj {r₁ r₂ c₁ c₂ k : ℕ} (hc₁ : c₁ < k) (hc₂ : c₂ < k)
    (heq : r₁ * k + c₁ + 1 = r₂ * k + c₂ + 1) : r₁ = r₂ ∧ c₁ = c₂ := by
  have h : r₁ * k + c₁ = r₂ * k + c₂ := by omega
  have hr : r₁ = r₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (r₁ + 1) * k ≤ r₂ * k := Nat.mul_le_mul_right k hlt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    · have h1 : (r₂ + 1) * k ≤ r₁ * k := Nat.mul_le_mul_right k hgt
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
  subst hr
  exact ⟨rfl, by omega⟩

noncomputable def rankInFinset {α : Type*} [LinearOrder α] (S : Finset α) (y : α) : ℕ :=
  (S.filter (· < y)).card

theorem rankInFinset_lt_card {α : Type*} [LinearOrder α] {S : Finset α} {y : α} (hy : y ∈ S) :
    rankInFinset S y < S.card := by
  unfold rankInFinset
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
  exact ⟨y, hy, fun h => lt_irrefl y (Finset.mem_filter.mp h).2⟩

theorem rankInFinset_lt_iff {α : Type*} [LinearOrder α] {S : Finset α} {y₁ y₂ : α}
    (hy₁ : y₁ ∈ S) (_hy₂ : y₂ ∈ S) :
    rankInFinset S y₁ < rankInFinset S y₂ ↔ y₁ < y₂ := by
  unfold rankInFinset
  constructor
  · intro hlt
    by_contra hge
    have hle : y₂ ≤ y₁ := not_lt.mp hge
    have hsub : S.filter (· < y₂) ⊆ S.filter (· < y₁) := by
      intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans_le hle⟩
    exact hlt.not_ge (Finset.card_le_card hsub)
  · intro hlt
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨y₁, Finset.mem_filter.mpr ⟨hy₁, hlt⟩, fun h => lt_irrefl y₁ (Finset.mem_filter.mp h).2⟩
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hlt⟩

theorem rankInFinset_eq_iff {α : Type*} [LinearOrder α] {S : Finset α} {y₁ y₂ : α}
    (hy₁ : y₁ ∈ S) (hy₂ : y₂ ∈ S) :
    rankInFinset S y₁ = rankInFinset S y₂ ↔ y₁ = y₂ := by
  constructor
  · intro heq
    rcases lt_trichotomy y₁ y₂ with hlt | h | hgt
    · exact absurd ((rankInFinset_lt_iff hy₁ hy₂).mpr hlt) (by rw [heq]; exact lt_irrefl _)
    · exact h
    · exact absurd ((rankInFinset_lt_iff hy₂ hy₁).mpr hgt) (by rw [heq]; exact lt_irrefl _)
  · intro h; subst h; rfl

end BandHelpers

/-! ## Section 4. Active-Band Level, Top-Representative & Arbitrary-Iterate Laws -/

section ActiveBandOrbit

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private theorem orbit_cofinal_le (g : Self ho) (c : Set.Iio o) : ∃ t : ℕ, c ≤ kappa Alg g t := by
  obtain ⟨t, ht⟩ := orbit_cofinal g c
  exact ⟨t, ht.le⟩

/-- Least `t` with `c_hi ≤ kappa g t`. -/
noncomputable def interiorT (g : Self ho) (c_hi : Set.Iio o) : ℕ :=
  Nat.find (orbit_cofinal_le g c_hi)

theorem interiorT_spec (g : Self ho) (c_hi : Set.Iio o) :
    c_hi ≤ kappa Alg g (interiorT g c_hi) :=
  Nat.find_spec (orbit_cofinal_le g c_hi)

theorem interiorT_pos (g : Self ho) {c_hi : Set.Iio o} (hgc : (Alg).crit g < c_hi) :
    1 ≤ interiorT g c_hi := by
  by_contra hlt
  have h0 : interiorT g c_hi = 0 := by omega
  have hle := interiorT_spec g c_hi
  rw [h0] at hle
  exact hgc.not_ge hle

theorem kappa_interiorT_pred_lt (g : Self ho) {c_hi : Set.Iio o} (hgc : (Alg).crit g < c_hi) :
    kappa Alg g (interiorT g c_hi - 1) < c_hi := by
  have hpos := interiorT_pos g hgc
  exact not_le.mp (Nat.find_min (orbit_cofinal_le g c_hi) (Nat.sub_lt hpos Nat.zero_lt_one))

private theorem interiorD_exists_aux (g : Self ho) (c_hi : Set.Iio o) {y : Set.Iio o}
    (hy : (Alg).crit g ≤ y) : ∃ d : ℕ, c_hi ≤ ((Alg).act g)^[d] y := by
  refine ⟨interiorT g c_hi, ?_⟩
  have h1 := interiorT_spec g c_hi
  rw [kappa_eq_iterate g (interiorT g c_hi)] at h1
  exact h1.trans ((act_iterate_strictMono g (interiorT g c_hi)).monotone hy)

/-- Least `d` with `c_hi ≤ g^[d] y`. -/
noncomputable def interiorD (g : Self ho) (c_hi : Set.Iio o) (y : Set.Iio o) : ℕ :=
  if hy : (Alg).crit g ≤ y then Nat.find (interiorD_exists_aux g c_hi hy) else 0

/-- Descending level `T - d` inside `[crit g, c_hi)`. -/
noncomputable def interiorL (g : Self ho) (c_hi : Set.Iio o) (y : Set.Iio o) : ℕ :=
  interiorT g c_hi - interiorD g c_hi y

/-- Top representative `g^[d - 1] y` inside `[crit g, c_hi)`. -/
noncomputable def interiorTop (g : Self ho) (c_hi : Set.Iio o) (y : Set.Iio o) : Set.Iio o :=
  ((Alg).act g)^[interiorD g c_hi y - 1] y

theorem interiorD_spec (g : Self ho) (c_hi : Set.Iio o) {y : Set.Iio o}
    (hy : (Alg).crit g ≤ y) :
    c_hi ≤ ((Alg).act g)^[interiorD g c_hi y] y := by
  unfold interiorD
  rw [dif_pos hy]
  exact Nat.find_spec (interiorD_exists_aux g c_hi hy)

theorem interiorD_le_of_le (g : Self ho) (c_hi : Set.Iio o) {y : Set.Iio o}
    (hy : (Alg).crit g ≤ y) {d : ℕ} (hd : c_hi ≤ ((Alg).act g)^[d] y) :
    interiorD g c_hi y ≤ d := by
  unfold interiorD
  rw [dif_pos hy]
  exact Nat.find_min' (interiorD_exists_aux g c_hi hy) hd

theorem interiorD_bounds (g : Self ho) (c_hi : Set.Iio o) {y : Set.Iio o}
    (hy_lo : (Alg).crit g ≤ y) (hy_hi : y < c_hi) :
    1 ≤ interiorD g c_hi y ∧ interiorD g c_hi y ≤ interiorT g c_hi := by
  constructor
  · by_contra hlt
    have h0 : interiorD g c_hi y = 0 := by omega
    have hle := interiorD_spec g c_hi hy_lo
    rw [h0] at hle
    exact hy_hi.not_ge hle
  · apply interiorD_le_of_le g c_hi hy_lo
    have h1 := interiorT_spec g c_hi
    rw [kappa_eq_iterate g (interiorT g c_hi)] at h1
    exact h1.trans ((act_iterate_strictMono g (interiorT g c_hi)).monotone hy_lo)

theorem interiorL_lt_T (g : Self ho) {c_hi : Set.Iio o} (hgc : (Alg).crit g < c_hi)
    {y : Set.Iio o} (hy_lo : (Alg).crit g ≤ y) (hy_hi : y < c_hi) :
    interiorL g c_hi y < interiorT g c_hi := by
  have hb := interiorD_bounds g c_hi hy_lo hy_hi
  have hpos := interiorT_pos g hgc
  unfold interiorL
  omega

theorem interiorL_mono (g : Self ho) (c_hi : Set.Iio o) {y₁ y₂ : Set.Iio o}
    (hy₁ : (Alg).crit g ≤ y₁) (hle : y₁ ≤ y₂) :
    interiorL g c_hi y₁ ≤ interiorL g c_hi y₂ := by
  have hy₂ : (Alg).crit g ≤ y₂ := hy₁.trans hle
  have hd_le : interiorD g c_hi y₂ ≤ interiorD g c_hi y₁ := by
    apply interiorD_le_of_le g c_hi hy₂
    exact (interiorD_spec g c_hi hy₁).trans
      ((act_iterate_strictMono g (interiorD g c_hi y₁)).monotone hle)
  unfold interiorL
  omega

theorem interiorTop_strictMono_of_eq_L (g : Self ho) (c_hi : Set.Iio o) {y₁ y₂ : Set.Iio o}
    (hy₁_lo : (Alg).crit g ≤ y₁) (hy₁_hi : y₁ < c_hi)
    (hy₂_lo : (Alg).crit g ≤ y₂) (hy₂_hi : y₂ < c_hi)
    (hlt : y₁ < y₂) (hL : interiorL g c_hi y₁ = interiorL g c_hi y₂) :
    interiorTop g c_hi y₁ < interiorTop g c_hi y₂ := by
  have hb₁ := interiorD_bounds g c_hi hy₁_lo hy₁_hi
  have hb₂ := interiorD_bounds g c_hi hy₂_lo hy₂_hi
  have hd_eq : interiorD g c_hi y₁ = interiorD g c_hi y₂ := by
    unfold interiorL at hL; omega
  unfold interiorTop
  rw [hd_eq]
  exact act_iterate_strictMono g (interiorD g c_hi y₂ - 1) hlt

/-- **Arbitrary-iterate interior band law**: for any `d : ℕ` and `y₁, y₂ ∈ [crit g, c_hi)`,
    `g^[d] y₁ = y₂` iff `interiorL y₂ = interiorL y₁ + d` and `interiorTop y₁ = interiorTop y₂`. -/
theorem interior_act_iterate_iff (g : Self ho) (c_hi : Set.Iio o) (d : ℕ) {y₁ y₂ : Set.Iio o}
    (hy₁_lo : (Alg).crit g ≤ y₁) (hy₁_hi : y₁ < c_hi)
    (hy₂_lo : (Alg).crit g ≤ y₂) (hy₂_hi : y₂ < c_hi) :
    ((Alg).act g)^[d] y₁ = y₂ ↔
      interiorL g c_hi y₂ = interiorL g c_hi y₁ + d ∧
      interiorTop g c_hi y₁ = interiorTop g c_hi y₂ := by
  have hb₁ := interiorD_bounds g c_hi hy₁_lo hy₁_hi
  have hb₂ := interiorD_bounds g c_hi hy₂_lo hy₂_hi
  constructor
  · intro hact
    have hd_lt : d < interiorD g c_hi y₁ := by
      by_contra hge
      have hle_d : interiorD g c_hi y₁ ≤ d := not_lt.mp hge
      have hspec := interiorD_spec g c_hi hy₁_lo
      have hmono : ((Alg).act g)^[interiorD g c_hi y₁] y₁ ≤ ((Alg).act g)^[d] y₁ := by
        have hsub : d = (d - interiorD g c_hi y₁) + interiorD g c_hi y₁ := by omega
        rw [hsub, Function.iterate_add_apply]
        have hle_id : ∀ t : ℕ, ∀ x : Set.Iio o, x ≤ ((Alg).act g)^[t] x := by
          intro t; induction t with
          | zero => intro x; exact le_rfl
          | succ t ih => intro x; rw [Function.iterate_succ_apply']; exact (ih x).trans ((Alg).act_strictMono g).le_apply
        exact hle_id (d - interiorD g c_hi y₁) _
      rw [hact] at hmono
      exact hy₂_hi.not_ge (hspec.trans hmono)
    have hle1 : interiorD g c_hi y₂ ≤ interiorD g c_hi y₁ - d := by
      apply interiorD_le_of_le g c_hi hy₂_lo
      have hspec := interiorD_spec g c_hi hy₁_lo
      have hadd : interiorD g c_hi y₁ = (interiorD g c_hi y₁ - d) + d := by omega
      rw [hadd, Function.iterate_add_apply, hact] at hspec
      exact hspec
    have hle2 : interiorD g c_hi y₁ ≤ interiorD g c_hi y₂ + d := by
      apply interiorD_le_of_le g c_hi hy₁_lo
      rw [Function.iterate_add_apply, hact]
      exact interiorD_spec g c_hi hy₂_lo
    have hdeq : interiorD g c_hi y₁ = interiorD g c_hi y₂ + d := by omega
    refine ⟨?_, ?_⟩
    · unfold interiorL; omega
    · unfold interiorTop
      have hsub : interiorD g c_hi y₁ - 1 = (interiorD g c_hi y₂ - 1) + d := by omega
      rw [hsub, Function.iterate_add_apply, hact]
  · rintro ⟨hL, htop⟩
    have hdeq : interiorD g c_hi y₁ = interiorD g c_hi y₂ + d := by
      unfold interiorL at hL; omega
    have hsub : interiorD g c_hi y₁ - 1 = (interiorD g c_hi y₂ - 1) + d := by omega
    unfold interiorTop at htop
    rw [hsub, Function.iterate_add_apply] at htop
    exact (act_iterate_strictMono g (interiorD g c_hi y₂ - 1)).injective htop

/-- Top-band level: unique `L` with `kappa g L ≤ y < kappa g (L + 1)` for `crit g ≤ y`. -/
noncomputable def topL (g : Self ho) (y : Set.Iio o) : ℕ :=
  Nat.find (orbit_cofinal g y) - 1

noncomputable def topTop (g : Self ho) (M : ℕ) (y : Set.Iio o) : Set.Iio o :=
  ((Alg).act g)^[M - topL g y] y

theorem topL_bounds (g : Self ho) {y : Set.Iio o} (hy : (Alg).crit g ≤ y) :
    kappa Alg g (topL g y) ≤ y ∧ y < kappa Alg g (topL g y + 1) := by
  have hpos : 0 < Nat.find (orbit_cofinal g y) := by
    by_contra h0
    have heq : Nat.find (orbit_cofinal g y) = 0 := by omega
    have hlt := Nat.find_spec (orbit_cofinal g y)
    rw [heq] at hlt
    exact hy.not_gt hlt
  have hsucc : topL g y + 1 = Nat.find (orbit_cofinal g y) := by
    unfold topL; omega
  constructor
  · exact not_lt.mp (Nat.find_min (orbit_cofinal g y) (by unfold topL; omega))
  · rw [hsucc]
    exact Nat.find_spec (orbit_cofinal g y)

theorem topL_mono (g : Self ho) {y₁ y₂ : Set.Iio o}
    (hy₂ : (Alg).crit g ≤ y₂) (hle : y₁ ≤ y₂) :
    topL g y₁ ≤ topL g y₂ := by
  have hb₂ := topL_bounds g hy₂
  have hlt : y₁ < kappa Alg g (topL g y₂ + 1) := hle.trans_lt hb₂.2
  have hfind : Nat.find (orbit_cofinal g y₁) ≤ topL g y₂ + 1 :=
    Nat.find_min' (orbit_cofinal g y₁) hlt
  unfold topL at hfind ⊢
  omega

theorem topTop_strictMono_of_eq_L (g : Self ho) (M : ℕ) {y₁ y₂ : Set.Iio o}
    (hlt : y₁ < y₂) (hL : topL g y₁ = topL g y₂) :
    topTop g M y₁ < topTop g M y₂ := by
  unfold topTop
  rw [hL]
  exact act_iterate_strictMono g (M - topL g y₂) hlt

/-- **Arbitrary-iterate top band law**: for any `d : ℕ` and `y₁, y₂ ≥ crit g` with `topL g y₂ ≤ M`,
    `g^[d] y₁ = y₂` iff `topL g y₂ = topL g y₁ + d` and `topTop g M y₁ = topTop g M y₂`. -/
theorem top_act_iterate_iff (g : Self ho) (M : ℕ) (d : ℕ) {y₁ y₂ : Set.Iio o}
    (hy₁ : (Alg).crit g ≤ y₁) (hy₂ : (Alg).crit g ≤ y₂)
    (hM₂ : topL g y₂ ≤ M) :
    ((Alg).act g)^[d] y₁ = y₂ ↔
      topL g y₂ = topL g y₁ + d ∧ topTop g M y₁ = topTop g M y₂ := by
  have hb₁ := topL_bounds g hy₁
  have hb₂ := topL_bounds g hy₂
  constructor
  · intro hact
    have hlo : kappa Alg g (topL g y₁ + d) ≤ y₂ := by
      rw [← hact, ← act_iterate_kappa g (topL g y₁) d]
      exact (act_iterate_strictMono g d).monotone hb₁.1
    have hhi : y₂ < kappa Alg g (topL g y₁ + d + 1) := by
      rw [← hact, show topL g y₁ + d + 1 = (topL g y₁ + 1) + d by omega,
          ← act_iterate_kappa g (topL g y₁ + 1) d]
      exact act_iterate_strictMono g d hb₁.2
    have hL : topL g y₂ = topL g y₁ + d := by
      have h1 : topL g y₂ ≤ topL g y₁ + d := by
        have hfind : Nat.find (orbit_cofinal g y₂) ≤ topL g y₁ + d + 1 :=
          Nat.find_min' (orbit_cofinal g y₂) hhi
        unfold topL at hfind ⊢; omega
      have h2 : topL g y₁ + d ≤ topL g y₂ := by
        by_contra hlt
        have hle' : topL g y₂ + 1 ≤ topL g y₁ + d := by omega
        exact (hb₂.2.trans_le ((kappa_strictMono g).monotone hle')).not_ge hlo
      omega
    refine ⟨hL, ?_⟩
    unfold topTop
    have hsub : M - topL g y₁ = (M - topL g y₂) + d := by omega
    rw [hsub, Function.iterate_add_apply, hact]
  · rintro ⟨hL, htop⟩
    unfold topTop at htop
    have hsub : M - topL g y₁ = (M - topL g y₂) + d := by omega
    rw [hsub, Function.iterate_add_apply] at htop
    exact (act_iterate_strictMono g (M - topL g y₂)).injective htop

end ActiveBandOrbit

/-! ## Section 5. Main Transfer, Invariance & Corollaries -/

section BandSeparatedPowers

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "Alg'" => universeAlgebra ho'
local notation "Cmp'" => universeComp ho'

private theorem act_iterate_gt_of_crit_le (g : Self ho) {d : ℕ} (hd : 1 ≤ d)
    {x : Set.Iio o} (hx : (Alg).crit g ≤ x) :
    x < ((Alg).act g)^[d] x := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  have h1 : x < (Alg).act g x := act_gt_of_crit_le g hx
  have h2 : ∀ t : ℕ, (Alg).act g x ≤ ((Alg).act g)^[t] ((Alg).act g x) := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans ((Alg).act_strictMono g).le_apply
  exact h1.trans_le (h2 d')

/-- **One-way finite transfer for band-separated composition-power families** across arbitrary
limit ranks `o, o'`, arbitrary strong movers `z, z'`, arbitrary finite `I`, and arbitrary
(possibly infinite) `W : Set Code` with finitely many distinct critical points. -/
theorem fin_transfer_band_separated_powers {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') {W : Set Code}
    (hcritFin : ((fun w => (Alg).crit (RealizeQiSource.eval Cmp z w)) '' W).Finite)
    (P : Pattern I)
    (hband : ∀ w ∈ W, ∀ i j : I, (P.lt i j ∨ P.lt j i) → P.move w i j →
      ∀ v ∈ W, (Alg).crit (RealizeQiSource.eval Cmp z w) <
        (Alg).crit (RealizeQiSource.eval Cmp z v) →
        P.move v i i ∧ P.move v j j)
    (hpow : ∀ w ∈ W, (∃ i j : I, (P.lt i j ∨ P.lt j i) ∧ P.move w i j) →
      ∃ g : Code, ∀ v ∈ W,
        (Alg).crit (RealizeQiSource.eval Cmp z v) = (Alg).crit (RealizeQiSource.eval Cmp z w) →
        ∃ d, IsCompPower g v d)
    (hobs : Observes Cmp z W P) :
    Observes Cmp' z' W P := by
  classical
  haveI : Fintype I := Fintype.ofFinite I
  obtain ⟨x, hlt, hmv⟩ := hobs
  -- (A) Sort the finite image `S = range x` as `u : Fin k → Set.Iio o`.
  let S : Finset (Set.Iio o) := Finset.univ.image x
  let k : ℕ := S.card
  let isoS : Fin k ≃o S := S.orderIsoOfFin rfl
  let u : Fin k → Set.Iio o := fun a => (isoS a).val
  have hu_strict : StrictMono u := fun a b hab => isoS.strictMono hab
  let idx : I → Fin k := fun i => isoS.symm ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hu_idx (i : I) : u (idx i) = x i := by
    change (isoS (isoS.symm ⟨x i, _⟩)).val = x i
    rw [OrderIso.apply_symm_apply]
  have hidx_surj : Function.Surjective idx := by
    intro a
    have hmem : u a ∈ S := (isoS a).prop
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    refine ⟨i, hu_strict.injective ?_⟩
    rw [hu_idx i, hi]
  -- (B) Sort the distinct critical points of `W` as `c 0 < ... < c (m - 1)`.
  let C : Finset (Set.Iio o) := hcritFin.toFinset
  let m : ℕ := C.card
  let embC : Fin m ↪o Set.Iio o := C.orderEmbOfFin rfl
  let c : Fin m → Set.Iio o := fun j => embC j
  have hc_strict : StrictMono c := embC.strictMono
  have hc_mem (j : Fin m) : c j ∈ C := Finset.orderEmbOfFin_mem C rfl j
  have hrep_ex (j : Fin m) : ∃ w ∈ W, (Alg).crit (RealizeQiSource.eval Cmp z w) = c j :=
    hcritFin.mem_toFinset.mp (hc_mem j)
  let rep : Fin m → Code := fun j => Classical.choose (hrep_ex j)
  have hrep_mem (j : Fin m) : rep j ∈ W := (Classical.choose_spec (hrep_ex j)).1
  have hrep_crit (j : Fin m) : (Alg).crit (RealizeQiSource.eval Cmp z (rep j)) = c j :=
    (Classical.choose_spec (hrep_ex j)).2
  let c' : Fin m → Set.Iio o' := fun j => (Alg').crit (RealizeQiSource.eval Cmp' z' (rep j))
  have hc'_strict : StrictMono c' := by
    intro j₁ j₂ hj
    apply crit_lt_transfer z z' (rep j₁) (rep j₂)
    rw [hrep_crit j₁, hrep_crit j₂]
    exact hc_strict hj
  have hc'_isCrit (j : Fin m) : ∃ u' : Self ho', (Alg').crit u' = c' j :=
    ⟨RealizeQiSource.eval Cmp' z' (rep j), rfl⟩
  have hcrit_idx (w : Code) (hw : w ∈ W) :
      ∃ j : Fin m, (Alg).crit (RealizeQiSource.eval Cmp z w) = c j ∧
        (Alg').crit (RealizeQiSource.eval Cmp' z' w) = c' j := by
    have hmem : (Alg).crit (RealizeQiSource.eval Cmp z w) ∈ C :=
      hcritFin.mem_toFinset.mpr ⟨w, hw, rfl⟩
    let isoC : Fin m ≃o C := C.orderIsoOfFin rfl
    let j : Fin m := isoC.symm ⟨_, hmem⟩
    have hcj : c j = (Alg).crit (RealizeQiSource.eval Cmp z w) := by
      change (isoC (isoC.symm ⟨_, hmem⟩)).val = _
      rw [OrderIso.apply_symm_apply]
    refine ⟨j, hcj.symm, ?_⟩
    exact crit_eq_transfer z z' w (rep j) (hcj.symm.trans (hrep_crit j).symm)
  -- (C) Band index `band a ∈ {0, ..., m}` for each `a : Fin k`.
  let band : Fin k → ℕ := fun a => bandOf c (u a)
  have hband_le (a : Fin k) : band a ≤ m := bandOf_le c (u a)
  have hband_mono : Monotone band := fun a b hab => bandOf_mono c (hu_strict.monotone hab)
  have hband_ge_iff (a : Fin k) (j : Fin m) : c j ≤ u a ↔ j.val < band a :=
    le_iff_lt_bandOf hc_strict (u a) j
  have hband_lt_iff (a : Fin k) (j : Fin m) : u a < c j ↔ band a ≤ j.val :=
    lt_iff_bandOf_le hc_strict (u a) j
  -- (D) Consequences of `hband` on cross-point edges of `u`.
  have hcross_band : ∀ w ∈ W, ∀ a b : Fin k, a ≠ b →
      (Alg).act (RealizeQiSource.eval Cmp z w) (u a) = u b →
      ∀ j : Fin m, (Alg).crit (RealizeQiSource.eval Cmp z w) = c j →
        band a = j.val + 1 ∧ band b = j.val + 1 := by
    intro w hw a b hab hact j hcj
    obtain ⟨i₁, rfl⟩ := hidx_surj a
    obtain ⟨i₂, rfl⟩ := hidx_surj b
    have hlt_or : P.lt i₁ i₂ ∨ P.lt i₂ i₁ := by
      rcases lt_or_gt_of_ne hab with h1 | h2
      · left; exact (hlt i₁ i₂).mp (by rw [← hu_idx i₁, ← hu_idx i₂]; exact hu_strict h1)
      · right; exact (hlt i₂ i₁).mp (by rw [← hu_idx i₁, ← hu_idx i₂]; exact hu_strict h2)
    have hpmv : P.move w i₁ i₂ := (hmv w hw i₁ i₂).mp (by rwa [← hu_idx i₁, ← hu_idx i₂])
    have hge_a : c j ≤ u (idx i₁) := by
      rw [← hcj]
      by_contra hlt_c
      have hfix := (Alg).crit_fix (RealizeQiSource.eval Cmp z w) (u (idx i₁)) (not_le.mp hlt_c)
      exact hab (hu_strict.injective (hfix.symm.trans hact))
    have hlt_ab : u (idx i₁) < u (idx i₂) := by
      have hle : u (idx i₁) ≤ (Alg).act (RealizeQiSource.eval Cmp z w) (u (idx i₁)) :=
        ((Alg).act_strictMono _).le_apply
      rw [hact] at hle
      exact lt_of_le_of_ne hle (fun heq => hab (hu_strict.injective heq))
    have hge_b : c j ≤ u (idx i₂) := hge_a.trans hlt_ab.le
    have hlo_a : j.val + 1 ≤ band (idx i₁) := (hband_ge_iff (idx i₁) j).mp hge_a
    have hlo_b : j.val + 1 ≤ band (idx i₂) := (hband_ge_iff (idx i₂) j).mp hge_b
    have hhi_a : band (idx i₁) ≤ j.val + 1 := by
      by_cases hjm : j.val + 1 < m
      · let j1 : Fin m := ⟨j.val + 1, hjm⟩
        have hlt_j : (Alg).crit (RealizeQiSource.eval Cmp z w) <
            (Alg).crit (RealizeQiSource.eval Cmp z (rep j1)) := by
          rw [hcj, hrep_crit j1]
          exact hc_strict (Fin.lt_def.mpr (Nat.lt_succ_self j.val))
        have hfix1 := (hband w hw i₁ i₂ hlt_or hpmv (rep j1) (hrep_mem j1) hlt_j).1
        have hfix1' : (Alg).act (RealizeQiSource.eval Cmp z (rep j1)) (u (idx i₁)) = u (idx i₁) := by
          rw [hu_idx i₁]; exact (hmv (rep j1) (hrep_mem j1) i₁ i₁).mpr hfix1
        have hlt1 : u (idx i₁) < c j1 := by
          rw [← hrep_crit j1]
          exact (RoadRecover.fixed_iff _ _).mp hfix1'
        exact (hband_lt_iff (idx i₁) j1).mp hlt1
      · have := hband_le (idx i₁); omega
    have hhi_b : band (idx i₂) ≤ j.val + 1 := by
      by_cases hjm : j.val + 1 < m
      · let j1 : Fin m := ⟨j.val + 1, hjm⟩
        have hlt_j : (Alg).crit (RealizeQiSource.eval Cmp z w) <
            (Alg).crit (RealizeQiSource.eval Cmp z (rep j1)) := by
          rw [hcj, hrep_crit j1]
          exact hc_strict (Fin.lt_def.mpr (Nat.lt_succ_self j.val))
        have hfix2 := (hband w hw i₁ i₂ hlt_or hpmv (rep j1) (hrep_mem j1) hlt_j).2
        have hfix2' : (Alg).act (RealizeQiSource.eval Cmp z (rep j1)) (u (idx i₂)) = u (idx i₂) := by
          rw [hu_idx i₂]; exact (hmv (rep j1) (hrep_mem j1) i₂ i₂).mpr hfix2
        have hlt2 : u (idx i₂) < c j1 := by
          rw [← hrep_crit j1]
          exact (RoadRecover.fixed_iff _ _).mp hfix2'
        exact (hband_lt_iff (idx i₂) j1).mp hlt2
      · have := hband_le (idx i₂); omega
    exact ⟨by omega, by omega⟩
  -- (E) Per-band active predicate and generator `gen : Fin m → Code`.
  let IsActiveBand (j : Fin m) : Prop :=
    ∃ w ∈ W, (Alg).crit (RealizeQiSource.eval Cmp z w) = c j ∧
      ∃ i₁ i₂ : I, (P.lt i₁ i₂ ∨ P.lt i₂ i₁) ∧ P.move w i₁ i₂
  have hgen_ex (j : Fin m) (hact : IsActiveBand j) :
      ∃ g : Code, ∀ v ∈ W, (Alg).crit (RealizeQiSource.eval Cmp z v) = c j →
        ∃ d, IsCompPower g v d := by
    obtain ⟨w, hw, hcw, hex⟩ := hact
    obtain ⟨g, hg⟩ := hpow w hw hex
    exact ⟨g, fun v hv hcv => hg v hv (hcv.trans hcw.symm)⟩
  let gen : Fin m → Code := fun j =>
    if hact : IsActiveBand j then Classical.choose (hgen_ex j hact) else rep j
  have hgen_pow (j : Fin m) (hact : IsActiveBand j) (v : Code) (hv : v ∈ W)
      (hcv : (Alg).crit (RealizeQiSource.eval Cmp z v) = c j) :
      ∃ d, IsCompPower (gen j) v d := by
    dsimp only [gen]
    rw [dif_pos hact]
    exact Classical.choose_spec (hgen_ex j hact) v hv hcv
  have hgen_crit (j : Fin m) : (Alg).crit (RealizeQiSource.eval Cmp z (gen j)) = c j := by
    by_cases hact : IsActiveBand j
    · obtain ⟨d, hd⟩ := hgen_pow j hact (rep j) (hrep_mem j) (hrep_crit j)
      rw [← isCompPower_crit z hd, hrep_crit j]
    · dsimp only [gen]; rw [dif_neg hact]; exact hrep_crit j
  have hgen_crit' (j : Fin m) : (Alg').crit (RealizeQiSource.eval Cmp' z' (gen j)) = c' j :=
    crit_eq_transfer z z' (gen j) (rep j) ((hgen_crit j).trans (hrep_crit j).symm)
  let IsActive (r : ℕ) : Prop :=
    ∃ j : Fin m, r = j.val + 1 ∧ IsActiveBand j
  -- (F) Per-band level `lvl`, top representative `topPt`, color `col < k`, and `tail`.
  let topM : ℕ :=
    if hm : 1 ≤ m then
      let gm := RealizeQiSource.eval Cmp z (gen ⟨m - 1, by omega⟩)
      (Finset.univ.filter (fun a : Fin k => band a = m)).sup (fun a => topL gm (u a))
    else 0
  let lvl (a : Fin k) : ℕ :=
    if hr : 1 ≤ band a then
      let g := RealizeQiSource.eval Cmp z (gen ⟨band a - 1, by have := hband_le a; omega⟩)
      if hrm : band a < m then
        interiorL g (c ⟨band a, hrm⟩) (u a)
      else
        topL g (u a)
    else 0
  let topPt (a : Fin k) : Set.Iio o :=
    if hr : 1 ≤ band a then
      let g := RealizeQiSource.eval Cmp z (gen ⟨band a - 1, by have := hband_le a; omega⟩)
      if hrm : band a < m then
        interiorTop g (c ⟨band a, hrm⟩) (u a)
      else
        topTop g topM (u a)
    else u a
  let topSet (r : ℕ) : Finset (Set.Iio o) :=
    (Finset.univ.filter (fun a : Fin k => band a = r)).image topPt
  let col (a : Fin k) : ℕ :=
    if IsActive (band a) then rankInFinset (topSet (band a)) (topPt a) else a.val
  have hcol_lt (a : Fin k) : col a < k := by
    unfold col
    split_ifs with hact
    · have hmem : topPt a ∈ topSet (band a) :=
        Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩, rfl⟩
      have h1 : rankInFinset (topSet (band a)) (topPt a) < (topSet (band a)).card :=
        rankInFinset_lt_card hmem
      have h2 : (topSet (band a)).card ≤ (Finset.univ.filter (fun b : Fin k => band b = band a)).card :=
        Finset.card_image_le
      have h3 : (Finset.univ.filter (fun b : Fin k => band b = band a)).card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_univ, Fintype.card_fin] at h3
      omega
    · exact a.isLt
  let tail (a : Fin k) : ℕ := band a * k + col a + 1
  -- (G) Limit base `baseL a : Ordinal.{v}` and target witness `φ : Fin k → Set.Iio o'`.
  let baseL (a : Fin k) : Ordinal.{v} :=
    if hr : 1 ≤ band a then
      let j0 : Fin m := ⟨band a - 1, by have := hband_le a; omega⟩
      if IsActive (band a) then
        let g' := RealizeQiSource.eval Cmp' z' (gen j0)
        if hr2 : 2 ≤ band a then
          (kappa Alg' g' (lvl a)).val + (c' ⟨band a - 2, by have := hband_le a; omega⟩).val
        else
          (kappa Alg' g' (lvl a)).val
      else
        (c' j0).val
    else 0
  have hbaseL_lim (a : Fin k) (hr : 1 ≤ band a) : IsSuccPrelimit (baseL a) := by
    dsimp only [baseL]
    rw [dif_pos hr]
    split_ifs with hact hr2
    · let j_lo : Fin m := ⟨band a - 2, by have := hband_le a; omega⟩
      exact isSuccPrelimit_add_of_pos (prelimit_of_isCrit (hc'_isCrit j_lo)) (pos_of_isCrit (hc'_isCrit j_lo))
    · exact prelimit_of_isCrit (kappa_isCrit _ (lvl a))
    · exact prelimit_of_isCrit (hc'_isCrit ⟨band a - 1, by have := hband_le a; omega⟩)
  have hphi_val_lt (a : Fin k) :
      (if 1 ≤ band a then baseL a + (tail a : Ordinal.{v}) else (a.val : Ordinal.{v})) < o' := by
    split_ifs with hr
    · dsimp only [baseL]
      rw [dif_pos hr]
      split_ifs with hact hr2
      · let j0 : Fin m := ⟨band a - 1, by have := hband_le a; omega⟩
        let j_lo : Fin m := ⟨band a - 2, by have := hband_le a; omega⟩
        let g' := RealizeQiSource.eval Cmp' z' (gen j0)
        have hlo_lt_g' : c' j_lo < (Alg').crit g' := by
          rw [hgen_crit' j0]
          exact hc'_strict (Fin.lt_def.mpr (by dsimp [j_lo, j0]; omega))
        have h1 : (c' j_lo).val + (tail a : Ordinal.{v}) < (kappa Alg' g' (lvl a + 1)).val :=
          add_lt_of_isCrit_val (kappa_isCrit g' (lvl a + 1))
            (Subtype.coe_lt_coe.mpr (hlo_lt_g'.trans_le (kappa_ge_crit g' (lvl a + 1))))
            (nat_lt_crit g' (tail a) |>.trans_le (Subtype.coe_le_coe.mpr (kappa_ge_crit g' (lvl a + 1))))
        have h2 : (kappa Alg' g' (lvl a)).val + ((c' j_lo).val + (tail a : Ordinal.{v})) <
            (kappa Alg' g' (lvl a + 1)).val :=
          add_lt_of_isCrit_val (kappa_isCrit g' (lvl a + 1))
            (Subtype.coe_lt_coe.mpr (kappa_strictMono g' (Nat.lt_succ_self (lvl a)))) h1
        rw [add_assoc]
        exact h2.trans (kappa Alg' g' (lvl a + 1)).prop
      · let j0 : Fin m := ⟨band a - 1, by have := hband_le a; omega⟩
        let g' := RealizeQiSource.eval Cmp' z' (gen j0)
        have h1 : (kappa Alg' g' (lvl a)).val + (tail a : Ordinal.{v}) <
            (kappa Alg' g' (lvl a + 1)).val :=
          add_lt_of_isCrit_val (kappa_isCrit g' (lvl a + 1))
            (Subtype.coe_lt_coe.mpr (kappa_strictMono g' (Nat.lt_succ_self (lvl a))))
            (nat_lt_crit g' (tail a) |>.trans_le (Subtype.coe_le_coe.mpr (kappa_ge_crit g' (lvl a + 1))))
        exact h1.trans (kappa Alg' g' (lvl a + 1)).prop
      · let j0 : Fin m := ⟨band a - 1, by have := hband_le a; omega⟩
        let g' := RealizeQiSource.eval Cmp' z' (rep j0)
        have h1 : (c' j0).val + (tail a : Ordinal.{v}) < ((Alg').act g' (c' j0)).val :=
          add_lt_of_isCrit_val (act_crit_isCrit g' (hc'_isCrit j0))
            (Subtype.coe_lt_coe.mpr (act_gt_of_crit_le g' le_rfl))
            (nat_lt_crit g' (tail a) |>.trans (Subtype.coe_lt_coe.mpr (act_gt_of_crit_le g' le_rfl)))
        exact h1.trans ((Alg').act g' (c' j0)).prop
    · exact nat_lt_o z' a.val
  let φ : Fin k → Set.Iio o' := fun a =>
    ⟨if 1 ≤ band a then baseL a + (tail a : Ordinal.{v}) else (a.val : Ordinal.{v}), hphi_val_lt a⟩
  have hphi_val_pos (a : Fin k) (hr : 1 ≤ band a) :
      (φ a).val = baseL a + (tail a : Ordinal.{v}) := by
    simp only [φ, if_pos hr]
  have hphi_val_zero (a : Fin k) (hr : band a = 0) : (φ a).val = (a.val : Ordinal.{v}) := by
    simp only [φ, hr, show ¬ (1 ≤ 0) by omega, ↓reduceIte]
  -- (H) Band bounds for `φ`: `c' (r - 1) ≤ φ a < c' r` for `1 ≤ r`, and `φ a < c' 0` for `r = 0`.
  have hphi_lt_c' (a : Fin k) (j : Fin m) (hj : band a ≤ j.val) : φ a < c' j := by
    by_cases hr : 1 ≤ band a
    · rw [← Subtype.coe_lt_coe, hphi_val_pos a hr]
      dsimp only [baseL]
      rw [dif_pos hr]
      split_ifs with hact hr2
      · let j0 : Fin m := ⟨band a - 1, by have := hband_le a; omega⟩
        let j_lo : Fin m := ⟨band a - 2, by have := hband_le a; omega⟩
        let g := RealizeQiSource.eval Cmp z (gen j0)
        let g' := RealizeQiSource.eval Cmp' z' (gen j0)
        have hrm : band a < m := by omega
        let j_hi : Fin m := ⟨band a, hrm⟩
        have hga_lo : (Alg).crit g ≤ u a := by
          rw [hgen_crit j0]; exact (hband_ge_iff a j0).mpr (by dsimp [j0]; omega)
        have hga_hi : u a < c j_hi := (hband_lt_iff a j_hi).mpr le_rfl
        have hgc : (Alg).crit g < c j_hi := by
          rw [hgen_crit j0]; exact hc_strict (Fin.lt_def.mpr (by dsimp [j0, j_hi]; omega))
        have hlvl_eq : lvl a = interiorL g (c j_hi) (u a) := by
          dsimp only [lvl]; rw [dif_pos hr, dif_pos hrm]
        have hlvl_lt : lvl a < interiorT g (c j_hi) := by
          rw [hlvl_eq]; exact interiorL_lt_T g hgc hga_lo hga_hi
        have hkap_lt_z : kappa Alg g (lvl a) < c j_hi :=
          ((kappa_strictMono g).monotone (by omega : lvl a ≤ interiorT g (c j_hi) - 1)).trans_lt
            (kappa_interiorT_pred_lt g hgc)
        have hkap_lt_z' : kappa Alg' g' (lvl a) < c' j_hi := by
          have h1 : kappa Alg g (lvl a) < (Alg).crit (RealizeQiSource.eval Cmp z (rep j_hi)) := by
            rw [hrep_crit j_hi]; exact hkap_lt_z
          exact (kappa_lt_crit_iff z z' (gen j0) (rep j_hi) (lvl a)).mp h1
        have hkap_lt_j : kappa Alg' g' (lvl a) < c' j :=
          hkap_lt_z'.trans_le (hc'_strict.monotone (Fin.le_def.mpr (by dsimp [j_hi]; omega)))
        have hlo_lt_j : c' j_lo < c' j := hc'_strict (Fin.lt_def.mpr (by dsimp [j_lo]; omega))
        have htail_lt_j : (tail a : Ordinal.{v}) < (c' j).val :=
          nat_lt_crit (RealizeQiSource.eval Cmp' z' (rep j)) (tail a)
        have h1 : (kappa Alg' g' (lvl a)).val + (c' j_lo).val < (c' j).val :=
          add_lt_of_isCrit_val (hc'_isCrit j) (Subtype.coe_lt_coe.mpr hkap_lt_j) (Subtype.coe_lt_coe.mpr hlo_lt_j)
        exact add_lt_of_isCrit_val (hc'_isCrit j) h1 htail_lt_j
      · let j0 : Fin m := ⟨band a - 1, by have := hband_le a; omega⟩
        let g := RealizeQiSource.eval Cmp z (gen j0)
        let g' := RealizeQiSource.eval Cmp' z' (gen j0)
        have hrm : band a < m := by omega
        let j_hi : Fin m := ⟨band a, hrm⟩
        have hga_lo : (Alg).crit g ≤ u a := by
          rw [hgen_crit j0]; exact (hband_ge_iff a j0).mpr (by dsimp [j0]; omega)
        have hga_hi : u a < c j_hi := (hband_lt_iff a j_hi).mpr le_rfl
        have hgc : (Alg).crit g < c j_hi := by
          rw [hgen_crit j0]; exact hc_strict (Fin.lt_def.mpr (by dsimp [j0, j_hi]; omega))
        have hlvl_eq : lvl a = interiorL g (c j_hi) (u a) := by
          dsimp only [lvl]; rw [dif_pos hr, dif_pos hrm]
        have hlvl_lt : lvl a < interiorT g (c j_hi) := by
          rw [hlvl_eq]; exact interiorL_lt_T g hgc hga_lo hga_hi
        have hkap_lt_z : kappa Alg g (lvl a) < c j_hi :=
          ((kappa_strictMono g).monotone (by omega : lvl a ≤ interiorT g (c j_hi) - 1)).trans_lt
            (kappa_interiorT_pred_lt g hgc)
        have hkap_lt_z' : kappa Alg' g' (lvl a) < c' j_hi := by
          have h1 : kappa Alg g (lvl a) < (Alg).crit (RealizeQiSource.eval Cmp z (rep j_hi)) := by
            rw [hrep_crit j_hi]; exact hkap_lt_z
          exact (kappa_lt_crit_iff z z' (gen j0) (rep j_hi) (lvl a)).mp h1
        have hkap_lt_j : kappa Alg' g' (lvl a) < c' j :=
          hkap_lt_z'.trans_le (hc'_strict.monotone (Fin.le_def.mpr (by dsimp [j_hi]; omega)))
        have htail_lt_j : (tail a : Ordinal.{v}) < (c' j).val :=
          nat_lt_crit (RealizeQiSource.eval Cmp' z' (rep j)) (tail a)
        exact add_lt_of_isCrit_val (hc'_isCrit j) (Subtype.coe_lt_coe.mpr hkap_lt_j) htail_lt_j
      · let j0 : Fin m := ⟨band a - 1, by have := hband_le a; omega⟩
        have hj0_lt : c' j0 < c' j := hc'_strict (Fin.lt_def.mpr (by dsimp [j0]; omega))
        have htail_lt_j : (tail a : Ordinal.{v}) < (c' j).val :=
          nat_lt_crit (RealizeQiSource.eval Cmp' z' (rep j)) (tail a)
        exact add_lt_of_isCrit_val (hc'_isCrit j) (Subtype.coe_lt_coe.mpr hj0_lt) htail_lt_j
    · have h0 : band a = 0 := by omega
      rw [← Subtype.coe_lt_coe, hphi_val_zero a h0]
      exact nat_lt_crit (RealizeQiSource.eval Cmp' z' (rep j)) a.val
  have hphi_ge_c' (a : Fin k) (j : Fin m) (hj : j.val < band a) : c' j ≤ φ a := by
    have hr : 1 ≤ band a := by omega
    rw [← Subtype.coe_le_coe, hphi_val_pos a hr]
    let j0 : Fin m := ⟨band a - 1, by have := hband_le a; omega⟩
    have hj_le_j0 : (c' j).val ≤ (c' j0).val :=
      Subtype.coe_le_coe.mpr (hc'_strict.monotone (Fin.le_def.mpr (by dsimp [j0]; omega)))
    have hbase_ge : (c' j0).val ≤ baseL a := by
      dsimp only [baseL]
      rw [dif_pos hr]
      split_ifs with hact hr2
      · have h1 : (c' j0).val ≤ (kappa Alg' (RealizeQiSource.eval Cmp' z' (gen j0)) (lvl a)).val := by
          rw [← hgen_crit' j0]
          exact Subtype.coe_le_coe.mpr (kappa_ge_crit _ (lvl a))
        exact h1.trans le_self_add
      · rw [← hgen_crit' j0]
        exact Subtype.coe_le_coe.mpr (kappa_ge_crit _ (lvl a))
      · exact le_rfl
    exact (hj_le_j0.trans hbase_ge).trans le_self_add
  -- (I) Strict monotonicity of `φ : Fin k → Set.Iio o'`.
  have hphi_strict : StrictMono φ := by
    intro a b hab
    have hble : band a ≤ band b := hband_mono hab.le
    rcases lt_or_eq_of_le hble with hblt | hbeq
    · let j : Fin m := ⟨band a, by have := hband_le b; omega⟩
      exact (hphi_lt_c' a j le_rfl).trans_le (hphi_ge_c' b j hblt)
    · by_cases hr : 1 ≤ band a
      · have hrb : 1 ≤ band b := hbeq ▸ hr
        rw [← Subtype.coe_lt_coe, hphi_val_pos a hr, hphi_val_pos b hrb]
        by_cases hact : IsActive (band a)
        · have hact_b : IsActive (band b) := hbeq ▸ hact
          let j0 : Fin m := ⟨band a - 1, by have := hband_le a; omega⟩
          let g := RealizeQiSource.eval Cmp z (gen j0)
          let g' := RealizeQiSource.eval Cmp' z' (gen j0)
          have hga : (Alg).crit g ≤ u a := by
            rw [hgen_crit j0]; exact (hband_ge_iff a j0).mpr (by dsimp [j0]; omega)
          have hgb : (Alg).crit g ≤ u b := by
            rw [hgen_crit j0]; exact (hband_ge_iff b j0).mpr (by dsimp [j0]; omega)
          have hlvl_le : lvl a ≤ lvl b := by
            by_cases hrm : band a < m
            · have hrmb : band b < m := hbeq ▸ hrm
              have h1 : lvl a = interiorL g (c ⟨band a, hrm⟩) (u a) := by
                dsimp only [lvl]; rw [dif_pos hr, dif_pos hrm]
              have h2 : lvl b = interiorL g (c ⟨band a, hrm⟩) (u b) := by
                dsimp only [lvl]; rw [dif_pos hrb, dif_pos hrmb]; simp only [g, j0, ← hbeq]
              rw [h1, h2]
              exact interiorL_mono g (c ⟨band a, hrm⟩) hga (hu_strict hab).le
            · have hrmb : ¬ band b < m := hbeq ▸ hrm
              have h1 : lvl a = topL g (u a) := by
                dsimp only [lvl]; rw [dif_pos hr, dif_neg hrm]
              have h2 : lvl b = topL g (u b) := by
                dsimp only [lvl]; rw [dif_pos hrb, dif_neg hrmb]; simp only [g, j0, ← hbeq]
              rw [h1, h2]
              exact topL_mono g hgb (hu_strict hab).le
          rcases lt_or_eq_of_le hlvl_le with hllt | hleq
          · by_cases hr2 : 2 ≤ band a
            · have hr2b : 2 ≤ band b := hbeq ▸ hr2
              let j_lo : Fin m := ⟨band a - 2, by have := hband_le a; omega⟩
              have hlo_lt_g' : c' j_lo < (Alg').crit g' := by
                rw [hgen_crit' j0]; exact hc'_strict (Fin.lt_def.mpr (by dsimp [j_lo, j0]; omega))
              have hlt1 : (kappa Alg' g' (lvl a)).val + (c' j_lo).val < (kappa Alg' g' (lvl b)).val :=
                add_lt_of_isCrit_val (kappa_isCrit g' (lvl b))
                  (Subtype.coe_lt_coe.mpr (kappa_strictMono g' hllt))
                  (Subtype.coe_lt_coe.mpr (hlo_lt_g'.trans_le (kappa_ge_crit g' (lvl b))))
              have hlt2 : ((kappa Alg' g' (lvl a)).val + (c' j_lo).val) + (tail a : Ordinal.{v}) <
                  (kappa Alg' g' (lvl b)).val :=
                add_lt_of_isCrit_val (kappa_isCrit g' (lvl b)) hlt1
                  (nat_lt_crit g' (tail a) |>.trans_le (Subtype.coe_le_coe.mpr (kappa_ge_crit g' (lvl b))))
              have hba : baseL a = (kappa Alg' g' (lvl a)).val + (c' j_lo).val := by
                dsimp only [baseL]; rw [dif_pos hr, if_pos hact, dif_pos hr2]
              have hbb : baseL b = (kappa Alg' g' (lvl b)).val + (c' j_lo).val := by
                dsimp only [baseL]; rw [dif_pos hrb, if_pos hact_b, dif_pos hr2b]
                simp only [g', j0, j_lo, ← hbeq]
              rw [hba, hbb]
              exact hlt2.trans_le (le_self_add.trans le_self_add)
            · have hr2b : ¬ 2 ≤ band b := hbeq ▸ hr2
              have hba : baseL a = (kappa Alg' g' (lvl a)).val := by
                dsimp only [baseL]; rw [dif_pos hr, if_pos hact, dif_neg hr2]
              have hbb : baseL b = (kappa Alg' g' (lvl b)).val := by
                dsimp only [baseL]; rw [dif_pos hrb, if_pos hact_b, dif_neg hr2b]
                simp only [g', j0, ← hbeq]
              rw [hba, hbb]
              have hlt1 : (kappa Alg' g' (lvl a)).val + (tail a : Ordinal.{v}) < (kappa Alg' g' (lvl b)).val :=
                add_lt_of_isCrit_val (kappa_isCrit g' (lvl b))
                  (Subtype.coe_lt_coe.mpr (kappa_strictMono g' hllt))
                  (nat_lt_crit g' (tail a) |>.trans_le (Subtype.coe_le_coe.mpr (kappa_ge_crit g' (lvl b))))
              exact hlt1.trans_le le_self_add
          · have hbase_eq : baseL a = baseL b := by
              dsimp only [baseL]
              rw [dif_pos hr, dif_pos hrb, if_pos hact, if_pos hact_b]
              by_cases hr2 : 2 ≤ band a
              · have hr2b : 2 ≤ band b := hbeq ▸ hr2
                rw [dif_pos hr2, dif_pos hr2b]
                simp only [← hbeq, hleq]
              · have hr2b : ¬ 2 ≤ band b := hbeq ▸ hr2
                rw [dif_neg hr2, dif_neg hr2b]
                simp only [← hbeq, hleq]
            rw [hbase_eq]
            have htop_lt : topPt a < topPt b := by
              by_cases hrm : band a < m
              · have hrmb : band b < m := hbeq ▸ hrm
                have ha_hi : u a < c ⟨band a, hrm⟩ := (hband_lt_iff a ⟨band a, hrm⟩).mpr le_rfl
                have hb_hi : u b < c ⟨band a, hrm⟩ := (hband_lt_iff b ⟨band a, hrm⟩).mpr (by dsimp; omega)
                have hl_eq : interiorL g (c ⟨band a, hrm⟩) (u a) = interiorL g (c ⟨band a, hrm⟩) (u b) := by
                  have h1 : lvl a = interiorL g (c ⟨band a, hrm⟩) (u a) := by
                    dsimp only [lvl]; rw [dif_pos hr, dif_pos hrm]
                  have h2 : lvl b = interiorL g (c ⟨band a, hrm⟩) (u b) := by
                    dsimp only [lvl]; rw [dif_pos hrb, dif_pos hrmb]; simp only [g, j0, ← hbeq]
                  rw [← h1, ← h2, hleq]
                have ht1 : topPt a = interiorTop g (c ⟨band a, hrm⟩) (u a) := by
                  dsimp only [topPt]; rw [dif_pos hr, dif_pos hrm]
                have ht2 : topPt b = interiorTop g (c ⟨band a, hrm⟩) (u b) := by
                  dsimp only [topPt]; rw [dif_pos hrb, dif_pos hrmb]; simp only [g, j0, ← hbeq]
                rw [ht1, ht2]
                exact interiorTop_strictMono_of_eq_L g (c ⟨band a, hrm⟩) hga ha_hi hgb hb_hi (hu_strict hab) hl_eq
              · have hrmb : ¬ band b < m := hbeq ▸ hrm
                have hl_eq : topL g (u a) = topL g (u b) := by
                  have h1 : lvl a = topL g (u a) := by
                    dsimp only [lvl]; rw [dif_pos hr, dif_neg hrm]
                  have h2 : lvl b = topL g (u b) := by
                    dsimp only [lvl]; rw [dif_pos hrb, dif_neg hrmb]; simp only [g, j0, ← hbeq]
                  rw [← h1, ← h2, hleq]
                have ht1 : topPt a = topTop g topM (u a) := by
                  dsimp only [topPt]; rw [dif_pos hr, dif_neg hrm]
                have ht2 : topPt b = topTop g topM (u b) := by
                  dsimp only [topPt]; rw [dif_pos hrb, dif_neg hrmb]; simp only [g, j0, ← hbeq]
                rw [ht1, ht2]
                exact topTop_strictMono_of_eq_L g topM (hu_strict hab) hl_eq
            have hcol_lt_ab : col a < col b := by
              dsimp only [col]
              rw [if_pos hact, if_pos hact_b, ← hbeq]
              have hma : topPt a ∈ topSet (band a) :=
                Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩, rfl⟩
              have hmb : topPt b ∈ topSet (band a) :=
                Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbeq.symm⟩, rfl⟩
              exact (rankInFinset_lt_iff hma hmb).mpr htop_lt
            have htail_lt : tail a < tail b := by dsimp only [tail]; rw [hbeq]; omega
            exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr htail_lt)
        · have hact_b : ¬ IsActive (band b) := hbeq ▸ hact
          have hbase_eq : baseL a = baseL b := by
            dsimp only [baseL]; rw [dif_pos hr, dif_pos hrb, if_neg hact, if_neg hact_b]
            simp only [← hbeq]
          rw [hbase_eq]
          have hcol_lt_ab : col a < col b := by
            dsimp only [col]; rw [if_neg hact, if_neg hact_b]; exact hab
          have htail_lt : tail a < tail b := by dsimp only [tail]; rw [hbeq]; omega
          exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr htail_lt)
      · have h0a : band a = 0 := by omega
        have h0b : band b = 0 := by omega
        rw [← Subtype.coe_lt_coe, hphi_val_zero a h0a, hphi_val_zero b h0b]
        exact Nat.cast_lt.mpr hab
  -- (J) Exact preservation of every `w ∈ W` action on `u` vs `φ`.
  have hact_iff : ∀ w ∈ W, ∀ a b : Fin k,
      (Alg).act (RealizeQiSource.eval Cmp z w) (u a) = u b ↔
        (Alg').act (RealizeQiSource.eval Cmp' z' w) (φ a) = φ b := by
    intro w hw a b
    obtain ⟨j_w, hcw, hcw'⟩ := hcrit_idx w hw
    let h := RealizeQiSource.eval Cmp z w
    let h' := RealizeQiSource.eval Cmp' z' w
    by_cases hfix : band a ≤ j_w.val
    · have hlt_z : u a < (Alg).crit h := by rw [hcw]; exact (hband_lt_iff a j_w).mpr hfix
      have hlt_z' : φ a < (Alg').crit h' := by rw [hcw']; exact hphi_lt_c' a j_w hfix
      rw [(Alg).crit_fix h (u a) hlt_z, (Alg').crit_fix h' (φ a) hlt_z']
      exact ⟨fun heq => congrArg φ (hu_strict.injective heq),
             fun heq => congrArg u (hphi_strict.injective heq)⟩
    · have hge_band : j_w.val < band a := not_le.mp hfix
      have hr : 1 ≤ band a := by omega
      have hge_z : (Alg).crit h ≤ u a := by rw [hcw]; exact (hband_ge_iff a j_w).mpr hge_band
      have hge_z' : (Alg').crit h' ≤ φ a := by rw [hcw']; exact hphi_ge_c' a j_w hge_band
      by_cases hsame : band a = j_w.val + 1
      · by_cases hact_j : IsActiveBand j_w
        · -- Active band `r = j_w + 1`: `w` is a composition power `(gen j_w)^[d]` (`d ≥ 1`).
          have hact_r : IsActive (band a) := ⟨j_w, hsame, hact_j⟩
          obtain ⟨d, hd⟩ := hgen_pow j_w hact_j w hw hcw
          have hd_pos : 1 ≤ d := isCompPower_pos hd
          let g := RealizeQiSource.eval Cmp z (gen j_w)
          let g' := RealizeQiSource.eval Cmp' z' (gen j_w)
          have hga_lo : (Alg).crit g ≤ u a := by rw [hgen_crit j_w]; exact hcw ▸ hge_z
          have hj0_eq : (⟨band a - 1, by have := hband_le a; omega⟩ : Fin m) = j_w :=
            Fin.ext (by dsimp; omega)
          have hact_z_eq : (Alg).act h (u a) = ((Alg).act g)^[d] (u a) :=
            isCompPower_eval_act z hd (u a)
          have hact_z'_eq : (Alg').act h' (φ a) = ((Alg').act g')^[d] (φ a) :=
            isCompPower_eval_act z' hd (φ a)
          -- Compute `(((Alg').act g')^[d] (φ a)).val` explicitly.
          have hact_phi_val : (((Alg').act g')^[d] (φ a)).val =
              (if hr2 : 2 ≤ band a then
                ((kappa Alg' g' (lvl a + d)).val +
                  (c' ⟨band a - 2, by have := hband_le a; omega⟩).val)
              else
                (kappa Alg' g' (lvl a + d)).val) + (tail a : Ordinal.{v}) := by
            by_cases hr2 : 2 ≤ band a
            · rw [dif_pos hr2]
              let j_lo : Fin m := ⟨band a - 2, by have := hband_le a; omega⟩
              have hlo_lt_g' : c' j_lo < (Alg').crit g' := by
                rw [hgen_crit' j_w]; exact hc'_strict (Fin.lt_def.mpr (by dsimp [j_lo]; omega))
              have hδ_lt_g' : (c' j_lo).val + (tail a : Ordinal.{v}) < ((Alg').crit g').val :=
                add_lt_of_isCrit_val ⟨g', rfl⟩ (Subtype.coe_lt_coe.mpr hlo_lt_g') (nat_lt_crit g' (tail a))
              let δ : Set.Iio o' := ⟨(c' j_lo).val + (tail a : Ordinal.{v}), hδ_lt_g'.trans ((Alg').crit g').prop⟩
              have hphi_eq := hphi_val_pos a hr
              dsimp only [baseL] at hphi_eq
              rw [dif_pos hr, if_pos hact_r, dif_pos hr2] at hphi_eq
              have hphi_eq' : (φ a).val = (kappa Alg' g' (lvl a)).val + δ.val := by
                dsimp only [δ, g', j_lo]
                rw [hphi_eq, hj0_eq, add_assoc]
              have hlt_sub : (kappa Alg' g' (lvl a)).val + δ.val < o' := by
                rw [← hphi_eq']; exact (φ a).prop
              have hphi_sub : φ a = ⟨(kappa Alg' g' (lvl a)).val + δ.val, hlt_sub⟩ :=
                Subtype.ext hphi_eq'
              rw [hphi_sub, act_iterate_kappa_add_of_lt_crit g' hδ_lt_g' (lvl a) d hlt_sub]
              dsimp only [δ, j_lo]; rw [add_assoc]
            · rw [dif_neg hr2]
              have hδ_lt_g' : (tail a : Ordinal.{v}) < ((Alg').crit g').val := nat_lt_crit g' (tail a)
              let δ : Set.Iio o' := ⟨(tail a : Ordinal.{v}), hδ_lt_g'.trans ((Alg').crit g').prop⟩
              have hphi_eq := hphi_val_pos a hr
              dsimp only [baseL] at hphi_eq
              rw [dif_pos hr, if_pos hact_r, dif_neg hr2] at hphi_eq
              have hphi_eq' : (φ a).val = (kappa Alg' g' (lvl a)).val + δ.val := by
                dsimp only [δ, g']; rw [hphi_eq, hj0_eq]
              have hlt_sub : (kappa Alg' g' (lvl a)).val + δ.val < o' := by
                rw [← hphi_eq']; exact (φ a).prop
              have hphi_sub : φ a = ⟨(kappa Alg' g' (lvl a)).val + δ.val, hlt_sub⟩ :=
                Subtype.ext hphi_eq'
              rw [hphi_sub, act_iterate_kappa_add_of_lt_crit g' hδ_lt_g' (lvl a) d hlt_sub]
          constructor
          · intro hact
            have hab : a ≠ b := by
              intro heq; subst heq
              exact (act_gt_of_crit_le h hge_z).ne' hact
            have hbb := (hcross_band w hw a b hab hact j_w hcw).2
            have hbeq : band a = band b := by omega
            have hrb : 1 ≤ band b := hbeq ▸ hr
            have hact_b : IsActive (band b) := hbeq ▸ hact_r
            have hgb_lo : (Alg).crit g ≤ u b := by
              rw [hgen_crit j_w]; exact (hband_ge_iff b j_w).mpr (by omega)
            have hact_iter : ((Alg).act g)^[d] (u a) = u b := hact_z_eq ▸ hact
            have ⟨hlvl_eq, htop_eq⟩ : lvl b = lvl a + d ∧ topPt a = topPt b := by
              by_cases hrm : band a < m
              · have hrmb : band b < m := hbeq ▸ hrm
                have ha_hi : u a < c ⟨band a, hrm⟩ := (hband_lt_iff a ⟨band a, hrm⟩).mpr le_rfl
                have hb_hi : u b < c ⟨band a, hrm⟩ := (hband_lt_iff b ⟨band a, hrm⟩).mpr (by dsimp; omega)
                have hpair := (interior_act_iterate_iff g (c ⟨band a, hrm⟩) d hga_lo ha_hi hgb_lo hb_hi).mp hact_iter
                have hla : lvl a = interiorL g (c ⟨band a, hrm⟩) (u a) := by
                  dsimp only [lvl]; rw [dif_pos hr, dif_pos hrm, hj0_eq]
                have hlb : lvl b = interiorL g (c ⟨band a, hrm⟩) (u b) := by
                  dsimp only [lvl]; rw [dif_pos hrb, dif_pos hrmb]
                  have hj0b : (⟨band b - 1, by have := hband_le b; omega⟩ : Fin m) = j_w := Fin.ext (by dsimp; omega)
                  have hmb : (⟨band b, hrmb⟩ : Fin m) = ⟨band a, hrm⟩ := Fin.ext (by dsimp; omega)
                  rw [hj0b, hmb]
                have hta : topPt a = interiorTop g (c ⟨band a, hrm⟩) (u a) := by
                  dsimp only [topPt]; rw [dif_pos hr, dif_pos hrm, hj0_eq]
                have htb : topPt b = interiorTop g (c ⟨band a, hrm⟩) (u b) := by
                  dsimp only [topPt]; rw [dif_pos hrb, dif_pos hrmb]
                  have hj0b : (⟨band b - 1, by have := hband_le b; omega⟩ : Fin m) = j_w := Fin.ext (by dsimp; omega)
                  have hmb : (⟨band b, hrmb⟩ : Fin m) = ⟨band a, hrm⟩ := Fin.ext (by dsimp; omega)
                  rw [hj0b, hmb]
                rw [hla, hlb, hta, htb]; exact hpair
              · have hrmb : ¬ band b < m := hbeq ▸ hrm
                have hbm : band b = m := by have := hband_le b; omega
                have hM_ge : topL g (u b) ≤ topM := by
                  dsimp only [topM]
                  rw [dif_pos (by omega : 1 ≤ m)]
                  have hm_eq : (⟨m - 1, by omega⟩ : Fin m) = j_w := Fin.ext (by dsimp; omega)
                  rw [hm_eq]
                  exact Finset.le_sup (f := fun x => topL g (u x))
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbm⟩)
                have hpair := (top_act_iterate_iff g topM d hga_lo hgb_lo hM_ge).mp hact_iter
                have hla : lvl a = topL g (u a) := by
                  dsimp only [lvl]; rw [dif_pos hr, dif_neg hrm, hj0_eq]
                have hlb : lvl b = topL g (u b) := by
                  dsimp only [lvl]; rw [dif_pos hrb, dif_neg hrmb]
                  have hj0b : (⟨band b - 1, by have := hband_le b; omega⟩ : Fin m) = j_w := Fin.ext (by dsimp; omega)
                  rw [hj0b]
                have hta : topPt a = topTop g topM (u a) := by
                  dsimp only [topPt]; rw [dif_pos hr, dif_neg hrm, hj0_eq]
                have htb : topPt b = topTop g topM (u b) := by
                  dsimp only [topPt]; rw [dif_pos hrb, dif_neg hrmb]
                  have hj0b : (⟨band b - 1, by have := hband_le b; omega⟩ : Fin m) = j_w := Fin.ext (by dsimp; omega)
                  rw [hj0b]
                rw [hla, hlb, hta, htb]; exact hpair
            have hcol_eq : col a = col b := by
              dsimp only [col]; rw [if_pos hact_r, if_pos hact_b, ← hbeq, htop_eq]
            have htail_eq : tail a = tail b := by dsimp only [tail]; rw [hbeq, hcol_eq]
            apply Subtype.ext
            rw [hact_z'_eq, hact_phi_val, hphi_val_pos b hrb, htail_eq]
            congr 1
            dsimp only [baseL]
            rw [dif_pos hrb, if_pos hact_b]
            by_cases hr2 : 2 ≤ band a
            · have hr2b : 2 ≤ band b := hbeq ▸ hr2
              rw [dif_pos hr2, dif_pos hr2b]
              have hj0b : (⟨band b - 1, by have := hband_le b; omega⟩ : Fin m) = j_w := Fin.ext (by dsimp; omega)
              have hlob : (⟨band b - 2, by have := hband_le b; omega⟩ : Fin m) =
                  ⟨band a - 2, by have := hband_le a; omega⟩ := Fin.ext (by dsimp; omega)
              rw [hj0b, hlob, hlvl_eq]
            · have hr2b : ¬ 2 ≤ band b := hbeq ▸ hr2
              rw [dif_neg hr2, dif_neg hr2b]
              have hj0b : (⟨band b - 1, by have := hband_le b; omega⟩ : Fin m) = j_w := Fin.ext (by dsimp; omega)
              rw [hj0b, hlvl_eq]
          · intro hact'
            have hrb : 1 ≤ band b := by
              have hlt' : c' j_w < φ b := (hphi_ge_c' a j_w hge_band).trans_lt
                (by rw [← hact']; exact act_gt_of_crit_le h' hge_z')
              by_contra h0
              have hb0 : band b = 0 := by omega
              exact (hphi_lt_c' b j_w (by omega)).not_gt hlt'
            have hval : (((Alg').act g')^[d] (φ a)).val = (φ b).val :=
              congrArg Subtype.val (hact_z'_eq ▸ hact')
            rw [hact_phi_val, hphi_val_pos b hrb] at hval
            have hlim1 : IsSuccPrelimit
                (if hr2 : 2 ≤ band a then
                  (kappa Alg' g' (lvl a + d)).val +
                    (c' ⟨band a - 2, by have := hband_le a; omega⟩).val
                else
                  (kappa Alg' g' (lvl a + d)).val) := by
              split_ifs with hr2
              · let j_lo : Fin m := ⟨band a - 2, by have := hband_le a; omega⟩
                exact isSuccPrelimit_add_of_pos (prelimit_of_isCrit (hc'_isCrit j_lo))
                  (pos_of_isCrit (hc'_isCrit j_lo))
              · exact prelimit_of_isCrit (kappa_isCrit g' (lvl a + d))
            have hsplit := prelimit_add_nat_inj hlim1 (hbaseL_lim b hrb) hval
            have htc := tail_inj (hcol_lt a) (hcol_lt b) hsplit.2
            have hbeq : band a = band b := htc.1
            have hact_b : IsActive (band b) := hbeq ▸ hact_r
            have htop_eq : topPt a = topPt b := by
              have hcol_eq : col a = col b := htc.2
              dsimp only [col] at hcol_eq
              rw [if_pos hact_r, if_pos hact_b, ← hbeq] at hcol_eq
              have hma : topPt a ∈ topSet (band a) :=
                Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩, rfl⟩
              have hmb : topPt b ∈ topSet (band a) :=
                Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbeq.symm⟩, rfl⟩
              exact (rankInFinset_eq_iff hma hmb).mp hcol_eq
            have hlvl_eq : lvl b = lvl a + d := by
              have hL := hsplit.1
              dsimp only [baseL] at hL
              rw [dif_pos hrb, if_pos hact_b] at hL
              by_cases hr2 : 2 ≤ band a
              · have hr2b : 2 ≤ band b := hbeq ▸ hr2
                rw [dif_pos hr2, dif_pos hr2b] at hL
                let j_lo : Fin m := ⟨band a - 2, by have := hband_le a; omega⟩
                have hj0b : (⟨band b - 1, by have := hband_le b; omega⟩ : Fin m) = j_w := Fin.ext (by dsimp; omega)
                have hlob : (⟨band b - 2, by have := hband_le b; omega⟩ : Fin m) = j_lo := Fin.ext (by dsimp [j_lo]; omega)
                rw [hj0b, hlob] at hL
                have hlo_lt_g' : c' j_lo < (Alg').crit g' := by
                  rw [hgen_crit' j_w]; exact hc'_strict (Fin.lt_def.mpr (by dsimp [j_lo]; omega))
                exact (kappa_add_lt_crit_inj g' hlo_lt_g' hL).symm
              · have hr2b : ¬ 2 ≤ band b := hbeq ▸ hr2
                rw [dif_neg hr2, dif_neg hr2b] at hL
                have hj0b : (⟨band b - 1, by have := hband_le b; omega⟩ : Fin m) = j_w := Fin.ext (by dsimp; omega)
                rw [hj0b] at hL
                exact ((kappa_strictMono g').injective (Subtype.ext hL)).symm
            have hgb_lo : (Alg).crit g ≤ u b := by
              rw [hgen_crit j_w]; exact (hband_ge_iff b j_w).mpr (by omega)
            rw [hact_z_eq]
            by_cases hrm : band a < m
            · have hrmb : band b < m := hbeq ▸ hrm
              have ha_hi : u a < c ⟨band a, hrm⟩ := (hband_lt_iff a ⟨band a, hrm⟩).mpr le_rfl
              have hb_hi : u b < c ⟨band a, hrm⟩ := (hband_lt_iff b ⟨band a, hrm⟩).mpr (by dsimp; omega)
              apply (interior_act_iterate_iff g (c ⟨band a, hrm⟩) d hga_lo ha_hi hgb_lo hb_hi).mpr
              have hla : lvl a = interiorL g (c ⟨band a, hrm⟩) (u a) := by
                dsimp only [lvl]; rw [dif_pos hr, dif_pos hrm, hj0_eq]
              have hlb : lvl b = interiorL g (c ⟨band a, hrm⟩) (u b) := by
                dsimp only [lvl]; rw [dif_pos hrb, dif_pos hrmb]
                have hj0b : (⟨band b - 1, by have := hband_le b; omega⟩ : Fin m) = j_w := Fin.ext (by dsimp; omega)
                have hmb : (⟨band b, hrmb⟩ : Fin m) = ⟨band a, hrm⟩ := Fin.ext (by dsimp; omega)
                rw [hj0b, hmb]
              have hta : topPt a = interiorTop g (c ⟨band a, hrm⟩) (u a) := by
                dsimp only [topPt]; rw [dif_pos hr, dif_pos hrm, hj0_eq]
              have htb : topPt b = interiorTop g (c ⟨band a, hrm⟩) (u b) := by
                dsimp only [topPt]; rw [dif_pos hrb, dif_pos hrmb]
                have hj0b : (⟨band b - 1, by have := hband_le b; omega⟩ : Fin m) = j_w := Fin.ext (by dsimp; omega)
                have hmb : (⟨band b, hrmb⟩ : Fin m) = ⟨band a, hrm⟩ := Fin.ext (by dsimp; omega)
                rw [hj0b, hmb]
              rw [← hla, ← hlb, ← hta, ← htb]; exact ⟨hlvl_eq, htop_eq⟩
            · have hrmb : ¬ band b < m := hbeq ▸ hrm
              have hbm : band b = m := by have := hband_le b; omega
              have hM_ge : topL g (u b) ≤ topM := by
                dsimp only [topM]
                rw [dif_pos (by omega : 1 ≤ m)]
                have hm_eq : (⟨m - 1, by omega⟩ : Fin m) = j_w := Fin.ext (by dsimp; omega)
                rw [hm_eq]
                exact Finset.le_sup (f := fun x => topL g (u x))
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbm⟩)
              apply (top_act_iterate_iff g topM d hga_lo hgb_lo hM_ge).mpr
              have hla : lvl a = topL g (u a) := by
                dsimp only [lvl]; rw [dif_pos hr, dif_neg hrm, hj0_eq]
              have hlb : lvl b = topL g (u b) := by
                dsimp only [lvl]; rw [dif_pos hrb, dif_neg hrmb]
                have hj0b : (⟨band b - 1, by have := hband_le b; omega⟩ : Fin m) = j_w := Fin.ext (by dsimp; omega)
                rw [hj0b]
              have hta : topPt a = topTop g topM (u a) := by
                dsimp only [topPt]; rw [dif_pos hr, dif_neg hrm, hj0_eq]
              have htb : topPt b = topTop g topM (u b) := by
                dsimp only [topPt]; rw [dif_pos hrb, dif_neg hrmb]
                have hj0b : (⟨band b - 1, by have := hband_le b; omega⟩ : Fin m) = j_w := Fin.ext (by dsimp; omega)
                rw [hj0b]
              rw [← hla, ← hlb, ← hta, ← htb]; exact ⟨hlvl_eq, htop_eq⟩
        · -- Passive band `r = j_w + 1`: neither side has a cross-point edge.
          have hnot_act_r : ¬ IsActive (band a) := by
            rintro ⟨j', hj', hact'⟩
            have hj_eq : j' = j_w := Fin.ext (by omega)
            exact hact_j (hj_eq ▸ hact')
          constructor
          · intro hact
            exfalso
            have hab : a ≠ b := by
              intro heq; subst heq
              exact (act_gt_of_crit_le h hge_z).ne' hact
            obtain ⟨i₁, rfl⟩ := hidx_surj a
            obtain ⟨i₂, rfl⟩ := hidx_surj b
            have hlt_or : P.lt i₁ i₂ ∨ P.lt i₂ i₁ := by
              rcases lt_or_gt_of_ne hab with h1 | h2
              · left; exact (hlt i₁ i₂).mp (by rw [← hu_idx i₁, ← hu_idx i₂]; exact hu_strict h1)
              · right; exact (hlt i₂ i₁).mp (by rw [← hu_idx i₁, ← hu_idx i₂]; exact hu_strict h2)
            have hpmv : P.move w i₁ i₂ := (hmv w hw i₁ i₂).mp (by rwa [← hu_idx i₁, ← hu_idx i₂])
            exact hact_j ⟨w, hw, hcw, i₁, i₂, hlt_or, hpmv⟩
          · intro hact'
            exfalso
            have hrb : 1 ≤ band b := by
              have hlt' : c' j_w < φ b := (hphi_ge_c' a j_w hge_band).trans_lt
                (by rw [← hact']; exact act_gt_of_crit_le h' hge_z')
              by_contra h0
              have hb0 : band b = 0 := by omega
              exact (hphi_lt_c' b j_w (by omega)).not_gt hlt'
            have hval : ((Alg').act h' (φ a)).val = (φ b).val := congrArg Subtype.val hact'
            rw [hphi_val_pos b hrb] at hval
            let j0 : Fin m := ⟨band a - 1, by have := hband_le a; omega⟩
            have hj0_eq : j0 = j_w := Fin.ext (by dsimp [j0]; omega)
            have hphi_eq := hphi_val_pos a hr
            dsimp only [baseL] at hphi_eq
            rw [dif_pos hr, if_neg hnot_act_r] at hphi_eq
            have hphi_sub : φ a = ⟨(c' j0).val + (tail a : Ordinal.{v}), hphi_eq ▸ (φ a).prop⟩ :=
              Subtype.ext hphi_eq
            have hact_va : ((Alg').act h' (φ a)).val =
                ((Alg').act h' (c' j0)).val + (tail a : Ordinal.{v}) := by
              rw [hphi_sub, act_add h' (c' j0) ⟨(tail a : Ordinal.{v}), nat_lt_o h' (tail a)⟩ _,
                  act_nat h']
            rw [hact_va] at hval
            have hlim1 : IsSuccPrelimit ((Alg').act h' (c' j0)).val :=
              prelimit_of_isCrit (act_crit_isCrit h' (hc'_isCrit j0))
            have hsplit := prelimit_add_nat_inj hlim1 (hbaseL_lim b hrb) hval
            have hbeq : band a = band b := (tail_inj (hcol_lt a) (hcol_lt b) hsplit.2).1
            have hnot_act_b : ¬ IsActive (band b) := hbeq ▸ hnot_act_r
            have hL := hsplit.1
            dsimp only [baseL] at hL
            rw [dif_pos hrb, if_neg hnot_act_b] at hL
            have hL' : (Alg').act h' (c' j0) = c' j0 := Subtype.ext (by simpa [j0, ← hbeq] using hL)
            have hlt_j0 : c' j0 < (Alg').crit h' := (RoadRecover.fixed_iff h' (c' j0)).mp hL'
            have hge_j0 : (Alg').crit h' ≤ c' j0 := by rw [hcw', hj0_eq]
            exact hlt_j0.not_ge hge_j0
      · -- Higher band `band a > j_w + 1`: `h` has strictly lower critical point; both sides are false.
        have hjw_lt : j_w.val + 1 < band a := by omega
        constructor
        · intro hact
          exfalso
          have hab : a ≠ b := by
            intro heq; subst heq
            exact (act_gt_of_crit_le h hge_z).ne' hact
          have hba := (hcross_band w hw a b hab hact j_w hcw).1
          omega
        · intro hact'
          exfalso
          have hrb : 1 ≤ band b := by
            have hlt' : c' j_w < φ b := (hphi_ge_c' a j_w hge_band).trans_lt
              (by rw [← hact']; exact act_gt_of_crit_le h' hge_z')
            by_contra h0
            have hb0 : band b = 0 := by omega
            exact (hphi_lt_c' b j_w (by omega)).not_gt hlt'
          have hval : ((Alg').act h' (φ a)).val = (φ b).val := congrArg Subtype.val hact'
          rw [hphi_val_pos b hrb] at hval
          by_cases hact_r : IsActive (band a)
          · have hr2 : 2 ≤ band a := by omega
            let j0 : Fin m := ⟨band a - 1, by have := hband_le a; omega⟩
            let j_lo : Fin m := ⟨band a - 2, by have := hband_le a; omega⟩
            let g' := RealizeQiSource.eval Cmp' z' (gen j0)
            have hcrit_le_lo : (Alg').crit h' ≤ c' j_lo := by
              rw [hcw']; exact hc'_strict.monotone (Fin.le_def.mpr (by dsimp [j_lo]; omega))
            have hlo_lt_g' : c' j_lo < (Alg').crit g' := by
              rw [hgen_crit' j0]; exact hc'_strict (Fin.lt_def.mpr (by dsimp [j_lo, j0]; omega))
            have hδ_lt_o' : (c' j_lo).val + (tail a : Ordinal.{v}) < o' := by
              have h1 : (c' j_lo).val + (tail a : Ordinal.{v}) < ((Alg').crit g').val :=
                add_lt_of_isCrit_val ⟨g', rfl⟩ (Subtype.coe_lt_coe.mpr hlo_lt_g') (nat_lt_crit g' (tail a))
              exact h1.trans ((Alg').crit g').prop
            let δ : Set.Iio o' := ⟨(c' j_lo).val + (tail a : Ordinal.{v}), hδ_lt_o'⟩
            have hphi_eq := hphi_val_pos a hr
            dsimp only [baseL] at hphi_eq
            rw [dif_pos hr, if_pos hact_r, dif_pos hr2] at hphi_eq
            have hphi_eq' : (φ a).val = (kappa Alg' g' (lvl a)).val + δ.val := by
              dsimp only [δ, g', j0, j_lo]; rw [hphi_eq, add_assoc]
            have hlt_sub : (kappa Alg' g' (lvl a)).val + δ.val < o' := by
              rw [← hphi_eq']; exact (φ a).prop
            have hphi_sub : φ a = ⟨(kappa Alg' g' (lvl a)).val + δ.val, hlt_sub⟩ :=
              Subtype.ext hphi_eq'
            have hact_δ : ((Alg').act h' δ).val =
                ((Alg').act h' (c' j_lo)).val + (tail a : Ordinal.{v}) := by
              dsimp [δ]
              rw [act_add h' (c' j_lo) ⟨(tail a : Ordinal.{v}), nat_lt_o h' (tail a)⟩ hδ_lt_o',
                  act_nat h']
            have hact_va : ((Alg').act h' (φ a)).val =
                (((Alg').act h' (kappa Alg' g' (lvl a))).val + ((Alg').act h' (c' j_lo)).val) +
                  (tail a : Ordinal.{v}) := by
              rw [hphi_sub, act_add h' (kappa Alg' g' (lvl a)) δ hlt_sub, hact_δ, ← add_assoc]
            rw [hact_va] at hval
            have hlim1 : IsSuccPrelimit (((Alg').act h' (kappa Alg' g' (lvl a))).val +
                ((Alg').act h' (c' j_lo)).val) :=
              isSuccPrelimit_add_of_pos (prelimit_of_isCrit (act_crit_isCrit h' (hc'_isCrit j_lo)))
                (pos_of_isCrit (act_crit_isCrit h' (hc'_isCrit j_lo)))
            have hsplit := prelimit_add_nat_inj hlim1 (hbaseL_lim b hrb) hval
            have hbeq : band a = band b := (tail_inj (hcol_lt a) (hcol_lt b) hsplit.2).1
            have hact_b : IsActive (band b) := hbeq ▸ hact_r
            have hr2b : 2 ≤ band b := hbeq ▸ hr2
            have hL := hsplit.1
            dsimp only [baseL] at hL
            rw [dif_pos hrb, if_pos hact_b, dif_pos hr2b] at hL
            have hL' : ((Alg').act h' (kappa Alg' g' (lvl a))).val + ((Alg').act h' (c' j_lo)).val =
                (kappa Alg' g' (lvl b)).val + (c' j_lo).val := by
              simpa [g', j0, j_lo, ← hbeq] using hL
            exact act_kappa_add_lower_crit_ne g' h' hcrit_le_lo hlo_lt_g' (lvl a) (lvl b) hL'
          · let j0 : Fin m := ⟨band a - 1, by have := hband_le a; omega⟩
            have hphi_eq := hphi_val_pos a hr
            dsimp only [baseL] at hphi_eq
            rw [dif_pos hr, if_neg hact_r] at hphi_eq
            have hphi_sub : φ a = ⟨(c' j0).val + (tail a : Ordinal.{v}), hphi_eq ▸ (φ a).prop⟩ :=
              Subtype.ext hphi_eq
            have hact_va : ((Alg').act h' (φ a)).val =
                ((Alg').act h' (c' j0)).val + (tail a : Ordinal.{v}) := by
              rw [hphi_sub, act_add h' (c' j0) ⟨(tail a : Ordinal.{v}), nat_lt_o h' (tail a)⟩ _,
                  act_nat h']
            rw [hact_va] at hval
            have hlim1 : IsSuccPrelimit ((Alg').act h' (c' j0)).val :=
              prelimit_of_isCrit (act_crit_isCrit h' (hc'_isCrit j0))
            have hsplit := prelimit_add_nat_inj hlim1 (hbaseL_lim b hrb) hval
            have hbeq : band a = band b := (tail_inj (hcol_lt a) (hcol_lt b) hsplit.2).1
            have hact_b : ¬ IsActive (band b) := hbeq ▸ hact_r
            have hL := hsplit.1
            dsimp only [baseL] at hL
            rw [dif_pos hrb, if_neg hact_b] at hL
            have hL' : (Alg').act h' (c' j0) = c' j0 := Subtype.ext (by simpa [j0, ← hbeq] using hL)
            have hlt_j0 : c' j0 < (Alg').crit h' := (RoadRecover.fixed_iff h' (c' j0)).mp hL'
            have hge_j0 : (Alg').crit h' ≤ c' j0 := by
              rw [hcw']; exact hc'_strict.monotone (Fin.le_def.mpr (by dsimp [j0]; omega))
            exact hlt_j0.not_ge hge_j0
  -- (K) Assemble the witness `y i := φ (idx i)` for `z'`.
  refine ⟨fun i => φ (idx i), ?_, ?_⟩
  · intro i j
    rw [hphi_strict.lt_iff_lt, ← hu_strict.lt_iff_lt, hu_idx i, hu_idx j, hlt i j]
  · intro w hw i j
    rw [← hact_iff w hw (idx i) (idx j), hu_idx i, hu_idx j, hmv w hw i j]

/-- Finiteness of the set of distinct critical points of `W` transfers across movers `z, z'`. -/
theorem crit_image_finite_transfer (z : Self ho) (z' : Self ho') {W : Set Code}
    (hcritFin : ((fun w => (Alg).crit (RealizeQiSource.eval Cmp z w)) '' W).Finite) :
    ((fun w => (Alg').crit (RealizeQiSource.eval Cmp' z' w)) '' W).Finite := by
  classical
  let C : Finset (Set.Iio o) := hcritFin.toFinset
  have hrep : ∀ c ∈ C, ∃ w ∈ W, (Alg).crit (RealizeQiSource.eval Cmp z w) = c :=
    fun c hc => hcritFin.mem_toFinset.mp hc
  let R : Finset Code := C.attach.image (fun ⟨c, hc⟩ => Classical.choose (hrep c hc))
  refine (R.image (fun r => (Alg').crit (RealizeQiSource.eval Cmp' z' r))).finite_toSet.subset ?_
  rintro y ⟨w, hw, rfl⟩
  have hmemC : (Alg).crit (RealizeQiSource.eval Cmp z w) ∈ C :=
    hcritFin.mem_toFinset.mpr ⟨w, hw, rfl⟩
  let r := Classical.choose (hrep _ hmemC)
  have hr_mem : r ∈ R :=
    Finset.mem_image.mpr ⟨⟨_, hmemC⟩, Finset.mem_attach _ _, rfl⟩
  have hr_crit : (Alg).crit (RealizeQiSource.eval Cmp z r) =
      (Alg).crit (RealizeQiSource.eval Cmp z w) := (Classical.choose_spec (hrep _ hmemC)).2
  have heq' : (Alg').crit (RealizeQiSource.eval Cmp' z' r) =
      (Alg').crit (RealizeQiSource.eval Cmp' z' w) := crit_eq_transfer z z' r w hr_crit
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r, hr_mem, heq'⟩)

/-- **Unconditional All-`n` Multi-Point RECOVER for Band-Separated Composition-Power Families**:
    for any two limit ranks `o, o'`, any two strong movers `z : Self ho` and `z' : Self ho'`,
    any finite index set `I`, any (possibly infinite) code set `W : Set Code` with finitely
    many distinct critical points, and any band-separated pattern `P : Pattern I` where every
    active critical band is contained in the composition-power semigroup of a single generator,
    `Observes Cmp z W P ↔ Observes Cmp' z' W P`. -/
theorem fin_invariant_band_separated_powers {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') {W : Set Code}
    (hcritFin : ((fun w => (Alg).crit (RealizeQiSource.eval Cmp z w)) '' W).Finite)
    (P : Pattern I)
    (hband : ∀ w ∈ W, ∀ i j : I, (P.lt i j ∨ P.lt j i) → P.move w i j →
      ∀ v ∈ W, (Alg).crit (RealizeQiSource.eval Cmp z w) <
        (Alg).crit (RealizeQiSource.eval Cmp z v) →
        P.move v i i ∧ P.move v j j)
    (hpow : ∀ w ∈ W, (∃ i j : I, (P.lt i j ∨ P.lt j i) ∧ P.move w i j) →
      ∃ g : Code, ∀ v ∈ W,
        (Alg).crit (RealizeQiSource.eval Cmp z v) = (Alg).crit (RealizeQiSource.eval Cmp z w) →
        ∃ d, IsCompPower g v d) :
    Observes Cmp z W P ↔ Observes Cmp' z' W P := by
  have hcritFin' := crit_image_finite_transfer z z' hcritFin
  have hband' : ∀ w ∈ W, ∀ i j : I, (P.lt i j ∨ P.lt j i) → P.move w i j →
      ∀ v ∈ W, (Alg').crit (RealizeQiSource.eval Cmp' z' w) <
        (Alg').crit (RealizeQiSource.eval Cmp' z' v) →
        P.move v i i ∧ P.move v j j :=
    fun w hw i j hlt hm v hv hlt' => hband w hw i j hlt hm v hv (crit_lt_transfer z' z w v hlt')
  have hpow' : ∀ w ∈ W, (∃ i j : I, (P.lt i j ∨ P.lt j i) ∧ P.move w i j) →
      ∃ g : Code, ∀ v ∈ W,
        (Alg').crit (RealizeQiSource.eval Cmp' z' v) = (Alg').crit (RealizeQiSource.eval Cmp' z' w) →
        ∃ d, IsCompPower g v d := by
    intro w hw hex
    obtain ⟨g, hg⟩ := hpow w hw hex
    exact ⟨g, fun v hv heq' => hg v hv (crit_eq_transfer z' z v w heq')⟩
  exact ⟨fin_transfer_band_separated_powers z z' hcritFin P hband hpow,
         fin_transfer_band_separated_powers z' z hcritFin' P hband' hpow'⟩

/-- **Corollary (Infinite Union of Band-Separated Composition Semigroups)**:
    given any finite family of generators `G : Finset Code` whose critical points are pairwise
    distinct, let `W` be any subset of the infinite union `⋃ g ∈ G, {u | ∃ d, IsCompPower g u d}`.
    Then every band-separated pattern `P : Pattern I` is unconditionally invariant across `z, z'`. -/
theorem fin_invariant_band_separated_comp_union {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (G : Finset Code)
    (hG_dist : ∀ g₁ ∈ G, ∀ g₂ ∈ G,
      (Alg).crit (RealizeQiSource.eval Cmp z g₁) = (Alg).crit (RealizeQiSource.eval Cmp z g₂) →
      g₁ = g₂)
    {W : Set Code}
    (hW_sub : ∀ w ∈ W, ∃ g ∈ G, ∃ d, IsCompPower g w d)
    (P : Pattern I)
    (hband : ∀ w ∈ W, ∀ i j : I, (P.lt i j ∨ P.lt j i) → P.move w i j →
      ∀ v ∈ W, (Alg).crit (RealizeQiSource.eval Cmp z w) <
        (Alg).crit (RealizeQiSource.eval Cmp z v) →
        P.move v i i ∧ P.move v j j) :
    Observes Cmp z W P ↔ Observes Cmp' z' W P := by
  have hcritFin : ((fun w => (Alg).crit (RealizeQiSource.eval Cmp z w)) '' W).Finite := by
    refine (G.image (fun g => (Alg).crit (RealizeQiSource.eval Cmp z g))).finite_toSet.subset ?_
    rintro y ⟨w, hw, rfl⟩
    obtain ⟨g, hgG, d, hd⟩ := hW_sub w hw
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨g, hgG, (isCompPower_crit z hd).symm⟩)
  refine fin_invariant_band_separated_powers z z' hcritFin P hband ?_
  intro w hw _
  obtain ⟨g, hgG, d, hd⟩ := hW_sub w hw
  refine ⟨g, fun v hv hcv => ?_⟩
  obtain ⟨g', hg'G, d', hd'⟩ := hW_sub v hv
  have hgg' : g' = g := hG_dist g' hg'G g hgG
    ((isCompPower_crit z hd').symm.trans (hcv.trans (isCompPower_crit z hd)))
  exact ⟨d', hgg' ▸ hd'⟩

/-- **Corollary (Single-Generator Composition Powers)**: recovers unconditional invariance for
    any finite or infinite subset `W` of the composition-power semigroup of a single code `w₀`. -/
theorem fin_invariant_comp_powers_cor {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') (w₀ : Code) (W : Set Code)
    (hW : ∀ u ∈ W, ∃ d, IsCompPower w₀ u d) (P : Pattern I) :
    Observes Cmp z W P ↔ Observes Cmp' z' W P := by
  refine fin_invariant_band_separated_comp_union z z' {w₀} ?_ ?_ P ?_
  · intro g₁ hg₁ g₂ hg₂ _; simp only [Finset.mem_singleton] at hg₁ hg₂; rw [hg₁, hg₂]
  · intro u hu; obtain ⟨d, hd⟩ := hW u hu; exact ⟨w₀, Finset.mem_singleton_self w₀, d, hd⟩
  · intro w hw i j _ _ v hv hlt
    obtain ⟨d₁, hd₁⟩ := hW w hw
    obtain ⟨d₂, hd₂⟩ := hW v hv
    rw [isCompPower_crit z hd₁, isCompPower_crit z hd₂] at hlt
    exact absurd hlt (lt_irrefl _)

/-- **Corollary (Unique Active Code per Band)**: recovers `GeminiRecoverBandSeparated` as the
    `d = 1` special case. -/
theorem fin_invariant_band_separated_cor {I : Type w} [Finite I]
    (z : Self ho) (z' : Self ho') {W : Set Code} (hW : W.Finite) (P : Pattern I)
    (hband : ∀ w ∈ W, ∀ i j : I, (P.lt i j ∨ P.lt j i) → P.move w i j →
      ∀ v ∈ W, (Alg).crit (RealizeQiSource.eval Cmp z w) <
        (Alg).crit (RealizeQiSource.eval Cmp z v) →
        P.move v i i ∧ P.move v j j)
    (huniq : ∀ w ∈ W, (∃ i j : I, (P.lt i j ∨ P.lt j i) ∧ P.move w i j) →
      ∀ v ∈ W, (Alg).crit (RealizeQiSource.eval Cmp z v) =
        (Alg).crit (RealizeQiSource.eval Cmp z w) → v = w) :
    Observes Cmp z W P ↔ Observes Cmp' z' W P :=
  fin_invariant_band_separated_powers z z' (hW.image _) P hband
    (fun w hw hex => ⟨w, fun v hv heq => ⟨1, huniq w hw hex v hv heq ▸ IsCompPower.base⟩⟩)

end BandSeparatedPowers

/-! ## Section 6. Axiom Audit -/

#print axioms isCompPower_eval_act
#print axioms isCompPower_crit
#print axioms interior_act_iterate_iff
#print axioms top_act_iterate_iff
#print axioms crit_image_finite_transfer
#print axioms fin_transfer_band_separated_powers
#print axioms fin_invariant_band_separated_powers
#print axioms fin_invariant_band_separated_comp_union
#print axioms fin_invariant_comp_powers_cor
#print axioms fin_invariant_band_separated_cor

end LogicUnity.CrossRepo.GeminiRecoverBandSeparatedPowers
