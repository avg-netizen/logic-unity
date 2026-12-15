import LogicUnity.CrossRepo.Gain2CapCompare

/-! **Upper types: closure of fixed points under dominated stems and their iterations**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-CAP-draft.md`).

The lower theory of A-R1018/A-R1046 uses `Ty h α` ("the iterates of `h` reach a point of type
`α`"). Its dual is the *upper type* `UTy h α`: the iterates of `h` from `s` stay below the next
point of type `α`, i.e. every point of type `α` is closed under `h` (`UTy_of_closed`,
`UTy_closed`). General laws:

* `cal_lt`: a calibrated operator maps points below any fixed point of its calibrator below it.
* `Dom Y T` (`Y h ≤ T h'` for `h ≤ h'`); **`it_dom`**: domination passes to transfinite
  iteration; **`it_closed`**: for a good pair `(S, T)` calibrating `g` by `f`, every fixed point
  `z` of `Lv S f a` is closed under `it Y a h` (`h ≤ g`), for any stem `Y` dominated by `T`.
  **`it_closed_depth`**: for `Y` dominated by the depth action `E k`, every fixed point of
  `D (k+1) f` is closed under `it Y i h` for every `i < z` (also point-dependent counts).
* **`supE_lt_closed`**: a point closed over `f` is closed under the depth diagonal
  `supE l g`, `l < z`.
* **`UTy_step`**: if a head transformer is dominated by the depth diagonal (`HeadDom`, the
  remaining inner-scale lemma), it raises upper types by one: `UTy h α → UTy (Y h) (α+1)`.
* **`UTy_cap`**: a point `w` closed over `Λ 1` is closed under every expansive operator of
  upper type `α ≤ w`. With `Gain2CapCompare.closed_Tk`, the type indices produced by `k`
  layers over the Γ-operator stay below `w`.
* **`UTy_sup`** (limit law): a supremum of operators of upper types `≤ β` has upper type
  `β+1`; `nxt_TF_limit` shows the `+1` is forced (the next point of a limit type is the
  supremum of the next points of the earlier types).
* **`it_UTy`** (iteration law): if `Y` raises upper types by at most one (`ULift Y`), then
  `it Y i h` has upper type `α + ω*i + 1`; **`it_point_cap`**: hence a point closed over
  `Λ 1` is closed under every point-dependent iteration `t ↦ it Y (c t) h t` with `c t < w`
  (the copy-head count `ω^(v+ω^t)` included). -/
namespace LogicUnity.CrossRepo.Gain2CapIter

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer iter_zero iter_succ iter_limit)
open LogicUnity.Lanes.OpusA4 (Lv wrkG stgG_le_wrk calibrationG JointG Sx_fixed_iff)
open LogicUnity.CrossRepo.Gain2ClosedTypes (ClosedOver nxt nextRange_nxt hier_one_eq)
open LogicUnity.CrossRepo.TransfiniteClosedTypes (TF TF_cal TF_normal range_TF_succ range_TF_anti
  f0)
open LogicUnity.CrossRepo.DepthLimits (supE E_mono)
open LogicUnity.CrossRepo.LevelReachOps (Λ)

private abbrev O := Ordinal.{0}

/-! ### Closure from a calibration -/

theorem two_le_hier (g : Op) (t : O) : g (g t) ≤ Hier g 1 t := by
  rw [hier_one_eq]
  exact Ordinal.le_iSup (fun n : ℕ => g^[n] t) 2

theorem one_le_hier (g : Op) (t : O) : g t ≤ Hier g 1 t := by
  rw [hier_one_eq]
  exact Ordinal.le_iSup (fun n : ℕ => g^[n] t) 1

/-- A calibrated operator maps points below a fixed point of its calibrator below it. -/
theorem cal_lt {f g : O → O} (c : Calibrates f g) {z t : O} (hz : f z = z) (ht : t < z) :
    g t < z :=
  (c.expansive (g t)).trans_le ((two_le_hier g t).trans ((c.nextFixed t).2 ⟨ht, hz⟩))

/-! ### Domination passes to transfinite iteration -/

/-- `Y` is dominated by `T`. -/
def Dom (Y T : Transformer) : Prop :=
  ∀ h h' : Op, Exp h' → (∀ x, h x ≤ h' x) → ∀ x, Y h x ≤ T h' x

/-- **Domination passes to transfinite iteration.** -/
theorem it_dom {Y T : Transformer} (hT : Raises T) (d : Dom Y T) {h g : Op} (hg : Exp g)
    (le : ∀ x, h x ≤ g x) : ∀ a x, it Y a h x ≤ it T a g x := by
  intro a
  induction a using Ordinal.limitRecOn with
  | zero => intro x; rw [iter_zero, iter_zero]; exact le x
  | add_one a ih => intro x; rw [iter_succ, iter_succ]; exact d _ _ (it_exp hT hg a) ih x
  | limit l hl ih =>
    intro x; rw [iter_limit _ _ hl, iter_limit _ _ hl]
    exact Ordinal.iSup_le fun j =>
      (ih j.1 j.2 x).trans (Ordinal.le_iSup (fun j : Set.Iio l => it T j.1 g x) j)

section
variable {S T : Op → Op} (G : LogicUnity.Lanes.OpusA4.Good S T) {f g : O → O} (c : Calibrates f g)
  {Y : Transformer} (d : Dom Y T) {h : Op} (le : ∀ x, h x ≤ g x)
include G c d le

/-- **Closure under the transfinite iteration of a dominated stem.** -/
theorem it_closed {a z t : O} (hz : Lv S f a z = z) (ht : t < z) : it Y a h t < z :=
  (it_dom G.raises d c.expansive le a t).trans_lt
    ((stgG_le_wrk G c.expansive a t).trans_lt (cal_lt (calibrationG G c a).1 hz ht))

/-- At a joint fixed point every iteration of length below the point is closed. -/
theorem it_closed_joint {z : O} (hz : JointG S f z) {i t : O} (hi : i < z) (ht : t < z) :
    it Y i h t < z :=
  it_closed G c d le (hz.2 i hi) ht

end

/-- **Stems dominated by the depth-`k` action**: every fixed point of `D (k+1) f` is closed
under their iterations of every length below it (in particular under point-dependent counts
`i t < z`). -/
theorem it_closed_depth (k : O) {f g : O → O} (c : Calibrates f g) {Y : Transformer}
    (d : Dom Y (DepthHierarchy.E k)) {h : Op} (le : ∀ x, h x ≤ g x) {z : O}
    (hz : DepthHierarchy.D (k+1) f z = z) {i t : O} (hi : i < z) (ht : t < z) : it Y i h t < z := by
  have G := DepthHierarchy.good_depth k
  rw [DepthHierarchy.D_succ] at hz
  exact it_closed_joint G c d le ((Sx_fixed_iff G c z).1 hz) hi ht

/-! ### The depth diagonal -/

/-- A point closed over `f` is closed under every depth action over a calibrated `g`. -/
theorem E_lt_closed {f g : O → O} (c : Calibrates f g) {z : O} (hz : ClosedOver f z) {j t : O}
    (hj : j < z) (ht : t < z) : DepthHierarchy.E j g t < z :=
  cal_lt ((DepthHierarchy.good_depth j).cal c) (hz.2 j hj) ht

/-- **A point closed over `f` is closed under the depth diagonal `supE l g`, `l < z`.** -/
theorem supE_lt_closed {f g : O → O} (c : Calibrates f g) {z : O} (hz : ClosedOver f z) {l t : O}
    (hl : l < z) (ht : t < z) : supE l g t < z :=
  (Ordinal.iSup_le fun j : Set.Iio l => E_mono c t l j.2.le).trans_lt (E_lt_closed c hz hl ht)

/-! ### Upper types -/

/-- **Upper type**: the iterates of `h` from `s` stay below the next point of type `α`. -/
def UTy (h : Op) (α : O) : Prop := ∀ s, Hier h 1 s ≤ nxt (TF α) s

theorem nxt_spec (α s : O) : s < nxt (TF α) s ∧ nxt (TF α) s ∈ Set.range (TF α) :=
  (nextRange_nxt (TF_normal α) s).1

/-- Closure at every point of type `α` gives upper type `α`. -/
theorem UTy_of_closed {h : Op} {α : O} (cl : ∀ z ∈ Set.range (TF α), ∀ t < z, h t < z) :
    UTy h α := by
  intro s
  have N := nxt_spec α s
  have it : ∀ n : ℕ, h^[n] s < nxt (TF α) s := by
    intro n
    induction n with
    | zero => exact N.1
    | succ n ih => rw [Function.iterate_succ_apply']; exact cl _ N.2 _ ih
  rw [hier_one_eq]
  exact Ordinal.iSup_le fun n => (it n).le

/-- An expansive operator of upper type `α` is closed at every point of type `α`. -/
theorem UTy_closed {h : Op} {α : O} (hh : Exp h) (hT : UTy h α) {z t : O}
    (hz : z ∈ Set.range (TF α)) (ht : t < z) : h t < z :=
  (hh (h t)).trans_le ((two_le_hier h t).trans
    ((hT t).trans ((nextRange_nxt (TF_normal α) t).2 ⟨ht, hz⟩)))

theorem UTy_anti {h : Op} {β α : O} (hT : UTy h β) (hβ : β ≤ α) : UTy h α :=
  fun s => (hT s).trans (TransfiniteClosedTypesGain.nxt_anti hβ s)

/-- An operator of upper type `α` is below the calibrated operator of type `α`. -/
theorem UTy_le {h : Op} {α : O} (hT : UTy h α) (x : O) : h x ≤ Delta (nxt (TF α)) x := by
  have e : Exp (nxt (TF α)) := fun s => (nxt_spec α s).1
  have hm := Hier_idx_mono e x (zero_le : (0 : O) ≤ ω^x)
  rw [Hier_zero] at hm
  exact (one_le_hier h x).trans ((hT x).trans hm)

/-! ### The type step, from domination by the depth diagonal -/

/-- **Inner-scale domination** (the open lemma B1 of the draft): the head transformer `Y` is
below the depth diagonal of the actions over any calibrated operator dominating its input. -/
def HeadDom (Y : Transformer) : Prop :=
  ∀ f g : O → O, Calibrates f g → ∀ h : Op, (∀ x, h x ≤ g x) → ∀ x, Y h x ≤ supE (ω^(x+1)) g x

/-- **The upper type step.** A head transformer dominated by the depth diagonal raises upper
types by at most one. -/
theorem UTy_step {Y : Transformer} (hY : HeadDom Y) {h : Op} {α : O} (hT : UTy h α) :
    UTy (Y h) (α+1) := by
  apply UTy_of_closed
  intro z hz t ht
  have cz : ClosedOver (TF α) z := (range_TF_succ α z).1 hz
  have ez : (ω : O)^z = z := cz.1
  have zlim := Gain2CapCompare.eps_limit ez (Proofs.N61.epsilon_pos ez)
  have l : (ω : O)^(t+1) < z := by
    have := (opow_lt_opow_iff_right one_lt_omega0).2 (zlim.add_one_lt ht); rwa [ez] at this
  exact (hY _ _ (TF_cal α) h (UTy_le hT) t).trans_lt (supE_lt_closed (TF_cal α) cz l ht)

/-! ### The cap at points closed over `Λ 1` -/

/-- A point closed over `Λ 1` is a point of its own type, hence of every type `α ≤ w`. -/
theorem mem_TF_of_closed {w : O} (hw : ClosedOver (LevelReachOps.Λ 1) w) {α : O} (hα : α ≤ w) :
    w ∈ Set.range (TF α) := by
  have wω := Gain2CapCompare.omega_le_of_closed hw
  have d0 : DepthHierarchy.D 0 f0 w = w :=
    Gain2CalibPosition.D_fix_closed hw (omega0_pos.trans_le wω)
  rw [DepthHierarchy.D_zero] at d0
  have fw : f0 w = w := Gain2Level2Upper.down_diag Gain2Level2Upper.np_f0 d0
  have m : w ∈ Set.range (TF w) := ⟨0, fw⟩
  exact range_TF_anti hα m

/-- **The cap, given upper types.** A point closed over `Λ 1` is closed under every expansive
operator of upper type at most `w`. -/
theorem UTy_cap {w : O} (hw : ClosedOver (LevelReachOps.Λ 1) w) {h : Op} (hh : Exp h) {α : O}
    (hT : UTy h α) (hα : α ≤ w) {t : O} (ht : t < w) : h t < w :=
  UTy_closed hh hT (mem_TF_of_closed hw hα) ht


/-! ### Limits cost one type; the iteration law for upper types -/

theorem nxt_le_TF_succ (α t : O) : nxt (TF α) t ≤ TF α (t+1) :=
  (nextRange_nxt (TF_normal α) t).2
    ⟨(lt_add_one t).trans_le (TF_normal α).strictMono.le_apply, ⟨t+1, rfl⟩⟩

/-- Pointwise below the next point of type `α` gives upper type `α+1`. -/
theorem UTy_of_le_nxt {H : Op} {α : O} (le : ∀ t, H t ≤ nxt (TF α) t) : UTy H (α+1) := by
  apply UTy_of_closed
  intro z hz t ht
  have cz : ClosedOver (TF α) z := (range_TF_succ α z).1 hz
  have zpos : 0 < z := Proofs.N61.epsilon_pos cz.1
  have zlim := Gain2CapCompare.eps_limit cz.1 zpos
  have fz : TF α z = z := (DepthHierarchy.good_depth 0).down (TF_cal α) z (cz.2 0 zpos)
  calc H t ≤ nxt (TF α) t := le t
    _ ≤ TF α (t+1) := nxt_le_TF_succ α t
    _ < TF α z := (TF_normal α).strictMono (zlim.add_one_lt ht)
    _ = z := fz

/-- **The limit law for upper types**: a supremum of operators of upper types `≤ β` has upper
type `β+1`. (The `+1` cannot be dropped in general: `nxt_TF_limit`.) -/
theorem UTy_sup {ι : Type _} [Small.{0} ι] (H : ι → Op) (α : ι → O) (hT : ∀ j, UTy (H j) (α j))
    {β : O} (hβ : ∀ j, α j ≤ β) : UTy (fun t => ⨆ j, H j t) (β+1) :=
  UTy_of_le_nxt fun t => Ordinal.iSup_le fun j =>
    (one_le_hier (H j) t).trans ((hT j t).trans (TransfiniteClosedTypesGain.nxt_anti (hβ j) t))

/-- At a limit type the next point is the supremum of the next points of the earlier types. -/
theorem nxt_TF_limit {l : O} (hl : IsSuccLimit l) (t : O) :
    nxt (TF l) t = ⨆ β : Set.Iio l, nxt (TF β.1) t := by
  have l0 : (0 : O) < l := pos_iff_ne_zero.2 hl.ne_bot
  haveI : Nonempty (Set.Iio l) := ⟨⟨0, l0⟩⟩
  set m := ⨆ β : Set.Iio l, nxt (TF β.1) t with hm
  apply le_antisymm
  · -- `m` is a point of type `l` above `t`
    have tm : t < m := (nxt_spec 0 t).1.trans_le (Ordinal.le_iSup (fun β : Set.Iio l => nxt (TF β.1) t) ⟨0, l0⟩)
    have memβ : ∀ β < l, m ∈ Set.range (TF β) := by
      intro β hβ
      have mx : ∀ γ : Set.Iio l, max β γ.1 < l := fun γ => max_lt hβ γ.2
      choose b hb using fun γ : Set.Iio l =>
        range_TF_anti (le_max_left β γ.1) (nxt_spec (max β γ.1) t).2
      have e : m = ⨆ γ : Set.Iio l, TF β (b γ) := by
        apply le_antisymm
        · refine Ordinal.iSup_le fun γ => ?_
          calc nxt (TF γ.1) t ≤ nxt (TF (max β γ.1)) t :=
                TransfiniteClosedTypesGain.nxt_anti (le_max_right _ _) t
            _ = TF β (b γ) := (hb γ).symm
            _ ≤ ⨆ γ : Set.Iio l, TF β (b γ) := Ordinal.le_iSup (fun γ : Set.Iio l => TF β (b γ)) γ
        · refine Ordinal.iSup_le fun γ => ?_
          rw [hb γ]
          exact Ordinal.le_iSup (fun β : Set.Iio l => nxt (TF β.1) t) ⟨max β γ.1, mx γ⟩
      exact ⟨⨆ γ, b γ, ((TF_normal β).map_iSup Ordinal.bddAbove_of_small).trans e.symm⟩
    have mem : m ∈ Set.range (TF l) := by
      rw [TransfiniteClosedTypes.range_TF hl.ne_bot]
      intro β hβ
      exact (range_TF_succ β m).1 (memβ (β+1) (hl.add_one_lt hβ))
    exact (nextRange_nxt (TF_normal l) t).2 ⟨tm, mem⟩
  · exact Ordinal.iSup_le fun β => TransfiniteClosedTypesGain.nxt_anti β.2.le t

/-- A transformer raising upper types by at most one. -/
def ULift (Y : Transformer) : Prop := ∀ h α, Exp h → UTy h α → UTy (Y h) (α+1)

/-- **The iteration law for upper types**: `i` iterations of an upper lifter raise the upper
type by at most `ω*i + 1` (one type per step, one more per limit). -/
theorem it_UTy {Y : Transformer} (hY : ULift Y) (hr : Raises Y) {h : Op} {α : O} (hh : Exp h)
    (hT : UTy h α) : ∀ i, UTy (it Y i h) (α + ω*i + 1) := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => rw [iter_zero, mul_zero, add_zero]; exact UTy_anti hT le_self_add
  | add_one i ih =>
    rw [iter_succ]
    refine UTy_anti (hY _ _ (it_exp hr hh i) ih) ?_
    rw [mul_add_one, ← add_assoc]
    exact add_le_add_left (add_le_add_right one_lt_omega0.le (α + ω*i)) 1
  | limit l hl ih =>
    have hωl : IsSuccLimit (ω*l) :=
      isSuccLimit_mul_left isSuccLimit_omega0 (pos_iff_ne_zero.2 hl.ne_bot)
    have e : it Y l h = fun t => ⨆ j : Set.Iio l, it Y j.1 h t :=
      funext fun t => iter_limit Y h hl t
    rw [e]
    refine UTy_sup (fun j : Set.Iio l => it Y j.1 h) (fun j : Set.Iio l => α + ω*j.1 + 1)
      (fun j : Set.Iio l => ih j.1 j.2) (β := α + ω*l) fun j => ?_
    rw [add_assoc]
    exact add_le_add_right (hωl.add_one_lt ((isNormal_mul_right omega0_pos).strictMono j.2)).le α

/-- **Closure of `Λ 1`-closed points under point-dependent iterations of an upper lifter**
(e.g. the copy-head count `ω^(v+ω^t)` at the point `t`). -/
theorem it_point_cap {w : O} (hw : ClosedOver (LevelReachOps.Λ 1) w) {Y : Transformer}
    (hY : ULift Y) (hr : Raises Y) {h : Op} {α : O} (hh : Exp h) (hT : UTy h α) (hα : α < w)
    {c : O → O} {t : O} (hc : c t < w) (ht : t < w) : it Y (c t) h t < w := by
  have ew := hw.1
  have wpos := Proofs.N61.epsilon_pos ew
  have wlim := Gain2CapCompare.eps_limit ew wpos
  have m : ω*(c t) < w := by
    have := (isNormal_mul_right omega0_pos).strictMono hc
    rwa [Gain2CalibUp.omega_mul_eps ew wpos] at this
  have P := isPrincipal_add_omega0_opow w
  rw [ew] at P
  have b : α + ω*(c t) + 1 ≤ w := (wlim.add_one_lt (P hα m)).le
  exact UTy_cap hw (it_exp hr hh _) (it_UTy hY hr hh hT (c t)) b ht

end LogicUnity.CrossRepo.Gain2CapIter

#print axioms LogicUnity.CrossRepo.Gain2CapIter.it_dom
#print axioms LogicUnity.CrossRepo.Gain2CapIter.it_closed
#print axioms LogicUnity.CrossRepo.Gain2CapIter.it_closed_depth
#print axioms LogicUnity.CrossRepo.Gain2CapIter.supE_lt_closed
#print axioms LogicUnity.CrossRepo.Gain2CapIter.UTy_step
#print axioms LogicUnity.CrossRepo.Gain2CapIter.UTy_cap
#print axioms LogicUnity.CrossRepo.Gain2CapIter.UTy_sup
#print axioms LogicUnity.CrossRepo.Gain2CapIter.nxt_TF_limit
#print axioms LogicUnity.CrossRepo.Gain2CapIter.it_UTy
#print axioms LogicUnity.CrossRepo.Gain2CapIter.it_point_cap
