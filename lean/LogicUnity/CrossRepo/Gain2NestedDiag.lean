import LogicUnity.CrossRepo.Gain2NestedLevels

/-! **A point-dependent depth diagonalizes the level index; gain 2 is above Γ over `f0`**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-NESTED-draft.md`).

In the head chain `X (n+1) h x = deepStem (δ x) (X n) 0 h x` the depth `δ x` is at least the
point `x` (`δ_ge`). By `Gain2NestedLevels.deep_lifts`, depth `β` over a lifter along `L0`
lifts along `Lw L0 (ω^β)`; a depth that grows with the point therefore closes the iterate
suprema under every level `β` below them.

* `Dg L0 = deriv (o ↦ veblenWith (f0 ∘ L0) o 0)`: the Γ-points over `f0 ∘ L0`.
* **`lifts_diag`**: if `H h x` dominates one head over `deepStem β U 0 h` at every point
  `x > β`, and `U` lifts along `L0`, then `H` lifts along `Dg L0`.
* `Gm 0 = id`, `Gm (n+1) = Dg (Gm n)`; **`X_lifts`**: the `n`-th head chain lifts along `Gm n`.
* **`Gm_le_ev`**: `Gm n 0 ≤ ev (d (n+1))`, the `Step0`-descendant `d (n+1)` of `block`
  (A-R1011); **`Gm_lt_gain`**, `sup_Gm_le_gain`.
* `GammaF0 = Gm 1 0` is the least `w` with `veblenWith f0 w 0 = w` (`GammaF0_fixed`,
  `GammaF0_least`); **`sup_Lv_lt_GammaF0`**: `sup_n Lv n 0 < GammaF0`, so
  **`gain_two_gt_sup_Lv`**: `sup_n Lv n 0 < GammaF0 ≤ gain 2`. -/
namespace LogicUnity.CrossRepo.Gain2NestedDiag

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer iter_zero iter_one iter_succ iter_add)
open LogicUnity.CrossRepo.DeepStem LogicUnity.CrossRepo.DeepRequestsBound
open LogicUnity.CrossRepo.DeepRequestsValue
open LogicUnity.CrossRepo DepthHierarchy DepthLimits DeepCalibration Gain2Calibration
open LogicUnity.CrossRepo.Gain2ClosedTypes LogicUnity.CrossRepo.TransfiniteClosedTypes
open LogicUnity.CrossRepo.TransfiniteClosedTypesGain LogicUnity.CrossRepo.Gain2NestedLevels
open LogicUnity.CrossRepo.Gain2ExactClosed1 (X X_succ X_raises X_ge X_exp δ δ_ge y y_strict
  y_le_gain omega_opow_limit d d_val desc_m)

private abbrev O := Ordinal.{0}

theorem one_lt_f0 (x : O) : 1<f0 x := by
  have e := TF_eps x 0
  change (ω:O)^(f0 x) = f0 x at e
  have h1 : (1:O) ≤ f0 x := Order.one_le_iff_pos.2 (f0_pos x)
  have : (ω:O) ≤ f0 x := by
    calc (ω:O) = ω^(1:O) := (opow_one _).symm
      _ ≤ ω^(f0 x) := opow_le_opow_right omega0_pos h1
      _ = f0 x := e
  exact one_lt_omega0.trans_le this

/-- The Γ-points over the base `f0 ∘ L0`. -/
noncomputable def Dg (L0 : O → O) : O → O := deriv (fun o => veblenWith (f0 ∘ L0) o 0)

theorem Dg_normal (L0 : O → O) : Order.IsNormal (Dg L0) := isNormal_deriv _

section Diag
variable {L0 : O → O} (hL0 : Order.IsNormal L0)
include hL0

theorem gN : Order.IsNormal (fun o => veblenWith (f0 ∘ L0) o 0) :=
  isNormal_veblenWith_zero (baseN hL0) base_pos

theorem Dg_fixed (γ : O) : veblenWith (f0 ∘ L0) (Dg L0 γ) 0 = Dg L0 γ :=
  deriv_fp (gN hL0) γ

variable {U : Transformer} (gU : Good U) (lU : Lifts U L0) {H : Transformer} (gH : Good H)
  (hH : ∀ h, Exp h → ∀ β x, β<x → X 0 (deepStem β U 0 h) x ≤ H h x)
include gU lU gH hH

omit gH hH in
theorem lifts_W (β : O) : Lifts (deepStem β U 0) (Lw L0 (ω^β)) := by
  have l0 : Lifts U (Lw L0 0) := by rw [Lw_zero]; exact lU
  have := deep_lifts hL0 β gU l0
  rwa [zero_add] at this

/-- The iterate suprema of `H h` are closed over every level below them. -/
theorem diag_closed {h : Op} (hh : Exp h) (hT : Ty h 0) (s : O) :
    ∀ β<Hier (H h) 1 s, ClosedOver (TF (Lw L0 (ω^β) 0)) (Hier (H h) 1 s) := by
  intro β hβ
  refine closedOver_tail (TF_cal _) (gH.exp hh) (x0:=β) (fun x hx => ?_) hβ
  exact (step_of_Ty ((good_deep gU β).exp hh) ((lifts_W hL0 gU lU β).1 h hh hT) le_rfl
    (zero_le.trans_lt hx)).trans (hH h hh β x hx)

/-- **The diagonal point**: a Γ-point over `f0 ∘ L0` above `s`, of its own type. -/
theorem diag_point {h : Op} (hh : Exp h) (hT : Ty h 0) (s : O) :
    s<Hier (H h) 1 s ∧ veblenWith (f0 ∘ L0) (Hier (H h) 1 s) 0 = Hier (H h) 1 s ∧
      Hier (H h) 1 s ∈ Set.range (TF (Hier (H h) 1 s)) := by
  set w := Hier (H h) 1 s with hw
  have hf := baseN hL0
  have C := diag_closed hL0 gU lU gH hH hh hT s
  have sw : s<w := lt_hier (gH.exp hh) s
  have wpos : 0<w := zero_le.trans_lt sw
  have ew : (ω:O)^w = w := (C 0 wpos).1
  have wlim : IsSuccLimit w := by have := omega_opow_limit wpos; rwa [ew] at this
  have Lval : ∀ β : O, Lw L0 (ω^β) 0 = veblenWith (f0 ∘ L0) (ω^β) 0 := fun β => by
    rw [Lw_ne (opow_pos β omega0_pos).ne']
  have lt1 : ∀ β<w, veblenWith (f0 ∘ L0) β 0<w := fun β hβ => by
    have := f0_lt_of_closed (C β hβ)
    rw [Lval] at this
    exact ((veblenWith_left_monotone hf 0 (right_le_opow β one_lt_omega0)).trans (le_f0 _)).trans_lt
      this
  have fix : veblenWith (f0 ∘ L0) w 0 = w :=
    le_antisymm (((gN hL0).le_iff_forall_le wlim).2 fun β hβ => (lt1 β hβ).le)
      (left_le_veblenWith hf base_pos w 0)
  refine ⟨sw,fix,(range_TF wlim.ne_bot w).2 fun ξ hξ => ?_⟩
  have ξle : ξ ≤ Lw L0 (ω^ξ) 0 := by
    rw [Lval]
    exact (right_le_opow ξ one_lt_omega0).trans (left_le_veblenWith hf base_pos _ 0)
  have m := range_TF_anti (add_le_add_left ξle 1) ((range_TF_succ _ w).2 (C ξ hξ))
  exact (range_TF_succ ξ w).1 m

/-- **The diagonal lift.** -/
theorem lifts_diag : Lifts H (Dg L0) := by
  have hf := baseN hL0
  refine ⟨fun h hh hT s => ?_,fun h γ hh hT s => ?_⟩
  · obtain ⟨sw,fw,mw⟩ := diag_point hL0 gU lU gH hH hh hT s
    have hle : Dg L0 0 ≤ Hier (H h) 1 s := by
      obtain ⟨μ,hμ⟩ := (mem_range_deriv (gN hL0)).2 fw
      rw [← hμ]; exact (Dg_normal L0).monotone zero_le
    exact csInf_le' ⟨sw,range_TF_anti hle mw⟩
  · set τ := Dg L0 γ
    have hT0 : Ty h 0 := Ty_anti hT zero_le
    obtain ⟨sw,fw,mw⟩ := diag_point hL0 gU lU gH hH hh hT0 s
    set w := Hier (H h) 1 s
    -- `τ` is a point of level 1
    have τfix : veblenWith (f0 ∘ L0) τ 0 = τ := Dg_fixed hL0 γ
    have τbig : 1<τ := by
      calc (1:O)<f0 (L0 0) := one_lt_f0 _
        _ = veblenWith (f0 ∘ L0) 0 0 := by rw [veblenWith_zero]; rfl
        _ ≤ veblenWith (f0 ∘ L0) τ 0 := veblenWith_left_monotone hf 0 zero_le
        _ = τ := τfix
    have τ1 : Lw L0 1 τ = τ := by
      rw [Lw_ne one_ne_zero]
      conv_lhs => rw [← τfix]
      rw [veblenWith_veblenWith_of_lt hf τbig,τfix]
    have W0 := lifts_W hL0 gU lU 0
    rw [opow_zero] at W0
    have T1 : Ty (deepStem 0 U 0 h) (Lw L0 1 (τ+1)) := W0.2 h τ hh (by rw [τ1]; exact hT)
    have wpos : 0<w := zero_le.trans_lt sw
    have C1 : ClosedOver (TF (Lw L0 1 (τ+1))) w :=
      closedOver_tail (TF_cal _) (gH.exp hh) (x0:=0) (fun x hx =>
        (step_of_Ty ((good_deep gU 0).exp hh) T1 le_rfl hx).trans (hH h hh 0 x hx)) wpos
    have τw : τ<w :=
      (lt_add_one τ).trans_le (((Lw_normal hL0 1).strictMono.le_apply).trans
        ((le_f0 _).trans (f0_lt_of_closed C1).le))
    have hle : Dg L0 (γ+1) ≤ w := by
      obtain ⟨μ,hμ⟩ := (mem_range_deriv (gN hL0)).2 fw
      rw [← hμ] at τw ⊢
      exact (Dg_normal L0).monotone
        (Order.add_one_le_of_lt ((Dg_normal L0).strictMono.lt_iff_lt.1 τw))
    exact csInf_le' ⟨sw,range_TF_anti hle mw⟩

end Diag

/-! ### The head chains -/

/-- `Gm 0 = id`; `Gm (n+1)` enumerates the Γ-points over `f0 ∘ Gm n`. -/
noncomputable def Gm : ℕ → O → O
  | 0 => id
  | n+1 => Dg (Gm n)

theorem Gm_normal : ∀ n, Order.IsNormal (Gm n)
  | 0 => Order.IsNormal.id
  | _+1 => Dg_normal _

theorem good_X (n : ℕ) : Good (X n) := ⟨X_raises n,fun _ hh x => (X_ge n hh x).2⟩

/-- **The `n`-th head chain lifts types along `Gm n`.** -/
theorem X_lifts : ∀ n : ℕ, Lifts (X n) (Gm n)
  | 0 => lifts_X0
  | n+1 => lifts_diag (Gm_normal n) (good_X n) (X_lifts n) (good_X (n+1))
      fun h hh β x hβ => by
        rw [X_succ]
        exact head_le_deep (good_X n) (hβ.trans_le (δ_ge x)) hh x

theorem Gm_le_y (n : ℕ) : f0 (Gm n 0) ≤ y (n+1) := by
  have T := (X_lifts n).1 kfop kfop_good.1 Ty_kfop
  have hx := X_exp n
  have b : Hier (X n kfop) 1 0 = Delta (X n kfop) 0 := by
    change _ = Hier (X n kfop) ((ω:O)^(0:O)) 0; rw [opow_zero]
  have a : X n (X n kfop) 0 ≤ y (n+1) := by
    change X n (X n kfop) 0 ≤ X (n+1) kfop 0
    rw [X_succ]
    exact twice_le (δ 0) (X_raises n) 0 kfop_good.1 0
  calc f0 (Gm n 0) ≤ nxt (TF (Gm n 0)) 0 := f0_le_nxt _
    _ ≤ Hier (X n kfop) 1 0 := T 0
    _ = Delta (X n kfop) 0 := b
    _ ≤ X n (X n kfop) 0 := (X_ge n hx 0).1
    _ ≤ y (n+1) := a

/-- **The witness**: `F_(Gm n 0)(0)` is at most the value of the `Step0`-descendant
`d (n+1) = wrap (rep (copy · k') (2^(n+1)) nil)` of `block`. -/
theorem Gm_le_ev (n : ℕ) : f0 (Gm n 0) ≤ (ev (d (n+1)) []).val 0 := by
  have le : n+1 ≤ 2^(n+1)-1 := by have := Nat.lt_two_pow_self (n := n+1); omega
  calc f0 (Gm n 0) ≤ y (n+1) := Gm_le_y n
    _ ≤ y (2^(n+1)-1) := y_strict.monotone le
    _ ≤ ω^ω^(y (2^(n+1)-1)) :=
      (right_le_opow _ one_lt_omega0).trans
        ((isNormal_opow one_lt_omega0).monotone (right_le_opow _ one_lt_omega0))
    _ = (ev (d (n+1)) []).val 0 := (d_val (n+1)).symm

theorem Gm_lt_gain (n : ℕ) : f0 (Gm n 0)<BOCutSeries.gain 2 :=
  (Gm_le_y n).trans_lt ((y_strict (Nat.lt_succ_self (n+1))).trans_le (y_le_gain (n+2)))

theorem sup_Gm_le_gain : (⨆ n : ℕ, Gm n 0) ≤ BOCutSeries.gain 2 :=
  Ordinal.iSup_le fun n => (le_f0 _).trans (Gm_lt_gain n).le

/-! ### Γ over `f0` -/

/-- The least fixed point of `α ↦ veblenWith f0 α 0`. -/
noncomputable def GammaF0 : O := Gm 1 0

theorem GammaF0_fixed : veblenWith f0 GammaF0 0 = GammaF0 :=
  Dg_fixed Order.IsNormal.id 0

theorem GammaF0_least {w : O} (hw : veblenWith f0 w 0 = w) : GammaF0 ≤ w := by
  obtain ⟨μ,hμ⟩ := (mem_range_deriv (gN (L0 := id) Order.IsNormal.id)).2 hw
  change Dg id 0 ≤ w
  rw [← hμ]; exact (Dg_normal id).monotone zero_le

theorem Lv_eq_Lw : ∀ n : ℕ, Lv n = Lw id (n : O)
  | 0 => by rw [Nat.cast_zero,Lw_zero]; rfl
  | n+1 => by
    change deriv (f0 ∘ Lv n) = _
    rw [Lv_eq_Lw n,deriv_Lw Order.IsNormal.id]
    push_cast; rfl

theorem sup_Lv_lt_GammaF0 : (⨆ n : ℕ, Lv n 0)<GammaF0 := by
  have hf : Order.IsNormal f0 := f0_normal
  have hp : 0<f0 0 := f0_pos 0
  have up : ∀ n : ℕ, Lv n 0 ≤ veblenWith f0 ω 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact zero_le
    · rw [Lv_eq_Lw,Lw_ne (by exact_mod_cast hn.ne')]
      exact veblenWith_left_monotone hf 0 (Ordinal.natCast_lt_omega0 n).le
  have ωf : (ω:O) ≤ f0 0 := by
    have e := TF_eps 0 0
    change (ω:O)^(f0 0) = f0 0 at e
    calc (ω:O) = ω^(1:O) := (opow_one _).symm
      _ ≤ ω^(f0 0) := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 hp)
      _ = f0 0 := e
  have f0G : f0 0 ≤ GammaF0 := by
    calc f0 0 = veblenWith f0 0 0 := by rw [veblenWith_zero]
      _ ≤ veblenWith f0 GammaF0 0 := veblenWith_left_monotone hf 0 zero_le
      _ = GammaF0 := GammaF0_fixed
  have one : (1:O) ≤ GammaF0 :=
    (one_lt_omega0.le.trans ωf).trans f0G
  have ωG : (ω:O)<GammaF0 := by
    calc (ω:O) ≤ f0 0 := ωf
      _ = veblenWith f0 0 0 := by rw [veblenWith_zero]
      _<veblenWith f0 1 0 := veblenWith_zero_strictMono hf hp zero_lt_one
      _ ≤ veblenWith f0 GammaF0 0 := veblenWith_left_monotone hf 0 one
      _ = GammaF0 := GammaF0_fixed
  calc (⨆ n : ℕ, Lv n 0) ≤ veblenWith f0 ω 0 := Ordinal.iSup_le up
    _<veblenWith f0 GammaF0 0 := veblenWith_zero_strictMono hf hp ωG
    _ = GammaF0 := GammaF0_fixed

theorem GammaF0_le_gain : GammaF0 ≤ BOCutSeries.gain 2 :=
  (le_f0 _).trans (Gm_lt_gain 1).le

/-- **Gain 2 is strictly above every level of A-R1018**: `sup_n Lv n 0 < Γ(f0) ≤ gain 2`. -/
theorem gain_two_gt_sup_Lv : (⨆ n : ℕ, Lv n 0)<GammaF0 ∧ GammaF0 ≤ BOCutSeries.gain 2 :=
  ⟨sup_Lv_lt_GammaF0,GammaF0_le_gain⟩

end LogicUnity.CrossRepo.Gain2NestedDiag

#print axioms LogicUnity.CrossRepo.Gain2NestedDiag.lifts_diag
#print axioms LogicUnity.CrossRepo.Gain2NestedDiag.X_lifts
#print axioms LogicUnity.CrossRepo.Gain2NestedDiag.Gm_le_ev
#print axioms LogicUnity.CrossRepo.Gain2NestedDiag.sup_Gm_le_gain
#print axioms LogicUnity.CrossRepo.Gain2NestedDiag.GammaF0_least
#print axioms LogicUnity.CrossRepo.Gain2NestedDiag.gain_two_gt_sup_Lv
