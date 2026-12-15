import LogicUnity.CrossRepo.Gain2CalibUp
import LogicUnity.CrossRepo.Gain2DepthWitness

/-! **The spines `nest m` reach the common fixed points of all finite depths `D n f0`**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-CALIB-draft.md`).

`sp j = rep (req 0 · nil) j (U 1)` is the spine of `j` point-reading requests over `U 1`
(`nest m = sp (2^m)`, A-R1039), and `H j = hq (sp j) []` the head map `evq` gives a copy
head with list `sp j`.

* `H_zero`, `H_succ`: `H 0` is the plain head of depth `ω^s`; `H (j+1) = hd A (layer (H j))`.
* **`H_lifts`**: `H j` lifts along `Tk j = Up^[j] Dg` (`Gain2CalibUp.layer_headLifts`).
* `dh_le_layer`, `mle_dh`: the `δ`-head of `T15` is below one layer over `H 0`
  (`deep_le_pdeep`: depth `ω^s·2 ≤ ω^s + ω^s`), hence below every `H j`, `j ≥ 1`.
* **`closed_W`**: for `K ≥ 1` the closure point `W K` of `H (K+1) Delta 0` at `kfop` is
  closed under `Lv (Tk K) (Dg id) (ω^μ) 0`, `μ < W K`; so (`fixed_W`) it is a common fixed
  point of `D j f0`, `j ≤ K+1`; and `W K ≤` the value of a head with list `sp (K+2)`.
* **`Domega_le_nest`**: `D ω f0 0` (the least common fixed point of all `D n f0`) is at
  most `⨆ m evq(wrap (copy nil (nest m)))`.
* **`ptOmegaValue_lt_nest`**: `ptOmegaValue < evq(wrap (copy nil (nest 2)))`. -/
namespace LogicUnity.CrossRepo.Gain2CalibNest

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.Lanes.OpusA4 (Lv)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequests (Term Items Body)
open LogicUnity.CrossRepo.DeepRequestsValue (Val Val.act_zero look)
open LogicUnity.CrossRepo.DeepRequestsBound (TLe LeFrom twice_le kfop kfop_good deepStem_le
  Delta_good Delta_refl wrap)
open LogicUnity.CrossRepo.Gain2ClosedTypes (ClosedOver)
open LogicUnity.CrossRepo.TransfiniteClosedTypes (TF f0 le_f0 TF_cal)
open LogicUnity.CrossRepo.TransfiniteClosedTypesGain (step_of_Ty closedOver_tail f0_lt_of_closed
  lt_hier Ty_kfop)
open LogicUnity.CrossRepo.Gain2NestedDiag (Dg)
open LogicUnity.CrossRepo.Gain2NestedLevels (Lifts)
open LogicUnity.CrossRepo.LevelReachOps (lv_fine)
open LogicUnity.CrossRepo.Gain2PtOmegaDeep (Map RS RMap MLe pdeep pdeep_zero pdeep_rmap hd hd_rmap
  pv wmap_zero pdeep_le_same pdeep_add pdeep_lt_succ pv_le)
open LogicUnity.CrossRepo.Gain2PtOmegaValue (evq exq hq incq hq_reg exps)
open LogicUnity.CrossRepo.Gain2PtOmegaWitness (dh dh_rmap Ψ ptOmegaValue rs_Delta Ψ_raises Ψ_good
  evq_wrap)
open LogicUnity.CrossRepo.Gain2DepthWitness (U nest exq_nest_succ)
open LogicUnity.CrossRepo.Gain2ExactClosed1 (X δ omega_opow_limit)
open LogicUnity.CrossRepo.Gain2CalibLift
open LogicUnity.CrossRepo.Gain2CalibPsi (Y0 Y1 Y1_good_lifts fine_Dg_id rs_pdeep incr_L1)
open LogicUnity.CrossRepo.Gain2CalibUp

private abbrev O := Ordinal.{0}

/-! ### The spines and their head maps -/

/-- The spine of `j` point-reading requests over `U 1`. -/
def sp (j : ℕ) : Items := Term.rep (fun i => .req 0 i .nil) j (U 1)

theorem nest_eq (m : ℕ) : nest m = sp (2^m) := rfl

theorem sp_succ (j : ℕ) : sp (j+1) = .req 0 (sp j) .nil := Term.rep_succ _ _ _

/-- The head map of a copy head with list `sp j`. -/
noncomputable def H (j : ℕ) : Map := hq (sp j) []

/-- The plain head of depth `ω^s`. -/
noncomputable def B0 : Map := hd (fun s => ω^s) (fun _ _ _ _ => 0)

theorem B0_rmap : RMap B0 := hd_rmap (fun _ _ h => opow_le_opow_right omega0_pos h) wmap_zero

theorem incq_U1 : incq (U 1) [] = fun s => ω^s := by
  funext s
  change (s + ω^s) - s = ω^s
  exact Ordinal.add_sub_cancel s _

theorem H_zero : H 0 = B0 := by
  change hd (incq (U 1) []) (exq (U 1) []) = B0
  rw [incq_U1]; rfl

theorem H_succ (j : ℕ) : H (j+1) = hd (incq (sp (j+1)) []) (layer (H j)) := by
  change hd (incq (sp (j+1)) []) (exq (sp (j+1)) []) = _
  rw [sp_succ, exq_nest_succ]; rfl

theorem H_rmap (j : ℕ) : RMap (H j) := hq_reg (sp j) []

/-- **The spine heads lift along `Tk j = Up^[j] Dg`.** -/
theorem H_lifts : ∀ j, HeadLifts (H j) (Tk j) ∧ Twice (H j)
  | 0 => by
    rw [H_zero]
    exact ⟨hd_headLifts (fun x => right_le_opow x one_lt_omega0) _, twice_hd _ _⟩
  | j+1 => by
    rw [H_succ]
    exact ⟨layer_headLifts (Tk_good j) (H_lifts j).1 (H_lifts j).2 _, twice_hd _ _⟩

theorem layer_le_H (j : ℕ) (Y : Transformer) (V : O → O) (g : Op) (x : O) :
    layer (H j) Y V g x ≤ H (j+1) Y V g x := by
  rw [H_succ]; exact le_max_right _ _

theorem H_le_succ (j : ℕ) (Y : Transformer) (V : O → O) (g : Op) (x : O) :
    H j Y V g x ≤ H (j+1) Y V g x :=
  (le_pdeep (H j) Y V g x (ω^x)).trans (layer_le_H j Y V g x)

theorem H_mono {j k : ℕ} (h : j ≤ k) (Y : Transformer) (V : O → O) (g : Op) (x : O) :
    H j Y V g x ≤ H k Y V g x := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (H_le_succ k Y V g x)

/-! ### The `δ`-head is below one layer over `H 0` -/

theorem δ_eq (x : O) : δ x = ω^x + ω^x := by
  change ((x + ω^x) + ω^x) - x = _
  rw [add_assoc, Ordinal.add_sub_cancel]

theorem dh_le_layer {Y : Transformer} {V : O → O} (hY : RS Y) (hV : Monotone V) {g : Op}
    (hg : DeepRequestsBound.Good g) (x : O) : dh Y V g x ≤ layer B0 Y V g x := by
  change max (deepStem (δ x) Y (V x) g x) 0 ≤ _
  refine max_le ?_ zero_le
  exact deep_le_pdeep (A := fun s => ω^s) (fun _ _ h => opow_le_opow_right omega0_pos h) wmap_zero
    (δ x) (ω^x) hY hV (δ_eq x).le le_rfl g g hg hg.1 (fun _ _ => le_rfl) x le_rfl

theorem dh_le_H {j : ℕ} (hj : 1 ≤ j) {Y : Transformer} {V : O → O} (hY : RS Y) (hV : Monotone V)
    {g : Op} (hg : DeepRequestsBound.Good g) (x : O) : dh Y V g x ≤ H j Y V g x := by
  refine (dh_le_layer hY hV hg x).trans ?_
  rw [← H_zero]
  exact (layer_le_H 0 Y V g x).trans (H_mono hj Y V g x)

theorem tle_of_le {σ : O} {S S' S'' : Transformer} (h1 : TLe σ S S')
    (h2 : ∀ h x, S' h x ≤ S'' h x) : TLe σ S S'' := fun g h hg hh gh x hx =>
  (h1 g h hg hh gh x hx).trans (h2 h x)

/-- `dh` is below `H j`, `j ≥ 1`, as head maps. -/
theorem mle_dh {j : ℕ} (hj : 1 ≤ j) (σ : O) : MLe σ dh (H j) := by
  intro Y Y' V V' hY hY' hV hV' le VV
  have r := (H_rmap j).rs Y V hY hV
  refine tle_trans (fun g h hg hh gh x hx => ?_)
    ((H_rmap j).le σ Y Y' V V' hY hY' hV hV' le VV)
  exact (dh_le_H hj hY hV hg x).trans (r.2.2.1 σ g h hg hh gh x hx)

theorem mle_trans {σ : O} {M M' M'' : Map} (h1 : MLe σ M M') (h2 : MLe σ M' M'') : MLe σ M M'' :=
  fun Y Y' V V' hY hY' hV hV' le VV =>
    tle_trans (h1 Y Y V V hY hY hV hV (hY.2.2.1 σ) (fun _ => le_rfl))
      (h2 Y Y' V V' hY hY' hV hV' le VV)

/-- `j` trailing chains of `B0` are below `H j`, `j ≥ 1`. -/
theorem mle_B0_H (σ : O) : ∀ j : ℕ, 1 ≤ j → MLe σ (pdeep (j : O) B0) (H j) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    intro Y Y' V V' hY hY' hV hV' le VV
    refine tle_trans (fun g h hg hh gh x hx => ?_) ((H_rmap 1).le σ Y Y' V V' hY hY' hV hV' le VV)
    have r := (H_rmap 1).rs Y V hY hV
    refine le_trans ?_ (r.2.2.1 σ g h hg hh gh x hx)
    rw [Nat.cast_one]
    refine (pdeep_le_of_le B0 Y V g x (ω^x)
      (Order.one_le_iff_pos.2 (opow_pos x omega0_pos))).trans ?_
    rw [← H_zero]; exact layer_le_H 0 Y V g x
  | succ j hj ih =>
    have a : MLe σ (pdeep ((j : O)+1) B0) (pdeep 1 (pdeep (j : O) B0)) := pdeep_add B0_rmap _ σ 1
    have b : MLe σ (pdeep 1 (pdeep (j : O) B0)) (pdeep 1 (H j)) :=
      pdeep_le_same (pdeep_rmap B0_rmap _) (H_rmap j) ih 1
    have c : MLe σ (pdeep 1 (H j)) (H (j+1)) := by
      intro Y Y' V V' hY hY' hV hV' le VV
      refine tle_trans (fun g h hg hh gh x hx => ?_)
        ((H_rmap (j+1)).le σ Y Y' V V' hY hY' hV hV' le VV)
      have r := (H_rmap (j+1)).rs Y V hY hV
      refine le_trans ?_ (r.2.2.1 σ g h hg hh gh x hx)
      exact (pdeep_le_of_le (H j) Y V g x (ω^x)
        (Order.one_le_iff_pos.2 (opow_pos x omega0_pos))).trans (layer_le_H j Y V g x)
    rw [Nat.cast_succ]
    exact mle_trans (mle_trans a b) c

/-! ### The closure point of `H (K+1)` -/

section Closure
variable (K : ℕ) (hK : 1 ≤ K)

/-- The stem of a copy head with list `sp (K+1)` over the empty body. -/
noncomputable def Z : Transformer := H (K+1) Delta (fun _ => 0)

theorem rsZ : RS (Z K) := (H_rmap (K+1)).rs Delta _ rs_Delta monotone_const

theorem ZE : Exp (Z K kfop) := fun x => (kfop_good.1 x).trans ((rsZ K).1 kfop kfop_good.1 x)

/-- Its closure from `0`. -/
noncomputable def W : O := Hier (Z K kfop) 1 0

/-- `ω^μ` trailing chains of `H K`-heads over `Y1`. -/
noncomputable def UK (μ : O) : Transformer := pdeep μ (H K) Y1 (fun _ => 0)

theorem UK_lifts (μ : O) : NGood (UK K μ) ∧ Lifts (UK K μ) (Lv (Tk K) (Dg id) (ω^μ)) :=
  pdeep_lifts (Tk_good K) (H_lifts K).1 (H_lifts K).2 μ (Dg id) Y1 fine_Dg_id Y1_good_lifts.1
    Y1_good_lifts.2

include hK in
theorem base_le_K {τ : O} (hτ : 1 ≤ τ) (x : O) :
    pdeep τ (H K) Y1 (fun _ => 0) kfop x ≤
      pdeep τ (H K) (pdeep τ (H K) Delta (fun _ => 0)) (fun _ => 0) kfop x := by
  have m0 : MLe 0 (pdeep 0 dh) (pdeep 0 (H K)) := pdeep_le_same dh_rmap (H_rmap K) (mle_dh hK 0) 0
  have rP0 : RS (pdeep 0 (H K) Delta (fun _ => 0)) :=
    (pdeep_rmap (H_rmap K) 0).rs Delta _ rs_Delta monotone_const
  have t0 : TLe 0 Y0 (pdeep 0 (H K) Delta (fun _ => 0)) :=
    m0 Delta Delta _ _ rs_Delta rs_Delta monotone_const monotone_const (Delta_refl 0) (fun _ => le_rfl)
  have t1 : TLe 0 Y1 (pdeep 0 (H K) (pdeep 0 (H K) Delta (fun _ => 0)) (fun _ => 0)) :=
    m0 Y0 _ _ _ (rs_pdeep 0) rP0 monotone_const monotone_const t0 (fun _ => le_rfl)
  have tle : TLe 0 Y1 (pdeep τ (H K) Delta (fun _ => 0)) := tle_of_le t1 fun h y => by
    have a := pit_one_le 0 (H K) Delta (fun _ => 0) h y
    rw [zero_add] at a
    exact a.trans (pdeep_le_of_le (H K) Delta _ h y τ hτ)
  have rsY1 : RS Y1 := Gain2CalibPsi.rs_Y1
  exact (pdeep_rmap (H_rmap K) τ).le 0 Y1 _ _ _ rsY1
    ((pdeep_rmap (H_rmap K) τ).rs Delta _ rs_Delta monotone_const) monotone_const monotone_const tle
    (fun _ => le_rfl) kfop kfop kfop_good kfop_good.1 (fun _ _ => le_rfl) x zero_le

include hK in
theorem UK_le_Z {μ x : O} (hμ : μ < x) : X 0 (UK K μ kfop) x ≤ Z K kfop x := by
  obtain ⟨gU, -⟩ := UK_lifts K μ
  have hk : Exp (UK K μ kfop) := gU.exp kfop_good.1
  have xpos : (0 : O) < x := zero_le.trans_lt hμ
  have lim := omega_opow_limit xpos
  have μx : μ < ω^x := hμ.trans_le (right_le_opow x one_lt_omega0)
  have two : μ+1+1 ≤ ω^x := (lim.add_one_lt (lim.add_one_lt μx)).le
  calc X 0 (UK K μ kfop) x ≤ UK K μ (UK K μ kfop) x := gU.2 _ hk x
    _ ≤ H K (UK K μ) (fun _ => 0) kfop x := (H_lifts K).2 _ gU kfop kfop_good.1 x
    _ ≤ pdeep μ (H K) (UK K μ) (fun _ => 0) kfop x := le_pdeep (H K) _ _ kfop x μ
    _ ≤ pdeep (μ+1) (H K) Y1 (fun _ => 0) kfop x := pit_one_le μ (H K) Y1 _ kfop x
    _ ≤ pdeep (μ+1) (H K) (pdeep (μ+1) (H K) Delta (fun _ => 0)) (fun _ => 0) kfop x :=
        base_le_K K hK (Order.one_le_iff_pos.2 (zero_lt_one.trans_le le_add_self)) x
    _ ≤ pdeep (μ+1+1) (H K) Delta (fun _ => 0) kfop x := pit_one_le (μ+1) (H K) Delta _ kfop x
    _ ≤ pdeep (ω^x) (H K) Delta (fun _ => 0) kfop x := pdeep_le_of_le (H K) Delta _ kfop x _ two
    _ ≤ Z K kfop x := layer_le_H K Delta _ kfop x

include hK in
/-- **The diagonal point of `K+1` layers.** -/
theorem closed_W {μ : O} (hμ : μ < W K) : ClosedOver (TF (Lv (Tk K) (Dg id) (ω^μ) 0)) (W K) := by
  obtain ⟨gU, lU⟩ := UK_lifts K μ
  exact closedOver_tail (TF_cal _) (ZE K) (x0 := μ) (fun x hx =>
    (step_of_Ty (gU.exp kfop_good.1) (lU.1 kfop kfop_good.1 Ty_kfop) le_rfl
      (zero_le.trans_lt hx)).trans (UK_le_Z K hK hx)) hμ

include hK in
theorem W_props : IsSuccLimit (W K) ∧ (ω : O)^(W K) = W K := by
  have wpos : (0 : O) < W K := lt_hier (ZE K) 0
  have ew : (ω : O)^(W K) = W K := (closed_W K hK wpos).1
  refine ⟨?_, ew⟩
  have := omega_opow_limit wpos; rwa [ew] at this

include hK in
/-- **`W K` is a common fixed point of `D j f0`, `j ≤ K+1`.** -/
theorem fixed_W : ∀ j : ℕ, j ≤ K+1 → DepthHierarchy.D (j : O) f0 (W K) = W K :=
  fixed_all (W_props K hK).1 (W_props K hK).2 fun _ ha =>
    D_succ_lt (W_props K hK).1 (fun _ hμ => (le_f0 _).trans_lt (f0_lt_of_closed (closed_W K hK hμ)))
      ha

/-- The head with list `sp (K+2)` over the empty body, at `kfop` and `0`. -/
noncomputable def Vh : O := H (K+2) Delta (fun _ => 0) kfop 0

theorem HZ_le_Vh : H (K+1) (Z K) (fun _ => 0) kfop 0 ≤ Vh K := by
  have c : H (K+1) (Z K) (fun _ => 0) kfop 0 ≤ pdeep 1 (H (K+1)) Delta (fun _ => 0) kfop 0 := by
    have := pit_one_le 0 (H (K+1)) Delta (fun _ => 0) kfop 0
    rw [zero_add, pdeep_zero] at this
    exact this
  have d : pdeep 1 (H (K+1)) Delta (fun _ => 0) kfop 0 ≤ Vh K := by
    have := layer_le_H (K+1) Delta (fun _ => 0) kfop 0
    rw [layer_apply, opow_zero] at this
    exact this
  exact c.trans d

theorem W_le_Vh : W K ≤ Vh K := by
  have e : W K = Delta (Z K kfop) 0 := by
    change Hier (Z K kfop) 1 0 = Hier (Z K kfop) ((ω:O)^(0:O)) 0; rw [opow_zero]
  rw [e]
  have rZ := rsZ K
  have a : Delta (Z K kfop) 0 < Z K (Z K kfop) 0 := by
    refine (self_lt (incq (sp (K+1)) [] 0) (raises_B 0) (ZE K) 0).trans_le ?_
    change _ ≤ H (K+1) Delta (fun _ => 0) (Z K kfop) 0
    rw [H_succ]; exact le_max_left _ _
  have b : Z K (Z K kfop) 0 ≤ H (K+1) (Z K) (fun _ => 0) kfop 0 := by
    rw [H_succ]
    exact (twice_le _ rZ.1 0 kfop_good.1 0).trans (le_max_left _ _)
  exact a.le.trans (b.trans (HZ_le_Vh K))

end Closure

/-! ### The values of the spines -/

/-- The `evq` value of the root with a single head with list `nest m`. -/
noncomputable def nestValue (m : ℕ) : O := (evq (wrap (.copy .nil (nest m))) []).val 0

theorem H_le_nestValue (m : ℕ) : H (2^m) Delta (fun _ => 0) kfop 0 ≤ nestValue m := by
  unfold nestValue
  rw [evq_wrap]
  refine le_trans ?_ ((right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0))
  rw [Val.act_zero _ rfl]
  exact le_rfl

theorem Vh_le_nestValue (m : ℕ) (hm : 2 ≤ m) : Vh (2^m - 2) ≤ nestValue m := by
  have e : 2^m - 2 + 2 = 2^m := by
    have : 4 ≤ 2^m := by
      calc 4 = 2^2 := by norm_num
        _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hm
    omega
  unfold Vh; rw [e]; exact H_le_nestValue m

theorem W_le_nestValue (m : ℕ) (hm : 2 ≤ m) : W (2^m - 2) ≤ nestValue m :=
  (W_le_Vh _).trans (Vh_le_nestValue m hm)

theorem K_ge (m : ℕ) (hm : 2 ≤ m) : 1 ≤ 2^m - 2 := by
  have : 4 ≤ 2^m := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hm
  omega

/-- **Target 2: the spines reach the common fixed points of all finite depths.** -/
theorem Domega_le_nest : DepthHierarchy.D ω f0 0 ≤ ⨆ m, nestValue m := by
  rw [DepthHierarchy.D_limit isSuccLimit_omega0, derivFamily_zero]
  refine nfpFamily_le fun l => ?_
  -- a bound on the depths in the list
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ j ∈ l, j.1 ≤ n := by
    induction l with
    | nil => exact ⟨0, fun _ h => (List.not_mem_nil h).elim⟩
    | cons j l ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 j.2
      refine ⟨max n k, fun i hi => ?_⟩
      rcases List.mem_cons.1 hi with rfl | hi
      · rw [hk]; exact_mod_cast le_max_right n k
      · exact (hn i hi).trans (by exact_mod_cast le_max_left n k)
  have hm : 2 ≤ n+2 := by omega
  set K := 2^(n+2) - 2 with hKdef
  have hK := K_ge (n+2) hm
  have nK : n ≤ K+1 := by
    have h3 := Nat.lt_two_pow_self (n := n+2)
    omega
  have fix : ∀ j ∈ l, DepthHierarchy.D j.1 f0 (W K) = W K := by
    intro j hj
    obtain ⟨k, hk⟩ := Ordinal.lt_omega0.1 j.2
    rw [hk]
    have : k ≤ n := by exact_mod_cast (hk ▸ hn j hj)
    exact fixed_W K hK k (this.trans nK)
  have le : List.foldr (fun j : Set.Iio ω => DepthHierarchy.D j.1 f0) 0 l ≤ W K := by
    induction l with
    | nil => exact zero_le
    | cons j l ih =>
      have ih' := ih (fun i hi => hn i (List.mem_cons_of_mem _ hi))
        (fun i hi => fix i (List.mem_cons_of_mem _ hi))
      simp only [List.foldr_cons]
      calc DepthHierarchy.D j.1 f0 (List.foldr (fun j : Set.Iio ω => DepthHierarchy.D j.1 f0) 0 l)
          ≤ DepthHierarchy.D j.1 f0 (W K) := (D_normal j.1).monotone ih'
        _ = W K := fix j List.mem_cons_self
  exact le.trans ((W_le_nestValue (n+2) hm).trans (Ordinal.le_iSup nestValue (n+2)))

/-! ### Strictness over `ptOmegaValue` -/

theorem rsZ2 : RS (Z 2) := rsZ 2

/-- **`ptOmegaValue < nestValue 2`.** -/
theorem ptOmegaValue_lt_nest : ptOmegaValue < nestValue 2 := by
  have tΨ : TLe 0 Ψ (Z 2) := by
    have m := pv_le (c := fun s => ω^s) (c' := fun s => ω^s) dh_rmap (H_rmap 2) (fun _ => le_rfl)
      (mle_dh (by norm_num) 0) Delta Delta (fun _ => 0) (fun _ => 0) rs_Delta rs_Delta
      monotone_const monotone_const (Delta_refl 0) (fun _ => le_rfl)
    exact tle_of_le m fun h y => layer_le_H 2 Delta _ h y
  have a : ptOmegaValue ≤ deepStem 3 (Z 2) 0 kfop 0 := by
    change deepStem (DeepRequestsValue.incr Gain2HeadCountWitness.L1 [] 0) Ψ 0 kfop 0 ≤ _
    rw [incr_L1]
    exact deepStem_le le_rfl Ψ_good Ψ_raises rsZ2.1 tΨ le_rfl kfop kfop kfop_good kfop_good.1
      (fun _ _ => le_rfl) 0 le_rfl
  have b : deepStem 3 (Z 2) 0 kfop 0 ≤ pdeep 2 B0 (Z 2) (fun _ => 0) kfop 0 :=
    deep_le_pdeep (A := fun s => ω^s) (fun _ _ h => opow_le_opow_right omega0_pos h) wmap_zero
      3 2 rsZ2 monotone_const (by rw [opow_zero]; norm_num) le_rfl kfop kfop kfop_good kfop_good.1
      (fun _ _ => le_rfl) 0 le_rfl
  have c : pdeep 2 B0 (Z 2) (fun _ => 0) kfop 0 < pdeep 3 B0 (Z 2) (fun _ => 0) kfop 0 := by
    have := pdeep_lt_succ (V := fun _ => 0) B0_rmap rsZ2 monotone_const kfop_good.1 0 2
    rwa [show (2 : O) + 1 = 3 by norm_num] at this
  have d : pdeep 3 B0 (Z 2) (fun _ => 0) kfop 0 ≤ H 3 (Z 2) (fun _ => 0) kfop 0 := by
    have := mle_B0_H 0 3 (by norm_num) (Z 2) (Z 2) (fun _ => 0) (fun _ => 0) rsZ2 rsZ2
      monotone_const monotone_const (rsZ2.2.2.1 0) (fun _ => le_rfl) kfop kfop kfop_good
      kfop_good.1 (fun _ _ => le_rfl) 0 le_rfl
    simpa using this
  have e : H 3 (Z 2) (fun _ => 0) kfop 0 ≤ Vh 2 := HZ_le_Vh 2
  have f : Vh 2 ≤ nestValue 2 := H_le_nestValue 2
  exact (a.trans b).trans_lt (c.trans_le (d.trans (e.trans f)))

/-- **Position (target 2).** -/
theorem gain2_calib_nest :
    Gain2CalibPsi.P1 ≤ ptOmegaValue ∧ ptOmegaValue < nestValue 2 ∧
      DepthHierarchy.D ω f0 0 ≤ ⨆ m, nestValue m ∧ (⨆ m, nestValue m) ≤ BOCutSeries.gain 2 :=
  ⟨Gain2CalibPsi.P1_le_ptOmegaValue, ptOmegaValue_lt_nest, Domega_le_nest,
    Gain2DepthWitness.gain_two_ge_nest⟩

end LogicUnity.CrossRepo.Gain2CalibNest

#print axioms LogicUnity.CrossRepo.Gain2CalibNest.H_lifts
#print axioms LogicUnity.CrossRepo.Gain2CalibNest.fixed_W
#print axioms LogicUnity.CrossRepo.Gain2CalibNest.Domega_le_nest
#print axioms LogicUnity.CrossRepo.Gain2CalibNest.ptOmegaValue_lt_nest
#print axioms LogicUnity.CrossRepo.Gain2CalibNest.gain2_calib_nest
