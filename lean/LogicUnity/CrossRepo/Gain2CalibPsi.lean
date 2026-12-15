import LogicUnity.CrossRepo.Gain2CalibLift

/-! **`ptOmegaValue` is above the least fixed point of `D 1 f0`, and strictly above `ptValue`**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-CALIB-draft.md`).

General laws:

* `derivFamily_le_of_le`, `veblenWith_le_of_le`: common fixed points and Veblen levels are
  monotone in the (pointwise) base.
* **`lvDiag_le_lvDg`**: `Lv diagonal f0 β ≤ Lv Dg (Dg id) β` pointwise, for every `β`
  (the `D`-hierarchy's diagonal iteration is below the Γ-iteration read by the heads).
* `D1_le`: `D 1 f0 a ≤ Lv Dg (Dg id) (ω^(a+1)) 0`.

The calibration of `Ψ` (A-R1034's per-point count `ω^s` of `δ`-heads):

* `U μ = pdeep μ dh Y1 0` lifts along `Lv Dg (Dg id) (ω^μ)` (`Gain2CalibLift.pdeep_lifts`),
  and one head over it is below `Ψ kfop` at every point `x > μ` (`U_le_Ψ`).
* **Diagonal point**: `w := Hier (Ψ kfop) 1 0` is closed over every type
  `Lv Dg (Dg id) (ω^μ) 0`, `μ < w` (`closed_w`), hence under `D 1 f0` (`D1_lt_w`).
* **`P1_le_ptOmegaValue`**: `P1 := nfp (D 1 f0) 0`, the least fixed point of `D 1 f0`
  (`P1_least`), is at most `w ≤ ptOmegaValue`.
* **`ptValue_lt_ptOmegaValue`**: `ptValue < w ≤ ptOmegaValue`.
* `Wd_lt_P1`: `Wd = D 1 f0 1 < P1`. -/
namespace LogicUnity.CrossRepo.Gain2CalibPsi

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.Lanes.OpusA4 (Lv Lv_zero Lv_succ Lv_limit calibrationG)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (pStem)
open LogicUnity.CrossRepo.DeepRequestsBound (TLe LeFrom TGood twice_le kfop kfop_good deepStem_le
  Delta_good Delta_refl pStem_good)
open LogicUnity.CrossRepo.Gain2ClosedTypes (ClosedOver nxt hier_one_eq)
open LogicUnity.CrossRepo.TransfiniteClosedTypes (TF f0 le_f0 f0_normal TF_cal)
open LogicUnity.CrossRepo.TransfiniteClosedTypesGain (Ty step_of_Ty closedOver_tail f0_lt_of_closed
  lt_hier Ty_kfop)
open LogicUnity.CrossRepo.Gain2NestedLevels (Lifts lifts_X0 good_X0)
open LogicUnity.CrossRepo.Gain2NestedDiag (Dg)
open LogicUnity.CrossRepo.LevelReachOps (Fine GoodOp lv_fine g_strictMono)
open LogicUnity.CrossRepo.Gain2PtOmegaDeep (Map RS pdeep pit pdeep_zero pdeep_succ pdeep_rmap)
open LogicUnity.CrossRepo.Gain2PtOmegaWitness (dh dh_rmap Ψ ptOmegaValue rs_Delta Ψ_raises Ψ_good
  pchain_le_pit)
open LogicUnity.CrossRepo.Gain2HeadCountWitness (ptValue L1)
open LogicUnity.CrossRepo.Gain2HeadCountOmega (Xω Xω_good Xω_raises ptStem_refl δ_mono)
open LogicUnity.CrossRepo.Gain2ExactClosed1 (X δ δ_ge omega_opow_limit)
open LogicUnity.CrossRepo.Gain2CalibLift

private abbrev O := Ordinal.{0}

/-! ### Monotonicity in the base -/

theorem derivFamily_le_of_le {ι : Type _} [Small.{0} ι] {F G : ι → O → O}
    (hF : ∀ i, Monotone (F i)) (hG : ∀ i, Order.IsNormal (G i)) (le : ∀ i x, F i x ≤ G i x) :
    ∀ x, derivFamily F x ≤ derivFamily G x := by
  intro x
  induction x using Ordinal.limitRecOn with
  | zero =>
    rw [derivFamily_zero]
    exact nfpFamily_le_fp hF zero_le fun i => (le i _).trans (derivFamily_fp (hG i) 0).le
  | add_one x ih =>
    rw [derivFamily_add_one]
    refine nfpFamily_le_fp hF
      (Order.add_one_le_of_lt (ih.trans_lt (derivFamily_strictMono G (lt_add_one x)))) fun i => ?_
    exact (le i _).trans (derivFamily_fp (hG i) _).le
  | limit l hl ih =>
    rw [derivFamily_limit _ hl, derivFamily_limit _ hl]
    exact Ordinal.iSup_le fun b => (ih b.1 b.2).trans
      (Ordinal.le_iSup (fun b : Set.Iio l => derivFamily G b.1) b)

theorem veblenWith_le_of_le {A B : O → O} (hA : Monotone A) (hB : Order.IsNormal B)
    (hAB : ∀ x, A x ≤ B x) : ∀ o x, veblenWith A o x ≤ veblenWith B o x := by
  intro o
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    intro x
    rcases eq_or_ne o 0 with rfl | ho
    · rw [veblenWith_zero, veblenWith_zero]; exact hAB x
    · rw [veblenWith_of_ne_zero A ho, veblenWith_of_ne_zero B ho]
      refine derivFamily_le_of_le (fun i => ?_) (fun i => isNormal_veblenWith hB _)
        (fun i y => ih i.1 i.2 y) x
      rcases eq_or_ne i.1 0 with h0 | h0
      · rw [h0, veblenWith_zero]; exact hA
      · exact (isNormal_veblenWith' A h0).monotone

theorem le_deriv {F : O → O} (hF : Order.IsNormal F) (x : O) : F x ≤ deriv F x :=
  (hF.monotone (isNormal_deriv F).strictMono.le_apply).trans (deriv_fp hF x).le

theorem f0_le_diag (x : O) : f0 x ≤ diagonal f0 x := by
  rcases eq_or_ne x 0 with rfl | hx
  · change f0 0 ≤ veblenWith f0 0 0
    rw [veblenWith_zero]
  · have fix := veblenWith_veblenWith_of_lt f0_normal (pos_iff_ne_zero.2 hx) (0 : O)
    rw [veblenWith_zero] at fix
    have xle : x ≤ veblenWith f0 x 0 :=
      (isNormal_veblenWith_zero f0_normal (Gain2NestedLevels.f0_pos 0)).strictMono.le_apply
    exact (f0_normal.monotone xle).trans fix.le

/-! ### The diagonal iteration is below the Γ-iteration -/

theorem good_diag : LogicUnity.Lanes.OpusA4.Good diagonal (B 1) := by
  have := DepthHierarchy.good_depth 0
  rwa [DepthHierarchy.D_zero, DepthHierarchy.E_zero] at this

theorem cal_f0 : Calibrates f0 (Delta (nxt f0)) := Gain2Level2Upper.fine_f0.cal

theorem lvDiag_normal (β : O) : Order.IsNormal (Lv diagonal f0 β) :=
  (calibrationG good_diag cal_f0 β).1.normal

theorem fine_Dg_id : Fine (Dg id) := Dg_fine Order.IsNormal.id

/-- **The diagonal iteration of `f0` is pointwise below the Γ-iteration over `Dg id`.** -/
theorem lvDiag_le_lvDg : ∀ β x, Lv diagonal f0 β x ≤ Lv Dg (Dg id) β x := by
  have fDg := lv_fine Dg_goodOp fine_Dg_id
  intro β
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro x
    rw [Lv_zero, Lv_zero]
    have gN := isNormal_veblenWith_zero f0_normal (Gain2NestedLevels.f0_pos 0)
    exact (f0_le_diag x).trans (le_deriv gN x)
  | add_one β ih =>
    intro x
    rw [Lv_succ, Lv_succ]
    have nB := (fDg β).1
    have nF : Order.IsNormal (f0 ∘ Lv Dg (Dg id) β) := f0_normal.comp nB
    calc diagonal (Lv diagonal f0 β) x = veblenWith (Lv diagonal f0 β) x 0 := rfl
      _ ≤ veblenWith (Lv Dg (Dg id) β) x 0 :=
          veblenWith_le_of_le (lvDiag_normal β).monotone nB ih x 0
      _ ≤ veblenWith (f0 ∘ Lv Dg (Dg id) β) x 0 :=
          veblenWith_le_of_le nB.monotone nF (fun y => le_f0 _) x 0
      _ ≤ Dg (Lv Dg (Dg id) β) x :=
          le_deriv (isNormal_veblenWith_zero nF (Gain2NestedLevels.f0_pos _)) x
  | limit l hl ih =>
    intro x
    rw [Lv_limit _ _ hl, Lv_limit _ _ hl]
    exact derivFamily_le_of_le (fun j : Set.Iio l => (lvDiag_normal j.1).monotone)
      (fun j : Set.Iio l => (fDg j.1).1) (fun (j : Set.Iio l) y => ih j.1 j.2 y) x

theorem D1_eq (a : O) : DepthHierarchy.D 1 f0 a = Lv diagonal f0 (ω*a) 0 := by
  rw [Gain2Level2Upper.D_one]; rfl

theorem one_add_le_add_one (a : O) : 1 + a ≤ a + 1 := by
  rcases lt_or_ge a ω with h | h
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 h
    have : ((1 + n : ℕ) : O) = ((n + 1 : ℕ) : O) := by rw [Nat.add_comm]
    push_cast at this
    exact this.le
  · rw [one_add_of_omega0_le h]; exact le_self_add

theorem omega_mul_le (a : O) : ω*a ≤ ω^(a+1) :=
  calc ω*a ≤ ω * ω^a := mul_le_mul_right (right_le_opow a one_lt_omega0) _
    _ = ω^(1+a) := by rw [opow_add, opow_one]
    _ ≤ ω^(a+1) := opow_le_opow_right omega0_pos (one_add_le_add_one a)

theorem D1_le (a : O) : DepthHierarchy.D 1 f0 a ≤ Lv Dg (Dg id) (ω^(a+1)) 0 := by
  rw [D1_eq]
  exact (lvDiag_le_lvDg _ 0).trans
    ((g_strictMono Dg_goodOp fine_Dg_id).monotone (omega_mul_le a))

/-! ### The least fixed point of `D 1 f0` -/

theorem D1_normal : Order.IsNormal (DepthHierarchy.D 1 f0) :=
  ((DepthHierarchy.good_depth 1).cal cal_f0).normal

/-- The least fixed point of `D 1 f0`. -/
noncomputable def P1 : O := nfp (DepthHierarchy.D 1 f0) 0

theorem P1_least : IsLeast {z | DepthHierarchy.D 1 f0 z = z} P1 :=
  ⟨nfp_fp D1_normal 0, fun _ hz => nfp_le_fp D1_normal.monotone zero_le hz.le⟩

theorem D1_zero : DepthHierarchy.D 1 f0 0 = f0 0 := by
  rw [D1_eq, mul_zero, Lv_zero]

/-- `Wd = D 1 f0 1 < P1`. -/
theorem Wd_lt_P1 : Gain2Level2Upper.Wd < P1 := by
  have np : Gain2Level2Upper.NP (DepthHierarchy.D 1 f0) :=
    ⟨D1_normal, by rw [D1_zero]; exact Gain2NestedLevels.f0_pos 0⟩
  have fix := P1_least.1
  have big : (1 : O) < P1 :=
    one_lt_omega0.trans_le (Gain2Level2Upper.omega_le_of_fixed np fix)
  have e : Gain2Level2Upper.Wd = DepthHierarchy.D 1 f0 1 := by
    rw [Gain2Level2Upper.Wd_eq_f0, D1_eq, mul_one]
  rw [e]
  calc DepthHierarchy.D 1 f0 1 < DepthHierarchy.D 1 f0 P1 := D1_normal.strictMono big
    _ = P1 := fix

/-! ### The heads of `Ψ` -/

/-- One `δ`-head over `Delta`: A-R1011's `X 0`. -/
noncomputable def Y0 : Transformer := pdeep 0 dh Delta (fun _ => 0)
/-- Two `δ`-heads over `Delta`. -/
noncomputable def Y1 : Transformer := pdeep 0 dh Y0 (fun _ => 0)
/-- `ω^μ` trailing per-point chains of `δ`-heads over `Y1`. -/
noncomputable def U (μ : O) : Transformer := pdeep μ dh Y1 (fun _ => 0)

theorem Y0_eq : Y0 = X 0 := by
  funext h x
  rw [Y0, pdeep_zero]
  change max (deepStem (δ x) Delta 0 h x) 0 = deepStem (δ x) Delta 0 h x
  exact max_eq_left zero_le

theorem dh_headLifts : HeadLifts dh Dg := hd_headLifts δ_ge _
theorem dh_twice : Twice dh := twice_hd δ _

theorem Y1_good_lifts : NGood Y1 ∧ Lifts Y1 (Dg id) := by
  have gY0 : NGood Y0 := by rw [Y0_eq]; exact good_X0
  have lY0 : Lifts Y0 id := by rw [Y0_eq]; exact lifts_X0
  have h1 : Y1 = dh Y0 (fun _ => 0) := by rw [Y1, pdeep_zero]
  rw [h1]
  exact ⟨good_hd δ _ gY0, hd_lifts δ_ge _ Order.IsNormal.id gY0 lY0⟩

/-- **`U μ` lifts along `Lv Dg (Dg id) (ω^μ)`.** -/
theorem U_lifts (μ : O) : NGood (U μ) ∧ Lifts (U μ) (Lv Dg (Dg id) (ω^μ)) :=
  pdeep_lifts Dg_goodOp dh_headLifts dh_twice μ (Dg id) Y1 fine_Dg_id Y1_good_lifts.1
    Y1_good_lifts.2

theorem rs_pdeep (τ : O) : RS (pdeep τ dh Delta (fun _ => 0)) :=
  (pdeep_rmap dh_rmap τ).rs Delta _ rs_Delta monotone_const

theorem rs_Y1 : RS Y1 :=
  (pdeep_rmap dh_rmap 0).rs Y0 _ (rs_pdeep 0) monotone_const

theorem pdeep_one_eq (S : Transformer) (g : Op) (s : O) :
    pdeep 1 dh S (fun _ => 0) g s = pdeep (0+1) dh S (fun _ => 0) g s := by rw [zero_add]

/-- The base `Y1` sits below `pdeep τ dh Delta`, `τ ≥ 1`, at `kfop`. -/
theorem base_le {τ : O} (hτ : 1 ≤ τ) (x : O) :
    pdeep τ dh Y1 (fun _ => 0) kfop x ≤
      pdeep τ dh (pdeep τ dh Delta (fun _ => 0)) (fun _ => 0) kfop x := by
  have rm := pdeep_rmap dh_rmap τ
  have tle : TLe 0 Y1 (pdeep τ dh Delta (fun _ => 0)) := by
    intro g h hg hh gh y hy
    refine (rs_Y1.2.2.1 0 g h hg hh gh y hy).trans ?_
    have a := pit_one_le 0 dh Delta (fun _ => 0) h y
    rw [zero_add] at a
    exact a.trans (pdeep_le_of_le dh Delta _ h y τ hτ)
  exact rm.le 0 Y1 _ _ _ rs_Y1 (rs_pdeep τ) monotone_const monotone_const tle (fun _ => le_rfl)
    kfop kfop kfop_good kfop_good.1 (fun _ _ => le_rfl) x zero_le

/-- **One head over `U μ` is below `Ψ kfop` above `μ`.** -/
theorem U_le_Ψ {μ x : O} (hμ : μ < x) : X 0 (U μ kfop) x ≤ Ψ kfop x := by
  obtain ⟨gU, -⟩ := U_lifts μ
  have hk : Exp (U μ kfop) := gU.exp kfop_good.1
  have xpos : (0 : O) < x := zero_le.trans_lt hμ
  have lim := omega_opow_limit xpos
  have μx : μ < ω^x := hμ.trans_le (right_le_opow x one_lt_omega0)
  have two : μ+1+1 ≤ ω^x := (lim.add_one_lt (lim.add_one_lt μx)).le
  calc X 0 (U μ kfop) x ≤ U μ (U μ kfop) x := gU.2 _ hk x
    _ ≤ dh (U μ) (fun _ => 0) kfop x := dh_twice _ gU kfop kfop_good.1 x
    _ ≤ pdeep μ dh (U μ) (fun _ => 0) kfop x := le_pdeep dh _ _ kfop x μ
    _ ≤ pdeep (μ+1) dh Y1 (fun _ => 0) kfop x := pit_one_le μ dh Y1 _ kfop x
    _ ≤ pdeep (μ+1) dh (pdeep (μ+1) dh Delta (fun _ => 0)) (fun _ => 0) kfop x :=
        base_le (Order.one_le_iff_pos.2 (zero_lt_one.trans_le le_add_self)) x
    _ ≤ pdeep (μ+1+1) dh Delta (fun _ => 0) kfop x := pit_one_le (μ+1) dh Delta _ kfop x
    _ ≤ pdeep (ω^x) dh Delta (fun _ => 0) kfop x := pdeep_le_of_le dh Delta _ kfop x _ two
    _ = Ψ kfop x := rfl

/-! ### The diagonal point of `Ψ` -/

/-- The closure of `Ψ kfop` from `0`. -/
noncomputable def w : O := Hier (Ψ kfop) 1 0

theorem ΨE : Exp (Ψ kfop) := fun x => (kfop_good.1 x).trans (Ψ_raises kfop kfop_good.1 x)

theorem closed_w {μ : O} (hμ : μ < w) : ClosedOver (TF (Lv Dg (Dg id) (ω^μ) 0)) w := by
  obtain ⟨gU, lU⟩ := U_lifts μ
  exact closedOver_tail (TF_cal _) ΨE (x0 := μ) (fun x hx =>
    (step_of_Ty (gU.exp kfop_good.1) (lU.1 kfop kfop_good.1 Ty_kfop) le_rfl
      (zero_le.trans_lt hx)).trans (U_le_Ψ hx)) hμ

theorem w_pos : (0 : O) < w := lt_hier ΨE 0

theorem w_eps : (ω : O)^w = w := (closed_w w_pos).1

theorem w_limit : IsSuccLimit w := by
  have := omega_opow_limit w_pos; rwa [w_eps] at this

theorem omega_le_w : (ω : O) ≤ w := by
  calc (ω : O) = ω^(1 : O) := (opow_one _).symm
    _ ≤ ω^w := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 w_pos)
    _ = w := w_eps

/-- **`w` is closed under `D 1 f0`.** -/
theorem D1_lt_w {a : O} (ha : a < w) : DepthHierarchy.D 1 f0 a < w :=
  (D1_le a).trans_lt ((le_f0 _).trans_lt (f0_lt_of_closed (closed_w (w_limit.add_one_lt ha))))

theorem P1_le_w : P1 ≤ w :=
  nfp_le_fp D1_normal.monotone zero_le
    ((D1_normal.le_iff_forall_le w_limit).2 fun _ ha => (D1_lt_w ha).le)

theorem w_le_ptOmegaValue : w ≤ ptOmegaValue := by
  have e : w = Delta (Ψ kfop) 0 := by
    change Hier (Ψ kfop) 1 0 = Hier (Ψ kfop) ((ω:O)^(0:O)) 0; rw [opow_zero]
  rw [e]
  have a : Delta (Ψ kfop) 0 < Ψ (Ψ kfop) 0 := by
    refine (self_lt (δ 0) (raises_B 0) ΨE 0).trans_le ?_
    exact (pStem_le_hd δ (fun _ _ _ _ => 0) Delta (Ψ kfop) 0).trans
      (le_pdeep dh Delta (fun _ => 0) (Ψ kfop) 0 (ω^(0:O)))
  exact a.le.trans (twice_le _ Ψ_raises 0 kfop_good.1 0)

/-- **Target 1, lower bound: `P1 ≤ ptOmegaValue`.** -/
theorem P1_le_ptOmegaValue : P1 ≤ ptOmegaValue := P1_le_w.trans w_le_ptOmegaValue

/-! ### Strictness `ptValue < ptOmegaValue` -/

theorem Ψ_lt_w {x : O} (hx : x < w) : Ψ kfop x < w := by
  have e := hier_one_eq (Ψ kfop) 0
  change x < Hier (Ψ kfop) 1 0 at hx
  change Ψ kfop x < Hier (Ψ kfop) 1 0
  rw [e] at hx ⊢
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hx
  have mono : Monotone (Ψ kfop) := (Ψ_good kfop kfop_good).2
  calc Ψ kfop x ≤ Ψ kfop ((Ψ kfop)^[n] 0) := mono hn.le
    _ = (Ψ kfop)^[n+1] 0 := (Function.iterate_succ_apply' _ _ _).symm
    _ < Ψ kfop ((Ψ kfop)^[n+1] 0) := ΨE _
    _ = (Ψ kfop)^[n+1+1] 0 := (Function.iterate_succ_apply' _ _ _).symm
    _ ≤ ⨆ n, (Ψ kfop)^[n] 0 := Ordinal.le_iSup (fun n => (Ψ kfop)^[n] 0) (n+1+1)

/-- The depth of the outer head of `T15`: `incr L1 [] 0 = 3`. -/
theorem incr_L1 : DeepRequestsValue.incr L1 [] 0 = 3 := by
  have e : DeepRequestsValue.incr L1 [] 0 =
      (((0 : O) + ω^(0:O)) + ω^(0:O)) + ω^(0:O) - 0 := rfl
  rw [e, opow_zero, zero_add, Ordinal.sub_zero]
  norm_num

theorem Xω_le_P (σ : O) : TLe σ Xω (pdeep 1 dh Delta (fun _ => 0)) := by
  intro g h hg hh gh x hx
  change (⨆ n : ℕ, DeepRequestsValue.pchain δ Delta (fun _ => 0) n g x) ≤ _
  refine Ordinal.iSup_le fun n => (pchain_le_pit σ n g h hg hh gh x hx).trans ?_
  rw [pdeep_one_eq, pdeep_succ]
  exact Ordinal.le_iSup (fun n => pit 0 dh Delta (fun _ => 0) n h x) n

/-- **Target 1, strictness: `ptValue < w ≤ ptOmegaValue`.** -/
theorem ptValue_lt_w : ptValue < w := by
  set a := DeepRequestsValue.incr L1 [] 0 with ha
  have a3 : a = 3 := incr_L1
  set x : O := 4
  have ax : a ≤ x := by rw [a3]; norm_num
  have x1 : (1 : O) ≤ x := by norm_num
  have xw : x < w := (show x < ω by exact_mod_cast Ordinal.natCast_lt_omega0 4).trans_le omega_le_w
  set P := pdeep 1 dh Delta (fun _ => 0)
  have rP : Raises P := (rs_pdeep 1).1
  have refl : TGood (pStem (fun _ => a) Xω (fun _ => 0)) :=
    pStem_good Xω_good Xω_raises
      (ptStem_refl Delta_good (raises_B 0) Delta_refl δ_mono monotone_const) monotone_const
      monotone_const
  have two : (2 : O) ≤ ω^x := by
    calc (2 : O) ≤ ω := (show (2 : O) < ω by exact_mod_cast Ordinal.natCast_lt_omega0 2).le
      _ = ω^(1:O) := (opow_one _).symm
      _ ≤ ω^x := opow_le_opow_right omega0_pos x1
  calc ptValue = deepStem a Xω 0 kfop 0 := rfl
    _ ≤ deepStem a Xω 0 kfop x := (refl kfop kfop_good).2 zero_le
    _ ≤ deepStem a P 0 kfop x :=
        deepStem_le le_rfl Xω_good Xω_raises rP (Xω_le_P 0) le_rfl kfop kfop kfop_good
          kfop_good.1 (fun _ _ => le_rfl) x zero_le
    _ ≤ deepStem (δ x) P 0 kfop x := stem_mono rP 0 kfop_good.1 x (δ x) (ax.trans (δ_ge x))
    _ ≤ dh P (fun _ => 0) kfop x := pStem_le_hd δ _ P kfop x
    _ ≤ pdeep 1 dh P (fun _ => 0) kfop x := le_pdeep dh P _ kfop x 1
    _ ≤ pdeep (1+1) dh Delta (fun _ => 0) kfop x := pit_one_le 1 dh Delta _ kfop x
    _ ≤ pdeep (ω^x) dh Delta (fun _ => 0) kfop x :=
        pdeep_le_of_le dh Delta _ kfop x _ (by rw [one_add_one_eq_two]; exact two)
    _ = Ψ kfop x := rfl
    _ < w := Ψ_lt_w xw

theorem ptValue_lt_ptOmegaValue :
    LogicUnity.CrossRepo.Gain2HeadCountWitness.ptValue < ptOmegaValue :=
  ptValue_lt_w.trans_le w_le_ptOmegaValue

/-- **Position (target 1).** `Wd < ptValue < w ≤ ptOmegaValue ≤ gain 2`, `Wd < P1 ≤ w`, and
`P1` is the least fixed point of `D 1 f0`. -/
theorem gain2_calib_psi :
    Gain2Level2Upper.Wd < ptValue ∧ ptValue < w ∧ w ≤ ptOmegaValue ∧
      ptOmegaValue ≤ BOCutSeries.gain 2 ∧ Gain2Level2Upper.Wd < P1 ∧ P1 ≤ w ∧
      IsLeast {z | DepthHierarchy.D 1 f0 z = z} P1 :=
  ⟨Gain2HeadCountWitness.Wd_lt_ptValue, ptValue_lt_w, w_le_ptOmegaValue,
    Gain2PtOmegaWitness.ptOmegaValue_le_gain_two, Wd_lt_P1, P1_le_w, P1_least⟩

end LogicUnity.CrossRepo.Gain2CalibPsi

#print axioms LogicUnity.CrossRepo.Gain2CalibPsi.lvDiag_le_lvDg
#print axioms LogicUnity.CrossRepo.Gain2CalibPsi.P1_le_ptOmegaValue
#print axioms LogicUnity.CrossRepo.Gain2CalibPsi.ptValue_lt_ptOmegaValue
#print axioms LogicUnity.CrossRepo.Gain2CalibPsi.gain2_calib_psi
