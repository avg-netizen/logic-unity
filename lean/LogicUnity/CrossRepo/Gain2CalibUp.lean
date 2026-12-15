import LogicUnity.CrossRepo.Gain2CalibPsi

/-! **A per-point layer of count `ω^s` is one `Up` step; `Up`-steps dominate the depths `D k`**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-CALIB-draft.md`).

General laws:

* **`layer_headLifts`**: if `B` lifts along a good operator `T` and applies twice, then every
  head map `hd A (layer B)`, `layer B = pv (s ↦ ω^s) B` (one per-point layer of count
  `ω^s`, A-R1034's reading of a list `i + ω^s`), lifts along `Up T`: its closure points
  are the diagonal points `w = Lv T L w 0`. This is "one layer = one diagonal of the
  `T`-iteration", proved for every `T`.
* `Tk k = Up^[k] Dg`, all good operators (`Tk_good`).
* **`opLe_D`**: `D k F ≤ Tk k G` pointwise whenever `F ≤ G` (`F` calibrated, `G` fine):
  the depth-`k` operator of `DepthHierarchy` is dominated by `k` layers over the Γ-operator.
  `lv_opLe` lifts such comparisons to the transfinite iterations.
* `D_succ_le`: `D (k+1) f0 a ≤ Lv (Tk k) (Dg id) (ω^(a+1)) 0`.
* `fixed_down`: at a limit point `z` with `ω*z = z`, a fixed point of `D (k+1) F` is a
  fixed point of `D k F`.
* **`deep_le_pdeep`**: a fixed-depth head of depth `c ≤ A σ + τ` is below `τ` trailing
  per-point chains of the plain head `hd A E`, from the threshold `σ`. -/
namespace LogicUnity.CrossRepo.Gain2CalibUp

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.Lanes.OpusA4 (Lv Lv_zero Lv_succ Lv_limit calibrationG Sx range_Lv_limit)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsBound (TLe LeFrom TGood deepStem_le)
open LogicUnity.CrossRepo.Gain2ClosedTypes (ClosedOver nxt)
open LogicUnity.CrossRepo.TransfiniteClosedTypes (TF f0 le_f0 f0_normal TF_cal range_TF range_TF_anti
  range_TF_succ)
open LogicUnity.CrossRepo.TransfiniteClosedTypesGain (Ty Ty_anti step_of_Ty closedOver_tail
  f0_lt_of_closed lt_hier)
open LogicUnity.CrossRepo.Gain2NestedLevels (Lifts)
open LogicUnity.CrossRepo.Gain2NestedDiag (Dg)
open LogicUnity.CrossRepo.LevelReachOps (Fine GoodOp lv_fine lv_fixed lv_range_anti g g_normal
  g_strictMono g_fixed_iff Up mem_range_Up up_good)
open LogicUnity.CrossRepo.Gain2PtOmegaDeep (Map RS RMap MLe WMap pdeep pit pdeep_zero pdeep_succ
  pdeep_limit pit_zero pit_succ pdeep_rmap hd hd_rmap pv wmap_zero)
open LogicUnity.CrossRepo.Gain2ExactClosed1 (X omega_opow_limit)
open LogicUnity.CrossRepo.Gain2CalibLift
open LogicUnity.CrossRepo.Gain2CalibPsi (derivFamily_le_of_le veblenWith_le_of_le le_deriv f0_le_diag
  cal_f0 fine_Dg_id omega_mul_le)

private abbrev O := Ordinal.{0}

/-! ### One layer is one `Up` step -/

/-- One per-point layer of count `ω^s` over the head map `B`. -/
noncomputable def layer (B : Map) : Map := pv (fun s => ω^s) B

theorem layer_apply (B : Map) (Y : Transformer) (V : O → O) (h : Op) (x : O) :
    layer B Y V h x = pdeep (ω^x) B Y V h x := rfl

theorem lv_one {T : (O → O) → (O → O)} (L : O → O) : Lv T L 1 = T L := by
  have := Lv_succ T L 0
  rwa [zero_add, Lv_zero] at this

/-- **The layer law.** Over a good lifter along a fine `L`, any good transformer dominating
the layer `pdeep (ω^x) B Y` lifts along `Up T L`. -/
theorem layer_lifts {B : Map} {T : (O → O) → (O → O)} (hT : GoodOp T) (hB : HeadLifts B T)
    (tw : Twice B) {L : O → O} (hL : Fine L) {Y : Transformer} (gY : NGood Y) (lY : Lifts Y L)
    {V : Transformer} (gV : NGood V)
    (hV : ∀ h, Exp h → ∀ x, pdeep (ω^x) B Y (fun _ => 0) h x ≤ V h x) :
    Lifts V (Up T L) := by
  have fU := (up_good hT L hL).1
  have fTL := (hT L hL).1
  have lift := fun μ => pdeep_lifts hT hB tw μ L Y hL gY lY
  have dom : ∀ h, Exp h → ∀ μ x, μ < x → X 0 (pdeep μ B Y (fun _ => 0) h) x ≤ V h x := by
    intro h hh μ x hμ
    obtain ⟨gU, -⟩ := lift μ
    calc X 0 (pdeep μ B Y (fun _ => 0) h) x
        ≤ pdeep μ B Y (fun _ => 0) (pdeep μ B Y (fun _ => 0) h) x := gU.2 _ (gU.exp hh) x
      _ ≤ B (pdeep μ B Y (fun _ => 0)) (fun _ => 0) h x := tw _ gU h hh x
      _ ≤ pdeep μ B (pdeep μ B Y (fun _ => 0)) (fun _ => 0) h x := le_pdeep B _ _ h x μ
      _ ≤ pdeep (μ+1) B Y (fun _ => 0) h x := pit_one_le μ B Y _ h x
      _ ≤ pdeep (ω^x) B Y (fun _ => 0) h x :=
          pdeep_le_of_le B Y _ h x _
            ((Order.add_one_le_of_lt hμ).trans (right_le_opow x one_lt_omega0))
      _ ≤ V h x := hV h hh x
  have diag : ∀ h, Exp h → Ty h 0 → ∀ s, s < Hier (V h) 1 s ∧
      Hier (V h) 1 s ∈ Set.range (Up T L) ∧
      Hier (V h) 1 s ∈ Set.range (TF (Hier (V h) 1 s)) := by
    intro h hh hT0 s
    have hV' := gV.exp hh
    have C : ∀ μ < Hier (V h) 1 s, ClosedOver (TF (Lv T L (ω^μ) 0)) (Hier (V h) 1 s) :=
      fun μ hμ => closedOver_tail (TF_cal _) hV' (x0 := μ) (fun x hx =>
        (step_of_Ty ((lift μ).1.exp hh) ((lift μ).2.1 h hh hT0) le_rfl
          (zero_le.trans_lt hx)).trans (dom h hh μ x hx)) hμ
    set w := Hier (V h) 1 s
    have sw : s < w := lt_hier hV' s
    have wpos : 0 < w := zero_le.trans_lt sw
    have ew : (ω : O)^w = w := (C 0 wpos).1
    have wlim : IsSuccLimit w := by have := omega_opow_limit wpos; rwa [ew] at this
    have lt1 : ∀ μ < w, g T L (ω^μ) < w := fun μ hμ =>
      (le_f0 _).trans_lt (f0_lt_of_closed (C μ hμ))
    have gw : g T L w = w := by
      apply le_antisymm _ (g_strictMono hT hL).le_apply
      exact ((g_normal hT hL).le_iff_forall_le wlim).2 fun γ hγ =>
        ((g_strictMono hT hL).monotone (right_le_opow γ one_lt_omega0)).trans (lt1 γ hγ).le
    refine ⟨sw, (mem_range_Up hT hL w).2 ((g_fixed_iff hT hL w).1 gw),
      (range_TF wlim.ne_bot w).2 fun ξ hξ => ?_⟩
    have ξle : ξ ≤ Lv T L (ω^ξ) 0 :=
      (right_le_opow ξ one_lt_omega0).trans (g_strictMono hT hL).le_apply
    have m := range_TF_anti (add_le_add_left ξle 1) ((range_TF_succ _ w).2 (C ξ hξ))
    exact (range_TF_succ ξ w).1 m
  refine ⟨fun h hh hT0 s => ?_, fun h γ hh hTy s => ?_⟩
  · obtain ⟨sw, mU, mT⟩ := diag h hh hT0 s
    have hle : Up T L 0 ≤ Hier (V h) 1 s := by
      obtain ⟨μ, hμ⟩ := mU; rw [← hμ]; exact fU.1.monotone zero_le
    exact csInf_le' ⟨sw, range_TF_anti hle mT⟩
  · obtain ⟨sw, mU, mT⟩ := diag h hh (Ty_anti hTy zero_le) s
    set w := Hier (V h) 1 s
    have mτ : Up T L γ ∈ Set.range (Lv T L (Up T L γ)) := (mem_range_Up hT hL _).1 ⟨γ, rfl⟩
    have one : (1 : O) ≤ Up T L γ :=
      Order.one_le_iff_pos.2 (Proofs.N61.epsilon_pos (fU.2 γ))
    have mTL := lv_range_anti hT hL one mτ
    rw [lv_one] at mTL
    obtain ⟨ρ, hρ⟩ := mTL
    obtain ⟨gB, lB⟩ := hB L Y hL gY lY
    have T1 : Ty (B Y (fun _ => 0) h) (T L (ρ+1)) := lB.2 h ρ hh (by rw [hρ]; exact hTy)
    have dom0 : ∀ x, 0 < x → X 0 (B Y (fun _ => 0) h) x ≤ V h x := by
      intro x hx; have := dom h hh 0 x hx; rwa [pdeep_zero] at this
    have C1 : ClosedOver (TF (T L (ρ+1))) w :=
      closedOver_tail (TF_cal _) (gV.exp hh) (x0 := 0) (fun x hx =>
        (step_of_Ty (gB.exp hh) T1 le_rfl hx).trans (dom0 x hx)) (zero_le.trans_lt sw)
    have τw : Up T L γ < w := by
      rw [← hρ]
      exact (fTL.1.strictMono (lt_add_one ρ)).trans_le ((le_f0 _).trans (f0_lt_of_closed C1).le)
    have hle : Up T L (γ+1) ≤ w := by
      obtain ⟨μ, hμ⟩ := mU
      rw [← hμ] at τw ⊢
      exact fU.1.monotone (Order.add_one_le_of_lt (fU.1.strictMono.lt_iff_lt.1 τw))
    exact csInf_le' ⟨sw, range_TF_anti hle mT⟩

/-- **One layer is one `Up` step**, for head maps of the shape `hd A (layer B)`. -/
theorem layer_headLifts {B : Map} {T : (O → O) → (O → O)} (hT : GoodOp T) (hB : HeadLifts B T)
    (tw : Twice B) (A : O → O) : HeadLifts (hd A (layer B)) (Up T) := by
  intro L Y hL gY lY
  have gB := (hB L Y hL gY lY).1
  have gV : NGood (hd A (layer B) Y (fun _ => 0)) := good_of_le gB fun h _ x =>
    (le_pdeep B Y _ h x (ω^x)).trans (E_le_hd A (layer B) Y h x)
  exact ⟨gV, layer_lifts hT hB tw hL gY lY gV fun h _ x => E_le_hd A (layer B) Y h x⟩

/-! ### The operators `Tk k = Up^[k] Dg` dominate the depths `D k` -/

/-- `k` layers over the Γ-operator. -/
noncomputable def Tk : ℕ → (O → O) → (O → O)
  | 0 => Dg
  | k+1 => Up (Tk k)

theorem Tk_good : ∀ k, GoodOp (Tk k)
  | 0 => Dg_goodOp
  | k+1 => up_good (Tk_good k)

/-- `S F ≤ T G` pointwise whenever `F ≤ G`, `F` calibrated and `G` fine. -/
def OpLe (S T : (O → O) → (O → O)) : Prop :=
  ∀ F f G, Calibrates F f → Fine G → (∀ x, F x ≤ G x) → ∀ x, S F x ≤ T G x

theorem opLe_diag : OpLe diagonal Dg := by
  intro F f G c hG le x
  have nF : Order.IsNormal (f0 ∘ G) := f0_normal.comp hG.1
  calc diagonal F x = veblenWith F x 0 := rfl
    _ ≤ veblenWith G x 0 := veblenWith_le_of_le c.normal.monotone hG.1 le x 0
    _ ≤ veblenWith (f0 ∘ G) x 0 := veblenWith_le_of_le hG.1.monotone nF (fun y => le_f0 _) x 0
    _ ≤ Dg G x := le_deriv (isNormal_veblenWith_zero nF (Gain2NestedLevels.f0_pos _)) x

/-- Comparisons of operators lift to their transfinite iterations. -/
theorem lv_opLe {S E T : (O → O) → (O → O)} (G0 : LogicUnity.Lanes.OpusA4.Good S E)
    (hT : GoodOp T) (h : OpLe S T) {F f G : O → O} (c : Calibrates F f) (hG : Fine G)
    (le : ∀ x, F x ≤ G x) : ∀ β x, Lv S F β x ≤ Lv T G β x := by
  have fG := lv_fine hT hG
  intro β
  induction β using Ordinal.limitRecOn with
  | zero => intro x; rw [Lv_zero, Lv_zero]; exact le x
  | add_one β ih =>
    intro x; rw [Lv_succ, Lv_succ]
    exact h _ _ _ (calibrationG G0 c β).1 (fG β) ih x
  | limit l hl ih =>
    intro x; rw [Lv_limit _ _ hl, Lv_limit _ _ hl]
    exact derivFamily_le_of_le (fun j : Set.Iio l => (calibrationG G0 c j.1).1.normal.monotone)
      (fun j : Set.Iio l => (fG j.1).1) (fun (j : Set.Iio l) y => ih j.1 j.2 y) x

theorem omega_mul_eps {u : O} (eu : (ω : O)^u = u) (hu : 0 < u) : ω * u = u := by
  have ωu : (ω : O) ≤ u := by
    calc (ω : O) = ω^(1 : O) := (opow_one _).symm
      _ ≤ ω^u := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2 hu)
      _ = u := eu
  calc ω * u = ω^(1 : O) * ω^u := by rw [opow_one, eu]
    _ = ω^(1+u) := (opow_add _ _ _).symm
    _ = ω^u := by rw [one_add_of_omega0_le ωu]
    _ = u := eu

theorem g_omega_le_Up {T : (O → O) → (O → O)} (hT : GoodOp T) {G : O → O} (hG : Fine G) (a : O) :
    Lv T G (ω*a) 0 ≤ Up T G a := by
  have fU := (up_good hT G hG).1
  have gu : g T G (Up T G a) = Up T G a := deriv_fp (g_normal hT hG) a
  have au : a ≤ Up T G a := fU.1.strictMono.le_apply
  have ωu : ω * Up T G a = Up T G a :=
    omega_mul_eps (fU.2 a) (Proofs.N61.epsilon_pos (fU.2 a))
  calc Lv T G (ω*a) 0 = g T G (ω*a) := rfl
    _ ≤ g T G (ω * Up T G a) := (g_strictMono hT hG).monotone (mul_le_mul_right au _)
    _ = Up T G a := by rw [ωu, gu]

theorem opLe_up {S E T : (O → O) → (O → O)} (G0 : LogicUnity.Lanes.OpusA4.Good S E)
    (hT : GoodOp T) (h : OpLe S T) : OpLe (Sx S) (Up T) := fun _ _ _ c hG le a =>
  (lv_opLe G0 hT h c hG le (ω*a) 0).trans (g_omega_le_Up hT hG a)

/-- **`D k ≤ Tk k`.** -/
theorem opLe_D : ∀ k : ℕ, OpLe (DepthHierarchy.D (k : O)) (Tk k)
  | 0 => by rw [Nat.cast_zero, DepthHierarchy.D_zero]; exact opLe_diag
  | k+1 => by
    rw [Nat.cast_succ, DepthHierarchy.D_succ]
    exact opLe_up (DepthHierarchy.good_depth k) (Tk_good k) (opLe_D k)

theorem f0_le_Dg_id (x : O) : f0 x ≤ Dg id x :=
  (f0_le_diag x).trans (le_deriv (isNormal_veblenWith_zero f0_normal (Gain2NestedLevels.f0_pos 0)) x)

/-- `D (k+1) f0 a ≤ Lv (Tk k) (Dg id) (ω^(a+1)) 0`. -/
theorem D_succ_le (k : ℕ) (a : O) :
    DepthHierarchy.D ((k : O)+1) f0 a ≤ Lv (Tk k) (Dg id) (ω^(a+1)) 0 := by
  rw [DepthHierarchy.D_succ]
  exact (lv_opLe (DepthHierarchy.good_depth k) (Tk_good k) (opLe_D k) cal_f0 fine_Dg_id
    f0_le_Dg_id (ω*a) 0).trans ((g_strictMono (Tk_good k) fine_Dg_id).monotone (omega_mul_le a))

/-- **Closure under `k` layers gives closure under `D (k+1) f0`.** -/
theorem D_succ_lt {k : ℕ} {w : O} (wlim : IsSuccLimit w)
    (cl : ∀ μ < w, Lv (Tk k) (Dg id) (ω^μ) 0 < w) {a : O} (ha : a < w) :
    DepthHierarchy.D ((k : O)+1) f0 a < w :=
  (D_succ_le k a).trans_lt (cl _ (wlim.add_one_lt ha))

theorem D_normal (a : O) : Order.IsNormal (DepthHierarchy.D a f0) :=
  ((DepthHierarchy.good_depth a).cal cal_f0).normal

/-- A fixed point of `D (a+1) F` with `ω * z = z`, a limit, is fixed by `D a F`. -/
theorem fixed_down {a : O} {F f : O → O} (c : Calibrates F f) {z : O} (zlim : IsSuccLimit z)
    (ωz : ω * z = z) (hz : DepthHierarchy.D (a+1) F z = z) : DepthHierarchy.D a F z = z := by
  rw [DepthHierarchy.D_succ] at hz
  change Lv (DepthHierarchy.D a) F (ω*z) 0 = z at hz
  rw [ωz] at hz
  have mem : z ∈ Set.range (Lv (DepthHierarchy.D a) F z) := ⟨0, hz⟩
  have one : (1 : O) < z := by
    have := zlim.add_one_lt (pos_iff_ne_zero.2 zlim.ne_bot); rwa [zero_add] at this
  have := (range_Lv_limit (DepthHierarchy.good_depth a) c zlim).1 mem 1 one
  rwa [lv_one] at this

/-- At an epsilon limit closed under `D (k+1) f0`, every `D j f0`, `j ≤ k+1`, is fixed. -/
theorem fixed_all {k : ℕ} {z : O} (zlim : IsSuccLimit z) (ez : (ω : O)^z = z)
    (cl : ∀ a < z, DepthHierarchy.D ((k : O)+1) f0 a < z) :
    ∀ j : ℕ, j ≤ k+1 → DepthHierarchy.D (j : O) f0 z = z := by
  have ωz := omega_mul_eps ez (pos_iff_ne_zero.2 zlim.ne_bot)
  have top : DepthHierarchy.D ((k : O)+1) f0 z = z :=
    le_antisymm (((D_normal _).le_iff_forall_le zlim).2 fun a ha => (cl a ha).le)
      (D_normal _).strictMono.le_apply
  have down : ∀ i : ℕ, DepthHierarchy.D ((k+1-i : ℕ) : O) f0 z = z := by
    intro i
    induction i with
    | zero => simpa using top
    | succ i ih =>
      rcases Nat.lt_or_ge i (k+1) with hi | hi
      · have e : ((k+1-i : ℕ) : O) = ((k+1-(i+1) : ℕ) : O) + 1 := by
          rw [← Nat.cast_succ]; congr 1; omega
        rw [e] at ih
        exact fixed_down cal_f0 zlim ωz ih
      · have e : k+1-(i+1) = k+1-i := by omega
        rw [e]; exact ih
  intro j hj
  have := down (k+1-j)
  rwa [show k+1-(k+1-j) = j by omega] at this

/-! ### Fixed depth below per-point counts -/

theorem tle_trans {σ : O} {S S' S'' : Transformer} (h1 : TLe σ S S') (h2 : TLe σ S' S'') :
    TLe σ S S'' := fun g h hg hh gh x hx =>
  (h1 g g hg hg.1 (fun _ _ => le_rfl) x hx).trans (h2 g h hg hh gh x hx)

theorem hd_zero_eq (d : O) (X : Transformer) (v : O) :
    hd (fun _ => d) (fun _ _ _ _ => 0) X (fun _ => v) = deepStem d X v := by
  funext g s
  change max (deepStem d X v g s) 0 = deepStem d X v g s
  exact max_eq_left zero_le

theorem rs_deep (d : O) {X : Transformer} (hX : RS X) (v : O) : RS (deepStem d X v) := by
  have := (hd_rmap (A := fun _ => d) monotone_const wmap_zero).rs X (fun _ => v) hX monotone_const
  rwa [hd_zero_eq] at this

theorem rs_chain (d : O) {X : Transformer} (hX : RS X) (v : O) :
    ∀ n, RS (chain d X v n)
  | 0 => rs_deep d hX v
  | n+1 => by rw [chain_succ]; exact rs_deep d (rs_chain d hX v n) 0

/-- **Fixed depth below per-point counts.** -/
theorem deep_le_pdeep {A : O → O} (hA : Monotone A) {E : Map} (hE : WMap E) :
    ∀ (c : O) (τ : O) {Y : Transformer} {V : O → O} {v σ : O}, RS Y → Monotone V →
      c ≤ A σ + τ → v ≤ V σ → TLe σ (deepStem c Y v) (pdeep τ (hd A E) Y V) := by
  have hB : RMap (hd A E) := hd_rmap hA hE
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro τ Y V v σ hY hV hc hv
    rcases le_or_gt c (A σ) with hcA | hcA
    · intro g h hg hh gh y hy
      calc deepStem c Y v g y ≤ deepStem (A y) Y (V y) h y :=
            deepStem_le (hcA.trans (hA hy)) hY.2.1 hY.1 hY.1 (hY.2.2.1 σ) (hv.trans (hV hy))
              g h hg hh gh y hy
        _ ≤ hd A E Y V h y := le_max_left _ _
        _ ≤ pdeep τ (hd A E) Y V h y := by
            have := pdeep_le_of_le (hd A E) Y V h y τ (zero_le : (0 : O) ≤ τ)
            rwa [pdeep_zero] at this
    · rcases Ordinal.zero_or_succ_or_isSuccLimit c with rfl | ⟨d, rfl⟩ | lc
      · exact (not_lt_zero hcA).elim
      · rw [Order.succ_eq_add_one] at hc hcA ih ⊢
        have dA : A σ ≤ d := Order.lt_add_one_iff.1 hcA
        set d' := d - A σ
        have ed : A σ + d' = d := Ordinal.add_sub_cancel_of_le dA
        have d'τ : d' + 1 ≤ τ := by
          rw [← ed, add_assoc] at hc; exact (add_le_add_iff_left _).1 hc
        have hdd : d ≤ A σ + d' := ed.ge
        have ch : ∀ n, TLe σ (chain d Y v n) (pit d' (hd A E) Y V n) := by
          intro n
          induction n with
          | zero => exact ih d (lt_add_one d) d' hY hV hdd hv
          | succ n ihn =>
            rw [chain_succ, pit_succ]
            have rc := rs_chain d hY v n
            have rp : RS (pit d' (hd A E) Y V n) := by
              have := Gain2PtOmegaDeep.iter_rs (pdeep_rmap hB d') hY hV n
              exact this
            exact tle_trans (ih d (lt_add_one d) d' rc monotone_const hdd zero_le)
              ((pdeep_rmap hB d').le σ _ _ _ _ rc rp monotone_const monotone_const ihn
                (fun _ => le_rfl))
        intro g h hg hh gh y hy
        rw [deepStem_succ]
        refine Ordinal.iSup_le fun n => (ch n g h hg hh gh y hy).trans ?_
        refine (?_ : pit d' (hd A E) Y V n h y ≤ pdeep (d'+1) (hd A E) Y V h y).trans
          (pdeep_le_of_le _ Y V h y τ d'τ)
        rw [pdeep_succ]; exact Ordinal.le_iSup (fun n => pit d' (hd A E) Y V n h y) n
      · intro g h hg hh gh y hy
        rw [deepStem_limit lc]
        exact Ordinal.iSup_le fun μ =>
          ih μ.1 μ.2 τ hY hV (μ.2.le.trans hc) hv g h hg hh gh y hy

end LogicUnity.CrossRepo.Gain2CalibUp

#print axioms LogicUnity.CrossRepo.Gain2CalibUp.layer_lifts
#print axioms LogicUnity.CrossRepo.Gain2CalibUp.layer_headLifts
#print axioms LogicUnity.CrossRepo.Gain2CalibUp.opLe_D
#print axioms LogicUnity.CrossRepo.Gain2CalibUp.D_succ_lt
#print axioms LogicUnity.CrossRepo.Gain2CalibUp.fixed_all
#print axioms LogicUnity.CrossRepo.Gain2CalibUp.deep_le_pdeep
