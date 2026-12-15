import LogicUnity.CrossRepo.Gain2CalibPosition

/-! **The reverse comparison: `Up^[k] Dg` is at most depth `k`, up to one derivative**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-CAP-draft.md`).

A-R1046 proved `D k F ≤ Tk k G` (`Gain2CalibUp.opLe_D`, `Tk k = Up^[k] Dg`). This file proves
the converse direction, as general laws on good operators.

* `Dh a F := deriv (D a F)`, the enumeration of the fixed points of depth `a`, is a good
  operator (`Dh_goodOp`).
* **`lv_Dh_le`**: `Lv (Dh a) F β ≤ Lv (D a) F (ω*β)` pointwise. Hence `g (Dh a) F ≤ D (a+1) F`
  and **`Up_Dh_le`**: `Up (Dh a) ≤ Dh (a+1)`: one `Up` step over depth `a` is at most depth
  `a+1`.
* `Cmp Q T S` (comparison of operators along bases with property `Q`) lifts along transfinite
  iteration (`lv_cmp`) and along `Up` (`up_cmp`).
* **`Tk_le_Dh`**: `Tk k G ≤ Dh k F` whenever `G ≤ F` and the points of `G` are fixed by `f0`.
  So `Up^[k] Dg ≤ deriv ∘ D k`: the constant of the brief is `c = 0` up to one derivative,
  and `c = 1` in the fixed-point form below.
* **`lv_Tk_lt`**: every epsilon `w` fixed by `D (k+1) f0` is closed under every level
  `Lv (Tk k) (Dg id) β`, `β < w`.
* **`fix_D_iff_closed_Tk`**: for an epsilon `w`,
  `D (k+1) f0 w = w ↔ ∀ μ < w, Lv (Tk k) (Dg id) (ω^μ) 0 < w`. With `Gain2CalibUp.D_succ_lt`
  this calibrates `k` layers over the Γ-operator exactly as depth `k+1`.
* `closed_Tk`: a point closed over `Λ 1` (e.g. `nextType (Λ 1) 0`) is closed under every level
  of every `Tk k`, and lies in the range of every `Tk k (Dg id)`. -/
namespace LogicUnity.CrossRepo.Gain2CapCompare

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.OpusA4 (Lv Lv_zero Lv_succ Lv_limit calibrationG Sx JointG Sx_fixed_iff
  range_Lv_limit)
open LogicUnity.CrossRepo.Gain2ClosedTypes (ClosedOver nextType mem_range_nextType)
open LogicUnity.CrossRepo.TransfiniteClosedTypes (f0 f0_normal)
open LogicUnity.CrossRepo.LevelReachOps (Fine GoodOp lv_fine lv_fixed lv_range_anti g g_normal Up
  mem_range_Up Λ Λ_fine le_of_range_sub)
open LogicUnity.CrossRepo.Gain2NestedDiag (Dg)
open LogicUnity.CrossRepo.Gain2CalibPsi (derivFamily_le_of_le veblenWith_le_of_le cal_f0
  fine_Dg_id)
open LogicUnity.CrossRepo.Gain2CalibUp (Tk Tk_good lv_one omega_mul_eps fixed_down D_normal
  D_succ_lt)

private abbrev O := Ordinal.{0}

/-! ### Generalities -/

theorem deriv_le_of_le {A B : O → O} (hA : Monotone A) (hB : Order.IsNormal B)
    (le : ∀ x, A x ≤ B x) (x : O) : deriv A x ≤ deriv B x := by
  rw [deriv_eq_derivFamily, deriv_eq_derivFamily]
  exact derivFamily_le_of_le (fun _ => hA) (fun _ => hB) (fun _ => le) x

theorem eps_limit {w : O} (ew : (ω : O)^w = w) (hw : 0 < w) : IsSuccLimit w := by
  have := Gain2ExactClosed1.omega_opow_limit hw; rwa [ew] at this

theorem D_cal (a : O) {F : O → O} (hF : Fine F) :
    Calibrates (DepthHierarchy.D a F) (DepthHierarchy.E a (Delta (Gain2ClosedTypes.nxt F))) :=
  (DepthHierarchy.good_depth a).cal hF.cal

/-! ### The fixed points of a depth, as a good operator -/

/-- The fixed points of depth `a` over `F`, enumerated. -/
noncomputable def Dh (a : O) (F : O → O) : O → O := deriv (DepthHierarchy.D a F)

theorem Dh_goodOp (a : O) : GoodOp (Dh a) := by
  intro F hF
  have c := D_cal a hF
  refine ⟨⟨isNormal_deriv _, fun i => c.epsilon _ (deriv_fp c.normal i)⟩, ?_⟩
  rintro z ⟨i, rfl⟩
  exact (DepthHierarchy.good_depth a).down hF.cal _ (deriv_fp c.normal i)

theorem Dh_fine (a : O) {F : O → O} (hF : Fine F) : Fine (Dh a F) := (Dh_goodOp a F hF).1

/-- The fixed points of `D a M` are below the `ω`-th level over `M`. -/
theorem deriv_le_lv_omega (a : O) {M m : O → O} (cM : Calibrates M m) (x : O) :
    deriv (DepthHierarchy.D a M) x ≤ Lv (DepthHierarchy.D a) M ω x := by
  have G := DepthHierarchy.good_depth a
  have cD : Calibrates (DepthHierarchy.D a M) _ := G.cal cM
  refine le_of_range_sub (isNormal_deriv _).strictMono
    (calibrationG G cM ω).1.normal.strictMono ?_ x
  intro z hz
  have h1 := (range_Lv_limit G cM isSuccLimit_omega0).1 hz 1 one_lt_omega0
  rw [lv_one] at h1
  exact (mem_range_deriv cD.normal).2 h1

/-- Finite levels over a level are later levels. -/
theorem lv_add_nat {S : (O → O) → (O → O)} (F : O → O) (b : O) :
    ∀ n : ℕ, Lv S (Lv S F b) n = Lv S F (b + n)
  | 0 => by rw [Nat.cast_zero, add_zero, Lv_zero]
  | n+1 => by rw [Nat.cast_succ, ← add_assoc, Lv_succ, Lv_succ, lv_add_nat F b n]

/-- `ω` levels over level `b` are below level `b + ω`. -/
theorem lv_omega_le (a : O) {F f : O → O} (cF : Calibrates F f) (b x : O) :
    Lv (DepthHierarchy.D a) (Lv (DepthHierarchy.D a) F b) ω x ≤ Lv (DepthHierarchy.D a) F (b + ω) x := by
  have G := DepthHierarchy.good_depth a
  have cb := (calibrationG G cF b).1
  have hbl : IsSuccLimit (b + ω) := (isNormal_add_right b).map_isSuccLimit isSuccLimit_omega0
  refine le_of_range_sub (calibrationG G cb ω).1.normal.strictMono
    (calibrationG G cF (b + ω)).1.normal.strictMono ?_ x
  intro z hz
  have H := (range_Lv_limit G cF hbl).1 hz
  refine (range_Lv_limit G cb isSuccLimit_omega0).2 fun j hj => ?_
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hj
  rw [lv_add_nat]
  exact H _ ((add_lt_add_iff_left b).2 (Ordinal.natCast_lt_omega0 n))

/-- **Levels of `Dh a` are below levels of `D a`**: `Lv (Dh a) F β ≤ Lv (D a) F (ω*β)`. -/
theorem lv_Dh_le (a : O) {F : O → O} (hF : Fine F) :
    ∀ β x, Lv (Dh a) F β x ≤ Lv (DepthHierarchy.D a) F (ω*β) x := by
  have G := DepthHierarchy.good_depth a
  have cF := hF.cal
  have fL := lv_fine (Dh_goodOp a) hF
  intro β
  induction β using Ordinal.limitRecOn with
  | zero => intro x; rw [Lv_zero, mul_zero, Lv_zero]
  | add_one β ih =>
    intro x
    set L := Lv (Dh a) F β with hL
    set M := Lv (DepthHierarchy.D a) F (ω*β) with hM
    have cM := (calibrationG G cF (ω*β)).1
    have cL := (fL β).cal
    have nL : Order.IsNormal (DepthHierarchy.D a L) := (G.cal cL).normal
    have nM : Order.IsNormal (DepthHierarchy.D a M) := (G.cal cM).normal
    have bm : ∀ y, DepthHierarchy.D a L y ≤ DepthHierarchy.D a M y :=
      Gain2CalibPosition.D_base_mono a L _ M _ cL cM ih
    have s1 : deriv (DepthHierarchy.D a L) x ≤ deriv (DepthHierarchy.D a M) x :=
      deriv_le_of_le nL.monotone nM bm x
    have s2 := deriv_le_lv_omega a cM x
    have s3 := lv_omega_le a cF (ω*β) x
    rw [Lv_succ, mul_add_one]
    exact s1.trans (s2.trans s3)
  | limit l hl ih =>
    intro x
    have hωl : IsSuccLimit (ω*l) := isSuccLimit_mul_left isSuccLimit_omega0 (pos_iff_ne_zero.2 hl.ne_bot)
    rw [Lv_limit _ _ hl]
    have hn : ∀ j : Set.Iio l, Order.IsNormal (Lv (DepthHierarchy.D a) F (ω*j.1)) :=
      fun j => (calibrationG G cF _).1.normal
    have hm : ∀ j : Set.Iio l, Monotone (Lv (Dh a) F j.1) := fun j => (fL j.1).1.monotone
    have hle : ∀ (j : Set.Iio l) (y : O), Lv (Dh a) F j.1 y ≤ Lv (DepthHierarchy.D a) F (ω*j.1) y :=
      fun j y => ih j.1 j.2 y
    have s1 := derivFamily_le_of_le hm hn hle x
    refine s1.trans ?_
    show derivFamily (fun j : Set.Iio l => Lv (DepthHierarchy.D a) F (ω*j.1)) x ≤
        Lv (DepthHierarchy.D a) F (ω*l) x
    calc derivFamily (fun j : Set.Iio l => Lv (DepthHierarchy.D a) F (ω*j.1)) x
      _ ≤ Lv (DepthHierarchy.D a) F (ω*l) x := by
          refine le_of_range_sub (isNormal_derivFamily _).strictMono
            (calibrationG G cF (ω*l)).1.normal.strictMono ?_ x
          intro z hz
          have H := (range_Lv_limit G cF hωl).1 hz
          refine (mem_range_derivFamily hn).2 fun j => ?_
          exact H _ ((isNormal_mul_right omega0_pos).strictMono j.2)

/-- The least points of the levels of `Dh a` are below depth `a+1`. -/
theorem g_Dh_le (a : O) {F : O → O} (hF : Fine F) (γ : O) :
    g (Dh a) F γ ≤ DepthHierarchy.D (a+1) F γ := by
  rw [DepthHierarchy.D_succ]
  exact lv_Dh_le a hF γ 0

/-- **One `Up` step over depth `a` is at most depth `a+1`**: `Up (Dh a) ≤ Dh (a+1)`. -/
theorem Up_Dh_le (a : O) {F : O → O} (hF : Fine F) (x : O) : Up (Dh a) F x ≤ Dh (a+1) F x :=
  deriv_le_of_le (g_normal (Dh_goodOp a) hF).monotone (D_cal (a+1) hF).normal (g_Dh_le a hF) x

/-- `Dh a` is monotone in its base. -/
theorem Dh_mono (a : O) {G F : O → O} (hG : Fine G) (hF : Fine F) (le : ∀ x, G x ≤ F x) (x : O) :
    Dh a G x ≤ Dh a F x :=
  deriv_le_of_le (D_cal a hG).normal.monotone (D_cal a hF).normal
    (Gain2CalibPosition.D_base_mono a _ _ _ _ hG.cal hF.cal le) x

/-- Fixed points of a finite depth are fixed points of the diagonal. -/
theorem fix_D_zero {N : O → O} (hN : Fine N) :
    ∀ k : ℕ, ∀ z, DepthHierarchy.D (k : O) N z = z → DepthHierarchy.D 0 N z = z
  | 0, z, hz => by simpa using hz
  | k+1, z, hz => by
    have c := D_cal ((k : O)+1) hN
    rw [Nat.cast_succ] at hz
    have ez := c.epsilon z hz
    have zpos : 0 < z := Proofs.N61.epsilon_pos ez
    exact fix_D_zero hN k z (fixed_down hN.cal (eps_limit ez zpos) (omega_mul_eps ez zpos) hz)

/-- `Dh 0 ≤ Dh k` for every finite `k`. -/
theorem Dh_zero_le (k : ℕ) {N : O → O} (hN : Fine N) (x : O) : Dh 0 N x ≤ Dh k N x := by
  refine le_of_range_sub (isNormal_deriv _).strictMono (isNormal_deriv _).strictMono ?_ x
  rintro z ⟨y, rfl⟩
  have fix := deriv_fp (D_cal (k : O) hN).normal y
  exact (mem_range_deriv (D_cal 0 hN).normal).2 (fix_D_zero hN k _ fix)

/-! ### Comparisons lift along levels and along `Up` -/

/-- `T` is below `S` along bases with property `Q`. -/
def Cmp (Q : (O → O) → Prop) (T S : (O → O) → (O → O)) : Prop :=
  ∀ G F, Fine G → Q G → Fine F → (∀ x, G x ≤ F x) → ∀ x, T G x ≤ S F x

/-- `Q` passes to functions with fewer points. -/
def RangeClosed (Q : (O → O) → Prop) : Prop :=
  ∀ G G', Q G → Set.range G' ⊆ Set.range G → Q G'

section
variable {Q : (O → O) → Prop} (hQ : RangeClosed Q) {T S : (O → O) → (O → O)} (hT : GoodOp T)
  (hS : GoodOp S) (h : Cmp Q T S)
include hQ hT hS h

/-- **Comparisons lift to all levels.** -/
theorem lv_cmp {G F : O → O} (fG : Fine G) (qG : Q G) (fF : Fine F) (le : ∀ x, G x ≤ F x) :
    ∀ β x, Lv T G β x ≤ Lv S F β x := by
  have lG := lv_fine hT fG
  have lF := lv_fine hS fF
  intro β
  induction β using Ordinal.limitRecOn with
  | zero => intro x; rw [Lv_zero, Lv_zero]; exact le x
  | add_one β ih =>
    intro x; rw [Lv_succ, Lv_succ]
    have q : Q (Lv T G β) := by
      refine hQ G _ qG ?_
      have := lv_range_anti hT fG (zero_le : (0 : O) ≤ β)
      rwa [Lv_zero] at this
    exact h _ _ (lG β) q (lF β) ih x
  | limit l hl ih =>
    intro x; rw [Lv_limit _ _ hl, Lv_limit _ _ hl]
    exact derivFamily_le_of_le (fun j : Set.Iio l => (lG j.1).1.monotone)
      (fun j : Set.Iio l => (lF j.1).1) (fun j y => ih j.1 j.2 y) x

/-- **Comparisons lift along `Up`.** -/
theorem up_cmp : Cmp Q (Up T) (Up S) := fun _ _ fG qG fF le x =>
  deriv_le_of_le (g_normal hT fG).monotone (g_normal hS fF)
    (fun γ => lv_cmp hQ hT hS h fG qG fF le γ 0) x

end

/-- Points fixed by `f0`. -/
def F0Fix (G : O → O) : Prop := ∀ z ∈ Set.range G, f0 z = z

theorem f0Fix_rangeClosed : RangeClosed F0Fix := fun _ _ q sub z hz => q z (sub hz)

theorem true_rangeClosed : RangeClosed (fun _ => True) := fun _ _ _ _ => trivial

/-- `Dg` is below the diagonal fixed points. -/
theorem Dg_cmp : Cmp F0Fix Dg (Dh 0) := by
  intro G F fG qG fF le x
  have nB : Order.IsNormal (DepthHierarchy.D 0 F) := (D_cal 0 fF).normal
  have nA : Order.IsNormal (f0 ∘ G) := f0_normal.comp fG.1
  refine deriv_le_of_le (isNormal_veblenWith_zero nA (Gain2NestedLevels.f0_pos _)).monotone nB
    (fun y => ?_) x
  rw [DepthHierarchy.D_zero]
  refine veblenWith_le_of_le nA.monotone fF.1 (fun u => ?_) y 0
  change f0 (G u) ≤ F u
  rw [qG _ ⟨u, rfl⟩]; exact le u

/-- **The reverse comparison.** `Tk k G ≤ Dh k F` whenever `G ≤ F` and `f0` fixes the points of
`G`: `k` layers over the Γ-operator are below the fixed points of depth `k`. -/
theorem Tk_le_Dh : ∀ k : ℕ, Cmp F0Fix (Tk k) (Dh k)
  | 0 => by rw [Nat.cast_zero]; exact Dg_cmp
  | k+1 => by
    intro G F fG qG fF le x
    have u := up_cmp f0Fix_rangeClosed (Tk_good k) (Dh_goodOp k) (Tk_le_Dh k) G F fG qG fF le x
    exact u.trans (by rw [Nat.cast_succ]; exact Up_Dh_le (k : O) fF x)

theorem Dh_cmp (a : O) : Cmp (fun _ => True) (Dh a) (Dh a) :=
  fun _ _ fG _ fF le x => Dh_mono a fG fF le x

/-! ### Closure of fixed points of depth `k+1` under `k` layers -/

theorem fine_f0 : Fine f0 := Gain2Level2Upper.fine_f0

theorem f0Fix_Dg_id : F0Fix (Dg id) := fun _ hz =>
  (Gain2CalibLift.Dg_fixed_base Order.IsNormal.id hz).1

theorem Dg_id_eq : Dg id = Dh 0 f0 := by
  unfold Dg Dh; rw [DepthHierarchy.D_zero]; rfl

/-- **All levels of `Tk k` over `Dg id` are below levels of depth `k` over `f0`.** -/
theorem lv_Tk_le (k : ℕ) (β x : O) :
    Lv (Tk k) (Dg id) β x ≤ Lv (DepthHierarchy.D (k : O)) f0 (ω*(1+β)) x := by
  have hk := Dh_goodOp (k : O)
  have fk := Dh_fine (k : O) fine_f0
  have base : ∀ y, Dg id y ≤ Dh (k : O) f0 y := fun y => by
    rw [Dg_id_eq]; exact Dh_zero_le k fine_f0 y
  calc Lv (Tk k) (Dg id) β x ≤ Lv (Dh (k : O)) (Dh (k : O) f0) β x :=
        lv_cmp f0Fix_rangeClosed (Tk_good k) hk (Tk_le_Dh k) fine_Dg_id f0Fix_Dg_id fk base β x
    _ = Lv (Dh (k : O)) f0 (1+β) x := by
        rw [← Gain2CalibLift.lv_add hk fine_f0 1 β, lv_one]
    _ ≤ Lv (DepthHierarchy.D (k : O)) f0 (ω*(1+β)) x := lv_Dh_le (k : O) fine_f0 _ x

/-- **Fixed points of depth `k+1` over `f0` are closed under every level of `k` layers.** -/
theorem lv_Tk_lt {k : ℕ} {w : O} (ew : (ω : O)^w = w)
    (hfix : DepthHierarchy.D ((k : O)+1) f0 w = w) {β x : O} (hβ : β < w) (hx : x < w) :
    Lv (Tk k) (Dg id) β x < w := by
  have G := DepthHierarchy.good_depth (k : O)
  have wpos : 0 < w := Proofs.N61.epsilon_pos ew
  have wlim := eps_limit ew wpos
  rw [DepthHierarchy.D_succ] at hfix
  have J := (Sx_fixed_iff G cal_f0 w).1 hfix
  have b1 : 1+β < w := (Gain2CalibPsi.one_add_le_add_one β).trans_lt (wlim.add_one_lt hβ)
  have b2 : ω*(1+β) < w := by
    have := (isNormal_mul_right omega0_pos).strictMono b1
    rwa [omega_mul_eps ew wpos] at this
  have fixj := J.2 _ b2
  calc Lv (Tk k) (Dg id) β x ≤ Lv (DepthHierarchy.D (k : O)) f0 (ω*(1+β)) x := lv_Tk_le k β x
    _ < Lv (DepthHierarchy.D (k : O)) f0 (ω*(1+β)) w :=
        (calibrationG G cal_f0 _).1.normal.strictMono hx
    _ = w := fixj

/-- **Depth `k+1` is exactly `k` layers over the Γ-operator**, at epsilon points. -/
theorem fix_D_iff_closed_Tk (k : ℕ) {w : O} (ew : (ω : O)^w = w) :
    DepthHierarchy.D ((k : O)+1) f0 w = w ↔ ∀ μ < w, Lv (Tk k) (Dg id) (ω^μ) 0 < w := by
  have wpos : 0 < w := Proofs.N61.epsilon_pos ew
  have wlim := eps_limit ew wpos
  constructor
  · intro hfix μ hμ
    have : (ω : O)^μ < w := by
      have := (opow_lt_opow_iff_right one_lt_omega0).2 hμ; rwa [ew] at this
    exact lv_Tk_lt ew hfix this wpos
  · intro cl
    exact le_antisymm (((D_normal _).le_iff_forall_le wlim).2 fun a ha => (D_succ_lt wlim cl ha).le)
      (D_normal _).strictMono.le_apply

/-! ### Points closed over `Λ 1` -/

theorem omega_le_of_closed {w : O} (hw : ClosedOver (Λ 1) w) : (ω : O) ≤ w :=
  (Gain2Level2Upper.D1_of_closed hw).1

/-- A point closed over `Λ 1` is fixed by every finite depth over `f0`. -/
theorem fix_of_closed {w : O} (hw : ClosedOver (Λ 1) w) (k : ℕ) :
    DepthHierarchy.D ((k : O)+1) f0 w = w := by
  have : ((k : O)+1) < w := by
    rw [← Nat.cast_succ]; exact (Ordinal.natCast_lt_omega0 _).trans_le (omega_le_of_closed hw)
  exact Gain2CalibPosition.D_fix_closed hw this

/-- **Closure of `Λ 1`-closed points under all layers.** -/
theorem closed_Tk {w : O} (hw : ClosedOver (Λ 1) w) (k : ℕ) {β x : O} (hβ : β < w) (hx : x < w) :
    Lv (Tk k) (Dg id) β x < w :=
  lv_Tk_lt hw.1 (fix_of_closed hw k) hβ hx

/-- A point closed over `Λ 1` is fixed by every `Tk k (Dg id)`. -/
theorem Tk_fixed {w : O} (hw : ClosedOver (Λ 1) w) (k : ℕ) : Tk k (Dg id) w = w := by
  have wlim := eps_limit hw.1 (Proofs.N61.epsilon_pos hw.1)
  have N := ((Tk_good k) _ fine_Dg_id).1.1
  have one : (1 : O) < w := by
    have := wlim.add_one_lt (Proofs.N61.epsilon_pos hw.1); rwa [zero_add] at this
  refine le_antisymm ((N.le_iff_forall_le wlim).2 fun y hy => ?_) N.strictMono.le_apply
  have := closed_Tk hw k one hy
  rw [lv_one] at this
  exact this.le

/-- A point closed over `Λ 1` lies in the range of every `Tk k (Dg id)`, `k ≥ 1`
(equivalently: it is a diagonal point of every level hierarchy `Lv (Tk k) (Dg id)`). -/
theorem mem_range_Tk {w : O} (hw : ClosedOver (Λ 1) w) (k : ℕ) :
    w ∈ Set.range (Tk (k+1) (Dg id)) := by
  have wpos := Proofs.N61.epsilon_pos hw.1
  have wlim := eps_limit hw.1 wpos
  change w ∈ Set.range (Up (Tk k) (Dg id))
  rw [mem_range_Up (Tk_good k) fine_Dg_id, Lv_limit _ _ wlim,
    mem_range_derivFamily (fun j : Set.Iio w => (lv_fine (Tk_good k) fine_Dg_id j.1).1)]
  intro j
  have N := (lv_fine (Tk_good k) fine_Dg_id j.1).1
  exact le_antisymm ((N.le_iff_forall_le wlim).2 fun y hy => (closed_Tk hw k j.2 hy).le)
    N.strictMono.le_apply

/-- The first point closed over `Λ 1`. -/
theorem nextType_closed : ClosedOver (Λ 1) (nextType (Λ 1) 0) :=
  (mem_range_nextType (Λ_fine 1).cal _).1 ⟨0, rfl⟩

/-- **Summary.** `nextType (Λ 1) 0` is closed under every level of every number of layers over
the Γ-operator, and lies in the range of each. -/
theorem nextType_closed_Tk (k : ℕ) :
    (∀ β x, β < nextType (Λ 1) 0 → x < nextType (Λ 1) 0 →
      Lv (Tk k) (Dg id) β x < nextType (Λ 1) 0) ∧
    Tk k (Dg id) (nextType (Λ 1) 0) = nextType (Λ 1) 0 ∧
    nextType (Λ 1) 0 ∈ Set.range (Tk (k+1) (Dg id)) :=
  ⟨fun _ _ hβ hx => closed_Tk nextType_closed k hβ hx, Tk_fixed nextType_closed k,
    mem_range_Tk nextType_closed k⟩

end LogicUnity.CrossRepo.Gain2CapCompare

#print axioms LogicUnity.CrossRepo.Gain2CapCompare.lv_Dh_le
#print axioms LogicUnity.CrossRepo.Gain2CapCompare.Up_Dh_le
#print axioms LogicUnity.CrossRepo.Gain2CapCompare.Tk_le_Dh
#print axioms LogicUnity.CrossRepo.Gain2CapCompare.lv_Tk_lt
#print axioms LogicUnity.CrossRepo.Gain2CapCompare.fix_D_iff_closed_Tk
#print axioms LogicUnity.CrossRepo.Gain2CapCompare.nextType_closed_Tk
