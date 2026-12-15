import LogicUnity.CrossRepo.Gain2PtOmegaWitness

/-! **Per-point trailing counts lift types along the iterated Γ-operator**
(draft `tracks/A-reflection-algebra/notes/drafts/I1-GAIN2-CALIB-draft.md`).

General laws for head maps (`Gain2PtOmegaDeep.Map`) in the type-lifting calculus of
`Gain2NestedLevels` (`Lifts`, `Good`):

* `HeadLifts B T`: one `B`-head over a good lifter along a fine `L` is a good lifter along
  `T L`. `Twice B`: one `B`-head over `U` dominates `U ∘ U`.
* `hd_headLifts`: every plain head whose increment is at least the point (`x ≤ A x`), with
  any extra reading, lifts along `Dg` (`Gain2NestedDiag.Dg`, the Γ-points over `f0 ∘ L`).
* `Dg_goodOp`: `Dg` is a `GoodOp` (`LevelReachOps`).
* `lv_add`: for a `GoodOp` `T`, `Lv T (Lv T L a) b = Lv T L (a+b)` (additivity of levels).
* `lifts_lv_limit`: at a limit stage `l`, a good transformer that dominates one head over
  lifters along cofinally many stages `Lv T L α` lifts along `Lv T L l` (the limit law of
  `Gain2NestedLevels.lifts_limit`, for any `GoodOp` iteration).
* **`pdeep_lifts`**: if `B` lifts along `T` and applies twice, then `pdeep τ B` lifts along
  `L ↦ Lv T L (ω^τ)`: `ω^τ` trailing per-point chains are `ω^τ` steps of `T`. -/
namespace LogicUnity.CrossRepo.Gain2CalibLift

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsValue (pStem)
open LogicUnity.CrossRepo.DeepRequestsBound (twice_le)
open LogicUnity.CrossRepo.TransfiniteClosedTypes (TF f0 le_f0 f0_normal TF_eps)
open LogicUnity.CrossRepo.TransfiniteClosedTypesGain (Ty Ty_of_steps step_of_Ty)
open LogicUnity.CrossRepo.Gain2NestedLevels (Lifts head_le_deep)
open LogicUnity.CrossRepo.Gain2NestedDiag (Dg Dg_normal Dg_fixed lifts_diag)
open LogicUnity.CrossRepo.LevelReachOps (Fine GoodOp lv_fine lv_fixed g_normal)
open LogicUnity.CrossRepo.Gain2PtOmegaDeep (Map pdeep pit pdeep_zero pdeep_succ pdeep_limit
  pit_zero pit_succ hd)
open LogicUnity.Lanes.OpusA4 (Lv Lv_zero Lv_succ Lv_limit)
open LogicUnity.CrossRepo.Gain2ExactClosed1 (X)

private abbrev O := Ordinal.{0}

/-- Good transformers in the sense of `Gain2NestedLevels`. -/
abbrev NGood (U : Transformer) : Prop := Gain2NestedLevels.Good U

/-! ### `pdeep` is monotone in the count at every operator -/

theorem pdeep_le_of_le (B : Map) (S : Transformer) (V : O → O) (g : Op) (s : O) :
    ∀ (ν : O) {μ : O}, μ ≤ ν → pdeep μ B S V g s ≤ pdeep ν B S V g s := by
  intro ν
  induction ν using WellFoundedLT.induction with
  | ind b ih =>
    intro a ab
    rcases ab.lt_or_eq with lt | rfl
    · rcases Ordinal.zero_or_succ_or_isSuccLimit b with rfl | ⟨i, rfl⟩ | lb
      · exact (not_lt_zero lt).elim
      · rw [Order.succ_eq_add_one] at lt ⊢
        refine (ih i (lt_add_one i) (Order.lt_add_one_iff.mp lt)).trans ?_
        rw [pdeep_succ]
        exact Ordinal.le_iSup (fun n => pit i B S V n g s) 0
      · rw [pdeep_limit lb]
        exact Ordinal.le_iSup (fun μ : Set.Iio b => pdeep μ.1 B S V g s) ⟨a, lt⟩
    · exact le_rfl

theorem le_pdeep (B : Map) (S : Transformer) (V : O → O) (g : Op) (s τ : O) :
    B S V g s ≤ pdeep τ B S V g s := by
  have h := pdeep_le_of_le B S V g s τ (zero_le : (0 : O) ≤ τ)
  rwa [pdeep_zero] at h

/-- One more `pdeep τ`-head over `pdeep τ` is below `pdeep (τ+1)`. -/
theorem pit_one_le (τ : O) (B : Map) (S : Transformer) (V : O → O) (g : Op) (s : O) :
    pdeep τ B (pdeep τ B S V) (fun _ => 0) g s ≤ pdeep (τ+1) B S V g s := by
  rw [pdeep_succ]
  have e : pit τ B S V 1 = pdeep τ B (pdeep τ B S V) (fun _ => 0) := by
    rw [pit_succ, pit_zero]
  rw [← e]
  exact Ordinal.le_iSup (fun n => pit τ B S V n g s) 1

/-! ### Lifting head maps -/

/-- `B` lifts along the operator `T`: a `B`-head over a good lifter along a fine `L` is a
good lifter along `T L`. -/
def HeadLifts (B : Map) (T : (O → O) → (O → O)) : Prop :=
  ∀ (L : O → O) (Y : Transformer), Fine L → NGood Y → Lifts Y L →
    NGood (B Y (fun _ => 0)) ∧ Lifts (B Y (fun _ => 0)) (T L)

/-- A `B`-head over a good `U` applies `U` at least twice. -/
def Twice (B : Map) : Prop :=
  ∀ U, NGood U → ∀ h, Exp h → ∀ x, U (U h) x ≤ B U (fun _ => 0) h x

theorem good_of_le {U V : Transformer} (gU : NGood U)
    (le : ∀ h, Exp h → ∀ x, U h x ≤ V h x) : NGood V :=
  ⟨fun h hh x => (gU.1 h hh x).trans_le (le h hh x), fun h hh x => (gU.2 h hh x).trans (le h hh x)⟩

theorem hd_apply (A : O → O) (E : Map) (Y : Transformer) (h : Op) (x : O) :
    hd A E Y (fun _ => 0) h x = max (deepStem (A x) Y 0 h x) (E Y (fun _ => 0) h x) := rfl

theorem pStem_le_hd (A : O → O) (E : Map) (Y : Transformer) (h : Op) (x : O) :
    deepStem (A x) Y 0 h x ≤ hd A E Y (fun _ => 0) h x := le_max_left _ _

theorem E_le_hd (A : O → O) (E : Map) (Y : Transformer) (h : Op) (x : O) :
    E Y (fun _ => 0) h x ≤ hd A E Y (fun _ => 0) h x := le_max_right _ _

theorem twice_hd (A : O → O) (E : Map) : Twice (hd A E) := fun U gU h hh x =>
  (twice_le (A x) gU.1 0 hh x).trans (pStem_le_hd A E U h x)

/-- A plain head of depth at least the point, with any extra reading, is good over a good
stem. -/
theorem good_hd (A : O → O) (E : Map) {Y : Transformer} (gY : NGood Y) :
    NGood (hd A E Y (fun _ => 0)) :=
  good_of_le (U := fun h x => deepStem (A x) Y 0 h x)
    ⟨fun h hh x => deepStem_raises (A x) gY.1 0 h hh x,
      fun h hh x => (gY.2 h hh x).trans (self_lt (A x) gY.1 hh x).le⟩
    (fun h _ x => pStem_le_hd A E Y h x)

/-- A plain head over a good lifter along any normal `L` lifts along the Γ-points over
`f0 ∘ L`. -/
theorem hd_lifts {A : O → O} (hA : ∀ x, x ≤ A x) (E : Map) {L : O → O} (hL : Order.IsNormal L)
    {Y : Transformer} (gY : NGood Y) (lY : Lifts Y L) : Lifts (hd A E Y (fun _ => 0)) (Dg L) :=
  lifts_diag hL gY lY (good_hd A E gY) fun h hh _ x hβ =>
    (head_le_deep gY (hβ.trans_le (hA x)) hh x).trans (pStem_le_hd A E Y h x)

/-- **Plain heads lift along `Dg`.** -/
theorem hd_headLifts {A : O → O} (hA : ∀ x, x ≤ A x) (E : Map) : HeadLifts (hd A E) Dg :=
  fun _ _ hL gY lY => ⟨good_hd A E gY, hd_lifts hA E hL.1 gY lY⟩

/-! ### `Dg` is a good operator -/

theorem Dg_fixed_base {L : O → O} (hL : Order.IsNormal L) {z : O} (hz : z ∈ Set.range (Dg L)) :
    f0 (L z) = z ∧ L z = z := by
  obtain ⟨γ, rfl⟩ := hz
  have np : Gain2Level2Upper.NP (f0 ∘ L) := ⟨f0_normal.comp hL, Gain2NestedLevels.f0_pos _⟩
  have e : f0 (L (Dg L γ)) = Dg L γ := Gain2Level2Upper.down_diag np (Dg_fixed hL γ)
  exact ⟨e, le_antisymm ((le_f0 _).trans e.le) hL.strictMono.le_apply⟩

theorem Dg_fine {L : O → O} (hL : Order.IsNormal L) : Fine (Dg L) := by
  refine ⟨Dg_normal L, fun i => ?_⟩
  have e := (Dg_fixed_base hL ⟨i, rfl⟩).1
  rw [← e]
  exact TF_eps _ 0

theorem Dg_goodOp : GoodOp Dg := fun _ hf =>
  ⟨Dg_fine hf.1, fun _ hz => (Dg_fixed_base hf.1 hz).2⟩

/-! ### Levels of a good operator -/

section Levels
variable {T : (O → O) → (O → O)} (hT : GoodOp T) {L : O → O} (hL : Fine L)
include hT hL

theorem lv_stage_le {β α : O} (h : β ≤ α) (x : O) : Lv T L β x ≤ Lv T L α x := by
  have fine := lv_fine hT hL
  rcases h.lt_or_eq with lt | rfl
  · calc Lv T L β x ≤ Lv T L β (Lv T L α x) :=
          (fine β).1.monotone (fine α).1.strictMono.le_apply
      _ = Lv T L α x := lv_fixed hT hL α _ ⟨x, rfl⟩ β lt
  · exact le_rfl

/-- **Additivity of levels.** -/
theorem lv_add (a : O) : ∀ b, Lv T (Lv T L a) b = Lv T L (a+b) := by
  have fa := lv_fine hT hL
  intro b
  induction b using Ordinal.limitRecOn with
  | zero => rw [add_zero]; exact Lv_zero _ _
  | add_one b ih =>
    rw [← add_assoc, Lv_succ, Lv_succ]
    exact congrArg T ih
  | limit b hb ih =>
    have hab : IsSuccLimit (a+b) := (isNormal_add_right a).map_isSuccLimit hb
    have fb := lv_fine hT (fa a)
    apply Gain2Level2Upper.eq_of_range_eq (fb b).1.strictMono (fa (a+b)).1.strictMono
    ext z
    rw [Lv_limit _ _ hb, Lv_limit _ _ hab,
      mem_range_derivFamily (fun j : Set.Iio b => (fb j.1).1),
      mem_range_derivFamily (fun j : Set.Iio (a+b) => (fa j.1).1)]
    constructor
    · intro H i
      rcases lt_or_ge i.1 a with hia | hia
      · have z0 := H ⟨0, pos_iff_ne_zero.2 hb.ne_bot⟩
        dsimp only at z0
        rw [Lv_zero] at z0
        exact lv_fixed hT hL a z ⟨z, z0⟩ i.1 hia
      · have e : a + (i.1 - a) = i.1 := Ordinal.add_sub_cancel_of_le hia
        have jb : i.1 - a < b := by
          have := i.2; rw [← e] at this; exact (add_lt_add_iff_left a).1 this
        have := H ⟨i.1 - a, jb⟩
        dsimp only at this
        rw [ih _ jb, e] at this
        exact this
    · intro H j
      have := H ⟨a + j.1, (add_lt_add_iff_left a).2 j.2⟩
      dsimp only at this ⊢
      rw [ih j.1 j.2]
      exact this

/-- At a limit stage, the next value after `ρ = Lv l γ` is approached at `ρ+1` by the
earlier stages. -/
theorem lv_limit_succ_approx {l : O} (hl : IsSuccLimit l) (γ : O) {ξ : O}
    (hξ : ξ < Lv T L l (γ+1)) : ∃ α<l, ξ < Lv T L α (Lv T L l γ + 1) := by
  have fine := lv_fine hT hL
  set ρ := Lv T L l γ
  have l0 : (0 : O) < l := pos_iff_ne_zero.2 hl.ne_bot
  haveI : Nonempty (Set.Iio l) := ⟨⟨0, l0⟩⟩
  set y : O := ⨆ α : Set.Iio l, Lv T L α.1 (ρ+1) with hy
  have fix : ∀ j : Set.Iio l, Lv T L j.1 y = y := by
    intro j
    apply le_antisymm _ (fine j.1).1.strictMono.le_apply
    rw [hy, (fine j.1).1.map_iSup Ordinal.bddAbove_of_small]
    apply Ordinal.iSup_le
    intro α
    have hm : max α.1 (j.1+1) < l := max_lt α.2 (hl.add_one_lt j.2)
    calc Lv T L j.1 (Lv T L α.1 (ρ+1)) ≤ Lv T L j.1 (Lv T L (max α.1 (j.1+1)) (ρ+1)) :=
          (fine j.1).1.monotone (lv_stage_le hT hL (le_max_left _ _) _)
      _ = Lv T L (max α.1 (j.1+1)) (ρ+1) :=
          lv_fixed hT hL _ _ ⟨_, rfl⟩ j.1 ((lt_add_one _).trans_le (le_max_right _ _))
      _ ≤ y := Ordinal.le_iSup (fun α : Set.Iio l => Lv T L α.1 (ρ+1)) ⟨_, hm⟩
  have mem : y ∈ Set.range (Lv T L l) := by
    rw [Lv_limit _ _ hl]
    exact (mem_range_derivFamily (fun j : Set.Iio l => (fine j.1).1)).2 fix
  obtain ⟨μ, hμ⟩ := mem
  have ρy : ρ < y :=
    (lt_add_one ρ).trans_le ((fine 0).1.strictMono.le_apply.trans
      (Ordinal.le_iSup (fun α : Set.Iio l => Lv T L α.1 (ρ+1)) ⟨0, l0⟩))
  have γμ : γ < μ := by
    rw [← hμ] at ρy; exact (fine l).1.strictMono.lt_iff_lt.1 ρy
  have le : Lv T L l (γ+1) ≤ y := hμ ▸ (fine l).1.monotone (Order.add_one_le_of_lt γμ)
  obtain ⟨α, hα⟩ := Ordinal.lt_iSup_iff.1 (hξ.trans_le le)
  exact ⟨α.1, α.2, hα⟩

/-- **The limit law for the levels of a good operator.** -/
theorem lifts_lv_limit {l : O} (hl : IsSuccLimit l) {V : Transformer} (gV : NGood V)
    (fam : ∀ α<l, ∃ α', α ≤ α' ∧ α'<l ∧ ∃ U, NGood U ∧ Lifts U (Lv T L α') ∧
      ∀ h, Exp h → ∀ x, X 0 (U h) x ≤ V h x) :
    Lifts V (Lv T L l) := by
  have fine := lv_fine hT hL
  have pos : ∀ μ, Lv T L l μ ≠ 0 := fun μ =>
    (Proofs.N61.epsilon_pos ((fine l).2 μ)).ne'
  refine ⟨fun h hh hTy => ?_, fun h γ hh hTy => ?_⟩
  · refine Ty_of_steps (gV.exp hh) (pos 0) fun ξ hξ x hx => ?_
    obtain ⟨α, hα, hξα⟩ := ((g_normal hT hL).lt_iff_exists_lt hl).1 hξ
    obtain ⟨α', le, lt, U, gU, lU, dU⟩ := fam α hα
    have ξle : ξ ≤ Lv T L α' 0 := hξα.le.trans (lv_stage_le hT hL le 0)
    exact (step_of_Ty (gU.exp hh) (lU.1 h hh hTy) ξle hx).trans (dU h hh x)
  · refine Ty_of_steps (gV.exp hh) (pos _) fun ξ hξ x hx => ?_
    obtain ⟨α, hα, hξα⟩ := lv_limit_succ_approx hT hL hl γ hξ
    obtain ⟨α', le, lt, U, gU, lU, dU⟩ := fam α hα
    have h0 : Ty h (Lv T L α' (Lv T L l γ)) := by
      rw [lv_fixed hT hL l _ ⟨γ, rfl⟩ α' lt]; exact hTy
    exact (step_of_Ty (gU.exp hh) (lU.2 h _ hh h0) (hξα.le.trans (lv_stage_le hT hL le _)) hx).trans
      (dU h hh x)

end Levels

/-! ### `ω^τ` trailing per-point chains are `ω^τ` steps of the operator -/

/-- Goodness of `pdeep`. -/
theorem good_pdeep {B : Map} {Y : Transformer} (gB : NGood (B Y (fun _ => 0))) (τ : O) :
    NGood (pdeep τ B Y (fun _ => 0)) :=
  good_of_le gB fun h _ x => le_pdeep B Y _ h x τ

/-- **The main lifting law.** If `B` lifts along a good operator `T` and applies twice,
then `pdeep τ B` lifts along `L ↦ Lv T L (ω^τ)`. -/
theorem pdeep_lifts {B : Map} {T : (O → O) → (O → O)} (hT : GoodOp T) (hB : HeadLifts B T)
    (tw : Twice B) : ∀ τ, HeadLifts (pdeep τ B) (fun L => Lv T L (ω^τ)) := by
  intro τ
  induction τ using Ordinal.limitRecOn with
  | zero =>
    intro L Y hL gY lY
    have e : Lv T L (ω^(0:O)) = T L := by
      have := Lv_succ T L 0
      rwa [zero_add, Lv_zero, ← opow_zero (ω : O)] at this
    show NGood (pdeep 0 B Y (fun _ => 0)) ∧ Lifts (pdeep 0 B Y (fun _ => 0)) (Lv T L (ω^(0:O)))
    rw [pdeep_zero, e]
    exact hB L Y hL gY lY
  | add_one τ ih =>
    intro L Y hL gY lY
    have gV : NGood (pdeep (τ+1) B Y (fun _ => 0)) :=
      good_pdeep (hB L Y hL gY lY).1 (τ+1)
    refine ⟨gV, ?_⟩
    -- the chains
    have ch : ∀ n : ℕ, NGood (pit τ B Y (fun _ => 0) n) ∧
        Lifts (pit τ B Y (fun _ => 0) n) (Lv T L (ω^τ * ((n:O)+1))) := by
      intro n
      induction n with
      | zero =>
        rw [pit_zero]
        have := ih L Y hL gY lY
        simpa using this
      | succ n ihn =>
        rw [pit_succ]
        have fL := lv_fine hT hL (ω^τ * ((n:O)+1))
        have := ih _ _ fL ihn.1 ihn.2
        refine ⟨this.1, ?_⟩
        have e := lv_add hT hL (ω^τ * ((n:O)+1)) (ω^τ)
        have e2 : ω^τ * ((n:O)+1) + ω^τ = ω^τ * (((n+1 : ℕ) : O)+1) := by
          push_cast; simp only [mul_add_one]
        rw [← e2, ← e]
        exact this.2
    have lim : IsSuccLimit ((ω : O)^(τ+1)) :=
      isSuccLimit_opow_left isSuccLimit_omega0 (by simp)
    have pw : (ω : O)^(τ+1) = ω^τ * ω := by rw [← Order.succ_eq_add_one, opow_succ]
    refine lifts_lv_limit hT hL lim gV fun α hα => ?_
    rw [pw] at hα
    obtain ⟨m, hm, hαm⟩ := ((isNormal_mul_right (opow_pos τ omega0_pos)).lt_iff_exists_lt
      isSuccLimit_omega0).1 hα
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hm
    refine ⟨ω^τ * ((n:O)+1), hαm.le.trans (mul_le_mul_right le_self_add _), ?_, _,
      (ch n).1, (ch n).2, fun h hh x => ?_⟩
    · rw [pw]
      refine (mul_lt_mul_iff_right₀ (opow_pos τ omega0_pos)).2 ?_
      exact_mod_cast Ordinal.natCast_lt_omega0 (n+1)
    · have g := (ch n).1
      calc X 0 (pit τ B Y (fun _ => 0) n h) x
          ≤ pit τ B Y (fun _ => 0) n (pit τ B Y (fun _ => 0) n h) x := g.2 _ (g.exp hh) x
        _ ≤ B (pit τ B Y (fun _ => 0) n) (fun _ => 0) h x := tw _ g h hh x
        _ ≤ pdeep τ B (pit τ B Y (fun _ => 0) n) (fun _ => 0) h x := le_pdeep B _ _ h x τ
        _ = pit τ B Y (fun _ => 0) (n+1) h x := by rw [pit_succ]
        _ ≤ pdeep (τ+1) B Y (fun _ => 0) h x := by
            rw [pdeep_succ]; exact Ordinal.le_iSup (fun n => pit τ B Y (fun _ => 0) n h x) (n+1)
  | limit l hl ih =>
    intro L Y hL gY lY
    have gV : NGood (pdeep l B Y (fun _ => 0)) := good_pdeep (hB L Y hL gY lY).1 l
    refine ⟨gV, ?_⟩
    have lim : IsSuccLimit ((ω : O)^l) := isSuccLimit_opow_left isSuccLimit_omega0 hl.ne_bot
    refine lifts_lv_limit hT hL lim gV fun α hα => ?_
    obtain ⟨μ, hμ, hαμ⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt hl).1 hα
    obtain ⟨gU, lU⟩ := ih μ hμ L Y hL gY lY
    refine ⟨ω^μ, hαμ.le, (opow_lt_opow_iff_right one_lt_omega0).2 hμ, _, gU, lU, fun h hh x => ?_⟩
    calc X 0 (pdeep μ B Y (fun _ => 0) h) x
        ≤ pdeep μ B Y (fun _ => 0) (pdeep μ B Y (fun _ => 0) h) x := gU.2 _ (gU.exp hh) x
      _ ≤ B (pdeep μ B Y (fun _ => 0)) (fun _ => 0) h x := tw _ gU h hh x
      _ ≤ pdeep μ B (pdeep μ B Y (fun _ => 0)) (fun _ => 0) h x := le_pdeep B _ _ h x μ
      _ ≤ pdeep (μ+1) B Y (fun _ => 0) h x := pit_one_le μ B Y _ h x
      _ ≤ pdeep l B Y (fun _ => 0) h x :=
          pdeep_le_of_le B Y _ h x l (Order.add_one_le_of_lt hμ)

/-- `pdeep τ B` still applies twice. -/
theorem twice_pdeep {B : Map} (tw : Twice B) (τ : O) : Twice (pdeep τ B) := fun U gU h hh x =>
  (tw U gU h hh x).trans (le_pdeep B U _ h x τ)

end LogicUnity.CrossRepo.Gain2CalibLift

#print axioms LogicUnity.CrossRepo.Gain2CalibLift.hd_headLifts
#print axioms LogicUnity.CrossRepo.Gain2CalibLift.Dg_goodOp
#print axioms LogicUnity.CrossRepo.Gain2CalibLift.lv_add
#print axioms LogicUnity.CrossRepo.Gain2CalibLift.lifts_lv_limit
#print axioms LogicUnity.CrossRepo.Gain2CalibLift.pdeep_lifts
