import LogicUnity.CrossRepo.RoadCrossRootWqoWbl
import LogicUnity.CrossRepo.RoadCrossRootWqoXlow
import LogicUnity.CrossRepo.HeightWilkenTraceHeight
import LogicUnity.CrossRepo.Wilken2021Subterm

/-!
# CROSS-ROOT (Item #9b, `low-part-terms`): Unrestricted Low-Part Term Language & Block Soundness

Extends `RoadCrossRoot.Calc.Gen.Wide` so that inscribed-step closings `mv i p q c` allow
arbitrary normal-form terms `p, q : LTm` (`0 < q.val`)—including positions and coefficients
strictly below `coreBound` (`C = oneInf stdΩ`) and non-epsilon ranks `ω^e`—and proves:

1. **Core closure (`core_stage`, `core_diag`, `core_point`)**: for every stage `i : ℕ`,
   `stage εF i coreBound = coreBound` and `∀ p < coreBound, Diag p (stage εF i) coreBound = coreBound`.
2. **Exact decidable comparison (`cmpA`, `cmpTA`, `cmpT`) and uniqueness (`LAt.inj`, `LTm.inj`)**:
   normal forms compare decidably against `sd` (`coreBound`) and against each other, and equal
   values force syntactic equality.
3. **Full arithmetic (`add`, `pow`, `mulPow`, `tp`) and embeddings (`ofWideAt`, `ofWideTm`, `ofD`, `ofT`)**.
4. **Relative index & output (`idA`, `idT`, `idE`, `mkI`, `mkM`, `outA`, `outA_spec`)**:
   handles `p, q < coreBound` and non-epsilon `p, q` uniformly.
5. **Unrestricted block syntax & soundness (`LBl`, `LSt`, `LWw`, `LBl.reads`, `row_eps`, `big_eps`)**:
   any blocks `P, Q` with computed exponents can serve as position and coefficient parts of `LSt.ins`,
   and any resulting low-part closing can serve as a base, letter, or part again.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootLowPartTerms

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll Sec sec_zero_coef sec_fix base_fix_of_sec
  diag_eq_self_iff sec_normal sec_pos diag_normal mem_range_sec)
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix lt_by_head)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.HeightWilkenTrace (C_eq_W)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Ω₁" => stdΩ 1
local notation "Ω₂" => stdΩ 2
local notation "Ω₃" => stdΩ 3

/-! ## Section 1: Closure of `coreBound = oneInf stdΩ` under all `stage εF n` -/

section CoreClosure

private noncomputable abbrev Φ (α : O) : O := thetaLim stdΩ 0 α

/-- A strictly increasing sequence `B n` in `TLim stdΩ 0 ∩ Ω₃` with no subterms below `Ω₂`. -/
private noncomputable def B : ℕ → O
  | 0 => 0
  | n + 1 => thetaLim stdΩ 2 (B n)

private theorem Ω₁_pos : (0 : O) < Ω₁ := stdLadder.pos 1
private theorem Ω₂_pos : (0 : O) < Ω₂ := stdLadder.pos 2
private theorem Ω₃_pos : (0 : O) < Ω₃ := stdLadder.pos 3
private theorem Ω₁_lt_Ω₂ : Ω₁ < Ω₂ := stdLadder.lt_succ 1
private theorem Ω₂_lt_Ω₃ : Ω₂ < Ω₃ := stdLadder.lt_succ 2

private theorem B_mem_T0 : ∀ n : ℕ, TLim stdΩ 0 (B n) ∧ B n < Ω₃
  | 0 => ⟨TLim.lowΩ (stdLadder.pos 0), Ω₃_pos⟩
  | n + 1 => by
    obtain ⟨hT, hlt⟩ := B_mem_T0 n
    have h4 : B n < stdΩ 4 := hlt.trans (stdLadder.lt_succ 3)
    have hdom : B n < thetaLimSup stdΩ 3 := TLim_dom stdLadder hT (by omega) h4
    exact ⟨TLim.high (by omega) h4 hT, thetaLim_lt stdLadder hdom⟩

private theorem TLim_mono_idx {i j : ℕ} (hij : i ≤ j) {x : O} (h : TLim stdΩ i x) :
    TLim stdΩ j x := by
  induction h with
  | lowΩ hx => exact TLim.lowΩ (hx.trans_le (stdLadder.strictMono.monotone hij))
  | add _ _ ih1 ih2 => exact TLim.add ih1 ih2
  | @high k ζ hk hζ hm ih =>
    by_cases hjk : j ≤ k
    · exact TLim.high hjk hζ ih
    · have hlt : k + 1 ≤ j := by omega
      have hdom : ζ < thetaLimSup stdΩ (k + 1) := TLim_dom stdLadder hm hk hζ
      exact TLim.lowΩ ((thetaLim_lt stdLadder hdom).trans_le (stdLadder.strictMono.monotone hlt))

private theorem B_mem_T1 (n : ℕ) : TLim stdΩ 1 (B n) := TLim_mono_idx (by omega) (B_mem_T0 n).1
private theorem B_mem_T2 (n : ℕ) : TLim stdΩ 2 (B n) := TLim_mono_idx (by omega) (B_mem_T0 n).1

private theorem B_dom2 (n : ℕ) : B n < thetaLimSup stdΩ 3 :=
  TLim_dom stdLadder (B_mem_T0 n).1 (by omega) ((B_mem_T0 n).2.trans (stdLadder.lt_succ 3))

private theorem B_sub_ge : ∀ (n : ℕ) {β : O}, Sub stdΩ 1 β (B n) → β = 0 ∨ Ω₂ ≤ β
  | 0, β, h => Or.inl (nonpos_iff_eq_zero.mp (Sub.le_of_lt_Omega stdLadder h Ω₁_pos))
  | n + 1, β, h => by
    rcases Sub.app_cases stdLadder h (B_dom2 n) with rfl | ⟨_, h'⟩
    · exact Or.inr (Omega_le_thetaLim stdLadder 2 (B n))
    · exact B_sub_ge n h'

private theorem star0_B (n : ℕ) : starLim stdΩ 0 (B n) = 0 := by
  rcases starLim_mem stdLadder (B_mem_T1 n) with h | h
  · exact h
  · rcases B_sub_ge n h.1 with h0 | hge
    · exact absurd h0 ((stdLadder.pos 0).trans_le h.2.2.1).ne'
    · exact absurd (h.2.2.2.trans Ω₁_lt_Ω₂) (not_lt.mpr hge)

private theorem star1_B (n : ℕ) : starLim stdΩ 1 (B n) = 0 := by
  rcases starLim_mem stdLadder (B_mem_T2 n) with h | h
  · exact h
  · rcases B_sub_ge n (Sub.mono (by omega) h.1) with h0 | hge
    · exact absurd h0 (Ω₁_pos.trans_le h.2.2.1).ne'
    · exact absurd h.2.2.2 (not_lt.mpr hge)

private theorem B_lt_succ : ∀ n : ℕ, B n < B (n + 1)
  | 0 => Ω₂_pos.trans_le (Omega_le_thetaLim stdLadder 2 0)
  | n + 1 => by
    have hst : starLim stdΩ 2 (B (n + 1)) = B (n + 1) := starLim_thetaLim stdLadder (B_dom2 n)
    calc B (n + 1) = starLim stdΩ 2 (B (n + 1)) := hst.symm
      _ < thetaLim stdΩ 2 (B (n + 1)) := starLim_lt_thetaLim stdLadder (B_dom2 (n + 1))

private theorem B_strictMono : StrictMono B := strictMono_nat_of_lt_succ B_lt_succ

private theorem B_principal (n : ℕ) : IsPrincipal (· + ·) (B (n + 1)) :=
  thetaLim_principal stdLadder 2 (B n)

private theorem Ω₂_le_B (n : ℕ) : Ω₂ ≤ B (n + 1) :=
  Omega_le_thetaLim stdLadder 2 (B n)

private theorem dvd_of_principal_le {a b : O} (ha : IsPrincipal (· + ·) a) (ha0 : 0 < a)
    (hb : IsPrincipal (· + ·) b) (hab : a ≤ b) : a ∣ b := by
  obtain ⟨e₁, he₁⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 ha).resolve_left ha0.ne'
  obtain ⟨e₂, he₂⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hb).resolve_left (ha0.trans_le hab).ne'
  rw [← he₁, ← he₂] at hab ⊢
  have hle : e₁ ≤ e₂ := (opow_le_opow_iff_right one_lt_omega0).1 hab
  exact ⟨ω ^ (e₂ - e₁), by rw [← opow_add, Ordinal.add_sub_cancel_of_le hle]⟩

private theorem Ω₁_dvd_of_principal {x : O} (hx : IsPrincipal (· + ·) x) (hle : Ω₁ ≤ x) :
    Ω₁ ∣ x := dvd_of_principal_le (stdLadder.principal 1) Ω₁_pos hx hle

private theorem Ω₂_dvd_of_principal {x : O} (hx : IsPrincipal (· + ·) x) (hle : Ω₂ ≤ x) :
    Ω₂ ∣ x := dvd_of_principal_le (stdLadder.principal 2) Ω₂_pos hx hle

private theorem star1_of_lt_Ω₁ {x : O} (hx : x < Ω₁) : starLim stdΩ 1 x = 0 := by
  have hT : TLim stdΩ 2 x := TLim.lowΩ (hx.trans Ω₁_lt_Ω₂)
  rcases starLim_mem stdLadder hT with h | h
  · exact h
  · exact absurd ((Sub.le_of_lt_Omega stdLadder h.1 (hx.trans Ω₁_lt_Ω₂)).trans_lt hx)
      (not_lt.mpr h.2.2.1)

private theorem star0_thetaLim1 {α : O} (hT1α : TLim stdΩ 1 α) (hα : α < thetaLimSup stdΩ 2) :
    starLim stdΩ 0 (thetaLim stdΩ 1 α) ≤ starLim stdΩ 0 α := by
  have hT1 : TLim stdΩ 1 (thetaLim stdΩ 1 α) :=
    TLim.high le_rfl ((lt_thetaLimSup_iff_TLim stdLadder).1 hα).2 hT1α
  rcases starLim_mem stdLadder hT1 with h | h
  · rw [h]; exact zero_le
  · rcases Sub.app_cases stdLadder h.1 hα with heq | ⟨_, hsub⟩
    · exact absurd (heq ▸ h.2.2.2) (not_lt.mpr (Omega_le_thetaLim stdLadder 1 α))
    · exact le_starLim stdLadder hT1α ⟨hsub, h.2⟩

private theorem thetaLim_B_mem_T0 (n : ℕ) :
    TLim stdΩ 0 (thetaLim stdΩ 1 (B n)) ∧ thetaLim stdΩ 1 (B n) < Ω₂ := by
  have hdom : B n < thetaLimSup stdΩ 2 := TLim_dom stdLadder (B_mem_T0 n).1 (by omega) (B_mem_T0 n).2
  exact ⟨TLim.high (by omega) (B_mem_T0 n).2 (B_mem_T0 n).1, thetaLim_lt stdLadder hdom⟩

private theorem star0_thetaLim_B (n : ℕ) : starLim stdΩ 0 (thetaLim stdΩ 1 (B n)) = 0 := by
  have hdom : B n < thetaLimSup stdΩ 2 := TLim_dom stdLadder (B_mem_T0 n).1 (by omega) (B_mem_T0 n).2
  exact nonpos_iff_eq_zero.mp ((star0_thetaLim1 (TLim_mono_idx (by omega) (B_mem_T0 n).1) hdom).trans (star0_B n).le)

private theorem thetaLim_B_lt {m n : ℕ} (h : m < n) :
    thetaLim stdΩ 1 (B m) < thetaLim stdΩ 1 (B n) := by
  have hm : B m < thetaLimSup stdΩ 2 := TLim_dom stdLadder (B_mem_T0 m).1 (by omega) (B_mem_T0 m).2
  have hn : B n < thetaLimSup stdΩ 2 := TLim_dom stdLadder (B_mem_T0 n).1 (by omega) (B_mem_T0 n).2
  exact thetaLim_lt_of_lt stdLadder hm hn (B_strictMono h)
    (by rw [star1_B]; exact thetaLim_pos stdLadder 1 _)

/-- Auxiliary functions `h m p` and `E m p a` in `TLim stdΩ 1 ∩ [Ω₁, Ω₂)`. -/
private noncomputable def hAux (m : ℕ) (p : O) : O := thetaLim stdΩ 1 (B (m + 1) + p)
private noncomputable def EAux (m : ℕ) (p a : O) : O :=
  thetaLim stdΩ 1 (B (m + 2) + hAux m p + a)

private theorem hAux_props (m : ℕ) {p : O} (hp : p < Ω₁) :
    TLim stdΩ 1 (hAux m p) ∧ Ω₁ ≤ hAux m p ∧ hAux m p < Ω₂ ∧
    IsPrincipal (· + ·) (hAux m p) ∧ starLim stdΩ 0 (hAux m p) ≤ p := by
  have hargT : TLim stdΩ 1 (B (m + 1) + p) := TLim.add (B_mem_T1 (m + 1)) (TLim.lowΩ hp)
  have hargLt : B (m + 1) + p < Ω₃ :=
    stdLadder.principal 3 (B_mem_T0 (m + 1)).2 (hp.trans (Ω₁_lt_Ω₂.trans Ω₂_lt_Ω₃))
  have hdom : B (m + 1) + p < thetaLimSup stdΩ 2 := TLim_dom stdLadder hargT le_rfl hargLt
  refine ⟨TLim.high le_rfl hargLt hargT, Omega_le_thetaLim stdLadder 1 _,
    thetaLim_lt stdLadder hdom, thetaLim_principal stdLadder 1 _, ?_⟩
  refine (star0_thetaLim1 hargT hdom).trans ?_
  refine (starLim_add_le stdLadder (B_mem_T1 (m + 1)) (TLim.lowΩ hp)).trans ?_
  rw [star0_B, max_eq_right (zero_le (a := _))]
  exact starLim_le_self stdLadder (TLim.lowΩ hp) hp

private theorem hAux_strictMono (m : ℕ) {p₁ p₂ : O} (hp₁ : p₁ < Ω₁) (hp₂ : p₂ < Ω₁) (h : p₁ < p₂) :
    hAux m p₁ < hAux m p₂ := by
  have hd₁ : B (m + 1) + p₁ < thetaLimSup stdΩ 2 :=
    TLim_dom stdLadder (TLim.add (B_mem_T1 (m + 1)) (TLim.lowΩ hp₁)) le_rfl
      (stdLadder.principal 3 (B_mem_T0 (m + 1)).2 (hp₁.trans (Ω₁_lt_Ω₂.trans Ω₂_lt_Ω₃)))
  have hd₂ : B (m + 1) + p₂ < thetaLimSup stdΩ 2 :=
    TLim_dom stdLadder (TLim.add (B_mem_T1 (m + 1)) (TLim.lowΩ hp₂)) le_rfl
      (stdLadder.principal 3 (B_mem_T0 (m + 1)).2 (hp₂.trans (Ω₁_lt_Ω₂.trans Ω₂_lt_Ω₃)))
  refine thetaLim_lt_of_lt stdLadder hd₁ hd₂ (add_lt_add_right h _) ?_
  have hs : starLim stdΩ 1 (B (m + 1) + p₁) ≤ 0 := by
    refine (starLim_add_le stdLadder (B_mem_T2 (m + 1)) (TLim.lowΩ (hp₁.trans Ω₁_lt_Ω₂))).trans ?_
    rw [star1_B, star1_of_lt_Ω₁ hp₁, max_self]
  exact hs.trans_lt (thetaLim_pos stdLadder 1 _)

private theorem hAux_lt_thetaB (m : ℕ) {p : O} (hp : p < Ω₁) :
    hAux m p < thetaLim stdΩ 1 (B (m + 2)) := by
  have hd₁ : B (m + 1) + p < thetaLimSup stdΩ 2 :=
    TLim_dom stdLadder (TLim.add (B_mem_T1 (m + 1)) (TLim.lowΩ hp)) le_rfl
      (stdLadder.principal 3 (B_mem_T0 (m + 1)).2 (hp.trans (Ω₁_lt_Ω₂.trans Ω₂_lt_Ω₃)))
  have hd₂ : B (m + 2) < thetaLimSup stdΩ 2 :=
    TLim_dom stdLadder (B_mem_T1 (m + 2)) le_rfl (B_mem_T0 (m + 2)).2
  have hlt : B (m + 1) + p < B (m + 2) :=
    (B_principal (m + 1)) (B_lt_succ (m + 1)) (hp.trans (Ω₁_lt_Ω₂.trans_le (Ω₂_le_B (m + 1))))
  refine thetaLim_lt_of_lt stdLadder hd₁ hd₂ hlt ?_
  have hs : starLim stdΩ 1 (B (m + 1) + p) ≤ 0 := by
    refine (starLim_add_le stdLadder (B_mem_T2 (m + 1)) (TLim.lowΩ (hp.trans Ω₁_lt_Ω₂))).trans ?_
    rw [star1_B, star1_of_lt_Ω₁ hp, max_self]
  exact hs.trans_lt (thetaLim_pos stdLadder 1 _)

private theorem EAux_arg_dom (m : ℕ) {p a : O} (hp : p < Ω₁) (ha : a < Ω₁) :
    TLim stdΩ 1 (B (m + 2) + hAux m p + a) ∧ B (m + 2) + hAux m p + a < Ω₃ ∧
    B (m + 2) + hAux m p + a < thetaLimSup stdΩ 2 := by
  have hh := hAux_props m hp
  have hT : TLim stdΩ 1 (B (m + 2) + hAux m p + a) :=
    TLim.add (TLim.add (B_mem_T1 (m + 2)) hh.1) (TLim.lowΩ ha)
  have hlt : B (m + 2) + hAux m p + a < Ω₃ :=
    stdLadder.principal 3 (stdLadder.principal 3 (B_mem_T0 (m + 2)).2 (hh.2.2.1.trans Ω₂_lt_Ω₃))
      (ha.trans (Ω₁_lt_Ω₂.trans Ω₂_lt_Ω₃))
  exact ⟨hT, hlt, TLim_dom stdLadder hT le_rfl hlt⟩

private theorem EAux_props (m : ℕ) {p a : O} (hp : p < Ω₁) (ha : a < Ω₁) :
    TLim stdΩ 1 (EAux m p a) ∧ Ω₁ ≤ EAux m p a ∧ EAux m p a < Ω₂ ∧
    IsPrincipal (· + ·) (EAux m p a) ∧ starLim stdΩ 0 (EAux m p a) ≤ max p a := by
  obtain ⟨hT, hlt, hdom⟩ := EAux_arg_dom m hp ha
  have hh := hAux_props m hp
  refine ⟨TLim.high le_rfl hlt hT, Omega_le_thetaLim stdLadder 1 _,
    thetaLim_lt stdLadder hdom, thetaLim_principal stdLadder 1 _, ?_⟩
  refine (star0_thetaLim1 hT hdom).trans ?_
  refine (starLim_add_le stdLadder (TLim.add (B_mem_T1 (m + 2)) hh.1) (TLim.lowΩ ha)).trans ?_
  refine max_le ?_ ((starLim_le_self stdLadder (TLim.lowΩ ha) ha).trans (le_max_right p a))
  refine (starLim_add_le stdLadder (B_mem_T1 (m + 2)) hh.1).trans ?_
  rw [star0_B, max_eq_right (zero_le (a := _))]
  exact hh.2.2.2.2.trans (le_max_left p a)

private theorem hAux_lt_EAux (m : ℕ) {p a : O} (hp : p < Ω₁) (ha : a < Ω₁) :
    hAux m p < EAux m p a := by
  obtain ⟨_, _, hdom⟩ := EAux_arg_dom m hp ha
  have hh := hAux_props m hp
  have hm := mod_lt_thetaLim stdLadder hdom
  have hrem : (B (m + 2) + hAux m p + a) % Ω₂ = hAux m p + a := by
    rw [add_assoc]
    obtain ⟨q, hq⟩ := Ω₂_dvd_of_principal (B_principal (m + 1)) (Ω₂_le_B (m + 1))
    rw [hq, mul_add_mod_self]
    exact mod_eq_of_lt (stdLadder.principal 2 hh.2.2.1 (ha.trans Ω₁_lt_Ω₂))
  rw [hrem] at hm
  exact le_self_add.trans_lt hm

private theorem EAux_lex_lt (m : ℕ) {p₁ a₁ p₂ a₂ : O} (hp₁ : p₁ < Ω₁) (ha₁ : a₁ < Ω₁)
    (hp₂ : p₂ < Ω₁) (ha₂ : a₂ < Ω₁) (h : p₁ < p₂ ∨ (p₁ = p₂ ∧ a₁ < a₂)) :
    EAux m p₁ a₁ < EAux m p₂ a₂ := by
  obtain ⟨_, _, hd₁⟩ := EAux_arg_dom m hp₁ ha₁
  obtain ⟨_, _, hd₂⟩ := EAux_arg_dom m hp₂ ha₂
  have hh₁ := hAux_props m hp₁
  have hh₂ := hAux_props m hp₂
  have harg : B (m + 2) + hAux m p₁ + a₁ < B (m + 2) + hAux m p₂ + a₂ := by
    rw [add_assoc, add_assoc]
    refine add_lt_add_right ?_ _
    rcases h with h | ⟨rfl, h⟩
    · exact (hh₂.2.2.2.1 (hAux_strictMono m hp₁ hp₂ h) (ha₁.trans_le hh₂.2.1)).trans_le le_self_add
    · exact add_lt_add_right h _
  have hst : starLim stdΩ 1 (B (m + 2) + hAux m p₁ + a₁) ≤ hAux m p₁ := by
    refine (starLim_add_le stdLadder (TLim.add (B_mem_T2 (m + 2)) (TLim_mono_idx (by omega) hh₁.1))
      (TLim.lowΩ (ha₁.trans Ω₁_lt_Ω₂))).trans ?_
    rw [star1_of_lt_Ω₁ ha₁, max_eq_left (zero_le (a := _))]
    refine (starLim_add_le stdLadder (B_mem_T2 (m + 2)) (TLim_mono_idx (by omega) hh₁.1)).trans ?_
    rw [star1_B, max_eq_right (zero_le (a := _))]
    exact starLim_le_self stdLadder (TLim_mono_idx (by omega) hh₁.1) hh₁.2.2.1
  have hle : hAux m p₁ ≤ hAux m p₂ := by
    rcases h with h | ⟨rfl, _⟩
    · exact (hAux_strictMono m hp₁ hp₂ h).le
    · exact le_rfl
  exact thetaLim_lt_of_lt stdLadder hd₁ hd₂ harg ((hst.trans hle).trans_lt (hAux_lt_EAux m hp₂ ha₂))

private theorem EAux_lt_thetaB (m : ℕ) {p a : O} (hp : p < Ω₁) (ha : a < Ω₁) :
    EAux m p a < thetaLim stdΩ 1 (B (m + 3)) := by
  obtain ⟨_, _, hd₁⟩ := EAux_arg_dom m hp ha
  have hd₂ : B (m + 3) < thetaLimSup stdΩ 2 :=
    TLim_dom stdLadder (B_mem_T1 (m + 3)) le_rfl (B_mem_T0 (m + 3)).2
  have hh := hAux_props m hp
  have harg : B (m + 2) + hAux m p + a < B (m + 3) :=
    (B_principal (m + 2)) ((B_principal (m + 2)) (B_lt_succ (m + 2))
      (hh.2.2.1.trans_le (Ω₂_le_B (m + 2))))
      (ha.trans (Ω₁_lt_Ω₂.trans_le (Ω₂_le_B (m + 2))))
  have hst : starLim stdΩ 1 (B (m + 2) + hAux m p + a) ≤ hAux m p := by
    refine (starLim_add_le stdLadder (TLim.add (B_mem_T2 (m + 2)) (TLim_mono_idx (by omega) hh.1))
      (TLim.lowΩ (ha.trans Ω₁_lt_Ω₂))).trans ?_
    rw [star1_of_lt_Ω₁ ha, max_eq_left (zero_le (a := _))]
    refine (starLim_add_le stdLadder (B_mem_T2 (m + 2)) (TLim_mono_idx (by omega) hh.1)).trans ?_
    rw [star1_B, max_eq_right (zero_le (a := _))]
    exact starLim_le_self stdLadder (TLim_mono_idx (by omega) hh.1) hh.2.2.1
  exact thetaLim_lt_of_lt stdLadder hd₁ hd₂ harg
    (hst.trans_lt ((hAux_lt_thetaB m hp).trans (thetaLim_B_lt (by omega))))

/-- Every Cantor-normal-form summand of `x` being `< z` (with `z` additively principal) gives `x < z`. -/
private theorem lt_of_summands_lt {x z : O} (hz : IsPrincipal (· + ·) z) (hz0 : 0 < z)
    (h : ∀ e, Summand e x → ω ^ e < z) : x < z := by
  exact of_summands (· < z) hz0 (fun _ _ ha hb => hz ha hb) x h

/-- If `x` is a subterm of `α < θ₁`, then `x < Φ α` whenever `x < Ω₁`. -/
private theorem lt_Phi_of_sub {α x : O} (hα : α < thetaLimSup stdΩ 1) (hx : x < Ω₁)
    (hsub : Sub stdΩ 1 x α) : x < Φ α := by
  have hTα : TLim stdΩ 1 α := ((lt_thetaLimSup_iff_TLim stdLadder).1 hα).1
  refine lt_of_summands_lt (thetaLim_principal stdLadder 0 α) (thetaLim_pos stdLadder 0 α) fun e he => ?_
  have hlt : ω ^ e < Ω₁ := (summand_le he).trans_lt hx
  have hge : stdΩ 0 ≤ ω ^ e := by
    rw [stdΩ_zero]; exact Order.one_le_iff_pos.mpr (opow_pos _ omega0_pos)
  have hmem : ω ^ e ∈ PSet stdΩ 1 0 α :=
    ⟨Sub.trans (Sub.of_summand he Sub.refl) hsub, isPrincipal_add_omega0_opow e, hge, hlt⟩
  exact (le_starLim stdLadder hTα hmem).trans_lt (starLim_lt_thetaLim stdLadder hα)

/-- If `ω ^ e` is a summand of `a` and `b < ω ^ (e + 1)`? Even simpler: if `ω ^ e` is a summand of `a`
    and `∀ e', Summand e' b → e' ≤ e`, wait: for `a + b` when `b < ω ^ e` or `ω ^ e` is principal and `b < ω ^ (e+1)`: -/
private theorem summand_add_left_of_lt {a b e : O} (h : Summand e a) (hb : b < ω ^ (e + 1)) :
    Summand e (a + b) := by
  have hdiv : ω ^ (e + 1) * (a / ω ^ (e + 1)) + a % ω ^ (e + 1) = a := div_add_mod a (ω ^ (e + 1))
  have hr : a % ω ^ (e + 1) < ω ^ (e + 1) := mod_lt a (opow_ne_zero _ omega0_ne_zero)
  have hmod : (a + b) % ω ^ (e + 1) = a % ω ^ (e + 1) + b := by
    conv_lhs => rw [← hdiv, add_assoc]
    rw [mul_add_mod_self, mod_eq_of_lt (isPrincipal_add_omega0_opow _ hr hb)]
  unfold Summand at h ⊢
  rw [hmod]
  exact h.trans le_self_add

private theorem summand_add_right_of_lt {a b e : O} (h : Summand e b) :
    Summand e (a + b) := by
  have hdiv : ω ^ (e + 1) * (b / ω ^ (e + 1)) + b % ω ^ (e + 1) = b := div_add_mod b (ω ^ (e + 1))
  by_cases h0 : b / ω ^ (e + 1) = 0
  · rw [h0, mul_zero, zero_add] at hdiv
    have hb : b < ω ^ (e + 1) := hdiv ▸ mod_lt b (opow_ne_zero _ omega0_ne_zero)
    have hdiva : ω ^ (e + 1) * (a / ω ^ (e + 1)) + a % ω ^ (e + 1) = a := div_add_mod a (ω ^ (e + 1))
    have hra : a % ω ^ (e + 1) < ω ^ (e + 1) := mod_lt a (opow_ne_zero _ omega0_ne_zero)
    have hmod : (a + b) % ω ^ (e + 1) = a % ω ^ (e + 1) + b := by
      conv_lhs => rw [← hdiva, add_assoc]
      rw [mul_add_mod_self, mod_eq_of_lt (isPrincipal_add_omega0_opow _ hra hb)]
    unfold Summand at h ⊢
    rw [hmod]
    rw [hdiv] at h
    exact h.trans (le_add_self (a := b) (b := a % ω ^ (e + 1)))
  · have hge : ω ^ (e + 1) ≤ b := by
      rw [← hdiv]
      exact (le_mul_of_one_le_right (show (0 : O) ≤ ω ^ (e + 1) from zero_le) (Order.one_le_iff_ne_zero.mpr h0)).trans le_self_add
    have hdiva : ω ^ (e + 1) * (a / ω ^ (e + 1)) + a % ω ^ (e + 1) = a := div_add_mod a (ω ^ (e + 1))
    have hra : a % ω ^ (e + 1) < ω ^ (e + 1) := mod_lt a (opow_ne_zero _ omega0_ne_zero)
    have habs : a % ω ^ (e + 1) + ω ^ (e + 1) = ω ^ (e + 1) :=
      (isPrincipal_add_iff_add_left_eq_self.mp (isPrincipal_add_omega0_opow _)) _ hra
    have habs_b : a % ω ^ (e + 1) + b = b := by
      have hd : ω ^ (e + 1) + (b - ω ^ (e + 1)) = b := Ordinal.add_sub_cancel_of_le hge
      rw [← hd, ← add_assoc, habs]
    have hmod : (a + b) % ω ^ (e + 1) = b % ω ^ (e + 1) := by
      conv_lhs => rw [← hdiva, add_assoc, habs_b]
      exact mul_add_mod_self _ _ _
    unfold Summand at h ⊢
    rwa [hmod]

/-- Invariant on the prefix `Δ` in the induction for `Sec p F a`. -/
private def Good (m : ℕ) (p a Δ : O) : Prop :=
  TLim stdΩ 1 Δ ∧ Δ < Ω₂ ∧ Ω₁ ∣ Δ ∧
    ∀ e, Summand e Δ → EAux m p a ≤ ω ^ e ∨ starLim stdΩ 0 (ω ^ e) = 0

private theorem good_thetaB (m : ℕ) (p a : O) : Good m p a (thetaLim stdΩ 1 (B m)) := by
  have hB := thetaLim_B_mem_T0 m
  refine ⟨TLim_mono_idx (by omega) hB.1, hB.2,
    Ω₁_dvd_of_principal (thetaLim_principal stdLadder 1 _) (Omega_le_thetaLim stdLadder 1 _),
    fun e he => Or.inr ?_⟩
  rw [summand_principal (thetaLim_principal stdLadder 1 _) he]
  exact star0_thetaLim_B m

private theorem good_add_E {m : ℕ} {p a b q y Δ : O} (hg : Good m p a Δ)
    (hp : p < Ω₁) (ha : a < Ω₁) (hb : b < a) (hq : q < p) (hy : y < Ω₁) :
    Good m q y (Δ + EAux m p b) := by
  have hE := EAux_props m hp (hb.trans ha)
  have hlt1 : EAux m q y < EAux m p a := EAux_lex_lt m (hq.trans hp) hy hp ha (Or.inl hq)
  have hlt2 : EAux m q y < EAux m p b := EAux_lex_lt m (hq.trans hp) hy hp (hb.trans ha) (Or.inl hq)
  refine ⟨TLim.add hg.1 hE.1, stdLadder.principal 2 hg.2.1 hE.2.2.1,
    dvd_add hg.2.2.1 (Ω₁_dvd_of_principal hE.2.2.2.1 hE.2.1), fun e he => ?_⟩
  rcases summand_add he with h1 | h2
  · rcases hg.2.2.2 e h1 with hle | h0
    · exact Or.inl (hlt1.le.trans hle)
    · exact Or.inr h0
  · rw [summand_principal hE.2.2.2.1 h2]
    exact Or.inl hlt2.le

private theorem star0_lt_of_good {m : ℕ} {p a t Δ : O} (hg : Good m p a Δ)
    (hp : p < Ω₁) (ha : a < Ω₁) (ht : t < Ω₁) :
    starLim stdΩ 0 Δ < Φ (Δ + EAux m p a + t) := by
  have hE := EAux_props m hp ha
  have hdom : Δ + EAux m p a + t < thetaLimSup stdΩ 1 :=
    (lt_thetaLimSup_iff_TLim stdLadder).2
      ⟨TLim.add (TLim.add hg.1 hE.1) (TLim.lowΩ ht),
       stdLadder.principal 2 (stdLadder.principal 2 hg.2.1 hE.2.2.1) (ht.trans Ω₁_lt_Ω₂)⟩
  rcases starLim_mem stdLadder hg.1 with h0 | hmem
  · rw [h0]; exact thetaLim_pos stdLadder 0 _
  · -- `starLim stdΩ 0 Δ` is a positive subterm of some summand `ω ^ e` of `Δ`.
    have hex : ∃ e, Summand e Δ ∧ Sub stdΩ 1 (starLim stdΩ 0 Δ) (ω ^ e) := by
      have hs := hmem.1
      have hp' := hmem.2.1
      have hne : starLim stdΩ 0 Δ ≠ 0 := ((stdLadder.pos 0).trans_le hmem.2.2.1).ne'
      by_cases hP : IsPrincipal (· + ·) Δ ∧ Δ ≠ 0
      · obtain ⟨e, he⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hP.1).resolve_left hP.2
        dsimp only at he
        exact ⟨e, by rw [← he]; exact summand_opow_self e, by rw [he]; exact hs⟩
      · generalize hy : starLim stdΩ 0 Δ = y at hs hp' hne
        cases hs with
        | refl => exact absurd ⟨hp', hne⟩ hP
        | summand he _ hsub => exact ⟨_, he, hsub⟩
        | @app k ζ _ _ _ => exact absurd ⟨thetaLim_principal stdLadder k ζ, (thetaLim_pos stdLadder k ζ).ne'⟩ hP
    obtain ⟨e, he, hsub⟩ := hex
    rcases hg.2.2.2 e he with hle | hz
    · have hlt_E : EAux m p a + t < ω ^ (e + 1) := by
        have h1 : EAux m p a < ω ^ (e + 1) :=
          hle.trans_lt ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one e))
        have h2 : t < ω ^ (e + 1) :=
          lt_trans (lt_of_lt_of_le ht hE.2.1) h1
        exact isPrincipal_add_omega0_opow _ h1 h2
      have hsum : Summand e (Δ + (EAux m p a + t)) := summand_add_left_of_lt he hlt_E
      rw [← add_assoc] at hsum
      exact (le_starLim stdLadder ((lt_thetaLimSup_iff_TLim stdLadder).1 hdom).1
        ⟨Sub.of_summand hsum hsub, hmem.2⟩).trans_lt (starLim_lt_thetaLim stdLadder hdom)
    · have hle0 : starLim stdΩ 0 Δ ≤ starLim stdΩ 0 (ω ^ e) :=
        le_starLim stdLadder (TLim_summand stdLadder hg.1 e he) ⟨hsub, hmem.2⟩
      rw [hz] at hle0
      exact absurd (nonpos_iff_eq_zero.mp hle0) ((stdLadder.pos 0).trans_le hmem.2.2.1).ne'

private theorem Phi_add_strictMono {Γ : O} (hT : TLim stdΩ 1 Γ) (hΓ : Γ < Ω₂) (hdiv : Ω₁ ∣ Γ) :
    ∀ {t₁ t₂ : O}, t₁ < Ω₁ → t₂ < Ω₁ → t₁ < t₂ → Φ (Γ + t₁) < Φ (Γ + t₂) := by
  intro t₁ t₂ ht₁ ht₂ hlt
  have hd₁ : Γ + t₁ < thetaLimSup stdΩ 1 :=
    (lt_thetaLimSup_iff_TLim stdLadder).2
      ⟨TLim.add hT (TLim.lowΩ ht₁), stdLadder.principal 2 hΓ (ht₁.trans Ω₁_lt_Ω₂)⟩
  have hd₂ : Γ + t₂ < thetaLimSup stdΩ 1 :=
    (lt_thetaLimSup_iff_TLim stdLadder).2
      ⟨TLim.add hT (TLim.lowΩ ht₂), stdLadder.principal 2 hΓ (ht₂.trans Ω₁_lt_Ω₂)⟩
  -- Wait: `starLim stdΩ 0 Γ` might be non-zero, so we prove `starLim stdΩ 0 Γ < Φ (Γ + t₂)` directly!
  have hstΓ : starLim stdΩ 0 Γ < Φ (Γ + t₂) := by
    have hle : starLim stdΩ 0 Γ ≤ starLim stdΩ 0 (Γ + t₂) := by
      refine starLim_le_of_summands stdLadder ((lt_thetaLimSup_iff_TLim stdLadder).1 hd₂).1 fun e he => ?_
      have hge : Ω₁ ≤ ω ^ e := by
        by_contra hlt'
        push Not at hlt'
        have hdvd : ω ^ (e + 1) ∣ Ω₁ := by
          obtain ⟨o, ho⟩ := Ladder.eq_opow stdLadder 1
          rw [← ho] at hlt' ⊢
          have heo : e < o := (opow_lt_opow_iff_right one_lt_omega0).1 hlt'
          exact ⟨ω ^ (o - (e + 1)), by rw [← opow_add, Ordinal.add_sub_cancel_of_le (Order.add_one_le_of_lt heo)]⟩
        have hdvdΓ : ω ^ (e + 1) ∣ Γ := dvd_trans hdvd hdiv
        unfold Summand at he
        rw [dvd_iff_mod_eq_zero.1 hdvdΓ] at he
        exact absurd he (not_le.mpr (opow_pos _ omega0_pos))
      have ht₂' : t₂ < ω ^ (e + 1) :=
        lt_trans (lt_of_lt_of_le ht₂ hge) ((opow_lt_opow_iff_right one_lt_omega0).2 (lt_add_one e))
      exact summand_add_left_of_lt he ht₂'
    exact hle.trans_lt (starLim_lt_thetaLim stdLadder hd₂)
  have hst : starLim stdΩ 0 (Γ + t₁) < Φ (Γ + t₂) := by
    refine (starLim_add_le stdLadder hT (TLim.lowΩ ht₁)).trans_lt (max_lt hstΓ ?_)
    have hm : (Γ + t₂) % Ω₁ < Φ (Γ + t₂) := mod_lt_thetaLim stdLadder hd₂
    obtain ⟨q, hq⟩ := hdiv
    have hrem : (Γ + t₂) % Ω₁ = t₂ := by rw [hq, mul_add_mod_self, mod_eq_of_lt ht₂]
    rw [hrem] at hm
    exact (starLim_le_self stdLadder (TLim.lowΩ ht₁) ht₁).trans_lt (hlt.trans hm)
  exact thetaLim_lt_of_lt stdLadder hd₁ hd₂ (add_lt_add_right hlt _) hst

private theorem Phi_isSuccLimit {α : O} (hα : α < thetaLimSup stdΩ 1) (hge : Ω₁ ≤ α) :
    Order.IsSuccLimit (Φ α) := by
  have heps := (thetaLim_epsilon_iff stdLadder hα).2 hge
  have hP := thetaLim_principal stdLadder 0 α
  have h1 : (1 : O) < Φ α := by simpa [stdΩ_zero] using heps.2
  exact ⟨fun hmin => (zero_lt_one.trans h1).not_ge (hmin (zero_le (a := _))),
    Order.isSuccPrelimit_iff_succ_lt.mpr fun x hx => by
      rw [Order.succ_eq_add_one]; exact hP hx h1⟩

private theorem sec_le_Phi (m : ℕ) :
    ∀ (p a : O), p < Ω₁ → a < Ω₁ →
      ∀ (F : O → O), IsNormal F → 0 < F 0 →
        ∀ (Δ : O), Good m p a Δ → (∀ t < Ω₁, F t ≤ Φ (Δ + t)) →
          ∀ t < Ω₁, Sec p F a t ≤ Φ (Δ + EAux m p a + t) := by
  intro p
  induction p using WellFoundedLT.induction with
  | ind p ihp =>
    intro a
    induction a using WellFoundedLT.induction with
    | ind a iha =>
      intro hp ha F hFn hFp Δ hg hF
      have hE := EAux_props m hp ha
      have hT_DE : TLim stdΩ 1 (Δ + EAux m p a) := TLim.add hg.1 hE.1
      have hlt_DE : Δ + EAux m p a < Ω₂ := stdLadder.principal 2 hg.2.1 hE.2.2.1
      have hdiv_DE : Ω₁ ∣ Δ + EAux m p a :=
        dvd_add hg.2.2.1 (Ω₁_dvd_of_principal hE.2.2.2.1 hE.2.1)
      have hmono : ∀ {t₁ t₂ : O}, t₁ < Ω₁ → t₂ < Ω₁ → t₁ < t₂ →
          Φ (Δ + EAux m p a + t₁) < Φ (Δ + EAux m p a + t₂) :=
        Phi_add_strictMono hT_DE hlt_DE hdiv_DE
      rcases eq_or_ne a 0 with rfl | ha0
      · intro t ht
        rw [sec_zero_coef]
        have hd₁ : Δ + t < thetaLimSup stdΩ 1 :=
          (lt_thetaLimSup_iff_TLim stdLadder).2
            ⟨TLim.add hg.1 (TLim.lowΩ ht), stdLadder.principal 2 hg.2.1 (ht.trans Ω₁_lt_Ω₂)⟩
        have hd₂ : Δ + EAux m p 0 + t < thetaLimSup stdΩ 1 :=
          (lt_thetaLimSup_iff_TLim stdLadder).2
            ⟨TLim.add hT_DE (TLim.lowΩ ht), stdLadder.principal 2 hlt_DE (ht.trans Ω₁_lt_Ω₂)⟩
        have hlt_arg : Δ + t < Δ + EAux m p 0 + t := by
          rw [add_assoc]
          exact add_lt_add_right ((ht.trans_le hE.2.1).trans_le le_self_add) _
        have hst : starLim stdΩ 0 (Δ + t) < Φ (Δ + EAux m p 0 + t) := by
          refine (starLim_add_le stdLadder hg.1 (TLim.lowΩ ht)).trans_lt
            (max_lt (star0_lt_of_good hg hp ha ht) ?_)
          have hm : (Δ + EAux m p 0 + t) % Ω₁ < Φ (Δ + EAux m p 0 + t) := mod_lt_thetaLim stdLadder hd₂
          obtain ⟨q, hq⟩ := hdiv_DE
          have hrem : (Δ + EAux m p 0 + t) % Ω₁ = t := by rw [hq, mul_add_mod_self, mod_eq_of_lt ht]
          rw [hrem] at hm
          exact (starLim_le_self stdLadder (TLim.lowΩ ht) ht).trans_lt hm
        exact (hF t ht).trans (thetaLim_lt_of_lt stdLadder hd₁ hd₂ hlt_arg hst).le
      · -- `a ≠ 0`: show every `Φ (Δ + EAux m p a + t)` (`t < Ω₁`) lies in `Set.range (Sec p F a)`.
        have hmem_range : ∀ t < Ω₁, Φ (Δ + EAux m p a + t) ∈ Set.range (Sec p F a) := by
          intro t ht
          set z := Φ (Δ + EAux m p a + t)
          have hdom : Δ + EAux m p a + t < thetaLimSup stdΩ 1 :=
            (lt_thetaLimSup_iff_TLim stdLadder).2
              ⟨TLim.add hT_DE (TLim.lowΩ ht), stdLadder.principal 2 hlt_DE (ht.trans Ω₁_lt_Ω₂)⟩
          have hz_Ω₁ : z < Ω₁ := thetaLim_lt stdLadder hdom
          have hz_lim : Order.IsSuccLimit z :=
            Phi_isSuccLimit hdom ((hE.2.1.trans le_add_self).trans le_self_add)
          have hsub_E : Sub stdΩ 1 (EAux m p a) (Δ + EAux m p a + t) := by
            obtain ⟨e, he⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hE.2.2.2.1).resolve_left
              (Ω₁_pos.trans_le hE.2.1).ne'
            dsimp only at he
            have hs1 : Summand e (Δ + EAux m p a) := by
              refine summand_add_right_of_lt ?_
              rw [← he]; exact summand_opow_self e
            have ht' : t < ω ^ (e + 1) := by
              rw [opow_add, opow_one, he]
              exact (ht.trans_le hE.2.1).trans (lt_mul_of_one_lt_right (Ω₁_pos.trans_le hE.2.1) one_lt_omega0)
            exact Sub.of_summand (summand_add_left_of_lt hs1 ht') (he ▸ Sub.refl)
          have harg_dom := (EAux_arg_dom m hp ha).2.2
          have hh_dom : B (m + 1) + p < thetaLimSup stdΩ 2 :=
            TLim_dom stdLadder (TLim.add (B_mem_T1 (m + 1)) (TLim.lowΩ hp)) le_rfl
              (stdLadder.principal 3 (B_mem_T0 (m + 1)).2 (hp.trans (Ω₁_lt_Ω₂.trans Ω₂_lt_Ω₃)))
          have hp_lt_z : p < z := by
            refine lt_of_summands_lt (thetaLim_principal stdLadder 0 _) (thetaLim_pos stdLadder 0 _) fun e he => ?_
            have hsub1 : Sub stdΩ 1 (ω ^ e) (B (m + 1) + p) :=
              Sub.of_summand (summand_add_right_of_lt he) Sub.refl
            have hsub2 : Sub stdΩ 1 (ω ^ e) (hAux m p) :=
              Sub.app le_rfl hh_dom hsub1
            have hsub3 : Sub stdΩ 1 (ω ^ e) (B (m + 2) + hAux m p + a) := by
              have hh := hAux_props m hp
              obtain ⟨eh, heh⟩ := (isPrincipal_add_iff_zero_or_omega0_opow.1 hh.2.2.2.1).resolve_left
                (Ω₁_pos.trans_le hh.2.1).ne'
              dsimp only at heh
              have hs1 : Summand eh (B (m + 2) + hAux m p) :=
                summand_add_right_of_lt (by rw [← heh]; exact summand_opow_self eh)
              have ha' : a < ω ^ (eh + 1) := by
                rw [opow_add, opow_one, heh]
                exact (ha.trans_le hh.2.1).trans (lt_mul_of_one_lt_right (Ω₁_pos.trans_le hh.2.1) one_lt_omega0)
              exact Sub.of_summand (summand_add_left_of_lt hs1 ha') (heh ▸ hsub2)
            exact lt_Phi_of_sub hdom ((summand_le he).trans_lt hp)
              (Sub.trans (Sub.app le_rfl harg_dom hsub3) hsub_E)
          have ha_lt_z : a < z := by
            refine lt_of_summands_lt (thetaLim_principal stdLadder 0 _) (thetaLim_pos stdLadder 0 _) fun e he => ?_
            have hsub1 : Sub stdΩ 1 (ω ^ e) (B (m + 2) + hAux m p + a) :=
              Sub.of_summand (summand_add_right_of_lt he) Sub.refl
            exact lt_Phi_of_sub hdom ((summand_le he).trans_lt ha)
              (Sub.trans (Sub.app le_rfl harg_dom hsub1) hsub_E)
          rw [mem_range_sec p hFn hFp ha0]
          intro b hb
          have hb_Ω₁ : b < Ω₁ := hb.trans ha
          have hb_z : b < z := hb.trans ha_lt_z
          have hg_b : Good m p b Δ := by
            have hEb_lt : EAux m p b < EAux m p a := EAux_lex_lt m hp hb_Ω₁ hp ha (Or.inr ⟨rfl, hb⟩)
            exact ⟨hg.1, hg.2.1, hg.2.2.1, fun e he => (hg.2.2.2 e he).imp (hEb_lt.le.trans ·) id⟩
          have hFb : ∀ y < Ω₁, Sec p F b y ≤ Φ (Δ + EAux m p b + y) :=
            iha b hb hp hb_Ω₁ F hFn hFp Δ hg_b hF
          have hFix1 : Sec p F b z = z := by
            have hbn := sec_normal p hFn hFp b
            refine le_antisymm ?_ hbn.strictMono.le_apply
            rw [hbn.apply_of_isSuccLimit hz_lim]
            refine Ordinal.iSup_le fun ⟨y, hy⟩ => ?_
            have hy_Ω₁ : y < Ω₁ := hy.trans hz_Ω₁
            refine (hFb y hy_Ω₁).trans ?_
            have hEb := EAux_props m hp hb_Ω₁
            have hdom_y : Δ + EAux m p b + y < thetaLimSup stdΩ 1 :=
              (lt_thetaLimSup_iff_TLim stdLadder).2
                ⟨TLim.add (TLim.add hg.1 hEb.1) (TLim.lowΩ hy_Ω₁),
                 stdLadder.principal 2 (stdLadder.principal 2 hg.2.1 hEb.2.2.1) (hy_Ω₁.trans Ω₁_lt_Ω₂)⟩
            have harg_lt : Δ + EAux m p b + y < Δ + EAux m p a + t := by
              rw [add_assoc, add_assoc]
              refine add_lt_add_right ?_ _
              have hlt1 : EAux m p b < EAux m p a := EAux_lex_lt m hp hb_Ω₁ hp ha (Or.inr ⟨rfl, hb⟩)
              exact (hE.2.2.2.1 hlt1 (hy_Ω₁.trans_le hE.2.1)).trans_le le_self_add
            have hst : starLim stdΩ 0 (Δ + EAux m p b + y) < z := by
              refine (starLim_add_le stdLadder (TLim.add hg.1 hEb.1) (TLim.lowΩ hy_Ω₁)).trans_lt
                (max_lt ?_ ((starLim_le_self stdLadder (TLim.lowΩ hy_Ω₁) hy_Ω₁).trans_lt hy))
              refine (starLim_add_le stdLadder hg.1 hEb.1).trans_lt
                (max_lt (star0_lt_of_good hg hp ha ht) ?_)
              exact hEb.2.2.2.2.trans_lt (max_lt hp_lt_z hb_z)
            exact (thetaLim_lt_of_lt stdLadder hdom_y hdom harg_lt hst).le
          refine ⟨hFix1, fun q hq => ?_⟩
          have hq_Ω₁ : q < Ω₁ := hq.trans hp
          have hq_z : q < z := hq.trans hp_lt_z
          have hdn := diag_normal q (sec_normal p hFn hFp b) (sec_pos p hFn hFp b)
          refine le_antisymm ?_ hdn.strictMono.le_apply
          rw [hdn.apply_of_isSuccLimit hz_lim]
          refine Ordinal.iSup_le fun ⟨y, hy⟩ => ?_
          have hy_Ω₁ : y < Ω₁ := hy.trans hz_Ω₁
          change Sec q (Sec p F b) y 0 ≤ z
          have hg' : Good m q y (Δ + EAux m p b) := good_add_E hg hp ha hb hq hy_Ω₁
          have hsec_q := ihp q hq y hq_Ω₁ hy_Ω₁ (Sec p F b) (sec_normal p hFn hFp b)
            (sec_pos p hFn hFp b) (Δ + EAux m p b) hg' hFb 0 Ω₁_pos
          rw [add_zero] at hsec_q
          refine hsec_q.trans ?_
          have hEb := EAux_props m hp hb_Ω₁
          have hEq := EAux_props m hq_Ω₁ hy_Ω₁
          have hdom_q : Δ + EAux m p b + EAux m q y < thetaLimSup stdΩ 1 :=
            (lt_thetaLimSup_iff_TLim stdLadder).2
              ⟨TLim.add (TLim.add hg.1 hEb.1) hEq.1,
               stdLadder.principal 2 (stdLadder.principal 2 hg.2.1 hEb.2.2.1) hEq.2.2.1⟩
          have harg_lt : Δ + EAux m p b + EAux m q y < Δ + EAux m p a + t := by
            rw [add_assoc, add_assoc]
            refine add_lt_add_right ?_ _
            have hlt1 : EAux m p b < EAux m p a := EAux_lex_lt m hp hb_Ω₁ hp ha (Or.inr ⟨rfl, hb⟩)
            have hlt2 : EAux m q y < EAux m p a := EAux_lex_lt m hq_Ω₁ hy_Ω₁ hp ha (Or.inl hq)
            exact (hE.2.2.2.1 hlt1 hlt2).trans_le le_self_add
          have hst : starLim stdΩ 0 (Δ + EAux m p b + EAux m q y) < z := by
            refine (starLim_add_le stdLadder (TLim.add hg.1 hEb.1) hEq.1).trans_lt
              (max_lt ?_ (hEq.2.2.2.2.trans_lt (max_lt hq_z hy)))
            refine (starLim_add_le stdLadder hg.1 hEb.1).trans_lt
              (max_lt (star0_lt_of_good hg hp ha ht) ?_)
            exact hEb.2.2.2.2.trans_lt (max_lt hp_lt_z hb_z)
          exact (thetaLim_lt_of_lt stdLadder hdom_q hdom harg_lt hst).le
        -- From `hmem_range` and `hmono`, induction on `t < Ω₁` gives `Sec p F a t ≤ Φ (Δ + EAux m p a + t)`.
        intro t
        induction t using WellFoundedLT.induction with
        | ind t iht =>
          intro ht
          have hsn := sec_normal p hFn hFp a
          obtain ⟨u, hu⟩ := hmem_range t ht
          rw [← hu]
          refine hsn.monotone (le_of_forall_lt fun s hs => ?_)
          exact hsn.strictMono.lt_iff_lt.mp
            ((iht s hs (hs.trans ht)).trans_lt (hu ▸ hmono (hs.trans ht) ht hs))

private theorem largeOn_le_Phi {F : O → O} (hFn : IsNormal F) (hFe : EpsilonRange F)
    (hln : IsNormal (largeOn F))
    (m : ℕ) (hF : ∀ t < Ω₁, F t ≤ Φ (thetaLim stdΩ 1 (B m) + t)) :
    ∀ t < Ω₁, largeOn F t ≤ Φ (thetaLim stdΩ 1 (B (m + 3)) + t) := by
  have hBm := thetaLim_B_mem_T0 m
  have hB3 := thetaLim_B_mem_T0 (m + 3)
  have hT3 : TLim stdΩ 1 (thetaLim stdΩ 1 (B (m + 3))) := TLim_mono_idx (by omega) hB3.1
  have hdiv3 : Ω₁ ∣ thetaLim stdΩ 1 (B (m + 3)) :=
    Ω₁_dvd_of_principal (thetaLim_principal stdLadder 1 _) (Omega_le_thetaLim stdLadder 1 _)
  have hmono : ∀ {t₁ t₂ : O}, t₁ < Ω₁ → t₂ < Ω₁ → t₁ < t₂ →
      Φ (thetaLim stdΩ 1 (B (m + 3)) + t₁) < Φ (thetaLim stdΩ 1 (B (m + 3)) + t₂) :=
    Phi_add_strictMono hT3 hB3.2 hdiv3
  have hmem : ∀ t < Ω₁, Φ (thetaLim stdΩ 1 (B (m + 3)) + t) ∈ Set.range (largeOn F) := by
    intro t ht
    set z := Φ (thetaLim stdΩ 1 (B (m + 3)) + t)
    have hdom : thetaLim stdΩ 1 (B (m + 3)) + t < thetaLimSup stdΩ 1 :=
      (lt_thetaLimSup_iff_TLim stdLadder).2
        ⟨TLim.add hT3 (TLim.lowΩ ht), stdLadder.principal 2 hB3.2 (ht.trans Ω₁_lt_Ω₂)⟩
    have hz_Ω₁ : z < Ω₁ := thetaLim_lt stdLadder hdom
    have hz_lim : Order.IsSuccLimit z :=
      Phi_isSuccLimit hdom ((Omega_le_thetaLim stdLadder 1 _).trans le_self_add)
    rw [large_mem hFn hFe]
    refine ⟨?_, fun p hp => ?_⟩
    · refine le_antisymm ?_ hFn.strictMono.le_apply
      rw [hFn.apply_of_isSuccLimit hz_lim]
      refine Ordinal.iSup_le fun ⟨y, hy⟩ => ?_
      have hy_Ω₁ : y < Ω₁ := hy.trans hz_Ω₁
      refine (hF y hy_Ω₁).trans ?_
      have hdom_y : thetaLim stdΩ 1 (B m) + y < thetaLimSup stdΩ 1 :=
        (lt_thetaLimSup_iff_TLim stdLadder).2
          ⟨TLim.add (TLim_mono_idx (by omega) hBm.1) (TLim.lowΩ hy_Ω₁),
           stdLadder.principal 2 hBm.2 (hy_Ω₁.trans Ω₁_lt_Ω₂)⟩
      have harg : thetaLim stdΩ 1 (B m) + y < thetaLim stdΩ 1 (B (m + 3)) + t :=
        ((thetaLim_principal stdLadder 1 _ (thetaLim_B_lt (by omega))
          (hy_Ω₁.trans_le (Omega_le_thetaLim stdLadder 1 _)))).trans_le le_self_add
      have hst : starLim stdΩ 0 (thetaLim stdΩ 1 (B m) + y) < z := by
        refine (starLim_add_le stdLadder (TLim_mono_idx (by omega) hBm.1) (TLim.lowΩ hy_Ω₁)).trans_lt ?_
        rw [star0_thetaLim_B, max_eq_right (zero_le (a := _))]
        exact (starLim_le_self stdLadder (TLim.lowΩ hy_Ω₁) hy_Ω₁).trans_lt hy
      exact (thetaLim_lt_of_lt stdLadder hdom_y hdom harg hst).le
    · have hp_Ω₁ : p < Ω₁ := hp.trans hz_Ω₁
      have hdn := diag_normal p hFn (hFe.pos 0)
      refine le_antisymm ?_ hdn.strictMono.le_apply
      rw [hdn.apply_of_isSuccLimit hz_lim]
      refine Ordinal.iSup_le fun ⟨y, hy⟩ => ?_
      have hy_Ω₁ : y < Ω₁ := hy.trans hz_Ω₁
      change Sec p F y 0 ≤ z
      have hsec := sec_le_Phi m p y hp_Ω₁ hy_Ω₁ F hFn (hFe.pos 0)
        (thetaLim stdΩ 1 (B m)) (good_thetaB m p y) hF 0 Ω₁_pos
      rw [add_zero] at hsec
      refine hsec.trans ?_
      have hE := EAux_props m hp_Ω₁ hy_Ω₁
      have hdom_e : thetaLim stdΩ 1 (B m) + EAux m p y < thetaLimSup stdΩ 1 :=
        (lt_thetaLimSup_iff_TLim stdLadder).2
          ⟨TLim.add (TLim_mono_idx (by omega) hBm.1) hE.1, stdLadder.principal 2 hBm.2 hE.2.2.1⟩
      have harg : thetaLim stdΩ 1 (B m) + EAux m p y < thetaLim stdΩ 1 (B (m + 3)) + t :=
        (thetaLim_principal stdLadder 1 _ (thetaLim_B_lt (by omega))
          (EAux_lt_thetaB m hp_Ω₁ hy_Ω₁)).trans_le le_self_add
      have hst : starLim stdΩ 0 (thetaLim stdΩ 1 (B m) + EAux m p y) < z := by
        refine (starLim_add_le stdLadder (TLim_mono_idx (by omega) hBm.1) hE.1).trans_lt ?_
        rw [star0_thetaLim_B, max_eq_right (zero_le (a := _))]
        exact hE.2.2.2.2.trans_lt (max_lt hp hy)
      exact (thetaLim_lt_of_lt stdLadder hdom_e hdom harg hst).le
  intro t
  induction t using WellFoundedLT.induction with
  | ind t iht =>
    intro ht
    obtain ⟨u, hu⟩ := hmem t ht
    rw [← hu]
    refine hln.monotone (le_of_forall_lt fun s hs => ?_)
    exact hln.strictMono.lt_iff_lt.mp
      ((iht s hs (hs.trans ht)).trans_lt (hu ▸ hmono (hs.trans ht) ht hs))

private theorem eps_le_Phi_B0 : ∀ t < Ω₁, ε_ t ≤ Φ (thetaLim stdΩ 1 (B 0) + t) := by
  have hB0 := thetaLim_B_mem_T0 0
  have hT0 : TLim stdΩ 1 (thetaLim stdΩ 1 (B 0)) := TLim_mono_idx (by omega) hB0.1
  have hdiv0 : Ω₁ ∣ thetaLim stdΩ 1 (B 0) :=
    Ω₁_dvd_of_principal (thetaLim_principal stdLadder 1 _) (Omega_le_thetaLim stdLadder 1 _)
  have hmono : ∀ {t₁ t₂ : O}, t₁ < Ω₁ → t₂ < Ω₁ → t₁ < t₂ →
      Φ (thetaLim stdΩ 1 (B 0) + t₁) < Φ (thetaLim stdΩ 1 (B 0) + t₂) :=
    Phi_add_strictMono hT0 hB0.2 hdiv0
  intro t
  induction t using WellFoundedLT.induction with
  | ind t iht =>
    intro ht
    have hdom : thetaLim stdΩ 1 (B 0) + t < thetaLimSup stdΩ 1 :=
      (lt_thetaLimSup_iff_TLim stdLadder).2
        ⟨TLim.add hT0 (TLim.lowΩ ht), stdLadder.principal 2 hB0.2 (ht.trans Ω₁_lt_Ω₂)⟩
    have heps : ω ^ Φ (thetaLim stdΩ 1 (B 0) + t) = Φ (thetaLim stdΩ 1 (B 0) + t) :=
      ((thetaLim_epsilon_iff stdLadder hdom).2 ((Omega_le_thetaLim stdLadder 1 _).trans le_self_add)).1
    obtain ⟨u, hu⟩ : ∃ u, ε_ u = Φ (thetaLim stdΩ 1 (B 0) + t) := by
      have hm : Φ (thetaLim stdΩ 1 (B 0) + t) ∈ Set.range εF := by
        rw [show εF = deriv (fun x : O => ω ^ x) from funext epsilon_eq_deriv,
          mem_range_deriv (isNormal_opow one_lt_omega0)]
        exact heps
      exact hm
    rw [← hu]
    refine epsilon_jump.normal.monotone (le_of_forall_lt fun s hs => ?_)
    exact epsilon_jump.normal.strictMono.lt_iff_lt.mp
      ((iht s hs (hs.trans ht)).trans_lt (hu ▸ hmono (hs.trans ht) ht hs))

private theorem stage_le_Phi : ∀ n : ℕ, ∀ t < Ω₁,
    stage εF n t ≤ Φ (thetaLim stdΩ 1 (B (3 * n)) + t)
  | 0 => eps_le_Phi_B0
  | n + 1 => by
    have j := support epsilon_jump n
    have ih := stage_le_Phi n
    rw [show 3 * (n + 1) = 3 * n + 3 by omega, stage_succ]
    exact largeOn_le_Phi j.normal j.eps j.large.normal (3 * n) ih

/-- Every stage `stage εF n` maps ordinals below `coreBound` strictly below `coreBound`. -/
theorem stage_lt_coreBound (n : ℕ) {t : O} (ht : t < coreBound) :
    stage εF n t < coreBound := by
  rw [C_eq_W] at ht ⊢
  have ht_Ω₁ : t < Ω₁ := ht.trans (oneInf_lt stdLadder)
  have ht_T0 : TLim stdΩ 0 t := (TLim_zero_iff_lt_oneInf stdLadder ht_Ω₁).2 ht
  have hBn := thetaLim_B_mem_T0 (3 * n)
  have hargT : TLim stdΩ 0 (thetaLim stdΩ 1 (B (3 * n)) + t) := TLim.add hBn.1 ht_T0
  have hargLt : thetaLim stdΩ 1 (B (3 * n)) + t < Ω₂ :=
    stdLadder.principal 2 hBn.2 (ht_Ω₁.trans Ω₁_lt_Ω₂)
  have hdom : thetaLim stdΩ 1 (B (3 * n)) + t < thetaLimSup stdΩ 1 :=
    TLim_dom stdLadder hargT le_rfl hargLt
  have hPhi_T0 : TLim stdΩ 0 (Φ (thetaLim stdΩ 1 (B (3 * n)) + t)) :=
    TLim.high le_rfl hargLt hargT
  have hPhi_lt : Φ (thetaLim stdΩ 1 (B (3 * n)) + t) < oneInf stdΩ :=
    (TLim_zero_iff_lt_oneInf stdLadder (thetaLim_lt stdLadder hdom)).1 hPhi_T0
  exact (stage_le_Phi n t ht_Ω₁).trans_lt hPhi_lt

/-- **Core closure under every stage**: `stage εF n coreBound = coreBound` for all `n : ℕ`. -/
theorem core_stage (n : ℕ) : stage εF n coreBound = coreBound := by
  have j := support epsilon_jump n
  have hlim : Order.IsSuccLimit (coreBound : O) := by
    have hP : IsPrincipal (· + ·) (coreBound : O) := by
      rw [← core_power]; exact isPrincipal_add_omega0_opow _
    have h1 : (1 : O) < coreBound := one_lt_omega0.trans_le (epsilon_ge core_power)
    exact ⟨fun hmin => (zero_lt_one.trans h1).not_ge (hmin (zero_le (a := _))),
      Order.isSuccPrelimit_iff_succ_lt.mpr fun x hx => by
        rw [Order.succ_eq_add_one]; exact hP hx h1⟩
  refine le_antisymm ?_ j.normal.strictMono.le_apply
  rw [j.normal.apply_of_isSuccLimit hlim]
  exact Ordinal.iSup_le fun ⟨t, ht⟩ => (stage_lt_coreBound n ht).le

/-- **Core diagonal closure**: for every stage `n` and every `p < coreBound`,
    `Diag p (stage εF n) coreBound = coreBound`. -/
theorem core_diag (n : ℕ) {p : O} (hp : p < coreBound) :
    Diag p (stage εF n) coreBound = coreBound := by
  have j := support epsilon_jump n
  have hmem : (coreBound : O) ∈ Set.range (largeOn (stage εF n)) := by
    rw [← stage_succ]; exact ⟨coreBound, core_stage (n + 1)⟩
  exact ((large_mem j.normal j.eps).mp hmem).2 p hp

/-- Every inscribed-step point with `p, q, c < coreBound` stays strictly below `coreBound`. -/
theorem core_point (n : ℕ) {p q c : O} (hp : p < coreBound) (hq : q < coreBound)
    (hc : c < coreBound) : sectionAfter (stage εF n) p q c < coreBound := by
  have j := support epsilon_jump n
  exact ((sectionAfter_cmp_of_diag j.normal j.eps hp (core_diag n hp) (b := q) (c := c)).2.2 hq).1 hc

end CoreClosure

/-! ## Section 2: Low-part normal-form terms (`LAt`, `LTm`), exact comparison, and uniqueness -/

section LowPartTerms

/- Atoms (`LAt`) and Cantor-normal-form terms (`LTm`) allowing arbitrary low-part (`< coreBound`)
   and non-epsilon (`ω^e`) position `p` and coefficient `q` in inscribed-step closings `.mv i p q c`. -/
mutual
inductive LAt : Type where
  | sd : LAt
  | ix : LTm → LAt
  | mv : ℕ → LTm → LTm → LTm → LAt
deriving DecidableEq, Repr

inductive LTm : Type where
  | z : LTm
  | pw : LTm → LTm → LTm
  | «at» : LAt → LTm → LTm
deriving DecidableEq, Repr
end

mutual
noncomputable def LAt.val : LAt → O
  | .sd => coreBound
  | .ix c => ε_ c.val
  | .mv i p q c => sectionAfter (stage εF i) p.val q.val c.val

noncomputable def LTm.val : LTm → O
  | .z => 0
  | .pw e r => (ω : O) ^ e.val + r.val
  | .at a r => a.val + r.val
end

mutual
/-- Normal form for `LAt`/`LTm`. Unlike `RoadCrossRoot.Wqo.At.Nf`, `mv i p q c` drops
    `coreBound ≤ p.val` and allows `p` and `q` to be arbitrary normal `LTm` (requiring only `0 < q.val`). -/
def LAt.Nf : LAt → Prop
  | .sd => True
  | .ix c => c.Nf ∧ ε_ c.val ≠ c.val
  | .mv i p q c =>
      p.Nf ∧ q.Nf ∧ c.Nf ∧ 0 < q.val ∧
      q.val < sectionAfter (stage εF i) p.val q.val c.val ∧
      c.val < sectionAfter (stage εF i) p.val q.val c.val

def LTm.Nf : LTm → Prop
  | .z => True
  | .pw e r => e.Nf ∧ r.Nf ∧ r.val < (ω : O) ^ (e.val + 1) ∧ (ω : O) ^ e.val ≠ e.val
  | .at a r => a.Nf ∧ r.Nf ∧ r.val < (ω : O) ^ (a.val + 1)
end

mutual
def LAt.wt : LAt → ℕ
  | .sd => 1
  | .ix c => 1 + c.wt
  | .mv _ p q c => 1 + p.wt + q.wt + c.wt

def LTm.wt : LTm → ℕ
  | .z => 0
  | .pw e r => 1 + e.wt + r.wt
  | .at a r => 1 + a.wt + r.wt
end

theorem LAt.val_eps : ∀ a : LAt, (ω : O) ^ a.val = a.val
  | .sd => by rw [LAt.val]; exact core_power
  | .ix c => by rw [LAt.val]; exact eps_fix _
  | .mv i p q c => by
    have j := support epsilon_jump i
    rw [LAt.val]
    exact j.eps.atLevel j.normal _ _ _

theorem LAt.val_pos (a : LAt) : 0 < a.val := by
  refine pos_iff_ne_zero.mpr fun h => ?_
  have := a.val_eps
  rw [h, opow_zero] at this
  exact one_ne_zero this

theorem LAt.one_lt (a : LAt) : 1 < a.val := by
  refine lt_of_le_of_ne (Order.one_le_iff_pos.mpr a.val_pos) fun h => ?_
  have := a.val_eps
  rw [← h, opow_one] at this
  exact one_lt_omega0.ne' this

theorem LAt.ix_fix (c : LTm) : (LAt.ix c).val = ε_ c.val := by rw [LAt.val]

theorem LAt.mv_mem (i : ℕ) (p q c : LTm) :
    (LAt.mv i p q c).val ∈ Set.range (level p.val (stage εF i) q.val) := by
  have j := support epsilon_jump i
  rw [LAt.val]
  exact ((section_tail j.normal j.eps _ _ _).mp ⟨c.val, rfl⟩).2

theorem LAt.mv_gt (i : ℕ) (p q c : LTm) : p.val < (LAt.mv i p q c).val := by
  have j := support epsilon_jump i
  rw [LAt.val]
  exact ((section_tail j.normal j.eps _ _ _).mp ⟨c.val, rfl⟩).1

theorem LAt.sd_fix : ε_ LAt.sd.val = LAt.sd.val := by rw [LAt.val]; exact core_stage 0

theorem LAt.mv_fix {i : ℕ} {p q c : LTm} (hq : 0 < q.val) :
    ε_ (LAt.mv i p q c).val = (LAt.mv i p q c).val :=
  Wide.point_fix hq (LAt.one_lt _) (LAt.mv_mem i p q c)

theorem LTm.val_eq_zero {t : LTm} (h : t.val = 0) : t = .z := by
  cases t with
  | z => rfl
  | pw e r =>
    rw [LTm.val] at h
    exact absurd h (ne_of_gt (lt_of_lt_of_le (opow_pos _ omega0_pos) le_self_add))
  | «at» a r =>
    rw [LTm.val] at h
    exact absurd h (ne_of_gt (lt_of_lt_of_le a.val_pos le_self_add))

theorem LTm.pos_of {t : LTm} (h : t ≠ .z) : 0 < t.val :=
  pos_iff_ne_zero.mpr fun e => h (LTm.val_eq_zero e)

theorem LTm.pos_iff {t : LTm} : 0 < t.val ↔ t ≠ .z :=
  ⟨fun h e => by subst e; exact lt_irrefl 0 h, LTm.pos_of⟩

theorem LTm.nf_head_lt {t : LTm} (h : t.Nf) {y : O} (e : (ω : O) ^ y = y) :
    match t with
    | .z => True
    | .pw d _ => d.val < y → t.val < y
    | .at a _ => a.val < y → t.val < y := by
  cases t with
  | z => trivial
  | pw d r =>
    intro l
    rw [LTm.val]
    have u : (ω : O) ^ d.val < y := by
      rw [← e]
      exact (opow_lt_opow_iff_right one_lt_omega0).mpr l
    have v : r.val < y := by
      refine h.2.2.1.trans_le ?_
      rw [← e]
      exact (opow_le_opow_iff_right one_lt_omega0).mpr (Order.add_one_le_of_lt l)
    exact (e ▸ isPrincipal_add_omega0_opow y) u v
  | «at» a r =>
    intro l
    rw [LTm.val]
    have v : r.val < y := by
      refine h.2.2.trans_le ?_
      rw [← e]
      exact (opow_le_opow_iff_right one_lt_omega0).mpr (Order.add_one_le_of_lt l)
    exact (e ▸ isPrincipal_add_omega0_opow y) l v

/-! ### Exact decidable comparison (`cA`, `cT`, `cTT`, `cmpA`, `cmpTA`, `cmpT`) -/

def nilLO : LTm → Ordering
  | .z => .eq
  | _ => .gt

mutual
def cA : ℕ → LAt → LAt → Ordering
  | 0, _, _ => .eq
  | _ + 1, .sd, .sd => .eq
  | k + 1, .sd, .ix c => (cT k c .sd).swap
  | k + 1, .sd, .mv _ p q c =>
      (match cT k p .sd with
      | .lt => match cT k q .sd with
        | .gt => Ordering.gt
        | .eq => nilLO c
        | .lt => cT k c .sd
      | _ => Ordering.gt).swap
  | k + 1, .ix c, .sd => cT k c .sd
  | k + 1, .ix c, .ix d => cTT k c d
  | k + 1, .ix c, .mv i p q d => cT k c (.mv i p q d)
  | k + 1, .mv _ p q c, .sd =>
      match cT k p .sd with
      | .lt => match cT k q .sd with
        | .gt => .gt
        | .eq => nilLO c
        | .lt => cT k c .sd
      | _ => .gt
  | k + 1, .mv i p q c, .ix d => (cT k d (.mv i p q c)).swap
  | k + 1, .mv i p q c, .mv j p' q' d =>
      let b := LAt.mv j p' q' d
      let a := LAt.mv i p q c
      match compare i j with
      | .lt =>
          match cT k p b with
          | .lt => match cT k q b with
            | .gt => .gt
            | .eq => nilLO c
            | .lt => cT k c b
          | _ => .gt
      | .gt =>
          (match cT k p' a with
          | .lt => match cT k q' a with
            | .gt => Ordering.gt
            | .eq => nilLO d
            | .lt => cT k d a
          | _ => Ordering.gt).swap
      | .eq =>
          match cTT k p p' with
          | .lt =>
              match cT k q b with
              | .gt => .gt
              | .eq => nilLO c
              | .lt => cT k c b
          | .gt =>
              (match cT k q' a with
              | .gt => Ordering.gt
              | .eq => nilLO d
              | .lt => cT k d a).swap
          | .eq =>
              match cTT k q q' with
              | .lt => cT k c b
              | .gt => (cT k d a).swap
              | .eq => cTT k c d

def cT : ℕ → LTm → LAt → Ordering
  | 0, _, _ => .eq
  | _ + 1, .z, _ => .lt
  | k + 1, .pw e _, v => match cT k e v with | .lt => .lt | _ => .gt
  | k + 1, .at a r, v =>
      match cA k a v with
      | .lt => .lt
      | .gt => .gt
      | .eq => nilLO r

def cTT : ℕ → LTm → LTm → Ordering
  | 0, _, _ => .eq
  | _ + 1, .z, .z => .eq
  | _ + 1, .z, _ => .lt
  | _ + 1, _, .z => .gt
  | k + 1, .pw e r, .pw e' r' => (cTT k e e').then (cTT k r r')
  | k + 1, .pw e r, .at a r' =>
      match cT k e a with
      | .lt => .lt
      | .gt => .gt
      | .eq => cTT k r r'
  | k + 1, .at a r, .pw e r' =>
      match cT k e a with
      | .lt => .gt
      | .gt => .lt
      | .eq => cTT k r r'
  | k + 1, .at a r, .at a' r' => (cA k a a').then (cTT k r r')
end

private theorem dia_spec_L {i : ℕ} {p q c : LTm} {y : O} {o1 o2 o3 : Ordering}
    (h1 : o1.Compares p.val y) (h2 : o2.Compares q.val y) (h3 : o3.Compares c.val y)
    (fx : p.val < y → Diag p.val (stage εF i) y = y) :
    Ordering.Compares (match (generalizing := false) o1 with
      | .lt => (match (generalizing := false) o2 with
        | .gt => .gt
        | .eq => nilLO c
        | .lt => o3)
      | _ => .gt) (LAt.mv i p q c).val y := by
  have j := support epsilon_jump i
  have pu := LAt.mv_gt i p q c
  cases o1 with
  | eq => exact (show p.val = y from h1) ▸ pu
  | gt => exact (show y < p.val from h1).trans pu
  | lt =>
    have h1 : p.val < y := h1
    have w := sectionAfter_cmp_of_diag j.normal j.eps h1 (fx h1) (b := q.val) (c := c.val)
    rw [LAt.val]
    cases o2 with
    | gt => exact w.1 h2
    | eq =>
      have h2 : q.val = y := h2
      cases c with
      | z => exact (w.2.1 h2).1 (by rw [LTm.val])
      | pw e r => exact (w.2.1 h2).2 (LTm.pos_of (by simp))
      | «at» e r => exact (w.2.1 h2).2 (LTm.pos_of (by simp))
    | lt =>
      have w := w.2.2 h2
      cases o3 with
      | lt => exact w.1 h3
      | eq => exact w.2.1 h3
      | gt => exact w.2.2 h3

private theorem dia_stage_L {i j : ℕ} (h : i < j) {p' q' d : LTm} (hq' : 0 < q'.val)
    {a : O} (l : a < (LAt.mv j p' q' d).val) :
    Diag a (stage εF i) (LAt.mv j p' q' d).val = (LAt.mv j p' q' d).val := by
  have jj := support epsilon_jump j
  have fx := base_fix_of_sec p'.val jj.normal (jj.eps.pos 0) hq' (LAt.mv_mem j p' q' d)
  exact (stage_large_mem epsilon_jump h ⟨_, fx⟩).2 _ l

private theorem dia_pos_L {i : ℕ} {p' q' d : LTm} (hq' : 0 < q'.val) {a : O} (h : a < p'.val) :
    Diag a (stage εF i) (LAt.mv i p' q' d).val = (LAt.mv i p' q' d).val := by
  have jj := support epsilon_jump i
  have fx := sec_fix p'.val jj.normal (jj.eps.pos 0) hq' (LAt.mv_mem i p' q' d)
  rw [sec_zero_coef] at fx
  exact fx.2 _ h

private theorem coef_fix_L {i : ℕ} {p p' q q' : LTm} (d : LTm)
    (hp : p.val = p'.val) (hq : q.val < q'.val) :
    sectionAfter (stage εF i) p.val q.val (LAt.mv i p' q' d).val = (LAt.mv i p' q' d).val := by
  have jj := support epsilon_jump i
  have fx := (sec_fix p'.val jj.normal (jj.eps.pos 0) hq (LAt.mv_mem i p' q' d)).1
  rw [hp]
  exact sectionAfter_eq_self_of_sec_fix jj.normal jj.eps (LAt.mv_gt i p' q' d) fx

theorem cL_spec : ∀ k : ℕ,
    (∀ u v : LAt, u.Nf → v.Nf → u.wt + v.wt < k → (cA k u v).Compares u.val v.val) ∧
    (∀ (t : LTm) (v : LAt), t.Nf → v.Nf → t.wt + v.wt < k → (cT k t v).Compares t.val v.val) ∧
    (∀ t t' : LTm, t.Nf → t'.Nf → t.wt + t'.wt < k → (cTT k t t').Compares t.val t'.val)
  | 0 => ⟨fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
          fun _ _ _ _ h => absurd h (Nat.not_lt_zero _),
          fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1 => by
    obtain ⟨iA, iT, iTT⟩ := cL_spec k
    refine ⟨fun u v hu hv l => ?_, fun t v ht hv l => ?_, fun t t' ht ht' l => ?_⟩
    · have ixv : ∀ {c : LTm} {v : LAt}, (LAt.ix c).Nf → v.Nf → ε_ v.val = v.val →
          c.wt + v.wt < k → (cT k c v).Compares (LAt.ix c).val v.val := by
        intro c v hc hv fx l
        have o := iT c v hc.1 hv l
        rw [LAt.ix_fix]
        cases h : cT k c v with
        | lt =>
          rw [h] at o
          exact (epsilon_jump.normal.strictMono o).trans_eq fx
        | gt =>
          rw [h] at o
          exact fx.symm.trans_lt (epsilon_jump.normal.strictMono o)
        | eq =>
          rw [h] at o
          exact absurd (congrArg εF o |>.trans fx |>.trans o.symm) hc.2
      have mvsd : ∀ {i : ℕ} {p q c : LTm}, (LAt.mv i p q c).Nf →
          p.wt + 1 < k → q.wt + 1 < k → c.wt + 1 < k →
          (cA (k + 1) (.mv i p q c) .sd).Compares (LAt.mv i p q c).val LAt.sd.val := by
        intro i p q c hm lp lq lc
        simp only [cA]
        exact dia_spec_L (iT p .sd hm.1 trivial lp) (iT q .sd hm.2.1 trivial lq)
          (iT c .sd hm.2.2.1 trivial lc) (fun hp => core_diag i hp)
      cases u with
      | sd =>
        cases v with
        | sd => simp [cA]
        | ix c =>
          simp only [cA]
          simp only [LAt.wt] at l
          exact (ixv hv hu LAt.sd_fix (by simp [LAt.wt]; omega)).swap
        | mv i p q c =>
          simp only [cA]
          simp only [LAt.wt] at l
          exact (mvsd hv (by omega) (by omega) (by omega)).swap
      | ix c =>
        cases v with
        | sd =>
          simp only [cA]
          simp only [LAt.wt] at l
          exact ixv hu hv LAt.sd_fix (by simp [LAt.wt]; omega)
        | ix d =>
          simp only [cA]
          simp only [LAt.wt] at l
          exact Wide.mono_spec epsilon_jump.normal.strictMono (iTT c d hu.1 hv.1 (by omega))
        | mv i p q d =>
          simp only [cA]
          simp only [LAt.wt] at l
          exact ixv hu hv (LAt.mv_fix hv.2.2.2.1) (by simp [LAt.wt]; omega)
      | mv i p q c =>
        cases v with
        | sd =>
          simp only [LAt.wt] at l
          exact mvsd hu (by omega) (by omega) (by omega)
        | ix d =>
          simp only [cA]
          simp only [LAt.wt] at l
          exact (ixv hv hu (LAt.mv_fix hu.2.2.2.1) (by simp [LAt.wt]; omega)).swap
        | mv j p' q' d =>
          simp only [LAt.wt] at l
          simp only [cA]
          have hq : 0 < q.val := hu.2.2.2.1
          have hq' : 0 < q'.val := hv.2.2.2.1
          cases hc : compare i j with
          | lt =>
            have hlt : i < j := compare_lt_iff_lt.mp hc
            exact dia_spec_L (iT p (.mv j p' q' d) hu.1 hv (by simp [LAt.wt]; omega))
              (iT q (.mv j p' q' d) hu.2.1 hv (by simp [LAt.wt]; omega))
              (iT c (.mv j p' q' d) hu.2.2.1 hv (by simp [LAt.wt]; omega))
              (fun h => dia_stage_L hlt hq' h)
          | gt =>
            have hgt : j < i := compare_gt_iff_gt.mp hc
            exact (dia_spec_L (iT p' (.mv i p q c) hv.1 hu (by simp [LAt.wt]; omega))
              (iT q' (.mv i p q c) hv.2.1 hu (by simp [LAt.wt]; omega))
              (iT d (.mv i p q c) hv.2.2.1 hu (by simp [LAt.wt]; omega))
              (fun h => dia_stage_L hgt hq h)).swap
          | eq =>
            have hij : i = j := compare_eq_iff_eq.mp hc
            subst hij
            have op := iTT p p' hu.1 hv.1 (by omega)
            cases hp : cTT k p p' with
            | lt =>
              rw [hp] at op
              have hpp : p.val < (LAt.mv i p' q' d).val := op.trans (LAt.mv_gt i p' q' d)
              exact dia_spec_L (o1 := .lt) hpp
                (iT q (.mv i p' q' d) hu.2.1 hv (by simp [LAt.wt]; omega))
                (iT c (.mv i p' q' d) hu.2.2.1 hv (by simp [LAt.wt]; omega))
                (fun _ => dia_pos_L hq' op)
            | gt =>
              rw [hp] at op
              have hpp : p'.val < (LAt.mv i p q c).val := op.trans (LAt.mv_gt i p q c)
              exact (dia_spec_L (o1 := .lt) hpp
                (iT q' (.mv i p q c) hv.2.1 hu (by simp [LAt.wt]; omega))
                (iT d (.mv i p q c) hv.2.2.1 hu (by simp [LAt.wt]; omega))
                (fun _ => dia_pos_L hq op)).swap
            | eq =>
              rw [hp] at op
              have oq := iTT q q' hu.2.1 hv.2.1 (by omega)
              have jj := support epsilon_jump i
              cases hqq : cTT k q q' with
              | lt =>
                rw [hqq] at oq
                have fx := coef_fix_L (i := i) d op oq
                have oc := iT c (.mv i p' q' d) hu.2.2.1 hv (by simp [LAt.wt]; omega)
                rw [LAt.val]
                have m := (section_normal jj.normal jj.eps p.val q.val).strictMono
                cases hcc : cT k c (.mv i p' q' d) with
                | lt => rw [hcc] at oc; exact (m oc).trans_eq fx
                | eq => rw [hcc] at oc; exact congrArg _ oc |>.trans fx
                | gt => rw [hcc] at oc; exact fx.symm.trans_lt (m oc)
              | gt =>
                rw [hqq] at oq
                have fx := coef_fix_L (i := i) c op.symm oq
                have od := iT d (.mv i p q c) hv.2.2.1 hu (by simp [LAt.wt]; omega)
                have m := (section_normal jj.normal jj.eps p'.val q'.val).strictMono
                refine Ordering.Compares.swap ?_
                rw [LAt.val]
                cases hdd : cT k d (.mv i p q c) with
                | lt => rw [hdd] at od; exact (m od).trans_eq fx
                | eq => rw [hdd] at od; exact congrArg _ od |>.trans fx
                | gt => rw [hdd] at od; exact fx.symm.trans_lt (m od)
              | eq =>
                rw [hqq] at oq
                rw [LAt.val, LAt.val, op, oq]
                exact Wide.mono_spec (section_normal jj.normal jj.eps p'.val q'.val).strictMono
                  (iTT c d hu.2.2.1 hv.2.2.1 (by omega))
    · cases t with
      | z =>
        simp [cT, LTm.val]
        exact v.val_pos
      | pw e r =>
        simp only [LTm.wt] at l
        simp only [cT]
        have oe := iT e v ht.1 hv (by omega)
        cases h : cT k e v with
        | lt =>
          rw [h] at oe
          exact LTm.nf_head_lt ht v.val_eps oe
        | eq =>
          rw [h] at oe
          have : e.val = v.val := oe
          exact absurd (this ▸ v.val_eps) ht.2.2.2
        | gt =>
          rw [h] at oe
          have l1 : v.val < (ω : O) ^ e.val := by
            rw [← v.val_eps]
            exact (opow_lt_opow_iff_right one_lt_omega0).mpr oe
          exact l1.trans_le le_self_add
      | «at» a r =>
        simp only [LTm.wt] at l
        simp only [cT]
        have oa := iA a v ht.1 hv (by omega)
        cases h : cA k a v with
        | lt =>
          rw [h] at oa
          exact LTm.nf_head_lt ht v.val_eps oa
        | gt =>
          rw [h] at oa
          exact oa.trans_le le_self_add
        | eq =>
          rw [h] at oa
          have e : a.val = v.val := oa
          cases r with
          | z => simp [nilLO, LTm.val, e]
          | pw d s =>
            simp only [nilLO, Ordering.Compares, LTm.val, e]
            exact lt_add_of_pos_right _ (LTm.pos_of (t := .pw d s) (by simp))
          | «at» d s =>
            simp only [nilLO, Ordering.Compares, LTm.val, e]
            exact lt_add_of_pos_right _ (LTm.pos_of (t := .at d s) (by simp))
    · cases t with
      | z =>
        cases t' with
        | z => simp [cTT]
        | pw e r => simp only [cTT, Ordering.Compares]; exact LTm.pos_of (t := .pw e r) (by simp)
        | «at» a r => simp only [cTT, Ordering.Compares]; exact LTm.pos_of (t := .at a r) (by simp)
      | pw e r =>
        cases t' with
        | z => simp only [cTT, Ordering.Compares]; exact LTm.pos_of (t := .pw e r) (by simp)
        | pw e' r' =>
          simp only [LTm.wt] at l
          simp only [cTT]
          have oe := iTT e e' ht.1 ht'.1 (by omega)
          have orr := iTT r r' ht.2.1 ht'.2.1 (by omega)
          cases he : cTT k e e' with
          | lt =>
            rw [he] at oe
            simp only [Ordering.then, Ordering.Compares, LTm.val]
            exact lt_by_head oe ht.2.2.1
          | gt =>
            rw [he] at oe
            simp only [Ordering.then, Ordering.Compares, LTm.val]
            exact lt_by_head oe ht'.2.2.1
          | eq =>
            rw [he] at oe
            simp only [Ordering.then]
            rw [LTm.val, LTm.val, oe]
            exact Wide.mono_spec (fun _ _ h => add_lt_add_right h _) orr
        | «at» a r' =>
          simp only [LTm.wt] at l
          simp only [cTT]
          have oe := iT e a ht.1 ht'.1 (by omega)
          have orr := iTT r r' ht.2.1 ht'.2.1 (by omega)
          cases he : cT k e a with
          | lt =>
            rw [he] at oe
            change (ω : O) ^ e.val + r.val < a.val + r'.val
            rw [← a.val_eps]
            exact lt_by_head oe ht.2.2.1
          | gt =>
            rw [he] at oe
            change a.val + r'.val < (ω : O) ^ e.val + r.val
            rw [← a.val_eps]
            exact lt_by_head oe ht'.2.2
          | eq =>
            rw [he] at oe
            rw [LTm.val, LTm.val, oe, a.val_eps]
            exact Wide.mono_spec (fun _ _ h => add_lt_add_right h _) orr
      | «at» a r =>
        cases t' with
        | z => simp only [cTT, Ordering.Compares]; exact LTm.pos_of (t := .at a r) (by simp)
        | pw e r' =>
          simp only [LTm.wt] at l
          simp only [cTT]
          have oe := iT e a ht'.1 ht.1 (by omega)
          have orr := iTT r r' ht.2.1 ht'.2.1 (by omega)
          cases he : cT k e a with
          | lt =>
            rw [he] at oe
            change (ω : O) ^ e.val + r'.val < a.val + r.val
            rw [← a.val_eps]
            exact lt_by_head oe ht'.2.2.1
          | gt =>
            rw [he] at oe
            change a.val + r.val < (ω : O) ^ e.val + r'.val
            rw [← a.val_eps]
            exact lt_by_head oe ht.2.2
          | eq =>
            rw [he] at oe
            rw [LTm.val, LTm.val, oe, a.val_eps]
            exact Wide.mono_spec (fun _ _ h => add_lt_add_right h _) orr
        | «at» a' r' =>
          simp only [LTm.wt] at l
          simp only [cTT]
          have oa := iA a a' ht.1 ht'.1 (by omega)
          have orr := iTT r r' ht.2.1 ht'.2.1 (by omega)
          cases ha : cA k a a' with
          | lt =>
            rw [ha] at oa
            simp only [Ordering.then]
            change a.val + r.val < a'.val + r'.val
            rw [← a.val_eps, ← a'.val_eps]
            exact lt_by_head oa ht.2.2
          | gt =>
            rw [ha] at oa
            simp only [Ordering.then]
            change a'.val + r'.val < a.val + r.val
            rw [← a.val_eps, ← a'.val_eps]
            exact lt_by_head oa ht'.2.2
          | eq =>
            rw [ha] at oa
            simp only [Ordering.then]
            rw [LTm.val, LTm.val, oa]
            exact Wide.mono_spec (fun _ _ h => add_lt_add_right h _) orr

def cmpA (u v : LAt) : Ordering := cA (u.wt + v.wt + 1) u v
def cmpTA (t : LTm) (v : LAt) : Ordering := cT (t.wt + v.wt + 1) t v
def cmpT (t t' : LTm) : Ordering := cTT (t.wt + t'.wt + 1) t t'

theorem cmpA_spec {u v : LAt} (hu : u.Nf) (hv : v.Nf) : (cmpA u v).Compares u.val v.val :=
  (cL_spec _).1 u v hu hv (Nat.lt_succ_self _)
theorem cmpTA_spec {t : LTm} {v : LAt} (ht : t.Nf) (hv : v.Nf) : (cmpTA t v).Compares t.val v.val :=
  (cL_spec _).2.1 t v ht hv (Nat.lt_succ_self _)
theorem cmpT_spec {t t' : LTm} (ht : t.Nf) (ht' : t'.Nf) : (cmpT t t').Compares t.val t'.val :=
  (cL_spec _).2.2 t t' ht ht' (Nat.lt_succ_self _)

theorem cmpT_lt {t s : LTm} (h : t.Nf) (k : s.Nf) : cmpT t s = .lt ↔ t.val < s.val := (cmpT_spec h k).eq_lt
theorem cmpT_eq {t s : LTm} (h : t.Nf) (k : s.Nf) : cmpT t s = .eq ↔ t.val = s.val := (cmpT_spec h k).eq_eq
theorem cmpT_gt {t s : LTm} (h : t.Nf) (k : s.Nf) : cmpT t s = .gt ↔ s.val < t.val := (cmpT_spec h k).eq_gt
theorem cmpA_lt {t s : LAt} (h : t.Nf) (k : s.Nf) : cmpA t s = .lt ↔ t.val < s.val := (cmpA_spec h k).eq_lt
theorem cmpA_eq {t s : LAt} (h : t.Nf) (k : s.Nf) : cmpA t s = .eq ↔ t.val = s.val := (cmpA_spec h k).eq_eq
theorem cmpA_gt {t s : LAt} (h : t.Nf) (k : s.Nf) : cmpA t s = .gt ↔ s.val < t.val := (cmpA_spec h k).eq_gt
theorem cmpTA_lt {t : LTm} {s : LAt} (h : t.Nf) (k : s.Nf) : cmpTA t s = .lt ↔ t.val < s.val := (cmpTA_spec h k).eq_lt
theorem cmpTA_eq {t : LTm} {s : LAt} (h : t.Nf) (k : s.Nf) : cmpTA t s = .eq ↔ t.val = s.val := (cmpTA_spec h k).eq_eq
theorem cmpTA_gt {t : LTm} {s : LAt} (h : t.Nf) (k : s.Nf) : cmpTA t s = .gt ↔ s.val < t.val := (cmpTA_spec h k).eq_gt

/-! ### Uniqueness (`LAt.inj`, `LTm.inj`) and Height bound (`LAt.low`, `LTm.low`) -/

private theorem mv_low_L {i : ℕ} {p q c : LTm} {y : O} (h : (LAt.mv i p q c).Nf)
    (e : (LAt.mv i p q c).val = y) (fx : p.val < y → Diag p.val (stage εF i) y = y) : False := by
  have j := support epsilon_jump i
  have pu := LAt.mv_gt i p q c
  obtain ⟨_, _, _, _, hq, hc⟩ := h
  rw [← LAt.val, e] at hq hc
  rw [e] at pu
  have w := ((sectionAfter_cmp_of_diag j.normal j.eps pu (fx pu) (b := q.val) (c := c.val)).2.2 hq).1 hc
  rw [LAt.val] at e
  exact absurd e w.ne

private theorem mv_coef_L {i : ℕ} {p p' q q' c d : LTm} (h : (LAt.mv i p q c).Nf)
    (e : (LAt.mv i p q c).val = (LAt.mv i p' q' d).val) (hp : p.val = p'.val) (hq : q.val < q'.val) :
    False := by
  have jj := support epsilon_jump i
  have w := coef_fix_L (i := i) d hp hq
  obtain ⟨_, _, _, _, _, hc⟩ := h
  rw [← LAt.val, e] at hc
  have l := (section_normal jj.normal jj.eps p.val q.val).strictMono hc
  rw [w, ← e, LAt.val] at l
  exact lt_irrefl _ l

private theorem ix_ne_L {c : LTm} {y : O} (h : (LAt.ix c).Nf) (fx : ε_ y = y) :
    (LAt.ix c).val ≠ y := by
  intro e
  rw [LAt.ix_fix] at e
  have q : c.val = y := epsilon_jump.normal.strictMono.injective (e.trans fx.symm)
  exact h.2 (e.trans q.symm)

mutual
theorem LAt.inj : ∀ {u v : LAt}, u.Nf → v.Nf → u.val = v.val → u = v
  | .sd, .sd, _, _, _ => rfl
  | .sd, .ix c, _, hv, e => absurd e.symm (ix_ne_L hv LAt.sd_fix)
  | .sd, .mv i p q c, _, hv, e => absurd e.symm (fun h => mv_low_L hv h (fun hp => core_diag i hp))
  | .ix c, .sd, hu, _, e => absurd e (ix_ne_L hu LAt.sd_fix)
  | .ix c, .ix d, hu, hv, e => by
    rw [LAt.ix_fix, LAt.ix_fix] at e
    exact congrArg LAt.ix (LTm.inj hu.1 hv.1 (epsilon_jump.normal.strictMono.injective e))
  | .ix c, .mv i p q d, hu, hv, e => absurd e (ix_ne_L hu (LAt.mv_fix hv.2.2.2.1))
  | .mv i p q c, .sd, hu, _, e => absurd e (fun h => mv_low_L hu h (fun hp => core_diag i hp))
  | .mv i p q c, .ix d, hu, hv, e => absurd e.symm (ix_ne_L hv (LAt.mv_fix hu.2.2.2.1))
  | .mv i p q c, .mv j p' q' d, hu, hv, e => by
    rcases lt_trichotomy i j with h | rfl | h
    · exact False.elim (mv_low_L hu e (fun hp => dia_stage_L h hv.2.2.2.1 hp))
    · rcases lt_trichotomy p.val p'.val with hp | hp | hp
      · exact False.elim (mv_low_L hu e (fun _ => dia_pos_L hv.2.2.2.1 hp))
      · have ep : p = p' := LTm.inj hu.1 hv.1 hp
        subst ep
        rcases lt_trichotomy q.val q'.val with hq | hq | hq
        · exact False.elim (mv_coef_L hu e rfl hq)
        · have eqq : q = q' := LTm.inj hu.2.1 hv.2.1 hq
          subst eqq
          have jj := support epsilon_jump i
          rw [LAt.val, LAt.val] at e
          have ec : c.val = d.val := (section_normal jj.normal jj.eps p.val q.val).strictMono.injective e
          exact congrArg (LAt.mv i p q) (LTm.inj hu.2.2.1 hv.2.2.1 ec)
        · exact False.elim (mv_coef_L hv e.symm rfl hq)
      · exact False.elim (mv_low_L hv e.symm (fun _ => dia_pos_L hu.2.2.2.1 hp))
    · exact False.elim (mv_low_L hv e.symm (fun hp => dia_stage_L h hu.2.2.2.1 hp))

theorem LTm.inj : ∀ {t s : LTm}, t.Nf → s.Nf → t.val = s.val → t = s
  | .z, .z, _, _, _ => rfl
  | .z, .pw _ _, _, _, e => absurd e.symm (LTm.pos_of (by simp)).ne'
  | .z, .at _ _, _, _, e => absurd e.symm (LTm.pos_of (by simp)).ne'
  | .pw _ _, .z, _, _, e => absurd e (LTm.pos_of (by simp)).ne'
  | .at _ _, .z, _, _, e => absurd e (LTm.pos_of (by simp)).ne'
  | .pw e r, .pw e' r', ht, hs, h => by
    rw [LTm.val, LTm.val] at h
    obtain ⟨h1, h2⟩ := Wide.head_inj ht.2.2.1 hs.2.2.1 h
    exact congrArg₂ LTm.pw (LTm.inj ht.1 hs.1 h1) (LTm.inj ht.2.1 hs.2.1 h2)
  | .pw e r, .at a r', ht, hs, h => by
    rw [LTm.val, LTm.val, ← a.val_eps] at h
    obtain ⟨h1, _⟩ := Wide.head_inj ht.2.2.1 hs.2.2 h
    exact absurd (h1 ▸ a.val_eps) ht.2.2.2
  | .at a r, .pw e r', ht, hs, h => by
    rw [LTm.val, LTm.val, ← a.val_eps] at h
    obtain ⟨h1, _⟩ := Wide.head_inj ht.2.2 hs.2.2.1 h
    exact absurd (h1.symm ▸ a.val_eps) hs.2.2.2
  | .at a r, .at a' r', ht, hs, h => by
    rw [LTm.val, LTm.val, ← a.val_eps, ← a'.val_eps] at h
    obtain ⟨h1, h2⟩ := Wide.head_inj ht.2.2 hs.2.2 h
    exact congrArg₂ LTm.at (LAt.inj ht.1 hs.1 h1) (LTm.inj ht.2.1 hs.2.1 h2)
end

mutual
theorem LAt.low : ∀ a : LAt, a.val < height εF
  | .sd => by rw [LAt.val]; exact core_low
  | .ix c => by rw [LAt.ix_fix]; exact Wide.height_index c.low
  | .mv i p q c => by rw [LAt.val]; exact Wide.height_point i p.low q.low c.low

theorem LTm.low : ∀ t : LTm, t.val < height εF
  | .z => by rw [LTm.val]; exact zero_lt_one.trans one_low
  | .pw e r => by
    rw [LTm.val]
    refine height_add ?_ r.low
    rw [← height_pow]
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr e.low
  | .at a r => by rw [LTm.val]; exact height_add a.low r.low
end

end LowPartTerms

/-! ## Section 3: Arithmetic on `LTm` and faithful embeddings -/

section Arithmetic

theorem vz : LTm.z.val = 0 := rfl
theorem vpw (e r : LTm) : (LTm.pw e r).val = (ω : O) ^ e.val + r.val := rfl
theorem vat (a : LAt) (r : LTm) : (LTm.at a r).val = a.val + r.val := rfl
theorem nz_z : LTm.z.Nf := trivial

theorem nf_atom {a : LAt} (h : a.Nf) : (LTm.at a .z).Nf :=
  ⟨h, trivial, by rw [vz]; exact opow_pos _ omega0_pos⟩

theorem eps_form : ∀ {t : LTm}, t.Nf → (ω : O) ^ t.val = t.val → ∃ a : LAt, t = .at a .z
  | .z, _, e => by rw [vz, opow_zero] at e; exact absurd e one_ne_zero
  | .pw e r, h, eq => by
    have hge : (ω : O) ^ e.val ≤ (LTm.pw e r).val := by rw [vpw]; exact le_self_add
    have pe : e.val < (LTm.pw e r).val := by
      refine lt_of_le_of_ne ((right_le_opow e.val one_lt_omega0).trans hge) fun h1 => ?_
      have h2 : (ω : O) ^ e.val ≤ e.val := h1 ▸ hge
      exact h.2.2.2 (le_antisymm h2 (right_le_opow _ one_lt_omega0))
    have hlt : (LTm.pw e r).val < (ω : O) ^ (LTm.pw e r).val := by
      rw [eq]
      exact LTm.nf_head_lt h eq pe
    exact absurd eq hlt.ne'
  | .at a r, h, eq => by
    cases r with
    | z => exact ⟨a, rfl⟩
    | pw d s =>
      have l1 : a.val < (LTm.at a (.pw d s)).val := by
        rw [vat]; exact lt_add_of_pos_right _ (LTm.pos_of (t := .pw d s) (by simp))
      exact absurd (LTm.nf_head_lt h eq l1) (lt_irrefl _)
    | «at» d s =>
      have l1 : a.val < (LTm.at a (.at d s)).val := by
        rw [vat]; exact lt_add_of_pos_right _ (LTm.pos_of (t := .at d s) (by simp))
      exact absurd (LTm.nf_head_lt h eq l1) (lt_irrefl _)

/-- Head exponent of a nonzero term. -/
def leadE : LTm → LTm
  | .z => .z
  | .pw e _ => e
  | .at a _ => .at a .z

theorem leadE_nf : ∀ {t : LTm}, t.Nf → (leadE t).Nf
  | .z, _ => trivial
  | .pw _ _, h => h.1
  | .at _ _, h => nf_atom h.1

theorem leadE_spec : ∀ {t : LTm}, t.Nf → t ≠ .z →
    (ω : O) ^ (leadE t).val ≤ t.val ∧ t.val < (ω : O) ^ ((leadE t).val + 1)
  | .z, _, ne => absurd rfl ne
  | .pw e r, h, _ => by
    rw [leadE, vpw]
    exact ⟨le_self_add, isPrincipal_add_omega0_opow _
      ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one e.val)) h.2.2.1⟩
  | .at a r, h, _ => by
    rw [leadE, vat, vat, vz, add_zero]
    have hlt : a.val < (ω : O) ^ (a.val + 1) := by
      calc a.val = (ω : O) ^ a.val := a.val_eps.symm
        _ < (ω : O) ^ (a.val + 1) := (opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one a.val)
    exact ⟨by rw [a.val_eps]; exact le_self_add, isPrincipal_add_omega0_opow _ hlt h.2.2⟩

/-- `ω ^ e` in normal form. -/
def pow (e : LTm) : LTm := match e with
  | .at a .z => .at a .z
  | _ => .pw e .z

theorem pow_spec {e : LTm} (h : e.Nf) : (pow e).Nf ∧ (pow e).val = (ω : O) ^ e.val := by
  unfold pow
  split
  next a => exact ⟨nf_atom h.1, by rw [vat, vz, add_zero, a.val_eps]⟩
  next ne =>
    refine ⟨⟨h, trivial, by rw [vz]; exact opow_pos _ omega0_pos, fun eq => ?_⟩,
      by rw [vpw, vz, add_zero]⟩
    obtain ⟨a, rfl⟩ := eps_form h eq
    exact ne a rfl

/-- Prepend a single power `ω ^ e` (or atom `a`) to a term `r` whose value is `< ω ^ (e + 1)`. -/
def cons (e r : LTm) : LTm := match e with
  | .at a .z => .at a r
  | _ => .pw e r

theorem cons_spec {e r : LTm} (he : e.Nf) (hr : r.Nf) (lt : r.val < (ω : O) ^ (e.val + 1)) :
    (cons e r).Nf ∧ (cons e r).val = (ω : O) ^ e.val + r.val := by
  unfold cons
  split
  next a =>
    have ha : (LTm.at a .z).val = a.val := by rw [vat, vz, add_zero]
    rw [ha] at lt ⊢
    exact ⟨⟨he.1, hr, lt⟩, by rw [vat, a.val_eps]⟩
  next ne =>
    refine ⟨⟨he, hr, lt, fun eq => ?_⟩, rfl⟩
    obtain ⟨a, rfl⟩ := eps_form he eq
    exact ne a rfl

/-- Addition on normal-form terms. -/
def add : LTm → LTm → LTm
  | .z, t => t
  | s, .z => s
  | .pw e r, t =>
      match cmpT e (leadE t) with
      | .lt => t
      | _ => cons e (add r t)
  | .at a r, t =>
      match cmpTA (leadE t) a with
      | .gt => t
      | _ => .at a (add r t)

theorem add_spec : ∀ {s t : LTm}, s.Nf → t.Nf → (add s t).Nf ∧ (add s t).val = s.val + t.val
  | .z, t, _, ht => ⟨ht, by rw [add, vz, zero_add]⟩
  | .pw e r, t, hs, ht => by
    cases t with
    | z => exact ⟨hs, by simp [add, vz]⟩
    | pw e' r' =>
      have htne : (LTm.pw e' r') ≠ .z := by simp
      obtain ⟨hl1, hl2⟩ := leadE_spec ht htne
      have o := cmpT_spec hs.1 (leadE_nf ht)
      simp only [add]
      cases hc : cmpT e (leadE (.pw e' r')) with
      | lt =>
        rw [hc] at o
        refine ⟨ht, ?_⟩
        have hlt : (LTm.pw e r).val < (ω : O) ^ (leadE (.pw e' r')).val :=
          lt_by_head o hs.2.2.1 |>.trans_le (by rw [add_zero])
        have hlt' : (LTm.pw e r).val + (ω : O) ^ (leadE (.pw e' r')).val =
            (ω : O) ^ (leadE (.pw e' r')).val :=
          (isPrincipal_add_iff_add_left_eq_self.mp (isPrincipal_add_omega0_opow _)) _ hlt
        have hd : (ω : O) ^ (leadE (.pw e' r')).val +
            ((LTm.pw e' r').val - (ω : O) ^ (leadE (.pw e' r')).val) = (LTm.pw e' r').val :=
          Ordinal.add_sub_cancel_of_le hl1
        rw [← hd, ← add_assoc, hlt']
      | eq =>
        rw [hc] at o
        obtain ⟨hn, hv⟩ := add_spec hs.2.1 ht
        have hlt : (add r (.pw e' r')).val < (ω : O) ^ (e.val + 1) := by
          rw [hv]
          exact isPrincipal_add_omega0_opow _ hs.2.2.1 (o ▸ hl2)
        obtain ⟨cn, cv⟩ := cons_spec hs.1 hn hlt
        exact ⟨cn, by rw [cv, hv, ← add_assoc]; rfl⟩
      | gt =>
        rw [hc] at o
        obtain ⟨hn, hv⟩ := add_spec hs.2.1 ht
        have hlt : (add r (.pw e' r')).val < (ω : O) ^ (e.val + 1) := by
          rw [hv]
          have htlt : (LTm.pw e' r').val < (ω : O) ^ (e.val + 1) :=
            hl2.trans_le ((opow_le_opow_iff_right one_lt_omega0).mpr
              (add_le_add o.le le_rfl))
          exact isPrincipal_add_omega0_opow _ hs.2.2.1 htlt
        obtain ⟨cn, cv⟩ := cons_spec hs.1 hn hlt
        exact ⟨cn, by rw [cv, hv, ← add_assoc]; rfl⟩
    | «at» a' r' =>
      have htne : (LTm.at a' r') ≠ .z := by simp
      obtain ⟨hl1, hl2⟩ := leadE_spec ht htne
      have o := cmpT_spec hs.1 (leadE_nf ht)
      simp only [add]
      cases hc : cmpT e (leadE (.at a' r')) with
      | lt =>
        rw [hc] at o
        refine ⟨ht, ?_⟩
        have hlt : (LTm.pw e r).val < (ω : O) ^ (leadE (.at a' r')).val :=
          lt_by_head o hs.2.2.1 |>.trans_le (by rw [add_zero])
        have hlt' : (LTm.pw e r).val + (ω : O) ^ (leadE (.at a' r')).val =
            (ω : O) ^ (leadE (.at a' r')).val :=
          (isPrincipal_add_iff_add_left_eq_self.mp (isPrincipal_add_omega0_opow _)) _ hlt
        have hd : (ω : O) ^ (leadE (.at a' r')).val +
            ((LTm.at a' r').val - (ω : O) ^ (leadE (.at a' r')).val) = (LTm.at a' r').val :=
          Ordinal.add_sub_cancel_of_le hl1
        rw [← hd, ← add_assoc, hlt']
      | eq =>
        rw [hc] at o
        obtain ⟨hn, hv⟩ := add_spec hs.2.1 ht
        have hlt : (add r (.at a' r')).val < (ω : O) ^ (e.val + 1) := by
          rw [hv]
          exact isPrincipal_add_omega0_opow _ hs.2.2.1 (o ▸ hl2)
        obtain ⟨cn, cv⟩ := cons_spec hs.1 hn hlt
        exact ⟨cn, by rw [cv, hv, ← add_assoc]; rfl⟩
      | gt =>
        rw [hc] at o
        obtain ⟨hn, hv⟩ := add_spec hs.2.1 ht
        have hlt : (add r (.at a' r')).val < (ω : O) ^ (e.val + 1) := by
          rw [hv]
          have htlt : (LTm.at a' r').val < (ω : O) ^ (e.val + 1) :=
            hl2.trans_le ((opow_le_opow_iff_right one_lt_omega0).mpr
              (add_le_add o.le le_rfl))
          exact isPrincipal_add_omega0_opow _ hs.2.2.1 htlt
        obtain ⟨cn, cv⟩ := cons_spec hs.1 hn hlt
        exact ⟨cn, by rw [cv, hv, ← add_assoc]; rfl⟩
  | .at a r, t, hs, ht => by
    cases t with
    | z => exact ⟨hs, by simp [add, vz]⟩
    | pw e' r' =>
      have htne : (LTm.pw e' r') ≠ .z := by simp
      obtain ⟨hl1, hl2⟩ := leadE_spec ht htne
      have o := cmpTA_spec (leadE_nf ht) hs.1
      simp only [add]
      cases hc : cmpTA (leadE (.pw e' r')) a with
      | gt =>
        rw [hc] at o
        refine ⟨ht, ?_⟩
        have hlt : (LTm.at a r).val < (ω : O) ^ (leadE (.pw e' r')).val := by
          rw [vat, ← a.val_eps]
          exact (lt_by_head o hs.2.2).trans_le (by rw [add_zero])
        have hlt' : (LTm.at a r).val + (ω : O) ^ (leadE (.pw e' r')).val =
            (ω : O) ^ (leadE (.pw e' r')).val :=
          (isPrincipal_add_iff_add_left_eq_self.mp (isPrincipal_add_omega0_opow _)) _ hlt
        have hd : (ω : O) ^ (leadE (.pw e' r')).val +
            ((LTm.pw e' r').val - (ω : O) ^ (leadE (.pw e' r')).val) = (LTm.pw e' r').val :=
          Ordinal.add_sub_cancel_of_le hl1
        rw [← hd, ← add_assoc, hlt']
      | eq =>
        rw [hc] at o
        obtain ⟨hn, hv⟩ := add_spec hs.2.1 ht
        have hlt : (add r (.pw e' r')).val < (ω : O) ^ (a.val + 1) := by
          rw [hv]
          exact isPrincipal_add_omega0_opow _ hs.2.2 (o ▸ hl2)
        exact ⟨⟨hs.1, hn, hlt⟩, by rw [vat, hv, ← add_assoc]; rfl⟩
      | lt =>
        rw [hc] at o
        obtain ⟨hn, hv⟩ := add_spec hs.2.1 ht
        have hlt : (add r (.pw e' r')).val < (ω : O) ^ (a.val + 1) := by
          rw [hv]
          have htlt : (LTm.pw e' r').val < (ω : O) ^ (a.val + 1) :=
            hl2.trans_le ((opow_le_opow_iff_right one_lt_omega0).mpr
              (add_le_add o.le le_rfl))
          exact isPrincipal_add_omega0_opow _ hs.2.2 htlt
        exact ⟨⟨hs.1, hn, hlt⟩, by rw [vat, hv, ← add_assoc]; rfl⟩
    | «at» a' r' =>
      have htne : (LTm.at a' r') ≠ .z := by simp
      obtain ⟨hl1, hl2⟩ := leadE_spec ht htne
      have o := cmpTA_spec (leadE_nf ht) hs.1
      simp only [add]
      cases hc : cmpTA (leadE (.at a' r')) a with
      | gt =>
        rw [hc] at o
        refine ⟨ht, ?_⟩
        have hlt : (LTm.at a r).val < (ω : O) ^ (leadE (.at a' r')).val := by
          rw [vat, ← a.val_eps]
          exact (lt_by_head o hs.2.2).trans_le (by rw [add_zero])
        have hlt' : (LTm.at a r).val + (ω : O) ^ (leadE (.at a' r')).val =
            (ω : O) ^ (leadE (.at a' r')).val :=
          (isPrincipal_add_iff_add_left_eq_self.mp (isPrincipal_add_omega0_opow _)) _ hlt
        have hd : (ω : O) ^ (leadE (.at a' r')).val +
            ((LTm.at a' r').val - (ω : O) ^ (leadE (.at a' r')).val) = (LTm.at a' r').val :=
          Ordinal.add_sub_cancel_of_le hl1
        rw [← hd, ← add_assoc, hlt']
      | eq =>
        rw [hc] at o
        obtain ⟨hn, hv⟩ := add_spec hs.2.1 ht
        have hlt : (add r (.at a' r')).val < (ω : O) ^ (a.val + 1) := by
          rw [hv]
          exact isPrincipal_add_omega0_opow _ hs.2.2 (o ▸ hl2)
        exact ⟨⟨hs.1, hn, hlt⟩, by rw [vat, hv, ← add_assoc]; rfl⟩
      | lt =>
        rw [hc] at o
        obtain ⟨hn, hv⟩ := add_spec hs.2.1 ht
        have hlt : (add r (.at a' r')).val < (ω : O) ^ (a.val + 1) := by
          rw [hv]
          have htlt : (LTm.at a' r').val < (ω : O) ^ (a.val + 1) :=
            hl2.trans_le ((opow_le_opow_iff_right one_lt_omega0).mpr
              (add_le_add o.le le_rfl))
          exact isPrincipal_add_omega0_opow _ hs.2.2 htlt
        exact ⟨⟨hs.1, hn, hlt⟩, by rw [vat, hv, ← add_assoc]; rfl⟩

/-- Multiplication by `ω ^ b`: `t * ω ^ b` (for `b ≠ .z` or arbitrary `b`). -/
def mulPow (t b : LTm) : LTm := match t with
  | .z => .z
  | _ => pow (add (leadE t) b)

theorem mulPow_spec {t b : LTm} (ht : t.Nf) (hb : b.Nf) (hp : 0 < b.val) :
    (mulPow t b).Nf ∧ (mulPow t b).val = t.val * (ω : O) ^ b.val := by
  cases t with
  | z => exact ⟨trivial, by simp [mulPow, vz]⟩
  | pw e r =>
    have htne : (LTm.pw e r) ≠ .z := by simp
    obtain ⟨hl1, hl2⟩ := leadE_spec ht htne
    obtain ⟨an, av⟩ := add_spec (leadE_nf ht) hb
    obtain ⟨pn, pv⟩ := pow_spec an
    refine ⟨pn, ?_⟩
    change (pow (add (leadE (.pw e r)) b)).val = (LTm.pw e r).val * (ω : O) ^ b.val
    rw [pv, av, opow_add]
    refine le_antisymm (mul_le_mul_left hl1 _) ?_
    have hlt : (LTm.pw e r).val < (ω : O) ^ (leadE (.pw e r)).val * ω := by
      simpa [opow_add, opow_one] using hl2
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (LTm.pw e r).val < (ω : O) ^ (leadE (.pw e r)).val * (n : O) := by
      have hmul : (LTm.pw e r).val < ⨆ n : ℕ, (ω : O) ^ (leadE (.pw e r)).val * (n : O) := by
        rwa [← mul_iSup, Ordinal.iSup_natCast]
      exact Ordinal.lt_iSup_iff.mp hmul
    refine (mul_le_mul_left hn.le _).trans ?_
    rw [mul_assoc]
    have hnb : (n : O) * (ω : O) ^ b.val ≤ (ω : O) ^ b.val := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · have h1b : (1 : O) + (b.val - 1) = b.val := Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr hp)
        rw [← h1b, opow_add, opow_one, ← mul_assoc, natCast_mul_omega0 hn0]
    exact mul_le_mul_right hnb _
  | «at» a r =>
    have htne : (LTm.at a r) ≠ .z := by simp
    obtain ⟨hl1, hl2⟩ := leadE_spec ht htne
    obtain ⟨an, av⟩ := add_spec (leadE_nf ht) hb
    obtain ⟨pn, pv⟩ := pow_spec an
    refine ⟨pn, ?_⟩
    change (pow (add (leadE (.at a r)) b)).val = (LTm.at a r).val * (ω : O) ^ b.val
    rw [pv, av, opow_add]
    refine le_antisymm (mul_le_mul_left hl1 _) ?_
    have hlt : (LTm.at a r).val < (ω : O) ^ (leadE (.at a r)).val * ω := by
      simpa [opow_add, opow_one] using hl2
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (LTm.at a r).val < (ω : O) ^ (leadE (.at a r)).val * (n : O) := by
      have hmul : (LTm.at a r).val < ⨆ n : ℕ, (ω : O) ^ (leadE (.at a r)).val * (n : O) := by
        rwa [← mul_iSup, Ordinal.iSup_natCast]
      exact Ordinal.lt_iSup_iff.mp hmul
    refine (mul_le_mul_left hn.le _).trans ?_
    rw [mul_assoc]
    have hnb : (n : O) * (ω : O) ^ b.val ≤ (ω : O) ^ b.val := by
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp
      · have h1b : (1 : O) + (b.val - 1) = b.val := Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr hp)
        rw [← h1b, opow_add, opow_one, ← mul_assoc, natCast_mul_omega0 hn0]
    exact mul_le_mul_right hnb _

/-- The largest epsilon atom `≤ t`, if any. -/
def tp : LTm → Option LAt
  | .z => none
  | .pw e _ => tp e
  | .at a _ => some a

theorem tp_nf : ∀ {t : LTm} {a : LAt}, t.Nf → tp t = some a → a.Nf
  | .z, _, _, h => nomatch h
  | .pw _ _, _, ht, h => tp_nf ht.1 h
  | .at _ _, _, ht, h => by injection h with h; exact h ▸ ht.1

theorem tp_spec : ∀ {t : LTm} {s : O}, t.Nf → (ω : O) ^ s = s →
    (s ≤ t.val ↔ ∃ a, tp t = some a ∧ s ≤ a.val)
  | .z, s, _, es => by
    simp only [tp, vz, reduceCtorEq, false_and, exists_false, iff_false, not_le]
    exact pos_iff_ne_zero.mpr fun h => by rw [h, opow_zero] at es; exact one_ne_zero es
  | .pw e r, s, ht, es => by
    rw [tp, ← tp_spec ht.1 es]
    constructor
    · intro h
      by_contra l
      push Not at l
      exact absurd h (not_le.mpr (LTm.nf_head_lt ht es l))
    · intro h
      exact (h.trans (right_le_opow _ one_lt_omega0)).trans (by rw [vpw]; exact le_self_add)
  | .at a r, s, ht, es => by
    simp only [tp, Option.some.injEq, exists_eq_left']
    constructor
    · intro h
      by_contra l
      push Not at l
      exact absurd h (not_le.mpr (LTm.nf_head_lt ht es l))
    · intro h
      exact h.trans (by rw [vat]; exact le_self_add)

/-- Repeat `k` copies of `ω ^ e` followed by `r`. -/
def rp : ℕ → LTm → LTm → LTm
  | 0, _, r => r
  | k + 1, e, r => cons e (rp k e r)

theorem rp_spec (k : ℕ) {e r : LTm} (he : e.Nf) (hr : r.Nf) (lt : r.val < (ω : O) ^ e.val) :
    (rp k e r).Nf ∧ (rp k e r).val = (ω : O) ^ e.val * (k : O) + r.val ∧
    (rp k e r).val < (ω : O) ^ (e.val + 1) := by
  induction k with
  | zero =>
    refine ⟨hr, by simp [rp], lt.trans ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one e.val))⟩
  | succ k ih =>
    obtain ⟨hn, hv, hlt⟩ := ih
    obtain ⟨cn, cv⟩ := cons_spec he hn hlt
    refine ⟨cn, ?_, ?_⟩
    · rw [rp, cv, hv, ← add_assoc, Nat.cast_succ, mul_add_one]
      have hcomm : (ω : O) ^ e.val + (ω : O) ^ e.val * (k : O) = (ω : O) ^ e.val * (k : O) + (ω : O) ^ e.val := by
        calc (ω : O) ^ e.val + (ω : O) ^ e.val * (k : O)
            = (ω : O) ^ e.val * (1 : O) + (ω : O) ^ e.val * (k : O) := by rw [mul_one]
          _ = (ω : O) ^ e.val * ((1 : O) + (k : O)) := by rw [← mul_add]
          _ = (ω : O) ^ e.val * ((k : O) + (1 : O)) := by
              congr 1
              rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, add_comm]
          _ = (ω : O) ^ e.val * (k : O) + (ω : O) ^ e.val := by rw [mul_add, mul_one]
      rw [hcomm]
    · rw [rp, cv]
      exact isPrincipal_add_omega0_opow _
        ((opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_one e.val)) hlt

/-- Convert an `ONote` (Cantor normal form below `ε₀`) into an `LTm`. -/
def noteO : ONote → LTm
  | .zero => .z
  | .oadd e n a => rp n.1 (noteO e) (noteO a)

theorem noteO_spec : ∀ {o : ONote}, o.NF → (noteO o).Nf ∧ (noteO o).val = o.repr
  | .zero, _ => ⟨trivial, rfl⟩
  | .oadd e n a, h => by
    have he : e.NF := h.fst
    have ha : a.NF := h.snd
    have hlt : a.repr < (ω : O) ^ e.repr := h.snd'.repr_lt
    obtain ⟨ne, ve⟩ := noteO_spec he
    obtain ⟨na, va⟩ := noteO_spec ha
    obtain ⟨rn, rv, _⟩ := rp_spec n.1 ne na (by rw [va, ve]; exact hlt)
    exact ⟨rn, by rw [noteO, rv, ve, va]; rfl⟩

/-- Constant `1 = ω ^ 0` and `ω = ω ^ 1` in `LTm`. -/
def oneT : LTm := .pw .z .z
def omT : LTm := .pw oneT .z

theorem oneT_spec : oneT.Nf ∧ oneT.val = 1 :=
  ⟨⟨trivial, trivial, by rw [vz, zero_add, opow_one]; exact omega0_pos, by rw [vz, opow_zero]; exact one_ne_zero⟩,
   by rw [oneT, vpw, vz, opow_zero, add_zero]⟩

theorem omT_spec : omT.Nf ∧ omT.val = ω :=
  ⟨⟨oneT_spec.1, trivial, by rw [vz]; exact opow_pos _ omega0_pos,
    by rw [oneT_spec.2, opow_one]; exact one_lt_omega0.ne'⟩,
   by rw [omT, vpw, oneT_spec.2, opow_one, vz, add_zero]⟩

-- Faithful embedding from `Wide.At` / `Wide.Tm` into `LAt` / `LTm`.
mutual
def ofWideAt : Wide.At → LAt
  | .sd => .sd
  | .ix c => .ix (ofWideTm c)
  | .mv i p q c => .mv i (.at (ofWideAt p) .z) (.at (ofWideAt q) .z) (ofWideTm c)

def ofWideTm : Wide.Tm → LTm
  | .z => .z
  | .pw e r => .pw (ofWideTm e) (ofWideTm r)
  | .at a r => .at (ofWideAt a) (ofWideTm r)
end

mutual
theorem ofWideAt_val : ∀ a : Wide.At, (ofWideAt a).val = a.val
  | .sd => rfl
  | .ix c => by simp [ofWideAt, LAt.val, Wide.At.val, ofWideTm_val c]
  | .mv i p q c => by
    simp [ofWideAt, LAt.val, Wide.At.val, LTm.val, ofWideAt_val p, ofWideAt_val q, ofWideTm_val c]

theorem ofWideTm_val : ∀ t : Wide.Tm, (ofWideTm t).val = t.val
  | .z => rfl
  | .pw e r => by simp [ofWideTm, LTm.val, Wide.Tm.val, ofWideTm_val e, ofWideTm_val r]
  | .at a r => by simp [ofWideTm, LTm.val, Wide.Tm.val, ofWideAt_val a, ofWideTm_val r]
end

mutual
theorem ofWideAt_nf : ∀ {a : Wide.At}, a.Nf → (ofWideAt a).Nf
  | .sd, _ => trivial
  | .ix c, h => ⟨ofWideTm_nf h.1, by rw [ofWideTm_val]; exact h.2⟩
  | .mv i p q c, h => by
    obtain ⟨np, nq, nc, _, hq, hc⟩ := h
    refine ⟨nf_atom (ofWideAt_nf np), nf_atom (ofWideAt_nf nq), ofWideTm_nf nc, ?_, ?_, ?_⟩
    · simp only [vat, vz, add_zero, ofWideAt_val]; exact q.val_pos
    · simp only [vat, vz, add_zero, ofWideAt_val, ofWideTm_val]; exact hq
    · simp only [vat, vz, add_zero, ofWideAt_val, ofWideTm_val]; exact hc

theorem ofWideTm_nf : ∀ {t : Wide.Tm}, t.Nf → (ofWideTm t).Nf
  | .z, _ => trivial
  | .pw e r, h => ⟨ofWideTm_nf h.1, ofWideTm_nf h.2.1,
      by rw [ofWideTm_val, ofWideTm_val]; exact h.2.2.1,
      by rw [ofWideTm_val]; exact h.2.2.2⟩
  | .at a r, h => ⟨ofWideAt_nf h.1, ofWideTm_nf h.2.1,
      by rw [ofWideAt_val, ofWideTm_val]; exact h.2.2⟩
end

/-- Embed `Desc` and `Te Ix` (`ofD`, `ofT`) via `Wide.ofD` / `Wide.ofT`. -/
def ofD (D : Desc) : LAt := ofWideAt (Wide.ofD D)
theorem ofD_spec {D : Desc} (h : D.Ok) : (ofD D).Nf ∧ (ofD D).val = D.rank :=
  ⟨ofWideAt_nf (Wide.ofD_spec h).1, (ofWideAt_val _).trans (Wide.ofD_spec h).2⟩

def ofT (t : LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te Ix) : LTm := ofWideTm (Wide.ofT t)
theorem ofT_spec {t : LogicUnity.CrossRepo.RoadCrossRoot.Compose.Te Ix} (h : Nz t) :
    (ofT t).Nf ∧ (ofT t).val = vl t :=
  ⟨ofWideTm_nf (Wide.ofT_spec h).1, (ofWideTm_val _).trans (Wide.ofT_spec h).2⟩

end Arithmetic

/-! ## Section 4: Relative index (`idA`, `idT`, `idE`) and output (`mkI`, `mkM`, `outA`, `outA_spec`) -/

section IndexAndOutput
open Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc (offset_congr offset_zero diag_index offset_fixed offset_point point_le_head rank_via_section)

/-- Key of a step: `none` is the ε-step, `some (i, p, q)` is an inscribed step at stage `i`
    with arbitrary normal-form terms `p, q : LTm` (`0 < q.val`). -/
abbrev LSK := Option (ℕ × LTm × LTm)

noncomputable def lgf : LSK → O → O
  | none => εF
  | some (i, p, q) => level p.val (stage εF i) q.val

/-- Normal-form condition on inscribed-step parameters `p, q`: NO `coreBound ≤` and NO epsilon restriction. -/
structure LKNf (p q : LTm) : Prop where
  pos : p.Nf
  coef : q.Nf
  qpos : 0 < q.val

def LSNf : LSK → Prop
  | none => True
  | some (_, p, q) => LKNf p q

def LKLe (i : ℕ) (p q : LTm) (j : ℕ) (p' q' : LTm) : Prop :=
  i < j ∨ (i = j ∧ p.val < p'.val) ∨ (i = j ∧ p.val = p'.val ∧ q.val < q'.val)

def lkltB (i : ℕ) (p q : LTm) (j : ℕ) (p' q' : LTm) : Bool :=
  decide (i < j) || (decide (i = j) && (cmpT p p' == .lt || (decide (p = p') && cmpT q q' == .lt)))

theorem lklt_iff {i j : ℕ} {p q p' q' : LTm} (np : p.Nf) (nq : q.Nf) (np' : p'.Nf) (nq' : q'.Nf) :
    lkltB i p q j p' q' = true ↔ LKLe i p q j p' q' := by
  simp only [lkltB, LKLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    cmpT_lt np np', cmpT_lt nq nq']
  constructor
  · rintro (h | ⟨h, h' | ⟨h', h''⟩⟩)
    · exact .inl h
    · exact .inr (.inl ⟨h, h'⟩)
    · exact .inr (.inr ⟨h, by rw [h'], h''⟩)
  · rintro (h | ⟨h, h'⟩ | ⟨h, h', h''⟩)
    · exact .inl h
    · exact .inr ⟨h, .inl h'⟩
    · exact .inr ⟨h, .inr ⟨LTm.inj np np' h', h''⟩⟩

theorem lkle_total {i j : ℕ} {p q p' q' : LTm} (np : p.Nf) (nq : q.Nf) (np' : p'.Nf) (nq' : q'.Nf)
    (ne : ¬ (i = j ∧ p = p' ∧ q = q')) :
    LKLe i p q j p' q' ∨ LKLe j p' q' i p q := by
  unfold LKLe
  rcases lt_trichotomy i j with h | h | h
  · exact .inl (.inl h)
  swap
  · exact .inr (.inl h)
  rcases lt_trichotomy p.val p'.val with h1 | h1 | h1
  · exact .inl (.inr (.inl ⟨h, h1⟩))
  swap
  · exact .inr (.inr (.inl ⟨h.symm, h1⟩))
  rcases lt_trichotomy q.val q'.val with h2 | h2 | h2
  · exact .inl (.inr (.inr ⟨h, h1, h2⟩))
  · exact absurd ⟨h, LTm.inj np np' h1, LTm.inj nq nq' h2⟩ ne
  · exact .inr (.inr (.inr ⟨h.symm, h1.symm, h2⟩))

def tmax (s t : LTm) : LTm := if cmpT s t = .lt then t else s

mutual
/-- Relative index of an atom `a` in the step `(i, p, q)`, up to one step (`Near`).
    For `.sd`, returns `.at .sd .z` when both `p < coreBound` and `q < coreBound`, else `.z`. -/
def idA (i : ℕ) (p q : LTm) : LAt → LTm
  | .sd => if cmpTA p .sd == .lt && cmpTA q .sd == .lt then .at .sd .z else .z
  | .ix c => idT i p q c
  | .mv j p' q' c =>
      let a := LAt.mv j p' q' c
      if cmpTA p a != .lt then .z
      else if i = j ∧ p = p' ∧ q = q' then c
      else if lkltB i p q j p' q' = true then (if cmpTA q a == .lt then .at a .z else .z)
      else tmax (tmax (idT i p q p') (idT i p q q')) (idT i p q c)

def idT (i : ℕ) (p q : LTm) : LTm → LTm
  | .z => .z
  | .pw e _ => idT i p q e
  | .at a _ => idA i p q a
end

structure LNear (S : O → O) (z : O) (t : LTm) : Prop where
  nf : t.Nf
  lo : t.val ≤ offset S z
  hi : offset S z ≤ t.val + 1

private theorem lnear_congr {S : O → O} {z m : O} {t : LTm} (h : LNear S m t)
    (e : ∀ c, S c ≤ z ↔ S c ≤ m) : LNear S z t := by
  have q := offset_congr e
  exact ⟨h.nf, by rw [q]; exact h.lo, by rw [q]; exact h.hi⟩

private theorem lnear_zero {S : O → O} {z : O} (n : IsNormal S) (h : z < S 0) : LNear S z .z := by
  refine ⟨nz_z, ?_, ?_⟩ <;> rw [offset_zero n h, vz]
  exact zero_le

private theorem tmax_nf {s t : LTm} (h : s.Nf) (k : t.Nf) :
    (tmax s t).Nf ∧ (tmax s t).val = max s.val t.val := by
  unfold tmax
  split_ifs with c
  · exact ⟨k, (max_eq_right ((cmpT_lt h k).mp c).le).symm⟩
  · exact ⟨h, (max_eq_left (not_lt.mp fun l => c ((cmpT_lt h k).mpr l))).symm⟩

private theorem lnear_max {S : O → O} {x y : O} (n : IsNormal S) {s t : LTm}
    (h : LNear S x s) (k : LNear S y t) : LNear S (max x y) (tmax s t) := by
  obtain ⟨a, b⟩ := tmax_nf h.nf k.nf
  have e : offset S (max x y) = max (offset S x) (offset S y) := (offset_mono n).map_max
  refine ⟨a, ?_, ?_⟩ <;> rw [e, b]
  · exact max_le_max h.lo k.lo
  · rw [← max_add_add_right]; exact max_le_max h.hi k.hi

private theorem sec_mem_L (i : ℕ) (p q : LTm) (x : O) :
    p.val < sectionAfter (stage εF i) p.val q.val x ∧
    sectionAfter (stage εF i) p.val q.val x ∈ Set.range (level p.val (stage εF i) q.val) := by
  have jj := support epsilon_jump i
  exact (section_tail jj.normal jj.eps _ _ _).mp ⟨x, rfl⟩

private theorem big_key_L {i j : ℕ} {p q p' q' c : LTm} (hq' : 0 < q'.val)
    (h : LKLe i p q j p' q') (a : p.val < (LAt.mv j p' q' c).val) :
    Diag p.val (stage εF i) (LAt.mv j p' q' c).val = (LAt.mv j p' q' c).val ∨
      (q.val < (LAt.mv j p' q' c).val ∧
        sectionAfter (stage εF i) p.val q.val (LAt.mv j p' q' c).val = (LAt.mv j p' q' c).val) := by
  rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h, h'⟩
  · exact .inl (dia_stage_L h hq' a)
  · exact .inl (dia_pos_L hq' h)
  · have jj := support epsilon_jump i
    exact .inr ⟨h'.trans_le (reach_coeff jj.normal jj.eps (LAt.mv_mem i p' q' c)),
      coef_fix_L (i := i) c h h'⟩

private theorem big_near_L {i j : ℕ} {p q p' q' c : LTm} (na : (LAt.mv j p' q' c).Nf)
    (h : LKLe i p q j p' q') (a : p.val < (LAt.mv j p' q' c).val) :
    (q.val < (LAt.mv j p' q' c).val →
      LNear (sectionAfter (stage εF i) p.val q.val) (LAt.mv j p' q' c).val (.at (.mv j p' q' c) .z)) ∧
    (¬ q.val < (LAt.mv j p' q' c).val →
      LNear (sectionAfter (stage εF i) p.val q.val) (LAt.mv j p' q' c).val .z) := by
  have jj := support epsilon_jump i
  have nS := section_normal jj.normal jj.eps p.val q.val
  have one : offset (sectionAfter (stage εF i) p.val q.val) (LAt.mv j p' q' c).val =
      (LAt.mv j p' q' c).val + 1 →
      LNear (sectionAfter (stage εF i) p.val q.val) (LAt.mv j p' q' c).val (.at (.mv j p' q' c) .z) :=
    fun e => ⟨nf_atom na, by rw [e, vat, vz, add_zero]; exact le_self_add, by rw [e, vat, vz, add_zero]⟩
  rcases big_key_L na.2.2.2.1 h a with e | ⟨l, e⟩
  · obtain ⟨d1, d2, d3⟩ := diag_index jj.normal jj.eps (b := q.val) a e
    refine ⟨fun l => one (d1 l), fun l => ?_⟩
    rcases (not_lt.mp l).eq_or_lt with l | l
    · refine ⟨nz_z, ?_, ?_⟩ <;> rw [d2 l.symm, vz]
      · exact zero_le
      · rw [zero_add]
    · refine ⟨nz_z, ?_, ?_⟩ <;> rw [d3 l, vz]
      exact zero_le
  · exact ⟨fun _ => one (offset_fixed nS e), fun n => absurd l n⟩

mutual
theorem idA_spec {i : ℕ} {p q : LTm} (k : LKNf p q) :
    ∀ (a : LAt), a.Nf → LNear (sectionAfter (stage εF i) p.val q.val) a.val (idA i p q a)
  | .sd, _ => by
    have jj := support epsilon_jump i
    have nS := section_normal jj.normal jj.eps p.val q.val
    rw [idA]
    split_ifs with h1
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      have hp : p.val < coreBound := (cmpTA_lt (s := .sd) k.pos trivial).mp h1.1
      have hq : q.val < coreBound := (cmpTA_lt (s := .sd) k.coef trivial).mp h1.2
      have d1 := (diag_index jj.normal jj.eps (b := q.val) hp (core_diag i hp)).1 hq
      exact ⟨nf_atom trivial, by rw [LAt.val, d1, vat, LAt.val, vz, add_zero]; exact le_self_add,
        by rw [LAt.val, d1, vat, LAt.val, vz, add_zero]⟩
    · simp only [Bool.and_eq_true, beq_iff_eq, not_and] at h1
      by_cases hp : p.val < coreBound
      · have hnq : ¬ q.val < coreBound := fun hq =>
          h1 ((cmpTA_lt (s := .sd) k.pos trivial).mpr hp) ((cmpTA_lt (s := .sd) k.coef trivial).mpr hq)
        obtain ⟨_, d2, d3⟩ := diag_index jj.normal jj.eps (b := q.val) hp (core_diag i hp)
        rcases (not_lt.mp hnq).eq_or_lt with l | l
        · refine ⟨nz_z, ?_, ?_⟩ <;> rw [LAt.val, d2 l.symm, vz]
          · exact zero_le
          · rw [zero_add]
        · refine ⟨nz_z, ?_, ?_⟩ <;> rw [LAt.val, d3 l, vz]
          exact zero_le
      · refine lnear_zero nS ?_
        rw [LAt.val]
        exact (not_lt.mp hp).trans_lt (sec_mem_L i p q 0).1
  | .ix c, h => by
    rw [idA]
    refine lnear_congr (idT_spec k c h.1) fun x => ?_
    obtain ⟨_, m⟩ := sec_mem_L i p q x
    have fx := Wide.point_fix k.qpos (Wide.one_lt_eps (Wide.mem_eps m)) m
    rw [LAt.ix_fix]
    constructor
    · intro l
      rw [← fx] at l
      exact epsilon_jump.normal.strictMono.le_iff_le.mp l
    · intro l
      exact l.trans epsilon_jump.normal.strictMono.le_apply
  | .mv j p' q' c, h => by
    have jj := support epsilon_jump i
    have nS := section_normal jj.normal jj.eps p.val q.val
    have cp := cmpTA_lt k.pos h
    have hh := h
    obtain ⟨np', nq', nc, _, lq, lc⟩ := h
    rw [← LAt.val] at lq lc
    rw [idA]
    split_ifs with h1 h2 h3 h4
    · refine lnear_zero nS (lt_of_le_of_lt ?_ (sec_mem_L i p q 0).1)
      rw [bne_iff_ne, ne_eq, cp, not_lt] at h1
      exact h1
    · obtain ⟨rfl, rfl, rfl⟩ := h2
      have e := offset_point nS c.val
      rw [← LAt.val] at e
      exact ⟨nc, by rw [e]; exact le_self_add, by rw [e]⟩
    · have a := cp.mp (by simpa using h1)
      exact (big_near_L hh ((lklt_iff k.pos k.coef np' nq').mp h3) a).1
        ((cmpTA_lt k.coef hh).mp (by simpa using h4))
    · have a := cp.mp (by simpa using h1)
      exact (big_near_L hh ((lklt_iff k.pos k.coef np' nq').mp h3) a).2 fun l =>
        h4 (by simpa using (cmpTA_lt k.coef hh).mpr l)
    · have lt := (lkle_total (i := i) (j := j) k.pos k.coef np' nq' h2).resolve_left fun l =>
        h3 ((lklt_iff k.pos k.coef np' nq').mpr l)
      have w := lnear_max nS (lnear_max nS (idT_spec k p' np') (idT_spec k q' nq')) (idT_spec k c nc)
      refine lnear_congr w fun x => ?_
      obtain ⟨_, m⟩ := sec_mem_L i p q x
      have j' := support epsilon_jump j
      constructor
      · intro l
        rw [le_max_iff, le_max_iff]
        by_contra t
        push Not at t
        have fx := lower_fixed epsilon_jump k.qpos m lt t.1.1 t.1.2
        rw [LAt.val] at l
        exact absurd ((point_le_head j'.normal j'.eps fx t.1.1 (Wide.mem_eps m) c.val).mp l)
          (not_le.mpr t.2)
      · intro l
        rw [le_max_iff, le_max_iff] at l
        rcases l with (l | l) | l
        · exact l.trans (LAt.mv_gt j p' q' c).le
        · exact l.trans lq.le
        · exact l.trans lc.le

theorem idT_spec {i : ℕ} {p q : LTm} (k : LKNf p q) :
    ∀ (c : LTm), c.Nf → LNear (sectionAfter (stage εF i) p.val q.val) c.val (idT i p q c)
  | .z, _ => by
    have jj := support epsilon_jump i
    refine lnear_zero (section_normal jj.normal jj.eps _ _) ?_
    rw [vz]
    exact zero_le.trans_lt (sec_mem_L i p q 0).1
  | .pw e r, h => by
    rw [idT]
    refine lnear_congr (idT_spec k e h.1) fun x => ?_
    have es := Wide.mem_eps (sec_mem_L i p q x).2
    rw [tp_spec h es, tp_spec h.1 es, tp]
  | .at a r, h => by
    rw [idT]
    refine lnear_congr (idA_spec k a h.1) fun x => ?_
    have es := Wide.mem_eps (sec_mem_L i p q x).2
    rw [tp_spec h es, tp]
    exact ⟨fun ⟨b, q, l⟩ => by obtain rfl := Option.some.inj q; exact l, fun l => ⟨_, rfl, l⟩⟩
end

def idE : LAt → LTm
  | .ix c => c
  | a => .at a .z

theorem idE_spec : ∀ {a : LAt}, a.Nf → (idE a).Nf ∧ offset εF a.val = (idE a).val + 1
  | .sd, h => ⟨nf_atom h, by rw [show idE .sd = .at .sd .z from rfl, vat, vz, add_zero]; exact offset_fixed epsilon_jump.normal LAt.sd_fix⟩
  | .ix c, h => ⟨h.1, by rw [LAt.ix_fix]; exact offset_point epsilon_jump.normal c.val⟩
  | .mv i p q c, h => ⟨nf_atom h, by rw [show idE (.mv i p q c) = .at (.mv i p q c) .z from rfl, vat, vz, add_zero]; exact offset_fixed epsilon_jump.normal (LAt.mv_fix h.2.2.2.1)⟩

def mkI (c : LTm) : LAt := match c with
  | .at .sd .z => .sd
  | .at (.mv i p q d) .z => .mv i p q d
  | _ => .ix c

theorem mkI_spec {c : LTm} (h : c.Nf) : (mkI c).Nf ∧ (mkI c).val = ε_ c.val := by
  unfold mkI
  split
  · exact ⟨trivial, by rw [vat, vz, add_zero, LAt.sd_fix]⟩
  next i p q d => exact ⟨h.1, by rw [vat, vz, add_zero, LAt.mv_fix h.1.2.2.2.1]⟩
  next n1 n2 =>
    refine ⟨⟨h, fun e => ?_⟩, LAt.ix_fix c⟩
    obtain ⟨a, rfl⟩ := eps_form h (by rw [← e]; exact eps_fix _)
    cases a with
    | sd => exact n1 rfl
    | ix d =>
      rw [vat, vz, add_zero, LAt.ix_fix] at e
      exact h.1.2 (epsilon_jump.normal.strictMono.injective e)
    | mv i p q d => exact n2 _ _ _ _ rfl

/-- Normal-form constructor for `sectionAfter (stage εF i) p.val q.val c.val`, handling both
    `coreBound` (`.sd`) and higher inscribed-step fixed points (`.mv`). -/
def mkM (i : ℕ) (p q c : LTm) : LAt := match c with
  | .at .sd .z =>
      if cmpTA p .sd = .lt ∧ cmpTA q .sd = .lt then .sd else .mv i p q c
  | .at (.mv j p' q' d) .z =>
      let a := LAt.mv j p' q' d
      if cmpTA p a = .lt ∧ cmpTA q a = .lt ∧ lkltB i p q j p' q' = true then a else .mv i p q c
  | _ => .mv i p q c

theorem mkM_spec {i : ℕ} {p q c : LTm} (k : LKNf p q) (h : c.Nf) (pc : 0 < c.val) :
    (mkM i p q c).Nf ∧ (mkM i p q c).val = sectionAfter (stage εF i) p.val q.val c.val := by
  have jj := support epsilon_jump i
  have nS := section_normal jj.normal jj.eps p.val q.val
  have lq : q.val < sectionAfter (stage εF i) p.val q.val c.val :=
    (reach_coeff jj.normal jj.eps (sec_mem_L i p q 0).2).trans_lt (nS.strictMono pc)
  have go : sectionAfter (stage εF i) p.val q.val c.val ≠ c.val →
      (LAt.mv i p q c).Nf ∧ (LAt.mv i p q c).val = sectionAfter (stage εF i) p.val q.val c.val :=
    fun ne => ⟨⟨k.pos, k.coef, h, k.qpos, lq, lt_of_le_of_ne nS.strictMono.le_apply ne.symm⟩, rfl⟩
  have bad : sectionAfter (stage εF i) p.val q.val c.val = c.val →
      (c = .at .sd .z ∧ p.val < coreBound ∧ q.val < coreBound) ∨
      (∃ j p' q' d, c = .at (.mv j p' q' d) .z ∧
        p.val < (LAt.mv j p' q' d).val ∧ q.val < (LAt.mv j p' q' d).val ∧ LKLe i p q j p' q') := by
    intro e
    obtain ⟨g, m⟩ := sec_mem_L i p q c.val
    rw [e] at g m lq
    have es := Wide.mem_eps m
    have fx := Wide.point_fix k.qpos (Wide.one_lt_eps es) m
    obtain ⟨a, rfl⟩ := eps_form h es
    rw [vat, vz, add_zero] at g m lq fx e es
    cases a with
    | sd =>
      rw [LAt.val] at g lq
      exact .inl ⟨rfl, g, lq⟩
    | ix d => exact absurd rfl (ix_ne_L h.1 fx)
    | mv j p' q' d =>
      refine .inr ⟨j, p', q', d, rfl, g, lq, ?_⟩
      obtain ⟨np', nq', nc, _, lq', lc⟩ := h.1
      rw [← LAt.val] at lq' lc
      by_cases same : i = j ∧ p = p' ∧ q = q'
      · obtain ⟨rfl, rfl, rfl⟩ := same
        have e' : sectionAfter (stage εF i) p.val q.val (LAt.mv i p q d).val =
            sectionAfter (stage εF i) p.val q.val d.val := by rw [e, LAt.val]
        exact absurd (nS.strictMono.injective e') lc.ne'
      · refine (lkle_total k.pos k.coef np' nq' same).resolve_right fun lt => ?_
        have j' := support epsilon_jump j
        have f' := lower_fixed epsilon_jump k.qpos m lt (LAt.mv_gt j p' q' d) lq'
        have w := (point_le_head j'.normal j'.eps f' (LAt.mv_gt j p' q' d) es d.val).mp (by rw [LAt.val])
        exact absurd w (not_le.mpr lc)
  unfold mkM
  split
  · split_ifs with t
    · refine ⟨trivial, ?_⟩
      have a : p.val < coreBound := (cmpTA_lt (s := .sd) k.pos trivial).mp t.1
      have b : q.val < coreBound := (cmpTA_lt (s := .sd) k.coef trivial).mp t.2
      rw [vat, vz, add_zero, LAt.val]
      exact (((sectionAfter_cmp_of_diag jj.normal jj.eps (b := q.val) (c := coreBound) a
        (core_diag i a)).2.2 b).2.1 rfl).symm
    · refine go fun e => t ?_
      rcases bad e with ⟨_, a, b⟩ | ⟨_, _, _, _, eq, _⟩
      · exact ⟨(cmpTA_lt (s := .sd) k.pos trivial).mpr a, (cmpTA_lt (s := .sd) k.coef trivial).mpr b⟩
      · cases eq
  next j p' q' d =>
    have np := h.1
    dsimp only
    split_ifs with t
    · refine ⟨np, ?_⟩
      have a := (cmpTA_lt k.pos np).mp t.1
      have b := (cmpTA_lt k.coef np).mp t.2.1
      rw [vat, vz, add_zero]
      rcases big_key_L np.2.2.2.1 ((lklt_iff k.pos k.coef np.1 np.2.1).mp t.2.2) a with e | e
      · exact (((sectionAfter_cmp_of_diag jj.normal jj.eps (b := q.val)
          (c := (LAt.mv j p' q' d).val) a e).2.2 b).2.1 rfl).symm
      · exact e.2.symm
    · refine go fun e => t ?_
      rcases bad e with ⟨eq, _⟩ | ⟨j1, p1, q1, d1, eq, a, b, l⟩
      · cases eq
      · injection eq with eq _
        injection eq with e1 e2 e3 e4
        subst e1 e2 e3 e4
        exact ⟨(cmpTA_lt k.pos np).mpr a, (cmpTA_lt k.coef np).mpr b,
          (lklt_iff k.pos k.coef np.1 np.2.1).mpr l⟩
  next n1 n2 =>
    refine go fun e => ?_
    rcases bad e with ⟨eq, _⟩ | ⟨_, _, _, _, eq, _⟩
    · exact n1 eq
    · exact n2 _ _ _ _ eq

/-- The epsilon number `d` places after `a` in the step `k`. -/
def outA : LSK → LAt → LTm → LAt
  | none, a, d => mkI (add (idE a) d)
  | some (i, p, q), a, d => mkM i p q (add (idA i p q a) d)

/-- **Exact rank of a row in `LAt`/`LTm`**, for any step `k : LSK` (including low-part and non-epsilon steps). -/
theorem outA_spec : ∀ {k : LSK} {a : LAt} {d : LTm}, LSNf k → a.Nf → d.Nf → ω ≤ d.val →
    (outA k a d).Nf ∧ (outA k a d).val = lgf k (offset (lgf k) a.val + d.val)
  | none, a, d, _, ha, hd, om => by
    obtain ⟨n, e⟩ := idE_spec ha
    obtain ⟨n', e'⟩ := add_spec n hd
    obtain ⟨n'', e''⟩ := mkI_spec n'
    refine ⟨n'', ?_⟩
    change (mkI _).val = ε_ (offset εF a.val + d.val)
    rw [e'', e', e, add_assoc, Ordinal.one_add_of_omega0_le om]
  | some (i, p, q), a, d, hk, ha, hd, om => by
    have jj := support epsilon_jump i
    have N := idA_spec (i := i) hk a ha
    obtain ⟨n', e'⟩ := add_spec N.nf hd
    have pd := omega0_pos.trans_le om
    obtain ⟨n'', e''⟩ := mkM_spec (i := i) hk n' (by rw [e']; exact pd.trans_le le_add_self)
    refine ⟨n'', ?_⟩
    change (mkM i p q _).val =
      level p.val (stage εF i) q.val (offset (level p.val (stage εF i) q.val) a.val + d.val)
    rw [rank_via_section jj.normal jj.eps hk.qpos a.val om, e'', e']
    congr 1
    refine le_antisymm (add_le_add_left N.lo _) ((add_le_add_left N.hi _).trans_eq ?_)
    rw [add_assoc, Ordinal.one_add_of_omega0_le om]

end IndexAndOutput

/-! ## Section 5: Unrestricted inscribed-step soundness, concrete low-part examples, and axiom audit -/

section SoundnessAndExamples

/-- Unrestricted inscribed-step `Jumps`: works for any normal-form `p, q : LTm` (`0 < q.val`),
    including `p.val < coreBound`, `q.val < coreBound`, and non-epsilon ranks `ω ^ e`. -/
theorem low_part_inscribed_jumps {i : ℕ} {P Q : Pat} {p q : LTm}
    (hp : Block P p.val) (hq : Block Q q.val) :
    Jumps (inscribe (atBlock P) Q (lifted epsStep i)) (level p.val (stage εF i) q.val) :=
  BOPath.Above.Product.linked_level hp hq (support epsilon_jump i)

/-- Example 1: Low-part closing below `coreBound` (`p = 1`, `q = 1`, `c = ω`). -/
def lowAtom0 : LAt := mkM 0 oneT oneT omT

theorem lowAtom0_eq : lowAtom0 = .mv 0 oneT oneT omT := rfl

theorem lowAtom0_spec : lowAtom0.Nf ∧ lowAtom0.val = sectionAfter (stage εF 0) 1 1 ω := by
  have hk : LKNf oneT oneT := ⟨oneT_spec.1, oneT_spec.1, by rw [oneT_spec.2]; exact zero_lt_one⟩
  have h := mkM_spec (i := 0) hk omT_spec.1 (by rw [omT_spec.2]; exact omega0_pos)
  simpa [lowAtom0, oneT_spec.2, omT_spec.2] using h

theorem lowAtom0_lt_core : lowAtom0.val < coreBound :=
  (cmpA_lt (s := .sd) lowAtom0_spec.1 (trivial : LAt.sd.Nf)).mp rfl

theorem lowAtom0_below_height : lowAtom0.val < height εF :=
  lowAtom0.low

/-- Example 2: Non-epsilon low-part closing (`p = 1`, `q = ω`, `c = ω`). -/
def nonEpsAtom : LAt := mkM 0 oneT omT omT

theorem nonEpsAtom_eq : nonEpsAtom = .mv 0 oneT omT omT := rfl

theorem nonEpsAtom_spec : nonEpsAtom.Nf ∧ nonEpsAtom.val = sectionAfter (stage εF 0) 1 ω ω := by
  have hk : LKNf oneT omT := ⟨oneT_spec.1, omT_spec.1, by rw [omT_spec.2]; exact omega0_pos⟩
  have h := mkM_spec (i := 0) hk omT_spec.1 (by rw [omT_spec.2]; exact omega0_pos)
  simpa [nonEpsAtom, oneT_spec.2, omT_spec.2] using h

theorem nonEpsAtom_lt_core : nonEpsAtom.val < coreBound :=
  (cmpA_lt (s := .sd) nonEpsAtom_spec.1 (trivial : LAt.sd.Nf)).mp rfl

/-- Example 3: Mixed closing above `coreBound` (`p = 1 < coreBound`, `q = coreBound`, `c = ω`). -/
def mixedAtom : LAt := mkM 0 oneT (.at .sd .z) omT

theorem mixedAtom_eq : mixedAtom = .mv 0 oneT (.at .sd .z) omT := rfl

theorem mixedAtom_spec :
    mixedAtom.Nf ∧ mixedAtom.val = sectionAfter (stage εF 0) 1 coreBound ω := by
  have hk : LKNf oneT (.at .sd .z) :=
    ⟨oneT_spec.1, nf_atom (trivial : LAt.sd.Nf), by rw [vat, vz, add_zero, LAt.val]; exact LAt.sd.val_pos⟩
  have h := mkM_spec (i := 0) hk omT_spec.1 (by rw [omT_spec.2]; exact omega0_pos)
  simpa [mixedAtom, oneT_spec.2, omT_spec.2, vat, vz, LAt.val] using h

theorem core_lt_mixedAtom : coreBound < mixedAtom.val :=
  (cmpA_lt (t := .sd) (trivial : LAt.sd.Nf) mixedAtom_spec.1).mp rfl

/-- Example 4: Iterated closing reusing a non-epsilon low-part closing as position part
    (`p = nonEpsAtom`, `q = ω`, `c = ω` at stage `1`). -/
def iterAtom : LAt := mkM 1 (.at nonEpsAtom .z) omT omT

theorem iterAtom_spec :
    iterAtom.Nf ∧ iterAtom.val = sectionAfter (stage εF 1) nonEpsAtom.val ω ω := by
  have hk : LKNf (.at nonEpsAtom .z) omT :=
    ⟨nf_atom nonEpsAtom_spec.1, omT_spec.1, by rw [omT_spec.2]; exact omega0_pos⟩
  have h := mkM_spec (i := 1) hk omT_spec.1 (by rw [omT_spec.2]; exact omega0_pos)
  simpa [iterAtom, omT_spec.2, vat, vz] using h

/-- Example 5: Row output (`outA`) over a low-part non-epsilon base `nonEpsAtom`
    with low-part non-epsilon step `(0, 1, ω)` and infinite offset `ω`. -/
def lowRowOut : LAt := outA (some (0, oneT, omT)) nonEpsAtom omT

theorem lowRowOut_spec :
    lowRowOut.Nf ∧
    lowRowOut.val = level 1 (stage εF 0) ω (offset (level 1 (stage εF 0) ω) nonEpsAtom.val + ω) := by
  have hk : LSNf (some (0, oneT, omT)) := ⟨oneT_spec.1, omT_spec.1, by rw [omT_spec.2]; exact omega0_pos⟩
  have h := outA_spec hk nonEpsAtom_spec.1 omT_spec.1 (by rw [omT_spec.2])
  simpa [lowRowOut, lgf, oneT_spec.2, omT_spec.2] using h

/-- Exact decidable strict chain verified by kernel reduction (`rfl`) and `cmpA_lt`. -/
theorem example_strict_chain :
    lowAtom0.val < nonEpsAtom.val ∧
    nonEpsAtom.val < iterAtom.val ∧
    iterAtom.val < coreBound ∧
    coreBound < mixedAtom.val ∧
    mixedAtom.val < height εF :=
  ⟨(cmpA_lt lowAtom0_spec.1 nonEpsAtom_spec.1).mp rfl,
   (cmpA_lt nonEpsAtom_spec.1 iterAtom_spec.1).mp rfl,
   (cmpA_lt (s := .sd) iterAtom_spec.1 (trivial : LAt.sd.Nf)).mp rfl,
   core_lt_mixedAtom,
   mixedAtom.low⟩

end SoundnessAndExamples

#print axioms core_stage
#print axioms core_diag
#print axioms cmpA_spec
#print axioms cmpT_spec
#print axioms LAt.inj
#print axioms LTm.inj
#print axioms LAt.low
#print axioms LTm.low
#print axioms add_spec
#print axioms pow_spec
#print axioms mulPow_spec
#print axioms noteO_spec
#print axioms ofWideAt_nf
#print axioms ofWideTm_nf
#print axioms idA_spec
#print axioms idT_spec
#print axioms mkM_spec
#print axioms outA_spec
#print axioms low_part_inscribed_jumps
#print axioms example_strict_chain

end LogicUnity.CrossRepo.GeminiCrossRootLowPartTerms
