import LogicUnity.CrossRepo.GeminiCrossRootEpsTransfinite

/-!
# CROSS-ROOT: transfinite Veblen `φ(ω + k, ·)` engine and epsilon table up to `φ(ω + 1, φ(ω, 0))`

Advances `GeminiCrossRootEpsTransfinite` (which stopped at `φ(ω, φ(ω, 0))`) and the
`φ(ω + 1, 0)` barrier into the `φ(ω + k, ·)` hierarchy, self-contained against the
repository as-is:

* **Part 1 (`fVebOmAdd`, `phiOmTwo`, `stair`, `phiOm`, `phiOm1Zero`)**: Defines
  `fVebOmAdd k = φ(ω + k, ·)` for all `k : ℕ` (`fVebOmAdd 0 = fVebOm`,
  `fVebOmAdd (k + 1) = deriv (fVebOmAdd k)`) and `phiOmTwo = ⨆ k, fVebOmAdd k 0 = φ(ω · 2, 0)`,
  proves normality, fixed-point identities, staircase cofinality, interval extraction, and
  supremum continuity of `phiOm k a` and `phiOm1Zero`.
* **Part 2 (`feedOm`, `segOm`, `levelOm_bundle`, `lift_rankOm1Zero`, `emitOm1Zero`)**:
  Defines the `(k + 4)`-row segment `feedOm k` (`feedOm 0 p = stepOmPure p ++ [back p (p + 3)]`,
  `feedOm (k + 1) p = feedOm k p ++ [back p (p + k + 4)]`) and proves simultaneously by
  induction on `k` that `feedOm k` steps `φ(ω + k + 1, a)`, `closeAt · (feedOm k)` advances
  `φ(ω + k + 1, a)` to `φ(ω + k + 1, a + 1)`, and `segOm k V = placed (feedOm k) V` lifts
  to `phiOm k a b` for every `Block V b`. Also proves `lift_rankOm1Zero` for
  `omegaBase ++ segOm 0 V 8` and the `emitOm1Zero` digit machine for `φ(ω + 1, y)`.
* **Part 3 (`phiOmPlusOneTopTape`, `phiOmPlusOneTopWalk`, `phiOmPlusOneTop_lt_core`)**:
  Proves that the 12-row tape `phiOmPlusOneTopTape := omegaBase ++ segOm 0 omegaBase 8`
  has exact rank `phiOmPlusOneTop := φ(ω + 1, φ(ω, 0))`, is reached in 18 literal steps
  from both `stem ++ factorRows` and `rawStep (stem ++ factorRows) 0`, and satisfies
  `phiOmPlusOneTop < coreBound`.
* **Part 4 (`phiOmPlusOneTopTab`)**: Computable `AtomsOk epsStep` table covering every
  epsilon number below `φ(ω + 1, φ(ω, 0))`.
* **Part 5 (`tabOmPlusOneTop`, `names_tabOmPlusOneTop`, `namesC_of_phiOmPlusOneTop_gap`)**:
  Joins with `tabW`, establishes `Open.Names (NamedC tabOmPlusOneTop)` and product/power
  settling below `φ(ω + 1, φ(ω, 0))`, and narrows the remaining `NamesC` gap to
  `[φ(ω + 1, φ(ω, 0)), coreBound)`.
-/

set_option linter.all false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

namespace LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo

open Ordinal
open LogicUnity.TrackA hiding phiOmega
open LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawBLPWellFormed RawPointerWords RawStableFrontier RawCallOrder RawLiteralReach
open RawRankCutCertificates RawAffineTransient RawTransientClosure
open BOPath BOPath.Above BOPath.Above.Words PointerCover.Stack
open BOPath.Above.Product hiding feed
open LogicUnity.CrossRepo.RoadCrossRoot
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Comp RoadCrossRoot.Open
open RoadCrossRoot.Compose RoadCrossRoot.Compose.EpsTab RoadCrossRoot.Compose.EpsLow
open RoadCrossRoot.Compose.EpsZeta
open RoadCrossRoot.Calc.Gen
open DotCrossRootGapEmit DotCrossRootIterEpsLibrary DotCrossRootIterEpsDigits DotCrossRootIterEpsCompile
open Alexander313.Carlson (coreBound)
open BOGainMultiplication (stub)
open GeminiCrossRootFreeBaseVeblen
open GeminiCrossRootEpsTransfinite
open Order (IsNormal IsSuccLimit)
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## Part 1: The `φ(ω + k, ·)` hierarchy, staircases, and `phiOm` / `phiOm1Zero` -/

/-- `fVebOmAdd k = φ(ω + k, ·)`: iterated Veblen derivative starting from `fVebOm = φ(ω, ·)`. -/
noncomputable def fVebOmAdd : ℕ → O → O
  | 0 => fVebOm
  | k + 1 => deriv (fVebOmAdd k)

/-- `φ(ω + 1, 0) = deriv fVebOm 0`. -/
noncomputable abbrev phiOmPlusOne : O := fVebOmAdd 1 0

/-- `φ(ω + 1, φ(ω, 0))`: target ordinal reached by `phiOmPlusOneTopTape`. -/
noncomputable def phiOmPlusOneTop : O := fVebOmAdd 1 (fVebOm 0)

/-- `φ(ω · 2, 0) = ⨆ k, φ(ω + k, 0)`. -/
noncomputable def phiOmTwo : O := ⨆ k : ℕ, fVebOmAdd k 0

theorem fVebOmAdd_zero : fVebOmAdd 0 = fVebOm := rfl

theorem fVebOmAdd_normal : ∀ k : ℕ, IsNormal (fVebOmAdd k)
  | 0 => fVebOm_normal
  | k + 1 => isNormal_deriv (fVebOmAdd k)

theorem fVebOmAdd_fix (k : ℕ) (a : O) :
    fVebOmAdd k (fVebOmAdd (k + 1) a) = fVebOmAdd (k + 1) a :=
  deriv_fp (fVebOmAdd_normal k) a

theorem fVebOm_fix_fVebOmAdd : ∀ (k : ℕ) (a : O),
    fVebOm (fVebOmAdd (k + 1) a) = fVebOmAdd (k + 1) a
  | 0, a => fVebOmAdd_fix 0 a
  | k + 1, a => by
    have h1 := fVebOm_fix_fVebOmAdd k (fVebOmAdd (k + 2) a)
    rwa [fVebOmAdd_fix (k + 1) a] at h1

theorem fVeb_fix_fVebOmAdd (j : ℕ) : ∀ (k : ℕ) (a : O),
    fVeb j (fVebOmAdd k a) = fVebOmAdd k a
  | 0, a => fVeb_fix_fVebOm j a
  | k + 1, a => by
    have h1 := fVeb_fix_fVebOmAdd j k (fVebOmAdd (k + 1) a)
    rwa [fVebOmAdd_fix k a] at h1

theorem fVebOmAdd_pos (k : ℕ) (a : O) : 0 < fVebOmAdd k a := by
  have h := fVeb_fix_fVebOmAdd 0 k a
  rw [← h]
  exact fVeb_pos 0 _

theorem fVebOmAdd_add_lt {k : ℕ} {a x y : O}
    (hx : x < fVebOmAdd k a) (hy : y < fVebOmAdd k a) :
    x + y < fVebOmAdd k a := by
  have h := fVeb_fix_fVebOmAdd 0 k a
  rw [← h] at hx hy ⊢
  exact fVeb_add_lt hx hy

theorem omega0_mul_fVebOmAdd (k : ℕ) (a : O) : ω * fVebOmAdd k a = fVebOmAdd k a := by
  have h := fVeb_fix_fVebOmAdd 0 k a
  rw [← h]
  exact omega0_mul_fVeb 0 _

theorem fVebOmAdd_isSuccLimit (k : ℕ) (a : O) : IsSuccLimit (fVebOmAdd k a) := by
  have h := fVeb_fix_fVebOmAdd 0 k a
  rw [← h]
  exact fVeb_isSuccLimit 0 _

theorem omega0_lt_fVebOmAdd (k : ℕ) (a : O) : ω < fVebOmAdd k a := by
  have h := fVeb_fix_fVebOmAdd 0 k a
  rw [← h]
  exact (omega0_lt_fVeb 0 _).trans_le (le_rfl)

/-- General staircase for a normal function `f`: `x ↦ x + f x`. -/
noncomputable def stair (f : O → O) (a : O) : ℕ → O
  | 0 => a
  | n + 1 => stair f a n + f (stair f a n)

theorem stair_zero (f : O → O) (a : O) : stair f a 0 = a := rfl
theorem stair_succ (f : O → O) (a : O) (n : ℕ) :
    stair f a (n + 1) = stair f a n + f (stair f a n) := rfl

theorem stair_mono (f : O → O) (a : O) : Monotone (stair f a) := by
  intro m n h
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans le_self_add

theorem stair_strictMono {f : O → O} (hpos : ∀ x, 0 < f x) (a : O) :
    StrictMono (stair f a) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [stair_succ]
  exact lt_add_of_pos_right _ (hpos _)

theorem stair_lt_deriv_zero {k : ℕ} {a : O} (ha : a < fVebOmAdd (k + 1) 0) :
    ∀ n : ℕ, stair (fVebOmAdd k) a n < fVebOmAdd (k + 1) 0
  | 0 => ha
  | n + 1 => by
    have ih := stair_lt_deriv_zero ha n
    have h1 : fVebOmAdd k (stair (fVebOmAdd k) a n) < fVebOmAdd (k + 1) 0 := by
      rw [← fVebOmAdd_fix k 0]
      exact (fVebOmAdd_normal k).strictMono ih
    exact fVebOmAdd_add_lt ih h1

theorem iSup_fVebOmAdd_stair_zero (k : ℕ) :
    (⨆ m : ℕ, fVebOmAdd k (stair (fVebOmAdd k) 0 (2 ^ (m + 1)))) = fVebOmAdd (k + 1) 0 := by
  apply le_antisymm
  · refine Ordinal.iSup_le fun m => ?_
    rw [← fVebOmAdd_fix k 0]
    exact (fVebOmAdd_normal k).monotone
      (stair_lt_deriv_zero (fVebOmAdd_pos (k + 1) 0) (2 ^ (m + 1))).le
  · rw [fVebOmAdd, Ordinal.deriv_zero_right]
    refine Ordinal.nfp_le_fp (fVebOmAdd_normal k).monotone zero_le ?_
    rw [(fVebOmAdd_normal k).map_iSup bddAbove_of_small]
    refine Ordinal.iSup_le fun m => ?_
    have h1 : fVebOmAdd k (stair (fVebOmAdd k) 0 (2 ^ (m + 1))) ≤
        stair (fVebOmAdd k) 0 (2 ^ (m + 1) + 1) := by
      rw [stair_succ]; exact le_add_left le_rfl
    have h2 : 2 ^ (m + 1) + 1 ≤ 2 ^ (m + 2) := by
      have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      rw [pow_succ 2 (m + 1)]; omega
    exact ((fVebOmAdd_normal k).monotone (h1.trans (stair_mono _ 0 h2))).trans
      (Ordinal.le_iSup (fun j => fVebOmAdd k (stair (fVebOmAdd k) 0 (2 ^ (j + 1)))) (m + 1))

theorem stair_lt_deriv_succ (k : ℕ) (a : O) :
    ∀ n : ℕ, stair (fVebOmAdd k) (fVebOmAdd (k + 1) a) n < fVebOmAdd (k + 1) (a + 1)
  | 0 => (fVebOmAdd_normal (k + 1)).strictMono (lt_add_one a)
  | n + 1 => by
    have ih := stair_lt_deriv_succ k a n
    have h1 : fVebOmAdd k (stair (fVebOmAdd k) (fVebOmAdd (k + 1) a) n) <
        fVebOmAdd (k + 1) (a + 1) := by
      rw [← fVebOmAdd_fix k (a + 1)]
      exact (fVebOmAdd_normal k).strictMono ih
    exact fVebOmAdd_add_lt ih h1

theorem iSup_fVebOmAdd_stair_succ (k : ℕ) (a : O) :
    (⨆ m : ℕ, fVebOmAdd k (stair (fVebOmAdd k) (fVebOmAdd (k + 1) a) (2 ^ (m + 1)))) =
      fVebOmAdd (k + 1) (a + 1) := by
  apply le_antisymm
  · refine Ordinal.iSup_le fun m => ?_
    rw [← fVebOmAdd_fix k (a + 1)]
    exact (fVebOmAdd_normal k).monotone (stair_lt_deriv_succ k a (2 ^ (m + 1))).le
  · rw [fVebOmAdd, ← Order.succ_eq_add_one, Ordinal.deriv_succ]
    have hgt : Order.succ (fVebOmAdd (k + 1) a) ≤
        ⨆ m : ℕ, fVebOmAdd k (stair (fVebOmAdd k) (fVebOmAdd (k + 1) a) (2 ^ (m + 1))) := by
      rw [Order.succ_le_iff]
      have h0 : fVebOmAdd (k + 1) a < stair (fVebOmAdd k) (fVebOmAdd (k + 1) a) (2 ^ (0 + 1)) :=
        stair_strictMono (fVebOmAdd_pos k) (fVebOmAdd (k + 1) a) (by decide : 0 < 2 ^ (0 + 1))
      exact h0.trans_le (((fVebOmAdd_normal k).strictMono.id_le _).trans
        (Ordinal.le_iSup (fun j => fVebOmAdd k (stair (fVebOmAdd k) (fVebOmAdd (k + 1) a) (2 ^ (j + 1)))) 0))
    refine Ordinal.nfp_le_fp (fVebOmAdd_normal k).monotone hgt ?_
    rw [(fVebOmAdd_normal k).map_iSup bddAbove_of_small]
    refine Ordinal.iSup_le fun m => ?_
    have h1 : fVebOmAdd k (stair (fVebOmAdd k) (fVebOmAdd (k + 1) a) (2 ^ (m + 1))) ≤
        stair (fVebOmAdd k) (fVebOmAdd (k + 1) a) (2 ^ (m + 1) + 1) := by
      rw [stair_succ]; exact le_add_left le_rfl
    have h2 : 2 ^ (m + 1) + 1 ≤ 2 ^ (m + 2) := by
      have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      rw [pow_succ 2 (m + 1)]; omega
    exact ((fVebOmAdd_normal k).monotone (h1.trans (stair_mono _ _ h2))).trans
      (Ordinal.le_iSup (fun j => fVebOmAdd k (stair (fVebOmAdd k) (fVebOmAdd (k + 1) a) (2 ^ (j + 1)))) (m + 1))

/-- Interval extraction for `fVebOmAdd k`. -/
theorem split_fVebOmAdd (k : ℕ) {c b z : O}
    (hlo : fVebOmAdd k c ≤ z) (hhi : z < fVebOmAdd k (c + b)) :
    ∃ y < b, fVebOmAdd k (c + y) ≤ z ∧ z < fVebOmAdd k (c + (y + 1)) := by
  have hn : IsNormal (fun i => fVebOmAdd k (c + i)) :=
    (fVebOmAdd_normal k).comp (isNormal_add_right c)
  have hne : ({i : O | z < fVebOmAdd k (c + i)}).Nonempty := ⟨b, hhi⟩
  set s := sInf {i : O | z < fVebOmAdd k (c + i)} with hs
  have hs_mem : z < fVebOmAdd k (c + s) := csInf_mem hne
  have hs_le : s ≤ b := csInf_le' hhi
  have hbelow : ∀ i < s, fVebOmAdd k (c + i) ≤ z := fun i hi =>
    not_lt.mp fun hlt => absurd (csInf_le' (s := {i | z < fVebOmAdd k (c + i)}) hlt)
      (not_le.mpr (hs ▸ hi))
  rcases Ordinal.zero_or_succ_or_isSuccLimit s with h0 | ⟨y, hy⟩ | hlim
  · rw [h0, add_zero] at hs_mem; exact absurd hlo (not_le.mpr hs_mem)
  · have hys : y < s := by rw [← hy]; exact Order.lt_succ y
    have hy1 : y + 1 = s := by rw [← Order.succ_eq_add_one, hy]
    exact ⟨y, hys.trans_le hs_le, hbelow y hys, hy1 ▸ hs_mem⟩
  · exact absurd ((hn.le_iff_forall_le hlim).mpr hbelow) (not_le.mpr hs_mem)

/-- One-step jump for `feedOm k` at `fVebOmAdd (k + 1) a`. -/
noncomputable def step1Om (k : ℕ) (a : O) : O :=
  fVebOmAdd k (fVebOmAdd (k + 1) a + fVebOmAdd (k + 1) a)

/-- Scalar rank map for `segOm k` on `fVebOmAdd (k + 1) a`. -/
noncomputable def phiOm (k : ℕ) (a b : O) : O :=
  if b = 1 then step1Om k a else fVebOmAdd (k + 1) (a + b / ω)

theorem phiOm_unit (k : ℕ) (a : O) : phiOm k a 1 = step1Om k a := by simp [phiOm]

theorem phiOm_mul {k : ℕ} {a q : O} (p : 0 < q) : phiOm k a (ω * q) = fVebOmAdd (k + 1) (a + q) := by
  have h : (1 : O) < ω * q := one_lt_omega0.trans_le (Ordinal.le_mul_left _ p)
  rw [phiOm, if_neg h.ne', Ordinal.mul_div_cancel _ omega0_ne_zero]

theorem phiOm_unit_low (k : ℕ) (a : O) : fVebOmAdd (k + 1) a ≤ step1Om k a := by
  dsimp [step1Om]
  conv_lhs => rw [← fVebOmAdd_fix k a]
  exact (fVebOmAdd_normal k).monotone le_self_add

theorem phiOm_unit_high (k : ℕ) (a : O) : step1Om k a ≤ fVebOmAdd (k + 1) (a + 1) := by
  dsimp [step1Om]
  have hlt : fVebOmAdd (k + 1) a < fVebOmAdd (k + 1) (a + 1) :=
    (fVebOmAdd_normal (k + 1)).strictMono (lt_add_one a)
  have hsum : fVebOmAdd (k + 1) a + fVebOmAdd (k + 1) a < fVebOmAdd (k + 1) (a + 1) :=
    fVebOmAdd_add_lt hlt hlt
  exact ((fVebOmAdd_normal k).monotone hsum.le).trans_eq (fVebOmAdd_fix k (a + 1))

theorem phiOm_sup (k : ℕ) (a : O) (g : ℕ → O)
    (h : ∀ n, g n = 1 ∨ ∃ q : O, 0 < q ∧ g n = ω * q)
    (l : 1 < ⨆ n, g n) :
    phiOm k a (⨆ n, g n) = ⨆ n, phiOm k a (g n) := by
  let q : ℕ → O := fun n => g n / ω
  have hq : ∀ n, g n = 1 ∧ q n = 0 ∨ 0 < q n ∧ g n = ω * q n := by
    intro n
    rcases h n with e | ⟨b, p, e⟩
    · exact .inl ⟨e, by dsimp [q]; rw [e, div_eq_zero_of_lt one_lt_omega0]⟩
    · have v : q n = b := by dsimp [q]; rw [e, Ordinal.mul_div_cancel _ omega0_ne_zero]
      exact .inr ⟨v.symm ▸ p, by rw [v, e]⟩
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp l
  have mp : 0 < q m := ((hq m).resolve_left (fun e => hm.ne' e.1)).1
  have Q : 0 < ⨆ n, q n := mp.trans_le (Ordinal.le_iSup _ m)
  have eq : (⨆ n, g n) = ω * (⨆ n, q n) := by
    rw [Ordinal.mul_iSup]
    apply le_antisymm
    · refine Ordinal.iSup_le fun n => ?_
      rcases hq n with e | e
      · rw [e.1]
        exact (one_lt_omega0.trans_le (Ordinal.le_mul_left _ mp)).le.trans (Ordinal.le_iSup _ m)
      · rw [e.2]; exact Ordinal.le_iSup _ n
    · refine Ordinal.iSup_le fun n => ?_
      rcases hq n with e | e
      · rw [e.2, mul_zero]; exact zero_le
      · rw [← e.2]; exact Ordinal.le_iSup _ n
  rw [eq, phiOm_mul Q]
  have hn : IsNormal (fun x => fVebOmAdd (k + 1) (a + x)) :=
    (fVebOmAdd_normal (k + 1)).comp (isNormal_add_right a)
  apply le_antisymm
  · rw [hn.map_iSup bddAbove_of_small]
    refine Ordinal.iSup_le fun n => ?_
    rcases hq n with e | e
    · rw [e.2, add_zero]
      have h1 : fVebOmAdd (k + 1) a ≤ fVebOmAdd (k + 1) (a + q m) :=
        (fVebOmAdd_normal (k + 1)).monotone le_self_add
      have h2 : fVebOmAdd (k + 1) (a + q m) = phiOm k a (g m) := by
        rw [← phiOm_mul mp, ← ((hq m).resolve_left (fun e' => hm.ne' e'.1)).2]
      exact h1.trans (h2 ▸ Ordinal.le_iSup _ m)
    · rw [← phiOm_mul e.1, ← e.2]
      exact Ordinal.le_iSup _ n
  · refine Ordinal.iSup_le fun n => ?_
    rcases hq n with e | e
    · rw [e.1, phiOm_unit]
      have hQ1 : (1 : O) ≤ ⨆ i, q i := Order.one_le_iff_pos.mpr Q
      exact (phiOm_unit_high k a).trans
        ((fVebOmAdd_normal (k + 1)).monotone (add_le_add_right hQ1 a))
    · rw [e.2, phiOm_mul e.1]
      exact (fVebOmAdd_normal (k + 1)).monotone (add_le_add_right (Ordinal.le_iSup _ n) a)

/-- Scalar rank map for `omegaBase ++ segOm 0 V 8` (where `omegaBase` has rank `fVebOm 0`). -/
noncomputable def phiOm1Zero (b : O) : O :=
  if b = 1 then fVebOm (fVebOm 0) else fVebOmAdd 1 (b / ω - 1)

theorem phiOm1Zero_unit : phiOm1Zero 1 = fVebOm (fVebOm 0) := by simp [phiOm1Zero]

theorem phiOm1Zero_mul {q : O} (p : 0 < q) :
    phiOm1Zero (ω * q) = fVebOmAdd 1 (q - 1) := by
  have h : (1 : O) < ω * q := one_lt_omega0.trans_le (Ordinal.le_mul_left _ p)
  rw [phiOm1Zero, if_neg h.ne', Ordinal.mul_div_cancel _ omega0_ne_zero]

theorem phiOm1Zero_unit_lt : fVebOm (fVebOm 0) < fVebOmAdd 1 0 := by
  have h0 : fVebOm 0 < fVebOmAdd 1 0 := by
    have : fVebOm (stair fVebOm 0 2) ≤ fVebOmAdd 1 0 := by
      rw [← iSup_fVebOmAdd_stair_zero 0]
      exact Ordinal.le_iSup (fun m => fVebOm (stair fVebOm 0 (2 ^ (m + 1)))) 0
    exact (fVebOm_normal.strictMono (stair_strictMono fVebOm_pos 0 (by decide : 0 < 2))).trans_le this
  rw [← fVebOmAdd_fix 0 0]
  exact fVebOm_normal.strictMono h0

theorem phiOm1Zero_sup (g : ℕ → O)
    (h : ∀ n, g n = 1 ∨ ∃ q : O, 0 < q ∧ g n = ω * q)
    (l : 1 < ⨆ n, g n) :
    phiOm1Zero (⨆ n, g n) = ⨆ n, phiOm1Zero (g n) := by
  let q : ℕ → O := fun n => g n / ω
  have hq : ∀ n, g n = 1 ∧ q n = 0 ∨ 0 < q n ∧ g n = ω * q n := by
    intro n
    rcases h n with e | ⟨b, p, e⟩
    · exact .inl ⟨e, by dsimp [q]; rw [e, div_eq_zero_of_lt one_lt_omega0]⟩
    · have v : q n = b := by dsimp [q]; rw [e, Ordinal.mul_div_cancel _ omega0_ne_zero]
      exact .inr ⟨v.symm ▸ p, by rw [v, e]⟩
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp l
  have mp : 0 < q m := ((hq m).resolve_left (fun e => hm.ne' e.1)).1
  have Q : 0 < ⨆ n, q n := mp.trans_le (Ordinal.le_iSup _ m)
  have eq : (⨆ n, g n) = ω * (⨆ n, q n) := by
    rw [Ordinal.mul_iSup]
    apply le_antisymm
    · refine Ordinal.iSup_le fun n => ?_
      rcases hq n with e | e
      · rw [e.1]
        exact (one_lt_omega0.trans_le (Ordinal.le_mul_left _ mp)).le.trans (Ordinal.le_iSup _ m)
      · rw [e.2]; exact Ordinal.le_iSup _ n
    · refine Ordinal.iSup_le fun n => ?_
      rcases hq n with e | e
      · rw [e.2, mul_zero]; exact zero_le
      · rw [← e.2]; exact Ordinal.le_iSup _ n
  rw [eq, phiOm1Zero_mul Q]
  have hsub_eq : (⨆ n, q n) - 1 = ⨆ n, (q n - 1) := by
    apply le_antisymm
    · rw [Ordinal.sub_le]
      refine Ordinal.iSup_le fun n => ?_
      rcases hq n with e | e
      · rw [e.2]; exact zero_le
      · have h1 : (1 : O) ≤ q n := Order.one_le_iff_pos.mpr e.1
        calc q n = 1 + (q n - 1) := (Ordinal.add_sub_cancel_of_le h1).symm
          _ ≤ 1 + ⨆ i, (q i - 1) := add_le_add_right (Ordinal.le_iSup _ n) 1
    · refine Ordinal.iSup_le fun n => ?_
      rw [Ordinal.sub_le]
      exact (Ordinal.le_iSup _ n).trans (Ordinal.le_add_sub _ _)
  rw [hsub_eq]
  apply le_antisymm
  · rw [(fVebOmAdd_normal 1).map_iSup bddAbove_of_small]
    refine Ordinal.iSup_le fun n => ?_
    rcases hq n with e | e
    · rw [e.2, Ordinal.zero_sub]
      have h1 : fVebOmAdd 1 0 ≤ fVebOmAdd 1 (q m - 1) :=
        (fVebOmAdd_normal 1).monotone zero_le
      have h2 : fVebOmAdd 1 (q m - 1) = phiOm1Zero (g m) := by
        rw [← phiOm1Zero_mul mp, ← ((hq m).resolve_left (fun e' => hm.ne' e'.1)).2]
      exact h1.trans (h2 ▸ Ordinal.le_iSup _ m)
    · rw [← phiOm1Zero_mul e.1, ← e.2]
      exact Ordinal.le_iSup _ n
  · refine Ordinal.iSup_le fun n => ?_
    rcases hq n with e | e
    · rw [e.1, phiOm1Zero_unit]
      exact phiOm1Zero_unit_lt.le.trans ((fVebOmAdd_normal 1).monotone zero_le)
    · rw [e.2, phiOm1Zero_mul e.1]
      exact (fVebOmAdd_normal 1).monotone (Ordinal.le_iSup _ n)

/-! ## Part 2: The `feedOm k` / `segOm k` hierarchy (`φ(ω + k + 1, ·)`) and `emitOm1Zero` -/

/-- `(k + 4)`-row segment stepping `φ(ω + k + 1, ·)`:
`feedOm 0 p = stepOmPure p ++ [back p (p + 3)]` (4 rows),
`feedOm (k + 1) p = feedOm k p ++ [back p (p + k + 4)]`. -/
def feedOm : ℕ → ℕ → Pat
  | 0, p => stepOmPure p ++ [back p (p + 3)]
  | k + 1, p => feedOm k p ++ [back p (p + k + 4)]

theorem feedOm_len : ∀ (k p : ℕ), (feedOm k p).length = k + 4
  | 0, _ => rfl
  | k + 1, p => by simp [feedOm, feedOm_len k p]

theorem feedOm_pos (k p : ℕ) : 0 < (feedOm k p).length := by
  rw [feedOm_len]; omega

theorem feedOm_segment : ∀ k : ℕ, Segment (feedOm k)
  | 0 => by
    refine ⟨fun j hj => ?_, fun j g c e l d => ?_⟩
    · obtain ⟨t, ht⟩ := stepOmPure_segment.head j hj
      exact ⟨t ++ [back j (j + 3)], by simp [feedOm, ht]⟩
    · simp only [feedOm, liftAt, List.map_append, List.map_cons, List.map_nil]
      have hs := stepOmPure_segment.shift j g c e l d
      simp only [liftAt] at hs
      rw [hs]
      congr 1; congr 1
      simp only [back, mapRow, sh, List.map_cons, List.map_nil,
        show 3 < c by omega, show 4 < c by omega,
        show ¬ j < c by omega, show ¬ j + 3 < c by omega, show ¬ j + 3 + 1 < c by omega,
        ite_true, ite_false]
      congr 1; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  | k + 1 => by
    have ih := feedOm_segment k
    refine ⟨fun j hj => ?_, fun j g c e l d => ?_⟩
    · obtain ⟨t, ht⟩ := ih.head j hj
      exact ⟨t ++ [back j (j + k + 4)], by simp [feedOm, ht]⟩
    · simp only [feedOm, liftAt, List.map_append, List.map_cons, List.map_nil]
      have hs := ih.shift j g c e l d
      simp only [liftAt] at hs
      rw [hs]
      congr 1; congr 1
      simp only [back, mapRow, sh, List.map_cons, List.map_nil,
        show 3 < c by omega, show 4 < c by omega,
        show ¬ j < c by omega, show ¬ j + k + 4 < c by omega,
        show ¬ j + k + 4 + 1 < c by omega, ite_true, ite_false]
      congr 1; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Placed `φ(ω + k + 1, ·)` segment: `segOm k V = placed (feedOm k) V`. -/
def segOm (k : ℕ) (V : Pat) : ℕ → Pat := Product.placed (feedOm k) V

theorem segOm_segment (k : ℕ) (V : Pat) : Segment (segOm k V) :=
  (feedOm_segment k).placed V

theorem shift_eqOmAdd (k : ℕ) (U V : Pat) :
    U ++ segOm k V (slot U) = layer (slot U - 3) (U ++ feedOm k (slot U)) V := by
  rw [segOm, place_at]

theorem segOm_nil (k p : ℕ) : segOm k [] p = feedOm k p := by
  simp [segOm, Product.placed, relabel]

theorem segOm_mono (k : ℕ) {B X : Pat} (j : ℕ) (h : X <+: B) :
    segOm k X j <+: segOm k B j := by
  obtain ⟨Y, rfl⟩ := h
  exact ⟨relabel (j - 3) (j - 4 + (feedOm k j).length) Y, by
    simp [segOm, Product.placed, relabel, List.append_assoc]⟩

theorem segOm_atom (k : ℕ) (U : Pat) (l : 0 < U.length) :
    U ++ segOm k [nodeRow 3 4] (slot U) = closeAt U (feedOm k (slot U)) := by
  have h : U ++ Product.placed (feedOm k) ([] ++ [nodeRow 3 (slot [])]) (slot U) =
      closeAt U (Product.placed (feedOm k) [] (slot U)) :=
    Product.place_first (feedOm_segment k) l
  simpa [segOm, Product.placed, relabel, slot_eq] using h

private theorem block_split' {V : Pat} {b : O} (hV : Block V b) :
    b = 1 ∨ ∃ q : O, 0 < q ∧ b = ω * q := by
  obtain ⟨s, rfl⟩ := block_pow hV
  rcases eq_zero_or_pos s with rfl | sp
  · exact .inl (opow_zero ω)
  · refine .inr ⟨ω ^ (s - 1), opow_pos _ omega0_pos, ?_⟩
    rw [← opow_one_add, Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr sp)]

private def LiftSmallerOmAdd (k : ℕ) (P : Pat) : Prop :=
  ∀ ⦃W : Pat⦄ ⦃c : O⦄, Block W c → ∀ ⦃X⦄, StepR rawStep X P →
    Reaches X (stem ++ W) →
    ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOmAdd (k + 1) a) → 0 < U.length →
      Block (U ++ segOm k W (slot U)) (phiOm k a c)

private theorem LiftSmallerOmAdd.short {k : ℕ} {P W : Pat} {c : O} (ih : LiftSmallerOmAdd k P)
    (hW : Block W c) (e : Reaches P (stem ++ W)) (ne : P ≠ stem ++ W)
    {U : Pat} {a : O} (h : Block U (fVebOmAdd (k + 1) a)) (l : 0 < U.length) :
    Block (U ++ segOm k W (slot U)) (phiOm k a c) := by
  cases e with
  | refl => exact False.elim (ne rfl)
  | tail w r => exact ih hW r w h l

private theorem LiftSmallerOmAdd.prev {k : ℕ} {P U : Pat} {a : O} (ih : LiftSmallerOmAdd k P)
    (h : Block U (fVebOmAdd (k + 1) a)) (l : 0 < U.length) :
    Prev (slot U - 3) (U ++ feedOm k (slot U)) (phiOm k a) P := by
  intro W c hW X e z
  rw [← shift_eqOmAdd]
  exact ih hW e z h l

private theorem buildOmAdd {k : ℕ}
    (hfeed : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOmAdd (k + 1) a) → 0 < U.length →
      Block (U ++ feedOm k (slot U)) (step1Om k a))
    (hclose : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOmAdd (k + 1) a) → 0 < U.length →
      Block (closeAt U (feedOm k (slot U))) (fVebOmAdd (k + 1) (a + 1)))
    {V : Pat} {b : O} (hV : Block V b) (ih : LiftSmallerOmAdd k (stem ++ V))
    {U : Pat} {a : O} (h : Block U (fVebOmAdd (k + 1) a)) (l : 0 < U.length) :
    Block (U ++ segOm k V (slot U)) (phiOm k a b) := by
  rcases nil_or_last V with rfl | ⟨D, t, rfl⟩
  · rw [hasRankRaw_unique hV.rank unit.rank, phiOm_unit, segOm_nil]
    exact hfeed h l
  have v := hV.root.valid
  rw [← List.append_assoc] at v
  rcases Form.view (rowAt_last v) (hV.linked t (by simp)) with z | ⟨p, lo, fit, rfl⟩
  · rw [shift_eqOmAdd]
    exact transfer_m (φ := phiOm k a) (hfeed h l) hV z (ih.prev h l)
  rcases lo.eq_or_lt with rfl | e
  · have hsD : (stem ++ D).length + 1 = slot D := rfl
    rw [hsD] at hV ih ⊢
    obtain ⟨c, j, re⟩ := hV.prefix
    have ne : stem ++ (D ++ [nodeRow 3 (slot D)]) ≠ stem ++ D := by
      intro eq; have := congrArg List.length eq; simp at this
    have small : ∀ {X : Pat} {z : O}, Block X (fVebOmAdd (k + 1) z) → 0 < X.length →
        Block (X ++ segOm k D (slot X)) (phiOm k z c) := fun f n => ih.short j re ne f n
    have bE := hasRankRaw_unique hV.rank j.first.rank
    rcases block_split' j with cE | ⟨q, qp, cE⟩
    · have hDn : D = [] := by
        rcases List.eq_nil_or_concat D with rfl | ⟨_, _, rfl⟩
        · rfl
        · exact False.elim ((j.large (by simp)).ne' cE)
      subst D
      rw [bE, cE, one_mul, show (ω : O) = ω * 1 by rw [mul_one], phiOm_mul zero_lt_one]
      change Block (U ++ segOm k [nodeRow 3 4] (slot U)) (fVebOmAdd (k + 1) (a + 1))
      rw [segOm_atom k U l]
      exact hclose h l
    · have F : Acts (segOm k D) (fVebOmAdd (k + 1)) q := by
        intro X z f n
        change Block (X ++ segOm k D (slot X)) (fVebOmAdd (k + 1) (z + q))
        rw [← phiOm_mul (k := k) (a := z) qp, ← cE]
        exact small f n
      rw [bE, cE, mul_assoc, phiOm_mul (mul_pos qp omega0_pos)]
      rw [segOm, Product.place_first (feedOm_segment k) l]
      exact (segOm_segment k D).close_rank F (fVebOmAdd_normal (k + 1)) h l
  · have hsD : (stem ++ D).length + 1 = slot D := rfl
    rw [hsD] at hV ih fit ⊢
    have h4D : 4 ≤ slot D := by rw [slot_eq]; omega
    have base : Block (U ++ feedOm k (slot U)) (step1Om k a) := hfeed h l
    have hist := ih.prev h l
    obtain ⟨_, j, _⟩ := hV.prefix
    obtain ⟨z, g⟩ := node_tags (pivot := slot U - 3) (U := U ++ feedOm k (slot U)) (D := D)
      (by omega : 3 ≤ p) h4D
    obtain ⟨f, q, rfl, eq, r⟩ := rank_lim z hV.rank
    have match' := fun m => later_calls (pivot := slot U - 3) base j.root.valid j.linked
      (by omega : 4 ≤ p) fit h4D (m + 1)
    have hf : ∀ m, f m = 1 ∨ ∃ y : O, 0 < y ∧ f m = ω * y := by
      intro m
      obtain ⟨W, eW, _, lk⟩ := match' m (q m) (eq m)
      have sw : rawStep (stem ++ (D ++ [nodeRow p (slot D)])) m = some (q m) := by
        simpa [rawStep, z] using eq m
      exact block_split' (V := W) ⟨lk, eW ▸ hV.root.child sw, eW ▸ r m⟩
    choose w step safe ranked using fun m => hist.matched (m := m) hV.root (r m)
      (by simpa [rawStep, z] using eq m) (eq m) (match' m)
    rw [shift_eqOmAdd]
    apply assemble base hV (limit_free g fun m => ⟨_, step m, safe m⟩)
    rw [phiOm_sup k a f hf (hV.large (by simp))]
    exact .lim _ w g step ranked

private theorem accessibleOmAdd {k : ℕ}
    (hfeed : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOmAdd (k + 1) a) → 0 < U.length →
      Block (U ++ feedOm k (slot U)) (step1Om k a))
    (hclose : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOmAdd (k + 1) a) → 0 < U.length →
      Block (closeAt U (feedOm k (slot U))) (fVebOmAdd (k + 1) (a + 1)))
    {P : Pat} (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → Reaches P (stem ++ V) →
      ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOmAdd (k + 1) a) → 0 < U.length →
        Block (U ++ segOm k V (slot U)) (phiOm k a b) := by
  induction w with
  | intro P _ ih =>
    intro V b hV r
    cases r with
    | refl =>
      intro U a h l
      exact buildOmAdd hfeed hclose hV (fun W c q X e z => ih X e q z) h l
    | tail w e => exact ih _ e hV w

/-- Advancing any `Block W (fVebOm x)` by `feedOm 0` adds `fVebOm x` to the index. -/
theorem feedOm_zero_step {W : Pat} {x : O} (hW : Block W (fVebOm x)) (lW : 0 < W.length) :
    Block (W ++ feedOm 0 (slot W)) (fVebOm (x + fVebOm x)) := by
  have h1 : Block (W ++ stepOmPure (slot W)) (fVebOm (x + 1)) := stepOmPure_rank hW lW
  have h2 : Block (W ++ segOmPure W (slot W)) (fVebOm (x + fVebOm x)) := lift_rankOm hW hW lW
  rw [shift_eqOm] at h2
  have hslot : slot (W ++ stepOmPure (slot W)) = slot W + 3 := by
    rw [slot_add, stepOmPure_len]
  have heq : W ++ feedOm 0 (slot W) =
      (W ++ stepOmPure (slot W)) ++ [back (slot W) (slot (W ++ stepOmPure (slot W)))] := by
    rw [hslot]; simp [feedOm, List.append_assoc]
  rw [heq]
  exact back_block hW h1 lW (stepOmPure_pos (slot W)) (stepOmPure_segment.head _ (slot_gt lW)) h2

/-- `feedOm 0` descends in place to `W ++ segOmPure W (slot W)`. -/
theorem inplace_feedOm_zero {W : Pat} {x : O} (hW : Block W (fVebOm x)) (lW : 0 < W.length) :
    InPlace (W ++ feedOm 0 (slot W)) (W ++ segOmPure W (slot W)) := by
  have h1 : Block (W ++ stepOmPure (slot W)) (fVebOm (x + 1)) := stepOmPure_rank hW lW
  rw [shift_eqOm]
  have hslot : slot (W ++ stepOmPure (slot W)) = slot W + 3 := by
    rw [slot_add, stepOmPure_len]
  have heq : W ++ feedOm 0 (slot W) =
      (W ++ stepOmPure (slot W)) ++ [back (slot W) (slot (W ++ stepOmPure (slot W)))] := by
    rw [hslot]; simp [feedOm, List.append_assoc]
  rw [heq]
  exact inplace_back hW h1 lW (stepOmPure_pos (slot W)) (.refl _)

/-- The `φ(ω + k + 1, ·)` bundle proved simultaneously by induction on `k`. -/
private structure LevelOmBundle (k : ℕ) : Prop where
  feed_rk : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOmAdd (k + 1) a) → 0 < U.length →
    Block (U ++ feedOm k (slot U)) (step1Om k a)
  close_rk : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOmAdd (k + 1) a) → 0 < U.length →
    Block (closeAt U (feedOm k (slot U))) (fVebOmAdd (k + 1) (a + 1))
  lift_rk : ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b →
    ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOmAdd (k + 1) a) → 0 < U.length →
      Block (U ++ segOm k V (slot U)) (phiOm k a b)

private theorem levelOm_bundle : ∀ k : ℕ, LevelOmBundle k
  | 0 => by
    have hf : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOmAdd 1 a) → 0 < U.length →
        Block (U ++ feedOm 0 (slot U)) (step1Om 0 a) := by
      intro U a h l
      have h' : Block U (fVebOm (fVebOmAdd 1 a)) := (fVebOm_fix_fVebOmAdd 0 a).symm ▸ h
      have hs := feedOm_zero_step h' l
      rwa [fVebOm_fix_fVebOmAdd 0 a] at hs
    have hc : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOmAdd 1 a) → 0 < U.length →
        Block (closeAt U (feedOm 0 (slot U))) (fVebOmAdd 1 (a + 1)) := by
      intro U a h l
      have seq_rk : ∀ m : ℕ, Block (Product.sequence U (feedOm 0 (slot U)) m)
          (fVebOm (stair fVebOm (fVebOmAdd 1 a) m)) := by
        intro m
        induction m with
        | zero =>
          simp only [Product.sequence, RawTransientClosure.copies, List.append_nil,
            stair_zero, fVebOm_fix_fVebOmAdd 0 a]
          exact h
        | succ m ihm =>
          rw [(feedOm_segment 0).repeat_step l m, stair_succ]
          exact feedOm_zero_step ihm (by simp only [Product.sequence, List.length_append]; omega)
      have h1 : Block (U ++ feedOm 0 (slot U)) (fVebOm (stair fVebOm (fVebOmAdd 1 a) 1)) := by
        simpa [Product.sequence, RawTransientClosure.copies_one] using seq_rk 1
      rw [← iSup_fVebOmAdd_stair_succ 0 a]
      exact Block.close h1 (feedOm_pos 0 (slot U)) fun m => seq_rk (2 ^ (m + 1))
    exact ⟨hf, hc, fun V b hV U a h l =>
      accessibleOmAdd hf hc (raw_calls_accessible hV.rank) hV (.refl _) h l⟩
  | k + 1 => by
    have ih := levelOm_bundle k
    have step_feed : ∀ ⦃W : Pat⦄ ⦃x : O⦄, Block W (fVebOmAdd (k + 1) x) → 0 < W.length →
        Block (W ++ feedOm (k + 1) (slot W)) (fVebOmAdd (k + 1) (x + fVebOmAdd (k + 1) x)) := by
      intro W x hW lW
      have h1 : Block (W ++ feedOm k (slot W)) (step1Om k x) := ih.feed_rk hW lW
      have h2 : Block (W ++ segOm k W (slot W)) (phiOm k x (fVebOmAdd (k + 1) x)) :=
        ih.lift_rk hW hW lW
      have hphi : phiOm k x (fVebOmAdd (k + 1) x) = fVebOmAdd (k + 1) (x + fVebOmAdd (k + 1) x) := by
        conv_lhs => rw [← omega0_mul_fVebOmAdd (k + 1) x]
        exact phiOm_mul (fVebOmAdd_pos (k + 1) x)
      rw [hphi, shift_eqOmAdd] at h2
      have hslot : slot (W ++ feedOm k (slot W)) = slot W + k + 4 := by
        rw [slot_add, feedOm_len]; omega
      have heq : W ++ feedOm (k + 1) (slot W) =
          (W ++ feedOm k (slot W)) ++ [back (slot W) (slot (W ++ feedOm k (slot W)))] := by
        rw [hslot]; simp [feedOm, List.append_assoc]
      rw [heq]
      exact back_block hW h1 lW (feedOm_pos k (slot W))
        ((feedOm_segment k).head _ (slot_gt lW)) h2
    have hf : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOmAdd (k + 2) a) → 0 < U.length →
        Block (U ++ feedOm (k + 1) (slot U)) (step1Om (k + 1) a) := by
      intro U a h l
      have h' : Block U (fVebOmAdd (k + 1) (fVebOmAdd (k + 2) a)) :=
        (fVebOmAdd_fix (k + 1) a).symm ▸ h
      have hs := step_feed h' l
      rwa [fVebOmAdd_fix (k + 1) a] at hs
    have hc : ∀ ⦃U : Pat⦄ ⦃a : O⦄, Block U (fVebOmAdd (k + 2) a) → 0 < U.length →
        Block (closeAt U (feedOm (k + 1) (slot U))) (fVebOmAdd (k + 2) (a + 1)) := by
      intro U a h l
      have seq_rk : ∀ m : ℕ, Block (Product.sequence U (feedOm (k + 1) (slot U)) m)
          (fVebOmAdd (k + 1) (stair (fVebOmAdd (k + 1)) (fVebOmAdd (k + 2) a) m)) := by
        intro m
        induction m with
        | zero =>
          simp only [Product.sequence, RawTransientClosure.copies, List.append_nil,
            stair_zero, fVebOmAdd_fix (k + 1) a]
          exact h
        | succ m ihm =>
          rw [(feedOm_segment (k + 1)).repeat_step l m, stair_succ]
          exact step_feed ihm (by simp only [Product.sequence, List.length_append]; omega)
      have h1 : Block (U ++ feedOm (k + 1) (slot U))
          (fVebOmAdd (k + 1) (stair (fVebOmAdd (k + 1)) (fVebOmAdd (k + 2) a) 1)) := by
        simpa [Product.sequence, RawTransientClosure.copies_one] using seq_rk 1
      rw [← iSup_fVebOmAdd_stair_succ (k + 1) a]
      exact Block.close h1 (feedOm_pos (k + 1) (slot U)) fun m => seq_rk (2 ^ (m + 1))
    exact ⟨hf, hc, fun V b hV U a h l =>
      accessibleOmAdd hf hc (raw_calls_accessible hV.rank) hV (.refl _) h l⟩

/-- For all `k : ℕ`, `feedOm k` steps `φ(ω + k + 1, a)` to `step1Om k a`. -/
theorem feedOm_rank (k : ℕ) {U : Pat} {a : O} (h : Block U (fVebOmAdd (k + 1) a)) (l : 0 < U.length) :
    Block (U ++ feedOm k (slot U)) (step1Om k a) := (levelOm_bundle k).feed_rk h l

/-- For all `k : ℕ`, `closeAt U (feedOm k (slot U))` advances `φ(ω + k + 1, a)` to `φ(ω + k + 1, a + 1)`. -/
theorem closeOm_rank (k : ℕ) {U : Pat} {a : O} (h : Block U (fVebOmAdd (k + 1) a)) (l : 0 < U.length) :
    Block (closeAt U (feedOm k (slot U))) (fVebOmAdd (k + 1) (a + 1)) := (levelOm_bundle k).close_rk h l

/-- **The `φ(ω + k + 1, ·)` lifting theorem** for all `k : ℕ`. -/
theorem lift_rankOmAdd (k : ℕ) {V U : Pat} {b a : O} (hV : Block V b)
    (h : Block U (fVebOmAdd (k + 1) a)) (l : 0 < U.length) :
    Block (U ++ segOm k V (slot U)) (phiOm k a b) :=
  (levelOm_bundle k).lift_rk hV h l

theorem lift_actOm (k : ℕ) {V : Pat} {q : O} (qp : 0 < q) (hV : Block V (ω * q)) :
    Acts (segOm k V) (fVebOmAdd (k + 1)) q := by
  intro U a h l
  change Block (U ++ segOm k V (slot U)) (fVebOmAdd (k + 1) (a + q))
  rw [← phiOm_mul (k := k) (a := a) qp]
  exact lift_rankOmAdd k hV h l

theorem segOm_inplace (k : ℕ) {U B X : Pat} {a b : O}
    (h : Block U (fVebOmAdd (k + 1) a)) (l : 0 < U.length) (r : Block B b) (d : InPlace B X) :
    InPlace (U ++ segOm k B (slot U)) (U ++ segOm k X (slot U)) := by
  rw [shift_eqOmAdd, shift_eqOmAdd]
  exact InPlace.layered (feedOm_rank k h l) d r

/-! ### Lifting `segOm 0` over `omegaBase` (`rank φ(ω, 0)`) -/

/-- `omegaBase ++ feedOm 0 8 = omegaTop`. -/
theorem omegaBase_feedOm_zero : omegaBase ++ feedOm 0 8 = omegaTop := by
  simp [omegaTop, feedOm, List.append_assoc]

/-- Iterating `feedOm 0` on `omegaBase`. -/
def omegaIter (n : ℕ) : Pat := Product.sequence omegaBase (feedOm 0 8) n

theorem omegaIter_zero : omegaIter 0 = omegaBase := by
  simp [omegaIter, Product.sequence, RawTransientClosure.copies]

theorem omegaIter_succ (n : ℕ) :
    omegaIter (n + 1) = omegaIter n ++ feedOm 0 (slot (omegaIter n)) := by
  simpa [omegaIter, omegaBase, slot_eq] using
    (feedOm_segment 0).repeat_step (U := omegaBase) (by decide) n

theorem omegaIter_pos (n : ℕ) : 0 < (omegaIter n).length := by
  simp [omegaIter, Product.sequence, omegaBase]

theorem omegaIter_rank : ∀ n : ℕ, Block (omegaIter n) (fVebOm (stair fVebOm 0 n))
  | 0 => by simpa [omegaIter_zero, stair_zero] using omegaBase_rank
  | n + 1 => by
    rw [omegaIter_succ, stair_succ]
    exact feedOm_zero_step (omegaIter_rank n) (omegaIter_pos n)

theorem omegaBase_close_feedOm_zero :
    Block (closeAt omegaBase (feedOm 0 8)) (fVebOmAdd 1 0) := by
  rw [← iSup_fVebOmAdd_stair_zero 0]
  have h1 : Block (omegaBase ++ feedOm 0 8) (fVebOm (stair fVebOm 0 1)) := by
    simpa [omegaIter, Product.sequence, RawTransientClosure.copies_one] using omegaIter_rank 1
  exact Block.close h1 (feedOm_pos 0 8) fun m => omegaIter_rank (2 ^ (m + 1))

private def LiftSmallerOm1Zero (P : Pat) : Prop :=
  ∀ ⦃W : Pat⦄ ⦃c : O⦄, Block W c → ∀ ⦃X⦄, StepR rawStep X P →
    Reaches X (stem ++ W) →
    Block (omegaBase ++ segOm 0 W 8) (phiOm1Zero c)

private theorem LiftSmallerOm1Zero.short {P W : Pat} {c : O} (ih : LiftSmallerOm1Zero P)
    (hW : Block W c) (e : Reaches P (stem ++ W)) (ne : P ≠ stem ++ W) :
    Block (omegaBase ++ segOm 0 W 8) (phiOm1Zero c) := by
  cases e with
  | refl => exact False.elim (ne rfl)
  | tail w r => exact ih hW r w

private theorem LiftSmallerOm1Zero.prev {P : Pat} (ih : LiftSmallerOm1Zero P) :
    Prev (slot omegaBase - 3) (omegaBase ++ feedOm 0 8) phiOm1Zero P := by
  intro W c hW X e z
  have hsh : omegaBase ++ segOm 0 W 8 = layer (slot omegaBase - 3) (omegaBase ++ feedOm 0 8) W := by
    simpa [omegaBase, slot_eq] using shift_eqOmAdd 0 omegaBase W
  rw [← hsh]
  exact ih hW e z

private theorem buildOm1Zero {V : Pat} {b : O} (hV : Block V b)
    (ih : LiftSmallerOm1Zero (stem ++ V)) :
    Block (omegaBase ++ segOm 0 V 8) (phiOm1Zero b) := by
  have hbase : Block (omegaBase ++ feedOm 0 8) (phiOm1Zero 1) := by
    rw [omegaBase_feedOm_zero, phiOm1Zero_unit]
    simpa [phiOmTop, fVebOm_zero] using omegaTop_rank
  have hsh : ∀ W, omegaBase ++ segOm 0 W 8 =
      layer (slot omegaBase - 3) (omegaBase ++ feedOm 0 8) W := fun W => by
    simpa [omegaBase, slot_eq] using shift_eqOmAdd 0 omegaBase W
  rcases nil_or_last V with rfl | ⟨D, t, rfl⟩
  · rw [hasRankRaw_unique hV.rank unit.rank, segOm_nil]
    exact hbase
  have v := hV.root.valid
  rw [← List.append_assoc] at v
  rcases Form.view (rowAt_last v) (hV.linked t (by simp)) with z | ⟨p, lo, fit, rfl⟩
  · rw [hsh]
    exact transfer_m (φ := phiOm1Zero) hbase hV z ih.prev
  rcases lo.eq_or_lt with rfl | e
  · have hsD : (stem ++ D).length + 1 = slot D := rfl
    rw [hsD] at hV ih ⊢
    obtain ⟨c, j, re⟩ := hV.prefix
    have ne : stem ++ (D ++ [nodeRow 3 (slot D)]) ≠ stem ++ D := by
      intro eq; have := congrArg List.length eq; simp at this
    have small : Block (omegaBase ++ segOm 0 D 8) (phiOm1Zero c) := ih.short j re ne
    have bE := hasRankRaw_unique hV.rank j.first.rank
    rcases block_split' j with cE | ⟨q, qp, cE⟩
    · have hDn : D = [] := by
        rcases List.eq_nil_or_concat D with rfl | ⟨_, _, rfl⟩
        · rfl
        · exact False.elim ((j.large (by simp)).ne' cE)
      subst D
      rw [bE, cE, one_mul, show (ω : O) = ω * 1 by rw [mul_one], phiOm1Zero_mul zero_lt_one,
        Ordinal.sub_self]
      have hat : omegaBase ++ segOm 0 [nodeRow 3 4] 8 = closeAt omegaBase (feedOm 0 8) := by
        simpa [omegaBase, slot_eq] using segOm_atom 0 omegaBase (by decide)
      simp only [List.nil_append, slot_eq, List.length_nil, Nat.add_zero]
      rw [hat]
      exact omegaBase_close_feedOm_zero
    · have hfirst : Block (omegaBase ++ segOm 0 D 8) (fVebOmAdd 1 (q - 1)) := by
        rwa [cE, phiOm1Zero_mul qp] at small
      have hact : Acts (segOm 0 D) (fVebOmAdd 1) q := lift_actOm 0 qp (cE ▸ j)
      have hseq : ∀ k : ℕ, Block (Product.sequence omegaBase (segOm 0 D 8) (k + 1))
          (fVebOmAdd 1 ((q - 1) + q * (k : O))) := by
        intro k
        induction k with
        | zero =>
          simpa [Product.sequence, RawTransientClosure.copies_one, mul_zero, add_zero] using hfirst
        | succ k ihk =>
          have hslot_om : slot omegaBase = 8 := by decide
          have hstep : Product.sequence omegaBase (segOm 0 D 8) (k + 1 + 1) =
              Product.sequence omegaBase (segOm 0 D 8) (k + 1) ++
                segOm 0 D (slot (Product.sequence omegaBase (segOm 0 D 8) (k + 1))) := by
            simpa [hslot_om] using (segOm_segment 0 D).repeat_step (U := omegaBase) (by decide) (k + 1)
          rw [hstep]
          have hlen : 0 < (Product.sequence omegaBase (segOm 0 D 8) (k + 1)).length := by
            simp [Product.sequence, omegaBase]
          have hnext := hact ihk hlen
          rwa [add_assoc, show q * (k : O) + q = q * ((k + 1 : ℕ) : O) by
            push_cast; rw [mul_add, mul_one]] at hnext
      have hsup : (⨆ m : ℕ, fVebOmAdd 1 ((q - 1) + q * ((2 ^ (m + 1) - 1 : ℕ) : O))) =
          fVebOmAdd 1 (q * ω - 1) := by
        have hqom : q * ω - 1 = q * ω := by
          have h1 : (1 : O) + q * ω = q * ω := by
            have hle : ω ≤ q * ω := Ordinal.le_mul_right ω qp
            calc (1 : O) + q * ω
                = 1 + (ω + (q * ω - ω)) := by rw [Ordinal.add_sub_cancel_of_le hle]
              _ = (1 + ω) + (q * ω - ω) := by rw [add_assoc]
              _ = ω + (q * ω - ω) := by rw [Ordinal.add_omega0 one_lt_omega0]
              _ = q * ω := Ordinal.add_sub_cancel_of_le hle
          conv_lhs => rw [← h1]
          exact Ordinal.add_sub_cancel 1 (q * ω)
        rw [hqom, ← (fVebOmAdd_normal 1).map_iSup bddAbove_of_small]
        congr 1
        apply le_antisymm
        · refine Ordinal.iSup_le fun m => ?_
          have h1 : (q - 1) ≤ q := Ordinal.sub_le_self q 1
          have h2 : (q - 1) + q * ((2 ^ (m + 1) - 1 : ℕ) : O) ≤
              q + q * ((2 ^ (m + 1) - 1 : ℕ) : O) := add_le_add_left h1 _
          have h3 : q + q * ((2 ^ (m + 1) - 1 : ℕ) : O) = q * ((2 ^ (m + 1) : ℕ) : O) := by
            have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
            calc q + q * ((2 ^ (m + 1) - 1 : ℕ) : O)
                = q * (1 + ((2 ^ (m + 1) - 1 : ℕ) : O)) := by rw [mul_add, mul_one]
              _ = q * ((1 + (2 ^ (m + 1) - 1) : ℕ) : O) := by push_cast; rfl
              _ = q * ((2 ^ (m + 1) : ℕ) : O) := by rw [Nat.add_sub_of_le hp]
          exact (h2.trans_eq h3).trans (mul_le_mul_left' (nat_lt_omega0 _).le q)
        · rw [← Ordinal.iSup_natCast, Ordinal.mul_iSup]
          refine Ordinal.iSup_le fun n => ?_
          have hn : n ≤ 2 ^ (n + 1) - 1 := by
            have := Nat.lt_two_pow_self (n := n + 1)
            omega
          exact (mul_le_mul_left' (Nat.cast_le.mpr hn) q).trans
            ((le_add_left le_rfl).trans (Ordinal.le_iSup _ n))
      rw [bE, cE, mul_assoc, phiOm1Zero_mul (mul_pos qp omega0_pos), ← hsup]
      have hpf : omegaBase ++ segOm 0 (D ++ [nodeRow 3 (slot D)]) 8 =
          closeAt omegaBase (segOm 0 D 8) := by
        simpa [segOm, omegaBase, slot_eq] using
          Product.place_first (feedOm_segment 0) (U := omegaBase) (V := D) (by decide)
      rw [hpf]
      refine Block.close hfirst ((segOm_segment 0 D).pos (by decide)) fun m => ?_
      have hp : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have hsub : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel hp
      simpa [hsub] using hseq (2 ^ (m + 1) - 1)
  · have hsD : (stem ++ D).length + 1 = slot D := rfl
    rw [hsD] at hV ih fit ⊢
    have h4D : 4 ≤ slot D := by rw [slot_eq]; omega
    have hist := ih.prev
    obtain ⟨_, j, _⟩ := hV.prefix
    obtain ⟨z, g⟩ := node_tags (pivot := slot omegaBase - 3) (U := omegaBase ++ feedOm 0 8) (D := D)
      (by omega : 3 ≤ p) h4D
    obtain ⟨f, q, rfl, eq, r⟩ := rank_lim z hV.rank
    have match' := fun m => later_calls (pivot := slot omegaBase - 3) hbase j.root.valid j.linked
      (by omega : 4 ≤ p) fit h4D (m + 1)
    have hf : ∀ m, f m = 1 ∨ ∃ y : O, 0 < y ∧ f m = ω * y := by
      intro m
      obtain ⟨W, eW, _, lk⟩ := match' m (q m) (eq m)
      have sw : rawStep (stem ++ (D ++ [nodeRow p (slot D)])) m = some (q m) := by
        simpa [rawStep, z] using eq m
      exact block_split' (V := W) ⟨lk, eW ▸ hV.root.child sw, eW ▸ r m⟩
    choose w step safe ranked using fun m => hist.matched (m := m) hV.root (r m)
      (by simpa [rawStep, z] using eq m) (eq m) (match' m)
    rw [hsh]
    apply assemble hbase hV (limit_free g fun m => ⟨_, step m, safe m⟩)
    rw [phiOm1Zero_sup f hf (hV.large (by simp))]
    exact .lim _ w g step ranked

private theorem accessibleOm1Zero {P : Pat} (w : Acc (StepR rawStep) P) :
    ∀ ⦃V : Pat⦄ ⦃b : O⦄, Block V b → Reaches P (stem ++ V) →
      Block (omegaBase ++ segOm 0 V 8) (phiOm1Zero b) := by
  induction w with
  | intro P _ ih =>
    intro V b hV r
    cases r with
    | refl => exact buildOm1Zero hV (fun W c q X e z => ih X e q z)
    | tail w e => exact ih _ e hV w

/-- **The `omegaBase` + `segOm 0` lifting theorem**: for every `Block V b`,
`omegaBase ++ segOm 0 V 8` has exact rank `phiOm1Zero b`. -/
theorem lift_rankOm1Zero {V : Pat} {b : O} (hV : Block V b) :
    Block (omegaBase ++ segOm 0 V 8) (phiOm1Zero b) :=
  accessibleOm1Zero (raw_calls_accessible hV.rank) hV (.refl _)

theorem segOm0_inplace_omegaBase {B X : Pat} {b : O}
    (r : Block B b) (d : InPlace B X) :
    InPlace (omegaBase ++ segOm 0 B 8) (omegaBase ++ segOm 0 X 8) := by
  have hsh : ∀ W, omegaBase ++ segOm 0 W 8 =
      layer (slot omegaBase - 3) (omegaBase ++ feedOm 0 8) W := fun W => by
    simpa [omegaBase, slot_eq] using shift_eqOmAdd 0 omegaBase W
  rw [hsh, hsh]
  exact InPlace.layered (by rw [omegaBase_feedOm_zero]; exact omegaTop_rank) d r

/-! ### `φ(ω + 1, ·)` digit emission `emitOm1` and `emitOm1Zero` -/

theorem digitOm1 {U B X : Pat} {a b x : O}
    (h : Block U (fVebOmAdd 1 a)) (l : 0 < U.length) (r : Block B b) (xp : 0 < x)
    (v : Block X (ω * x)) (d : InPlace B (RoadCrossRoot.Calc.initial X)) (m : ℕ) :
    let W := Product.sequence U (segOm 0 X (slot U)) m
    Block W (fVebOmAdd 1 (a + x * (m : O))) ∧ 0 < W.length ∧
      InPlace (U ++ segOm 0 B (slot U)) (W ++ segOm 0 X (slot W)) := by
  have s := segOm_segment 0 X
  have act := lift_actOm 0 xp v
  refine ⟨s.repeat_rank act h l m, by simp only [Product.sequence, List.length_append]; omega, ?_⟩
  have down := segOm_inplace 0 h l r d
  change InPlace _ (U ++ Product.placed (feedOm 0) (RoadCrossRoot.Calc.initial X) (slot U)) at down
  rw [RoadCrossRoot.Calc.initial, Product.place_first (feedOm_segment 0) l] at down
  refine down.trans (inplace_close (act h l) (s.pos (slot_gt l)) l m ?_)
  refine .pre ?_ (.refl _)
  have u : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self (n := m + 1)).le
  have w := sequence_mono (U := U) (V := segOm 0 X (slot U)) u
  rw [s.repeat_step l m] at w
  exact w

/-- Digit emission for `φ(ω + 1, ·)` starting from any block of rank `φ(ω + 1, a)`. -/
def emitOm1 : Pat → Digits → Pat
  | U, [] => U
  | U, (X, m) :: ds => emitOm1 (Product.sequence U (segOm 0 X (slot U)) m) ds

theorem QFits.closeOm1 {B : Pat} {ds : Digits} {x : O} (f : QFits B ds x)
    {U : Pat} {a b : O} (h : Block U (fVebOmAdd 1 a)) (l : 0 < U.length)
    (r : Block B b) (lb : 0 < B.length) :
    Block (emitOm1 U ds) (fVebOmAdd 1 (a + x)) ∧ 0 < (emitOm1 U ds).length ∧
      InPlace (U ++ segOm 0 B (slot U)) (closeAt (emitOm1 U ds) (feedOm 0 (slot (emitOm1 U ds)))) := by
  induction f generalizing U a b with
  | nil B =>
    rw [emitOm1, add_zero]
    refine ⟨h, l, .pre ?_ (.refl _)⟩
    rw [← segOm_atom 0 U l]
    exact (List.prefix_append_right_inj _).mpr (segOm_mono 0 (slot U) (block_fronted r lb))
  | @cons B X x y m ds xp v d f ih =>
    obtain ⟨p, ml, z⟩ := digitOm1 h l r xp v d m
    have lx : 0 < X.length := by
      by_contra! h0
      obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
      have hr := hasRankRaw_unique v.rank unit.rank
      exact (one_lt_omega0.trans_le (Ordinal.le_mul_left _ xp)).ne' hr
    obtain ⟨u, lu, w⟩ := ih p ml v lx
    rw [emitOm1, ← add_assoc]
    exact ⟨u, lu, z.trans w⟩

/-- First-digit emission for `φ(ω + 1, ·)` starting directly from `omegaBase` (`rank φ(ω, 0)`). -/
def emitOm1Zero : Digits → Pat
  | [] => omegaBase
  | (X, m) :: ds => emitOm1 (Product.sequence omegaBase (segOm 0 X 8) m) ds

theorem digitOm1Zero {B X : Pat} {b x : O}
    (r : Block B b) (xp : 0 < x)
    (v : Block X (ω * x)) (d : InPlace B (RoadCrossRoot.Calc.initial X))
    {m : ℕ} (hm : 0 < m) :
    let W := Product.sequence omegaBase (segOm 0 X 8) m
    Block W (fVebOmAdd 1 ((x - 1) + x * ((m - 1 : ℕ) : O))) ∧ 0 < W.length ∧
      InPlace (omegaBase ++ segOm 0 B 8) (W ++ segOm 0 X (slot W)) := by
  have s := segOm_segment 0 X
  have hslot_om : slot omegaBase = 8 := by decide
  have hfirst : Block (omegaBase ++ segOm 0 X 8) (fVebOmAdd 1 (x - 1)) := by
    have h0 := lift_rankOm1Zero v
    rwa [phiOm1Zero_mul xp] at h0
  have act := lift_actOm 0 xp v
  have hseq : ∀ k : ℕ, Block (Product.sequence omegaBase (segOm 0 X 8) (k + 1))
      (fVebOmAdd 1 ((x - 1) + x * (k : O))) := by
    intro k
    induction k with
    | zero =>
      simpa [Product.sequence, RawTransientClosure.copies_one, mul_zero, add_zero] using hfirst
    | succ k ihk =>
      have hstep : Product.sequence omegaBase (segOm 0 X 8) (k + 1 + 1) =
          Product.sequence omegaBase (segOm 0 X 8) (k + 1) ++
            segOm 0 X (slot (Product.sequence omegaBase (segOm 0 X 8) (k + 1))) := by
        simpa [hslot_om] using s.repeat_step (U := omegaBase) (by decide) (k + 1)
      rw [hstep]
      have hlen : 0 < (Product.sequence omegaBase (segOm 0 X 8) (k + 1)).length := by
        simp [Product.sequence, omegaBase]
      have hnext := act ihk hlen
      rwa [add_assoc, show x * (k : O) + x = x * ((k + 1 : ℕ) : O) by
        push_cast; rw [mul_add, mul_one]] at hnext
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  refine ⟨by simpa [hm1] using hseq (m - 1),
    by simp [Product.sequence, omegaBase], ?_⟩
  have down := segOm0_inplace_omegaBase r d
  have hpf : omegaBase ++ segOm 0 (RoadCrossRoot.Calc.initial X) 8 =
      closeAt omegaBase (segOm 0 X 8) := by
    have h1 := Product.place_first (feedOm_segment 0) (U := omegaBase) (V := X) (by decide)
    simpa [segOm, RoadCrossRoot.Calc.initial, hslot_om] using h1
  rw [hpf] at down
  refine down.trans (inplace_close hfirst (s.pos (by decide)) (by decide) m ?_)
  refine .pre ?_ (.refl _)
  have u : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self (n := m + 1)).le
  have w := sequence_mono (U := omegaBase) (V := segOm 0 X 8) u
  have hstep : Product.sequence omegaBase (segOm 0 X 8) (m + 1) =
      Product.sequence omegaBase (segOm 0 X 8) m ++
        segOm 0 X (slot (Product.sequence omegaBase (segOm 0 X 8) m)) := by
    simpa [hslot_om] using s.repeat_step (U := omegaBase) (by decide) m
  rw [hstep] at w
  exact w

theorem QFits.closeOm1Zero {B : Pat} {ds : Digits} {y : O}
    (f : QFits B ds y) (pos : NonemptyDigits ds) (hne : ds ≠ [])
    {b : O} (r : Block B b) :
    Block (emitOm1Zero ds) (fVebOmAdd 1 (y - 1)) ∧ 0 < (emitOm1Zero ds).length ∧
      InPlace (omegaBase ++ segOm 0 B 8)
        (closeAt (emitOm1Zero ds) (feedOm 0 (slot (emitOm1Zero ds)))) := by
  cases f with
  | nil => exact False.elim (hne rfl)
  | @cons B X x t m rest xp v d f' =>
    have hm : 0 < m := pos (X, m) List.mem_cons_self
    obtain ⟨p, ml, z⟩ := digitOm1Zero r xp v d hm
    have lx : 0 < X.length := by
      by_contra! h0
      obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
      have hr := hasRankRaw_unique v.rank unit.rank
      exact (one_lt_omega0.trans_le (Ordinal.le_mul_left _ xp)).ne' hr
    obtain ⟨u, lu, w⟩ := QFits.closeOm1 f' p ml v lx
    have hidx : (x - 1) + x * ((m - 1 : ℕ) : O) + t = x * (m : O) + t - 1 := by
      have hx1 : (1 : O) ≤ x := Order.one_le_iff_pos.mpr xp
      have h1 : 1 + ((x - 1) + x * ((m - 1 : ℕ) : O) + t) = x * (m : O) + t := by
        have hm1 : 1 + (m - 1) = m := Nat.add_sub_of_le hm
        calc 1 + ((x - 1) + x * ((m - 1 : ℕ) : O) + t)
            = (1 + (x - 1)) + x * ((m - 1 : ℕ) : O) + t := by simp only [add_assoc]
          _ = x + x * ((m - 1 : ℕ) : O) + t := by rw [Ordinal.add_sub_cancel_of_le hx1]
          _ = x * (1 + ((m - 1 : ℕ) : O)) + t := by rw [mul_add, mul_one]
          _ = x * ((1 + (m - 1) : ℕ) : O) + t := by push_cast; rfl
          _ = x * (m : O) + t := by rw [hm1]
      rw [← h1, Ordinal.add_sub_cancel]
    rw [emitOm1Zero]
    rw [hidx] at u
    exact ⟨u, lu, z.trans w⟩

/-! ## Part 3: Concrete witness `phiOmPlusOneTopTape` (`φ(ω + 1, φ(ω, 0))`) and `< coreBound` -/

/-- 9-row witness `closeAt omegaBase (feedOm 0 8)` of exact rank `φ(ω + 1, 0)`. -/
def phiOmPlusOneTape : Pat := closeAt omegaBase (feedOm 0 8)

theorem phiOmPlusOneTape_rank : Block phiOmPlusOneTape phiOmPlusOne :=
  omegaBase_close_feedOm_zero

/-- 12-row witness `omegaBase ++ segOm 0 omegaBase 8` of exact rank `φ(ω + 1, φ(ω, 0))`,
reached in 18 literal steps from `stem ++ factorRows` and from `rawStep (stem ++ factorRows) 0`. -/
def phiOmPlusOneTopTape : Pat := omegaBase ++ segOm 0 omegaBase 8

theorem phiOmPlusOneTopTape_rank : Block phiOmPlusOneTopTape phiOmPlusOneTop := by
  have h := lift_rankOm1Zero omegaBase_rank
  have hmul : ω * fVebOm 0 = fVebOm 0 := omega0_mul_fVebOmAdd 0 0
  have hphi : phiOm1Zero (fVebOm 0) = phiOmPlusOneTop := by
    conv_lhs => rw [← hmul]
    rw [phiOm1Zero_mul (fVebOm_pos 0)]
    have h1 : (1 : O) + fVebOm 0 = fVebOm 0 := by
      have hle : ω ≤ fVebOm 0 := (omega0_lt_fVebOmAdd 0 0).le
      calc (1 : O) + fVebOm 0
          = 1 + (ω + (fVebOm 0 - ω)) := by rw [Ordinal.add_sub_cancel_of_le hle]
        _ = (1 + ω) + (fVebOm 0 - ω) := by rw [add_assoc]
        _ = ω + (fVebOm 0 - ω) := by rw [Ordinal.add_omega0 one_lt_omega0]
        _ = fVebOm 0 := Ordinal.add_sub_cancel_of_le hle
    rw [phiOmPlusOneTop]
    congr 1
    conv_lhs => rw [← h1]
    exact Ordinal.add_sub_cancel 1 (fVebOm 0)
  rwa [hphi] at h

/-- 18-step literal walk from `stem ++ factorRows` (and from `rawStep (stem ++ factorRows) 0`)
to `stem ++ phiOmPlusOneTopTape`, factored into three short segments for fast kernel checking. -/
private def walkA : List Step :=
  [.cut 7, .call 0, .call 0, .call 0, .call 0, .call 0, .call 0, .call 0, .cut 8]

private def walkB : List Step :=
  [.call 0, .call 0, .call 0, .cut 11]

private def walkC : List Step :=
  [.call 0, .call 0, .call 0, .call 0, .call 0]

def phiOmPlusOneTopWalk : List Step := walkA ++ walkB ++ walkC

private def mid9 : Pat :=
  [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3),
   ([3, 4, 5, 6], 1), ([3, 4, 5, 6, 7], 2), ([3, 4, 5, 6, 7, 8], 3), ([3, 4, 5, 8, 9], 2)]

private def mid13 : Pat :=
  [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3),
   ([3, 4, 5, 6], 1), ([3, 4, 5, 6, 7], 2), ([3, 4, 5, 6, 7, 8], 3), ([3, 4, 8, 9], 1),
   ([3, 4, 8, 9, 10], 2), ([0, 1, 2, 9, 10, 11], 3), ([9, 10, 11, 12], 1)]

private theorem walkA_ok : cwalk (stem ++ factorRows) walkA = some mid9 := by decide +kernel
private theorem walkB_ok : cwalk mid9 walkB = some mid13 := by decide +kernel
private theorem walkC_ok :
    cwalk mid13 walkC = some (stem ++ phiOmPlusOneTopTape) := by decide +kernel

theorem phiOmPlusOneTopTape_walk :
    cwalk (stem ++ factorRows) phiOmPlusOneTopWalk = some (stem ++ phiOmPlusOneTopTape) := by
  simp only [phiOmPlusOneTopWalk, cwalk_append, walkA_ok, Option.bind_some, walkB_ok, walkC_ok]

theorem phiOmPlusOneTopTape_place : InPlace factorRows phiOmPlusOneTopTape :=
  inplace_complete _ (raw_calls_accessible factor_block.rank) factor_block (.refl _)
    phiOmPlusOneTopTape_rank.linked (cwalk_reach factor_block.root phiOmPlusOneTopTape_walk)

theorem phiOmPlusOneTape_prefix_top : phiOmPlusOneTape <+: phiOmPlusOneTopTape := by
  refine ⟨[([8, 12, 13, 14], 1), ([8, 12, 13, 14, 15], 2), ([8, 12, 13, 14, 15, 16], 3)], ?_⟩
  decide

theorem phiOmPlusOneTape_place : InPlace factorRows phiOmPlusOneTape :=
  phiOmPlusOneTopTape_place.trans (.pre phiOmPlusOneTape_prefix_top (.refl _))

/-- Every iterate `omegaIter n` has `omegaIter n ++ segOmPure (omegaIter n) (slot (omegaIter n))`
in place below `factorRows`. -/
theorem omegaIter_seg_place (n : ℕ) :
    InPlace factorRows (omegaIter n ++ segOmPure (omegaIter n) (slot (omegaIter n))) := by
  have h1 : Block (omegaBase ++ feedOm 0 8) (fVebOm (stair fVebOm 0 1)) := by
    simpa [omegaIter, Product.sequence, RawTransientClosure.copies_one] using omegaIter_rank 1
  have hle : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n + 1)).le
  have hiter : InPlace factorRows (omegaIter (n + 1)) :=
    phiOmPlusOneTape_place.trans
      (inplace_close h1 (feedOm_pos 0 8) (by decide) n (.pre (sequence_mono hle) (.refl _)))
  rw [omegaIter_succ] at hiter
  exact hiter.trans (inplace_feedOm_zero (omegaIter_rank n) (omegaIter_pos n))

private def fs0Tape : Pat :=
  [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3),
   ([3, 4, 5, 6], 1), ([3, 4, 5, 6, 7], 2), ([5, 6, 7, 8], 1), ([3, 4, 5, 8, 9], 2),
   ([5, 8, 9, 10], 1)]

private theorem rawStep_fs0 : rawStep (stem ++ factorRows) 0 = some fs0Tape := by decide +kernel
private theorem walkA_fs0_ok : cwalk fs0Tape walkA = some mid9 := by decide +kernel

theorem phiOmPlusOneTopTape_from_fs0 :
    (rawStep (stem ++ factorRows) 0).bind (fun Q => cwalk Q phiOmPlusOneTopWalk) =
      some (stem ++ phiOmPlusOneTopTape) := by
  simp only [rawStep_fs0, Option.bind_some, phiOmPlusOneTopWalk, cwalk_append,
    walkA_fs0_ok, walkB_ok, walkC_ok]

theorem core_entries_phiOmPlusOneTop {u : CNam} (eu : u.ord = coreBound) (n : ℕ) :
    phiOmPlusOneTop ≤ (CNam.fs u n).ord ∧ (CNam.fs u n).ord < coreBound := by
  have q : rawStep (stem ++ factorRows) 0 = some fs0Tape := rawStep_fs0
  have r : HasRankRaw (stem ++ factorRows) u.ord := eu ▸ factor_block.rank
  have rQ := CNam.fs_any factor_cone (by decide +kernel) r q
  have w : cwalk fs0Tape phiOmPlusOneTopWalk = some (stem ++ phiOmPlusOneTopTape) := by
    simp only [phiOmPlusOneTopWalk, cwalk_append, walkA_fs0_ok, Option.bind_some, walkB_ok, walkC_ok]
  obtain ⟨y, l, s⟩ := reach_rank (cwalk_reach (factor_block.root.reached (.call ⟨0, q⟩)) w) rQ
  obtain rfl := hasRankRaw_unique s phiOmPlusOneTopTape_rank.rank
  have hlim : u.kindC = .limit := (u.kindC_spec _).mpr (by
    rw [eu, ← core_epsilon]
    exact fVeb_isSuccLimit 0 _)
  exact ⟨l.trans (CNam.le_ord.mp (CNam.fs_mono u (Nat.zero_le n))),
    eu ▸ CNam.lt_ord.mp (CNam.fs_lt (CNam.limit_iff.mp hlim).1 n)⟩

/-- `φ(ω + 1, φ(ω, 0)) < coreBound`. -/
theorem phiOmPlusOneTop_lt_core : phiOmPlusOneTop < coreBound := by
  obtain ⟨u, eu⟩ := CNam.ord_onto (x := coreBound) (Wide.rankW_height Wide.rankW_clo.seed)
  obtain ⟨a, b⟩ := core_entries_phiOmPlusOneTop eu 0
  exact a.trans_lt b

/-! ## Part 4: Computable table `phiOmPlusOneTopTab` for all `ε_ a < φ(ω + 1, φ(ω, 0))` -/

/-- One checked `φ(ω + 1, ·)` index step starting from `omegaBase` (`rank φ(ω, 0)`). -/
def stepEmitOm1Zero (f : ℕ) (i : CutAddr) : Option Pat :=
  if (cwalk (RoadCrossRoot.family epsStep i.1) i.2).isSome = true then
    match endpointE epsStep f (stem ++ omegaBase), digitsOf epsStep (i.1 + 1) f i with
    | some m, some r =>
      if ltE epsStep i m = true then
        match weightDigits r.1 with
        | [] => none
        | wds => some (emitOm1Zero wds)
      else none
    | _, _ => none
  else none

private theorem omegaBase_place : InPlace factorRows omegaBase :=
  omegaTop_place.trans (.pre (by simp [omegaTop, List.append_assoc]) (.refl _))

private theorem ceil_factor' (n : ℕ) : InPlace (ceilingRows epsStep n) factorRows :=
  .pre (List.prefix_append ..) (.refl _)

theorem stepEmitOm1Zero_sound {W : Pat} {f : ℕ} {i : CutAddr}
    (hs : stepEmitOm1Zero f i = some W) :
    ∃ y < fVebOm 0, 0 < y ∧
      Block W (fVebOmAdd 1 (y - 1)) ∧ 0 < W.length ∧
      InPlace factorRows (closeAt W (feedOm 0 (slot W))) := by
  unfold stepEmitOm1Zero at hs
  split_ifs at hs with hcw
  · obtain ⟨Q, hQ⟩ := Option.isSome_iff_exists.mp hcw
    have rQ := (rootAt epsilon_jump i.1).1.reached (cwalk_reach (rootAt epsilon_jump i.1).1 hQ)
    obtain ⟨y, hy⟩ := rQ.ranked
    have hd : denotesE epsStep i y := ⟨Q, hQ, hy⟩
    cases hm : endpointE epsStep f (stem ++ omegaBase) with
    | none => simp [hm] at hs
    | some m =>
      rw [hm] at hs
      cases hdig : digitsOf epsStep (i.1 + 1) f i with
      | none => simp [hdig] at hs
      | some r =>
        rw [hdig] at hs
        dsimp only at hs
        split_ifs at hs with hlt
        cases hw : weightDigits r.1 with
        | nil => simp [hw] at hs
        | cons p rest =>
          rw [hw] at hs
          obtain rfl := Option.some.inj hs
          have yl : y < fVebOm 0 :=
            (comparisonE epsilon_jump hd (endpointE_rank epsilon_jump hm omegaBase_rank.rank)).mp hlt
          have hf := digitsOf_sound epsilon_jump hd (below_root epsilon_jump hd (Nat.lt_succ_self _)) hdig
          have yl' : (ω : O) * y < fVebOm 0 := by
            have m := isPrincipal_mul_omega0_opow_opow (fVebOm 0)
            have hfix : ε_ (fVebOm 0) = fVebOm 0 := fVeb_fix_fVebOm 0 0
            rw [← hfix, omega0_opow_epsilon, omega0_opow_epsilon, hfix] at m
            exact m (omega0_lt_fVebOmAdd 0 0) yl
          have qf := weightFits (ceiling_block (support epsilon_jump (i.1 + 1)))
            (ceil_factor' _) hf.fits (.refl _) hf.pos omegaBase_rank
            ((ceil_factor' _).trans omegaBase_place) yl'
          have hne : weightDigits r.1 ≠ [] := by rw [hw]; simp
          have hpos : NonemptyDigits (weightDigits r.1) := by
            intro z hz
            have hz' : ∃ a b, (a, b) ∈ r.1 ∧ (weightBlock a, b) = z := by
              simpa [weightDigits] using hz
            obtain ⟨a, b, hw1, rfl⟩ := hz'
            exact hf.pos (a, b) hw1
          obtain ⟨hb, hl, hp⟩ := QFits.closeOm1Zero qf hpos hne omegaBase_rank
          have hypos : 0 < y := by
            by_contra! h0
            have hy0 : y = 0 := le_antisymm h0 zero_le
            rw [hw] at qf
            cases qf with
            | @cons _ X x t k ds' xp _ _ _ =>
              have hk : 0 < k := hpos (X, k) (by rw [hw]; simp)
              have hlt0 : (0 : O) < x * (k : O) + t :=
                (mul_pos xp (by exact_mod_cast hk)).trans_le le_self_add
              exact hlt0.ne' hy0
          rw [hw] at hb hl hp
          exact ⟨y, yl, hypos, hb, hl, phiOmPlusOneTopTape_place.trans hp⟩

/-- Iterating `feedOm 0` on any `Block W (fVebOmAdd 1 a)`. -/
def iterOm1 (W : Pat) (n : ℕ) : Pat := Product.sequence W (feedOm 0 (slot W)) n

theorem iterOm1_zero (W : Pat) : iterOm1 W 0 = W := by
  simp [iterOm1, Product.sequence, RawTransientClosure.copies]

theorem iterOm1_succ {W : Pat} (lW : 0 < W.length) (n : ℕ) :
    iterOm1 W (n + 1) = iterOm1 W n ++ feedOm 0 (slot (iterOm1 W n)) :=
  (feedOm_segment 0).repeat_step lW n

theorem iterOm1_pos {W : Pat} (lW : 0 < W.length) (n : ℕ) : 0 < (iterOm1 W n).length := by
  simp only [iterOm1, Product.sequence, List.length_append]; omega

theorem iterOm1_rank {W : Pat} {a : O} (hW : Block W (fVebOmAdd 1 a)) (lW : 0 < W.length) :
    ∀ n : ℕ, Block (iterOm1 W n) (fVebOm (stair fVebOm (fVebOmAdd 1 a) n))
  | 0 => by simpa [iterOm1_zero, stair_zero, fVebOm_fix_fVebOmAdd 0 a] using hW
  | n + 1 => by
    rw [iterOm1_succ lW, stair_succ]
    exact feedOm_zero_step (iterOm1_rank hW lW n) (iterOm1_pos lW n)

theorem iterOm1_seg_place {W : Pat} {a : O} (hW : Block W (fVebOmAdd 1 a)) (lW : 0 < W.length)
    (hWc : InPlace factorRows (closeAt W (feedOm 0 (slot W)))) (n : ℕ) :
    InPlace factorRows (iterOm1 W n ++ segOmPure (iterOm1 W n) (slot (iterOm1 W n))) := by
  have h1 : Block (W ++ feedOm 0 (slot W)) (fVebOm (stair fVebOm (fVebOmAdd 1 a) 1)) := by
    simpa [iterOm1, Product.sequence, RawTransientClosure.copies_one] using iterOm1_rank hW lW 1
  have hle : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n + 1)).le
  have hiter : InPlace factorRows (iterOm1 W (n + 1)) :=
    hWc.trans (inplace_close h1 (feedOm_pos 0 (slot W)) lW n (.pre (sequence_mono hle) (.refl _)))
  rw [iterOm1_succ lW] at hiter
  exact hiter.trans (inplace_feedOm_zero (iterOm1_rank hW lW n) (iterOm1_pos lW n))

/-- Shared descent helper from any `W` with `Block W (fVebOm c)` and `W ++ segOmPure W` in place. -/
def emitFromOmBase (W : Pat) (fOm : ℕ) (iOm : CutAddr) (rest : List ℕ) : Pat :=
  match stepEmitOm W fOm iOm with
  | none => rootZero
  | some U' =>
    match rest with
    | [] => U'
    | x₀ :: tail =>
      let k := tail.length
      let f₀ := x₀.unpair.1
      let i₀ := EpsLow.nameN x₀.unpair.2
      match stepEmit k U' f₀ i₀ with
      | some U₀ => descend tail U₀
      | none => rootZero

/-- Computable table covering `[φ(ω, 0), φ(ω + 1, 0))`. -/
def hiOmIterTab (n : ℕ) : Pat :=
  let idx := n.unpair.1
  let rest0 := n.unpair.2
  let a := rest0.unpair.1
  emitFromOmBase (omegaIter idx) a.unpair.1 (EpsLow.nameN a.unpair.2) (lstN rest0.unpair.2)

/-- Computable table covering `[φ(ω + 1, 0), φ(ω + 1, φ(ω, 0)))`. -/
def hiOm1Tab (n : ℕ) : Pat :=
  let p1 := n.unpair.1
  let f1 := p1.unpair.1
  let i1 := EpsLow.nameN p1.unpair.2
  let r1 := n.unpair.2
  let idx := r1.unpair.1
  let rest0 := r1.unpair.2
  let a := rest0.unpair.1
  match stepEmitOm1Zero f1 i1 with
  | none => rootZero
  | some W =>
    emitFromOmBase (iterOm1 W idx) a.unpair.1 (EpsLow.nameN a.unpair.2) (lstN rest0.unpair.2)

/-- Combined computable table for all epsilon numbers below `φ(ω + 1, φ(ω, 0))`. -/
def phiOmPlusOneTopTab : ℕ → Pat :=
  zipTab phiOmTab (zipTab hiOmIterTab hiOm1Tab)

/-! ## Part 4b: Soundness and completeness of `phiOmPlusOneTopTab` -/

private theorem emitFromOmBase_ok {W : Pat} {c : O}
    (hW : Block W (fVebOm c)) (lW : 0 < W.length)
    (hWp : InPlace factorRows (W ++ segOmPure W (slot W)))
    (fOm : ℕ) (iOm : CutAddr) (rest : List ℕ) :
    AtomsOk epsStep (fun _ => emitFromOmBase W fOm iOm rest) := by
  intro _
  unfold emitFromOmBase
  cases hsom : stepEmitOm W fOm iOm with
  | none => exact zero_atom epsilon_jump
  | some U' =>
    dsimp only
    obtain ⟨y, _, hU', lU', hU'p⟩ := stepEmitOm_sound hW lW hWp hsom
    cases rest with
    | nil =>
      have hU'eps : Block U' (ε_ (fVebOm (c + y))) := by
        have hfix := fVeb_fix_fVebOm 0 (c + y)
        rwa [← hfix] at hU'
      have hadv := stepOmPure_advance_place hU' lU' hU'p
      exact ⟨fVebOm (c + y), 0, hU'eps,
        reached_of_inplace epsilon_jump 0 (.trans (.pre (List.prefix_append ..) (.refl _)) hadv)⟩
    | cons x₀ tail =>
      dsimp only
      set k := tail.length
      set f₀ := x₀.unpair.1
      set i₀ := EpsLow.nameN x₀.unpair.2
      have hU'k : Block U' (fVeb k (fVebOm (c + y))) := by
        have hfix := fVeb_fix_fVebOm k (c + y)
        rwa [← hfix] at hU'
      have hU'kp : InPlace factorRows (U' ++ segK k U' (slot U')) :=
        stepOmPure_segK_place k hU' lU' hU'p
      cases hs : stepEmit k U' f₀ i₀ with
      | none => exact zero_atom epsilon_jump
      | some U₀ =>
        obtain ⟨_, _, hb, hl0, hup⟩ := stepEmit_sound hU'k lU' hU'kp hs
        obtain ⟨b, hbb, hadv⟩ := descend_ok tail hb hl0 hup
        exact ⟨b, 0, hbb,
          reached_of_inplace epsilon_jump 0 (.trans (.pre (List.prefix_append ..) (.refl _)) hadv)⟩

theorem hiOmIterTab_ok : AtomsOk epsStep hiOmIterTab := by
  intro n
  unfold hiOmIterTab
  dsimp only
  exact emitFromOmBase_ok (omegaIter_rank _) (omegaIter_pos _) (omegaIter_seg_place _) _ _ _ 0

theorem hiOm1Tab_ok : AtomsOk epsStep hiOm1Tab := by
  intro n
  unfold hiOm1Tab
  dsimp only
  cases hs : stepEmitOm1Zero n.unpair.1.unpair.1 (EpsLow.nameN n.unpair.1.unpair.2) with
  | none => exact zero_atom epsilon_jump
  | some W =>
    dsimp only
    obtain ⟨y, _, _, hW, lW, hWc⟩ := stepEmitOm1Zero_sound hs
    exact emitFromOmBase_ok (iterOm1_rank hW lW _) (iterOm1_pos lW _)
      (iterOm1_seg_place hW lW hWc _) _ _ _ 0

theorem phiOmPlusOneTopTab_ok : AtomsOk epsStep phiOmPlusOneTopTab :=
  zipTab_ok (phiOmTab_ok epsilon_jump) (zipTab_ok hiOmIterTab_ok hiOm1Tab_ok)

private theorem split_fVeb' (k : ℕ) {c b z : O}
    (hlo : fVeb k c ≤ z) (hhi : z < fVeb k (c + b)) :
    ∃ y < b, fVeb k (c + y) ≤ z ∧ z < fVeb k (c + (y + 1)) := by
  have hn : IsNormal (fun i => fVeb k (c + i)) :=
    (fVeb_normal k).comp (isNormal_add_right c)
  have hne : ({i : O | z < fVeb k (c + i)}).Nonempty := ⟨b, hhi⟩
  set s := sInf {i : O | z < fVeb k (c + i)} with hs
  have hs_mem : z < fVeb k (c + s) := csInf_mem hne
  have hs_le : s ≤ b := csInf_le' hhi
  have hbelow : ∀ i < s, fVeb k (c + i) ≤ z := fun i hi =>
    not_lt.mp fun hlt => absurd (csInf_le' (s := {i | z < fVeb k (c + i)}) hlt)
      (not_le.mpr (hs ▸ hi))
  rcases Ordinal.zero_or_succ_or_isSuccLimit s with h0 | ⟨y, hy⟩ | hlim
  · rw [h0, add_zero] at hs_mem; exact absurd hlo (not_le.mpr hs_mem)
  · have hys : y < s := by rw [← hy]; exact Order.lt_succ y
    have hy1 : y + 1 = s := by rw [← Order.succ_eq_add_one, hy]
    exact ⟨y, hys.trans_le hs_le, hbelow y hys, hy1 ▸ hs_mem⟩
  · exact absurd ((hn.le_iff_forall_le hlim).mpr hbelow) (not_le.mpr hs_mem)

private theorem split_stair_step'' (k : ℕ) {c z : O}
    (hlo : fVeb k c ≤ z) (hhi : z < fVeb k (c + fVeb k c)) :
    (k = 0 → ∀ a : O, z = ε_ a → ∃ y < fVeb k c, a = c + y) ∧
    (0 < k → ∃ y < fVeb k c, fVeb k (c + y) ≤ z ∧ z < fVeb k (c + (y + 1))) := by
  refine ⟨fun hk a hz => ?_, fun _ => split_fVeb' k hlo hhi⟩
  subst hk
  rw [hz] at hlo hhi
  have h1 : c ≤ a := (fVeb_normal 0).strictMono.le_iff_le.mp hlo
  have h2 : a < c + ε_ c := (fVeb_normal 0).strictMono.lt_iff_lt.mp hhi
  refine ⟨a - c, ?_, (Ordinal.add_sub_cancel_of_le h1).symm⟩
  by_contra! hle
  exact absurd ((add_le_add_right hle c).trans_eq (Ordinal.add_sub_cancel_of_le h1)) (not_le.mpr h2)

private theorem emitFromOmBase_complete {W : Pat} {c a : O}
    (hW : Block W (fVebOm c)) (lW : 0 < W.length)
    (hWp : InPlace factorRows (W ++ segOmPure W (slot W)))
    (hlo : fVebOm c ≤ ε_ a) (hhi : ε_ a < fVebOm (c + fVebOm c)) :
    ∃ (fOm : ℕ) (iOm : CutAddr) (rest : List ℕ),
      Block (emitFromOmBase W fOm iOm rest) (ε_ a) := by
  obtain ⟨y, yl, hy_lo, hy_hi⟩ := split_fVebOmAdd 0 hlo hhi
  change fVebOm (c + y) ≤ ε_ a at hy_lo
  change ε_ a < fVebOm (c + (y + 1)) at hy_hi
  rw [← add_assoc] at hy_hi
  obtain ⟨fOm, iOm, U', hsom, hU', lU', hU'p⟩ := stepEmitOm_complete hW lW hWp yl
  rcases hy_lo.eq_or_lt with heq | hlt
  · refine ⟨fOm, iOm, [], ?_⟩
    unfold emitFromOmBase
    simp only [hsom]
    rwa [heq] at hU'
  · rw [← iSup_fVeb_double_fVebOm (c + y)] at hy_hi
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.mp hy_hi
    have hU'k : Block U' (fVeb k (fVebOm (c + y))) := by
      have hfix := fVeb_fix_fVebOm k (c + y)
      rwa [← hfix] at hU'
    have hU'kp : InPlace factorRows (U' ++ segK k U' (slot U')) :=
      stepOmPure_segK_place k hU' lU' hU'p
    have hk_lo : fVeb k (fVebOm (c + y)) ≤ ε_ a := by rwa [fVeb_fix_fVebOm k (c + y)]
    have hk_hi : ε_ a < fVeb k (fVebOm (c + y) + fVeb k (fVebOm (c + y))) := by
      rwa [fVeb_fix_fVebOm k (c + y)]
    have hsplit := split_stair_step'' k hk_lo hk_hi
    have hbuild : ∃ (f₀ : ℕ) (i₀ : CutAddr) (tail : List ℕ), tail.length = k ∧
        match stepEmit k U' f₀ i₀ with
        | some U₀ => Block (descend tail U₀) (ε_ a)
        | none => False := by
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · obtain ⟨y₀, yl₀, hy₀_eq⟩ := hsplit.1 rfl a rfl
        obtain ⟨f₀, i₀, U₀, hs, hU₀, _, _⟩ := stepEmit_complete hU'k lU' hU'kp yl₀
        refine ⟨f₀, i₀, [], rfl, ?_⟩
        simp only [hs, GeminiCrossRootEpsTransfinite.descend]
        rw [hy₀_eq]
        exact hU₀
      · obtain ⟨y₀, yl₀, hy₀_lo, hy₀_hi⟩ := hsplit.2 hkpos
        obtain ⟨f₀, i₀, U₀, hs, hU₀, lU₀, hU₀p⟩ := stepEmit_complete hU'k lU' hU'kp yl₀
        obtain ⟨tail, hlen, hdesc⟩ := descend_complete k hU₀ lU₀ hU₀p
          (fun h0 => absurd h0 (Nat.ne_of_gt hkpos)) (fun _ => ⟨hy₀_lo, by rwa [add_assoc]⟩)
        refine ⟨f₀, i₀, tail, hlen, ?_⟩
        simp only [hs]
        exact hdesc
    obtain ⟨f₀, i₀, tail, hlen, hres⟩ := hbuild
    let x₀ : ℕ := Nat.pair f₀ (Encodable.encode i₀)
    refine ⟨fOm, iOm, x₀ :: tail, ?_⟩
    have e₀ : EpsLow.nameN (Encodable.encode i₀) = i₀ := by
      rw [EpsLow.nameN, Encodable.encodek]; rfl
    unfold emitFromOmBase
    simp only [hsom, hlen, x₀, Nat.unpair_pair, e₀]
    cases hs : stepEmit k U' f₀ i₀ with
    | none => rw [hs] at hres; exact False.elim hres
    | some U₀ => rw [hs] at hres; exact hres

private theorem find_stair_idx {c z : O} (hlo : fVebOm c ≤ z)
    (hhi : ∃ m : ℕ, z < fVebOm (stair fVebOm c m)) :
    ∃ idx : ℕ, fVebOm (stair fVebOm c idx) ≤ z ∧ z < fVebOm (stair fVebOm c (idx + 1)) := by
  classical
  let k := Nat.find hhi
  have hk_lt : z < fVebOm (stair fVebOm c k) := Nat.find_spec hhi
  have hk_pos : 0 < k := by
    by_contra! h0
    have hk0 : k = 0 := le_antisymm h0 (Nat.zero_le _)
    rw [hk0, stair_zero] at hk_lt
    exact absurd hlo (not_le.mpr hk_lt)
  refine ⟨k - 1, ?_, by rwa [Nat.sub_add_cancel hk_pos]⟩
  exact not_lt.mp (Nat.find_min hhi (Nat.sub_lt hk_pos Nat.one_pos))

theorem hiOmIterTab_all {a : O} (hlo : phiOmega ≤ ε_ a) (hhi : ε_ a < phiOmPlusOne) :
    ∃ n : ℕ, Block (hiOmIterTab n) (ε_ a) := by
  change ε_ a < fVebOmAdd (0 + 1) 0 at hhi
  rw [← iSup_fVebOmAdd_stair_zero 0] at hhi
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hhi
  obtain ⟨idx, hidx_lo, hidx_hi⟩ :=
    find_stair_idx (by rwa [fVebOm_zero]) ⟨2 ^ (m + 1), hm⟩
  rw [stair_succ] at hidx_hi
  obtain ⟨fOm, iOm, rest, hb⟩ :=
    emitFromOmBase_complete (omegaIter_rank idx) (omegaIter_pos idx) (omegaIter_seg_place idx)
      hidx_lo hidx_hi
  refine ⟨Nat.pair idx (Nat.pair (Nat.pair fOm (Encodable.encode iOm)) (Encodable.encode rest)), ?_⟩
  have eOm : EpsLow.nameN (Encodable.encode iOm) = iOm := by
    rw [EpsLow.nameN, Encodable.encodek]; rfl
  have hlst : lstN (Encodable.encode rest) = rest := by
    rw [lstN, Encodable.encodek]; rfl
  unfold hiOmIterTab
  simpa only [Nat.unpair_pair, eOm, hlst] using hb

theorem stepEmitOm1Zero_complete {y : O} (hypos : 0 < y) (yl : y < fVebOm 0) :
    ∃ (f : ℕ) (i : CutAddr) (W : Pat),
      stepEmitOm1Zero f i = some W ∧
      Block W (fVebOmAdd 1 (y - 1)) ∧ 0 < W.length ∧
      InPlace factorRows (closeAt W (feedOm 0 (slot W))) := by
  have hW_core : fVebOm 0 ≤ coreBound := block_le_core omegaBase_rank omegaBase_place
  obtain ⟨i, hi⟩ := (named_iff epsilon_jump).mpr ((yl.trans_le hW_core).trans core_height)
  have hcw : (cwalk (RoadCrossRoot.family epsStep i.1) i.2).isSome = true := by
    obtain ⟨Q, hQ, _⟩ := hi
    simp [hQ]
  obtain ⟨f₁, hf₁⟩ := endpointE_halts epsilon_jump (n := 0) (P := stem ++ omegaBase)
    (InPlace.reaches (.pre (List.prefix_append ..) omegaBase_place) (ceiling_block (support epsilon_jump 0)))
  have hi_lt : i.1 < i.1 + 1 := Nat.lt_succ_self _
  obtain ⟨f₂, r, hf₂⟩ := digitsOf_halts epsilon_jump hi (below_root epsilon_jump hi hi_lt)
  set f := max f₁ f₂
  obtain ⟨m, hm'⟩ := Option.isSome_iff_exists.mp (hf₁ f (le_max_left _ _))
  have hdig' : digitsOf epsStep (i.1 + 1) f i = some r := hf₂ f (le_max_right _ _)
  have hlt : ltE epsStep i m = true :=
    (comparisonE epsilon_jump hi (endpointE_rank epsilon_jump hm' omegaBase_rank.rank)).mpr yl
  have hf := digitsOf_sound epsilon_jump hi (below_root epsilon_jump hi hi_lt) hdig'
  have hne : weightDigits r.1 ≠ [] := by
    intro he
    have hr1 : r.1 = [] := by
      cases hr : r.1 with
      | nil => rfl
      | cons _ _ => simp [weightDigits, hr] at he
    have hy0 : y = 0 := by
      have := hf.fits
      rw [hr1] at this
      cases this; rfl
    exact hypos.ne' hy0
  cases hw : weightDigits r.1 with
  | nil => exact False.elim (hne hw)
  | cons p rest =>
    have hstep : stepEmitOm1Zero f i = some (emitOm1Zero (p :: rest)) := by
      unfold stepEmitOm1Zero
      simp only [hcw, ite_true, hm', hdig', hlt, hw]
    obtain ⟨y', _, hy'pos, hW, lW, hWc⟩ := stepEmitOm1Zero_sound hstep
    have hy' : y' = y := by
      have hyl' : (ω : O) * y < fVebOm 0 := by
        have mm := isPrincipal_mul_omega0_opow_opow (fVebOm 0)
        have hfix : ε_ (fVebOm 0) = fVebOm 0 := fVeb_fix_fVebOm 0 0
        rw [← hfix, omega0_opow_epsilon, omega0_opow_epsilon, hfix] at mm
        exact mm (omega0_lt_fVebOmAdd 0 0) yl
      have qf := weightFits (ceiling_block (support epsilon_jump (i.1 + 1)))
        (ceil_factor' _) hf.fits (.refl _) hf.pos omegaBase_rank
        ((ceil_factor' _).trans omegaBase_place) hyl'
      have hpos : NonemptyDigits (weightDigits r.1) := by
        intro z hz
        have hz' : ∃ a b, (a, b) ∈ r.1 ∧ (weightBlock a, b) = z := by
          simpa [weightDigits] using hz
        obtain ⟨a, b, hw1, rfl⟩ := hz'
        exact hf.pos (a, b) hw1
      obtain ⟨hb, _, _⟩ := QFits.closeOm1Zero qf hpos hne omegaBase_rank
      rw [hw] at hb
      have heq := hasRankRaw_unique hW.rank hb.rank
      have hsub := (fVebOmAdd_normal 1).strictMono.injective heq
      have hy1 : (1 : O) ≤ y := Order.one_le_iff_pos.mpr hypos
      have hy'1 : (1 : O) ≤ y' := Order.one_le_iff_pos.mpr hy'pos
      calc y' = 1 + (y' - 1) := (Ordinal.add_sub_cancel_of_le hy'1).symm
        _ = 1 + (y - 1) := by rw [hsub]
        _ = y := Ordinal.add_sub_cancel_of_le hy1
    subst hy'
    exact ⟨f, i, emitOm1Zero (p :: rest), hstep, hW, lW, hWc⟩

theorem hiOm1Tab_all {a : O} (hlo : phiOmPlusOne ≤ ε_ a) (hhi : ε_ a < phiOmPlusOneTop) :
    ∃ n : ℕ, Block (hiOm1Tab n) (ε_ a) := by
  have hlo' : fVebOmAdd 1 0 ≤ ε_ a := hlo
  have hhi' : ε_ a < fVebOmAdd 1 (0 + fVebOm 0) := by rwa [zero_add]
  obtain ⟨y₀, hy₀_lt, hy₀_lo, hy₀_hi⟩ := split_fVebOmAdd 1 hlo' hhi'
  rw [zero_add] at hy₀_lo hy₀_hi
  have hy_lt : 1 + y₀ < fVebOm 0 :=
    fVebOmAdd_add_lt (one_lt_omega0.trans (omega0_lt_fVebOmAdd 0 0)) hy₀_lt
  have hy_pos : 0 < 1 + y₀ := zero_lt_one.trans_le le_self_add
  obtain ⟨f1, i1, W, hs1, hW, lW, hWc⟩ := stepEmitOm1Zero_complete hy_pos hy_lt
  rw [Ordinal.add_sub_cancel 1 y₀] at hW
  rw [← iSup_fVebOmAdd_stair_succ 0 y₀] at hy₀_hi
  obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.mp hy₀_hi
  obtain ⟨idx, hidx_lo, hidx_hi⟩ :=
    find_stair_idx (by rwa [fVebOm_fix_fVebOmAdd 0 y₀]) ⟨2 ^ (m + 1), hm⟩
  rw [stair_succ] at hidx_hi
  obtain ⟨fOm, iOm, rest, hb⟩ :=
    emitFromOmBase_complete (iterOm1_rank hW lW idx) (iterOm1_pos lW idx)
      (iterOm1_seg_place hW lW hWc idx) hidx_lo hidx_hi
  refine ⟨Nat.pair (Nat.pair f1 (Encodable.encode i1))
    (Nat.pair idx (Nat.pair (Nat.pair fOm (Encodable.encode iOm)) (Encodable.encode rest))), ?_⟩
  have e1 : EpsLow.nameN (Encodable.encode i1) = i1 := by
    rw [EpsLow.nameN, Encodable.encodek]; rfl
  have eOm : EpsLow.nameN (Encodable.encode iOm) = iOm := by
    rw [EpsLow.nameN, Encodable.encodek]; rfl
  have hlst : lstN (Encodable.encode rest) = rest := by
    rw [lstN, Encodable.encodek]; rfl
  unfold hiOm1Tab
  simpa only [Nat.unpair_pair, e1, hs1, eOm, hlst] using hb

theorem phiOmPlusOneTopTab_all {a : O} (hi : ε_ a < phiOmPlusOneTop) :
    ∃ n : ℕ, Block (phiOmPlusOneTopTab n) (ε_ a) := by
  rcases lt_or_ge (ε_ a) phiOmega with h | h
  · obtain ⟨n, b⟩ := phiOmTab_all h
    exact ⟨2 * n, by rw [phiOmPlusOneTopTab, zipTab_left]; exact b⟩
  · rcases lt_or_ge (ε_ a) phiOmPlusOne with h1 | h1
    · obtain ⟨n, b⟩ := hiOmIterTab_all h h1
      exact ⟨2 * (2 * n) + 1, by rw [phiOmPlusOneTopTab, zipTab_right, zipTab_left]; exact b⟩
    · obtain ⟨n, b⟩ := hiOm1Tab_all h1 hi
      exact ⟨2 * (2 * n + 1) + 1, by rw [phiOmPlusOneTopTab, zipTab_right, zipTab_right]; exact b⟩

/-! ## Part 4c: Computability of `phiOmPlusOneTopTab` -/

@[rcomp] theorem c_feedOm : Computable fun p : ℕ × ℕ => feedOm p.1 p.2 := by
  comp_rec fun p => p.1

@[rcomp] theorem c_segOm : Computable fun p : ℕ × Pat × ℕ => segOm p.1 p.2.1 p.2.2 := by
  have h : (fun p : ℕ × Pat × ℕ => segOm p.1 p.2.1 p.2.2) =
      fun p => Product.placed (feedOm p.1) p.2.1 p.2.2 := rfl
  rw [h]; comp

private def iterOm1Rec : Pat × ℕ → Pat
  | (W, 0) => W
  | (W, n + 1) => iterOm1Rec (W, n) ++ feedOm 0 (slot (iterOm1Rec (W, n)))

private theorem iterOm1Rec_eq (W : Pat) (lW : 0 < W.length) : ∀ n, iterOm1Rec (W, n) = iterOm1 W n
  | 0 => by rw [iterOm1Rec, iterOm1_zero]
  | n + 1 => by rw [iterOm1Rec, iterOm1Rec_eq W lW n, iterOm1_succ lW]

@[rcomp] theorem c_iterOm1Rec : Computable fun p : Pat × ℕ => iterOm1Rec p := by
  comp_rec fun p => p.2

private theorem omegaIterRec_eq : ∀ n, iterOm1Rec (omegaBase, n) = omegaIter n
  | 0 => by rw [iterOm1Rec, omegaIter_zero]
  | n + 1 => by rw [iterOm1Rec, omegaIterRec_eq n, omegaIter_succ]

@[rcomp] theorem c_omegaIter : Computable fun n : ℕ => omegaIter n := by
  have h : (fun n : ℕ => omegaIter n) = fun n => iterOm1Rec (omegaBase, n) :=
    funext fun n => (omegaIterRec_eq n).symm
  rw [h]; comp

@[rcomp] theorem c_emitOm1 : Computable fun p : Pat × Digits => emitOm1 p.1 p.2 := by
  comp_rec fun p => p.2.length

@[rcomp] theorem c_emitOm1Zero : Computable fun ds : Digits => emitOm1Zero ds := by comp

@[rcomp] theorem c_stepEmitOm1Zero : Computable fun p : ℕ × CutAddr => stepEmitOm1Zero p.1 p.2 := by
  comp

@[rcomp] theorem c_emitFromOmBase :
    Computable fun p : Pat × ℕ × CutAddr × List ℕ => emitFromOmBase p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  comp

theorem hiOmIterTab_computable : Computable hiOmIterTab := by
  have h : Computable fun n : ℕ => hiOmIterTab n := by comp
  exact h

private def hiOm1TabRec (n : ℕ) : Pat :=
  let p1 := n.unpair.1
  let f1 := p1.unpair.1
  let i1 := EpsLow.nameN p1.unpair.2
  let r1 := n.unpair.2
  let idx := r1.unpair.1
  let rest0 := r1.unpair.2
  let a := rest0.unpair.1
  match stepEmitOm1Zero f1 i1 with
  | none => rootZero
  | some W =>
    emitFromOmBase (iterOm1Rec (W, idx)) a.unpair.1 (EpsLow.nameN a.unpair.2) (lstN rest0.unpair.2)

private theorem hiOm1TabRec_eq (n : ℕ) : hiOm1TabRec n = hiOm1Tab n := by
  unfold hiOm1TabRec hiOm1Tab
  dsimp only
  cases hs : stepEmitOm1Zero n.unpair.1.unpair.1 (EpsLow.nameN n.unpair.1.unpair.2) with
  | none => rfl
  | some W =>
    dsimp only
    obtain ⟨_, _, _, _, lW, _⟩ := stepEmitOm1Zero_sound hs
    rw [iterOm1Rec_eq W lW]

theorem hiOm1Tab_computable : Computable hiOm1Tab := by
  have h : Computable fun n : ℕ => hiOm1TabRec n := by comp
  have heq : hiOm1Tab = hiOm1TabRec := funext fun n => (hiOm1TabRec_eq n).symm
  rw [heq]; exact h

theorem phiOmPlusOneTopTab_computable : Computable phiOmPlusOneTopTab :=
  zipTab_comp phiOmTab_computable (zipTab_comp hiOmIterTab_computable hiOm1Tab_computable)

/-- **The table for all epsilon numbers below `φ(ω + 1, φ(ω, 0))`**: computable, entries allowed
at every supported base, and every epsilon number below `φ(ω + 1, φ(ω, 0))` is reached. -/
theorem phiOmPlusOneTopTab_spec : Computable phiOmPlusOneTopTab ∧ AtomsOk epsStep phiOmPlusOneTopTab ∧
    ∀ a : O, ε_ a < phiOmPlusOneTop → ∃ n, Block (phiOmPlusOneTopTab n) (ε_ a) :=
  ⟨phiOmPlusOneTopTab_computable, phiOmPlusOneTopTab_ok, fun _ => phiOmPlusOneTopTab_all⟩

/-! ## Part 5: Joined table `tabOmPlusOneTop`, operations, and `NamesC` reduction -/

/-- Joined table combining `tabW` (below `ζ_ω` and `≥ coreBound`) with `phiOmPlusOneTopTab`
(below `φ(ω + 1, φ(ω, 0))`). -/
def tabOmPlusOneTop : ℕ → Pat := zipTab tabW phiOmPlusOneTopTab

theorem tabOmPlusOneTop_ok : AtomsOk epsStep tabOmPlusOneTop :=
  zipTab_ok tabW_ok phiOmPlusOneTopTab_ok

/-- **A computable table for all epsilon numbers below `H` except those in
`[φ(ω + 1, φ(ω, 0)), coreBound)`.** -/
theorem tabOmPlusOneTop_spec : Computable tabOmPlusOneTop ∧ AtomsOk epsStep tabOmPlusOneTop ∧
    ∀ a : O, ε_ a < height εF →
      ε_ a < phiOmPlusOneTop ∨ coreBound ≤ ε_ a →
      ∃ n, Block (tabOmPlusOneTop n) (ε_ a) := by
  refine ⟨zipTab_comp tabW_spec.1 phiOmPlusOneTopTab_computable, tabOmPlusOneTop_ok, fun a hi h => ?_⟩
  rcases h with h | h
  · obtain ⟨n, b⟩ := phiOmPlusOneTopTab_all h
    exact ⟨2 * n + 1, by rw [tabOmPlusOneTop, zipTab_right]; exact b⟩
  · obtain ⟨n, b⟩ := tabW_spec.2.2 a hi (.inr h)
    exact ⟨2 * n, by rw [tabOmPlusOneTop, zipTab_left]; exact b⟩

theorem cl_below_phiOmPlusOneTop {x : O} (h : x < phiOmPlusOneTop) : Cl tabOmPlusOneTop x :=
  cl_interval (fun x l e => by
    obtain ⟨a, rfl⟩ := eps_index e
    obtain ⟨n, b⟩ := tabOmPlusOneTop_spec.2.2 a
      (l.trans_le (phiOmPlusOneTop_lt_core.le.trans core_height.le))
      (.inl l)
    exact .atom b) h

/-- **Product and power on names below `φ(ω + 1, φ(ω, 0))`**: all large budgets settle on
the right name. -/
theorem op_below_phiOmPlusOneTop (o : Compose.Op) {i j : CutAddr} {x y : O}
    (dx : denotesE epsStep i x) (dy : denotesE epsStep j y)
    (hx : x < phiOmPlusOneTop) (hy : y < phiOmPlusOneTop) :
    ∃ k, Walk.Settles (fun f => opR epsStep tabOmPlusOneTop o f i j) k ∧
      denotesE epsStep k (o.ord x y) :=
  opR_settles tabOmPlusOneTop_ok epsilon_jump o dx dy
    (cl_below_phiOmPlusOneTop hx) (cl_below_phiOmPlusOneTop hy)

theorem clOmPlusOneTop {x : O} (h : Cl tabW x) : Cl tabOmPlusOneTop x :=
  h.mono fun k _ b => .atom (k := 2 * k) (by rw [tabOmPlusOneTop, zipTab_left]; exact b)

theorem blkOmPlusOneTop {U : Pat} (h : BlkA tabW U) : BlkA tabOmPlusOneTop U := by
  induction h with
  | leaf h => exact .leaf h
  | mul _ _ a b hx hy u v => exact .mul u v a b (clOmPlusOneTop hx) (clOmPlusOneTop hy)
  | pow _ _ a b hx hy l u v => exact .pow u v a b (clOmPlusOneTop hx) (clOmPlusOneTop hy) l
  | self _ a hx l u => exact .self u a (clOmPlusOneTop hx) l

/-- The joined table `tabOmPlusOneTop` preserves every tape in `NamedC tabW`. -/
theorem named_tabOmPlusOneTop {P : Pat} (h : NamedC tabW P) : NamedC tabOmPlusOneTop P :=
  h.mono fun _ h => h.imp id fun ⟨U, e, h⟩ => ⟨U, e, blkOmPlusOneTop h⟩

/-- **Names on the class `NamedC tabOmPlusOneTop`.** -/
theorem names_tabOmPlusOneTop : Open.Names (NamedC tabOmPlusOneTop) :=
  GeminiCrossRootNamesBridge.names_namedC_of_computable tabOmPlusOneTop_spec.1 tabOmPlusOneTop_ok

/-- **What remains for `NamesC` after `tabOmPlusOneTop`**: a computable table with allowed entries
for the epsilon numbers in `[φ(ω + 1, φ(ω, 0)), coreBound)`. -/
theorem namesC_of_phiOmPlusOneTop_gap (h : ∃ B : ℕ → Pat, Computable B ∧ AtomsOk epsStep B ∧
    ∀ a : O, phiOmPlusOneTop ≤ ε_ a → ε_ a < coreBound →
      ∃ n, Block (B n) (ε_ a)) : NamesC := by
  obtain ⟨B, c, ok, all⟩ := h
  refine namesC_of_phiOmTop_gap ⟨zipTab phiOmPlusOneTopTab B,
    zipTab_comp phiOmPlusOneTopTab_computable c,
    zipTab_ok phiOmPlusOneTopTab_ok ok, fun a _ hi => ?_⟩
  rcases lt_or_ge (ε_ a) phiOmPlusOneTop with l | l
  · obtain ⟨n, b⟩ := phiOmPlusOneTopTab_all l
    exact ⟨2 * n, by rw [zipTab_left]; exact b⟩
  · obtain ⟨n, b⟩ := all a l hi
    exact ⟨2 * n + 1, by rw [zipTab_right]; exact b⟩

end LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo

#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo.feedOm_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo.closeOm_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo.lift_rankOmAdd
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo.lift_rankOm1Zero
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo.phiOmPlusOneTopTape_rank
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo.phiOmPlusOneTopTape_walk
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo.phiOmPlusOneTopTape_place
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo.phiOmPlusOneTop_lt_core
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo.phiOmPlusOneTopTab_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo.tabOmPlusOneTop_spec
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo.op_below_phiOmPlusOneTop
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo.names_tabOmPlusOneTop
#print axioms LogicUnity.CrossRepo.GeminiCrossRootEpsPhiOmegaTwo.namesC_of_phiOmPlusOneTop_gap
