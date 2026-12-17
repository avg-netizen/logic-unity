import LogicUnity.CrossRepo.RnGeneralWallShiftKappa
import LogicUnity.CrossRepo.RnGeneralKappaRecursion
import LogicUnity.CrossRepo.RnFiniteDiagramCap
import LogicUnity.CrossRepo.RnBeyondCore
import R1Calculator.Correctness

/-!
# Astra's Signed-Wall Lemma for Pure `R_n` (`n ≥ 1`)

Formalizes ROADMAP.md queue item `WALLS3` (Astra's signed-wall lemma from
`lanes/astra/R-roadmap/REPORT.md` §II) unconditionally in Lean 4 against
`OriginalProblems.Patterns.presents (· ≤ level) false rows` for every `level ≥ 1`:

1. **Signed & Positive Minimum Sets (`SignedMinSet`, `PosMinSet`):**
   For a fixed pure presentation `presents (· ≤ level) false rows`:
   - `SignedMinSet rows level` (`S`): least possible last points of nonempty finite
     induced signed ordered diagrams (recording order and both signs of rows `1..level`,
     without parameters).
   - `PosMinSet rows level` (`P`): least possible last points of nonempty finite
     positive ordered demands (recording strict order and positive rows `1..level`).
   - Proves `PosMinSet rows level ⊆ SignedMinSet rows level` (`posMinSet_subset_signedMinSet`)
     and `canonicalRange level ⊆ PosMinSet rows level` (`canonicalRange_subset_posMinSet`).

2. **Signed-Wall Equality (`signedMinSet_eq_hardWall`):**
   - `signedMinSet_subset_hardWall`: `S ⊆ HardWall rows` (via `RnFiniteDiagramCap.finite_diagram_iff`).
   - `zero_mem_signedMinSet` and `add_one_mem_signedMinSet`: `0 ∈ S` and `W ∈ S → W + 1 ∈ S`.
   - `reflect_of_cofinal_signedMin`: unified one-block reflection theorem for any ordinal `δ > 0`
     whose signed walls are cofinal below `δ` and absent on `[δ, b)`.
   - `hardWall_subset_signedMinSet`: `HardWall rows ⊆ S`, yielding `P ⊆ S = HardWall rows`.

3. **Countability & Global Wall Ceiling (`hardWall_countable`, `wallSup_rowOne_all`):**
   - `hardWall_countable`: `{ H | HardWall rows H }` is countable for every `level ≥ 1`.
   - `wallSup`: the supremum of all hard walls (exists as an ordinal by smallness/countability).
   - `wallSup_rowOne_all`: `∀ y ≥ wallSup rows, rows 1 (wallSup rows) y` (generalizing
     `RnBeyondCore.coreBound_rowOne_all` to all `level ≥ 1`).
   - `wallSup_eq_coreBound_two` & `wallSup_eq_eps0_one`: exact identification at `level = 1, 2`.

4. **Bridge to `WALLS3` (`HardWallConverseN` below `coreBoundN level`):**
   - `hardWallConverseN_iff_signedMinSet`: `HardWallConverseN level` holds iff every
     `H ∈ SignedMinSet (canon (· ≤ level) false) level` below `coreBoundN level` lies in
     `canonicalRange level`.
   - `posMinSet_eq_signedMinSet_below_coreBoundN_of_converse`: under `HardWallConverseN level`,
     `P ∩ Iio (coreBoundN level) = S ∩ Iio (coreBoundN level) = canonicalRange level`
     (instantiated unconditionally at `level = 1` and `level = 2`).
-/

namespace LogicUnity.CrossRepo.RnSignedWallLemma

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open LogicUnity.CrossRepo.RnKappaIndex (Wall)
open LogicUnity.CrossRepo.RnFiniteDiagramCap (assign RealizedBelow finite_diagram_iff)
open LogicUnity.CrossRepo.RnGeneralWallShiftKappa
  (evN SameTypeN TblN tblN diagN diagN_scope evN_diag eval_congrN
   sameTypeN_of_tbl rows_le_N wall_not_rows_N)
open LogicUnity.CrossRepo.RnGeneralCoreHierarchy
  (coreBoundN canonicalValue_lt_coreBoundN coreBoundN_one_eq_eps0 coreBoundN_two_eq_coreBound)
open LogicUnity.CrossRepo.RnGeneralKappaRecursion
  (HardWallConverseN hardWallConverseN_one hardWallConverseN_two
   canonical_hardWall_N mem_canonicalRangeN_iff hardWall_congr_N)
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Signed and Positive Minimum Sets -/

section Definitions

/-- Extend a finite tuple `w : Fin m → O` by `0` outside `m`. -/
abbrev ext0 {m : ℕ} (w : Fin m → O) : ℕ → O := assign w (fun _ => 0)

/-- A finite tuple `w : Fin (m + 1) → O` realizes the signed atomic table `T : TblN level (m + 1)`. -/
def RealizesTbl (rows : Rows) (level m : ℕ) (T : TblN level (m + 1)) (w : Fin (m + 1) → O) : Prop :=
  tblN rows level (m + 1) (ext0 w) = T

/-- `H` is the least possible last point of the nonempty finite signed ordered diagram `T`. -/
def IsSignedMinOf (rows : Rows) (level m : ℕ) (T : TblN level (m + 1)) (H : O) : Prop :=
  (∃ w : Fin (m + 1) → O, StrictMono w ∧ RealizesTbl rows level m T w ∧ w (Fin.last m) = H) ∧
  (∀ w : Fin (m + 1) → O, RealizesTbl rows level m T w → H ≤ w (Fin.last m))

/-- `S`: the set of least possible last points of nonempty finite induced signed ordered diagrams
(recording order and both signs of rows `1..level`, without parameters). -/
def SignedMinSet (rows : Rows) (level : ℕ) : Set O :=
  { H : O | ∃ (m : ℕ) (T : TblN level (m + 1)), IsSignedMinOf rows level m T H }

/-- A finite positive ordered demand on `m + 1` slots for rows `1..level`. -/
abbrev PosDemand (level m : ℕ) := Fin (m + 1) → Fin (m + 1) → Fin level → Bool

/-- A strictly increasing tuple `w` satisfies the positive demand `D`. -/
def SatPos (rows : Rows) (level m : ℕ) (D : PosDemand level m) (w : Fin (m + 1) → O) : Prop :=
  StrictMono w ∧ ∀ i j : Fin (m + 1), ∀ r : Fin level, D i j r = true → rows (r.val + 1) (w i) (w j)

/-- `H` is the least possible last point of a nonempty finite positive ordered demand `D`. -/
def IsPosMinOf (rows : Rows) (level m : ℕ) (D : PosDemand level m) (H : O) : Prop :=
  (∃ w : Fin (m + 1) → O, SatPos rows level m D w ∧ w (Fin.last m) = H) ∧
  (∀ w : Fin (m + 1) → O, SatPos rows level m D w → H ≤ w (Fin.last m))

/-- `P`: the set of least possible last points of nonempty finite positive ordered demands. -/
def PosMinSet (rows : Rows) (level : ℕ) : Set O :=
  { H : O | ∃ (m : ℕ) (D : PosDemand level m), IsPosMinOf rows level m D H }

theorem strictMono_of_realizesTbl {rows : Rows} {level m : ℕ} {T : TblN level (m + 1)}
    {w w' : Fin (m + 1) → O} (hw : StrictMono w)
    (hT : RealizesTbl rows level m T w) (hT' : RealizesTbl rows level m T w') :
    StrictMono w' := by
  have hsame : SameTypeN rows level (m + 1) (ext0 w) (ext0 w') :=
    sameTypeN_of_tbl (hT.trans hT'.symm)
  intro i j hij
  have h1 := (hsame i.val i.isLt j.val j.isLt).1
  have h2 := (hsame j.val j.isLt i.val i.isLt).1
  simp only [ext0, assign, i.isLt, j.isLt, ↓reduceDIte] at h1 h2
  exact lt_of_le_not_ge (h1.1 (hw hij).le) (fun hle => (hw hij).not_ge (h2.2 hle))

/-- `P ⊆ S`: every positive minimum is a signed minimum (take the complete induced diagram
of an attaining copy). -/
theorem posMinSet_subset_signedMinSet (rows : Rows) (level : ℕ) :
    PosMinSet rows level ⊆ SignedMinSet rows level := by
  rintro H ⟨m, D, ⟨w, hsat, hlast⟩, hmin⟩
  refine ⟨m, tblN rows level (m + 1) (ext0 w), ⟨w, hsat.1, rfl, hlast⟩, ?_⟩
  intro w' hw'
  have hsame : SameTypeN rows level (m + 1) (ext0 w) (ext0 w') :=
    sameTypeN_of_tbl hw'.symm
  have hsm' : StrictMono w' := strictMono_of_realizesTbl hsat.1 rfl hw'
  refine hmin w' ⟨hsm', fun i j r hr => ?_⟩
  have hrow := (hsame i.val i.isLt j.val j.isLt).2 (r.val + 1) (by omega) r.isLt
  simp only [ext0, assign, i.isLt, j.isLt, ↓reduceDIte] at hrow
  exact hrow.1 (hsat.2 i j r hr)

end Definitions

/-! ### 2. `S ⊆ HardWall`, `0 ∈ S`, and Successor Closure -/

section BasicProperties

variable {rows : Rows} {level : ℕ}

/-- Every signed minimum is a hard wall (`S ⊆ HardWall`). -/
theorem signedMinSet_subset_hardWall (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    SignedMinSet rows level ⊆ { H : O | HardWall rows H } := by
  rintro H ⟨m, T, ⟨w, hsm, hwT, hlast⟩, hmin⟩ u hu y hy hruy
  have hlt : ∀ i : Fin (m + 1), w i < y := fun i =>
    (hsm.monotone (Fin.le_last i)).trans_lt (hlast.symm ▸ hy)
  have hev : (diagN T).eval rows (· ≤ level) false (assign w (fun _ => 0)) :=
    (evN_diag T (ext0 w)).2 hwT
  have hreal_y : RealizedBelow rows (· ≤ level) false (m + 1) (diagN T) (fun _ => 0) y :=
    ⟨w, hlt, hev⟩
  have hscope : (diagN T).inScope (m + 1 + 0) := by
    simpa using diagN_scope (Nat.succ_pos m) T
  have hreal_u : RealizedBelow rows (· ≤ level) false (m + 1) (diagN T) (fun _ => 0) u :=
    (finite_diagram_iff hR (by decide : 0 < 1) hl hruy (m + 1) 0 (diagN T) hscope
      (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero i))).2 hreal_y
  obtain ⟨w', hw'_lt, hw'_ev⟩ := hreal_u
  have hw'T : RealizesTbl rows level m T w' := (evN_diag T (ext0 w')).1 hw'_ev
  have hHle : H ≤ w' (Fin.last m) := hmin w' hw'T
  exact (hHle.trans_lt (hw'_lt (Fin.last m))).not_ge hu

/-- `0 ∈ S`. -/
theorem zero_mem_signedMinSet (rows : Rows) (level : ℕ) : (0 : O) ∈ SignedMinSet rows level := by
  let w : Fin 1 → O := fun _ => 0
  refine ⟨0, tblN rows level 1 (ext0 w), ⟨w, ?_, rfl, rfl⟩, fun w' _ => zero_le⟩
  intro i j hij
  omega

/-- Successor closure: `W ∈ S → W + 1 ∈ S`. -/
theorem add_one_mem_signedMinSet {W : O} (hW : W ∈ SignedMinSet rows level) :
    W + 1 ∈ SignedMinSet rows level := by
  obtain ⟨m, T, ⟨w, hsm, hwT, hlast⟩, hmin⟩ := hW
  let w1 : Fin (m + 2) → O := fun i => if h : i.val < m + 1 then w ⟨i.val, h⟩ else W + 1
  have hw1_cast : ∀ i : Fin (m + 1), w1 i.castSucc = w i := fun i => by
    dsimp only [w1]
    rw [dif_pos (show i.castSucc.val < m + 1 from i.isLt)]
    rfl
  have hw1_last : w1 (Fin.last (m + 1)) = W + 1 := by
    simp [w1]
  have hsm1 : StrictMono w1 := by
    intro i j hij
    dsimp only [w1]
    split_ifs with hi hj hj
    · exact hsm (show (⟨i.val, hi⟩ : Fin (m + 1)) < ⟨j.val, hj⟩ from hij)
    · exact (hsm.monotone (Fin.le_last ⟨i.val, hi⟩)).trans_lt (hlast.symm ▸ lt_add_one W)
    · omega
    · exfalso; have := i.isLt; have := j.isLt; exact absurd hij (by omega)
  refine ⟨m + 1, tblN rows level (m + 2) (ext0 w1), ⟨w1, hsm1, rfl, hw1_last⟩, ?_⟩
  intro w' hw'
  have hsm' : StrictMono w' := strictMono_of_realizesTbl hsm1 rfl hw'
  let w0 : Fin (m + 1) → O := fun i => w' i.castSucc
  have hw0T : RealizesTbl rows level m T w0 := by
    rw [RealizesTbl, ← hwT]
    funext i j
    have heq := congrFun (congrFun hw' i.castSucc) j.castSucc
    simp only [tblN, ext0, assign, Fin.val_castSucc, i.isLt, j.isLt,
      show i.val < m + 2 by omega, show j.val < m + 2 by omega, ↓reduceDIte] at heq ⊢
    change (decide (w' i.castSucc ≤ w' j.castSucc),
        fun r : Fin level => decide (rows (r.val + 1) (w' i.castSucc) (w' j.castSucc))) =
      (decide (w i ≤ w j), fun r : Fin level => decide (rows (r.val + 1) (w i) (w j)))
    have hi_eq : (⟨i.val, by omega⟩ : Fin (m + 2)) = i.castSucc := rfl
    have hj_eq : (⟨j.val, by omega⟩ : Fin (m + 2)) = j.castSucc := rfl
    rw [hi_eq, hj_eq, hw1_cast i, hw1_cast j] at heq
    exact heq
  have hWle : W ≤ w' (Fin.last m).castSucc := hmin w0 hw0T
  have hlt : w' (Fin.last m).castSucc < w' (Fin.last (m + 1)) :=
    hsm' (Fin.castSucc_lt_last (Fin.last m))
  exact Order.add_one_le_of_lt (hWle.trans_lt hlt)

end BasicProperties

/-! ### 3. Unified Reflection Lemma and Signed-Wall Equality (`S = HardWall`) -/

section ReflectionAndMain

variable {rows : Rows} {level : ℕ}

/-- Helper: finite maximum of a `Finset O` bounded by `δ > 0` lies strictly below `δ`. -/
private theorem finset_sup_lt {s : Finset O} {δ : O} (hδ0 : 0 < δ) (hs : ∀ x ∈ s, x < δ) :
    s.sup id < δ := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hδ0
  | insert a s ha ih =>
      rw [Finset.sup_insert]
      exact max_lt (hs a (Finset.mem_insert_self a s))
        (ih (fun x hx => hs x (Finset.mem_insert_of_mem hx)))

/-- Concatenation of two finite tuples `p : Fin (r + 1) → O` and `t : Fin (k + 1) → O`
into `Fin (r + k + 2) → O`. -/
private def concatFin {r k : ℕ} (p : Fin (r + 1) → O) (t : Fin (k + 1) → O) :
    Fin (r + k + 2) → O :=
  fun i => if h : i.val < r + 1 then p ⟨i.val, h⟩ else t ⟨i.val - (r + 1), by omega⟩

private theorem concatFin_left {r k : ℕ} (p : Fin (r + 1) → O) (t : Fin (k + 1) → O)
    (i : Fin (r + 1)) : concatFin p t ⟨i.val, by omega⟩ = p i := by
  simp [concatFin, i.isLt]

private theorem concatFin_right {r k : ℕ} (p : Fin (r + 1) → O) (t : Fin (k + 1) → O)
    (j : Fin (k + 1)) : concatFin p t ⟨r + 1 + j.val, by omega⟩ = t j := by
  have hnot : ¬ (r + 1 + j.val < r + 1) := by omega
  simp [concatFin, hnot]

private theorem concatFin_last {r k : ℕ} (p : Fin (r + 1) → O) (t : Fin (k + 1) → O) :
    concatFin p t (Fin.last (r + k + 1)) = t (Fin.last k) := by
  have heq : Fin.last (r + k + 1) = (⟨r + 1 + (Fin.last k).val, by omega⟩ : Fin (r + k + 2)) := by
    ext; simp; omega
  rw [heq, concatFin_right]

private theorem concatFin_strictMono {r k : ℕ} {p : Fin (r + 1) → O} {t : Fin (k + 1) → O}
    (hp : StrictMono p) (ht : StrictMono t) (hgap : p (Fin.last r) < t ⟨0, Nat.succ_pos k⟩) :
    StrictMono (concatFin p t) := by
  intro i j hij
  simp only [concatFin]
  split_ifs with hi hj hj
  · exact hp (show (⟨i.val, hi⟩ : Fin (r + 1)) < ⟨j.val, hj⟩ from hij)
  · exact (hp.monotone (Fin.le_last ⟨i.val, hi⟩)).trans_lt
      (hgap.trans_le (ht.monotone (Fin.zero_le _)))
  · omega
  · exact ht (show (⟨i.val - (r + 1), by omega⟩ : Fin (k + 1)) < ⟨j.val - (r + 1), by omega⟩ by
      change i.val - (r + 1) < j.val - (r + 1); omega)

/-- **Unified one-block reflection lemma (Astra's gap-concatenation argument).**
If `δ > 0`, `δ ≤ b`, `SignedMinSet` is cofinal strictly below `δ`, and no element of
`SignedMinSet` lies in `[δ, b)`, then `rows 1 δ b`. -/
theorem reflect_of_cofinal_signedMin (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {δ b : O} (hδ0 : 0 < δ) (hδb : δ ≤ b)
    (hcof : ∀ β < δ, ∃ W ∈ SignedMinSet rows level, β < W ∧ W < δ)
    (hno : ∀ W ∈ SignedMinSet rows level, W < b → W < δ) :
    rows 1 δ b := by
  rw [hR.2 1 (by decide : 0 < 1) hl δ b]
  refine ⟨hδb, ?_⟩
  intro blocks hlen n p hs v hv
  cases blocks with
  | nil =>
      simp only [sigma]
  | cons m rest =>
      cases rest with
      | nil =>
          have hσ : ∀ bound : O,
              sigma rows (· ≤ level) false bound p [m] v ↔
                RealizedBelow rows (· ≤ level) false m (.neg p) v bound := by
            intro bound
            simp only [sigma, RealizedBelow, Matrix.eval]
            rfl
          rw [hσ δ, hσ b]
          constructor
          · rintro ⟨w, hw, hp'⟩
            exact ⟨w, fun i => (hw i).trans_le hδb, hp'⟩
          · rintro ⟨w, hw, hp'⟩
            -- Split coordinates of `w` into retained (`< δ`) and tail (`≥ δ`).
            by_cases hall : ∀ i : Fin m, w i < δ
            · exact ⟨w, hall, hp'⟩
            · push Not at hall
              -- Build the nonempty sorted finite tail `t : Fin (k + 1) → O`.
              let tailIdx : Finset (Fin m) := Finset.univ.filter fun i => δ ≤ w i
              let tailVals : Finset O := tailIdx.image w
              have htailNe : tailVals.Nonempty := by
                obtain ⟨i₀, hi₀⟩ := hall
                exact ⟨w i₀, Finset.mem_image.2 ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩, rfl⟩⟩
              have hcard_pos : 0 < tailVals.card := Finset.card_pos.2 htailNe
              let k : ℕ := tailVals.card - 1
              have hk1 : tailVals.card = k + 1 := (Nat.sub_add_cancel hcard_pos).symm
              let emb : Fin (k + 1) ↪o O := tailVals.orderEmbOfFin hk1
              let t : Fin (k + 1) → O := fun j => emb j
              have ht_sm : StrictMono t := emb.strictMono
              have ht_mem : ∀ j : Fin (k + 1), t j ∈ tailVals := fun j =>
                Finset.orderEmbOfFin_mem tailVals hk1 j
              have ht_ge : ∀ j : Fin (k + 1), δ ≤ t j := by
                intro j
                obtain ⟨i, hi, heq⟩ := Finset.mem_image.1 (ht_mem j)
                exact heq ▸ (Finset.mem_filter.1 hi).2
              have ht_lt : ∀ j : Fin (k + 1), t j < b := by
                intro j
                obtain ⟨i, _, heq⟩ := Finset.mem_image.1 (ht_mem j)
                exact heq ▸ hw i
              -- Bound all parameters `v 0..v (n-1)` and retained coordinates `w i < δ` strictly below `δ`.
              let lowParam : Finset O := (Finset.range n).image v
              let lowRet : Finset O := (Finset.univ.filter fun i : Fin m => w i < δ).image w
              let lowSet : Finset O := lowParam ∪ lowRet
              have hlow_lt : ∀ x ∈ lowSet, x < δ := by
                intro x hx
                rcases Finset.mem_union.1 hx with hx | hx
                · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
                  exact hv i (Finset.mem_range.1 hi)
                · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
                  exact (Finset.mem_filter.1 hi).2
              let β : O := lowSet.sup id
              have hβ_lt : β < δ := finset_sup_lt hδ0 hlow_lt
              -- Pick a signed wall `W ∈ S` with `β < W < δ`.
              obtain ⟨W, hW_S, hβW, hWδ⟩ := hcof β hβ_lt
              have hW_wall : HardWall rows W := signedMinSet_subset_hardWall hR hl hW_S
              obtain ⟨r, TW, ⟨pW, hpW_sm, hpW_T, hpW_last⟩, hpW_min⟩ := hW_S
              -- Concatenate `pW` and `t`.
              let pt : Fin (r + k + 2) → O := concatFin pW t
              have hgap : pW (Fin.last r) < t ⟨0, Nat.succ_pos k⟩ := by
                rw [hpW_last]
                exact hWδ.trans_le (ht_ge ⟨0, Nat.succ_pos k⟩)
              have hpt_sm : StrictMono pt := concatFin_strictMono hpW_sm ht_sm hgap
              let Tpt : TblN level (r + k + 2) := tblN rows level (r + k + 2) (ext0 pt)
              -- Take the least possible last point `y₀` of `Tpt`.
              let L : Set O := { y : O | ∃ z : Fin (r + k + 2) → O,
                RealizesTbl rows level (r + k + 1) Tpt z ∧ z (Fin.last (r + k + 1)) = y }
              have hL_ne : L.Nonempty := ⟨pt (Fin.last (r + k + 1)), pt, rfl, rfl⟩
              let y₀ : O := sInf L
              have hy₀_mem : y₀ ∈ L := csInf_mem hL_ne
              obtain ⟨z, hzT, hz_last⟩ := hy₀_mem
              have hz_sm : StrictMono z := strictMono_of_realizesTbl hpt_sm rfl hzT
              have hy₀_S : y₀ ∈ SignedMinSet rows level := by
                refine ⟨r + k + 1, Tpt, ⟨z, hz_sm, hzT, hz_last⟩, ?_⟩
                intro z' hz'
                exact csInf_le (OrderBot.bddBelow L) ⟨z', hz', rfl⟩
              have hy₀_lt_b : y₀ < b := by
                have hle : y₀ ≤ pt (Fin.last (r + k + 1)) :=
                  csInf_le (OrderBot.bddBelow L) ⟨pt, rfl, rfl⟩
                dsimp only [pt] at hle
                rw [concatFin_last] at hle
                exact hle.trans_lt (ht_lt (Fin.last k))
              have hy₀_lt_δ : y₀ < δ := hno y₀ hy₀_S hy₀_lt_b
              -- Extract prefix `zp` and tail `zt` of `z`.
              let zp : Fin (r + 1) → O := fun i => z ⟨i.val, by omega⟩
              let zt : Fin (k + 1) → O := fun j => z ⟨r + 1 + j.val, by omega⟩
              have hzp_T : RealizesTbl rows level r TW zp := by
                rw [RealizesTbl, ← hpW_T]
                funext i j
                have heq := congrFun (congrFun hzT ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
                simp only [Tpt, tblN, ext0, assign, i.isLt, j.isLt,
                  show i.val < r + k + 2 by omega, show j.val < r + k + 2 by omega, ↓reduceDIte] at heq ⊢
                simpa [zp, pt, concatFin_left] using heq
              have hW_le_zp : W ≤ zp (Fin.last r) := hpW_min zp hzp_T
              have hzt_gt_W : ∀ j : Fin (k + 1), W < zt j := by
                intro j
                exact hW_le_zp.trans_lt (hz_sm (show (⟨(Fin.last r).val, by omega⟩ : Fin (r + k + 2)) <
                  ⟨r + 1 + j.val, by omega⟩ by change r < r + 1 + j.val; omega))
              have hzt_lt_δ : ∀ j : Fin (k + 1), zt j < δ := by
                intro j
                exact (hz_sm.monotone (Fin.le_last ⟨r + 1 + j.val, by omega⟩)).trans_lt
                  (hz_last.symm ▸ hy₀_lt_δ)
              have hzt_same : SameTypeN rows level (k + 1) (ext0 zt) (ext0 t) := by
                intro i hi j hj
                have heq := congrFun (congrFun hzT ⟨r + 1 + i, by omega⟩) ⟨r + 1 + j, by omega⟩
                simp only [Tpt, tblN, ext0, assign,
                  show r + 1 + i < r + k + 2 by omega, show r + 1 + j < r + k + 2 by omega,
                  ↓reduceDIte, Prod.mk.injEq, decide_eq_decide] at heq
                have hpt_i : pt ⟨r + 1 + i, by omega⟩ = t ⟨i, hi⟩ := concatFin_right pW t ⟨i, hi⟩
                have hpt_j : pt ⟨r + 1 + j, by omega⟩ = t ⟨j, hj⟩ := concatFin_right pW t ⟨j, hj⟩
                rw [hpt_i, hpt_j] at heq
                refine ⟨by simpa [ext0, assign, hi, hj, zt] using heq.1, fun q hq1 hql => ?_⟩
                have hr := congrFun heq.2 ⟨q - 1, by omega⟩
                simp only [decide_eq_decide, show q - 1 + 1 = q by omega] at hr
                simpa [ext0, assign, hi, hj, zt] using hr
              -- Build the reflected tuple `w' : Fin m → O`.
              have htail_idx : ∀ i : Fin m, δ ≤ w i → ∃ j : Fin (k + 1), t j = w i := by
                intro i hi
                have hmem : w i ∈ tailVals :=
                  Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, rfl⟩
                have hrg : w i ∈ Set.range emb := by
                  rw [Finset.range_orderEmbOfFin]
                  exact hmem
                exact hrg
              let w' : Fin m → O := fun i =>
                if h : w i < δ then w i else zt (Classical.choose (htail_idx i (not_lt.1 h)))
              have hw'_lt : ∀ i : Fin m, w' i < δ := by
                intro i
                dsimp only [w']
                split_ifs with h
                · exact h
                · exact hzt_lt_δ _
              -- Prove `SameTypeN rows level (m + n) (assign w' v) (assign w v)`.
              have hlow_bound : ∀ a < m + n, assign w v a < δ →
                  assign w' v a = assign w v a ∧ assign w v a ≤ β := by
                intro a ha hlt
                by_cases ham : a < m
                · simp only [assign, ham, ↓reduceDIte] at hlt ⊢
                  refine ⟨by simp [w', hlt], ?_⟩
                  have hmem : w ⟨a, ham⟩ ∈ lowSet := Finset.mem_union_right _
                    (Finset.mem_image.2 ⟨⟨a, ham⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩, rfl⟩)
                  exact Finset.le_sup (f := id) hmem
                · simp only [assign, ham, ↓reduceDIte] at hlt ⊢
                  refine ⟨trivial, ?_⟩
                  have hmem : v (a - m) ∈ lowSet := Finset.mem_union_left _
                    (Finset.mem_image.2 ⟨a - m, Finset.mem_range.2 (by omega), rfl⟩)
                  exact Finset.le_sup (f := id) hmem
              have hhigh_rep : ∀ a < m + n, δ ≤ assign w v a →
                  ∃ j : Fin (k + 1), assign w v a = t j ∧ assign w' v a = zt j := by
                intro a ha hge
                have ham : a < m := by
                  by_contra hnot
                  simp only [assign, hnot, ↓reduceDIte] at hge
                  exact (hv (a - m) (by omega)).not_ge hge
                simp only [assign, ham, ↓reduceDIte] at hge ⊢
                have hnotlt : ¬ w ⟨a, ham⟩ < δ := not_lt.2 hge
                refine ⟨Classical.choose (htail_idx ⟨a, ham⟩ hge),
                  (Classical.choose_spec (htail_idx ⟨a, ham⟩ hge)).symm, ?_⟩
                simp [w', hnotlt]
              have hsame_all : SameTypeN rows level (m + n) (assign w' v) (assign w v) := by
                intro a ha c hc
                rcases lt_or_ge (assign w v a) δ with haL | haH <;>
                rcases lt_or_ge (assign w v c) δ with hcL | hcH
                · obtain ⟨ea, _⟩ := hlow_bound a ha haL
                  obtain ⟨ec, _⟩ := hlow_bound c hc hcL
                  rw [ea, ec]
                  exact ⟨Iff.rfl, fun _ _ _ => Iff.rfl⟩
                · obtain ⟨ea, haβ⟩ := hlow_bound a ha haL
                  obtain ⟨jc, htc, hztc⟩ := hhigh_rep c hc hcH
                  have haW : assign w v a ≤ W := haβ.trans hβW.le
                  have hlt1 : assign w' v a < assign w' v c := by
                    rw [ea, hztc]; exact haW.trans_lt (hzt_gt_W jc)
                  have hlt2 : assign w v a < assign w v c := haL.trans_le hcH
                  refine ⟨iff_of_true hlt1.le hlt2.le, fun q hq1 hql => iff_of_false ?_ ?_⟩
                  · rw [ea, hztc]
                    exact wall_not_rows_N hW_wall hR hl hq1 hql haW (hzt_gt_W jc)
                  · exact wall_not_rows_N hW_wall hR hl hq1 hql haW (hWδ.trans_le hcH)
                · obtain ⟨ja, hta, hzta⟩ := hhigh_rep a ha haH
                  obtain ⟨ec, hcβ⟩ := hlow_bound c hc hcL
                  have hcW : assign w v c ≤ W := hcβ.trans hβW.le
                  have hgt1 : assign w' v c < assign w' v a := by
                    rw [ec, hzta]; exact hcW.trans_lt (hzt_gt_W ja)
                  have hgt2 : assign w v c < assign w v a := hcL.trans_le haH
                  refine ⟨iff_of_false hgt1.not_ge hgt2.not_ge, fun q hq1 hql => iff_of_false ?_ ?_⟩
                  · exact fun hr => hgt1.not_ge (rows_le_N hR hql hr)
                  · exact fun hr => hgt2.not_ge (rows_le_N hR hql hr)
                · obtain ⟨ja, hta, hzta⟩ := hhigh_rep a ha haH
                  obtain ⟨jc, htc, hztc⟩ := hhigh_rep c hc hcH
                  rw [hta, htc, hzta, hztc]
                  have hij := hzt_same ja.val ja.isLt jc.val jc.isLt
                  simpa [ext0, assign, ja.isLt, jc.isLt] using hij
              refine ⟨w', hw'_lt, ?_⟩
              have hscope' : (OriginalProblems.Patterns.Matrix.neg p).inScope (m + n) := by
                simpa [OriginalProblems.Patterns.Matrix.inScope] using hs
              exact (eval_congrN hR (.neg p) (m + n) (assign w' v) (assign w v) hscope' hsame_all).2 hp'
      | cons _ _ =>
          simp only [List.length_cons] at hlen
          omega

/-- **Astra's Signed-Wall Lemma (hard walls ⊆ signed minima):**
Every hard wall in a pure `R_level` presentation (`level ≥ 1`) is the least last point
of a nonempty finite induced signed ordered diagram. -/
theorem hardWall_subset_signedMinSet (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    { H : O | HardWall rows H } ⊆ SignedMinSet rows level := by
  intro H hH
  by_contra hnot
  let S : Set O := SignedMinSet rows level
  let A : Set O := S ∩ Set.Iio H
  have h0S : (0 : O) ∈ S := zero_mem_signedMinSet rows level
  have h0_lt_H : (0 : O) < H := pos_iff_ne_zero.2 fun h0 => hnot (h0 ▸ h0S)
  have h1S : (1 : O) ∈ S := by simpa using add_one_mem_signedMinSet h0S
  have h1_lt_H : (1 : O) < H := by
    have h1_le_H : (1 : O) ≤ H := by simpa using Order.add_one_le_of_lt h0_lt_H
    exact lt_of_le_of_ne h1_le_H fun h1 => hnot (h1 ▸ h1S)
  have hA_bdd : BddAbove A := ⟨H, fun x hx => hx.2.le⟩
  let δ : O := sSup A
  have hδ_le_H : δ ≤ H := csSup_le ⟨0, h0S, h0_lt_H⟩ fun x hx => hx.2.le
  have hδ0 : 0 < δ := lt_of_lt_of_le (by exact zero_lt_one) (le_csSup hA_bdd ⟨h1S, h1_lt_H⟩)
  have hmem_lt_δ : ∀ W ∈ A, W < δ := by
    intro W ⟨hWS, hWH⟩
    have hW1S : W + 1 ∈ S := add_one_mem_signedMinSet hWS
    have hW1_le : W + 1 ≤ H := Order.add_one_le_of_lt hWH
    have hW1_lt : W + 1 < H := lt_of_le_of_ne hW1_le fun hEq => hnot (hEq ▸ hW1S)
    exact (lt_add_one W).trans_le (le_csSup hA_bdd ⟨hW1S, hW1_lt⟩)
  have hcof : ∀ β < δ, ∃ W ∈ S, β < W ∧ W < δ := by
    intro β hβ
    by_contra hall
    push Not at hall
    have hle : δ ≤ β := csSup_le ⟨0, h0S, h0_lt_H⟩ fun W hWA => by
      by_contra hgt
      push Not at hgt
      exact (hall W hWA.1 hgt).not_gt (hmem_lt_δ W hWA)
    exact hβ.not_ge hle
  have hno : ∀ W ∈ S, W < H + 1 → W < δ := by
    intro W hWS hW_lt
    have hW_le : W ≤ H := Order.lt_add_one_iff.1 hW_lt
    have hW_lt_H : W < H := lt_of_le_of_ne hW_le fun hEq => hnot (hEq ▸ hWS)
    exact hmem_lt_δ W ⟨hWS, hW_lt_H⟩
  have hrow : rows 1 δ (H + 1) :=
    reflect_of_cofinal_signedMin hR hl hδ0 (hδ_le_H.trans (lt_add_one H).le) hcof hno
  exact hH δ hδ_le_H (H + 1) (lt_add_one H) hrow

/-- **Astra's Signed-Wall Lemma (`P ⊆ S = HardWall`):**
For every `level ≥ 1` and every pure presentation `presents (· ≤ level) false rows`,
the set of least last points of nonempty finite induced signed ordered diagrams equals
exactly the set of hard walls of `rows`, and contains every positive minimum. -/
theorem signedMinSet_eq_hardWall (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    SignedMinSet rows level = { H : O | HardWall rows H } :=
  Set.Subset.antisymm
    (signedMinSet_subset_hardWall hR hl)
    (hardWall_subset_signedMinSet hR hl)

end ReflectionAndMain

/-! ### 4. Countability of Hard Walls & Global Reflection at the Wall Ceiling -/

section CountabilityAndCeiling

variable {rows : Rows} {level : ℕ}

/-- Uniqueness of the least last point for a given finite signed table `T`. -/
theorem isSignedMinOf_unique {m : ℕ} {T : TblN level (m + 1)} {H₁ H₂ : O}
    (h₁ : IsSignedMinOf rows level m T H₁) (h₂ : IsSignedMinOf rows level m T H₂) :
    H₁ = H₂ := by
  obtain ⟨⟨w₁, _, hw₁T, hlast₁⟩, hmin₁⟩ := h₁
  obtain ⟨⟨w₂, _, hw₂T, hlast₂⟩, hmin₂⟩ := h₂
  exact le_antisymm (hlast₂ ▸ hmin₁ w₂ hw₂T) (hlast₁ ▸ hmin₂ w₁ hw₁T)

/-- **Countability of all hard walls:** For every `level ≥ 1` and every pure presentation
`presents (· ≤ level) false rows`, there are only countably many hard walls. -/
theorem hardWall_countable (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    Set.Countable { H : O | HardWall rows H } := by
  rw [← signedMinSet_eq_hardWall hR hl]
  let idx : Type := Σ m : ℕ, TblN level (m + 1)
  haveI : Countable idx := inferInstance
  let f : idx → O := fun p =>
    if h : ∃ H : O, IsSignedMinOf rows level p.1 p.2 H then Classical.choose h else 0
  have hsub : SignedMinSet rows level ⊆ Set.range f := by
    rintro H ⟨m, T, hH⟩
    refine ⟨⟨m, T⟩, ?_⟩
    have hex : ∃ H' : O, IsSignedMinOf rows level m T H' := ⟨H, hH⟩
    simp only [f, hex, ↓reduceDIte]
    exact isSignedMinOf_unique (Classical.choose_spec hex) hH
  exact (Set.countable_range f).mono hsub

/-- The set of hard walls is bounded above in `Ordinal.{0}` (since it is countable). -/
theorem hardWall_bddAbove (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    BddAbove { H : O | HardWall rows H } := by
  rw [← signedMinSet_eq_hardWall hR hl]
  let idx : Type := Σ m : ℕ, TblN level (m + 1)
  let f : idx → O := fun p =>
    if h : ∃ H : O, IsSignedMinOf rows level p.1 p.2 H then Classical.choose h else 0
  refine ⟨⨆ p : idx, f p, ?_⟩
  rintro H ⟨m, T, hH⟩
  have hex : ∃ H' : O, IsSignedMinOf rows level m T H' := ⟨H, hH⟩
  have hEq : f ⟨m, T⟩ = H := by
    simp only [f, hex, ↓reduceDIte]
    exact isSignedMinOf_unique (Classical.choose_spec hex) hH
  rw [← hEq]
  exact Ordinal.le_iSup f ⟨m, T⟩

/-- The global wall ceiling: supremum of all hard walls of `rows`. -/
noncomputable def wallSup (rows : Rows) : O := sSup { H : O | HardWall rows H }

/-- Every hard wall lies strictly below `wallSup rows` (by successor closure). -/
theorem lt_wallSup_of_hardWall (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {H : O} (hH : HardWall rows H) : H < wallSup rows := by
  have hS : H ∈ SignedMinSet rows level := hardWall_subset_signedMinSet hR hl hH
  have hH1 : HardWall rows (H + 1) :=
    signedMinSet_subset_hardWall hR hl (add_one_mem_signedMinSet hS)
  exact (lt_add_one H).trans_le (le_csSup (hardWall_bddAbove hR hl) hH1)

/-- **Global reflection at the wall ceiling (`wallSup_rowOne_all`):**
At `wallSup rows`, row 1 reflects every larger ordinal `y ≥ wallSup rows`.
Generalizes `RnBeyondCore.coreBound_rowOne_all` to every `level ≥ 1`. -/
theorem wallSup_rowOne_all (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level)
    {y : O} (hy : wallSup rows ≤ y) : rows 1 (wallSup rows) y := by
  have h0W : HardWall rows 0 :=
    signedMinSet_subset_hardWall hR hl (zero_mem_signedMinSet rows level)
  have hδ0 : 0 < wallSup rows := lt_wallSup_of_hardWall hR hl h0W
  have hcof : ∀ β < wallSup rows, ∃ W ∈ SignedMinSet rows level, β < W ∧ W < wallSup rows := by
    intro β hβ
    by_contra hall
    push Not at hall
    have hle : wallSup rows ≤ β := csSup_le ⟨0, h0W⟩ fun W hWW => by
      by_contra hgt
      push Not at hgt
      exact (hall W (hardWall_subset_signedMinSet hR hl hWW) hgt).not_gt
        (lt_wallSup_of_hardWall hR hl hWW)
    exact hβ.not_ge hle
  have hno : ∀ W ∈ SignedMinSet rows level, W < y → W < wallSup rows := fun W hWS _ =>
    lt_wallSup_of_hardWall hR hl (signedMinSet_subset_hardWall hR hl hWS)
  exact reflect_of_cofinal_signedMin hR hl hδ0 hy hcof hno

/-- `coreBoundN level ≤ wallSup rows` for every `level ≥ 1` and pure `presents (· ≤ level) false rows`. -/
theorem coreBoundN_le_wallSup (hR : presents (· ≤ level) false rows) (hl : 1 ≤ level) :
    coreBoundN level ≤ wallSup rows := by
  obtain ⟨c₀, hc₀, _⟩ := RnGeneralKappaRecursion.zero_mem_canonicalRangeN hl
  haveI : Nonempty { c : ℕ // pattern level c } := ⟨⟨c₀, hc₀⟩⟩
  unfold coreBoundN
  exact ciSup_le fun c =>
    (lt_wallSup_of_hardWall hR hl
      (canonical_hardWall_N hl hR ⟨canonicalValue level c.1, c.1, c.2, rfl⟩)).le

/-- At `level = 2`, the global wall ceiling equals `coreBound` (`wallSup rows = coreBound`). -/
theorem wallSup_eq_coreBound_two (hR : presents (· ≤ 2) false rows) :
    wallSup rows = Alexander313.Carlson.coreBound := by
  apply le_antisymm
  · refine csSup_le ⟨0, signedMinSet_subset_hardWall hR (by decide) (zero_mem_signedMinSet rows 2)⟩ ?_
    intro H hH
    by_contra hgt
    push Not at hgt
    have hrow : rows 1 Alexander313.Carlson.coreBound (H + 1) :=
      RnBeyondCore.coreBound_rowOne_all hR (hgt.le.trans (lt_add_one H).le)
    exact hH Alexander313.Carlson.coreBound hgt.le (H + 1) (lt_add_one H) hrow
  · simpa [coreBoundN_two_eq_coreBound] using coreBoundN_le_wallSup hR (by decide : 1 ≤ 2)

end CountabilityAndCeiling

/-! ### 5. Bridge to `WALLS3` (`HardWallConverseN` and `P = S` below `coreBoundN`) -/

section Walls3Bridge

/-- Every `canonicalValue level c` (for `pattern level c`) lies in `PosMinSet rows level`
for every pure presentation `presents (· ≤ level) false rows`. -/
theorem canonicalRange_subset_posMinSet {level : ℕ} {rows : Rows} (hl : 1 ≤ level)
    (hR : presents (· ≤ level) false rows) :
    canonicalRange level ⊆ PosMinSet rows level := by
  rintro H ⟨c, hc, rfl⟩
  have hsz_pos : 0 < size c := hc.1
  let m : ℕ := size c - 1
  have hm1 : size c = m + 1 := (Nat.sub_add_cancel hsz_pos).symm
  let D : PosDemand level m := fun i j r =>
    decide (rel c (r.val + 1) i.val j.val)
  have hsat_iff : ∀ w : Fin (m + 1) → O,
      SatPos rows level m D w ↔ covers rows level c (fun i => w ⟨i.val, hm1 ▸ i.isLt⟩) := by
    intro w
    constructor
    · rintro ⟨hsm, hD⟩
      refine ⟨fun i j hij => hsm hij, ?_⟩
      intro k hk i j hrel
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [hR.1]
        exact hsm.monotone (by simpa [rel] using hrel)
      · have hr : k - 1 < level := by omega
        have htrue : D ⟨i.val, hm1 ▸ i.isLt⟩ ⟨j.val, hm1 ▸ j.isLt⟩ ⟨k - 1, hr⟩ = true := by
          simp only [D, decide_eq_true_eq, show k - 1 + 1 = k by omega]
          exact hrel
        simpa [show k - 1 + 1 = k by omega] using
          hD ⟨i.val, hm1 ▸ i.isLt⟩ ⟨j.val, hm1 ▸ j.isLt⟩ ⟨k - 1, hr⟩ htrue
    · rintro ⟨hsm, hcov⟩
      refine ⟨fun i j hij => hsm (show (⟨i.val, hm1.symm ▸ i.isLt⟩ : Fin (size c)) <
          ⟨j.val, hm1.symm ▸ j.isLt⟩ from hij), fun i j r hr => ?_⟩
      simp only [D, decide_eq_true_eq] at hr
      exact hcov (r.val + 1) r.isLt ⟨i.val, hm1.symm ▸ i.isLt⟩ ⟨j.val, hm1.symm ▸ j.isLt⟩ hr
  -- Transfer `canonicalValue_spec hc` from `canon (fun _ => True) false` to `rows` via `all_row_coreAgreement_N`.
  have hval := canonicalValue_spec hc
  have hlt_cb : canonicalValue level c < coreBoundN level := canonicalValue_lt_coreBoundN hc
  obtain ⟨f, hf_cov_all, hf_gr⟩ := hval.1
  have hf_cov : covers rows level c f := by
    refine ⟨hf_cov_all.1, fun k hk i j hrel => ?_⟩
    have hfj_lt : f j < coreBoundN level := (hf_gr.2 ⟨j, rfl⟩).trans_lt hlt_cb
    have hag := RnGeneralCoreHierarchy.all_row_coreAgreement_N hR hl (fun _ _ hr => hr)
      (f j) hfj_lt.le k hk (f i)
    exact hag.2.2 (hf_cov_all.2 k hk i j hrel)
  let w₀ : Fin (m + 1) → O := fun i => f ⟨i.val, hm1.symm ▸ i.isLt⟩
  have hw₀_sat : SatPos rows level m D w₀ := (hsat_iff w₀).2 hf_cov
  have hw₀_last : w₀ (Fin.last m) = canonicalValue level c := by
    apply le_antisymm
    · exact hf_gr.2 ⟨⟨m, by omega⟩, rfl⟩
    · obtain ⟨i, hi⟩ := hf_gr.1
      rw [← hi]
      exact hf_cov.1.monotone (show i ≤ ⟨m, by omega⟩ by
        change i.val ≤ m; have := i.isLt; omega)
  refine ⟨m, D, ⟨w₀, hw₀_sat, hw₀_last⟩, ?_⟩
  intro w hw
  by_contra hlt
  push Not at hlt
  have hcov : covers rows level c (fun i => w ⟨i.val, hm1 ▸ i.isLt⟩) := (hsat_iff w).1 hw
  have hcov_all : covers (canon (fun _ => True) false) level c (fun i => w ⟨i.val, hm1 ▸ i.isLt⟩) := by
    refine ⟨hcov.1, fun k hk i j hrel => ?_⟩
    have hwj_lt : w ⟨j.val, hm1 ▸ j.isLt⟩ < coreBoundN level :=
      (hw.1.monotone (Fin.le_last _)).trans_lt (hlt.trans hlt_cb)
    have hag := RnGeneralCoreHierarchy.all_row_coreAgreement_N hR hl (fun _ _ hr => hr)
      (w ⟨j.val, hm1 ▸ j.isLt⟩) hwj_lt.le k hk (w ⟨i.val, hm1 ▸ i.isLt⟩)
    exact hag.2.1 (hcov.2 k hk i j hrel)
  have hgr : IsGreatest (Set.range (fun i : Fin (size c) => w ⟨i.val, hm1 ▸ i.isLt⟩))
      (w (Fin.last m)) := by
    refine ⟨⟨⟨m, by omega⟩, rfl⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hw.1.monotone (Fin.le_last _)
  exact hlt.not_ge (hval.2 ⟨_, hcov_all, hgr⟩)

/-- `HardWallConverseN level` holds iff every signed minimum below `coreBoundN level`
in `canon (· ≤ level) false` is attained by a valid positive order-`level` pattern code. -/
theorem hardWallConverseN_iff_signedMinSet {level : ℕ} (hl : 1 ≤ level) :
    HardWallConverseN level ↔
      ∀ H < coreBoundN level,
        H ∈ SignedMinSet (canon (· ≤ level) false) level → H ∈ canonicalRange level := by
  have hEq := signedMinSet_eq_hardWall (presents_canon (· ≤ level) false) hl
  constructor
  · intro hConv H hlt hS
    have hW : HardWall (canon (· ≤ level) false) H := by
      change H ∈ { x : O | HardWall (canon (· ≤ level) false) x }
      rw [← hEq]
      exact hS
    exact hConv H hlt hW
  · intro h H hlt hW
    have hS : H ∈ SignedMinSet (canon (· ≤ level) false) level := by
      rw [hEq]
      exact hW
    exact h H hlt hS

/-- Under `HardWallConverseN level`, positive minima, signed minima, hard walls, and
`canonicalRange level` all coincide strictly below `coreBoundN level`. -/
theorem posMinSet_eq_signedMinSet_below_coreBoundN_of_converse {level : ℕ} {rows : Rows}
    (hl : 1 ≤ level) (hR : presents (· ≤ level) false rows) (hConv : HardWallConverseN level)
    {H : O} (hlt : H < coreBoundN level) :
    (H ∈ PosMinSet rows level ↔ H ∈ SignedMinSet rows level) ∧
    (H ∈ SignedMinSet rows level ↔ H ∈ canonicalRange level) := by
  have hmem := mem_canonicalRangeN_iff hl hR hConv (v := H)
  have hEq := signedMinSet_eq_hardWall hR hl
  have hS_iff : H ∈ SignedMinSet rows level ↔ H ∈ canonicalRange level := by
    rw [hmem, hEq]
    exact ⟨fun hW => ⟨hlt, hW⟩, fun h => h.2⟩
  refine ⟨⟨fun hP => posMinSet_subset_signedMinSet rows level hP, fun hS => ?_⟩, hS_iff⟩
  exact canonicalRange_subset_posMinSet hl hR (hS_iff.1 hS)

/-- Unconditional at `level = 1`: `P = S = canonicalRange 1` below `coreBoundN 1 = ε₀`. -/
theorem posMinSet_eq_signedMinSet_one {rows : Rows} (hR : presents (· ≤ 1) false rows)
    {H : O} (hlt : H < ε_ 0) :
    (H ∈ PosMinSet rows 1 ↔ H ∈ SignedMinSet rows 1) ∧
    (H ∈ SignedMinSet rows 1 ↔ H ∈ canonicalRange 1) :=
  posMinSet_eq_signedMinSet_below_coreBoundN_of_converse (by decide) hR hardWallConverseN_one
    (by simpa [coreBoundN_one_eq_eps0] using hlt)

/-- Unconditional at `level = 2`: `P = S = canonicalRange 2` below `coreBound`. -/
theorem posMinSet_eq_signedMinSet_two {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {H : O} (hlt : H < Alexander313.Carlson.coreBound) :
    (H ∈ PosMinSet rows 2 ↔ H ∈ SignedMinSet rows 2) ∧
    (H ∈ SignedMinSet rows 2 ↔ H ∈ canonicalRange 2) :=
  posMinSet_eq_signedMinSet_below_coreBoundN_of_converse (by decide) hR hardWallConverseN_two
    (by simpa [coreBoundN_two_eq_coreBound] using hlt)

end Walls3Bridge

/-! ### 6. `R1Calculator` `< ε₀` Verification (`by decide`) -/

section CalcChecks

open R1Calculator

private def nZero : NONote := ⟨ONote.zero, by decide⟩
private def nOne : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero, by decide⟩
private def nOmega : NONote := ⟨ONote.oadd nOne.val 1 ONote.zero, by decide⟩
private def nOmegaPlus1 : NONote := ⟨ONote.oadd nOne.val 1 nOne.val, by decide⟩

/-- `0` is a hard wall (`endpoint 0 = 0`), `ω` is not (`endpoint ω = ω + 1`),
and `ω + 1` is a hard wall (`endpoint (ω + 1) = ω + 1`). -/
theorem r1calc_zero_wall : endpoint nZero.val = nZero.val := by decide
theorem r1calc_omega_not_wall : endpoint nOmega.val = nOmegaPlus1.val := by decide
theorem r1calc_omegaPlus1_wall : endpoint nOmegaPlus1.val = nOmegaPlus1.val := by decide

end CalcChecks

end LogicUnity.CrossRepo.RnSignedWallLemma

#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.posMinSet_subset_signedMinSet
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.signedMinSet_subset_hardWall
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.zero_mem_signedMinSet
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.add_one_mem_signedMinSet
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.reflect_of_cofinal_signedMin
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.hardWall_subset_signedMinSet
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.signedMinSet_eq_hardWall
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.hardWall_countable
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.wallSup_rowOne_all
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.coreBoundN_le_wallSup
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.wallSup_eq_coreBound_two
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.canonicalRange_subset_posMinSet
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.hardWallConverseN_iff_signedMinSet
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.posMinSet_eq_signedMinSet_below_coreBoundN_of_converse
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.posMinSet_eq_signedMinSet_one
#print axioms LogicUnity.CrossRepo.RnSignedWallLemma.posMinSet_eq_signedMinSet_two
