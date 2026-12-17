import LogicUnity.CrossRepo.RnKappaRecursion
import LogicUnity.CrossRepo.RnCompositionalCode
import LogicUnity.CrossRepo.RnCodedMinima
import LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws
import LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilonOrder
import R1Calculator.Correctness

/-!
# Complete `< ε₀` Order-Two Code Compiler (`wrapCode` and `compileONote`)

Continuing `ROADMAP.md` queue item `COMPILER` from Phase 3
(`2026-12-17-UnitNotationCompilerEps.lean`):

1. **Exact `< ε₀` `κ`/`lh` calibration:**
   - `lhVal_eq_principalSum`: for every `a : R1Calculator.NONote`,
     `lhVal a.repr = (R1Calculator.principalSum a.val).repr`.
   - `kappaVal_opow`: for every `e : R1Calculator.NONote` with `e.val ≠ 0`,
     `kappaVal rows (ω ^ e.repr) = ω ^ e.repr`.
2. **Computable `wrapCode` (`α ↦ ω^(1+α)`) and `serialCat`:**
   - For every valid pure-`R₁` code `c` (`PureR1Code c`) with `canonicalValue 2 c = lhVal a.repr`:
     `canonicalValue 2 (wrapCode c) = lhVal (ω ^ (1 + a.repr))` and
     `valueIndex (wrapCodeVal c) = ω ^ (1 + a.repr)`.
3. **Complete `< ε₀` compiler (`compileONote`):**
   - Compiles **every** normalized `ONote` (`a : NONote`, arbitrary nested `ω^α` towers below `ε₀`)
     into a valid `encodeMatrix 2` code (`pattern 2 (compileONote a.val)`) with exact
     `canonicalValue 2 = lhVal a.repr`, exact `valueIndex = a.repr`, serial addition on witnesses
     via `serialCat`, and exact strict order preservation/reflection.
4. **Verified bridge from `EffectiveSelfIndexedEpsilon.Code` below `ε₀`:**
   - `compileCodeLtEps0` compiles every valid `Code` with `less c (.eps .zero) = true` into
     a valid order-2 code with `valueIndex = c.eval` and
     `less c₁ c₂ = true ↔ canonicalValue 2 (compileCodeLtEps0 c₁) < canonicalValue 2 (compileCodeLtEps0 c₂)`.
5. **`R1Calculator` `by decide` checks below `ε₀`.**
-/

namespace LogicUnity.CrossRepo.UnitNotationCompilerPowOmega

open Ordinal OriginalProblems.Patterns Proofs.N61
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall hardWall_zero shift_iff)
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnCanonicalOrderTypeLaws (valueIndex_add addRange)
open LogicUnity.CrossRepo.RnCodedMinima (codeValue_valueIs codeValue_eq_canonical)
open LogicUnity.CrossRepo.RnKappaIndex (canonical_hardWall IsLh laws)
open LogicUnity.CrossRepo.RnKappaRecursion
  (lhVal kappaVal kappaVal_spec kappaVal_limit kappaVal_zero lhVal_zero lhVal_one lhVal_add
   le_kappaVal kappaVal_le_lhVal pureR2_isLh_note valueIndex_lhVal lhVal_mem lhVal_strictMono)
open R1Calculator
open scoped Ordinal

private abbrev O := Ordinal.{0}

/-! ### 1. Exact `< ε₀` `κ`/`lh` calibration (`lhVal = principalSum`, `κ_(ω^e) = ω^e`) -/

private theorem repr_lt_canonicalAnswer_two {α : O} (hα : α < ε₀) :
    α < canonicalAnswer 2 :=
  RnKappaRecursion.lt_canonicalAnswer_of_le_eps0 hα.le

private theorem mul_nat_lt_eps0 {α : O} (hα : α < ε₀) (n : ℕ) : α * (n : O) < ε₀ := by
  have heps : ω ^ (ε₀ : O) = ε₀ := Ordinal.omega0_opow_epsilon 0
  rw [← heps] at hα ⊢
  exact Ordinal.mul_lt_omega0_opow (Ordinal.epsilon_pos 0) hα (Ordinal.natCast_lt_omega0 n)

private theorem opow_lt_eps0 {α : O} (hα : α < ε₀) : ω ^ α < ε₀ := by
  have heps : ω ^ (ε₀ : O) = ε₀ := Ordinal.omega0_opow_epsilon 0
  rw [← heps]
  exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 hα

private theorem onote_repr_pos {e : ONote} (he0 : e ≠ 0) : 0 < e.repr := by
  cases e with
  | zero => exact (he0 rfl).elim
  | oadd d n t => exact ONote.oadd_pos d n t

/-- `lhVal` commutes with right multiplication by finite naturals. -/
theorem lhVal_mul_nat {α : O} (hα : α < ε₀) :
    ∀ n : ℕ, lhVal (α * (n : O)) = lhVal α * (n : O)
  | 0 => by simp [lhVal_zero]
  | n + 1 => by
      rw [Nat.cast_succ, mul_add_one, mul_add_one,
        lhVal_add (repr_lt_canonicalAnswer_two (mul_nat_lt_eps0 hα n))
          (repr_lt_canonicalAnswer_two hα),
        lhVal_mul_nat hα n]

theorem pureR2_rows1_note_iff {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (a : NONote) (β : O) :
    rows 1 a.repr β ↔ a.repr ≤ β ∧ β ≤ (endpointNF a).repr := by
  have hlh := pureR2_isLh_note hR a
  have hL := laws hR
  constructor
  · intro h
    exact ⟨hL.le h, hlh.2 h⟩
  · rintro ⟨hab, hbe⟩
    exact hL.between hlh.1 hab hbe

/-- For every `α < ε₀`, `lhVal α` equals `(principalSum a).repr` for its normal notation `a`. -/
theorem lhVal_eq_principalSum_aux :
    ∀ α : O, α < ε₀ →
      ∀ (a : NONote), a.repr = α → lhVal α = (principalSum a.val).repr := by
  intro α
  refine Ordinal.lt_wf.induction
    (C := fun α => α < ε₀ → ∀ (a : NONote), a.repr = α → lhVal α = (principalSum a.val).repr)
    α ?_
  intro α ih hα a ha
  subst ha
  rcases a with ⟨a, hnf⟩
  cases a with
  | zero =>
      change lhVal (ONote.zero.repr) = (principalSum ONote.zero).repr
      simp [ONote.repr, principalSum, lhVal_zero]
  | oadd e n t =>
      have he_nf : ONote.NF e := hnf.fst
      have ht_nf : ONote.NF t := hnf.snd
      have hpow_lt : ω ^ e.repr < ε₀ := opow_lt_eps0 (RnLowChains.note_repr_lt_epsilon e)
      have hmul_lt : ω ^ e.repr * (n : ℕ) < ε₀ := mul_nat_lt_eps0 hpow_lt n
      have ht_lt : t.repr < ε₀ := RnLowChains.note_repr_lt_epsilon t
      have hpow_eq : lhVal (ω ^ e.repr) = ω ^ e.repr + (principalSum e).repr := by
        by_cases he0 : e = 0
        · subst he0
          simp [principalSum, lhVal_one]
        · have he_pos : 0 < e.repr := onote_repr_pos he0
          have hlim : Order.IsSuccLimit (ω ^ e.repr) :=
            Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 he_pos.ne'
          have hR := RnWilken313.presents_rows
          have hpow_ca : ω ^ e.repr < canonicalAnswer 2 := repr_lt_canonicalAnswer_two hpow_lt
          have hkappa : kappaVal RnWilken313.rows (ω ^ e.repr) = ω ^ e.repr := by
            haveI : Small.{0} (Set.Iio (ω ^ e.repr)) := small_Iio _
            rw [kappaVal_limit hR hlim hpow_ca]
            refine le_antisymm ?_ ?_
            · refine ciSup_le' fun ξ => ?_
              have hξ_lt_oadd : ξ.1 < (ONote.oadd e n t).repr :=
                ξ.2.trans_le (ONote.omega0_le_oadd e n t)
              have hmono_nf : ONote.NF (.oadd e 1 0) := he_nf.oadd 1 ONote.NFBelow.zero
              let mono : NONote := ⟨.oadd e 1 0, hmono_nf⟩
              have hξ_lt_mono : ξ.1 < mono.repr := by
                have hξ2 : ξ.1 < ω ^ e.repr := ξ.2
                change ξ.1 < (ONote.oadd e 1 0).repr
                simpa [ONote.repr] using hξ2
              obtain ⟨b, hb⟩ := exists_nonote_repr_of_lt mono hξ_lt_mono
              have hξ_eq : lhVal ξ.1 = (principalSum b.val).repr :=
                ih ξ.1 hξ_lt_oadd (ξ.2.trans hpow_lt) b hb
              have hkle : kappaVal RnWilken313.rows ξ.1 ≤ lhVal ξ.1 :=
                kappaVal_le_lhVal hR (repr_lt_canonicalAnswer_two (ξ.2.trans hpow_lt))
              have hb_lt : b.val.repr < ω ^ e.repr := by
                change b.repr < ω ^ e.repr
                rw [hb]; exact ξ.2
              have hps_lt : (principalSum b.val).repr < ω ^ e.repr :=
                principalSum_lt_principal_bound b.2 hb_lt
              exact (hkle.trans_eq hξ_eq).trans hps_lt.le
            · by_contra hlt
              have hξ : (⨆ x : Set.Iio (ω ^ e.repr), kappaVal RnWilken313.rows x.1) < ω ^ e.repr :=
                lt_of_not_ge hlt
              have hsucc : Order.succ (⨆ x : Set.Iio (ω ^ e.repr), kappaVal RnWilken313.rows x.1) <
                  ω ^ e.repr := hlim.succ_lt hξ
              have hca : Order.succ (⨆ x : Set.Iio (ω ^ e.repr), kappaVal RnWilken313.rows x.1) <
                  canonicalAnswer 2 := repr_lt_canonicalAnswer_two (hsucc.trans hpow_lt)
              have hle := le_ciSup
                (f := fun x : Set.Iio (ω ^ e.repr) => kappaVal RnWilken313.rows x.1)
                Ordinal.bddAbove_of_small ⟨_, hsucc⟩
              exact not_le_of_gt (Order.lt_succ _) ((le_kappaVal hR hca).trans hle)
          have hlh1 : IsLh (RnWilken313.rows 1) (ω ^ e.repr) (lhVal (ω ^ e.repr)) := by
            simpa [hkappa] using (kappaVal_spec hR hpow_ca).2.1
          have hmono_nf : ONote.NF (.oadd e 1 0) := he_nf.oadd 1 ONote.NFBelow.zero
          let mono : NONote := ⟨.oadd e 1 0, hmono_nf⟩
          have hmono_repr : mono.repr = ω ^ e.repr := by
            change (ONote.oadd e 1 0).repr = ω ^ e.repr
            simp [ONote.repr]
          have hlh2 : IsLh (RnWilken313.rows 1) (ω ^ e.repr) (endpointNF mono).repr := by
            simpa [hmono_repr] using pureR2_isLh_note hR mono
          have heq_end : lhVal (ω ^ e.repr) = (endpointNF mono).repr :=
            le_antisymm (hlh2.2 hlh1.1) (hlh1.2 hlh2.1)
          rw [heq_end]
          change (endpoint (.oadd e 1 0)).repr = ω ^ e.repr + (principalSum e).repr
          simpa [ONote.repr] using endpoint_principal_repr e he_nf
      have ht_eq : lhVal t.repr = (principalSum t).repr := by
        have ht_lt_oadd : t.repr < (ONote.oadd e n t).repr :=
          hnf.snd'.repr_lt.trans_le (ONote.omega0_le_oadd e n t)
        exact ih t.repr ht_lt_oadd ht_lt ⟨t, ht_nf⟩ rfl
      change lhVal (ω ^ e.repr * (n : ℕ) + t.repr) = (principalSum (.oadd e n t)).repr
      rw [lhVal_add (repr_lt_canonicalAnswer_two hmul_lt) (repr_lt_canonicalAnswer_two ht_lt),
        lhVal_mul_nat hpow_lt n, hpow_eq, ht_eq, principalSum_step_repr n hnf]

theorem lhVal_eq_principalSum (a : NONote) :
    lhVal a.repr = (principalSum a.val).repr :=
  lhVal_eq_principalSum_aux a.repr (RnLowChains.note_repr_lt_epsilon a.val) a rfl

theorem kappaVal_opow {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (e : NONote) (he : e.val ≠ 0) :
    kappaVal rows (ω ^ e.repr) = ω ^ e.repr := by
  have he_pos : 0 < e.repr := onote_repr_pos he
  have hlim : Order.IsSuccLimit (ω ^ e.repr) :=
    Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 he_pos.ne'
  have hpow_lt : ω ^ e.repr < ε₀ := opow_lt_eps0 (RnLowChains.note_repr_lt_epsilon e.val)
  have hpow_ca : ω ^ e.repr < canonicalAnswer 2 := repr_lt_canonicalAnswer_two hpow_lt
  haveI : Small.{0} (Set.Iio (ω ^ e.repr)) := small_Iio _
  rw [kappaVal_limit hR hlim hpow_ca]
  refine le_antisymm ?_ ?_
  · refine ciSup_le' fun ξ => ?_
    have hmono_nf : ONote.NF (.oadd e.val 1 0) := e.2.oadd 1 ONote.NFBelow.zero
    let mono : NONote := ⟨.oadd e.val 1 0, hmono_nf⟩
    have hξ_lt_mono : ξ.1 < mono.repr := by
      have hξ2 : ξ.1 < ω ^ e.val.repr := ξ.2
      change ξ.1 < (ONote.oadd e.val 1 0).repr
      simpa [ONote.repr] using hξ2
    obtain ⟨b, hb⟩ := exists_nonote_repr_of_lt mono hξ_lt_mono
    have hkle : kappaVal rows ξ.1 ≤ lhVal ξ.1 :=
      kappaVal_le_lhVal hR (repr_lt_canonicalAnswer_two (ξ.2.trans hpow_lt))
    have hξ_eq : lhVal ξ.1 = (principalSum b.val).repr := by
      rw [← hb]; exact lhVal_eq_principalSum b
    have hb_lt : b.val.repr < ω ^ e.repr := by
      change b.repr < ω ^ e.repr
      rw [hb]; exact ξ.2
    have hps_lt : (principalSum b.val).repr < ω ^ e.repr :=
      principalSum_lt_principal_bound b.2 hb_lt
    exact (hkle.trans_eq hξ_eq).trans hps_lt.le
  · by_contra hlt
    have hξ : (⨆ x : Set.Iio (ω ^ e.repr), kappaVal rows x.1) < ω ^ e.repr :=
      lt_of_not_ge hlt
    have hsucc : Order.succ (⨆ x : Set.Iio (ω ^ e.repr), kappaVal rows x.1) <
        ω ^ e.repr := hlim.succ_lt hξ
    have hca : Order.succ (⨆ x : Set.Iio (ω ^ e.repr), kappaVal rows x.1) <
        canonicalAnswer 2 := repr_lt_canonicalAnswer_two (hsucc.trans hpow_lt)
    have hle := le_ciSup
      (f := fun x : Set.Iio (ω ^ e.repr) => kappaVal rows x.1)
      Ordinal.bddAbove_of_small ⟨_, hsucc⟩
    exact not_le_of_gt (Order.lt_succ _) ((le_kappaVal hR hca).trans hle)

/-- In pure `R₂`, `rows 1` commutes with left-addition of any normal notation when the right
summand is nonzero. -/
theorem pureR2_rows1_add_right {rows : Rows} (hR : presents (· ≤ 2) false rows)
    (a b : NONote) (hb0 : b.val ≠ 0) (y : O) :
    rows 1 (a.repr + b.repr) (a.repr + y) ↔ rows 1 b.repr y := by
  haveI : ONote.NF a.val := a.2
  haveI : ONote.NF b.val := b.2
  let ab : NONote := ⟨a.val + b.val, ONote.add_nf a.val b.val⟩
  have hab_repr : ab.repr = a.repr + b.repr := ONote.repr_add a.val b.val
  have hend : (endpointNF ab).repr = a.repr + (endpointNF b).repr :=
    endpoint_add_right_repr a.2 b.2 hb0
  rw [← hab_repr, pureR2_rows1_note_iff hR ab, pureR2_rows1_note_iff hR b, hab_repr, hend]
  simp only [add_le_add_iff_left]

/-- Every proper pure-`R₁`/`R₂` row-1 source below `ε₀` is at least `ω`. -/
theorem omega0_le_of_rows1_lt {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {x y : O} (hxy : x < y) (hx : x < ε₀) (hr : rows 1 x y) : ω ≤ x := by
  by_contra hlt
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 (lt_of_not_ge hlt)
  have hlh : IsLh (rows 1) (n : O) (n : O) := by
    have hn_ca : (n : O) < canonicalAnswer 2 := repr_lt_canonicalAnswer_two hx
    simpa [RnKappaRecursion.kappaVal_nat hR n, RnKappaRecursion.lhVal_nat n] using
      (kappaVal_spec hR hn_ca).2.1
  exact not_le_of_gt hxy (hlh.2 hr)

/-! ### 2. Pure-`R₁` codes, `pointCode`, `tailCode`, `serialCat`, `serialRep`, `wrapCode` -/

/-- A valid order-2 code with no proper row-2 edges (diagonal row 2 only). -/
def PureR1Code (c : ℕ) : Prop :=
  pattern 2 c ∧ ∀ i j, i < size c → j < size c → (rel c 2 i j ↔ i = j)

/-- A single isolated point (`canonicalValue = 0 = lhVal 0`). -/
def pointCode : ℕ :=
  encodeMatrix 2 1 (fun _ i j => decide (i = j))

/-- `n` isolated points (`canonicalValue = n - 1` for `n ≥ 1`). -/
def tailCode (n : ℕ) : ℕ :=
  encodeMatrix 2 n (fun _ i j => decide (i = j))

/-- Computable serial concatenation of two order-2 pattern codes with no cross-block
positive edges. -/
def serialCat (c₁ c₂ : ℕ) : ℕ :=
  let s₁ := size c₁
  let s₂ := size c₂
  encodeMatrix 2 (s₁ + s₂) (fun r i j =>
    (decide (i < s₁) && decide (j < s₁) && rawRowBit c₁ r i j) ||
    (decide (s₁ ≤ i) && decide (s₁ ≤ j) && rawRowBit c₂ r (i - s₁) (j - s₁)))

/-- Computable `n`-fold serial repetition of a code (for `n ≥ 1`). -/
def serialRep (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => c
  | n + 2 => serialCat (serialRep c (n + 1)) c

/-- Computable `wrapCode`: prepends a new root vertex `0` reaching every vertex in `c`
on row 1, keeping `c`'s internal row-1 edges shifted by `+1` and diagonal-only row 2.
Semantically implements `α ↦ ω ^ (1 + α)` on valid pure-`R₁` codes below `ε₀`. -/
def wrapCode (c : ℕ) : ℕ :=
  let s := size c
  encodeMatrix 2 (s + 1) (fun r i j =>
    if r = 1 then
      decide (i = 0) ||
      (decide (0 < i) && decide (0 < j) && rawRowBit c 1 (i - 1) (j - 1))
    else
      decide (i = j))

theorem pointCode_size : size pointCode = 1 := size_encodeMatrix _ _ _
theorem tailCode_size (n : ℕ) : size (tailCode n) = n := size_encodeMatrix _ _ _
theorem serialCat_size (c₁ c₂ : ℕ) : size (serialCat c₁ c₂) = size c₁ + size c₂ :=
  size_encodeMatrix _ _ _
theorem wrapCode_size (c : ℕ) : size (wrapCode c) = size c + 1 :=
  size_encodeMatrix _ _ _

theorem tailCode_rel {n r i j : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hi : i < n) (hj : j < n) :
    rel (tailCode n) r i j ↔ i = j := by
  rw [tailCode, rel_encodeMatrix _ _ _ hr1 hr2 hi hj]; simp

theorem pointCode_rel {r i j : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hi : i < 1) (hj : j < 1) :
    rel pointCode r i j ↔ i = j := by
  rw [pointCode, rel_encodeMatrix _ _ _ hr1 hr2 hi hj]; simp

theorem serialCat_rel {c₁ c₂ r i j : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2)
    (hi : i < size c₁ + size c₂) (hj : j < size c₁ + size c₂) :
    rel (serialCat c₁ c₂) r i j ↔
      (i < size c₁ ∧ j < size c₁ ∧ rel c₁ r i j) ∨
      (size c₁ ≤ i ∧ size c₁ ≤ j ∧ rel c₂ r (i - size c₁) (j - size c₁)) := by
  rw [serialCat, rel_encodeMatrix _ _ _ hr1 hr2 hi hj]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [rawRowBit_spec c₁ r i j (by omega), rawRowBit_spec c₂ r (i - size c₁) (j - size c₁) (by omega)]
  tauto

theorem wrapCode_rel1 {c i j : ℕ} (hi : i < size c + 1) (hj : j < size c + 1) :
    rel (wrapCode c) 1 i j ↔
      i = 0 ∨ (0 < i ∧ 0 < j ∧ rel c 1 (i - 1) (j - 1)) := by
  rw [wrapCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp only [ite_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [rawRowBit_spec c 1 (i - 1) (j - 1) (by decide)]
  tauto

theorem wrapCode_rel2 {c i j : ℕ} (hi : i < size c + 1) (hj : j < size c + 1) :
    rel (wrapCode c) 2 i j ↔ i = j := by
  rw [wrapCode, rel_encodeMatrix _ _ _ (by decide) (by decide) hi hj]
  simp

theorem tailCode_pureR1 {n : ℕ} (hn : 0 < n) : PureR1Code (tailCode n) := by
  refine ⟨⟨by rw [tailCode_size]; exact hn, ?_⟩, ?_⟩
  · intro r hr x hx y hy z hz
    rw [tailCode_size] at hx hy hz
    have hr' : r = 0 ∨ r = 1 := by omega
    have h0 : ∀ a b, rel (tailCode n) 0 a b ↔ a ≤ b := fun _ _ => by simp [rel]
    have h1 : ∀ {a b}, a < n → b < n → (rel (tailCode n) 1 a b ↔ a = b) :=
      fun ha hb => tailCode_rel (by decide) (by decide) ha hb
    have h2 : ∀ {a b}, a < n → b < n → (rel (tailCode n) 2 a b ↔ a = b) :=
      fun ha hb => tailCode_rel (by decide) (by decide) ha hb
    rcases hr' with rfl | rfl
    · refine ⟨(h1 hx hx).2 rfl, ?_, ?_, ?_⟩
      · intro h; rw [h0]; rw [h1 hx hy] at h; omega
      · intro h12 h23; rw [h1 hx hz]; rw [h1 hx hy] at h12; rw [h1 hy hz] at h23; omega
      · intro h12 h23 h13; rw [h1 hx hy]; rw [h0] at h12 h23; rw [h1 hx hz] at h13; omega
    · refine ⟨(h2 hx hx).2 rfl, ?_, ?_, ?_⟩
      · intro h; rw [h1 hx hy]; rw [h2 hx hy] at h; exact h
      · intro h12 h23; rw [h2 hx hz]; rw [h2 hx hy] at h12; rw [h2 hy hz] at h23; omega
      · intro h12 h23 h13; rw [h2 hx hy]; rw [h1 hx hy] at h12; rw [h1 hy hz] at h23
        rw [h2 hx hz] at h13; omega
  · intro i j hi hj
    rw [tailCode_size] at hi hj
    exact tailCode_rel (by decide) (by decide) hi hj

theorem pointCode_pureR1 : PureR1Code pointCode := by
  simpa [pointCode, tailCode] using tailCode_pureR1 (n := 1) (by decide)

theorem serialCat_pattern {c₁ c₂ : ℕ} (h₁ : pattern 2 c₁) (h₂ : pattern 2 c₂) :
    pattern 2 (serialCat c₁ c₂) := by
  have hs₁ : 0 < size c₁ := h₁.1
  have hs₂ : 0 < size c₂ := h₂.1
  refine ⟨by rw [serialCat_size]; omega, ?_⟩
  intro r hr x hx y hy z hz
  rw [serialCat_size] at hx hy hz
  have hr' : r = 0 ∨ r = 1 := by omega
  rcases hr' with rfl | rfl
  · simp only [zero_add]
    have r1 := fun {a b} (ha : a < size c₁ + size c₂) (hb : b < size c₁ + size c₂) =>
      serialCat_rel (c₁ := c₁) (c₂ := c₂) (r := 1) (by decide) (by decide) ha hb
    have h0 : ∀ a b, rel (serialCat c₁ c₂) 0 a b ↔ a ≤ b := fun _ _ => by simp [rel]
    have ax1 := h₁.2 0 (by decide)
    have ax2 := h₂.2 0 (by decide)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [r1 hx hx]
      by_cases hx1 : x < size c₁
      · exact Or.inl ⟨hx1, hx1, (ax1 x hx1 x hx1 x hx1).1⟩
      · exact Or.inr ⟨by omega, by omega,
          (ax2 (x - size c₁) (by omega) (x - size c₁) (by omega) (x - size c₁) (by omega)).1⟩
    · intro hxy; rw [r1 hx hy] at hxy; rw [h0]
      rcases hxy with ⟨hx1, hy1, h⟩ | ⟨hx1, hy1, h⟩
      · simpa [rel] using (ax1 x hx1 y hy1 x hx1).2.1 h
      · have := (ax2 (x - size c₁) (by omega) (y - size c₁) (by omega)
          (x - size c₁) (by omega)).2.1 h
        simp [rel] at this; omega
    · intro hxy hyz; rw [r1 hx hy] at hxy; rw [r1 hy hz] at hyz; rw [r1 hx hz]
      rcases hxy with ⟨hx1, hy1, h1'⟩ | ⟨hx1, hy1, h1'⟩ <;>
        rcases hyz with ⟨hy1', hz1, h2'⟩ | ⟨hy1', hz1, h2'⟩
      · exact Or.inl ⟨hx1, hz1, (ax1 x hx1 y hy1 z hz1).2.2.1 h1' h2'⟩
      · omega
      · omega
      · exact Or.inr ⟨hx1, hz1,
          (ax2 (x - size c₁) (by omega) (y - size c₁) (by omega) (z - size c₁) (by omega)).2.2.1 h1' h2'⟩
    · intro hxy hyz hxz; rw [r1 hx hz] at hxz; rw [h0] at hxy hyz; rw [r1 hx hy]
      rcases hxz with ⟨hx1, hz1, h⟩ | ⟨hx1, hz1, h⟩
      · exact Or.inl ⟨hx1, by omega,
          (ax1 x hx1 y (by omega) z hz1).2.2.2 (by simpa [rel] using hxy) (by simpa [rel] using hyz) h⟩
      · exact Or.inr ⟨hx1, by omega,
          (ax2 (x - size c₁) (by omega) (y - size c₁) (by omega) (z - size c₁) (by omega)).2.2.2
            (by simp [rel]; omega) (by simp [rel]; omega) h⟩
  · simp only [show 1 + 1 = 2 from rfl]
    have r1 := fun {a b} (ha : a < size c₁ + size c₂) (hb : b < size c₁ + size c₂) =>
      serialCat_rel (c₁ := c₁) (c₂ := c₂) (r := 1) (by decide) (by decide) ha hb
    have r2 := fun {a b} (ha : a < size c₁ + size c₂) (hb : b < size c₁ + size c₂) =>
      serialCat_rel (c₁ := c₁) (c₂ := c₂) (r := 2) (by decide) (by decide) ha hb
    have ax1 := h₁.2 1 (by decide)
    have ax2 := h₂.2 1 (by decide)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [r2 hx hx]
      by_cases hx1 : x < size c₁
      · exact Or.inl ⟨hx1, hx1, (ax1 x hx1 x hx1 x hx1).1⟩
      · exact Or.inr ⟨by omega, by omega,
          (ax2 (x - size c₁) (by omega) (x - size c₁) (by omega) (x - size c₁) (by omega)).1⟩
    · intro hxy; rw [r2 hx hy] at hxy; rw [r1 hx hy]
      rcases hxy with ⟨hx1, hy1, h⟩ | ⟨hx1, hy1, h⟩
      · exact Or.inl ⟨hx1, hy1, (ax1 x hx1 y hy1 x hx1).2.1 h⟩
      · exact Or.inr ⟨hx1, hy1,
          (ax2 (x - size c₁) (by omega) (y - size c₁) (by omega) (x - size c₁) (by omega)).2.1 h⟩
    · intro hxy hyz; rw [r2 hx hy] at hxy; rw [r2 hy hz] at hyz; rw [r2 hx hz]
      rcases hxy with ⟨hx1, hy1, h1'⟩ | ⟨hx1, hy1, h1'⟩ <;>
        rcases hyz with ⟨hy1', hz1, h2'⟩ | ⟨hy1', hz1, h2'⟩
      · exact Or.inl ⟨hx1, hz1, (ax1 x hx1 y hy1 z hz1).2.2.1 h1' h2'⟩
      · omega
      · omega
      · exact Or.inr ⟨hx1, hz1,
          (ax2 (x - size c₁) (by omega) (y - size c₁) (by omega) (z - size c₁) (by omega)).2.2.1 h1' h2'⟩
    · intro hxy hyz hxz; rw [r2 hx hz] at hxz; rw [r1 hx hy] at hxy; rw [r1 hy hz] at hyz; rw [r2 hx hy]
      rcases hxz with ⟨hx1, hz1, h⟩ | ⟨hx1, hz1, h⟩ <;>
        rcases hxy with ⟨hx1', hy1, h1'⟩ | ⟨hx1', hy1, h1'⟩ <;>
        rcases hyz with ⟨hy1', hz1', h2'⟩ | ⟨hy1', hz1', h2'⟩
      · exact Or.inl ⟨hx1, hy1, (ax1 x hx1 y hy1 z hz1).2.2.2 h1' h2' h⟩
      all_goals try omega
      · exact Or.inr ⟨hx1, hy1,
          (ax2 (x - size c₁) (by omega) (y - size c₁) (by omega) (z - size c₁) (by omega)).2.2.2 h1' h2' h⟩

theorem serialCat_pureR1 {c₁ c₂ : ℕ} (h₁ : PureR1Code c₁) (h₂ : PureR1Code c₂) :
    PureR1Code (serialCat c₁ c₂) := by
  refine ⟨serialCat_pattern h₁.1 h₂.1, ?_⟩
  intro i j hi hj
  rw [serialCat_size] at hi hj
  rw [serialCat_rel (by decide) (by decide) hi hj]
  constructor
  · rintro (⟨hi1, hj1, h⟩ | ⟨hi2, hj2, h⟩)
    · exact (h₁.2 i j hi1 hj1).1 h
    · have := (h₂.2 (i - size c₁) (j - size c₁) (by omega) (by omega)).1 h
      omega
  · rintro rfl
    by_cases hi1 : i < size c₁
    · exact Or.inl ⟨hi1, hi1, (h₁.2 i i hi1 hi1).2 rfl⟩
    · exact Or.inr ⟨by omega, by omega,
        (h₂.2 (i - size c₁) (i - size c₁) (by omega) (by omega)).2 rfl⟩

theorem serialRep_pureR1 {c : ℕ} (hc : PureR1Code c) :
    ∀ {n : ℕ}, 0 < n → PureR1Code (serialRep c n)
  | 0, hn => (Nat.lt_irrefl 0 hn).elim
  | 1, _ => hc
  | n + 2, _ => serialCat_pureR1 (serialRep_pureR1 hc (Nat.succ_pos n)) hc

theorem wrapCode_pureR1 {c : ℕ} (hc : PureR1Code c) : PureR1Code (wrapCode c) := by
  refine ⟨⟨by rw [wrapCode_size]; omega, ?_⟩, ?_⟩
  · intro r hr x hx y hy z hz
    rw [wrapCode_size] at hx hy hz
    have hr' : r = 0 ∨ r = 1 := by omega
    have h0 : ∀ a b, rel (wrapCode c) 0 a b ↔ a ≤ b := fun _ _ => by simp [rel]
    rcases hr' with rfl | rfl
    · simp only [zero_add, wrapCode_rel1 hx hx, wrapCode_rel1 hx hy,
        wrapCode_rel1 hy hz, wrapCode_rel1 hx hz, h0]
      refine ⟨?_, ?_, ?_, ?_⟩
      · by_cases hx0 : x = 0
        · exact Or.inl hx0
        · exact Or.inr ⟨by omega, by omega,
            (hc.1.2 0 (by decide) (x - 1) (by omega) (x - 1) (by omega) (x - 1) (by omega)).1⟩
      · rintro (rfl | ⟨hx0, hy0, hxy⟩)
        · exact Nat.zero_le y
        · have hle : x - 1 ≤ y - 1 := by
            simpa [rel] using
              (hc.1.2 0 (by decide) (x - 1) (by omega) (y - 1) (by omega) (y - 1) (by omega)).2.1 hxy
          omega
      · rintro (rfl | ⟨hx0, hy0, hxy⟩) hyz
        · exact Or.inl rfl
        · rcases hyz with rfl | ⟨_, hz0, hyz⟩
          · omega
          · exact Or.inr ⟨hx0, hz0,
              (hc.1.2 0 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.1 hxy hyz⟩
      · intro hxy hyz hxz
        rcases hxz with rfl | ⟨hx0, hz0, hxz⟩
        · exact Or.inl rfl
        · have hy0 : 0 < y := by omega
          exact Or.inr ⟨hx0, hy0,
            (hc.1.2 0 (by decide) (x - 1) (by omega) (y - 1) (by omega) (z - 1) (by omega)).2.2.2
              (by show x - 1 ≤ y - 1; omega) (by show y - 1 ≤ z - 1; omega) hxz⟩
    · simp only [show 1 + 1 = 2 from rfl, wrapCode_rel2 hx hx, wrapCode_rel2 hx hy,
        wrapCode_rel2 hy hz, wrapCode_rel2 hx hz, wrapCode_rel1 hx hy, wrapCode_rel1 hy hz]
      refine ⟨trivial, ?_, ?_, ?_⟩
      · rintro rfl
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · exact Or.inr ⟨by omega, by omega,
            (hc.1.2 0 (by decide) (x - 1) (by omega) (x - 1) (by omega) (x - 1) (by omega)).1⟩
      · rintro rfl rfl; rfl
      · rintro hxy hyz rfl
        rcases hxy with rfl | ⟨hx0, hy0, hxy⟩
        · rcases hyz with rfl | ⟨hy0, _, _⟩
          · rfl
          · omega
        · rcases hyz with rfl | ⟨_, _, hyz⟩
          · omega
          · have h1 : x - 1 ≤ y - 1 := by
              simpa [rel] using
                (hc.1.2 0 (by decide) (x - 1) (by omega) (y - 1) (by omega) (y - 1) (by omega)).2.1 hxy
            have h2 : y - 1 ≤ x - 1 := by
              simpa [rel] using
                (hc.1.2 0 (by decide) (y - 1) (by omega) (x - 1) (by omega) (x - 1) (by omega)).2.1 hyz
            omega
  · intro i j hi hj
    rw [wrapCode_size] at hi hj
    exact wrapCode_rel2 hi hj

/-! ### 3. Exact `canonicalValue 2` for `tailCode`, `serialCat`, `serialRep`, and `wrapCode` -/

private theorem isGreatest_range_last {m : ℕ} (hm : 0 < m) {f : Fin m → O} (hf : StrictMono f) :
    IsGreatest (Set.range f) (f ⟨m - 1, by omega⟩) :=
  ⟨⟨⟨m - 1, by omega⟩, rfl⟩, by
    rintro _ ⟨i, rfl⟩
    exact hf.monotone (show i ≤ ⟨m - 1, by omega⟩ from Nat.le_sub_one_of_lt i.isLt)⟩

private theorem valueIs_le_last {rows : Rows} {c : ℕ} {v : O} (hc : 0 < size c)
    (hv : valueIs rows 2 c v) {f : Fin (size c) → O} (hf : covers rows 2 c f) :
    v ≤ f ⟨size c - 1, by omega⟩ :=
  hv.2 ⟨f, hf, isGreatest_range_last hc hf.1⟩

private theorem exists_cover_last_eq {rows : Rows} {c : ℕ} {v : O} (hc : 0 < size c)
    (hv : valueIs rows 2 c v) :
    ∃ f : Fin (size c) → O, covers rows 2 c f ∧ f ⟨size c - 1, by omega⟩ = v := by
  rcases hv.1 with ⟨f, hf, htop⟩
  exact ⟨f, hf, (isGreatest_range_last hc hf.1).unique htop⟩

theorem tailCode_canonicalValue {n : ℕ} (hn : 0 < n) :
    canonicalValue 2 (tailCode n) = ((n - 1 : ℕ) : O) := by
  have hR := RnWilken313.presents_rows
  have hpat := (tailCode_pureR1 hn).1
  have hval : valueIs RnWilken313.rows 2 (tailCode n) (canonicalValue 2 (tailCode n)) := by
    rw [← codeValue_eq_canonical hR hpat]
    exact codeValue_valueIs hR hpat
  have hsz : size (tailCode n) = n := tailCode_size n
  refine le_antisymm ?_ ?_
  · let f : Fin (size (tailCode n)) → O := fun i => (i.1 : O)
    have hf : covers RnWilken313.rows 2 (tailCode n) f := by
      refine ⟨fun i j hij => Nat.cast_lt.2 hij, ?_⟩
      intro k hk i j hrel
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · exact (hR.1 _ _).2 (Nat.cast_le.2 (show i.1 ≤ j.1 from hrel))
      · have hij : i.1 = j.1 :=
          (tailCode_rel hkp hk (by have := i.isLt; omega) (by have := j.isLt; omega)).1 hrel
        have : f i = f j := by simp [f, hij]
        rw [this]
        exact RnSerialCalibration.rows_refl hR hkp hk _
    have hle := valueIs_le_last hpat.1 hval hf
    simpa [f, hsz] using hle
  · rcases exists_cover_last_eq hpat.1 hval with ⟨f, hf, htop⟩
    have hmono : ∀ (k : ℕ) (hk : k < size (tailCode n)), (k : O) ≤ f ⟨k, hk⟩ := by
      intro k
      induction k with
      | zero => intro _; exact bot_le
      | succ m ih =>
        intro hm
        have hlt : f ⟨m, by omega⟩ < f ⟨m + 1, hm⟩ :=
          hf.1 (show (⟨m, by omega⟩ : Fin _) < ⟨m + 1, hm⟩ from Nat.lt_succ_self m)
        have h1 : (m : O) + 1 ≤ f ⟨m + 1, hm⟩ :=
          Order.add_one_le_of_lt ((ih (by omega)).trans_lt hlt)
        simpa [Nat.cast_succ] using h1
    have hlast := hmono (size (tailCode n) - 1) (by omega)
    rw [htop, hsz] at hlast
    exact hlast

theorem pointCode_canonicalValue : canonicalValue 2 pointCode = 0 := by
  simpa [pointCode, tailCode] using tailCode_canonicalValue (n := 1) (by decide)

/-- Syntactic condition: vertex `0` has a proper row-1 edge, forcing every cover to start `> 0`. -/
def HasZeroEdge (c : ℕ) : Prop :=
  ∃ j, 0 < j ∧ j < size c ∧ rel c 1 0 j

theorem wrapCode_hasZeroEdge {c : ℕ} (hc : 0 < size c) : HasZeroEdge (wrapCode c) :=
  ⟨1, Nat.one_pos, by rw [wrapCode_size]; omega,
    (wrapCode_rel1 (by omega) (by omega)).2 (Or.inl rfl)⟩

theorem serialCat_hasZeroEdge {c₁ c₂ : ℕ} (h₁ : HasZeroEdge c₁) :
    HasZeroEdge (serialCat c₁ c₂) := by
  rcases h₁ with ⟨j, hjpos, hjsz, hrel⟩
  exact ⟨j, hjpos, by rw [serialCat_size]; omega,
    (serialCat_rel (by decide) (by decide) (by omega) (by omega)).2
      (Or.inl ⟨by omega, hjsz, hrel⟩)⟩

theorem serialRep_hasZeroEdge {c : ℕ} (hc : HasZeroEdge c) :
    ∀ {n : ℕ}, 0 < n → HasZeroEdge (serialRep c n)
  | 0, hn => (Nat.lt_irrefl 0 hn).elim
  | 1, _ => hc
  | n + 2, _ => serialCat_hasZeroEdge (serialRep_hasZeroEdge hc (Nat.succ_pos n))

private theorem cover_zero_pos_of_hasZeroEdge {rows : Rows} (hR : presents (· ≤ 2) false rows)
    {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c) {f : Fin (size c) → O}
    (hf : covers rows 2 c f) : 0 < f ⟨0, hc.1⟩ := by
  rcases hz with ⟨j, hjpos, hjsz, hrel⟩
  by_contra h0
  have hf0 : f ⟨0, hc.1⟩ = 0 := le_antisymm (not_lt.1 h0) bot_le
  have hlt : 0 < f ⟨j, hjsz⟩ :=
    hf0 ▸ hf.1 (show (⟨0, hc.1⟩ : Fin (size c)) < ⟨j, hjsz⟩ from hjpos)
  have hr1 : rows 1 0 (f ⟨j, hjsz⟩) := hf0 ▸ hf.2 1 (by decide) ⟨0, hc.1⟩ ⟨j, hjsz⟩ hrel
  exact hardWall_zero hR 0 le_rfl (f ⟨j, hjsz⟩) hlt hr1

/-- Exact additivity of `canonicalValue 2` under `serialCat` when `c₂` has a zero row-1 edge. -/
theorem serialCat_canonicalValue_add {c₁ c₂ : ℕ} (h₁ : pattern 2 c₁) (h₂ : pattern 2 c₂)
    (hz₂ : HasZeroEdge c₂) :
    canonicalValue 2 (serialCat c₁ c₂) =
      canonicalValue 2 c₁ + canonicalValue 2 c₂ := by
  have hR := RnWilken313.presents_rows
  set rows := RnWilken313.rows
  have hpat := serialCat_pattern h₁ h₂
  have hv₁ : valueIs rows 2 c₁ (canonicalValue 2 c₁) := by
    rw [← codeValue_eq_canonical hR h₁]; exact codeValue_valueIs hR h₁
  have hv₂ : valueIs rows 2 c₂ (canonicalValue 2 c₂) := by
    rw [← codeValue_eq_canonical hR h₂]; exact codeValue_valueIs hR h₂
  have hvc : valueIs rows 2 (serialCat c₁ c₂) (canonicalValue 2 (serialCat c₁ c₂)) := by
    rw [← codeValue_eq_canonical hR hpat]; exact codeValue_valueIs hR hpat
  have hW₁ : HardWall rows (canonicalValue 2 c₁) :=
    canonical_hardWall hR ⟨canonicalValue 2 c₁, ⟨c₁, h₁, rfl⟩⟩
  set v₁ := canonicalValue 2 c₁
  set v₂ := canonicalValue 2 c₂
  set s₁ := size c₁
  set s₂ := size c₂
  have hs₁ : 0 < s₁ := h₁.1
  have hs₂ : 0 < s₂ := h₂.1
  have hsz : size (serialCat c₁ c₂) = s₁ + s₂ := serialCat_size c₁ c₂
  refine le_antisymm ?_ ?_
  · rcases exists_cover_last_eq hs₁ hv₁ with ⟨f₁, hf₁, htop₁⟩
    rcases exists_cover_last_eq hs₂ hv₂ with ⟨f₂, hf₂, htop₂⟩
    have hf₂0 : 0 < f₂ ⟨0, hs₂⟩ := cover_zero_pos_of_hasZeroEdge hR h₂ hz₂ hf₂
    let f : Fin (size (serialCat c₁ c₂)) → O := fun i =>
      if hi : i.1 < s₁ then f₁ ⟨i.1, hi⟩ else v₁ + f₂ ⟨i.1 - s₁, by have := i.isLt; omega⟩
    have hf_strict : StrictMono f := by
      intro i j hij
      dsimp only [f]
      by_cases hi1 : i.1 < s₁ <;> by_cases hj1 : j.1 < s₁
      · rw [dif_pos hi1, dif_pos hj1]
        exact hf₁.1 (show (⟨i.1, hi1⟩ : Fin s₁) < ⟨j.1, hj1⟩ from hij)
      · rw [dif_pos hi1, dif_neg hj1]
        have hle : f₁ ⟨i.1, hi1⟩ ≤ f₁ ⟨s₁ - 1, by omega⟩ :=
          hf₁.1.monotone (show (⟨i.1, hi1⟩ : Fin s₁) ≤ ⟨s₁ - 1, by omega⟩ from Nat.le_sub_one_of_lt hi1)
        have hpos : 0 < f₂ ⟨j.1 - s₁, by have := j.isLt; omega⟩ :=
          hf₂0.trans_le (hf₂.1.monotone (Nat.zero_le _))
        have hlt : v₁ < v₁ + f₂ ⟨j.1 - s₁, by have := j.isLt; omega⟩ := by
          have := (add_lt_add_iff_left v₁).2 hpos
          rwa [add_zero] at this
        exact (hle.trans_eq htop₁).trans_lt hlt
      · have : i.1 < j.1 := hij; omega
      · rw [dif_neg hi1, dif_neg hj1]
        exact (add_lt_add_iff_left v₁).2
          (hf₂.1 (show i.1 - s₁ < j.1 - s₁ from by have : i.1 < j.1 := hij; omega))
    have hf : covers rows 2 (serialCat c₁ c₂) f := by
      refine ⟨hf_strict, ?_⟩
      intro k hk i j hrel
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · exact (hR.1 _ _).2 (hf_strict.monotone (show i.1 ≤ j.1 from hrel))
      · rw [serialCat_rel hkp hk (by have := i.isLt; omega) (by have := j.isLt; omega)] at hrel
        dsimp only [f]
        rcases hrel with ⟨hi1, hj1, h1⟩ | ⟨hi2, hj2, h2⟩
        · rw [dif_pos hi1, dif_pos hj1]
          exact hf₁.2 k hk ⟨i.1, hi1⟩ ⟨j.1, hj1⟩ h1
        · have hi1 : ¬ i.1 < s₁ := by omega
          have hj1 : ¬ j.1 < s₁ := by omega
          rw [dif_neg hi1, dif_neg hj1]
          let i2 : Fin s₂ := ⟨i.1 - s₁, by have := i.isLt; omega⟩
          let j2 : Fin s₂ := ⟨j.1 - s₁, by have := j.isLt; omega⟩
          have hrow2 := hf₂.2 k hk i2 j2 h2
          have hle_ij : f₂ i2 ≤ f₂ j2 := ((hR.2 k hkp hk _ _).1 hrow2).1
          have hsh := shift_iff hR hW₁ (f₂ j2) (f₂ i2) hle_ij
          rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
          · exact hsh.1.2 hrow2
          · exact hsh.2.2 hrow2
    have hle := valueIs_le_last hpat.1 hvc hf
    have hnot : ¬ size (serialCat c₁ c₂) - 1 < s₁ := by omega
    have hsub : (⟨size (serialCat c₁ c₂) - 1 - s₁, by omega⟩ : Fin s₂) = ⟨s₂ - 1, by omega⟩ :=
      Fin.ext (by change size (serialCat c₁ c₂) - 1 - s₁ = s₂ - 1; omega)
    dsimp only [f] at hle
    rw [dif_neg hnot, hsub, htop₂] at hle
    exact hle
  · rcases exists_cover_last_eq hpat.1 hvc with ⟨f, hf, htop⟩
    let emb₁ : Fin s₁ → Fin (size (serialCat c₁ c₂)) := fun i => ⟨i.1, by omega⟩
    let emb₂ : Fin s₂ → Fin (size (serialCat c₁ c₂)) := fun j => ⟨s₁ + j.1, by omega⟩
    have hf₁ : covers rows 2 c₁ (fun i => f (emb₁ i)) := by
      refine ⟨fun i j hij => hf.1 (show emb₁ i < emb₁ j from hij), ?_⟩
      intro k hk i j hrel
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · exact (hR.1 _ _).2 (hf.1.monotone (show emb₁ i ≤ emb₁ j from show i.1 ≤ j.1 from hrel))
      · have hrel_cat : rel (serialCat c₁ c₂) k (emb₁ i).1 (emb₁ j).1 := by
          change rel (serialCat c₁ c₂) k i.1 j.1
          rw [serialCat_rel hkp hk (Nat.lt_add_right (size c₂) i.isLt)
            (Nat.lt_add_right (size c₂) j.isLt)]
          exact Or.inl ⟨i.isLt, j.isLt, hrel⟩
        exact hf.2 k hk (emb₁ i) (emb₁ j) hrel_cat
    have hv₁_le := valueIs_le_last hs₁ hv₁ hf₁
    have hlt_s1 : v₁ < f (emb₂ ⟨0, hs₂⟩) :=
      hv₁_le.trans_lt (hf.1 (show emb₁ ⟨size c₁ - 1, by omega⟩ < emb₂ ⟨0, hs₂⟩ from by
        change s₁ - 1 < s₁ + 0; omega))
    have hge_s1 : ∀ j : Fin s₂, v₁ ≤ f (emb₂ j) := fun j =>
      hlt_s1.le.trans
        (hf.1.monotone (show emb₂ ⟨0, hs₂⟩ ≤ emb₂ j from by change s₁ + 0 ≤ s₁ + j.1; omega))
    let g : Fin s₂ → O := fun j => f (emb₂ j) - v₁
    have hg_add : ∀ j : Fin s₂, v₁ + g j = f (emb₂ j) := fun j =>
      Ordinal.add_sub_cancel_of_le (hge_s1 j)
    have hg_strict : StrictMono g := fun i j hij => by
      have hlt : f (emb₂ i) < f (emb₂ j) := hf.1 (show emb₂ i < emb₂ j from by
        change s₁ + i.1 < s₁ + j.1; exact Nat.add_lt_add_left hij s₁)
      rw [← hg_add i, ← hg_add j] at hlt
      exact (add_lt_add_iff_left v₁).1 hlt
    have hf₂ : covers rows 2 c₂ g := by
      refine ⟨hg_strict, ?_⟩
      intro k hk i j hrel
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · exact (hR.1 _ _).2 (hg_strict.monotone (show i.1 ≤ j.1 from hrel))
      · have hrel_cat : rel (serialCat c₁ c₂) k (emb₂ i).1 (emb₂ j).1 := by
          rw [serialCat_rel hkp hk (by have := i.isLt; omega) (by have := j.isLt; omega)]
          exact Or.inr ⟨by change s₁ ≤ s₁ + i.1; omega, by change s₁ ≤ s₁ + j.1; omega, by
            change rel c₂ k (s₁ + i.1 - s₁) (s₁ + j.1 - s₁)
            rwa [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]⟩
        have hrow := hf.2 k hk (emb₂ i) (emb₂ j) hrel_cat
        rw [← hg_add i, ← hg_add j] at hrow
        have hle_ij : g i ≤ g j := (add_le_add_iff_left v₁).1 (((hR.2 k hkp hk _ _).1 hrow).1)
        have hsh := shift_iff hR hW₁ (g j) (g i) hle_ij
        rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
        · exact hsh.1.1 hrow
        · exact hsh.2.1 hrow
    have hv₂_le : v₂ ≤ g ⟨s₂ - 1, by omega⟩ := valueIs_le_last hs₂ hv₂ hf₂
    have hlast_eq : emb₂ ⟨s₂ - 1, by omega⟩ = ⟨size (serialCat c₁ c₂) - 1, by omega⟩ :=
      Fin.ext (by change s₁ + (s₂ - 1) = size (serialCat c₁ c₂) - 1; omega)
    calc v₁ + v₂ ≤ v₁ + g ⟨s₂ - 1, by omega⟩ := (add_le_add_iff_left v₁).2 hv₂_le
      _ = f (emb₂ ⟨s₂ - 1, by omega⟩) := hg_add ⟨s₂ - 1, by omega⟩
      _ = f ⟨size (serialCat c₁ c₂) - 1, by omega⟩ := by rw [hlast_eq]
      _ = canonicalValue 2 (serialCat c₁ c₂) := htop

/-- Exact finite-tail addition: appending `n ≥ 1` free points adds `n` to `canonicalValue 2`. -/
theorem serialCat_tailCode_canonicalValue {c₁ : ℕ} (h₁ : pattern 2 c₁) {n : ℕ} (hn : 0 < n) :
    canonicalValue 2 (serialCat c₁ (tailCode n)) = canonicalValue 2 c₁ + (n : O) := by
  have hR := RnWilken313.presents_rows
  set rows := RnWilken313.rows
  have h₂ := (tailCode_pureR1 hn).1
  have hpat := serialCat_pattern h₁ h₂
  have hv₁ : valueIs rows 2 c₁ (canonicalValue 2 c₁) := by
    rw [← codeValue_eq_canonical hR h₁]; exact codeValue_valueIs hR h₁
  have hvc : valueIs rows 2 (serialCat c₁ (tailCode n)) (canonicalValue 2 (serialCat c₁ (tailCode n))) := by
    rw [← codeValue_eq_canonical hR hpat]; exact codeValue_valueIs hR hpat
  set v₁ := canonicalValue 2 c₁
  set s₁ := size c₁
  have hs₁ : 0 < s₁ := h₁.1
  have hsz : size (serialCat c₁ (tailCode n)) = s₁ + n := by
    rw [serialCat_size, tailCode_size]
  refine le_antisymm ?_ ?_
  · rcases exists_cover_last_eq hs₁ hv₁ with ⟨f₁, hf₁, htop₁⟩
    let f : Fin (size (serialCat c₁ (tailCode n))) → O := fun i =>
      if hi : i.1 < s₁ then f₁ ⟨i.1, hi⟩ else v₁ + ((i.1 - s₁ + 1 : ℕ) : O)
    have hf_strict : StrictMono f := by
      intro i j hij
      dsimp only [f]
      by_cases hi1 : i.1 < s₁ <;> by_cases hj1 : j.1 < s₁
      · rw [dif_pos hi1, dif_pos hj1]
        exact hf₁.1 (show (⟨i.1, hi1⟩ : Fin s₁) < ⟨j.1, hj1⟩ from hij)
      · rw [dif_pos hi1, dif_neg hj1]
        have hle : f₁ ⟨i.1, hi1⟩ ≤ f₁ ⟨s₁ - 1, by omega⟩ :=
          hf₁.1.monotone (show (⟨i.1, hi1⟩ : Fin s₁) ≤ ⟨s₁ - 1, by omega⟩ from Nat.le_sub_one_of_lt hi1)
        have hpos : (0 : O) < ((j.1 - s₁ + 1 : ℕ) : O) := Nat.cast_pos'.2 (Nat.succ_pos _)
        have hlt : v₁ < v₁ + ((j.1 - s₁ + 1 : ℕ) : O) := by
          have := (add_lt_add_iff_left v₁).2 hpos; rwa [add_zero] at this
        exact (hle.trans_eq htop₁).trans_lt hlt
      · have : i.1 < j.1 := hij; omega
      · rw [dif_neg hi1, dif_neg hj1]
        exact (add_lt_add_iff_left v₁).2 (Nat.cast_lt.2 (by have : i.1 < j.1 := hij; omega))
    have hf : covers rows 2 (serialCat c₁ (tailCode n)) f := by
      refine ⟨hf_strict, ?_⟩
      intro k hk i j hrel
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · exact (hR.1 _ _).2 (hf_strict.monotone (show i.1 ≤ j.1 from hrel))
      · rw [serialCat_rel hkp hk (by rw [tailCode_size]; have := i.isLt; omega)
            (by rw [tailCode_size]; have := j.isLt; omega)] at hrel
        dsimp only [f]
        rcases hrel with ⟨hi1, hj1, h1⟩ | ⟨hi2, hj2, h2⟩
        · rw [dif_pos hi1, dif_pos hj1]
          exact hf₁.2 k hk ⟨i.1, hi1⟩ ⟨j.1, hj1⟩ h1
        · have hij : i.1 - s₁ = j.1 - s₁ :=
            (tailCode_rel hkp hk (by have := i.isLt; omega) (by have := j.isLt; omega)).1 h2
          have hi1 : ¬ i.1 < s₁ := by omega
          have hj1 : ¬ j.1 < s₁ := by omega
          rw [dif_neg hi1, dif_neg hj1, hij]
          exact RnSerialCalibration.rows_refl hR hkp hk _
    have hle := valueIs_le_last hpat.1 hvc hf
    have hnot : ¬ size (serialCat c₁ (tailCode n)) - 1 < s₁ := by omega
    have hnum : size (serialCat c₁ (tailCode n)) - 1 - s₁ + 1 = n := by omega
    dsimp only [f] at hle
    rw [dif_neg hnot, hnum] at hle
    exact hle
  · rcases exists_cover_last_eq hpat.1 hvc with ⟨f, hf, htop⟩
    let emb₁ : Fin s₁ → Fin (size (serialCat c₁ (tailCode n))) := fun i => ⟨i.1, by omega⟩
    have hf₁ : covers rows 2 c₁ (fun i => f (emb₁ i)) := by
      refine ⟨fun i j hij => hf.1 (show emb₁ i < emb₁ j from hij), ?_⟩
      intro k hk i j hrel
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · exact (hR.1 _ _).2 (hf.1.monotone (show emb₁ i ≤ emb₁ j from show i.1 ≤ j.1 from hrel))
      · have hrel_cat : rel (serialCat c₁ (tailCode n)) k (emb₁ i).1 (emb₁ j).1 := by
          change rel (serialCat c₁ (tailCode n)) k i.1 j.1
          rw [serialCat_rel hkp hk (Nat.lt_add_right (size (tailCode n)) i.isLt)
            (Nat.lt_add_right (size (tailCode n)) j.isLt)]
          exact Or.inl ⟨i.isLt, j.isLt, hrel⟩
        exact hf.2 k hk (emb₁ i) (emb₁ j) hrel_cat
    have hv₁_le := valueIs_le_last hs₁ hv₁ hf₁
    have hstep : ∀ k (hk : k ≤ n), v₁ + (k : O) ≤ f ⟨s₁ + k - 1, by omega⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        have heq0 : emb₁ ⟨size c₁ - 1, by omega⟩ = ⟨s₁ + 0 - 1, by omega⟩ :=
          Fin.ext (by change s₁ - 1 = s₁ + 0 - 1; omega)
        simpa [heq0] using hv₁_le
      | succ m ih =>
        intro hm
        have hlt : f ⟨s₁ + m - 1, by omega⟩ < f ⟨s₁ + (m + 1) - 1, by omega⟩ :=
          hf.1 (show s₁ + m - 1 < s₁ + (m + 1) - 1 from by omega)
        have h1 : (v₁ + (m : O)) + 1 ≤ f ⟨s₁ + (m + 1) - 1, by omega⟩ :=
          Order.add_one_le_of_lt ((ih (by omega)).trans_lt hlt)
        simpa [Nat.cast_succ, add_assoc] using h1
    have hlast := hstep n le_rfl
    have hidx : (⟨s₁ + n - 1, by omega⟩ : Fin (size (serialCat c₁ (tailCode n)))) =
        ⟨size (serialCat c₁ (tailCode n)) - 1, by omega⟩ :=
      Fin.ext (by change s₁ + n - 1 = size (serialCat c₁ (tailCode n)) - 1; omega)
    rw [hidx, htop] at hlast
    exact hlast

private theorem one_add_of_omega0_le {α : O} (h : ω ≤ α) : (1 : O) + α = α := by
  have h1ω : (1 : O) + ω = ω := by simp
  calc (1 : O) + α = 1 + (ω + (α - ω)) := by rw [Ordinal.add_sub_cancel_of_le h]
    _ = (1 + ω) + (α - ω) := by rw [add_assoc]
    _ = ω + (α - ω) := by rw [h1ω]
    _ = α := Ordinal.add_sub_cancel_of_le h

private theorem sub_one_of_omega0_le {α : O} (h : ω ≤ α) : α - 1 = α := by
  have h1le : (1 : O) ≤ α :=
    (show (1 : O) ≤ ω from by simpa using (Ordinal.natCast_lt_omega0 1).le).trans h
  have h1 : (1 : O) + (α - 1) = 1 + α := by
    rw [Ordinal.add_sub_cancel_of_le h1le, one_add_of_omega0_le h]
  exact (add_right_inj (1 : O)).1 h1

theorem serialRep_pattern {c : ℕ} (hc : pattern 2 c) :
    ∀ {n : ℕ}, 0 < n → pattern 2 (serialRep c n)
  | 0, hn => (Nat.lt_irrefl 0 hn).elim
  | 1, _ => hc
  | n + 2, _ => serialCat_pattern (serialRep_pattern hc (Nat.succ_pos n)) hc

theorem serialRep_canonicalValue {c : ℕ} (hc : pattern 2 c) (hz : HasZeroEdge c) {α : O}
    (hα : α < ε₀) (hval : canonicalValue 2 c = lhVal α) :
    ∀ {n : ℕ}, 0 < n → canonicalValue 2 (serialRep c n) = lhVal (α * (n : O))
  | 0, hn => (Nat.lt_irrefl 0 hn).elim
  | 1, _ => by simp [serialRep, hval]
  | n + 2, _ => by
    have hn_pos : 0 < n + 1 := Nat.succ_pos n
    have hpat_rep : pattern 2 (serialRep c (n + 1)) := serialRep_pattern hc hn_pos
    rw [serialRep, serialCat_canonicalValue_add hpat_rep hc hz,
      serialRep_canonicalValue hc hz hα hval hn_pos, hval,
      ← lhVal_add (repr_lt_canonicalAnswer_two (mul_nat_lt_eps0 hα (n + 1)))
        (repr_lt_canonicalAnswer_two hα)]
    congr 1
    rw [show ((n + 2 : ℕ) : O) = ((n + 1 : ℕ) : O) + 1 from Nat.cast_succ (n + 1), mul_add_one]

/-- **Main `wrapCode` calibration theorem:**
If `c` is a valid pure-`R₁` code with `canonicalValue 2 c = lhVal a.repr` (`a : NONote`),
then `wrapCode c` is a valid pure-`R₁` code with
`canonicalValue 2 (wrapCode c) = lhVal (ω ^ (1 + a.repr))`. -/
theorem wrapCode_canonicalValue {c : ℕ} (hc : PureR1Code c) (a : NONote)
    (hval : canonicalValue 2 c = lhVal a.repr) :
    canonicalValue 2 (wrapCode c) = lhVal (ω ^ (1 + a.repr)) := by
  have hR := RnWilken313.presents_rows
  set rows := RnWilken313.rows
  have hpat_w := (wrapCode_pureR1 hc).1
  have hvc : valueIs rows 2 c (lhVal a.repr) := by
    rw [← hval, ← codeValue_eq_canonical hR hc.1]
    exact codeValue_valueIs hR hc.1
  have hvw : valueIs rows 2 (wrapCode c) (canonicalValue 2 (wrapCode c)) := by
    rw [← codeValue_eq_canonical hR hpat_w]
    exact codeValue_valueIs hR hpat_w
  set s := size c
  have hs : 0 < s := hc.1.1
  have hsz_w : size (wrapCode c) = s + 1 := wrapCode_size c
  haveI : ONote.NF a.val := a.2
  have h1_nf : ONote.NF (ONote.oadd ONote.zero 1 ONote.zero) := by decide
  haveI : ONote.NF (ONote.oadd ONote.zero 1 ONote.zero) := h1_nf
  let e1 : NONote := ⟨ONote.oadd ONote.zero 1 ONote.zero + a.val, ONote.add_nf _ _⟩
  have he1_repr : e1.val.repr = 1 + a.val.repr := by
    change (ONote.oadd ONote.zero 1 ONote.zero + a.val).repr = 1 + a.val.repr
    simp [ONote.repr_add, ONote.repr]
  have hmono_nf : ONote.NF (.oadd e1.val 1 0) := e1.2.oadd 1 ONote.NFBelow.zero
  let mono : NONote := ⟨.oadd e1.val 1 0, hmono_nf⟩
  have hmono_repr : mono.repr = ω ^ (1 + a.repr) := by
    change (ONote.oadd e1.val 1 0).repr = ω ^ (1 + a.val.repr)
    simp [ONote.repr, he1_repr]
  have ha_lt : a.repr < ε₀ := RnLowChains.note_repr_lt_epsilon a.val
  have h1_lt : (1 : O) < ε₀ := by
    simpa using (Ordinal.natCast_lt_omega0 1).trans (Ordinal.omega0_lt_epsilon 0)
  have hlh_e1 : lhVal (1 + a.repr) = 1 + lhVal a.repr := by
    rw [lhVal_add (repr_lt_canonicalAnswer_two h1_lt) (repr_lt_canonicalAnswer_two ha_lt), lhVal_one]
  have hps_e1 : (principalSum e1.val).repr = 1 + lhVal a.repr := by
    have h := lhVal_eq_principalSum e1
    change lhVal e1.val.repr = (principalSum e1.val).repr at h
    rw [← h, he1_repr]
    exact hlh_e1
  have hlh_mono : lhVal (ω ^ (1 + a.repr)) = ω ^ (1 + a.repr) + (1 + lhVal a.repr) := by
    calc lhVal (ω ^ (1 + a.repr))
        = lhVal mono.repr := by rw [hmono_repr]
      _ = (principalSum mono.val).repr := lhVal_eq_principalSum mono
      _ = (principalSum (.oadd e1.val 1 0)).repr := rfl
      _ = (ω ^ e1.val.repr + (principalSum e1.val).repr) * ((1 : ℕ+) : ℕ) + (principalSum 0).repr :=
            principalSum_step_repr (1 : ℕ+) hmono_nf
      _ = ω ^ (1 + a.repr) + (1 + lhVal a.repr) := by
            rw [he1_repr, hps_e1]; simp [principalSum]; rfl
  have hend_mono : (endpointNF mono).repr = ω ^ (1 + a.repr) + (1 + lhVal a.repr) := by
    change (endpoint (.oadd e1.val 1 0)).repr = ω ^ (1 + a.val.repr) + (1 + lhVal a.repr)
    rw [endpoint_principal_repr e1.val e1.2]
    simp [ONote.repr, he1_repr, hps_e1]
  have hle_upper : canonicalValue 2 (wrapCode c) ≤ lhVal (ω ^ (1 + a.repr)) := by
    rcases exists_cover_last_eq hs hvc with ⟨w, hw, htop⟩
    let w' : Fin (size (wrapCode c)) → O := fun i =>
      if hi : i.1 = 0 then ω ^ (1 + a.repr)
      else ω ^ (1 + a.repr) + (1 + w ⟨i.1 - 1, by have := i.isLt; omega⟩)
    have hw'_strict : StrictMono w' := by
      intro i j hij
      dsimp only [w']
      by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
      · have : i.1 < j.1 := hij; omega
      · rw [dif_pos hi0, dif_neg hj0]
        have hpos : (0 : O) < 1 + w ⟨j.1 - 1, by have := j.isLt; omega⟩ :=
          zero_lt_one.trans_le le_self_add
        have hlt := (add_lt_add_iff_left (ω ^ (1 + a.repr))).2 hpos
        rwa [add_zero] at hlt
      · have : i.1 < j.1 := hij; omega
      · rw [dif_neg hi0, dif_neg hj0]
        exact (add_lt_add_iff_left _).2 ((add_lt_add_iff_left 1).2
          (hw.1 (show i.1 - 1 < j.1 - 1 from by have : i.1 < j.1 := hij; omega)))
    have hw' : covers rows 2 (wrapCode c) w' := by
      refine ⟨hw'_strict, ?_⟩
      intro k hk i j hrel
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · exact (hR.1 _ _).2 (hw'_strict.monotone (show i.1 ≤ j.1 from hrel))
      · have hk' : k = 1 ∨ k = 2 := by omega
        rcases hk' with rfl | rfl
        · rw [wrapCode_rel1 (by have := i.isLt; omega) (by have := j.isLt; omega)] at hrel
          rcases hrel with hi0 | ⟨hi_pos, hj_pos, hrel_c⟩
          · by_cases hj0 : j.1 = 0
            · have : w' i = w' j := by dsimp only [w']; rw [dif_pos hi0, dif_pos hj0]
              rw [this]; exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
            · dsimp only [w']
              rw [dif_pos hi0, dif_neg hj0]
              rw [← hmono_repr, pureR2_rows1_note_iff hR mono, hmono_repr, hend_mono]
              refine ⟨le_self_add, (add_le_add_iff_left _).2 ((add_le_add_iff_left 1).2 ?_)⟩
              exact (hw.1.monotone (show (⟨j.1 - 1, _⟩ : Fin s) ≤ ⟨s - 1, by omega⟩ from
                Nat.le_sub_one_of_lt (by have := j.isLt; omega))).trans_eq htop
          · have hi0 : i.1 ≠ 0 := by omega
            have hj0 : j.1 ≠ 0 := by omega
            dsimp only [w']
            rw [dif_neg hi0, dif_neg hj0]
            let im : Fin s := ⟨i.1 - 1, by have := i.isLt; omega⟩
            let jm : Fin s := ⟨j.1 - 1, by have := j.isLt; omega⟩
            have hle_ij : im.1 ≤ jm.1 :=
              (hc.1.2 0 (by decide) im.1 im.isLt jm.1 jm.isLt jm.1 jm.isLt).2.1 hrel_c
            rcases Nat.eq_or_lt_of_le hle_ij with heq | hlt
            · have : im = jm := Fin.ext heq
              change rows 1 (ω ^ (1 + a.repr) + (1 + w im)) (ω ^ (1 + a.repr) + (1 + w jm))
              rw [this]; exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
            · have hrow_c : rows 1 (w im) (w jm) := hw.2 1 (by decide) im jm hrel_c
              have hlt_w : w im < w jm := hw.1 hlt
              have hwk_le : w jm ≤ lhVal a.repr :=
                (hw.1.monotone (Nat.le_sub_one_of_lt jm.isLt)).trans_eq htop
              have hlh_lt : lhVal a.repr < ε₀ := by
                rw [lhVal_eq_principalSum a]
                exact RnLowChains.note_repr_lt_epsilon (principalSum a.val)
              have hwm_lt : w im < ε₀ := hlt_w.trans (hwk_le.trans_lt hlh_lt)
              have hω_wm : ω ≤ w im := omega0_le_of_rows1_lt hR hlt_w hwm_lt hrow_c
              have hω_wk : ω ≤ w jm := hω_wm.trans hlt_w.le
              rw [one_add_of_omega0_le hω_wm, one_add_of_omega0_le hω_wk]
              let bound : NONote := ⟨principalSum a.val, principalSum_nf a.2⟩
              have hwm_lt_b : w im < bound.repr := by
                change w im < (principalSum a.val).repr
                rw [← lhVal_eq_principalSum a]
                exact hlt_w.trans_le hwk_le
              obtain ⟨bm, hbm⟩ := exists_nonote_repr_of_lt bound hwm_lt_b
              have hbm0 : bm.val ≠ 0 := by
                intro h0
                have : w im = 0 := by rw [← hbm]; simp [NONote.repr, h0]
                rw [this] at hω_wm
                exact not_lt_of_ge hω_wm Ordinal.omega0_pos
              rw [← hmono_repr, ← hbm, pureR2_rows1_add_right hR mono bm hbm0 (w jm), hbm]
              exact hrow_c
        · have hij : i.1 = j.1 :=
            (wrapCode_rel2 (by have := i.isLt; omega) (by have := j.isLt; omega)).1 hrel
          have : i = j := Fin.ext hij
          rw [this]; exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
    have hle := valueIs_le_last hpat_w.1 hvw hw'
    have hne0 : size (wrapCode c) - 1 ≠ 0 := by omega
    have hsub : (⟨size (wrapCode c) - 1 - 1, by omega⟩ : Fin s) = ⟨s - 1, by omega⟩ := by
      ext; simp [hsz_w]
    dsimp only [w'] at hle
    rw [dif_neg hne0, hsub, htop, ← hlh_mono] at hle
    exact hle
  refine le_antisymm hle_upper ?_
  -- Lower bound: extract a cover of `c` from any optimal cover `w'` of `wrapCode c`
  rcases exists_cover_last_eq hpat_w.1 hvw with ⟨w', hw', htop'⟩
  let idx0 : Fin (size (wrapCode c)) := ⟨0, by omega⟩
  let idxLast : Fin (size (wrapCode c)) := ⟨size (wrapCode c) - 1, by omega⟩
  let shift : Fin s → Fin (size (wrapCode c)) := fun i => ⟨i.1 + 1, by omega⟩
  set x := w' idx0
  have hx_lt_top : x < w' idxLast :=
    hw'.1 (show idx0 < idxLast from by change 0 < size (wrapCode c) - 1; omega)
  have htop_le : w' idxLast ≤ lhVal (ω ^ (1 + a.repr)) := htop'.le.trans hle_upper
  have hlh_mono_lt : lhVal (ω ^ (1 + a.repr)) < ε₀ := by
    rw [← hmono_repr, lhVal_eq_principalSum mono]
    exact RnLowChains.note_repr_lt_epsilon (principalSum mono.val)
  let topBound : NONote := ⟨principalSum mono.val, principalSum_nf mono.2⟩
  have htopBound_repr : topBound.repr = lhVal (ω ^ (1 + a.repr)) := by
    change (principalSum mono.val).repr = _
    rw [← lhVal_eq_principalSum mono, hmono_repr]
  have hx_lt_tb : x < topBound.repr := by
    rw [htopBound_repr]; exact hx_lt_top.trans_le htop_le
  obtain ⟨bx, hbx⟩ := exists_nonote_repr_of_lt topBound hx_lt_tb
  let u : Fin s → O := fun i => w' (shift i) - x
  have hu_add : ∀ i : Fin s, x + u i = w' (shift i) := fun i =>
    Ordinal.add_sub_cancel_of_le
      (hw'.1 (show idx0 < shift i from Nat.succ_pos i.1)).le
  have hu_pos : ∀ i : Fin s, 0 < u i := fun i => by
    have hlt : x + 0 < x + u i := by
      rw [add_zero, hu_add i]
      exact hw'.1 (show idx0 < shift i from Nat.succ_pos i.1)
    exact (add_lt_add_iff_left x).1 hlt
  let v : Fin s → O := fun i => u i - 1
  have hv_add : ∀ i : Fin s, 1 + v i = u i := fun i =>
    Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.2 (hu_pos i))
  have hv_strict : StrictMono v := fun i j hij => by
    have hlt : x + u i < x + u j := by
      rw [hu_add i, hu_add j]
      exact hw'.1 (show shift i < shift j from Nat.add_lt_add_right hij 1)
    have hu_lt : u i < u j := (add_lt_add_iff_left x).1 hlt
    rw [← hv_add i, ← hv_add j] at hu_lt
    exact (add_lt_add_iff_left 1).1 hu_lt
  have hv_covers : covers rows 2 c v := by
    refine ⟨hv_strict, ?_⟩
    intro k hk i j hrel
    rcases Nat.eq_zero_or_pos k with rfl | hkp
    · exact (hR.1 _ _).2 (hv_strict.monotone (show i.1 ≤ j.1 from hrel))
    · have hk' : k = 1 ∨ k = 2 := by omega
      rcases hk' with rfl | rfl
      · have hle_ij : i.1 ≤ j.1 :=
          (hc.1.2 0 (by decide) i.1 i.isLt j.1 j.isLt j.1 j.isLt).2.1 hrel
        rcases Nat.eq_or_lt_of_le hle_ij with heq | hij
        · have : i = j := Fin.ext heq
          rw [this]; exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
        · have hrow_w := hw'.2 1 (by decide) (shift i) (shift j)
            ((wrapCode_rel1 (by have := i.isLt; omega) (by have := j.isLt; omega)).2
              (Or.inr ⟨Nat.succ_pos i.1, Nat.succ_pos j.1, by simpa [shift] using hrel⟩))
          rw [← hu_add i, ← hu_add j] at hrow_w
          have hui_lt_tb : u i < topBound.repr := by
            have hle_ui : u i ≤ w' (shift i) := by
              rw [← hu_add i]; exact le_add_self
            have hw_lt : w' (shift i) < w' idxLast :=
              hw'.1 (show shift i < idxLast from by
                change i.1 + 1 < size (wrapCode c) - 1; have := j.isLt; omega)
            rw [htopBound_repr]
            exact (hle_ui.trans_lt hw_lt).trans_le htop_le
          obtain ⟨bu, hbu⟩ := exists_nonote_repr_of_lt topBound hui_lt_tb
          have hbu0 : bu.val ≠ 0 := by
            intro h0
            have : u i = 0 := by rw [← hbu]; simp [NONote.repr, h0]
            exact (hu_pos i).ne' this
          rw [← hbx, ← hbu, pureR2_rows1_add_right hR bx bu hbu0 (u j), hbu] at hrow_w
          have hu_lt : u i < u j := by
            have hlt : x + u i < x + u j := by
              rw [hu_add i, hu_add j]
              exact hw'.1 (show shift i < shift j from Nat.add_lt_add_right hij 1)
            exact (add_lt_add_iff_left x).1 hlt
          have hui_eps : u i < ε₀ := hui_lt_tb.trans (by rw [htopBound_repr]; exact hlh_mono_lt)
          have hω_ui : ω ≤ u i := omega0_le_of_rows1_lt hR hu_lt hui_eps hrow_w
          have hω_uj : ω ≤ u j := hω_ui.trans hu_lt.le
          change rows 1 (u i - 1) (u j - 1)
          rw [sub_one_of_omega0_le hω_ui, sub_one_of_omega0_le hω_uj]
          exact hrow_w
      · have hij : i.1 = j.1 := (hc.2 i.1 j.1 i.isLt j.isLt).1 hrel
        have : i = j := Fin.ext hij
        rw [this]; exact RnSerialCalibration.rows_refl hR (by decide) (by decide) _
  have hvlh : lhVal a.repr ≤ v ⟨s - 1, by omega⟩ := valueIs_le_last hs hvc hv_covers
  have h1lh_le : 1 + lhVal a.repr ≤ u ⟨s - 1, by omega⟩ := by
    rw [← hv_add ⟨s - 1, by omega⟩]
    exact (add_le_add_iff_left 1).2 hvlh
  have hshift_last : shift ⟨s - 1, by omega⟩ = idxLast := by
    ext; change s - 1 + 1 = size (wrapCode c) - 1; omega
  have hrow0s : rows 1 x (w' idxLast) :=
    hw'.2 1 (by decide) idx0 idxLast
      ((wrapCode_rel1 (by omega) (by omega)).2 (Or.inl rfl))
  rw [← hshift_last, ← hu_add ⟨s - 1, by omega⟩, ← hbx, pureR2_rows1_note_iff hR bx] at hrow0s
  have hbx0 : bx.val ≠ 0 := by
    intro h0
    have h1 : bx.repr + u ⟨s - 1, by omega⟩ ≤ (endpointNF bx).repr := hrow0s.2
    have h2 : (endpointNF bx).repr = 0 := by
      change (endpoint bx.val).repr = 0
      simp [h0, endpoint]
    have h3 : bx.repr = 0 := by simp [NONote.repr, h0]
    rw [h2, h3, zero_add] at h1
    exact not_lt_of_ge h1 (hu_pos ⟨s - 1, by omega⟩)
  have hend_bx : (endpointNF bx).repr = bx.repr + (principalSum (lastExponent bx.val)).repr := by
    haveI : ONote.NF bx.val := bx.2
    haveI : ONote.NF (principalSum (lastExponent bx.val)) := principalSum_nf (lastExponent_nf bx.2)
    change (endpoint bx.val).repr = bx.val.repr + (principalSum (lastExponent bx.val)).repr
    rw [endpoint, ONote.repr_add]
  have hu_le_ps : u ⟨s - 1, by omega⟩ ≤ (principalSum (lastExponent bx.val)).repr := by
    have h2 := hrow0s.2
    rw [hend_bx] at h2
    exact (add_le_add_iff_left bx.repr).1 h2
  have hps_le : (principalSum e1.val).repr ≤ (principalSum (lastExponent bx.val)).repr :=
    hps_e1.symm ▸ (h1lh_le.trans hu_le_ps)
  have he1_le_last : 1 + a.repr ≤ (lastExponent bx.val).repr := by
    change 1 + a.val.repr ≤ (lastExponent bx.val).repr
    rw [← he1_repr]
    exact (principalSum_le_iff e1.2 (lastExponent_nf bx.2)).1 hps_le
  have hdvd : ω ^ (lastExponent bx.val).repr ∣ bx.repr := lastExponent_opow_dvd bx.2
  have hbx_pos : 0 < bx.repr := onote_repr_pos hbx0
  have hpow_le_x : ω ^ (1 + a.repr) ≤ x := by
    rw [← hbx]
    calc ω ^ (1 + a.repr) ≤ ω ^ (lastExponent bx.val).repr :=
          Ordinal.opow_le_opow_right Ordinal.omega0_pos he1_le_last
      _ ≤ bx.repr := Ordinal.le_of_dvd hbx_pos.ne' hdvd
  calc lhVal (ω ^ (1 + a.repr))
      = ω ^ (1 + a.repr) + (1 + lhVal a.repr) := hlh_mono
    _ ≤ x + u ⟨s - 1, by omega⟩ := add_le_add hpow_le_x h1lh_le
    _ = w' idxLast := by rw [hu_add ⟨s - 1, by omega⟩, hshift_last]
    _ = canonicalValue 2 (wrapCode c) := htop'

/-- Exact `valueIndex` of `wrapCode c`. -/
theorem wrapCode_valueIndex {c : ℕ} (hc : PureR1Code c) (a : NONote)
    (hval : canonicalValue 2 c = lhVal a.repr) :
    valueIndex ⟨canonicalValue 2 (wrapCode c), ⟨wrapCode c, (wrapCode_pureR1 hc).1, rfl⟩⟩ =
      ω ^ (1 + a.repr) := by
  have hpow_ca : ω ^ (1 + a.repr) < canonicalAnswer 2 :=
    repr_lt_canonicalAnswer_two (opow_lt_eps0 (by
      have h1_nf : ONote.NF (ONote.oadd ONote.zero 1 ONote.zero) := by decide
      haveI : ONote.NF (ONote.oadd ONote.zero 1 ONote.zero) := h1_nf
      haveI : ONote.NF a.val := a.2
      have h := RnLowChains.note_repr_lt_epsilon (ONote.oadd ONote.zero 1 ONote.zero + a.val)
      change (1 : O) + a.val.repr < ε₀
      simpa [ONote.repr_add, ONote.repr] using h))
  have heq : (⟨canonicalValue 2 (wrapCode c), ⟨wrapCode c, (wrapCode_pureR1 hc).1, rfl⟩⟩ :
      canonicalRange 2) = ⟨lhVal (ω ^ (1 + a.repr)), lhVal_mem hpow_ca⟩ :=
    Subtype.ext (wrapCode_canonicalValue hc a hval)
  rw [heq, valueIndex_lhVal hpow_ca]

/-! ### 4. Complete `< ε₀` compiler `compileONote` -/

theorem serialCat_hasZeroEdge_left {c₁ c₂ : ℕ} (hz : HasZeroEdge c₁) :
    HasZeroEdge (serialCat c₁ c₂) := by
  rcases hz with ⟨j, hj0, hjs, hrel⟩
  refine ⟨j, hj0, by rw [serialCat_size]; omega, ?_⟩
  rw [serialCat_rel (by omega) (by omega) (Nat.lt_add_right (size c₂) (by omega))
    (Nat.lt_add_right (size c₂) hjs)]
  exact Or.inl ⟨by omega, hjs, hrel⟩

/-- Simple structural weight on `ONote` for clean well-founded recursion. -/
def noteWeight : ONote → ℕ
  | .zero => 0
  | .oadd e _ t => 1 + noteWeight e + noteWeight t

/-- Left-subtraction by `1` on normal `ONote`s: satisfies `1 + (predOne x).repr = x.repr`
for every normal `x ≠ 0` and `noteWeight (predOne x) ≤ noteWeight x`. -/
def predOne : ONote → ONote
  | .zero => .zero
  | .oadd .zero n _ =>
    if h : 1 < (n : ℕ) then
      .oadd .zero ⟨(n : ℕ) - 1, by omega⟩ .zero
    else
      .zero
  | x@(.oadd (.oadd _ _ _) _ _) => x

theorem predOne_weight (x : ONote) : noteWeight (predOne x) ≤ noteWeight x := by
  cases x with
  | zero => simp [predOne, noteWeight]
  | oadd e n t =>
    cases e with
    | zero =>
      simp only [predOne]
      split_ifs <;> simp [noteWeight]
    | oadd d m u => simp [predOne]

theorem predOne_nf {x : ONote} (hx : ONote.NF x) : ONote.NF (predOne x) := by
  cases x with
  | zero => exact ONote.NF.zero
  | oadd e n t =>
    cases e with
    | zero =>
      simp only [predOne]
      split_ifs with h
      · exact ONote.NF.oadd ONote.NF.zero ⟨(n : ℕ) - 1, by omega⟩ ONote.NFBelow.zero
      · exact ONote.NF.zero
    | oadd d m u => exact hx

private theorem tail_eq_zero_of_nf_zero {n : ℕ+} {t : ONote}
    (hx : ONote.NF (.oadd .zero n t)) : t = .zero := by
  by_contra h
  have h1 : (0 : O) < t.repr := onote_repr_pos h
  have h2 : t.repr < ω ^ ONote.zero.repr := hx.snd'.repr_lt
  simp only [ONote.repr, Ordinal.opow_zero] at h2
  exact not_le_of_gt h1 (Order.lt_one_iff.1 h2).le

theorem one_add_predOne_repr {x : ONote} (hx : ONote.NF x) (hx0 : x ≠ .zero) :
    (1 : O) + (predOne x).repr = x.repr := by
  cases x with
  | zero => exact (hx0 rfl).elim
  | oadd e n t =>
    cases e with
    | zero =>
      have ht0 : t = .zero := tail_eq_zero_of_nf_zero hx
      subst ht0
      simp only [predOne]
      split_ifs with h
      · simp only [ONote.repr, Ordinal.opow_zero, one_mul, add_zero]
        have hnat : (1 : O) + (((n : ℕ) - 1 : ℕ) : O) = ((n : ℕ) : O) := by
          norm_cast; omega
        exact hnat
      · have hn1 : (n : ℕ) = 1 := by have := n.pos; omega
        simp [ONote.repr, hn1]
    | oadd d m u =>
      simp only [predOne]
      have he_pos : (0 : O) < (ONote.oadd d m u).repr := onote_repr_pos (by simp)
      have h1e : (1 : O) ≤ (ONote.oadd d m u).repr := Order.one_le_iff_pos.2 he_pos
      have hω : ω ≤ (ONote.oadd (ONote.oadd d m u) n t).repr :=
        calc ω = ω ^ (1 : O) := (Ordinal.opow_one ω).symm
          _ ≤ ω ^ (ONote.oadd d m u).repr := Ordinal.opow_le_opow_right Ordinal.omega0_pos h1e
          _ ≤ (ONote.oadd (ONote.oadd d m u) n t).repr := ONote.omega0_le_oadd _ n t
      exact one_add_of_omega0_le hω

/-- Computable `encodeMatrix 2` compiler for **every** Cantor normal form `ONote` below `ε₀`. -/
def compileONote : ONote → ℕ
  | .zero => pointCode
  | .oadd .zero n _ => tailCode ((n : ℕ) + 1)
  | .oadd (.oadd d m u) n t =>
    let term := serialRep (wrapCode (compileONote (predOne (.oadd d m u)))) (n : ℕ)
    match t with
    | .zero => term
    | .oadd .zero k _ => serialCat term (tailCode (k : ℕ))
    | .oadd (.oadd td tm tu) tn ts => serialCat term (compileONote (.oadd (.oadd td tm tu) tn ts))
termination_by x => noteWeight x
decreasing_by
  · have h := predOne_weight (.oadd d m u)
    simp only [noteWeight] at h ⊢
    omega
  · simp only [noteWeight]
    omega

theorem compileONote_zero : compileONote .zero = pointCode := by
  rw [compileONote]

theorem compileONote_nat (n : ℕ+) (t : ONote) :
    compileONote (.oadd .zero n t) = tailCode ((n : ℕ) + 1) := by
  rw [compileONote]

theorem compileONote_oadd_zero (d : ONote) (m : ℕ+) (u : ONote) (n : ℕ+) :
    compileONote (.oadd (.oadd d m u) n .zero) =
      serialRep (wrapCode (compileONote (predOne (.oadd d m u)))) (n : ℕ) := by
  rw [compileONote]

theorem compileONote_oadd_nat (d : ONote) (m : ℕ+) (u : ONote) (n k : ℕ+) (s : ONote) :
    compileONote (.oadd (.oadd d m u) n (.oadd .zero k s)) =
      serialCat (serialRep (wrapCode (compileONote (predOne (.oadd d m u)))) (n : ℕ))
        (tailCode (k : ℕ)) := by
  rw [compileONote]

theorem compileONote_oadd_oadd (d : ONote) (m : ℕ+) (u : ONote) (n : ℕ+)
    (td : ONote) (tm : ℕ+) (tu : ONote) (tn : ℕ+) (ts : ONote) :
    compileONote (.oadd (.oadd d m u) n (.oadd (.oadd td tm tu) tn ts)) =
      serialCat (serialRep (wrapCode (compileONote (predOne (.oadd d m u)))) (n : ℕ))
        (compileONote (.oadd (.oadd td tm tu) tn ts)) := by
  rw [compileONote]

/-- Combined correctness invariant for `compileONote`: pure-`R₁` validity, `HasZeroEdge` for
ordinals `≥ ω`, and exact `canonicalValue 2 (compileONote x) = lhVal x.repr`. -/
theorem compileONote_spec : ∀ x : ONote, ONote.NF x →
    PureR1Code (compileONote x) ∧
    ((∀ n t, x ≠ .oadd .zero n t) → x ≠ .zero → HasZeroEdge (compileONote x)) ∧
    canonicalValue 2 (compileONote x) = lhVal x.repr
  | .zero, _ => by
    rw [compileONote_zero]
    refine ⟨pointCode_pureR1, fun _ h => (h rfl).elim, ?_⟩
    simpa [ONote.repr, lhVal_zero] using pointCode_canonicalValue
  | .oadd .zero n t, hx => by
    have ht0 : t = .zero := tail_eq_zero_of_nf_zero hx
    subst ht0
    rw [compileONote_nat]
    refine ⟨tailCode_pureR1 (Nat.succ_pos _), fun h _ => (h n .zero rfl).elim, ?_⟩
    simp only [ONote.repr, Ordinal.opow_zero, one_mul, add_zero]
    rw [tailCode_canonicalValue (Nat.succ_pos _), Nat.succ_sub_one, RnKappaRecursion.lhVal_nat]
  | .oadd (.oadd d m u) n t, hx => by
    let e : ONote := .oadd d m u
    have he_nf : ONote.NF e := hx.fst
    have ht_nf : ONote.NF t := hx.snd
    have he'_nf : ONote.NF (predOne e) := predOne_nf he_nf
    have hrec_e := compileONote_spec (predOne e) he'_nf
    have hc_e : PureR1Code (compileONote (predOne e)) := hrec_e.1
    have hv_e : canonicalValue 2 (compileONote (predOne e)) = lhVal (predOne e).repr := hrec_e.2.2
    have hwrap_pure : PureR1Code (wrapCode (compileONote (predOne e))) := wrapCode_pureR1 hc_e
    have hwrap_hz : HasZeroEdge (wrapCode (compileONote (predOne e))) :=
      wrapCode_hasZeroEdge hc_e.1.1
    have hwrap_val :
        canonicalValue 2 (wrapCode (compileONote (predOne e))) = lhVal (ω ^ e.repr) := by
      have hw := wrapCode_canonicalValue hc_e ⟨predOne e, he'_nf⟩ hv_e
      rwa [show NONote.repr ⟨predOne e, he'_nf⟩ = (predOne e).repr from rfl,
        one_add_predOne_repr he_nf (by simp [e])] at hw
    have hpow_lt : ω ^ e.repr < ε₀ := opow_lt_eps0 (RnLowChains.note_repr_lt_epsilon e)
    have hmul_lt : ω ^ e.repr * (n : O) < ε₀ := mul_nat_lt_eps0 hpow_lt n
    let term := serialRep (wrapCode (compileONote (predOne e))) (n : ℕ)
    have hterm_pure : PureR1Code term := serialRep_pureR1 hwrap_pure n.pos
    have hterm_hz : HasZeroEdge term := serialRep_hasZeroEdge hwrap_hz n.pos
    have hterm_val : canonicalValue 2 term = lhVal (ω ^ e.repr * (n : O)) :=
      serialRep_canonicalValue hwrap_pure.1 hwrap_hz hpow_lt hwrap_val n.pos
    cases ht : t with
    | zero =>
      rw [compileONote_oadd_zero]
      refine ⟨hterm_pure, fun _ _ => hterm_hz, ?_⟩
      change canonicalValue 2 term = lhVal (ω ^ e.repr * (n : O) + 0)
      simpa [add_zero] using hterm_val
    | oadd te tn ts =>
      cases hte : te with
      | zero =>
        have hts0 : ts = .zero := tail_eq_zero_of_nf_zero (by simpa [ht, hte] using ht_nf)
        subst hts0
        rw [compileONote_oadd_nat]
        refine ⟨serialCat_pureR1 hterm_pure (tailCode_pureR1 tn.pos),
          fun _ _ => serialCat_hasZeroEdge_left hterm_hz, ?_⟩
        change canonicalValue 2 (serialCat term (tailCode (tn : ℕ))) =
          lhVal (ω ^ e.repr * (n : O) + (ω ^ (0 : O) * (tn : O) + 0))
        have htn_lt : (tn : O) < ε₀ := by
          simpa [ONote.repr] using RnLowChains.note_repr_lt_epsilon (.oadd .zero tn .zero)
        rw [serialCat_tailCode_canonicalValue hterm_pure.1 tn.pos, hterm_val,
          Ordinal.opow_zero, one_mul, add_zero,
          lhVal_add (repr_lt_canonicalAnswer_two hmul_lt) (repr_lt_canonicalAnswer_two htn_lt),
          RnKappaRecursion.lhVal_nat]
      | oadd td tm tu =>
        let t' : ONote := .oadd (.oadd td tm tu) tn ts
        have hrec_t := compileONote_spec t' (by simpa [ht, hte, t'] using ht_nf)
        have hc_t : PureR1Code (compileONote t') := hrec_t.1
        have hz_t : HasZeroEdge (compileONote t') := hrec_t.2.1 (by intro _ _; simp [t']) (by simp [t'])
        have hv_t : canonicalValue 2 (compileONote t') = lhVal t'.repr := hrec_t.2.2
        rw [compileONote_oadd_oadd]
        refine ⟨serialCat_pureR1 hterm_pure hc_t,
          fun _ _ => serialCat_hasZeroEdge_left hterm_hz, ?_⟩
        change canonicalValue 2 (serialCat term (compileONote t')) =
          lhVal (ω ^ e.repr * (n : O) + t'.repr)
        rw [serialCat_canonicalValue_add hterm_pure.1 hc_t.1 hz_t, hterm_val, hv_t,
          lhVal_add (repr_lt_canonicalAnswer_two hmul_lt)
            (repr_lt_canonicalAnswer_two (RnLowChains.note_repr_lt_epsilon t'))]
termination_by x => noteWeight x
decreasing_by
  · have h := predOne_weight (.oadd d m u)
    simp only [noteWeight] at h ⊢
    omega
  · simp only [ht, hte, noteWeight]
    omega

theorem compileONote_pureR1 (a : NONote) : PureR1Code (compileONote a.val) :=
  (compileONote_spec a.val a.2).1

theorem compileONote_pattern (a : NONote) : pattern 2 (compileONote a.val) :=
  (compileONote_pureR1 a).1

theorem compileONote_canonicalValue (a : NONote) :
    canonicalValue 2 (compileONote a.val) = lhVal a.repr :=
  (compileONote_spec a.val a.2).2.2

theorem compileONote_valueIndex (a : NONote) :
    valueIndex ⟨canonicalValue 2 (compileONote a.val),
      ⟨compileONote a.val, compileONote_pattern a, rfl⟩⟩ = a.repr := by
  have hca : a.repr < canonicalAnswer 2 :=
    repr_lt_canonicalAnswer_two (RnLowChains.note_repr_lt_epsilon a.val)
  have heq : (⟨canonicalValue 2 (compileONote a.val),
      ⟨compileONote a.val, compileONote_pattern a, rfl⟩⟩ : canonicalRange 2) =
      ⟨lhVal a.repr, lhVal_mem hca⟩ :=
    Subtype.ext (compileONote_canonicalValue a)
  rw [heq, valueIndex_lhVal hca]

theorem compileONote_lt_iff (a b : NONote) :
    a.repr < b.repr ↔
      canonicalValue 2 (compileONote a.val) < canonicalValue 2 (compileONote b.val) := by
  have ha : a.repr < canonicalAnswer 2 :=
    repr_lt_canonicalAnswer_two (RnLowChains.note_repr_lt_epsilon a.val)
  have hb : b.repr < canonicalAnswer 2 :=
    repr_lt_canonicalAnswer_two (RnLowChains.note_repr_lt_epsilon b.val)
  rw [compileONote_canonicalValue a, compileONote_canonicalValue b]
  constructor
  · intro h
    exact RnKappaRecursion.lhVal_strictMono h hb
  · intro h
    by_contra hge
    rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hgt
    · rw [heq] at h; exact lt_irrefl _ h
    · exact not_lt_of_gt h (RnKappaRecursion.lhVal_strictMono hgt ha)

/-! ### 5. Verified bridge from `EffectiveSelfIndexedEpsilon.Code` below `ε₀` -/

open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon in
/-- Translates any `EffectiveSelfIndexedEpsilon.Code` below `ε₀` (`less c (.eps .zero) = true`)
into a normalized `ONote`. -/
def codeToONote : Code → ONote
  | .zero => .zero
  | .eps _ => .zero
  | .node e n r =>
    if h : 0 < n then
      .oadd (codeToONote e) ⟨n, h⟩ (codeToONote r)
    else
      .zero

private theorem nfBelow_of_repr_lt {r e : ONote} (hr : ONote.NF r)
    (hlt : r.repr < ω ^ e.repr) : ONote.NFBelow r e.repr := by
  cases r with
  | zero => exact ONote.NFBelow.zero
  | oadd re rn rt =>
    have hre_lt : re.repr < e.repr := by
      have h1 : ω ^ re.repr ≤ (ONote.oadd re rn rt).repr := ONote.omega0_le_oadd re rn rt
      exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).1 (h1.trans_lt hlt)
    exact ONote.NFBelow.oadd hr.fst hr.snd' hre_lt

open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon in
theorem codeToONote_spec : ∀ c : Code, c.Good → less c (.eps .zero) = true →
    ONote.NF (codeToONote c) ∧ (codeToONote c).repr = eval c
  | .zero, _, _ => ⟨ONote.NF.zero, rfl⟩
  | .eps i, _, hlt => by
    simp only [less] at hlt
    rw [EffectiveSelfIndexedEpsilonOrder.less_zero_right] at hlt
    exact Bool.noConfusion hlt
  | .node e n r, hc, hlt => by
    obtain ⟨he, hr, hn, hr_lt, _⟩ := hc
    have he_lt : less e (.eps .zero) = true := by simpa [less] using hlt
    have he_eval_lt : eval e < eval (.eps .zero) :=
      (semantic_lt_and_eq e (.eps .zero) he (by simp [Code.Good])).1.1 he_lt
    have heps_fix : ω ^ eval (.eps .zero) = eval (.eps .zero) :=
      (power_spec (by simp [Code.Good] : Code.Good (.eps .zero))).2.symm
    have hr_eval_lt : eval r < eval (.eps .zero) := by
      calc eval r < ω ^ eval e := hr_lt
        _ < ω ^ eval (.eps .zero) :=
            (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 he_eval_lt
        _ = eval (.eps .zero) := heps_fix
    have hr_lt_eps : less r (.eps .zero) = true :=
      (semantic_lt_and_eq r (.eps .zero) hr (by simp [Code.Good])).1.2 hr_eval_lt
    have ihE := codeToONote_spec e he he_lt
    have ihR := codeToONote_spec r hr hr_lt_eps
    simp only [codeToONote, dif_pos hn]
    refine ⟨ONote.NF.oadd ihE.1 ⟨n, hn⟩ (nfBelow_of_repr_lt ihR.1 (by rwa [ihR.2, ihE.2])), ?_⟩
    simp [ONote.repr, eval, ihE.2, ihR.2]

open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon in
/-- Computable `encodeMatrix 2` compiler for every `EffectiveSelfIndexedEpsilon.Code` below `ε₀`. -/
def compileCodeLtEps0 (c : Code) : ℕ :=
  compileONote (codeToONote c)

open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon in
theorem compileCodeLtEps0_pattern {c : Code} (hv : valid c = true)
    (hlt : less c (.eps .zero) = true) : pattern 2 (compileCodeLtEps0 c) := by
  have hspec := codeToONote_spec c ((valid_iff c).1 hv) hlt
  exact compileONote_pattern ⟨codeToONote c, hspec.1⟩

open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon in
theorem compileCodeLtEps0_canonicalValue {c : Code} (hv : valid c = true)
    (hlt : less c (.eps .zero) = true) :
    canonicalValue 2 (compileCodeLtEps0 c) = lhVal (eval c) := by
  have hspec := codeToONote_spec c ((valid_iff c).1 hv) hlt
  have h := compileONote_canonicalValue ⟨codeToONote c, hspec.1⟩
  simpa [compileCodeLtEps0, NONote.repr, hspec.2] using h

open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon in
theorem compileCodeLtEps0_valueIndex {c : Code} (hv : valid c = true)
    (hlt : less c (.eps .zero) = true) :
    valueIndex ⟨canonicalValue 2 (compileCodeLtEps0 c),
      ⟨compileCodeLtEps0 c, compileCodeLtEps0_pattern hv hlt, rfl⟩⟩ = eval c := by
  have hspec := codeToONote_spec c ((valid_iff c).1 hv) hlt
  have h := compileONote_valueIndex ⟨codeToONote c, hspec.1⟩
  simpa [compileCodeLtEps0, NONote.repr, hspec.2] using h

open LogicUnity.CrossRepo.EffectiveSelfIndexedEpsilon in
theorem compileCodeLtEps0_less_iff {c₁ c₂ : Code}
    (hv₁ : valid c₁ = true) (hlt₁ : less c₁ (.eps .zero) = true)
    (hv₂ : valid c₂ = true) (hlt₂ : less c₂ (.eps .zero) = true) :
    less c₁ c₂ = true ↔
      canonicalValue 2 (compileCodeLtEps0 c₁) < canonicalValue 2 (compileCodeLtEps0 c₂) := by
  have h1 := codeToONote_spec c₁ ((valid_iff c₁).1 hv₁) hlt₁
  have h2 := codeToONote_spec c₂ ((valid_iff c₂).1 hv₂) hlt₂
  rw [(semantic_lt_and_eq c₁ c₂ ((valid_iff c₁).1 hv₁) ((valid_iff c₂).1 hv₂)).1,
    ← h1.2, ← h2.2]
  exact compileONote_lt_iff ⟨codeToONote c₁, h1.1⟩ ⟨codeToONote c₂, h2.1⟩

/-! ### 6. Concrete `R1Calculator` `by decide` checks below `ε₀` and axiom audit -/

private def note0 : ONote := .zero
private def note1 : ONote := .oadd .zero 1 .zero
private def noteOmega : ONote := .oadd note1 1 .zero
private def noteOmegaPlus1 : ONote := .oadd note1 1 note1
private def noteOmega2 : ONote := .oadd (.oadd .zero 2 .zero) 1 .zero
private def noteOmegaOmega : ONote := .oadd noteOmega 1 .zero
private def noteOmegaOmegaPlus1 : ONote := .oadd noteOmegaPlus1 1 .zero
private def noteOmegaOmega2 : ONote := .oadd noteOmega2 1 .zero

/-- Concrete `R1Calculator.principalSum` / `endpoint` / `intervalCheck` verification (`by decide`)
matching `lhVal_eq_principalSum` and `compileONote_canonicalValue` at representative towers `< ε₀`. -/
theorem r1calc_checks_below_eps0 :
    R1Calculator.principalSum note0 = .zero ∧
    R1Calculator.principalSum note1 = note1 ∧
    R1Calculator.principalSum noteOmega = .oadd note1 1 note1 ∧
    R1Calculator.principalSum noteOmegaPlus1 = .oadd note1 1 (.oadd .zero 2 .zero) ∧
    R1Calculator.principalSum noteOmega2 = .oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero) ∧
    R1Calculator.principalSum noteOmegaOmega =
      .oadd noteOmega 1 (.oadd note1 1 note1) ∧
    R1Calculator.principalSum noteOmegaOmegaPlus1 =
      .oadd noteOmegaPlus1 1 (.oadd note1 1 (.oadd .zero 2 .zero)) ∧
    R1Calculator.principalSum noteOmegaOmega2 =
      .oadd noteOmega2 1 (.oadd (.oadd .zero 2 .zero) 1 (.oadd .zero 2 .zero)) ∧
    R1Calculator.endpoint noteOmega = .oadd note1 1 note1 ∧
    R1Calculator.endpoint noteOmegaOmega =
      .oadd noteOmega 1 (.oadd note1 1 note1) ∧
    R1Calculator.intervalCheck ⟨noteOmega, by decide⟩ ⟨.oadd note1 1 note1, by decide⟩ = true ∧
    R1Calculator.intervalCheck ⟨noteOmegaOmega, by decide⟩
      ⟨.oadd noteOmega 1 (.oadd note1 1 note1), by decide⟩ = true := by
  decide

/-- Concrete `compileONote` vertex-count (`size`) checks on representative towers below `ε₀`. -/
theorem compileONote_size_checks :
    size (compileONote note0) = 1 ∧
    size (compileONote note1) = 2 ∧
    size (compileONote noteOmega) = 2 ∧
    size (compileONote noteOmegaPlus1) = 3 ∧
    size (compileONote noteOmega2) = 3 ∧
    size (compileONote noteOmegaOmega) = 3 ∧
    size (compileONote noteOmegaOmegaPlus1) = 4 ∧
    size (compileONote noteOmegaOmega2) = 4 := by
  simp only [note0, note1, noteOmega, noteOmegaPlus1, noteOmega2,
    noteOmegaOmega, noteOmegaOmegaPlus1, noteOmegaOmega2,
    compileONote_zero, compileONote_nat, compileONote_oadd_zero,
    compileONote_oadd_nat,
    predOne, PNat.val_ofNat, Nat.lt_irrefl, ↓reduceDIte, Nat.one_lt_ofNat,
    serialCat_size, serialRep, wrapCode_size, tailCode_size, pointCode_size]
  decide

#print axioms lhVal_eq_principalSum
#print axioms kappaVal_opow
#print axioms wrapCode_canonicalValue
#print axioms wrapCode_valueIndex
#print axioms compileONote_pattern
#print axioms compileONote_canonicalValue
#print axioms compileONote_valueIndex
#print axioms compileONote_lt_iff
#print axioms compileCodeLtEps0_pattern
#print axioms compileCodeLtEps0_canonicalValue
#print axioms compileCodeLtEps0_valueIndex
#print axioms compileCodeLtEps0_less_iff
#print axioms r1calc_checks_below_eps0
#print axioms compileONote_size_checks

end LogicUnity.CrossRepo.UnitNotationCompilerPowOmega
