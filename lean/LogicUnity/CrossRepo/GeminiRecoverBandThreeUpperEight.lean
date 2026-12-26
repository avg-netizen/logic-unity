import LogicUnity.CrossRepo.GeminiRecoverMuBandEight
import LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven

/-!
# RECOVER: Exact Stage-8 `[μ₄, γ 4)` Threshold Laws and Unconditional `[μ₃, γ 4)` Atlas Rigidity

Advances Row 12 of `BLOCKED-OPUS56.md` (Queue target `RECOVER`) at stage `n = 8` (`256` numerals,
ceiling `γ 8`), unconditionally across all limit ranks `o, o'` and all unrelated strong movers
`z : Self ho`, `z' : Self ho'` (no `Leveled` assumption, no `native_decide`, no `sorry`):

1. **Landmark Chain `γ 3 < μ₄ < μ₃ < μ₂ < γ 4`** (`mu2`, `act_num_one_mu`,
   `mu3_lt_mu2`, `mu2_lt_gamma_four`, `act_num_twelve_mu3`, `act_num_two_mu3`):
   With `μ₄ = 3(μ)`, `μ₃ = 2(μ) = mu (num 3)`, `μ₂ = 1(μ) = mu (num 2)`, we establish the strict
   chain `γ 3 < μ₄ < μ₃ < μ₂ < γ 4`, together with `12(μ₃) = 2(μ₃) = 14(μ) ∈ (γ 7, γ 8)`,
   `γ 8 ≤ 3(μ₃)`, and `γ 8 ≤ 12(μ₂), 2(μ₂)`.
2. **Complete Stage-8 Live/Dead Threshold Classification on `[μ₄, γ 4)`** (all `256` numerals):
   - `16 ∣ m`: `m(x) = x < γ 4 < γ 8`.
   - `m = 15`: `γ 7 < 15(x) < 14(μ) = 12(μ₃) < γ 8` for all `x ∈ [μ₄, γ 4)`.
   - `m ∈ {2, 12}` (`act_num_two_lt_gamma_eight_iff`, `act_num_twelve_lt_gamma_eight_iff`):
     `m(x) < γ 8 ↔ x < μ₂`.
   - `m ∈ {3, 19, 28, 35, 44, 51, 60, 67, 76, 131, 140, 195, 204}`:
     `m(x) < γ 8 ↔ x < μ₃` (with `3(x), 12(x) < γ 6` for `x < μ₃`).
   - All other `224` numerals (`dead_mu4_eight`): `γ 8 ≤ m(x)` for all `x ∈ [μ₄, γ 4)`.
3. **Unconditional Stage-8 `[μ₃, γ 4)` Atlas Rigidity** (`upperMu3Band8Atlas_eq_canonical`,
   `canonicalUpperMu3Band8Atlas_card`, `upperMu3Band8Atlas_eq`,
   `separating_not_in_mu3_gamma4_stage_eight`):
   On `[μ₃, γ 4)`, `sig z 8 x` takes exactly three mover- and rank-independent canonical values
   (`R9a` on `[μ₃, μ₂) ∩ range(num 2)`, `R9b` on `[μ₃, μ₂) \ range(num 2)`, `R10` on `[μ₂, γ 4)`),
   so `UpperMu3Band8Atlas z = UpperMu3Band8Atlas z'` and no `x ∈ [μ₃, γ 4)` can separate
   `Atlas z 8` from `Atlas z' 8`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables
open AppDyadicCritical hiding sig
open RoadRecover DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas DotRecoverFullOrbitAgeIff
open GeminiRecoverUnrelatedMovers2 hiding Letters Signature sig output Atlas
open GeminiRecoverAtlasBridge
open GeminiRecoverMuBandEight hiding act_sup_of_strict_sup act_mu_eq_mu_app
open GeminiRecoverBandThreeSeven hiding act_sup_of_strict_sup act_mu_eq_mu_app
open scoped Classical

universe u v

/-! ## Section 1. Kernel-Verified 8th Laver Table `A_8` (`N = 256`) and Realization Helpers -/

section VerifiedA8

private inductive BTree (α : Type) where
  | leaf : BTree α
  | node : α → BTree α → BTree α → BTree α
  deriving Inhabited

private def BTree.get {α : Type} [Inhabited α] : BTree α → ℕ → α
  | .leaf, _ => default
  | .node v l r, n =>
    if n == 0 then v
    else if n % 2 == 0 then l.get (n / 2)
    else r.get (n / 2)

private def allRange (lo count : ℕ) (f : ℕ → Bool) : Bool :=
  match count with
  | 0 => true
  | k + 1 => f lo && allRange (lo + 1) k f

private theorem allRange_spec {lo count : ℕ} {f : ℕ → Bool}
    (h : allRange lo count f = true) :
    ∀ x, lo ≤ x → x < lo + count → f x = true := by
  induction count generalizing lo with
  | zero => intro x h1 h2; omega
  | succ k ih =>
    simp only [allRange, Bool.and_eq_true] at h
    intro x h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih h.2 x (by omega) (by omega)

private def checkRow (N : ℕ) (lookup : ℕ → ℕ → ℕ) (a : ℕ) (rp : BTree ℕ × ℕ) : Bool :=
  let row := rp.1
  let p := rp.2
  decide (0 < p ∧ p ≤ N) &&
  (row.get 0 == a + 1) &&
  (row.get (p - 1) == N) &&
  allRange 0 (p - 1) (fun k =>
    let v := row.get k
    decide (a < v ∧ v < N) && (row.get (k + 1) == lookup v (a + 1)))

private theorem checkRow_spec {N a : ℕ} {lookup : ℕ → ℕ → ℕ} {row : BTree ℕ} {p : ℕ}
    (ha : 0 < a) (haN : a < N)
    (hchk : checkRow N lookup a (row, p) = true)
    (hlookup : ∀ v, a < v → v < N → lookup v (a + 1) = value N v (a + 1)) :
    0 < p ∧ ∀ b, 1 ≤ b → b ≤ N → row.get ((b - 1) % p) = value N a b := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hp0, _⟩, h0⟩, hlast⟩, hstep⟩
  refine ⟨hp0, ?_⟩
  intro b hb1 hbN
  induction b with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_self, Nat.zero_mod]
      rw [h0, (value_source N).first ha haN]
    | succ k =>
      rw [(value_source N).next ha haN (by omega) (by omega), ← ih (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      set r := k % p
      have hr_lt : r < p := Nat.mod_lt k hp0
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hr_lt) with hr1_lt | hr1_eq
      · have hmod : (k + 1) % p = r + 1 := by
          have hdiv := Nat.div_add_mod k p
          have hk : k + 1 = (r + 1) + p * (k / p) := by omega
          rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1_lt]
        have hs := allRange_spec hstep r (by omega) (by omega)
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
        rw [hmod, hs.2, hlookup (row.get r) hs.1.1 hs.1.2]
      · have hr_eq : r = p - 1 := by omega
        have hmod : (k + 1) % p = 0 := by
          have hdiv := Nat.div_add_mod k p
          have hk : k + 1 = p * (k / p + 1) := by
            rw [Nat.mul_add, Nat.mul_one]; omega
          rw [hk, Nat.mul_mod_right]
        rw [hmod, hr_eq, hlast, (value_source N).top (by omega) (by omega), h0]

private def tblLookup (N : ℕ) (t : BTree (BTree ℕ × ℕ)) (a b : ℕ) : ℕ :=
  if a == N then b
  else
    let rp := t.get a
    if rp.2 == 0 then 0
    else rp.1.get ((b - 1) % rp.2)

private def checkTable (N lo : ℕ) (t : BTree (BTree ℕ × ℕ)) : Bool :=
  allRange lo (N - lo) (fun a => checkRow N (tblLookup N t) a (t.get a))

private theorem checkTable_spec {N lo : ℕ} {t : BTree (BTree ℕ × ℕ)} (hlo : 0 < lo)
    (hchk : checkTable N lo t = true) :
    ∀ a, lo ≤ a → a < N → ∀ b, 1 ≤ b → b ≤ N → tblLookup N t a b = value N a b := by
  suffices h : ∀ d a, N - a = d → lo ≤ a → a < N →
      ∀ b, 1 ≤ b → b ≤ N → tblLookup N t a b = value N a b from
    fun a h1 h2 => h (N - a) a rfl h1 h2
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a hd h1 h2
    have hrow : checkRow N (tblLookup N t) a (t.get a) = true :=
      allRange_spec hchk a h1 (by omega)
    have hspec := checkRow_spec (by omega) h2 hrow (fun v hv1 hv2 =>
      ih (N - v) (by omega) v rfl (by omega) hv2 (a + 1) (by omega) (by omega))
    intro b hb1 hbN
    unfold tblLookup
    have hne : (a == N) = false := beq_false_of_ne (by omega)
    have hpne : ((t.get a).2 == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, hpne, Bool.false_eq_true, ↓reduceIte]
    exact hspec.2 b hb1 hbN

private def a8Tbl : BTree (BTree ℕ × ℕ) :=
  (.node default (.node default (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 129 (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node 193 .leaf .leaf)) (.node 161 .leaf (.node 225 .leaf .leaf))) (.node 145 (.node default .leaf (.node 209 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf)))) (.node 137 (.node default (.node default .leaf (.node 201 .leaf .leaf)) (.node 169 .leaf (.node 233 .leaf .leaf))) (.node 153 (.node default .leaf (.node 217 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf))))) (.node 133 (.node default (.node default (.node default .leaf (.node 197 .leaf .leaf)) (.node 165 .leaf (.node 229 .leaf .leaf))) (.node 149 (.node default .leaf (.node 213 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf)))) (.node 141 (.node default (.node default .leaf (.node 205 .leaf .leaf)) (.node 173 .leaf (.node 237 .leaf .leaf))) (.node 157 (.node default .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf)))))) (.node 131 (.node default (.node default (.node default (.node default .leaf (.node 195 .leaf .leaf)) (.node 163 .leaf (.node 227 .leaf .leaf))) (.node 147 (.node default .leaf (.node 211 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf)))) (.node 139 (.node default (.node default .leaf (.node 203 .leaf .leaf)) (.node 171 .leaf (.node 235 .leaf .leaf))) (.node 155 (.node default .leaf (.node 219 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf))))) (.node 135 (.node default (.node default (.node default .leaf (.node 199 .leaf .leaf)) (.node 167 .leaf (.node 231 .leaf .leaf))) (.node 151 (.node default .leaf (.node 215 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf)))) (.node 143 (.node default (.node default .leaf (.node 207 .leaf .leaf)) (.node 175 .leaf (.node 239 .leaf .leaf))) (.node 159 (.node default .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf))))))) (.node 130 (.node default (.node default (.node default (.node default (.node default .leaf (.node 194 .leaf .leaf)) (.node 162 .leaf (.node 226 .leaf .leaf))) (.node 146 (.node default .leaf (.node 210 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf)))) (.node 138 (.node default (.node default .leaf (.node 202 .leaf .leaf)) (.node 170 .leaf (.node 234 .leaf .leaf))) (.node 154 (.node default .leaf (.node 218 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf))))) (.node 134 (.node default (.node default (.node default .leaf (.node 198 .leaf .leaf)) (.node 166 .leaf (.node 230 .leaf .leaf))) (.node 150 (.node default .leaf (.node 214 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf)))) (.node 142 (.node default (.node default .leaf (.node 206 .leaf .leaf)) (.node 174 .leaf (.node 238 .leaf .leaf))) (.node 158 (.node default .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf)))))) (.node 132 (.node default (.node default (.node default (.node default .leaf (.node 196 .leaf .leaf)) (.node 164 .leaf (.node 228 .leaf .leaf))) (.node 148 (.node default .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf)))) (.node 140 (.node default (.node default .leaf (.node 204 .leaf .leaf)) (.node 172 .leaf (.node 236 .leaf .leaf))) (.node 156 (.node default .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf))))) (.node 136 (.node default (.node default (.node default .leaf (.node 200 .leaf .leaf)) (.node 168 .leaf (.node 232 .leaf .leaf))) (.node 152 (.node default .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf)))) (.node 144 (.node default (.node default .leaf (.node 208 .leaf .leaf)) (.node 176 .leaf (.node 240 .leaf .leaf))) (.node 160 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))))))), 128) .leaf .leaf)) (.node ((.node 65 (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node 193 .leaf .leaf)) (.node 97 .leaf (.node 225 .leaf .leaf))) (.node 81 (.node default .leaf (.node 209 .leaf .leaf)) (.node 113 .leaf (.node 241 .leaf .leaf)))) (.node 73 (.node default (.node default .leaf (.node 201 .leaf .leaf)) (.node 105 .leaf (.node 233 .leaf .leaf))) (.node 89 (.node default .leaf (.node 217 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf))))) (.node 69 (.node default (.node default (.node default .leaf (.node 197 .leaf .leaf)) (.node 101 .leaf (.node 229 .leaf .leaf))) (.node 85 (.node default .leaf (.node 213 .leaf .leaf)) (.node 117 .leaf (.node 245 .leaf .leaf)))) (.node 77 (.node default (.node default .leaf (.node 205 .leaf .leaf)) (.node 109 .leaf (.node 237 .leaf .leaf))) (.node 93 (.node default .leaf (.node 221 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf)))))) (.node 67 (.node default (.node default (.node default (.node default .leaf (.node 195 .leaf .leaf)) (.node 99 .leaf (.node 227 .leaf .leaf))) (.node 83 (.node default .leaf (.node 211 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf)))) (.node 75 (.node default (.node default .leaf (.node 203 .leaf .leaf)) (.node 107 .leaf (.node 235 .leaf .leaf))) (.node 91 (.node default .leaf (.node 219 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf))))) (.node 71 (.node default (.node default (.node default .leaf (.node 199 .leaf .leaf)) (.node 103 .leaf (.node 231 .leaf .leaf))) (.node 87 (.node default .leaf (.node 215 .leaf .leaf)) (.node 119 .leaf (.node 247 .leaf .leaf)))) (.node 79 (.node default (.node default .leaf (.node 207 .leaf .leaf)) (.node 111 .leaf (.node 239 .leaf .leaf))) (.node 95 (.node default .leaf (.node 223 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf))))))) (.node 66 (.node default (.node default (.node default (.node default (.node default .leaf (.node 194 .leaf .leaf)) (.node 98 .leaf (.node 226 .leaf .leaf))) (.node 82 (.node default .leaf (.node 210 .leaf .leaf)) (.node 114 .leaf (.node 242 .leaf .leaf)))) (.node 74 (.node default (.node default .leaf (.node 202 .leaf .leaf)) (.node 106 .leaf (.node 234 .leaf .leaf))) (.node 90 (.node default .leaf (.node 218 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf))))) (.node 70 (.node default (.node default (.node default .leaf (.node 198 .leaf .leaf)) (.node 102 .leaf (.node 230 .leaf .leaf))) (.node 86 (.node default .leaf (.node 214 .leaf .leaf)) (.node 118 .leaf (.node 246 .leaf .leaf)))) (.node 78 (.node default (.node default .leaf (.node 206 .leaf .leaf)) (.node 110 .leaf (.node 238 .leaf .leaf))) (.node 94 (.node default .leaf (.node 222 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf)))))) (.node 68 (.node default (.node default (.node default (.node default .leaf (.node 196 .leaf .leaf)) (.node 100 .leaf (.node 228 .leaf .leaf))) (.node 84 (.node default .leaf (.node 212 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf)))) (.node 76 (.node default (.node default .leaf (.node 204 .leaf .leaf)) (.node 108 .leaf (.node 236 .leaf .leaf))) (.node 92 (.node default .leaf (.node 220 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf))))) (.node 72 (.node default (.node default (.node default .leaf (.node 200 .leaf .leaf)) (.node 104 .leaf (.node 232 .leaf .leaf))) (.node 88 (.node default .leaf (.node 216 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf)))) (.node 80 (.node default (.node default .leaf (.node 208 .leaf .leaf)) (.node 112 .leaf (.node 240 .leaf .leaf))) (.node 96 (.node default .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))))))), 128) .leaf (.node ((.node 193 (.node default (.node default (.node default (.node default (.node default .leaf (.node 225 .leaf .leaf)) (.node 209 .leaf (.node 241 .leaf .leaf))) (.node 201 (.node default .leaf (.node 233 .leaf .leaf)) (.node 217 .leaf (.node 249 .leaf .leaf)))) (.node 197 (.node default (.node default .leaf (.node 229 .leaf .leaf)) (.node 213 .leaf (.node 245 .leaf .leaf))) (.node 205 (.node default .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))))) (.node 195 (.node default (.node default (.node default .leaf (.node 227 .leaf .leaf)) (.node 211 .leaf (.node 243 .leaf .leaf))) (.node 203 (.node default .leaf (.node 235 .leaf .leaf)) (.node 219 .leaf (.node 251 .leaf .leaf)))) (.node 199 (.node default (.node default .leaf (.node 231 .leaf .leaf)) (.node 215 .leaf (.node 247 .leaf .leaf))) (.node 207 (.node default .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))))) (.node 194 (.node default (.node default (.node default (.node default .leaf (.node 226 .leaf .leaf)) (.node 210 .leaf (.node 242 .leaf .leaf))) (.node 202 (.node default .leaf (.node 234 .leaf .leaf)) (.node 218 .leaf (.node 250 .leaf .leaf)))) (.node 198 (.node default (.node default .leaf (.node 230 .leaf .leaf)) (.node 214 .leaf (.node 246 .leaf .leaf))) (.node 206 (.node default .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))))) (.node 196 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 204 (.node default .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 200 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf .leaf))) (.node ((.node 33 (.node default (.node default (.node default (.node default (.node default .leaf (.node 225 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf))) (.node 41 (.node default .leaf (.node 233 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf)))) (.node 37 (.node default (.node default .leaf (.node 229 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf))) (.node 45 (.node default .leaf (.node 237 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))))) (.node 35 (.node default (.node default (.node default .leaf (.node 227 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 43 (.node default .leaf (.node 235 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf)))) (.node 39 (.node default (.node default .leaf (.node 231 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf))) (.node 47 (.node default .leaf (.node 239 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))))) (.node 34 (.node default (.node default (.node default (.node default .leaf (.node 226 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf))) (.node 42 (.node default .leaf (.node 234 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf)))) (.node 38 (.node default (.node default .leaf (.node 230 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf))) (.node 46 (.node default .leaf (.node 238 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))))) (.node 36 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 44 (.node default .leaf (.node 236 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 40 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 48 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))))), 64) (.node default .leaf (.node ((.node 161 (.node default (.node default (.node default (.node default (.node default .leaf (.node 225 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf))) (.node 169 (.node default .leaf (.node 233 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf)))) (.node 165 (.node default (.node default .leaf (.node 229 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf))) (.node 173 (.node default .leaf (.node 237 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))))) (.node 163 (.node default (.node default (.node default .leaf (.node 227 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 171 (.node default .leaf (.node 235 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf)))) (.node 167 (.node default (.node default .leaf (.node 231 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf))) (.node 175 (.node default .leaf (.node 239 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))))) (.node 162 (.node default (.node default (.node default (.node default .leaf (.node 226 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf))) (.node 170 (.node default .leaf (.node 234 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf)))) (.node 166 (.node default (.node default .leaf (.node 230 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf))) (.node 174 (.node default .leaf (.node 238 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))))) (.node 164 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 172 (.node default .leaf (.node 236 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 168 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 176 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf .leaf)) (.node ((.node 97 (.node default (.node default (.node default (.node default (.node default .leaf (.node 225 .leaf .leaf)) (.node 113 .leaf (.node 241 .leaf .leaf))) (.node 105 (.node default .leaf (.node 233 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf)))) (.node 101 (.node default (.node default .leaf (.node 229 .leaf .leaf)) (.node 117 .leaf (.node 245 .leaf .leaf))) (.node 109 (.node default .leaf (.node 237 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))))) (.node 99 (.node default (.node default (.node default .leaf (.node 227 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf))) (.node 107 (.node default .leaf (.node 235 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf)))) (.node 103 (.node default (.node default .leaf (.node 231 .leaf .leaf)) (.node 119 .leaf (.node 247 .leaf .leaf))) (.node 111 (.node default .leaf (.node 239 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))))) (.node 98 (.node default (.node default (.node default (.node default .leaf (.node 226 .leaf .leaf)) (.node 114 .leaf (.node 242 .leaf .leaf))) (.node 106 (.node default .leaf (.node 234 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf)))) (.node 102 (.node default (.node default .leaf (.node 230 .leaf .leaf)) (.node 118 .leaf (.node 246 .leaf .leaf))) (.node 110 (.node default .leaf (.node 238 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))))) (.node 100 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 108 (.node default .leaf (.node 236 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 104 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 112 (.node default .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf (.node ((.node 225 (.node default (.node default (.node default (.node default .leaf (.node 241 .leaf .leaf)) (.node 233 .leaf (.node 249 .leaf .leaf))) (.node 229 (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf)))) (.node 227 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 235 .leaf (.node 251 .leaf .leaf))) (.node 231 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf))))) (.node 226 (.node default (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 234 .leaf (.node 250 .leaf .leaf))) (.node 230 (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf)))) (.node 228 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 236 .leaf (.node 252 .leaf .leaf))) (.node 232 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))))), 32) .leaf .leaf)))) (.node ((.node 17 (.node default (.node default (.node default (.node default (.node default .leaf (.node 209 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf))) (.node 25 (.node default .leaf (.node 217 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf)))) (.node 21 (.node default (.node default .leaf (.node 213 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf))) (.node 29 (.node default .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))))) (.node 19 (.node default (.node default (.node default .leaf (.node 211 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 27 (.node default .leaf (.node 219 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf)))) (.node 23 (.node default (.node default .leaf (.node 215 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf))) (.node 31 (.node default .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))))) (.node 18 (.node default (.node default (.node default (.node default .leaf (.node 210 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf))) (.node 26 (.node default .leaf (.node 218 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf)))) (.node 22 (.node default (.node default .leaf (.node 214 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf))) (.node 30 (.node default .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))))) (.node 20 (.node default (.node default (.node default .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 28 (.node default .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 24 (.node default (.node default .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 32 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))))), 64) (.node default (.node default .leaf (.node ((.node 145 (.node default (.node default (.node default (.node default (.node default .leaf (.node 209 .leaf .leaf)) (.node 177 .leaf (.node 241 .leaf .leaf))) (.node 153 (.node default .leaf (.node 217 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf)))) (.node 149 (.node default (.node default .leaf (.node 213 .leaf .leaf)) (.node 181 .leaf (.node 245 .leaf .leaf))) (.node 157 (.node default .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))))) (.node 147 (.node default (.node default (.node default .leaf (.node 211 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 155 (.node default .leaf (.node 219 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf)))) (.node 151 (.node default (.node default .leaf (.node 215 .leaf .leaf)) (.node 183 .leaf (.node 247 .leaf .leaf))) (.node 159 (.node default .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))))) (.node 146 (.node default (.node default (.node default (.node default .leaf (.node 210 .leaf .leaf)) (.node 178 .leaf (.node 242 .leaf .leaf))) (.node 154 (.node default .leaf (.node 218 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf)))) (.node 150 (.node default (.node default .leaf (.node 214 .leaf .leaf)) (.node 182 .leaf (.node 246 .leaf .leaf))) (.node 158 (.node default .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))))) (.node 148 (.node default (.node default (.node default .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 156 (.node default .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 152 (.node default (.node default .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 160 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf .leaf)) (.node ((.node 81 (.node default (.node default (.node default (.node default (.node default .leaf (.node 209 .leaf .leaf)) (.node 113 .leaf (.node 241 .leaf .leaf))) (.node 89 (.node default .leaf (.node 217 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf)))) (.node 85 (.node default (.node default .leaf (.node 213 .leaf .leaf)) (.node 117 .leaf (.node 245 .leaf .leaf))) (.node 93 (.node default .leaf (.node 221 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))))) (.node 83 (.node default (.node default (.node default .leaf (.node 211 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf))) (.node 91 (.node default .leaf (.node 219 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf)))) (.node 87 (.node default (.node default .leaf (.node 215 .leaf .leaf)) (.node 119 .leaf (.node 247 .leaf .leaf))) (.node 95 (.node default .leaf (.node 223 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))))) (.node 82 (.node default (.node default (.node default (.node default .leaf (.node 210 .leaf .leaf)) (.node 114 .leaf (.node 242 .leaf .leaf))) (.node 90 (.node default .leaf (.node 218 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf)))) (.node 86 (.node default (.node default .leaf (.node 214 .leaf .leaf)) (.node 118 .leaf (.node 246 .leaf .leaf))) (.node 94 (.node default .leaf (.node 222 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))))) (.node 84 (.node default (.node default (.node default .leaf (.node 212 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 92 (.node default .leaf (.node 220 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 88 (.node default (.node default .leaf (.node 216 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 96 (.node default .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))))), 64) .leaf (.node ((.node 209 (.node default (.node default (.node default (.node default .leaf (.node 241 .leaf .leaf)) (.node 217 .leaf (.node 249 .leaf .leaf))) (.node 213 (.node default .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf)))) (.node 211 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 219 .leaf (.node 251 .leaf .leaf))) (.node 215 (.node default .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf))))) (.node 210 (.node default (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 218 .leaf (.node 250 .leaf .leaf))) (.node 214 (.node default .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf)))) (.node 212 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf))) (.node 216 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))))), 32) .leaf .leaf))) (.node ((.node 49 (.node default (.node default (.node default (.node default (.node default .leaf (.node 177 .leaf .leaf)) (.node 113 .leaf (.node 241 .leaf .leaf))) (.node 57 (.node default .leaf (.node 185 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf)))) (.node 53 (.node default (.node default .leaf (.node 181 .leaf .leaf)) (.node 117 .leaf (.node 245 .leaf .leaf))) (.node 61 (.node default .leaf (.node 189 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))))) (.node 51 (.node default (.node default (.node default .leaf (.node 179 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf))) (.node 59 (.node default .leaf (.node 187 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf)))) (.node 55 (.node default (.node default .leaf (.node 183 .leaf .leaf)) (.node 119 .leaf (.node 247 .leaf .leaf))) (.node 63 (.node default .leaf (.node 191 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))))) (.node 50 (.node default (.node default (.node default (.node default .leaf (.node 178 .leaf .leaf)) (.node 114 .leaf (.node 242 .leaf .leaf))) (.node 58 (.node default .leaf (.node 186 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf)))) (.node 54 (.node default (.node default .leaf (.node 182 .leaf .leaf)) (.node 118 .leaf (.node 246 .leaf .leaf))) (.node 62 (.node default .leaf (.node 190 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))))) (.node 52 (.node default (.node default (.node default .leaf (.node 180 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 60 (.node default .leaf (.node 188 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 56 (.node default (.node default .leaf (.node 184 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 64 (.node default .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))))), 64) (.node default .leaf (.node ((.node 177 (.node default (.node default (.node default (.node default .leaf (.node 241 .leaf .leaf)) (.node 185 .leaf (.node 249 .leaf .leaf))) (.node 181 (.node default .leaf (.node 245 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf)))) (.node 179 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 187 .leaf (.node 251 .leaf .leaf))) (.node 183 (.node default .leaf (.node 247 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf))))) (.node 178 (.node default (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 186 .leaf (.node 250 .leaf .leaf))) (.node 182 (.node default .leaf (.node 246 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf)))) (.node 180 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf))) (.node 184 (.node default .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))))), 32) .leaf .leaf)) (.node ((.node 113 (.node default (.node default (.node default (.node default .leaf (.node 241 .leaf .leaf)) (.node 121 .leaf (.node 249 .leaf .leaf))) (.node 117 (.node default .leaf (.node 245 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf)))) (.node 115 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 123 .leaf (.node 251 .leaf .leaf))) (.node 119 (.node default .leaf (.node 247 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf))))) (.node 114 (.node default (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 122 .leaf (.node 250 .leaf .leaf))) (.node 118 (.node default .leaf (.node 246 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf)))) (.node 116 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf))) (.node 120 (.node default .leaf (.node 248 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))))), 32) .leaf (.node ((.node 241 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 245 .leaf (.node 253 .leaf .leaf))) (.node 243 (.node default .leaf (.node 251 .leaf .leaf)) (.node 247 .leaf (.node 255 .leaf .leaf)))) (.node 242 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 246 .leaf (.node 254 .leaf .leaf))) (.node 244 (.node default .leaf (.node 252 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))))) (.node ((.node 9 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 11 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 10 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 12 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default (.node default .leaf (.node ((.node 137 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 139 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 138 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 140 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 73 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 75 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 74 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 76 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 201 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 203 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 202 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 204 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 41 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 43 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 42 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 44 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 169 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 171 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 170 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 172 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 105 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 107 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 106 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 108 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 233 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 235 (.node default .leaf (.node 251 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 234 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 236 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)))) (.node ((.node 25 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 27 (.node default .leaf (.node 251 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 26 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 28 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default .leaf (.node ((.node 153 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 155 (.node default .leaf (.node 251 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 154 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 156 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 89 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 91 (.node default .leaf (.node 251 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 90 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 92 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 217 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 219 (.node default .leaf (.node 251 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 218 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 220 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 57 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 59 (.node default .leaf (.node 251 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 58 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 60 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 185 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 187 (.node default .leaf (.node 251 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 186 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 188 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 121 (.node default (.node default (.node default .leaf (.node 249 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 123 (.node default .leaf (.node 251 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 122 (.node default (.node default .leaf (.node 250 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 124 (.node default .leaf (.node 252 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 249 (.node default (.node default .leaf (.node 253 .leaf .leaf)) (.node 251 .leaf (.node 255 .leaf .leaf))) (.node 250 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))))) (.node ((.node 5 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 7 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 6 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 8 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default (.node default (.node default .leaf (.node ((.node 133 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 135 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 134 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 136 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 69 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 71 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 70 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 72 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 197 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 199 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 198 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 200 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 37 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 39 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 38 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 40 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 165 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 167 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 166 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 168 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 101 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 103 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 102 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 104 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 229 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 237 .leaf (.node 253 .leaf .leaf))) (.node 231 (.node default .leaf (.node 247 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf)))) (.node 230 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 232 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)))) (.node ((.node 21 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 23 (.node default .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 22 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 24 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default .leaf (.node ((.node 149 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 151 (.node default .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 150 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 152 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 85 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 87 (.node default .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 86 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 88 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 213 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 215 (.node default .leaf (.node 247 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 214 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 216 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 53 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 55 (.node default .leaf (.node 247 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 54 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 56 (.node default .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 181 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 183 (.node default .leaf (.node 247 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 182 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 184 (.node default .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 117 (.node default (.node default (.node default .leaf (.node 245 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 119 (.node default .leaf (.node 247 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 118 (.node default (.node default .leaf (.node 246 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 120 (.node default .leaf (.node 248 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 245 (.node default (.node default .leaf (.node 253 .leaf .leaf)) (.node 247 .leaf (.node 255 .leaf .leaf))) (.node 246 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))))) (.node ((.node 13 (.node default (.node default (.node default .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 15 (.node default .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 14 (.node default (.node default .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default (.node default .leaf (.node ((.node 141 (.node default (.node default (.node default .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 143 (.node default .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 142 (.node default (.node default .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 77 (.node default (.node default (.node default .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 79 (.node default .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 78 (.node default (.node default .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 205 (.node default (.node default (.node default .leaf (.node 237 .leaf .leaf)) (.node 221 .leaf (.node 253 .leaf .leaf))) (.node 207 (.node default .leaf (.node 239 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf)))) (.node 206 (.node default (.node default .leaf (.node 238 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 45 (.node default (.node default (.node default .leaf (.node 237 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 47 (.node default .leaf (.node 239 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 46 (.node default (.node default .leaf (.node 238 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 48 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 173 (.node default (.node default (.node default .leaf (.node 237 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 175 (.node default .leaf (.node 239 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 174 (.node default (.node default .leaf (.node 238 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 176 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 109 (.node default (.node default (.node default .leaf (.node 237 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 111 (.node default .leaf (.node 239 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 110 (.node default (.node default .leaf (.node 238 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 112 (.node default .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 237 (.node default (.node default .leaf (.node 253 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf))) (.node 238 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 29 (.node default (.node default (.node default .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 31 (.node default .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 30 (.node default (.node default .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 32 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default .leaf (.node ((.node 157 (.node default (.node default (.node default .leaf (.node 221 .leaf .leaf)) (.node 189 .leaf (.node 253 .leaf .leaf))) (.node 159 (.node default .leaf (.node 223 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 158 (.node default (.node default .leaf (.node 222 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 160 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 93 (.node default (.node default (.node default .leaf (.node 221 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 95 (.node default .leaf (.node 223 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 94 (.node default (.node default .leaf (.node 222 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 96 (.node default .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 221 (.node default (.node default .leaf (.node 253 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf))) (.node 222 (.node default .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 61 (.node default (.node default (.node default .leaf (.node 189 .leaf .leaf)) (.node 125 .leaf (.node 253 .leaf .leaf))) (.node 63 (.node default .leaf (.node 191 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 62 (.node default (.node default .leaf (.node 190 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 64 (.node default .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 189 (.node default (.node default .leaf (.node 253 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf))) (.node 190 (.node default .leaf (.node 254 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 125 (.node default (.node default .leaf (.node 253 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf))) (.node 126 (.node default .leaf (.node 254 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 253 (.node default .leaf (.node 255 .leaf .leaf)) (.node 254 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))))) (.node ((.node 3 (.node default (.node default (.node default .leaf (.node 195 .leaf .leaf)) (.node 51 .leaf (.node 243 .leaf .leaf))) (.node 15 (.node default .leaf (.node 207 .leaf .leaf)) (.node 63 .leaf (.node 255 .leaf .leaf)))) (.node 12 (.node default (.node default .leaf (.node 204 .leaf .leaf)) (.node 60 .leaf (.node 252 .leaf .leaf))) (.node 48 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 131 (.node default (.node default (.node default .leaf (.node 195 .leaf .leaf)) (.node 179 .leaf (.node 243 .leaf .leaf))) (.node 143 (.node default .leaf (.node 207 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf)))) (.node 140 (.node default (.node default .leaf (.node 204 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf))) (.node 176 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 67 (.node default (.node default (.node default .leaf (.node 195 .leaf .leaf)) (.node 115 .leaf (.node 243 .leaf .leaf))) (.node 79 (.node default .leaf (.node 207 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf)))) (.node 76 (.node default (.node default .leaf (.node 204 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf))) (.node 112 (.node default .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 195 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 207 .leaf (.node 255 .leaf .leaf))) (.node 204 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 35 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 47 .leaf (.node 255 .leaf .leaf))) (.node 44 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) (.node default .leaf (.node ((.node 163 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 175 .leaf (.node 255 .leaf .leaf))) (.node 172 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 99 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 111 .leaf (.node 255 .leaf .leaf))) (.node 108 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 227 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 239 .leaf (.node 255 .leaf .leaf))) (.node 236 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 19 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 31 .leaf (.node 255 .leaf .leaf))) (.node 28 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) (.node default (.node default .leaf (.node ((.node 147 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 159 .leaf (.node 255 .leaf .leaf))) (.node 156 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 83 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 95 .leaf (.node 255 .leaf .leaf))) (.node 92 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 211 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 223 .leaf (.node 255 .leaf .leaf))) (.node 220 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 51 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 63 .leaf (.node 255 .leaf .leaf))) (.node 60 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) (.node default .leaf (.node ((.node 179 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 191 .leaf (.node 255 .leaf .leaf))) (.node 188 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 115 (.node default (.node default .leaf (.node 243 .leaf .leaf)) (.node 127 .leaf (.node 255 .leaf .leaf))) (.node 124 (.node default .leaf (.node 252 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 243 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 11 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default .leaf (.node ((.node 139 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 75 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 203 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 43 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 171 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 107 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 235 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 27 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 155 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 91 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 219 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 59 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 187 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 123 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 251 (.node default .leaf (.node 255 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))))) (.node ((.node 7 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default (.node default .leaf (.node ((.node 135 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 71 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 199 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 39 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 167 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 103 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 231 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 23 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 151 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 87 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 215 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 55 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 183 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 119 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 247 (.node default .leaf (.node 255 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 15 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default .leaf (.node ((.node 143 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 79 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 207 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 47 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 175 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 111 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 239 (.node default .leaf (.node 255 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 31 (.node default .leaf (.node 255 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 159 (.node default .leaf (.node 255 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 95 (.node default .leaf (.node 255 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 223 (.node default .leaf (.node 255 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 63 (.node default .leaf (.node 255 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 191 (.node default .leaf (.node 255 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 127 (.node default .leaf (.node 255 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 255 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf)))))))) (.node ((.node 2 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 14 .leaf (.node 254 .leaf .leaf))) (.node 12 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) (.node default (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 130 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 142 .leaf (.node 254 .leaf .leaf))) (.node 140 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 66 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 78 .leaf (.node 254 .leaf .leaf))) (.node 76 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 194 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 206 .leaf (.node 254 .leaf .leaf))) (.node 204 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 34 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 46 .leaf (.node 254 .leaf .leaf))) (.node 44 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) (.node default .leaf (.node ((.node 162 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 174 .leaf (.node 254 .leaf .leaf))) (.node 172 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 98 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 110 .leaf (.node 254 .leaf .leaf))) (.node 108 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 226 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 238 .leaf (.node 254 .leaf .leaf))) (.node 236 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 18 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 30 .leaf (.node 254 .leaf .leaf))) (.node 28 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) (.node default (.node default .leaf (.node ((.node 146 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 158 .leaf (.node 254 .leaf .leaf))) (.node 156 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 82 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 94 .leaf (.node 254 .leaf .leaf))) (.node 92 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 210 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 222 .leaf (.node 254 .leaf .leaf))) (.node 220 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 50 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 62 .leaf (.node 254 .leaf .leaf))) (.node 60 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) (.node default .leaf (.node ((.node 178 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 190 .leaf (.node 254 .leaf .leaf))) (.node 188 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 114 (.node default (.node default .leaf (.node 242 .leaf .leaf)) (.node 126 .leaf (.node 254 .leaf .leaf))) (.node 124 (.node default .leaf (.node 252 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 242 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 10 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default .leaf (.node ((.node 138 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 74 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 202 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 42 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 170 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 106 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 234 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 26 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 154 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 90 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 218 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 58 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 186 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 122 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 250 (.node default .leaf (.node 254 .leaf .leaf)) (.node 252 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))))) (.node ((.node 6 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default (.node default .leaf (.node ((.node 134 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 70 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 198 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 38 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 166 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 102 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 230 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 22 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 150 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 86 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 214 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 54 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 182 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 118 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 246 (.node default .leaf (.node 254 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 14 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default .leaf (.node ((.node 142 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 78 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 206 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 46 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 174 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 110 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 238 (.node default .leaf (.node 254 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 30 (.node default .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 158 (.node default .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 94 (.node default .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 222 (.node default .leaf (.node 254 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 62 (.node default .leaf (.node 254 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 190 (.node default .leaf (.node 254 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 126 (.node default .leaf (.node 254 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 254 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf))))))) (.node ((.node 4 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 12 (.node default .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 8 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default (.node default (.node default (.node default .leaf (.node ((.node 132 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 140 (.node default .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 136 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 68 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 76 (.node default .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 72 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 196 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 212 .leaf (.node 244 .leaf .leaf))) (.node 204 (.node default .leaf (.node 236 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf)))) (.node 200 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 216 .leaf (.node 248 .leaf .leaf))) (.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf))) (.node ((.node 36 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 44 (.node default .leaf (.node 236 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 40 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 48 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 164 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 172 (.node default .leaf (.node 236 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 168 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 176 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 100 (.node default (.node default (.node default .leaf (.node 228 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 108 (.node default .leaf (.node 236 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 104 (.node default (.node default .leaf (.node 232 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 112 (.node default .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 228 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 236 .leaf (.node 252 .leaf .leaf))) (.node 232 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)))) (.node ((.node 20 (.node default (.node default (.node default .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 28 (.node default .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 24 (.node default (.node default .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 32 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default .leaf (.node ((.node 148 (.node default (.node default (.node default .leaf (.node 212 .leaf .leaf)) (.node 180 .leaf (.node 244 .leaf .leaf))) (.node 156 (.node default .leaf (.node 220 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf)))) (.node 152 (.node default (.node default .leaf (.node 216 .leaf .leaf)) (.node 184 .leaf (.node 248 .leaf .leaf))) (.node 160 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))))), 16) .leaf .leaf)) (.node ((.node 84 (.node default (.node default (.node default .leaf (.node 212 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 92 (.node default .leaf (.node 220 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 88 (.node default (.node default .leaf (.node 216 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 96 (.node default .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) .leaf (.node ((.node 212 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 220 .leaf (.node 252 .leaf .leaf))) (.node 216 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf))) (.node ((.node 52 (.node default (.node default (.node default .leaf (.node 180 .leaf .leaf)) (.node 116 .leaf (.node 244 .leaf .leaf))) (.node 60 (.node default .leaf (.node 188 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf)))) (.node 56 (.node default (.node default .leaf (.node 184 .leaf .leaf)) (.node 120 .leaf (.node 248 .leaf .leaf))) (.node 64 (.node default .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) (.node default .leaf (.node ((.node 180 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 188 .leaf (.node 252 .leaf .leaf))) (.node 184 (.node default .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 116 (.node default (.node default .leaf (.node 244 .leaf .leaf)) (.node 124 .leaf (.node 252 .leaf .leaf))) (.node 120 (.node default .leaf (.node 248 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 244 (.node default .leaf (.node 252 .leaf .leaf)) (.node 248 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))))) (.node ((.node 12 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default .leaf (.node ((.node 140 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 76 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 204 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 44 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 172 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 108 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 236 (.node default .leaf (.node 252 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 28 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 156 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 92 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 220 (.node default .leaf (.node 252 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 60 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 188 (.node default .leaf (.node 252 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 124 (.node default .leaf (.node 252 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 252 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf)))))) (.node ((.node 8 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default (.node default (.node default .leaf (.node ((.node 136 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 72 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 200 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 40 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 168 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 104 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 232 (.node default .leaf (.node 248 .leaf .leaf)) (.node 240 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)))) (.node ((.node 24 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 152 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 88 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 216 (.node default .leaf (.node 248 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 56 (.node default .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 184 (.node default .leaf (.node 248 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 120 (.node default .leaf (.node 248 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 248 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf))))) (.node ((.node 16 (.node default (.node default (.node default .leaf (.node 144 .leaf .leaf)) (.node 80 .leaf (.node 208 .leaf .leaf))) (.node 48 (.node default .leaf (.node 176 .leaf .leaf)) (.node 112 .leaf (.node 240 .leaf .leaf)))) (.node 32 (.node default (.node default .leaf (.node 160 .leaf .leaf)) (.node 96 .leaf (.node 224 .leaf .leaf))) (.node 64 (.node default .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))))), 16) (.node default (.node default (.node default .leaf (.node ((.node 144 (.node default (.node default .leaf (.node 208 .leaf .leaf)) (.node 176 .leaf (.node 240 .leaf .leaf))) (.node 160 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf)))), 8) .leaf .leaf)) (.node ((.node 80 (.node default (.node default .leaf (.node 208 .leaf .leaf)) (.node 112 .leaf (.node 240 .leaf .leaf))) (.node 96 (.node default .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf)))), 8) .leaf (.node ((.node 208 (.node default .leaf (.node 240 .leaf .leaf)) (.node 224 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf))) (.node ((.node 48 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 176 (.node default .leaf (.node 240 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 112 (.node default .leaf (.node 240 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 240 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf)))) (.node ((.node 32 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) (.node default (.node default .leaf (.node ((.node 160 (.node default .leaf (.node 224 .leaf .leaf)) (.node 192 .leaf (.node 256 .leaf .leaf))), 4) .leaf .leaf)) (.node ((.node 96 (.node default .leaf (.node 224 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) .leaf (.node ((.node 224 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf))) (.node ((.node 64 (.node default .leaf (.node 192 .leaf .leaf)) (.node 128 .leaf (.node 256 .leaf .leaf))), 4) (.node default .leaf (.node ((.node 192 .leaf (.node 256 .leaf .leaf)), 2) .leaf .leaf)) (.node ((.node 128 .leaf (.node 256 .leaf .leaf)), 2) .leaf (.node ((.node 256 .leaf .leaf), 1) .leaf .leaf)))))))))

set_option maxRecDepth 8192 in
private theorem a8_ok : checkTable 256 1 a8Tbl = true := by decide

private def a8 (a b : ℕ) : ℕ := tblLookup 256 a8Tbl a b

private theorem a8_eq_value :
    ∀ a b, 1 ≤ a → a ≤ 256 → 1 ≤ b → b ≤ 256 → a8 a b = value 256 a b := by
  intro a b ha1 ha256 hb1 hb256
  rcases eq_or_lt_of_le ha256 with rfl | halt
  · unfold a8 tblLookup
    simp only [beq_self_eq_true, ↓reduceIte]
    exact ((value_source 256).top hb1 hb256).symm
  · exact checkTable_spec (N := 256) (lo := 1) (t := a8Tbl) (by decide) a8_ok a ha1 halt b hb1 hb256

end VerifiedA8

section A8Helpers

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private theorem agree_a8_lt (z : Self ho) {γ : Set.Iio o} (hγ : γ < gamma (Alg) z 8)
    {a b c : ℕ} (ha0 : 0 < a) (ha : a ≤ 256) (hb0 : 0 < b) (hb : b ≤ 256)
    (hval : a8 a b = c) :
    RealizeAbstractRestriction.Agree (Alg) γ ((Alg).app (num (Alg) z a) (num (Alg) z b)) (num (Alg) z c) := by
  have hhigh : γ < (Alg).crit (num (Alg) z 256) := by
    simpa [RealizeAbstractTables.gamma] using hγ
  have hag := table_mul (Alg) z 256 hhigh a b ha0 ha hb0 hb
  rwa [← a8_eq_value a b ha0 ha hb0 hb, hval] at hag

private theorem crit_num_ge_of_dvd_local (z : Self ho) {k m : ℕ} (hm : 0 < m) (hdvd : 2 ^ k ∣ m) :
    gamma (Alg) z k ≤ (Alg).crit (num (Alg) z m) := by
  by_contra! hlt
  have hres : PositiveResidue (2 ^ k) m = 2 ^ k :=
    (positiveResidue_top_iff (Nat.two_pow_pos k) hm).mpr hdvd
  have heq : evalL k (shiftWord (m - 1)) = evalL k (shiftWord (2 ^ k - 1)) := by
    rw [shiftWord_eval, shiftWord_eval, Nat.sub_add_cancel hm,
      Nat.sub_add_cancel (Nat.two_pow_pos k), hres,
      positiveResidue_identity (Nat.two_pow_pos k) le_rfl]
  have hc := (RealizeAbstractTables.equal (Alg) z k hlt heq).crit (.inl le_rfl)
  exact hlt.ne hc

private theorem crit_num_eq_gamma_of_a8 (z : Self ho) {m k : ℕ} (hm0 : 0 < m)
    (hdvd : 2 ^ k ∣ m) (hndvd : ¬ 2 ^ (k + 1) ∣ m) :
    (Alg).crit (num (Alg) z m) = gamma (Alg) z k := by
  have hge := crit_num_ge_of_dvd_local z hm0 hdvd
  refine le_antisymm ?_ hge
  by_contra! hlt
  have hres : PositiveResidue (2 ^ (k + 1)) m = 2 ^ k := by
    obtain ⟨q, rfl⟩ := hdvd
    have hodd : q % 2 = 1 := by
      by_contra h
      have : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨r, rfl⟩ := this
      exact hndvd ⟨r, by rw [pow_succ]; ring⟩
    have hq_ex : ∃ q2, q = 2 * q2 + 1 := ⟨q / 2, by omega⟩
    obtain ⟨q2, rfl⟩ := hq_ex
    have hpos2k : 0 < 2 ^ k := Nat.two_pow_pos k
    have hsub : 2 ^ k * (2 * q2 + 1) - 1 = 2 ^ (k + 1) * q2 + (2 ^ k - 1) := by
      have : 2 ^ k * (2 * q2 + 1) = 2 ^ (k + 1) * q2 + 2 ^ k := by
        rw [mul_add, mul_one, pow_succ]; ring
      omega
    have hlt2k : 2 ^ k - 1 < 2 ^ (k + 1) := by
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self k)
      omega
    simp only [PositiveResidue, hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2k]
    omega
  have heq : evalL (k + 1) (shiftWord (m - 1)) = evalL (k + 1) (shiftWord (2 ^ k - 1)) := by
    rw [shiftWord_eval, shiftWord_eval, Nat.sub_add_cancel hm0,
      Nat.sub_add_cancel (Nat.two_pow_pos k), hres,
      positiveResidue_identity (Nat.two_pow_pos k) (Nat.pow_le_pow_right (by decide) (by omega))]
  have hlt1 : gamma (Alg) z k < gamma (Alg) z (k + 1) :=
    RealizeAbstractTables.strict (Alg) z (Nat.lt_succ_self k)
  have hc := (RealizeAbstractTables.equal (Alg) z (k + 1) hlt1 heq).crit (.inr le_rfl)
  exact hlt.ne' hc

private theorem act_num_gamma_eq_of_a8 (z : Self ho) {a k c r : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 256) (hk : 2 ^ k ≤ 256) (hr : r < 8)
    (hc0 : 0 < c) (hdvd : 2 ^ r ∣ c) (hndvd : ¬ 2 ^ (r + 1) ∣ c)
    (hval : a8 a (2 ^ k) = c) :
    (Alg).act (num (Alg) z a) (gamma (Alg) z k) = gamma (Alg) z r := by
  have hcr : (Alg).crit (num (Alg) z c) = gamma (Alg) z r :=
    crit_num_eq_gamma_of_a8 z hc0 hdvd hndvd
  have hlt : gamma (Alg) z r < gamma (Alg) z 8 := RealizeAbstractTables.strict (Alg) z hr
  have hag := agree_a8_lt z hlt ha0 ha (Nat.two_pow_pos k) hk hval
  have heq : (Alg).crit ((Alg).app (num (Alg) z a) (num (Alg) z (2 ^ k))) =
      (Alg).crit (num (Alg) z c) := hag.crit (.inr hcr.le)
  rw [(Alg).crit_app] at heq
  exact heq.trans hcr

private theorem act_num_gamma_ge_eight_of_a8 (z : Self ho) {a k : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 256) (hk : 2 ^ k ≤ 256) (hval : a8 a (2 ^ k) = 256) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z a) (gamma (Alg) z k) := by
  by_contra! hlt
  have hag := agree_a8_lt z hlt ha0 ha (Nat.two_pow_pos k) hk hval
  have heq : (Alg).crit ((Alg).app (num (Alg) z a) (num (Alg) z (2 ^ k))) =
      (Alg).crit (num (Alg) z 256) := by
    apply hag.crit (.inl ?_)
    rw [(Alg).crit_app]
    exact le_rfl
  rw [(Alg).crit_app] at heq
  have h256 : (Alg).crit (num (Alg) z 256) = gamma (Alg) z 8 := rfl
  rw [h256] at heq
  exact hlt.ne heq

private theorem act_num_comp_eq_of_a8_lt_lhs (z : Self ho) {a b c : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 256) (hb0 : 0 < b) (hb : b ≤ 256) (hval : a8 a b = c)
    {x : Set.Iio o} (hx : x < (Alg).crit (num (Alg) z a))
    (hlt : (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) < gamma (Alg) z 8) :
    (Alg).act (num (Alg) z c) x = (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) := by
  have hfix : (Alg).act (num (Alg) z a) x = x := (Alg).crit_fix _ _ hx
  have hcomp : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x =
      (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) := by
    conv_lhs => rw [← hfix]
    exact (Alg).act_app _ _ x
  have hag := agree_a8_lt z hlt ha0 ha hb0 hb hval
  have heq := hag.act x (.inl (by rw [hcomp]))
  exact heq.symm.trans hcomp

private theorem act_num_comp_eq_of_a8_lt_rhs (z : Self ho) {a b c : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 256) (hb0 : 0 < b) (hb : b ≤ 256) (hval : a8 a b = c)
    {x : Set.Iio o} (hx : x < (Alg).crit (num (Alg) z a))
    (hlt : (Alg).act (num (Alg) z c) x < gamma (Alg) z 8) :
    (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) = (Alg).act (num (Alg) z c) x := by
  have hfix : (Alg).act (num (Alg) z a) x = x := (Alg).crit_fix _ _ hx
  have hcomp : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x =
      (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) := by
    conv_lhs => rw [← hfix]
    exact (Alg).act_app _ _ x
  have hag := agree_a8_lt z hlt ha0 ha hb0 hb hval
  have heq := hag.act x (.inr le_rfl)
  exact hcomp.symm.trans heq

private theorem act_num_ge_eight_of_a8_comp (z : Self ho) {a b c : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 256) (hb0 : 0 < b) (hb : b ≤ 256) (hval : a8 a b = c)
    {x : Set.Iio o} (hx : x < (Alg).crit (num (Alg) z a))
    (hge : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x)) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z c) x := by
  by_contra! hlt
  have heq := act_num_comp_eq_of_a8_lt_rhs z ha0 ha hb0 hb hval hx hlt
  exact hge.not_gt (heq.symm ▸ hlt)

private theorem act_num_ge_eight_of_a8_comp_rhs (z : Self ho) {a b c : ℕ}
    (ha0 : 0 < a) (ha : a ≤ 256) (hb0 : 0 < b) (hb : b ≤ 256) (hval : a8 a b = c)
    {x : Set.Iio o} (hx : x < (Alg).crit (num (Alg) z a))
    (hge : gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z c) x) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) := by
  by_contra! hlt
  have heq := act_num_comp_eq_of_a8_lt_lhs z ha0 ha hb0 hb hval hx hlt
  exact hge.not_gt (heq.symm ▸ hlt)

private theorem le_mu_of_agree {g h : Self ho} {γ : Set.Iio o}
    (hag : ∀ y : Set.Iio o, y < γ → RealizeAbstractRestriction.Agree (Alg) y g h)
    (hγ : γ ≤ mu h) : γ ≤ mu g := by
  by_contra! hlt
  have h1 := hag (mu g) hlt
  have hcrit : (Alg).crit g = (Alg).crit h :=
    h1.crit (.inl ((Alg).crit_lt g |>.trans (k1_lt_mu g)).le)
  have hk1 : (Alg).act g ((Alg).crit g) = (Alg).act h ((Alg).crit h) := by
    rw [← hcrit]
    exact h1.act ((Alg).crit g) (.inl (k1_lt_mu g).le)
  have hle : mu h ≤ mu g := by
    by_contra! hgt
    obtain ⟨w, hw, hltw⟩ := lt_mu_exists h hgt
    have hw_g : w < (Alg).act g ((Alg).crit g) := by rwa [hk1]
    have hgw_lt : (Alg).act g w < mu g := act_z_lt_mu g hw_g
    have heq : (Alg).act g w = (Alg).act h w := h1.act w (.inl hgw_lt.le)
    exact hltw.not_ge (heq ▸ hgw_lt.le)
  exact hlt.not_ge (hγ.trans hle)

end A8Helpers

/-! ## Section 2. Landmarks `γ 3 < μ₄ < μ₃ < μ₂ < γ 4` and Evaluations at `μ₃`, `μ₂` -/

section Landmarks

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "γ" => gamma (universeAlgebra ho)

/-- The landmark `μ₂ := mu (num 2) = 1(mu z) = sup_{u < γ 2} 2(u)`. -/
noncomputable abbrev mu2 (z : Self ho) : Set.Iio o := mu (num (Alg) z 2)

/-- `1(mu z) = mu (num 2) = μ₂`. -/
theorem act_num_one_mu (z : Self ho) :
    (Alg).act (num (Alg) z 1) (mu z) = mu2 z :=
  act_num_mu_eq_mu_succ z (a := 1) (by decide)

private theorem mu_lt_gamma_two_local (z : Self ho) : mu z < γ z 2 := by
  have h1 : (Alg).act z ((Alg).act z ((Alg).crit z)) = γ z 2 := by
    have hg0 : (Alg).crit z = γ z 0 := by
      have := RealizeAbstractTables.one (Alg) z
      rw [← this]; rfl
    have hg1 : (Alg).act z (γ z 0) = γ z 1 := by
      have h := act_num_gamma_eq_of_a8 z (a := 1) (k := 0) (c := 2) (r := 1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rwa [RealizeAbstractTables.one (Alg) z] at h
    have hg2 : (Alg).act z (γ z 1) = γ z 2 := by
      have h := act_num_gamma_eq_of_a8 z (a := 1) (k := 1) (c := 12) (r := 2)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rwa [RealizeAbstractTables.one (Alg) z] at h
    rw [hg0, hg1, hg2]
  exact h1 ▸ mu_lt_k2 z

private theorem gamma_one_lt_mu_local (z : Self ho) : γ z 1 < mu z := by
  have hg1 : (Alg).act z ((Alg).crit z) = γ z 1 := by
    have hg0 : (Alg).crit z = γ z 0 := by
      have := RealizeAbstractTables.one (Alg) z
      rw [← this]; rfl
    have h := act_num_gamma_eq_of_a8 z (a := 1) (k := 0) (c := 2) (r := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [RealizeAbstractTables.one (Alg) z] at h
    rw [hg0, h]
  exact hg1 ▸ k1_lt_mu z

/-- Extract `m(u) < γ 8` for all `u < γ 2` whenever `rk8_R4 ⟨m - 1, _⟩` is `some _`. -/
private theorem act_num_lt_gamma_eight_of_rk8_R4 (z : Self ho) {m : ℕ}
    (hm0 : 0 < m) (hm256 : m ≤ 256)
    (hsome : (rk8_R4 ⟨m - 1, by change m - 1 < 256; omega⟩).isSome = true)
    {u : Set.Iio o} (hu : u < γ z 2) :
    (Alg).act (num (Alg) z m) u < γ z 8 := by
  by_cases hlo : mu z ≤ u
  · have hsig := sig8_R4 z hlo hu
    have hfst := congrFun (congrArg Prod.fst hsig) ⟨m - 1, by change m - 1 < 256; omega⟩
    simp only [sig, GeminiRecoverMuBandEight.sigOfRank, output] at hfst
    rw [hsome] at hfst
    have hlt := of_decide_eq_true hfst
    have hsub : m - 1 + 1 = m := by omega
    rwa [hsub] at hlt
  · have hlt_mu : u < mu z := not_le.mp hlo
    have hsig := sig8_R4 z le_rfl (mu_lt_gamma_two_local z)
    have hfst := congrFun (congrArg Prod.fst hsig) ⟨m - 1, by change m - 1 < 256; omega⟩
    simp only [sig, GeminiRecoverMuBandEight.sigOfRank, output] at hfst
    rw [hsome] at hfst
    have hlt := of_decide_eq_true hfst
    have hsub : m - 1 + 1 = m := by omega
    rw [hsub] at hlt
    exact ((Alg).act_strictMono (num (Alg) z m) hlt_mu).trans hlt

/-- `14(u) < γ 8` for all `u < γ 2`. -/
theorem act_num_fourteen_lt_gamma_eight (z : Self ho) {u : Set.Iio o} (hu : u < γ z 2) :
    (Alg).act (num (Alg) z 14) u < γ z 8 :=
  act_num_lt_gamma_eight_of_rk8_R4 z (m := 14) (by decide) (by decide) (by decide) hu

/-- `31(u) < γ 8`, `47(u) < γ 8`, `63(u) < γ 8` for all `u < γ 2`. -/
private theorem act_num_31_47_63_lt_gamma_eight (z : Self ho) {m : ℕ}
    (hm : m = 31 ∨ m = 47 ∨ m = 63) {u : Set.Iio o} (hu : u < γ z 2) :
    (Alg).act (num (Alg) z m) u < γ z 8 := by
  rcases hm with rfl | rfl | rfl
  · exact act_num_lt_gamma_eight_of_rk8_R4 z (m := 31) (by decide) (by decide) (by decide) hu
  · exact act_num_lt_gamma_eight_of_rk8_R4 z (m := 47) (by decide) (by decide) (by decide) hu
  · exact act_num_lt_gamma_eight_of_rk8_R4 z (m := 63) (by decide) (by decide) (by decide) hu

/-- `γ 3 < μ₄`. -/
theorem gamma_three_lt_mu4 (z : Self ho) : γ z 3 < mu4 z := by
  have h3_1 : (Alg).act (num (Alg) z 3) (γ z 1) = γ z 3 :=
    act_num_gamma_eq_of_a8 z (a := 3) (k := 1) (c := 8) (r := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← act_num_three_mu z, ← h3_1]
  exact (Alg).act_strictMono (num (Alg) z 3) (gamma_one_lt_mu_local z)

/-- `μ₃ < μ₂`. -/
theorem mu3_lt_mu2 (z : Self ho) : mu3 z < mu2 z := by
  rw [← act_num_two_mu z, ← act_num_one_mu z]
  have hsig := sig8_R4 z le_rfl (mu_lt_gamma_two_local z)
  have hsnd := congrFun (congrFun (congrArg Prod.snd hsig)
    ⟨1, by decide⟩) ⟨0, by decide⟩
  have hrk : (GeminiRecoverMuBandEight.sigOfRank 8 rk8_R4).2 ⟨1, by decide⟩ ⟨0, by decide⟩ = true := by
    decide
  rw [hrk] at hsnd
  simp only [sig, output, decide_eq_true_eq] at hsnd
  exact hsnd.1

/-- `μ₂ < γ 4`. -/
theorem mu2_lt_gamma_four (z : Self ho) : mu2 z < γ z 4 := by
  rw [← act_num_one_mu z]
  have h1_2 : (Alg).act (num (Alg) z 1) (γ z 2) = γ z 4 :=
    act_num_gamma_eq_of_a8 z (a := 1) (k := 2) (c := 240) (r := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [← h1_2]
  exact (Alg).act_strictMono (num (Alg) z 1) (mu_lt_gamma_two_local z)

/-- `k1 (num 2) = γ 2` (i.e. `2(crit (num 2)) = γ 2`). -/
private theorem k1_num2 (z : Self ho) :
    (Alg).act (num (Alg) z 2) ((Alg).crit (num (Alg) z 2)) = γ z 2 := by
  have hc2 : (Alg).crit (num (Alg) z 2) = γ z 1 :=
    crit_num_eq_gamma_of_a8 z (m := 2) (k := 1) (by decide) (by decide) (by decide)
  rw [hc2]
  exact act_num_gamma_eq_of_a8 z (a := 2) (k := 1) (c := 12) (r := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `k1 (num 3) = γ 2` (i.e. `3(crit (num 3)) = γ 2`). -/
private theorem k1_num3_local (z : Self ho) :
    (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) = γ z 2 := by
  have hc3 : (Alg).crit (num (Alg) z 3) = γ z 0 :=
    crit_num_eq_gamma_of_a8 z (m := 3) (k := 0) (by decide) (by decide) (by decide)
  rw [hc3]
  exact act_num_gamma_eq_of_a8 z (a := 3) (k := 0) (c := 4) (r := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- `12(μ₃) = 14(μ)`. -/
theorem act_num_twelve_mu3 (z : Self ho) :
    (Alg).act (num (Alg) z 12) (mu3 z) = (Alg).act (num (Alg) z 14) (mu z) := by
  rw [← act_num_two_mu z]
  have hc12 : (Alg).crit (num (Alg) z 12) = γ z 2 :=
    crit_num_eq_gamma_of_a8 z (m := 12) (k := 2) (by decide) (by decide) (by decide)
  have h14lt : (Alg).act (num (Alg) z 14) (mu z) < γ z 8 :=
    act_num_fourteen_lt_gamma_eight z (mu_lt_gamma_two_local z)
  exact act_num_comp_eq_of_a8_lt_rhs z (a := 12) (b := 2) (c := 14)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (hc12.symm ▸ mu_lt_gamma_two_local z) h14lt

/-- `2(μ₃) = 14(μ)`. -/
theorem act_num_two_mu3 (z : Self ho) :
    (Alg).act (num (Alg) z 2) (mu3 z) = (Alg).act (num (Alg) z 14) (mu z) := by
  have h12lt : (Alg).act (num (Alg) z 12) (mu3 z) < γ z 8 := by
    rw [act_num_twelve_mu3 z]
    exact act_num_fourteen_lt_gamma_eight z (mu_lt_gamma_two_local z)
  have hag := agree_a8_lt z h12lt (a := 2) (b := 2) (c := 12)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2eq : (Alg).act (num (Alg) z 2) (mu3 z) =
      (Alg).act ((Alg).app (num (Alg) z 2) (num (Alg) z 2)) (mu3 z) := by
    conv_lhs => rw [← act_num_two_mu z]
    rw [← (Alg).act_app (num (Alg) z 2) (num (Alg) z 2) (mu z), act_num_two_mu z]
  rw [h2eq, hag.act (mu3 z) (.inr le_rfl), act_num_twelve_mu3 z]

/-- `γ 7 < 14(μ)`. -/
theorem gamma_seven_lt_act_num_fourteen_mu (z : Self ho) :
    γ z 7 < (Alg).act (num (Alg) z 14) (mu z) := by
  have hc15 : (Alg).crit (num (Alg) z 15) = γ z 0 :=
    crit_num_eq_gamma_of_a8 z (m := 15) (k := 0) (by decide) (by decide) (by decide)
  have himg15 : (Alg).act (num (Alg) z 15) ((Alg).crit (num (Alg) z 15)) = γ z 4 := by
    rw [hc15]
    exact act_num_gamma_eq_of_a8 z (a := 15) (k := 0) (c := 16) (r := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15_3 : (Alg).act (num (Alg) z 15) (γ z 3) = γ z 7 :=
    act_num_gamma_eq_of_a8 z (a := 15) (k := 3) (c := 128) (r := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlt : γ z 3 < (Alg).act (num (Alg) z 15) ((Alg).crit (num (Alg) z 15)) := by
    rw [himg15]; exact RealizeAbstractTables.strict (Alg) z (by decide : 3 < 4)
  exact h15_3 ▸ act_num_mu_gt_of_lt_crit_image z (a := 14) (by decide) hlt

/-- `γ 8 ≤ 3(μ₃)` (since `3(μ₃) = mu (3 * 3)` and `3 * 3` agrees with `12` below `γ 8`). -/
theorem gamma_eight_le_act_num_three_mu3 (z : Self ho) :
    γ z 8 ≤ (Alg).act (num (Alg) z 3) (mu3 z) := by
  rw [show mu3 z = mu (num (Alg) z 3) from rfl,
    GeminiRecoverMuBandEight.act_mu_eq_mu_app (num (Alg) z 3) (num (Alg) z 3)]
  have h11 : γ z 8 ≤ mu (num (Alg) z 12) := by
    rw [← act_num_mu_eq_mu_succ z (a := 11) (by decide)]
    exact dead_mu_eight z (m := 11) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact le_mu_of_agree (fun y hy => agree_a8_lt z hy (a := 3) (b := 3) (c := 12)
    (by decide) (by decide) (by decide) (by decide) (by decide)) h11

/-- `γ 8 ≤ 2(μ₂)` (since `2(μ₂) = mu (2 * 2)` and `2 * 2` agrees with `12` below `γ 8`). -/
theorem gamma_eight_le_act_num_two_mu2 (z : Self ho) :
    γ z 8 ≤ (Alg).act (num (Alg) z 2) (mu2 z) := by
  rw [show mu2 z = mu (num (Alg) z 2) from rfl,
    GeminiRecoverMuBandEight.act_mu_eq_mu_app (num (Alg) z 2) (num (Alg) z 2)]
  have h11 : γ z 8 ≤ mu (num (Alg) z 12) := by
    rw [← act_num_mu_eq_mu_succ z (a := 11) (by decide)]
    exact dead_mu_eight z (m := 11) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact le_mu_of_agree (fun y hy => agree_a8_lt z hy (a := 2) (b := 2) (c := 12)
    (by decide) (by decide) (by decide) (by decide) (by decide)) h11

/-- `γ 8 ≤ 12(μ₂)` (since `12(μ₂) = mu (12 * 2)` and `12 * 2` agrees with `14` below `γ 8`). -/
theorem gamma_eight_le_act_num_twelve_mu2 (z : Self ho) :
    γ z 8 ≤ (Alg).act (num (Alg) z 12) (mu2 z) := by
  rw [show mu2 z = mu (num (Alg) z 2) from rfl,
    GeminiRecoverMuBandEight.act_mu_eq_mu_app (num (Alg) z 12) (num (Alg) z 2)]
  have h14_ge : γ z 8 ≤ mu (num (Alg) z 14) := by
    have hc14 : (Alg).crit (num (Alg) z 14) = γ z 1 :=
      crit_num_eq_gamma_of_a8 z (m := 14) (k := 1) (by decide) (by decide) (by decide)
    have hk1_14 : (Alg).act (num (Alg) z 14) ((Alg).crit (num (Alg) z 14)) = γ z 4 := by
      rw [hc14]
      exact act_num_gamma_eq_of_a8 z (a := 14) (k := 1) (c := 240) (r := 4)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hg2_lt : γ z 2 < (Alg).act (num (Alg) z 14) ((Alg).crit (num (Alg) z 14)) := by
      rw [hk1_14]; exact RealizeAbstractTables.strict (Alg) z (by decide : 2 < 4)
    have h14_g2 : γ z 8 ≤ (Alg).act (num (Alg) z 14) (γ z 2) :=
      act_num_gamma_ge_eight_of_a8 z (a := 14) (k := 2) (by decide) (by decide) (by decide) (by decide)
    exact h14_g2.trans (act_z_lt_mu (num (Alg) z 14) hg2_lt).le
  exact le_mu_of_agree (fun y hy => agree_a8_lt z hy (a := 12) (b := 2) (c := 14)
    (by decide) (by decide) (by decide) (by decide) (by decide)) h14_ge

end Landmarks

/-! ## Section 3. Complete Stage-8 Threshold Laws on `[μ₄, γ 4)` (All 256 Numerals) -/

section Stage8Thresholds

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho
local notation "γ" => gamma (universeAlgebra ho)

/-- For every `x < μ₃`, `12(x) < γ 6`. -/
theorem act_num_twelve_lt_gamma_six_of_lt_mu3 (z : Self ho) {x : Set.Iio o} (hx : x < mu3 z) :
    (Alg).act (num (Alg) z 12) x < γ z 6 := by
  obtain ⟨u, hu, hxu⟩ := lt_mu_exists (num (Alg) z 3) hx
  change u < (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) at hu
  rw [k1_num3_local z] at hu
  have hc12 : (Alg).crit (num (Alg) z 12) = γ z 2 :=
    crit_num_eq_gamma_of_a8 z (m := 12) (k := 2) (by decide) (by decide) (by decide)
  have h15_2 : (Alg).act (num (Alg) z 15) (γ z 2) = γ z 6 :=
    act_num_gamma_eq_of_a8 z (a := 15) (k := 2) (c := 64) (r := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h15u_lt6 : (Alg).act (num (Alg) z 15) u < γ z 6 :=
    h15_2 ▸ (Alg).act_strictMono (num (Alg) z 15) hu
  have h15u_lt8 : (Alg).act (num (Alg) z 15) u < γ z 8 :=
    h15u_lt6.trans (RealizeAbstractTables.strict (Alg) z (by decide : 6 < 8))
  have h12_3u : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) u) =
      (Alg).act (num (Alg) z 15) u :=
    act_num_comp_eq_of_a8_lt_rhs z (a := 12) (b := 3) (c := 15)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (hc12.symm ▸ hu) h15u_lt8
  exact ((Alg).act_strictMono (num (Alg) z 12) hxu).trans (h12_3u.symm ▸ h15u_lt6)

/-- For every `x < μ₃`, `3(x) < γ 6`. -/
theorem act_num_three_lt_gamma_six_of_lt_mu3 (z : Self ho) {x : Set.Iio o} (hx : x < mu3 z) :
    (Alg).act (num (Alg) z 3) x < γ z 6 := by
  obtain ⟨u, hu, hxu⟩ := lt_mu_exists (num (Alg) z 3) hx
  have h3u_lt_mu3 : (Alg).act (num (Alg) z 3) u < mu3 z :=
    act_z_lt_mu (num (Alg) z 3) hu
  have h12_3u_lt6 : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) u) < γ z 6 :=
    act_num_twelve_lt_gamma_six_of_lt_mu3 z h3u_lt_mu3
  have h12_3u_lt8 : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) u) < γ z 8 :=
    h12_3u_lt6.trans (RealizeAbstractTables.strict (Alg) z (by decide : 6 < 8))
  have hag := agree_a8_lt z h12_3u_lt8 (a := 3) (b := 3) (c := 12)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h33 : (Alg).act (num (Alg) z 3) ((Alg).act (num (Alg) z 3) u) =
      (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) u) := by
    rw [← (Alg).act_app (num (Alg) z 3) (num (Alg) z 3) u]
    exact hag.act ((Alg).act (num (Alg) z 3) u) (.inr le_rfl)
  exact ((Alg).act_strictMono (num (Alg) z 3) hxu).trans (h33.symm ▸ h12_3u_lt6)

/-- **Exact Stage-8 Threshold for `num 3`**: `3(x) < γ 8 ↔ x < μ₃`. -/
theorem act_num_three_lt_gamma_eight_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 3) x < γ z 8 ↔ x < mu3 z := by
  constructor
  · intro hlt
    by_contra! hge
    exact hlt.not_ge ((gamma_eight_le_act_num_three_mu3 z).trans
      (((Alg).act_strictMono (num (Alg) z 3)).monotone hge))
  · intro hx
    exact (act_num_three_lt_gamma_six_of_lt_mu3 z hx).trans
      (RealizeAbstractTables.strict (Alg) z (by decide : 6 < 8))

/-- **Exact Stage-8 Threshold for `num 12`**: `12(x) < γ 8 ↔ x < μ₂`. -/
theorem act_num_twelve_lt_gamma_eight_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 12) x < γ z 8 ↔ x < mu2 z := by
  constructor
  · intro hlt
    by_contra! hge
    exact hlt.not_ge ((gamma_eight_le_act_num_twelve_mu2 z).trans
      (((Alg).act_strictMono (num (Alg) z 12)).monotone hge))
  · intro hx
    obtain ⟨u, hu, hxu⟩ := lt_mu_exists (num (Alg) z 2) hx
    change u < (Alg).act (num (Alg) z 2) ((Alg).crit (num (Alg) z 2)) at hu
    rw [k1_num2 z] at hu
    have hc12 : (Alg).crit (num (Alg) z 12) = γ z 2 :=
      crit_num_eq_gamma_of_a8 z (m := 12) (k := 2) (by decide) (by decide) (by decide)
    have h14lt : (Alg).act (num (Alg) z 14) u < γ z 8 :=
      act_num_fourteen_lt_gamma_eight z hu
    have h12_2u : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 2) u) =
        (Alg).act (num (Alg) z 14) u :=
      act_num_comp_eq_of_a8_lt_rhs z (a := 12) (b := 2) (c := 14)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (hc12.symm ▸ hu) h14lt
    exact ((Alg).act_strictMono (num (Alg) z 12) hxu).trans (h12_2u.symm ▸ h14lt)

/-- **Exact Stage-8 Threshold for `num 2`**: `2(x) < γ 8 ↔ x < μ₂`. -/
theorem act_num_two_lt_gamma_eight_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 2) x < γ z 8 ↔ x < mu2 z := by
  constructor
  · intro hlt
    by_contra! hge
    exact hlt.not_ge ((gamma_eight_le_act_num_two_mu2 z).trans
      (((Alg).act_strictMono (num (Alg) z 2)).monotone hge))
  · intro hx
    obtain ⟨u, hu, hxu⟩ := lt_mu_exists (num (Alg) z 2) hx
    have h2u_lt_mu2 : (Alg).act (num (Alg) z 2) u < mu2 z :=
      act_z_lt_mu (num (Alg) z 2) hu
    have h12_2u_lt8 : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 2) u) < γ z 8 :=
      (act_num_twelve_lt_gamma_eight_iff z _).mpr h2u_lt_mu2
    have hag := agree_a8_lt z h12_2u_lt8 (a := 2) (b := 2) (c := 12)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    have h22 : (Alg).act (num (Alg) z 2) ((Alg).act (num (Alg) z 2) u) =
        (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 2) u) := by
      rw [← (Alg).act_app (num (Alg) z 2) (num (Alg) z 2) u]
      exact hag.act ((Alg).act (num (Alg) z 2) u) (.inr le_rfl)
    exact ((Alg).act_strictMono (num (Alg) z 2) hxu).trans (h22.symm ▸ h12_2u_lt8)

/-- For every `x < γ 4`, `15(x) < 14(μ) = 12(μ₃) < γ 8`. -/
theorem act_num_fifteen_lt_twelve_mu3 (z : Self ho) {x : Set.Iio o} (hx : x < γ z 4) :
    (Alg).act (num (Alg) z 15) x < (Alg).act (num (Alg) z 12) (mu3 z) := by
  rw [act_num_twelve_mu3 z]
  have hc15 : (Alg).crit (num (Alg) z 15) = γ z 0 :=
    crit_num_eq_gamma_of_a8 z (m := 15) (k := 0) (by decide) (by decide) (by decide)
  have himg15 : (Alg).act (num (Alg) z 15) ((Alg).crit (num (Alg) z 15)) = γ z 4 := by
    rw [hc15]
    exact act_num_gamma_eq_of_a8 z (a := 15) (k := 0) (c := 16) (r := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact act_num_mu_gt_of_lt_crit_image z (a := 14) (by decide) (himg15.symm ▸ hx)

/-- For every `x ∈ [μ₄, γ 4)`, `γ 7 < 15(x) < γ 8`. -/
theorem act_num_fifteen_mem_gamma_seven_eight (z : Self ho) {x : Set.Iio o}
    (hlo : mu4 z ≤ x) (hhi : x < γ z 4) :
    γ z 7 < (Alg).act (num (Alg) z 15) x ∧ (Alg).act (num (Alg) z 15) x < γ z 8 := by
  have h15_3 : (Alg).act (num (Alg) z 15) (γ z 3) = γ z 7 :=
    act_num_gamma_eq_of_a8 z (a := 15) (k := 3) (c := 128) (r := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨h15_3 ▸ (Alg).act_strictMono (num (Alg) z 15) ((gamma_three_lt_mu4 z).trans_le hlo), ?_⟩
  exact (act_num_fifteen_lt_twelve_mu3 z hhi).trans
    (act_num_twelve_mu3 z ▸ act_num_fourteen_lt_gamma_eight z (mu_lt_gamma_two_local z))

/-- Helper: for `s ∈ {16, 32, 48, 64, 128, 192}`, `γ 4 ≤ crit (num s)` and `γ 8 ≤ s(γ 7)`. -/
private theorem s_shift_props (z : Self ho) {s : ℕ}
    (hs : s = 16 ∨ s = 32 ∨ s = 48 ∨ s = 64 ∨ s = 128 ∨ s = 192) :
    γ z 4 ≤ (Alg).crit (num (Alg) z s) ∧ γ z 8 ≤ (Alg).act (num (Alg) z s) (γ z 7) := by
  have hdvd : 2 ^ 4 ∣ s := by rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hs0 : 0 < s := by rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hs256 : s ≤ 256 := by rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have ha8 : a8 s (2 ^ 7) = 256 := by rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨crit_num_ge_of_dvd_local z hs0 hdvd,
    act_num_gamma_ge_eight_of_a8 z hs0 hs256 (by decide) ha8⟩

/-- **Exact Stage-8 Threshold for the 6 derived `r = 3` numerals `{19, 35, 51, 67, 131, 195}`**
    and **the 6 derived `r = 12` numerals `{28, 44, 60, 76, 140, 204}`**:
    on `[0, γ 4)`, `m(x) < γ 8 ↔ x < μ₃`. -/
theorem act_num_derived_mu3_lt_gamma_eight_iff (z : Self ho) {m : ℕ}
    (hm : m = 19 ∨ m = 35 ∨ m = 51 ∨ m = 67 ∨ m = 131 ∨ m = 195 ∨
          m = 28 ∨ m = 44 ∨ m = 60 ∨ m = 76 ∨ m = 140 ∨ m = 204)
    {x : Set.Iio o} (hhi : x < γ z 4) :
    (Alg).act (num (Alg) z m) x < γ z 8 ↔ x < mu3 z := by
  -- Helper for `m = s * r` with `r ∈ {3, 12}` and `s ∈ {16, 32, 48, 64, 128, 192}`.
  have hmain : ∀ s r : ℕ,
      (s = 16 ∨ s = 32 ∨ s = 48 ∨ s = 64 ∨ s = 128 ∨ s = 192) →
      (r = 3 ∨ r = 12) → a8 s r = m →
      ((Alg).act (num (Alg) z m) x < γ z 8 ↔ x < mu3 z) := by
    intro s r hs hr ha8_sr
    have hs0 : 0 < s := by rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hs256 : s ≤ 256 := by rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hr0 : 0 < r := by rcases hr with rfl | rfl <;> decide
    have hr256 : r ≤ 256 := by rcases hr with rfl | rfl <;> decide
    obtain ⟨hcrit_s, hs_g7⟩ := s_shift_props z hs
    have hx_crit : x < (Alg).crit (num (Alg) z s) := hhi.trans_le hcrit_s
    constructor
    · intro hlt
      by_contra! hge
      have hsr_ge : γ z 8 ≤ (Alg).act (num (Alg) z s) ((Alg).act (num (Alg) z r) x) := by
        rcases hr with rfl | rfl
        · have h3ge : γ z 8 ≤ (Alg).act (num (Alg) z 3) x :=
            (gamma_eight_le_act_num_three_mu3 z).trans
              (((Alg).act_strictMono (num (Alg) z 3)).monotone hge)
          exact h3ge.trans ((Alg).act_strictMono (num (Alg) z s)).le_apply
        · have h12gt : γ z 7 < (Alg).act (num (Alg) z 12) x :=
            (gamma_seven_lt_act_num_fourteen_mu z).trans_le
              ((act_num_twelve_mu3 z).symm ▸ ((Alg).act_strictMono (num (Alg) z 12)).monotone hge)
          exact hs_g7.trans (((Alg).act_strictMono (num (Alg) z s)) h12gt).le
      exact hlt.not_ge (act_num_ge_eight_of_a8_comp z hs0 hs256 hr0 hr256 ha8_sr hx_crit hsr_ge)
    · intro hx
      have hrx_lt6 : (Alg).act (num (Alg) z r) x < γ z 6 := by
        rcases hr with rfl | rfl
        · exact act_num_three_lt_gamma_six_of_lt_mu3 z hx
        · exact act_num_twelve_lt_gamma_six_of_lt_mu3 z hx
      have hsr_lt8 : (Alg).act (num (Alg) z s) ((Alg).act (num (Alg) z r) x) < γ z 8 := by
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · -- s = 16: bounded by `16(15(u)) = 31(u) < γ 8`
          obtain ⟨u, hu, hxu⟩ := lt_mu_exists (num (Alg) z 3) hx
          change u < (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) at hu
          rw [k1_num3_local z] at hu
          have hr_3u : (Alg).act (num (Alg) z r) ((Alg).act (num (Alg) z 3) u) =
              (Alg).act (num (Alg) z 15) u := by
            have hc12 : (Alg).crit (num (Alg) z 12) = γ z 2 :=
              crit_num_eq_gamma_of_a8 z (m := 12) (k := 2) (by decide) (by decide) (by decide)
            have h15_2 : (Alg).act (num (Alg) z 15) (γ z 2) = γ z 6 :=
              act_num_gamma_eq_of_a8 z (a := 15) (k := 2) (c := 64) (r := 6)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            have h15u_lt8 : (Alg).act (num (Alg) z 15) u < γ z 8 :=
              (h15_2 ▸ (Alg).act_strictMono (num (Alg) z 15) hu).trans
                (RealizeAbstractTables.strict (Alg) z (by decide : 6 < 8))
            have h12_eq : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) u) =
                (Alg).act (num (Alg) z 15) u :=
              act_num_comp_eq_of_a8_lt_rhs z (a := 12) (b := 3) (c := 15)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (hc12.symm ▸ hu) h15u_lt8
            rcases hr with rfl | rfl
            · have hag := agree_a8_lt z (h12_eq.symm ▸ h15u_lt8) (a := 3) (b := 3) (c := 12)
                (by decide) (by decide) (by decide) (by decide) (by decide)
              rw [← (Alg).act_app (num (Alg) z 3) (num (Alg) z 3) u]
              exact (hag.act ((Alg).act (num (Alg) z 3) u) (.inr le_rfl)).trans h12_eq
            · exact h12_eq
          have h31lt : (Alg).act (num (Alg) z 31) u < γ z 8 :=
            act_num_31_47_63_lt_gamma_eight z (Or.inl rfl) hu
          have hu_c16 : u < (Alg).crit (num (Alg) z 16) :=
            (hu.trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 4))).trans_le hcrit_s
          have h16_15 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 15) u) =
              (Alg).act (num (Alg) z 31) u :=
            act_num_comp_eq_of_a8_lt_rhs z (a := 16) (b := 15) (c := 31)
              (by decide) (by decide) (by decide) (by decide) (by decide) hu_c16 h31lt
          exact ((Alg).act_strictMono (num (Alg) z 16)
            (((Alg).act_strictMono (num (Alg) z r) hxu).trans_eq hr_3u)).trans (h16_15.symm ▸ h31lt)
        · -- s = 32: bounded by `32(15(u)) = 47(u) < γ 8`
          obtain ⟨u, hu, hxu⟩ := lt_mu_exists (num (Alg) z 3) hx
          change u < (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) at hu
          rw [k1_num3_local z] at hu
          have hr_3u : (Alg).act (num (Alg) z r) ((Alg).act (num (Alg) z 3) u) =
              (Alg).act (num (Alg) z 15) u := by
            have hc12 : (Alg).crit (num (Alg) z 12) = γ z 2 :=
              crit_num_eq_gamma_of_a8 z (m := 12) (k := 2) (by decide) (by decide) (by decide)
            have h15_2 : (Alg).act (num (Alg) z 15) (γ z 2) = γ z 6 :=
              act_num_gamma_eq_of_a8 z (a := 15) (k := 2) (c := 64) (r := 6)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            have h15u_lt8 : (Alg).act (num (Alg) z 15) u < γ z 8 :=
              (h15_2 ▸ (Alg).act_strictMono (num (Alg) z 15) hu).trans
                (RealizeAbstractTables.strict (Alg) z (by decide : 6 < 8))
            have h12_eq : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) u) =
                (Alg).act (num (Alg) z 15) u :=
              act_num_comp_eq_of_a8_lt_rhs z (a := 12) (b := 3) (c := 15)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (hc12.symm ▸ hu) h15u_lt8
            rcases hr with rfl | rfl
            · have hag := agree_a8_lt z (h12_eq.symm ▸ h15u_lt8) (a := 3) (b := 3) (c := 12)
                (by decide) (by decide) (by decide) (by decide) (by decide)
              rw [← (Alg).act_app (num (Alg) z 3) (num (Alg) z 3) u]
              exact (hag.act ((Alg).act (num (Alg) z 3) u) (.inr le_rfl)).trans h12_eq
            · exact h12_eq
          have h47lt : (Alg).act (num (Alg) z 47) u < γ z 8 :=
            act_num_31_47_63_lt_gamma_eight z (Or.inr (Or.inl rfl)) hu
          have hu_c32 : u < (Alg).crit (num (Alg) z 32) :=
            (hu.trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 4))).trans_le hcrit_s
          have h32_15 : (Alg).act (num (Alg) z 32) ((Alg).act (num (Alg) z 15) u) =
              (Alg).act (num (Alg) z 47) u :=
            act_num_comp_eq_of_a8_lt_rhs z (a := 32) (b := 15) (c := 47)
              (by decide) (by decide) (by decide) (by decide) (by decide) hu_c32 h47lt
          exact ((Alg).act_strictMono (num (Alg) z 32)
            (((Alg).act_strictMono (num (Alg) z r) hxu).trans_eq hr_3u)).trans (h32_15.symm ▸ h47lt)
        · -- s = 48: bounded by `48(15(u)) = 63(u) < γ 8`
          obtain ⟨u, hu, hxu⟩ := lt_mu_exists (num (Alg) z 3) hx
          change u < (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) at hu
          rw [k1_num3_local z] at hu
          have hr_3u : (Alg).act (num (Alg) z r) ((Alg).act (num (Alg) z 3) u) =
              (Alg).act (num (Alg) z 15) u := by
            have hc12 : (Alg).crit (num (Alg) z 12) = γ z 2 :=
              crit_num_eq_gamma_of_a8 z (m := 12) (k := 2) (by decide) (by decide) (by decide)
            have h15_2 : (Alg).act (num (Alg) z 15) (γ z 2) = γ z 6 :=
              act_num_gamma_eq_of_a8 z (a := 15) (k := 2) (c := 64) (r := 6)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            have h15u_lt8 : (Alg).act (num (Alg) z 15) u < γ z 8 :=
              (h15_2 ▸ (Alg).act_strictMono (num (Alg) z 15) hu).trans
                (RealizeAbstractTables.strict (Alg) z (by decide : 6 < 8))
            have h12_eq : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) u) =
                (Alg).act (num (Alg) z 15) u :=
              act_num_comp_eq_of_a8_lt_rhs z (a := 12) (b := 3) (c := 15)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (hc12.symm ▸ hu) h15u_lt8
            rcases hr with rfl | rfl
            · have hag := agree_a8_lt z (h12_eq.symm ▸ h15u_lt8) (a := 3) (b := 3) (c := 12)
                (by decide) (by decide) (by decide) (by decide) (by decide)
              rw [← (Alg).act_app (num (Alg) z 3) (num (Alg) z 3) u]
              exact (hag.act ((Alg).act (num (Alg) z 3) u) (.inr le_rfl)).trans h12_eq
            · exact h12_eq
          have h63lt : (Alg).act (num (Alg) z 63) u < γ z 8 :=
            act_num_31_47_63_lt_gamma_eight z (Or.inr (Or.inr rfl)) hu
          have hu_c48 : u < (Alg).crit (num (Alg) z 48) :=
            (hu.trans (RealizeAbstractTables.strict (Alg) z (by decide : 2 < 4))).trans_le hcrit_s
          have h48_15 : (Alg).act (num (Alg) z 48) ((Alg).act (num (Alg) z 15) u) =
              (Alg).act (num (Alg) z 63) u :=
            act_num_comp_eq_of_a8_lt_rhs z (a := 48) (b := 15) (c := 63)
              (by decide) (by decide) (by decide) (by decide) (by decide) hu_c48 h63lt
          exact ((Alg).act_strictMono (num (Alg) z 48)
            (((Alg).act_strictMono (num (Alg) z r) hxu).trans_eq hr_3u)).trans (h48_15.symm ▸ h63lt)
        · -- s = 64: `crit (num 64) = γ 6 > r(x)`, so `64(r(x)) = r(x) < γ 6 < γ 8`
          have hc64 : γ z 6 ≤ (Alg).crit (num (Alg) z 64) :=
            crit_num_ge_of_dvd_local z (by decide) (by decide : 2 ^ 6 ∣ 64)
          rw [(Alg).crit_fix _ _ (hrx_lt6.trans_le hc64)]
          exact hrx_lt6.trans (RealizeAbstractTables.strict (Alg) z (by decide : 6 < 8))
        · -- s = 128: `crit (num 128) = γ 7 > γ 6 > r(x)`
          have hc128 : γ z 6 ≤ (Alg).crit (num (Alg) z 128) :=
            crit_num_ge_of_dvd_local z (by decide) (by decide : 2 ^ 6 ∣ 128)
          rw [(Alg).crit_fix _ _ (hrx_lt6.trans_le hc128)]
          exact hrx_lt6.trans (RealizeAbstractTables.strict (Alg) z (by decide : 6 < 8))
        · -- s = 192: `crit (num 192) = γ 6 > r(x)`
          have hc192 : γ z 6 ≤ (Alg).crit (num (Alg) z 192) :=
            crit_num_ge_of_dvd_local z (by decide) (by decide : 2 ^ 6 ∣ 192)
          rw [(Alg).crit_fix _ _ (hrx_lt6.trans_le hc192)]
          exact hrx_lt6.trans (RealizeAbstractTables.strict (Alg) z (by decide : 6 < 8))
      rw [act_num_comp_eq_of_a8_lt_lhs z hs0 hs256 hr0 hr256 ha8_sr hx_crit hsr_lt8]
      exact hsr_lt8
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmain 16 3 (by simp) (Or.inl rfl) (by decide)
  · exact hmain 32 3 (by simp) (Or.inl rfl) (by decide)
  · exact hmain 48 3 (by simp) (Or.inl rfl) (by decide)
  · exact hmain 64 3 (by simp) (Or.inl rfl) (by decide)
  · exact hmain 128 3 (by simp) (Or.inl rfl) (by decide)
  · exact hmain 192 3 (by simp) (Or.inl rfl) (by decide)
  · exact hmain 16 12 (by simp) (Or.inr rfl) (by decide)
  · exact hmain 32 12 (by simp) (Or.inr rfl) (by decide)
  · exact hmain 48 12 (by simp) (Or.inr rfl) (by decide)
  · exact hmain 64 12 (by simp) (Or.inr rfl) (by decide)
  · exact hmain 128 12 (by simp) (Or.inr rfl) (by decide)
  · exact hmain 192 12 (by simp) (Or.inr rfl) (by decide)

/-- Decidable certificate classifying all 224 stage-8 numerals dead at `μ₄`:
    - `a8 m 8 = 256` (184 numerals dead at `γ 3`),
    - `4 ∣ m` and `a8 m 3` is dead at `μ` in `GeminiRecoverMuBandEight.dead_mu_eight` (35 numerals),
    - `m ∈ {66, 130, 83, 99, 147, 163}` (6 numerals killed via `γ 7 ≤ r(μ₄)` from stage 7). -/
private def isMu4Live8 (m : ℕ) : Bool :=
  (m % 16 == 0) || m == 2 || m == 3 || m == 12 || m == 15 ||
  m == 19 || m == 28 || m == 35 || m == 44 || m == 51 || m == 60 ||
  m == 67 || m == 76 || m == 131 || m == 140 || m == 195 || m == 204

private def isMu4Dead8Cert (m : ℕ) : Bool :=
  (a8 m 8 == 256) ||
  ((m % 4 == 0) &&
    (let c := a8 m 3
     decide (0 < c ∧ c ≤ 256 ∧ ¬ 4 ∣ c ∧ c % 16 ≠ 1 ∧ c % 16 ≠ 2 ∧ c % 16 ≠ 3 ∧
       c % 64 ≠ 15 ∧ c ≠ 14 ∧ c ≠ 31 ∧ c ≠ 47 ∧ c ≠ 63))) ||
  m == 66 || m == 130 || m == 83 || m == 99 || m == 147 || m == 163

private theorem all_mu4_dead8_cert_1 :
    allRange 1 64 (fun m => isMu4Live8 m || isMu4Dead8Cert m) = true := by decide

private theorem all_mu4_dead8_cert_2 :
    allRange 65 64 (fun m => isMu4Live8 m || isMu4Dead8Cert m) = true := by decide

private theorem all_mu4_dead8_cert_3 :
    allRange 129 64 (fun m => isMu4Live8 m || isMu4Dead8Cert m) = true := by decide

private theorem all_mu4_dead8_cert_4 :
    allRange 193 64 (fun m => isMu4Live8 m || isMu4Dead8Cert m) = true := by decide

private theorem all_mu4_dead8_cert_spec (m : ℕ) (hm0 : 0 < m) (hm256 : m ≤ 256) :
    (isMu4Live8 m || isMu4Dead8Cert m) = true := by
  by_cases h1 : m < 65
  · exact allRange_spec all_mu4_dead8_cert_1 m hm0 (by omega)
  · by_cases h2 : m < 129
    · exact allRange_spec all_mu4_dead8_cert_2 m (by omega) (by omega)
    · by_cases h3 : m < 193
      · exact allRange_spec all_mu4_dead8_cert_3 m (by omega) (by omega)
      · exact allRange_spec all_mu4_dead8_cert_4 m (by omega) (by omega)

/-- **Complete Dead-Numeral Theorem on `[μ₄, γ 4)` at Stage 8**:
    Every numeral `m ∈ {1..256}` other than `16 ∣ m` and the 16 thresholded numerals
    `{2, 3, 12, 15, 19, 28, 35, 44, 51, 60, 67, 76, 131, 140, 195, 204}`
    satisfies `γ 8 ≤ m(μ₄)` (hence `γ 8 ≤ m(x)` for all `x ≥ μ₄`). -/
theorem dead_mu4_eight (z : Self ho) {m : ℕ} (hm0 : 0 < m) (hm256 : m ≤ 256)
    (hnlive : isMu4Live8 m = false) :
    γ z 8 ≤ (Alg).act (num (Alg) z m) (mu4 z) := by
  have hcert := all_mu4_dead8_cert_spec m hm0 hm256
  rw [hnlive, Bool.false_or] at hcert
  simp only [isMu4Dead8Cert, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hcert
  rcases hcert with (((((((hdead_g3 | ⟨h4, hc0, hc256, hc4, hc1, hc2, hc3, hc15, hc14, hc31, hc47, hc63⟩)
      | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · -- Dead already at `γ 3`
    have hge := act_num_gamma_ge_eight_of_a8 z (k := 3) hm0 hm256 (by decide) hdead_g3
    exact hge.trans (((Alg).act_strictMono (num (Alg) z m)) (gamma_three_lt_mu4 z)).le
  · -- `4 ∣ m`: `m(μ₄) = m(3(μ)) = (m * 3)(μ) ≥ γ 8` by `dead_mu_eight`
    have hdvd4 : 2 ^ 2 ∣ m := Nat.dvd_of_mod_eq_zero h4
    have hmu_crit : mu z < (Alg).crit (num (Alg) z m) :=
      (mu_lt_gamma_two_local z).trans_le (crit_num_ge_of_dvd_local z hm0 hdvd4)
    have hc_dead : γ z 8 ≤ (Alg).act (num (Alg) z (a8 m 3)) (mu z) :=
      dead_mu_eight z hc0 hc256 hc4 hc1 hc2 hc3 hc15 hc14 hc31 hc47 hc63
    rw [← act_num_three_mu z]
    exact act_num_ge_eight_of_a8_comp_rhs z hm0 hm256 (by decide) (by decide) rfl hmu_crit hc_dead
  · -- `m = 66 = 64 * 2`, `γ 7 ≤ 2(μ₄)`
    have h2ge : γ z 7 ≤ (Alg).act (num (Alg) z 2) (mu4 z) := by
      have hiff := act_num_two_lt_gamma_seven_iff z (mu4 z)
      exact not_lt.mp (fun h => (act_num_four_sigma_lt_mu4 z).not_ge (hiff.mp h).le)
    obtain ⟨hc64, h64_g7⟩ := s_shift_props z (s := 64) (by simp)
    have hmu4_c64 : mu4 z < (Alg).crit (num (Alg) z 64) :=
      ((mu4_lt_mu3 z).trans (mu3_lt_gamma_four z)).trans_le hc64
    exact act_num_ge_eight_of_a8_comp z (a := 64) (b := 2) (c := 66)
      (by decide) (by decide) (by decide) (by decide) (by decide) hmu4_c64
      (h64_g7.trans (((Alg).act_strictMono (num (Alg) z 64)).monotone h2ge))
  · -- `m = 130 = 128 * 2`, `γ 7 ≤ 2(μ₄)`
    have h2ge : γ z 7 ≤ (Alg).act (num (Alg) z 2) (mu4 z) := by
      have hiff := act_num_two_lt_gamma_seven_iff z (mu4 z)
      exact not_lt.mp (fun h => (act_num_four_sigma_lt_mu4 z).not_ge (hiff.mp h).le)
    obtain ⟨hc128, h128_g7⟩ := s_shift_props z (s := 128) (by simp)
    have hmu4_c128 : mu4 z < (Alg).crit (num (Alg) z 128) :=
      ((mu4_lt_mu3 z).trans (mu3_lt_gamma_four z)).trans_le hc128
    exact act_num_ge_eight_of_a8_comp z (a := 128) (b := 2) (c := 130)
      (by decide) (by decide) (by decide) (by decide) (by decide) hmu4_c128
      (h128_g7.trans (((Alg).act_strictMono (num (Alg) z 128)).monotone h2ge))
  · -- `m = 83 = 64 * 19`, `γ 7 ≤ 19(μ₄)`
    have h19ge : γ z 7 ≤ (Alg).act (num (Alg) z 19) (mu4 z) := by
      have hiff := act_num_nineteen_lt_gamma_seven_iff z ((mu4_lt_mu3 z).trans (mu3_lt_gamma_four z))
      exact not_lt.mp (fun h => (lt_irrefl (mu4 z)) (hiff.mp h))
    obtain ⟨hc64, h64_g7⟩ := s_shift_props z (s := 64) (by simp)
    have hmu4_c64 : mu4 z < (Alg).crit (num (Alg) z 64) :=
      ((mu4_lt_mu3 z).trans (mu3_lt_gamma_four z)).trans_le hc64
    exact act_num_ge_eight_of_a8_comp z (a := 64) (b := 19) (c := 83)
      (by decide) (by decide) (by decide) (by decide) (by decide) hmu4_c64
      (h64_g7.trans (((Alg).act_strictMono (num (Alg) z 64)).monotone h19ge))
  · -- `m = 99 = 64 * 35`, `γ 7 ≤ 35(μ₄)`
    have h35ge : γ z 7 ≤ (Alg).act (num (Alg) z 35) (mu4 z) := by
      have hiff := act_num_thirtyfive_lt_gamma_seven_iff z ((mu4_lt_mu3 z).trans (mu3_lt_gamma_four z))
      exact not_lt.mp (fun h => (lt_irrefl (mu4 z)) (hiff.mp h))
    obtain ⟨hc64, h64_g7⟩ := s_shift_props z (s := 64) (by simp)
    have hmu4_c64 : mu4 z < (Alg).crit (num (Alg) z 64) :=
      ((mu4_lt_mu3 z).trans (mu3_lt_gamma_four z)).trans_le hc64
    exact act_num_ge_eight_of_a8_comp z (a := 64) (b := 35) (c := 99)
      (by decide) (by decide) (by decide) (by decide) (by decide) hmu4_c64
      (h64_g7.trans (((Alg).act_strictMono (num (Alg) z 64)).monotone h35ge))
  · -- `m = 147 = 128 * 19`, `γ 7 ≤ 19(μ₄)`
    have h19ge : γ z 7 ≤ (Alg).act (num (Alg) z 19) (mu4 z) := by
      have hiff := act_num_nineteen_lt_gamma_seven_iff z ((mu4_lt_mu3 z).trans (mu3_lt_gamma_four z))
      exact not_lt.mp (fun h => (lt_irrefl (mu4 z)) (hiff.mp h))
    obtain ⟨hc128, h128_g7⟩ := s_shift_props z (s := 128) (by simp)
    have hmu4_c128 : mu4 z < (Alg).crit (num (Alg) z 128) :=
      ((mu4_lt_mu3 z).trans (mu3_lt_gamma_four z)).trans_le hc128
    exact act_num_ge_eight_of_a8_comp z (a := 128) (b := 19) (c := 147)
      (by decide) (by decide) (by decide) (by decide) (by decide) hmu4_c128
      (h128_g7.trans (((Alg).act_strictMono (num (Alg) z 128)).monotone h19ge))
  · -- `m = 163 = 128 * 35`, `γ 7 ≤ 35(μ₄)`
    have h35ge : γ z 7 ≤ (Alg).act (num (Alg) z 35) (mu4 z) := by
      have hiff := act_num_thirtyfive_lt_gamma_seven_iff z ((mu4_lt_mu3 z).trans (mu3_lt_gamma_four z))
      exact not_lt.mp (fun h => (lt_irrefl (mu4 z)) (hiff.mp h))
    obtain ⟨hc128, h128_g7⟩ := s_shift_props z (s := 128) (by simp)
    have hmu4_c128 : mu4 z < (Alg).crit (num (Alg) z 128) :=
      ((mu4_lt_mu3 z).trans (mu3_lt_gamma_four z)).trans_le hc128
    exact act_num_ge_eight_of_a8_comp z (a := 128) (b := 35) (c := 163)
      (by decide) (by decide) (by decide) (by decide) (by decide) hmu4_c128
      (h128_g7.trans (((Alg).act_strictMono (num (Alg) z 128)).monotone h35ge))

end Stage8Thresholds

/-! ## Section 4. Unconditional Stage-8 `[μ₃, γ 4)` Atlas Rigidity -/

section UpperMu3Band8AtlasSection

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}

local notation "Alg" => universeAlgebra ho
local notation "γ" => gamma (universeAlgebra ho)

/-- Rank map for `[μ₃, μ₂) ∩ range(num 2)` at stage 8:
    3 live levels `x < 15(x) < 12(x) = 2(x) < γ 8`. -/
def rk8_R9a (a : Letters 8) : Option ℕ :=
  let m := a.val + 1
  if 16 ∣ m then some 0
  else if m = 15 then some 1
  else if m = 12 ∨ m = 2 then some 2
  else none

/-- Rank map for `[μ₃, μ₂) \ range(num 2)` at stage 8:
    4 live levels `x < 15(x) < 12(x) < 2(x) < γ 8`. -/
def rk8_R9b (a : Letters 8) : Option ℕ :=
  let m := a.val + 1
  if 16 ∣ m then some 0
  else if m = 15 then some 1
  else if m = 12 then some 2
  else if m = 2 then some 3
  else none

/-- Rank map for `[μ₂, γ 4)` at stage 8:
    2 live levels `x < 15(x) < γ 8`. -/
def rk8_R10 (a : Letters 8) : Option ℕ :=
  let m := a.val + 1
  if 16 ∣ m then some 0
  else if m = 15 then some 1
  else none

/-- Canonical 3-element stage-8 atlas for `[μ₃, γ 4)`. -/
def canonicalUpperMu3Band8Atlas : Finset (Signature 8) :=
  {GeminiRecoverMuBandEight.sigOfRank 8 rk8_R9a,
   GeminiRecoverMuBandEight.sigOfRank 8 rk8_R9b,
   GeminiRecoverMuBandEight.sigOfRank 8 rk8_R10}

theorem canonicalUpperMu3Band8Atlas_card : canonicalUpperMu3Band8Atlas.card = 3 := by
  have h1 : GeminiRecoverMuBandEight.sigOfRank 8 rk8_R9a ≠
      GeminiRecoverMuBandEight.sigOfRank 8 rk8_R9b := by
    intro h
    have hsnd := congrFun (congrFun (congrArg Prod.snd h) ⟨11, by decide⟩) ⟨1, by decide⟩
    simp [GeminiRecoverMuBandEight.sigOfRank, rk8_R9a, rk8_R9b] at hsnd
  have h2 : GeminiRecoverMuBandEight.sigOfRank 8 rk8_R9a ≠
      GeminiRecoverMuBandEight.sigOfRank 8 rk8_R10 := by
    intro h
    have hfst := congrFun (congrArg Prod.fst h) ⟨11, by decide⟩
    simp [GeminiRecoverMuBandEight.sigOfRank, rk8_R9a, rk8_R10] at hfst
  have h3 : GeminiRecoverMuBandEight.sigOfRank 8 rk8_R9b ≠
      GeminiRecoverMuBandEight.sigOfRank 8 rk8_R10 := by
    intro h
    have hfst := congrFun (congrArg Prod.fst h) ⟨11, by decide⟩
    simp [GeminiRecoverMuBandEight.sigOfRank, rk8_R9b, rk8_R10] at hfst
  simp [canonicalUpperMu3Band8Atlas, h1, h2, h3]

/-- The stage-8 atlas restricted to `[μ₃, γ 4)`. -/
noncomputable def UpperMu3Band8Atlas (z : Self ho) : Set (Signature 8) :=
  {s | ∃ x : Set.Iio o, mu3 z ≤ x ∧ x < γ z 4 ∧ sig z 8 x = s}

private theorem sig_eq_sigOfRank_local (z : Self ho) (K : ℕ) (x : Set.Iio o)
    (v : ℕ → Set.Iio o) (rk : Letters 8 → Option ℕ)
    (hv_mono : ∀ i j, i < j → j < K → v i < v j)
    (hv_lt : ∀ i, i < K → v i < γ z 8)
    (hmatch : ∀ a : Letters 8, match rk a with
      | none => γ z 8 ≤ output z 8 a x
      | some r => r < K ∧ output z 8 a x = v r) :
    sig z 8 x = GeminiRecoverMuBandEight.sigOfRank 8 rk := by
  have hv_lt_iff : ∀ i j, i < K → j < K → (v i < v j ↔ i < j) := by
    intro i j hi hj
    constructor
    · intro h
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hij
      · exact (lt_irrefl _ h).elim
      · exact ((hv_mono j i hji hi).trans h |> lt_irrefl _).elim
    · intro hij; exact hv_mono i j hij hj
  ext a b
  · simp only [sig, GeminiRecoverMuBandEight.sigOfRank]
    have ha := hmatch a
    cases hr : rk a with
    | none => rw [hr] at ha; simp [ha.not_gt]
    | some r => rw [hr] at ha; simp [ha.2, hv_lt r ha.1]
  · simp only [sig, GeminiRecoverMuBandEight.sigOfRank]
    have ha := hmatch a; have hb := hmatch b
    cases hra : rk a with
    | none => rw [hra] at ha; simp [ha.not_gt]
    | some r1 =>
      rw [hra] at ha
      cases hrb : rk b with
      | none => rw [hrb] at hb; simp [hb.not_gt]
      | some r2 =>
        rw [hrb] at hb
        simp [ha.2, hb.2, hv_lt r1 ha.1, hv_lt r2 hb.1, hv_lt_iff r1 r2 ha.1 hb.1]

/-- Helper: every numeral outside `{16 ∣ m, 2, 12, 15}` is dead on `[μ₃, γ 4)`. -/
private theorem dead_on_mu3_gamma4 (z : Self ho) {m : ℕ} (hm0 : 0 < m) (hm256 : m ≤ 256)
    (h16 : ¬ 16 ∣ m) (h15 : m ≠ 15) (h12 : m ≠ 12) (h2 : m ≠ 2)
    {x : Set.Iio o} (hlo : mu3 z ≤ x) (hhi : x < γ z 4) :
    γ z 8 ≤ (Alg).act (num (Alg) z m) x := by
  by_cases hlive : isMu4Live8 m = false
  · exact (dead_mu4_eight z hm0 hm256 hlive).trans
      (((Alg).act_strictMono (num (Alg) z m)).monotone ((mu4_lt_mu3 z).le.trans hlo))
  · have htrue : isMu4Live8 m = true := Bool.eq_true_of_not_eq_false hlive
    simp only [isMu4Live8, Bool.or_eq_true, beq_iff_eq] at htrue
    have h16' : m % 16 ≠ 0 := fun h => h16 (Nat.dvd_of_mod_eq_zero h)
    have hcases : m = 3 ∨ (m = 19 ∨ m = 35 ∨ m = 51 ∨ m = 67 ∨ m = 131 ∨ m = 195 ∨
        m = 28 ∨ m = 44 ∨ m = 60 ∨ m = 76 ∨ m = 140 ∨ m = 204) := by
      omega
    rcases hcases with rfl | hder
    · exact not_lt.mp (fun h => hlo.not_gt ((act_num_three_lt_gamma_eight_iff z x).mp h))
    · exact not_lt.mp (fun h => hlo.not_gt ((act_num_derived_mu3_lt_gamma_eight_iff z hder hhi).mp h))

/-- Helper: on `[μ₃, μ₂)`, `12(x) = 2(x)` iff `x ∈ range(num 2)`, and `12(x) < 2(x)` iff `x ∉ range(num 2)`. -/
private theorem act_num_twelve_vs_two_on_mu3_mu2 (z : Self ho) {x : Set.Iio o}
    (hlt : x < mu2 z) :
    ((∃ u : Set.Iio o, (Alg).act (num (Alg) z 2) u = x) →
      (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 2) x) ∧
    ((¬ ∃ u : Set.Iio o, (Alg).act (num (Alg) z 2) u = x) →
      (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 2) x) := by
  have h12lt : (Alg).act (num (Alg) z 12) x < γ z 8 :=
    (act_num_twelve_lt_gamma_eight_iff z x).mpr hlt
  have hag := agree_a8_lt z h12lt (a := 2) (b := 2) (c := 12)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12eq : (Alg).act ((Alg).app (num (Alg) z 2) (num (Alg) z 2)) x =
      (Alg).act (num (Alg) z 12) x :=
    hag.act x (.inr le_rfl)
  constructor
  · intro hmem
    rw [← h12eq]
    exact (self_app_eq_iff_mem_range (num (Alg) z 2) x).mpr hmem
  · intro hnmem
    rw [← h12eq]
    exact (self_app_lt_iff_not_mem_range (num (Alg) z 2) x).mpr hnmem

/-- Stage-8 signature on `[μ₃, μ₂) ∩ range(num 2)` equals `sigOfRank 8 rk8_R9a`. -/
theorem sig8_eq_R9a (z : Self ho) {x : Set.Iio o}
    (hlo : mu3 z ≤ x) (hlt : x < mu2 z)
    (hmem : ∃ u : Set.Iio o, (Alg).act (num (Alg) z 2) u = x) :
    sig z 8 x = GeminiRecoverMuBandEight.sigOfRank 8 rk8_R9a := by
  have hhi : x < γ z 4 := hlt.trans (mu2_lt_gamma_four z)
  have h15_lo : x < (Alg).act (num (Alg) z 15) x :=
    hhi.trans ((RealizeAbstractTables.strict (Alg) z (by decide : 4 < 7)).trans
      (act_num_fifteen_mem_gamma_seven_eight z ((mu4_lt_mu3 z).le.trans hlo) hhi).1)
  have h15_12 : (Alg).act (num (Alg) z 15) x < (Alg).act (num (Alg) z 12) x :=
    (act_num_fifteen_lt_twelve_mu3 z hhi).trans_le
      (((Alg).act_strictMono (num (Alg) z 12)).monotone hlo)
  have h12_lt8 : (Alg).act (num (Alg) z 12) x < γ z 8 :=
    (act_num_twelve_lt_gamma_eight_iff z x).mpr hlt
  have h12_eq_2 : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 2) x :=
    (act_num_twelve_vs_two_on_mu3_mu2 z hlt).1 hmem
  let v : ℕ → Set.Iio o
    | 0 => x
    | 1 => (Alg).act (num (Alg) z 15) x
    | _ => (Alg).act (num (Alg) z 12) x
  refine sig_eq_sigOfRank_local z 3 x v rk8_R9a ?_ ?_ ?_
  · intro i j hij hj
    have hi : i < 3 := by omega
    interval_cases i <;> interval_cases j
    · exact h15_lo
    · exact h15_lo.trans h15_12
    · exact h15_12
  · intro i hi
    interval_cases i
    · exact hhi.trans (RealizeAbstractTables.strict (Alg) z (by decide : 4 < 8))
    · exact h15_12.trans h12_lt8
    · exact h12_lt8
  · intro a
    set m := a.val + 1
    have hm0 : 0 < m := by omega
    have hm256 : m ≤ 256 := by have := a.isLt; change a.val < 256 at this; omega
    change match rk8_R9a a with
      | none => γ z 8 ≤ (Alg).act (num (Alg) z m) x
      | some r => r < 3 ∧ (Alg).act (num (Alg) z m) x = v r
    unfold rk8_R9a
    dsimp only
    split_ifs with h16 h15 h122
    · exact ⟨by decide, (Alg).crit_fix _ _
        (hhi.trans_le (crit_num_ge_of_dvd_local z hm0 h16))⟩
    · rw [show m = 15 from h15]; exact ⟨by decide, rfl⟩
    · rcases h122 with h12 | h2
      · rw [show m = 12 from h12]; exact ⟨by decide, rfl⟩
      · rw [show m = 2 from h2]; exact ⟨by decide, h12_eq_2.symm⟩
    · push Not at h122
      exact dead_on_mu3_gamma4 z hm0 hm256 h16 h15 h122.1 h122.2 hlo hhi

/-- Stage-8 signature on `[μ₃, μ₂) \ range(num 2)` equals `sigOfRank 8 rk8_R9b`. -/
theorem sig8_eq_R9b (z : Self ho) {x : Set.Iio o}
    (hlo : mu3 z ≤ x) (hlt : x < mu2 z)
    (hnmem : ¬ ∃ u : Set.Iio o, (Alg).act (num (Alg) z 2) u = x) :
    sig z 8 x = GeminiRecoverMuBandEight.sigOfRank 8 rk8_R9b := by
  have hhi : x < γ z 4 := hlt.trans (mu2_lt_gamma_four z)
  have h15_lo : x < (Alg).act (num (Alg) z 15) x :=
    hhi.trans ((RealizeAbstractTables.strict (Alg) z (by decide : 4 < 7)).trans
      (act_num_fifteen_mem_gamma_seven_eight z ((mu4_lt_mu3 z).le.trans hlo) hhi).1)
  have h15_12 : (Alg).act (num (Alg) z 15) x < (Alg).act (num (Alg) z 12) x :=
    (act_num_fifteen_lt_twelve_mu3 z hhi).trans_le
      (((Alg).act_strictMono (num (Alg) z 12)).monotone hlo)
  have h12_2 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 2) x :=
    (act_num_twelve_vs_two_on_mu3_mu2 z hlt).2 hnmem
  have h2_lt8 : (Alg).act (num (Alg) z 2) x < γ z 8 :=
    (act_num_two_lt_gamma_eight_iff z x).mpr hlt
  let v : ℕ → Set.Iio o
    | 0 => x
    | 1 => (Alg).act (num (Alg) z 15) x
    | 2 => (Alg).act (num (Alg) z 12) x
    | _ => (Alg).act (num (Alg) z 2) x
  refine sig_eq_sigOfRank_local z 4 x v rk8_R9b ?_ ?_ ?_
  · intro i j hij hj
    have hi : i < 4 := by omega
    interval_cases i <;> interval_cases j
    · exact h15_lo
    · exact h15_lo.trans h15_12
    · exact (h15_lo.trans h15_12).trans h12_2
    · exact h15_12
    · exact h15_12.trans h12_2
    · exact h12_2
  · intro i hi
    interval_cases i
    · exact hhi.trans (RealizeAbstractTables.strict (Alg) z (by decide : 4 < 8))
    · exact (h15_12.trans h12_2).trans h2_lt8
    · exact h12_2.trans h2_lt8
    · exact h2_lt8
  · intro a
    set m := a.val + 1
    have hm0 : 0 < m := by omega
    have hm256 : m ≤ 256 := by have := a.isLt; change a.val < 256 at this; omega
    change match rk8_R9b a with
      | none => γ z 8 ≤ (Alg).act (num (Alg) z m) x
      | some r => r < 4 ∧ (Alg).act (num (Alg) z m) x = v r
    unfold rk8_R9b
    dsimp only
    split_ifs with h16 h15 h12 h2
    · exact ⟨by decide, (Alg).crit_fix _ _
        (hhi.trans_le (crit_num_ge_of_dvd_local z hm0 h16))⟩
    · rw [show m = 15 from h15]; exact ⟨by decide, rfl⟩
    · rw [show m = 12 from h12]; exact ⟨by decide, rfl⟩
    · rw [show m = 2 from h2]; exact ⟨by decide, rfl⟩
    · exact dead_on_mu3_gamma4 z hm0 hm256 h16 h15 h12 h2 hlo hhi

/-- Stage-8 signature on `[μ₂, γ 4)` equals `sigOfRank 8 rk8_R10`. -/
theorem sig8_eq_R10 (z : Self ho) {x : Set.Iio o}
    (hlo : mu2 z ≤ x) (hhi : x < γ z 4) :
    sig z 8 x = GeminiRecoverMuBandEight.sigOfRank 8 rk8_R10 := by
  have hmu3_le : mu3 z ≤ x := (mu3_lt_mu2 z).le.trans hlo
  have h15_lo : x < (Alg).act (num (Alg) z 15) x :=
    hhi.trans ((RealizeAbstractTables.strict (Alg) z (by decide : 4 < 7)).trans
      (act_num_fifteen_mem_gamma_seven_eight z ((mu4_lt_mu3 z).le.trans hmu3_le) hhi).1)
  have h15_lt8 : (Alg).act (num (Alg) z 15) x < γ z 8 :=
    (act_num_fifteen_mem_gamma_seven_eight z ((mu4_lt_mu3 z).le.trans hmu3_le) hhi).2
  let v : ℕ → Set.Iio o
    | 0 => x
    | _ => (Alg).act (num (Alg) z 15) x
  refine sig_eq_sigOfRank_local z 2 x v rk8_R10 ?_ ?_ ?_
  · intro i j hij hj
    have hi : i < 2 := by omega
    interval_cases i <;> interval_cases j
    exact h15_lo
  · intro i hi
    interval_cases i
    · exact hhi.trans (RealizeAbstractTables.strict (Alg) z (by decide : 4 < 8))
    · exact h15_lt8
  · intro a
    set m := a.val + 1
    have hm0 : 0 < m := by omega
    have hm256 : m ≤ 256 := by have := a.isLt; change a.val < 256 at this; omega
    change match rk8_R10 a with
      | none => γ z 8 ≤ (Alg).act (num (Alg) z m) x
      | some r => r < 2 ∧ (Alg).act (num (Alg) z m) x = v r
    unfold rk8_R10
    dsimp only
    split_ifs with h16 h15
    · exact ⟨by decide, (Alg).crit_fix _ _
        (hhi.trans_le (crit_num_ge_of_dvd_local z hm0 h16))⟩
    · rw [show m = 15 from h15]; exact ⟨by decide, rfl⟩
    · by_cases h12 : m = 12
      · rw [h12]
        exact not_lt.mp (fun h => hlo.not_gt ((act_num_twelve_lt_gamma_eight_iff z x).mp h))
      · by_cases h2 : m = 2
        · rw [h2]
          exact not_lt.mp (fun h => hlo.not_gt ((act_num_two_lt_gamma_eight_iff z x).mp h))
        · exact dead_on_mu3_gamma4 z hm0 hm256 h16 h15 h12 h2 hmu3_le hhi

/-- Inhabitance witness for `rk8_R9b`: `x = μ₃ + γ 1 ∈ [μ₃, μ₂) \ range(num 2)`. -/
private theorem witness_R9b (z : Self ho) :
    ∃ x : Set.Iio o, mu3 z ≤ x ∧ x < mu2 z ∧ ¬ ∃ u : Set.Iio o, (Alg).act (num (Alg) z 2) u = x := by
  have hc2 : (Alg).crit (num (Alg) z 2) = γ z 1 :=
    crit_num_eq_gamma_of_a8 z (m := 2) (k := 1) (by decide) (by decide) (by decide)
  have hc4 : (Alg).crit (num (Alg) z 4) = γ z 2 :=
    crit_num_eq_gamma_of_a8 z (m := 4) (k := 2) (by decide) (by decide) (by decide)
  have hsum_lt_g2 : (mu z).val + (γ z 1).val < (γ z 2).val := by
    have h := add_lt_crit (num (Alg) z 4)
      (by rw [hc4]; exact mu_lt_gamma_two_local z)
      (by rw [hc4]; exact RealizeAbstractTables.strict (Alg) z (by decide : 1 < 2))
    rwa [hc4] at h
  let w : Set.Iio o := ⟨(mu z).val + (γ z 1).val, hsum_lt_g2.trans (γ z 2).prop⟩
  have hw_lt_g2 : w < γ z 2 := hsum_lt_g2
  have h2w_lt_mu2 : (Alg).act (num (Alg) z 2) w < mu2 z := by
    refine act_z_lt_mu (num (Alg) z 2) ?_
    change w < (Alg).act (num (Alg) z 2) ((Alg).crit (num (Alg) z 2))
    rw [k1_num2 z]
    exact hw_lt_g2
  have h2w_eq : ((Alg).act (num (Alg) z 2) w).val = (mu3 z).val + (γ z 2).val := by
    have hadd := act_add (num (Alg) z 2) (mu z) (γ z 1) (hsum_lt_g2.trans (γ z 2).prop)
    have h2g1 : (Alg).act (num (Alg) z 2) (γ z 1) = γ z 2 := by
      rw [← hc2]; exact k1_num2 z
    rw [act_num_two_mu z, h2g1] at hadd
    exact hadd
  have hx_lt_o : (mu3 z).val + (γ z 1).val < o := by
    have hlt : (mu3 z).val + (γ z 1).val < (mu3 z).val + (γ z 2).val :=
      (add_lt_add_iff_left (mu3 z).val).2 (RealizeAbstractTables.strict (Alg) z (by decide : 1 < 2))
    rw [← h2w_eq] at hlt
    exact hlt.trans ((Alg).act (num (Alg) z 2) w).prop
  let x : Set.Iio o := ⟨(mu3 z).val + (γ z 1).val, hx_lt_o⟩
  refine ⟨x, ?_, ?_, ?_⟩
  · change (mu3 z).val ≤ (mu3 z).val + (γ z 1).val
    exact le_self_add
  · have hlt : x < (Alg).act (num (Alg) z 2) w := by
      change (mu3 z).val + (γ z 1).val < ((Alg).act (num (Alg) z 2) w).val
      rw [h2w_eq]
      exact (add_lt_add_iff_left (mu3 z).val).2 (RealizeAbstractTables.strict (Alg) z (by decide : 1 < 2))
    exact hlt.trans h2w_lt_mu2
  · rintro ⟨u, hu⟩
    have hmu_lt_u : mu z < u := by
      have hgt : (Alg).act (num (Alg) z 2) (mu z) < (Alg).act (num (Alg) z 2) u := by
        rw [act_num_two_mu z, hu]
        change (mu3 z).val < (mu3 z).val + (γ z 1).val
        have h0 : (0 : Ordinal.{u}) < (γ z 0).val := Strong.positive z.prop
        have hpos : (0 : Ordinal.{u}) < (γ z 1).val :=
          h0.trans (RealizeAbstractTables.strict (Alg) z (by decide : 0 < 1))
        have h := (add_lt_add_iff_left (mu3 z).val).2 hpos
        rwa [add_zero] at h
      exact ((Alg).act_strictMono (num (Alg) z 2)).lt_iff_lt.mp hgt
    let δval : Ordinal.{u} := u.val - (mu z).val
    have hδ : (mu z).val + δval = u.val := Ordinal.add_sub_cancel_of_le hmu_lt_u.le
    have hδ_lt_o : δval < o := (le_add_self : δval ≤ (mu z).val + δval).trans_lt (hδ.symm ▸ u.prop)
    let δ : Set.Iio o := ⟨δval, hδ_lt_o⟩
    have hadd := act_add (num (Alg) z 2) (mu z) δ (hδ.symm ▸ u.prop)
    have hu_eq : (⟨(mu z).val + δ.val, hδ.symm ▸ u.prop⟩ : Set.Iio o) = u := Subtype.ext hδ
    rw [hu_eq, hu, act_num_two_mu z] at hadd
    have h2δ : ((Alg).act (num (Alg) z 2) δ).val = (γ z 1).val :=
      le_antisymm ((add_le_add_iff_left (mu3 z).val).1 hadd.symm.le)
        ((add_le_add_iff_left (mu3 z).val).1 hadd.symm.ge)
    rcases lt_or_ge δ (γ z 1) with hlt | hge
    · have hfix : (Alg).act (num (Alg) z 2) δ = δ :=
        (Alg).crit_fix (num (Alg) z 2) δ (by rw [hc2]; exact hlt)
      rw [hfix] at h2δ
      exact hlt.ne (Subtype.ext h2δ)
    · have h2g1 : (Alg).act (num (Alg) z 2) (γ z 1) = γ z 2 := by
        rw [← hc2]; exact k1_num2 z
      have hge2 : γ z 2 ≤ (Alg).act (num (Alg) z 2) δ := by
        rw [← h2g1]; exact ((Alg).act_strictMono (num (Alg) z 2)).monotone hge
      have hlt2 : (γ z 1).val < (γ z 2).val := RealizeAbstractTables.strict (Alg) z (by decide : 1 < 2)
      exact (hlt2.trans_le hge2).ne h2δ.symm

/-- **Unconditional Stage-8 `[μ₃, γ 4)` Atlas Rigidity**:
    For every limit ordinal `o` and every strong mover `z : Self ho`,
    `UpperMu3Band8Atlas z` equals the 3-element canonical set `{R9a, R9b, R10}`. -/
theorem upperMu3Band8Atlas_eq_canonical (z : Self ho) :
    UpperMu3Band8Atlas z = (canonicalUpperMu3Band8Atlas : Set (Signature 8)) := by
  ext s
  simp only [UpperMu3Band8Atlas, Set.mem_setOf_eq, canonicalUpperMu3Band8Atlas,
    Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hlo, hhi, rfl⟩
    rcases lt_or_ge x (mu2 z) with hlt | hge
    · by_cases hmem : ∃ u : Set.Iio o, (Alg).act (num (Alg) z 2) u = x
      · exact Or.inl (sig8_eq_R9a z hlo hlt hmem)
      · exact Or.inr (Or.inl (sig8_eq_R9b z hlo hlt hmem))
    · exact Or.inr (Or.inr (sig8_eq_R10 z hge hhi))
  · rintro (rfl | rfl | rfl)
    · exact ⟨mu3 z, le_rfl, mu3_lt_gamma_four z,
        sig8_eq_R9a z le_rfl (mu3_lt_mu2 z) ⟨mu z, act_num_two_mu z⟩⟩
    · obtain ⟨x, hlo, hlt, hnmem⟩ := witness_R9b z
      exact ⟨x, hlo, hlt.trans (mu2_lt_gamma_four z), sig8_eq_R9b z hlo hlt hnmem⟩
    · exact ⟨mu2 z, (mu3_lt_mu2 z).le, mu2_lt_gamma_four z,
        sig8_eq_R10 z le_rfl (mu2_lt_gamma_four z)⟩

/-- **Unconditional Mover- and Rank-Independence of `UpperMu3Band8Atlas`**:
    For any two limit ordinals `o, o'` and strong movers `z : Self ho`, `z' : Self ho'`,
    `UpperMu3Band8Atlas z = UpperMu3Band8Atlas z'`. -/
theorem upperMu3Band8Atlas_eq (z : Self ho) (z' : Self ho') :
    UpperMu3Band8Atlas z = UpperMu3Band8Atlas z' := by
  rw [upperMu3Band8Atlas_eq_canonical z, upperMu3Band8Atlas_eq_canonical z']

/-- **Stage-8 Separating-Point Exclusion for `[μ₃, γ 4)`**:
    No source point `x ∈ [μ₃, γ 4)` can separate `Atlas z 8` from `Atlas z' 8`. -/
theorem separating_not_in_mu3_gamma4_stage_eight (z : Self ho) (z' : Self ho')
    {x : Set.Iio o} (hlo : mu3 z ≤ x) (hhi : x < γ z 4) :
    sig z 8 x ∈ Atlas z' 8 := by
  have hmem : sig z 8 x ∈ UpperMu3Band8Atlas z' := by
    rw [← upperMu3Band8Atlas_eq z z']
    exact ⟨x, hlo, hhi, rfl⟩
  obtain ⟨y, _, _, hy⟩ := hmem
  exact ⟨y, hy⟩

end UpperMu3Band8AtlasSection

end LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight

#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_one_mu
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.mu3_lt_mu2
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.mu2_lt_gamma_four
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_twelve_mu3
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_two_mu3
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_three_lt_gamma_eight_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_twelve_lt_gamma_eight_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_two_lt_gamma_eight_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_fifteen_mem_gamma_seven_eight
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.act_num_derived_mu3_lt_gamma_eight_iff
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.dead_mu4_eight
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.canonicalUpperMu3Band8Atlas_card
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.upperMu3Band8Atlas_eq_canonical
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.upperMu3Band8Atlas_eq
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeUpperEight.separating_not_in_mu3_gamma4_stage_eight
