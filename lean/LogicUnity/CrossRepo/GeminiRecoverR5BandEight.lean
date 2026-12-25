import LogicUnity.CrossRepo.GeminiRecoverAtlasBridge
import LogicUnity.CrossRepo.GeminiRecoverTwoPoints

/-!
# RECOVER: Unconditional Stage-8 Rigidity on the `[γ 2, σ)` (`R5a..R5e`) Band

Advances Row 12 of `BLOCKED-OPUS56.md` (Queue target `RECOVER` in `ROADMAP.md`) at stage
`n = 8` (`256` numerals, strict ceiling `γ 8`) by settling the entire `[γ 2, sigma z)`
(`R5a..R5e`) band unconditionally across arbitrary limit ranks `o, o'` (in arbitrary
universes `u, v`) and arbitrary unrelated strong movers `z : Self ho`, `z' : Self ho'`:

1. **Exact Stage-8 Classification of `[γ 2, σ)`**:
   - Every point `x ∈ [γ 2, sigma z)` has exactly `111` live letters and `145` dead letters
     (every numeral not in the `111`-element live set satisfies `a8 m 4 = 256`, hence
     `m(x) ≥ m(γ 2) ≥ γ 8`).
   - The 111 live letters decompose into:
     * `m % 8 = 0` (32 numerals): all evaluate to `x < γ 3`;
     * `m % 16 = 4` (16 numerals): all evaluate to `4(x) ∈ [γ 3, γ 4)`;
     * `16 * q + b` for `0 ≤ q ≤ 14` and `b ∈ {12, 3, 2, 1}` (60 numerals), splitting into
       four monotone tiers under `16q`:
       - Tier 1 (`q % 2 = 0`, 8/base): `b(x) ∈ [γ 4, γ 5)`;
       - Tier 2 (`q % 4 = 1`, 4/base): `16(b(x)) ∈ [γ 5, γ 6)`;
       - Tier 3 (`q % 8 = 3`, 2/base): `48(b(x)) ∈ [γ 6, γ 7)`;
       - Tier 4 (`q = 7`, 1/base): `112(b(x)) = 64(48(b(x))) ∈ [γ 7, γ 8)`;
     * `m ∈ {15, 79, 143}` (3 numerals): `143(x) = 15(x) < γ 7` and `79(x) = 64(15(x)) < γ 8`.
       - On `R5a` (`x ∈ range(z^2)`), `15(x) = 48(b(x))` and `79(x) = 112(b(x))` (6 strict
         rank classes `0..5`).
       - On `R5b, R5c, R5d, R5e` (`x ∉ range(z^2)`), `48(b(x)) < 15(x) < γ 7` and
         `112(b(x)) < 79(x) < γ 8` (16, 16, 20, 20 strict rank classes respectively).
2. **Unconditional Stage-8 `[γ 2, σ)` Atlas Rigidity**:
   - `canonicalR5Atlas8_card : canonicalR5Atlas8.card = 5` (pure kernel `decide`, zero `native_decide`).
   - `r5BandAtlas_eight_eq_canonical : R5BandAtlas z 8 = (canonicalR5Atlas8 : Set (Signature 8))`.
   - `r5BandAtlas_eight_eq : R5BandAtlas z 8 = R5BandAtlas z' 8`.
   - `not_separating_in_R5_stage_eight`: no stage-8 separating point can lie in `[γ 2, sigma z)`.
-/

namespace LogicUnity.CrossRepo.GeminiRecoverR5BandEight

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables
open AppDyadicCritical hiding sig
open RoadRecover DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas DotRecoverFullOrbitAgeIff
open GeminiRecoverUnrelatedMovers2 hiding Letters Signature sig output Atlas
open GeminiRecoverAtlasBridge
open scoped Classical

universe u v

/-! ## Section 1. Pure-Kernel Verified Laver Tables `A_8` (`N = 256`) and `A_9` (`N = 512`, `a ≥ 64`) -/

section LaverTablesA8A9

private inductive BTree (α : Type) where
  | leaf : BTree α
  | node : α → BTree α → BTree α → BTree α

private abbrev L {α : Type} : BTree α := .leaf
private abbrev N {α : Type} : α → BTree α → BTree α → BTree α := .node

private def BTree.get {α : Type} (d : α) : BTree α → ℕ → α
  | .leaf, _ => d
  | .node v l r, n =>
    if n == 0 then v
    else if n % 2 == 0 then l.get d (n / 2)
    else r.get d (n / 2)

private def tblLookup (M : ℕ) (tbl : BTree (ℕ × BTree ℕ)) (a b : ℕ) : ℕ :=
  if a == M then b
  else
    let entry := tbl.get (0, .leaf) a
    entry.2.get 0 ((b - 1) % entry.1 + 1)

private def allRangeGo (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, k => p k && allRangeGo p n (k + 1)

private def allRange (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  allRangeGo p (hi - lo) lo

private theorem allRange_spec {lo hi : ℕ} {p : ℕ → Bool}
    (h : allRange lo hi p = true) {k : ℕ} (hlo : lo ≤ k) (hhi : k < hi) :
    p k = true := by
  unfold allRange at h
  have hgo : ∀ m start, allRangeGo p m start = true →
      ∀ j, start ≤ j → j < start + m → p j = true := by
    intro m
    induction m with
    | zero => intro start _ j h1 h2; omega
    | succ m ih =>
      intro start hm j h1 h2
      unfold allRangeGo at hm
      simp only [Bool.and_eq_true] at hm
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact hm.1
      · exact ih (start + 1) hm.2 j (by omega) (by omega)
  exact hgo (hi - lo) lo h k hlo (by omega)

private def checkRow (M : ℕ) (tbl : BTree (ℕ × BTree ℕ)) (a : ℕ) : Bool :=
  let entry := tbl.get (0, .leaf) a
  let len := entry.1
  let row := entry.2
  decide (0 < len) &&
  decide (len ≤ M) &&
  (row.get 0 1 == a + 1) &&
  (row.get 0 len == M) &&
  allRange 1 (len + 1) (fun b =>
    let v := row.get 0 b
    decide (a < v) && decide (v ≤ M)) &&
  allRange 1 len (fun b =>
    row.get 0 (b + 1) == tblLookup M tbl (row.get 0 b) (a + 1))

private def checkTable (M lo : ℕ) (tbl : BTree (ℕ × BTree ℕ)) : Bool :=
  allRange lo M (checkRow M tbl)

private theorem checkTable_spec {M lo : ℕ} {tbl : BTree (ℕ × BTree ℕ)}
    (hlo_pos : 1 ≤ lo) (hlo_le : lo ≤ M) (hok : checkTable M lo tbl = true) :
    ∀ a b, lo ≤ a → a ≤ M → 1 ≤ b → b ≤ M → value M a b = tblLookup M tbl a b := by
  intro a
  suffices h : ∀ d a, M - a = d → lo ≤ a → a ≤ M →
      ∀ b, 1 ≤ b → b ≤ M → value M a b = tblLookup M tbl a b from
    fun b ha1 ha2 hb1 hb2 => h (M - a) a rfl ha1 ha2 b hb1 hb2
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro a hd ha_lo ha_le b hb1 hb2
    rcases eq_or_lt_of_le ha_le with rfl | ha_lt
    · rw [(value_source a).top hb1 hb2]
      simp [tblLookup]
    · have hrow := allRange_spec hok ha_lo ha_lt
      unfold checkRow at hrow
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow
      rcases hrow with ⟨⟨⟨⟨⟨hlen_pos, hlen_le⟩, hfirst⟩, hlast⟩, hbounds⟩, hstep⟩
      set entry := tbl.get (0, .leaf) a
      set len := entry.1
      set row := entry.2
      have hlookup_a : ∀ c, tblLookup M tbl a c = row.get 0 ((c - 1) % len + 1) := by
        intro c
        simp only [tblLookup, beq_iff_eq, Nat.ne_of_lt ha_lt, ↓reduceIte]
        rfl
      rw [hlookup_a b]
      induction b with
      | zero => omega
      | succ k ihb =>
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rw [(value_source M).first (by omega) ha_lt]
          simpa using hfirst.symm
        · rw [(value_source M).next (by omega) ha_lt hk_pos (by omega)]
          rw [ihb hk_pos (by omega)]
          set r := (k - 1) % len + 1
          have hr1 : 1 ≤ r := by omega
          have hr_le : r ≤ len := by
            have := Nat.mod_lt (k - 1) hlen_pos; omega
          have hrb := allRange_spec hbounds hr1 (by omega : r < len + 1)
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hrb
          have hv_gt : a < row.get 0 r := hrb.1
          have hv_le : row.get 0 r ≤ M := hrb.2
          rw [ih (M - row.get 0 r) (by omega) (row.get 0 r) rfl (by omega) hv_le
              (a + 1) (by omega) (by omega)]
          rcases eq_or_lt_of_le hr_le with hr_eq | hr_lt
          · have hmod : k % len = 0 := by
              have hdiv := Nat.div_add_mod (k - 1) len
              have hkl : k = len * ((k - 1) / len + 1) := by
                have : (k - 1) % len = len - 1 := by omega
                rw [Nat.mul_add, Nat.mul_one]; omega
              rw [hkl, Nat.mul_mod_right]
            simp only [Nat.add_sub_cancel, hmod, zero_add]
            rw [hr_eq, hlast]
            simp [tblLookup, hfirst]
          · have hmod : k % len = (k - 1) % len + 1 := by
              have hdiv := Nat.div_add_mod (k - 1) len
              have hk_eq : k = ((k - 1) % len + 1) + len * ((k - 1) / len) := by omega
              conv_lhs => rw [hk_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
            simp only [Nat.add_sub_cancel, hmod]
            have hst := allRange_spec hstep hr1 hr_lt
            simp only [beq_iff_eq] at hst
            exact hst.symm

private def a8Tbl : BTree (ℕ × BTree ℕ) :=
  (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (128, (N 0 (N
  0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 160 L (N 224 L L))) (N 144 (N 0 L
  (N 208 L L)) (N 176 L (N 240 L L)))) (N 136 (N 0 (N 0 L (N 200 L L)) (N 168 L (N 232 L L))) (N 152
  (N 0 L (N 216 L L)) (N 184 L (N 248 L L))))) (N 132 (N 0 (N 0 (N 0 L (N 196 L L)) (N 164 L (N 228
  L L))) (N 148 (N 0 L (N 212 L L)) (N 180 L (N 244 L L)))) (N 140 (N 0 (N 0 L (N 204 L L)) (N 172 L
  (N 236 L L))) (N 156 (N 0 L (N 220 L L)) (N 188 L (N 252 L L)))))) (N 130 (N 0 (N 0 (N 0 (N 0 L (N
  194 L L)) (N 162 L (N 226 L L))) (N 146 (N 0 L (N 210 L L)) (N 178 L (N 242 L L)))) (N 138 (N 0 (N
  0 L (N 202 L L)) (N 170 L (N 234 L L))) (N 154 (N 0 L (N 218 L L)) (N 186 L (N 250 L L))))) (N 134
  (N 0 (N 0 (N 0 L (N 198 L L)) (N 166 L (N 230 L L))) (N 150 (N 0 L (N 214 L L)) (N 182 L (N 246 L
  L)))) (N 142 (N 0 (N 0 L (N 206 L L)) (N 174 L (N 238 L L))) (N 158 (N 0 L (N 222 L L)) (N 190 L
  (N 254 L L))))))) (N 129 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 193 L L)) (N 161 L (N 225 L L))) (N 145 (N
  0 L (N 209 L L)) (N 177 L (N 241 L L)))) (N 137 (N 0 (N 0 L (N 201 L L)) (N 169 L (N 233 L L))) (N
  153 (N 0 L (N 217 L L)) (N 185 L (N 249 L L))))) (N 133 (N 0 (N 0 (N 0 L (N 197 L L)) (N 165 L (N
  229 L L))) (N 149 (N 0 L (N 213 L L)) (N 181 L (N 245 L L)))) (N 141 (N 0 (N 0 L (N 205 L L)) (N
  173 L (N 237 L L))) (N 157 (N 0 L (N 221 L L)) (N 189 L (N 253 L L)))))) (N 131 (N 0 (N 0 (N 0 (N
  0 L (N 195 L L)) (N 163 L (N 227 L L))) (N 147 (N 0 L (N 211 L L)) (N 179 L (N 243 L L)))) (N 139
  (N 0 (N 0 L (N 203 L L)) (N 171 L (N 235 L L))) (N 155 (N 0 L (N 219 L L)) (N 187 L (N 251 L
  L))))) (N 135 (N 0 (N 0 (N 0 L (N 199 L L)) (N 167 L (N 231 L L))) (N 151 (N 0 L (N 215 L L)) (N
  183 L (N 247 L L)))) (N 143 (N 0 (N 0 L (N 207 L L)) (N 175 L (N 239 L L))) (N 159 (N 0 L (N 223 L
  L)) (N 191 L (N 255 L L))))))))) L L)) (N (128, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 128 L L)) (N 96 L (N 224 L L))) (N 80 (N 0 L (N 208 L L)) (N 112 L (N 240 L L)))) (N 72 (N
  0 (N 0 L (N 200 L L)) (N 104 L (N 232 L L))) (N 88 (N 0 L (N 216 L L)) (N 120 L (N 248 L L))))) (N
  68 (N 0 (N 0 (N 0 L (N 196 L L)) (N 100 L (N 228 L L))) (N 84 (N 0 L (N 212 L L)) (N 116 L (N 244
  L L)))) (N 76 (N 0 (N 0 L (N 204 L L)) (N 108 L (N 236 L L))) (N 92 (N 0 L (N 220 L L)) (N 124 L
  (N 252 L L)))))) (N 66 (N 0 (N 0 (N 0 (N 0 L (N 194 L L)) (N 98 L (N 226 L L))) (N 82 (N 0 L (N
  210 L L)) (N 114 L (N 242 L L)))) (N 74 (N 0 (N 0 L (N 202 L L)) (N 106 L (N 234 L L))) (N 90 (N 0
  L (N 218 L L)) (N 122 L (N 250 L L))))) (N 70 (N 0 (N 0 (N 0 L (N 198 L L)) (N 102 L (N 230 L L)))
  (N 86 (N 0 L (N 214 L L)) (N 118 L (N 246 L L)))) (N 78 (N 0 (N 0 L (N 206 L L)) (N 110 L (N 238 L
  L))) (N 94 (N 0 L (N 222 L L)) (N 126 L (N 254 L L))))))) (N 65 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 193
  L L)) (N 97 L (N 225 L L))) (N 81 (N 0 L (N 209 L L)) (N 113 L (N 241 L L)))) (N 73 (N 0 (N 0 L (N
  201 L L)) (N 105 L (N 233 L L))) (N 89 (N 0 L (N 217 L L)) (N 121 L (N 249 L L))))) (N 69 (N 0 (N
  0 (N 0 L (N 197 L L)) (N 101 L (N 229 L L))) (N 85 (N 0 L (N 213 L L)) (N 117 L (N 245 L L)))) (N
  77 (N 0 (N 0 L (N 205 L L)) (N 109 L (N 237 L L))) (N 93 (N 0 L (N 221 L L)) (N 125 L (N 253 L
  L)))))) (N 67 (N 0 (N 0 (N 0 (N 0 L (N 195 L L)) (N 99 L (N 227 L L))) (N 83 (N 0 L (N 211 L L))
  (N 115 L (N 243 L L)))) (N 75 (N 0 (N 0 L (N 203 L L)) (N 107 L (N 235 L L))) (N 91 (N 0 L (N 219
  L L)) (N 123 L (N 251 L L))))) (N 71 (N 0 (N 0 (N 0 L (N 199 L L)) (N 103 L (N 231 L L))) (N 87 (N
  0 L (N 215 L L)) (N 119 L (N 247 L L)))) (N 79 (N 0 (N 0 L (N 207 L L)) (N 111 L (N 239 L L))) (N
  95 (N 0 L (N 223 L L)) (N 127 L (N 255 L L))))))))) L (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 200 (N 0 L (N 232 L L)) (N 216 L (N 248 L
  L)))) (N 196 (N 0 (N 0 L (N 228 L L)) (N 212 L (N 244 L L))) (N 204 (N 0 L (N 236 L L)) (N 220 L
  (N 252 L L))))) (N 194 (N 0 (N 0 (N 0 L (N 226 L L)) (N 210 L (N 242 L L))) (N 202 (N 0 L (N 234 L
  L)) (N 218 L (N 250 L L)))) (N 198 (N 0 (N 0 L (N 230 L L)) (N 214 L (N 246 L L))) (N 206 (N 0 L
  (N 238 L L)) (N 222 L (N 254 L L)))))) (N 193 (N 0 (N 0 (N 0 (N 0 L (N 225 L L)) (N 209 L (N 241 L
  L))) (N 201 (N 0 L (N 233 L L)) (N 217 L (N 249 L L)))) (N 197 (N 0 (N 0 L (N 229 L L)) (N 213 L
  (N 245 L L))) (N 205 (N 0 L (N 237 L L)) (N 221 L (N 253 L L))))) (N 195 (N 0 (N 0 (N 0 L (N 227 L
  L)) (N 211 L (N 243 L L))) (N 203 (N 0 L (N 235 L L)) (N 219 L (N 251 L L)))) (N 199 (N 0 (N 0 L
  (N 231 L L)) (N 215 L (N 247 L L))) (N 207 (N 0 L (N 239 L L)) (N 223 L (N 255 L L)))))))) L L)))
  (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 48 L (N 240 L L))) (N 40
  (N 0 L (N 232 L L)) (N 184 L (N 248 L L)))) (N 36 (N 0 (N 0 L (N 228 L L)) (N 180 L (N 244 L L)))
  (N 44 (N 0 L (N 236 L L)) (N 188 L (N 252 L L))))) (N 34 (N 0 (N 0 (N 0 L (N 226 L L)) (N 178 L (N
  242 L L))) (N 42 (N 0 L (N 234 L L)) (N 186 L (N 250 L L)))) (N 38 (N 0 (N 0 L (N 230 L L)) (N 182
  L (N 246 L L))) (N 46 (N 0 L (N 238 L L)) (N 190 L (N 254 L L)))))) (N 33 (N 0 (N 0 (N 0 (N 0 L (N
  225 L L)) (N 177 L (N 241 L L))) (N 41 (N 0 L (N 233 L L)) (N 185 L (N 249 L L)))) (N 37 (N 0 (N 0
  L (N 229 L L)) (N 181 L (N 245 L L))) (N 45 (N 0 L (N 237 L L)) (N 189 L (N 253 L L))))) (N 35 (N
  0 (N 0 (N 0 L (N 227 L L)) (N 179 L (N 243 L L))) (N 43 (N 0 L (N 235 L L)) (N 187 L (N 251 L
  L)))) (N 39 (N 0 (N 0 L (N 231 L L)) (N 183 L (N 247 L L))) (N 47 (N 0 L (N 239 L L)) (N 191 L (N
  255 L L)))))))) (N (0, L) L (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L))
  (N 176 L (N 240 L L))) (N 168 (N 0 L (N 232 L L)) (N 184 L (N 248 L L)))) (N 164 (N 0 (N 0 L (N
  228 L L)) (N 180 L (N 244 L L))) (N 172 (N 0 L (N 236 L L)) (N 188 L (N 252 L L))))) (N 162 (N 0
  (N 0 (N 0 L (N 226 L L)) (N 178 L (N 242 L L))) (N 170 (N 0 L (N 234 L L)) (N 186 L (N 250 L L))))
  (N 166 (N 0 (N 0 L (N 230 L L)) (N 182 L (N 246 L L))) (N 174 (N 0 L (N 238 L L)) (N 190 L (N 254
  L L)))))) (N 161 (N 0 (N 0 (N 0 (N 0 L (N 225 L L)) (N 177 L (N 241 L L))) (N 169 (N 0 L (N 233 L
  L)) (N 185 L (N 249 L L)))) (N 165 (N 0 (N 0 L (N 229 L L)) (N 181 L (N 245 L L))) (N 173 (N 0 L
  (N 237 L L)) (N 189 L (N 253 L L))))) (N 163 (N 0 (N 0 (N 0 L (N 227 L L)) (N 179 L (N 243 L L)))
  (N 171 (N 0 L (N 235 L L)) (N 187 L (N 251 L L)))) (N 167 (N 0 (N 0 L (N 231 L L)) (N 183 L (N 247
  L L))) (N 175 (N 0 L (N 239 L L)) (N 191 L (N 255 L L)))))))) L L)) (N (64, (N 0 (N 0 (N 0 (N 0 (N
  0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 112 L (N 240 L L))) (N 104 (N 0 L (N 232 L L)) (N 120 L
  (N 248 L L)))) (N 100 (N 0 (N 0 L (N 228 L L)) (N 116 L (N 244 L L))) (N 108 (N 0 L (N 236 L L))
  (N 124 L (N 252 L L))))) (N 98 (N 0 (N 0 (N 0 L (N 226 L L)) (N 114 L (N 242 L L))) (N 106 (N 0 L
  (N 234 L L)) (N 122 L (N 250 L L)))) (N 102 (N 0 (N 0 L (N 230 L L)) (N 118 L (N 246 L L))) (N 110
  (N 0 L (N 238 L L)) (N 126 L (N 254 L L)))))) (N 97 (N 0 (N 0 (N 0 (N 0 L (N 225 L L)) (N 113 L (N
  241 L L))) (N 105 (N 0 L (N 233 L L)) (N 121 L (N 249 L L)))) (N 101 (N 0 (N 0 L (N 229 L L)) (N
  117 L (N 245 L L))) (N 109 (N 0 L (N 237 L L)) (N 125 L (N 253 L L))))) (N 99 (N 0 (N 0 (N 0 L (N
  227 L L)) (N 115 L (N 243 L L))) (N 107 (N 0 L (N 235 L L)) (N 123 L (N 251 L L)))) (N 103 (N 0 (N
  0 L (N 231 L L)) (N 119 L (N 247 L L))) (N 111 (N 0 L (N 239 L L)) (N 127 L (N 255 L L)))))))) L
  (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 232 L (N 248 L L))) (N 228 (N
  0 L (N 244 L L)) (N 236 L (N 252 L L)))) (N 226 (N 0 (N 0 L (N 242 L L)) (N 234 L (N 250 L L))) (N
  230 (N 0 L (N 246 L L)) (N 238 L (N 254 L L))))) (N 225 (N 0 (N 0 (N 0 L (N 241 L L)) (N 233 L (N
  249 L L))) (N 229 (N 0 L (N 245 L L)) (N 237 L (N 253 L L)))) (N 227 (N 0 (N 0 L (N 243 L L)) (N
  235 L (N 251 L L))) (N 231 (N 0 L (N 247 L L)) (N 239 L (N 255 L L))))))) L L)))) (N (64, (N 0 (N
  0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 32 L (N 224 L L))) (N 24 (N 0 L (N 216 L
  L)) (N 184 L (N 248 L L)))) (N 20 (N 0 (N 0 L (N 212 L L)) (N 180 L (N 244 L L))) (N 28 (N 0 L (N
  220 L L)) (N 188 L (N 252 L L))))) (N 18 (N 0 (N 0 (N 0 L (N 210 L L)) (N 178 L (N 242 L L))) (N
  26 (N 0 L (N 218 L L)) (N 186 L (N 250 L L)))) (N 22 (N 0 (N 0 L (N 214 L L)) (N 182 L (N 246 L
  L))) (N 30 (N 0 L (N 222 L L)) (N 190 L (N 254 L L)))))) (N 17 (N 0 (N 0 (N 0 (N 0 L (N 209 L L))
  (N 177 L (N 241 L L))) (N 25 (N 0 L (N 217 L L)) (N 185 L (N 249 L L)))) (N 21 (N 0 (N 0 L (N 213
  L L)) (N 181 L (N 245 L L))) (N 29 (N 0 L (N 221 L L)) (N 189 L (N 253 L L))))) (N 19 (N 0 (N 0 (N
  0 L (N 211 L L)) (N 179 L (N 243 L L))) (N 27 (N 0 L (N 219 L L)) (N 187 L (N 251 L L)))) (N 23 (N
  0 (N 0 L (N 215 L L)) (N 183 L (N 247 L L))) (N 31 (N 0 L (N 223 L L)) (N 191 L (N 255 L L))))))))
  (N (0, L) (N (0, L) L (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N
  160 L (N 224 L L))) (N 152 (N 0 L (N 216 L L)) (N 184 L (N 248 L L)))) (N 148 (N 0 (N 0 L (N 212 L
  L)) (N 180 L (N 244 L L))) (N 156 (N 0 L (N 220 L L)) (N 188 L (N 252 L L))))) (N 146 (N 0 (N 0 (N
  0 L (N 210 L L)) (N 178 L (N 242 L L))) (N 154 (N 0 L (N 218 L L)) (N 186 L (N 250 L L)))) (N 150
  (N 0 (N 0 L (N 214 L L)) (N 182 L (N 246 L L))) (N 158 (N 0 L (N 222 L L)) (N 190 L (N 254 L
  L)))))) (N 145 (N 0 (N 0 (N 0 (N 0 L (N 209 L L)) (N 177 L (N 241 L L))) (N 153 (N 0 L (N 217 L
  L)) (N 185 L (N 249 L L)))) (N 149 (N 0 (N 0 L (N 213 L L)) (N 181 L (N 245 L L))) (N 157 (N 0 L
  (N 221 L L)) (N 189 L (N 253 L L))))) (N 147 (N 0 (N 0 (N 0 L (N 211 L L)) (N 179 L (N 243 L L)))
  (N 155 (N 0 L (N 219 L L)) (N 187 L (N 251 L L)))) (N 151 (N 0 (N 0 L (N 215 L L)) (N 183 L (N 247
  L L))) (N 159 (N 0 L (N 223 L L)) (N 191 L (N 255 L L)))))))) L L)) (N (64, (N 0 (N 0 (N 0 (N 0 (N
  0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 96 L (N 224 L L))) (N 88 (N 0 L (N 216 L L)) (N 120 L
  (N 248 L L)))) (N 84 (N 0 (N 0 L (N 212 L L)) (N 116 L (N 244 L L))) (N 92 (N 0 L (N 220 L L)) (N
  124 L (N 252 L L))))) (N 82 (N 0 (N 0 (N 0 L (N 210 L L)) (N 114 L (N 242 L L))) (N 90 (N 0 L (N
  218 L L)) (N 122 L (N 250 L L)))) (N 86 (N 0 (N 0 L (N 214 L L)) (N 118 L (N 246 L L))) (N 94 (N 0
  L (N 222 L L)) (N 126 L (N 254 L L)))))) (N 81 (N 0 (N 0 (N 0 (N 0 L (N 209 L L)) (N 113 L (N 241
  L L))) (N 89 (N 0 L (N 217 L L)) (N 121 L (N 249 L L)))) (N 85 (N 0 (N 0 L (N 213 L L)) (N 117 L
  (N 245 L L))) (N 93 (N 0 L (N 221 L L)) (N 125 L (N 253 L L))))) (N 83 (N 0 (N 0 (N 0 L (N 211 L
  L)) (N 115 L (N 243 L L))) (N 91 (N 0 L (N 219 L L)) (N 123 L (N 251 L L)))) (N 87 (N 0 (N 0 L (N
  215 L L)) (N 119 L (N 247 L L))) (N 95 (N 0 L (N 223 L L)) (N 127 L (N 255 L L)))))))) L (N (32,
  (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 216 L (N 248 L L))) (N 212 (N 0 L (N
  244 L L)) (N 220 L (N 252 L L)))) (N 210 (N 0 (N 0 L (N 242 L L)) (N 218 L (N 250 L L))) (N 214 (N
  0 L (N 246 L L)) (N 222 L (N 254 L L))))) (N 209 (N 0 (N 0 (N 0 L (N 241 L L)) (N 217 L (N 249 L
  L))) (N 213 (N 0 L (N 245 L L)) (N 221 L (N 253 L L)))) (N 211 (N 0 (N 0 L (N 243 L L)) (N 219 L
  (N 251 L L))) (N 215 (N 0 L (N 247 L L)) (N 223 L (N 255 L L))))))) L L))) (N (64, (N 0 (N 0 (N 0
  (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 64 L (N 192 L L))) (N 56 (N 0 L (N 184 L L)) (N
  120 L (N 248 L L)))) (N 52 (N 0 (N 0 L (N 180 L L)) (N 116 L (N 244 L L))) (N 60 (N 0 L (N 188 L
  L)) (N 124 L (N 252 L L))))) (N 50 (N 0 (N 0 (N 0 L (N 178 L L)) (N 114 L (N 242 L L))) (N 58 (N 0
  L (N 186 L L)) (N 122 L (N 250 L L)))) (N 54 (N 0 (N 0 L (N 182 L L)) (N 118 L (N 246 L L))) (N 62
  (N 0 L (N 190 L L)) (N 126 L (N 254 L L)))))) (N 49 (N 0 (N 0 (N 0 (N 0 L (N 177 L L)) (N 113 L (N
  241 L L))) (N 57 (N 0 L (N 185 L L)) (N 121 L (N 249 L L)))) (N 53 (N 0 (N 0 L (N 181 L L)) (N 117
  L (N 245 L L))) (N 61 (N 0 L (N 189 L L)) (N 125 L (N 253 L L))))) (N 51 (N 0 (N 0 (N 0 L (N 179 L
  L)) (N 115 L (N 243 L L))) (N 59 (N 0 L (N 187 L L)) (N 123 L (N 251 L L)))) (N 55 (N 0 (N 0 L (N
  183 L L)) (N 119 L (N 247 L L))) (N 63 (N 0 L (N 191 L L)) (N 127 L (N 255 L L)))))))) (N (0, L) L
  (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 184 L (N 248 L L))) (N 180 (N
  0 L (N 244 L L)) (N 188 L (N 252 L L)))) (N 178 (N 0 (N 0 L (N 242 L L)) (N 186 L (N 250 L L))) (N
  182 (N 0 L (N 246 L L)) (N 190 L (N 254 L L))))) (N 177 (N 0 (N 0 (N 0 L (N 241 L L)) (N 185 L (N
  249 L L))) (N 181 (N 0 L (N 245 L L)) (N 189 L (N 253 L L)))) (N 179 (N 0 (N 0 L (N 243 L L)) (N
  187 L (N 251 L L))) (N 183 (N 0 L (N 247 L L)) (N 191 L (N 255 L L))))))) L L)) (N (32, (N 0 (N 0
  (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 120 L (N 248 L L))) (N 116 (N 0 L (N 244 L L))
  (N 124 L (N 252 L L)))) (N 114 (N 0 (N 0 L (N 242 L L)) (N 122 L (N 250 L L))) (N 118 (N 0 L (N
  246 L L)) (N 126 L (N 254 L L))))) (N 113 (N 0 (N 0 (N 0 L (N 241 L L)) (N 121 L (N 249 L L))) (N
  117 (N 0 L (N 245 L L)) (N 125 L (N 253 L L)))) (N 115 (N 0 (N 0 L (N 243 L L)) (N 123 L (N 251 L
  L))) (N 119 (N 0 L (N 247 L L)) (N 127 L (N 255 L L))))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  256 L L)) (N 248 L L)) (N 244 L (N 252 L L))) (N 242 (N 0 L (N 250 L L)) (N 246 L (N 254 L L))))
  (N 241 (N 0 (N 0 L (N 249 L L)) (N 245 L (N 253 L L))) (N 243 (N 0 L (N 251 L L)) (N 247 L (N 255
  L L)))))) L L))))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 12 L (N 252 L
  L))) (N 10 (N 0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N 9 (N 0 (N 0 L (N 249 L L)) (N 237 L (N
  253 L L))) (N 11 (N 0 L (N 251 L L)) (N 239 L (N 255 L L)))))) (N (0, L) (N (0, L) (N (0, L) L (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 140 L (N 252 L L))) (N 138 (N 0 L (N
  250 L L)) (N 238 L (N 254 L L)))) (N 137 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L L))) (N 139 (N
  0 L (N 251 L L)) (N 239 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L))
  (N 240 L L)) (N 76 L (N 252 L L))) (N 74 (N 0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N 73 (N 0 (N
  0 L (N 249 L L)) (N 237 L (N 253 L L))) (N 75 (N 0 L (N 251 L L)) (N 239 L (N 255 L L)))))) L (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 204 L (N 252 L L))) (N 202 (N 0 L (N
  250 L L)) (N 238 L (N 254 L L)))) (N 201 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L L))) (N 203 (N
  0 L (N 251 L L)) (N 239 L (N 255 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L))
  (N 240 L L)) (N 44 L (N 252 L L))) (N 42 (N 0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N 41 (N 0 (N
  0 L (N 249 L L)) (N 237 L (N 253 L L))) (N 43 (N 0 L (N 251 L L)) (N 239 L (N 255 L L)))))) (N (0,
  L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 172 L (N 252 L L))) (N 170 (N
  0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N 169 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L L))) (N
  171 (N 0 L (N 251 L L)) (N 239 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256
  L L)) (N 240 L L)) (N 108 L (N 252 L L))) (N 106 (N 0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N
  105 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L L))) (N 107 (N 0 L (N 251 L L)) (N 239 L (N 255 L
  L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 236 L (N 252 L L))) (N
  234 (N 0 L (N 250 L L)) (N 238 L (N 254 L L)))) (N 233 (N 0 (N 0 L (N 249 L L)) (N 237 L (N 253 L
  L))) (N 235 (N 0 L (N 251 L L)) (N 239 L (N 255 L L)))))) L L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0
  L (N 256 L L)) (N 224 L L)) (N 28 L (N 252 L L))) (N 26 (N 0 L (N 250 L L)) (N 222 L (N 254 L
  L)))) (N 25 (N 0 (N 0 L (N 249 L L)) (N 221 L (N 253 L L))) (N 27 (N 0 L (N 251 L L)) (N 223 L (N
  255 L L)))))) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L))
  (N 156 L (N 252 L L))) (N 154 (N 0 L (N 250 L L)) (N 222 L (N 254 L L)))) (N 153 (N 0 (N 0 L (N
  249 L L)) (N 221 L (N 253 L L))) (N 155 (N 0 L (N 251 L L)) (N 223 L (N 255 L L)))))) L L)) (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 92 L (N 252 L L))) (N 90 (N 0 L (N
  250 L L)) (N 222 L (N 254 L L)))) (N 89 (N 0 (N 0 L (N 249 L L)) (N 221 L (N 253 L L))) (N 91 (N 0
  L (N 251 L L)) (N 223 L (N 255 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224
  L L)) (N 220 L (N 252 L L))) (N 218 (N 0 L (N 250 L L)) (N 222 L (N 254 L L)))) (N 217 (N 0 (N 0 L
  (N 249 L L)) (N 221 L (N 253 L L))) (N 219 (N 0 L (N 251 L L)) (N 223 L (N 255 L L)))))) L L))) (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 60 L (N 252 L L))) (N 58 (N 0 L (N
  250 L L)) (N 190 L (N 254 L L)))) (N 57 (N 0 (N 0 L (N 249 L L)) (N 189 L (N 253 L L))) (N 59 (N 0
  L (N 251 L L)) (N 191 L (N 255 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 192 L L)) (N 188 L (N 252 L L))) (N 186 (N 0 L (N 250 L L)) (N 190 L (N 254 L L)))) (N 185
  (N 0 (N 0 L (N 249 L L)) (N 189 L (N 253 L L))) (N 187 (N 0 L (N 251 L L)) (N 191 L (N 255 L
  L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 124 L (N 252 L L)))
  (N 122 (N 0 L (N 250 L L)) (N 126 L (N 254 L L)))) (N 121 (N 0 (N 0 L (N 249 L L)) (N 125 L (N 253
  L L))) (N 123 (N 0 L (N 251 L L)) (N 127 L (N 255 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256
  L L)) (N 252 L L)) (N 250 L (N 254 L L))) (N 249 (N 0 L (N 253 L L)) (N 251 L (N 255 L L))))) L
  L)))))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 8 L (N 248 L L))) (N 6 (N
  0 L (N 246 L L)) (N 238 L (N 254 L L)))) (N 5 (N 0 (N 0 L (N 245 L L)) (N 237 L (N 253 L L))) (N 7
  (N 0 L (N 247 L L)) (N 239 L (N 255 L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N
  0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 136 L (N 248 L L))) (N 134 (N 0 L (N 246 L
  L)) (N 238 L (N 254 L L)))) (N 133 (N 0 (N 0 L (N 245 L L)) (N 237 L (N 253 L L))) (N 135 (N 0 L
  (N 247 L L)) (N 239 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N
  240 L L)) (N 72 L (N 248 L L))) (N 70 (N 0 L (N 246 L L)) (N 238 L (N 254 L L)))) (N 69 (N 0 (N 0
  L (N 245 L L)) (N 237 L (N 253 L L))) (N 71 (N 0 L (N 247 L L)) (N 239 L (N 255 L L)))))) L (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 200 L (N 248 L L))) (N 198 (N 0 L (N
  246 L L)) (N 238 L (N 254 L L)))) (N 197 (N 0 (N 0 L (N 245 L L)) (N 237 L (N 253 L L))) (N 199 (N
  0 L (N 247 L L)) (N 239 L (N 255 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L))
  (N 240 L L)) (N 40 L (N 248 L L))) (N 38 (N 0 L (N 246 L L)) (N 238 L (N 254 L L)))) (N 37 (N 0 (N
  0 L (N 245 L L)) (N 237 L (N 253 L L))) (N 39 (N 0 L (N 247 L L)) (N 239 L (N 255 L L)))))) (N (0,
  L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 168 L (N 248 L L))) (N 166 (N
  0 L (N 246 L L)) (N 238 L (N 254 L L)))) (N 165 (N 0 (N 0 L (N 245 L L)) (N 237 L (N 253 L L))) (N
  167 (N 0 L (N 247 L L)) (N 239 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256
  L L)) (N 240 L L)) (N 104 L (N 248 L L))) (N 102 (N 0 L (N 246 L L)) (N 238 L (N 254 L L)))) (N
  101 (N 0 (N 0 L (N 245 L L)) (N 237 L (N 253 L L))) (N 103 (N 0 L (N 247 L L)) (N 239 L (N 255 L
  L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 232 L (N 248 L L))) (N
  230 (N 0 L (N 246 L L)) (N 238 L (N 254 L L)))) (N 229 (N 0 (N 0 L (N 245 L L)) (N 237 L (N 253 L
  L))) (N 231 (N 0 L (N 247 L L)) (N 239 L (N 255 L L)))))) L L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0
  L (N 256 L L)) (N 224 L L)) (N 24 L (N 248 L L))) (N 22 (N 0 L (N 246 L L)) (N 222 L (N 254 L
  L)))) (N 21 (N 0 (N 0 L (N 245 L L)) (N 221 L (N 253 L L))) (N 23 (N 0 L (N 247 L L)) (N 223 L (N
  255 L L)))))) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L))
  (N 152 L (N 248 L L))) (N 150 (N 0 L (N 246 L L)) (N 222 L (N 254 L L)))) (N 149 (N 0 (N 0 L (N
  245 L L)) (N 221 L (N 253 L L))) (N 151 (N 0 L (N 247 L L)) (N 223 L (N 255 L L)))))) L L)) (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 88 L (N 248 L L))) (N 86 (N 0 L (N
  246 L L)) (N 222 L (N 254 L L)))) (N 85 (N 0 (N 0 L (N 245 L L)) (N 221 L (N 253 L L))) (N 87 (N 0
  L (N 247 L L)) (N 223 L (N 255 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224
  L L)) (N 216 L (N 248 L L))) (N 214 (N 0 L (N 246 L L)) (N 222 L (N 254 L L)))) (N 213 (N 0 (N 0 L
  (N 245 L L)) (N 221 L (N 253 L L))) (N 215 (N 0 L (N 247 L L)) (N 223 L (N 255 L L)))))) L L))) (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 56 L (N 248 L L))) (N 54 (N 0 L (N
  246 L L)) (N 190 L (N 254 L L)))) (N 53 (N 0 (N 0 L (N 245 L L)) (N 189 L (N 253 L L))) (N 55 (N 0
  L (N 247 L L)) (N 191 L (N 255 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 192 L L)) (N 184 L (N 248 L L))) (N 182 (N 0 L (N 246 L L)) (N 190 L (N 254 L L)))) (N 181
  (N 0 (N 0 L (N 245 L L)) (N 189 L (N 253 L L))) (N 183 (N 0 L (N 247 L L)) (N 191 L (N 255 L
  L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 120 L (N 248 L L)))
  (N 118 (N 0 L (N 246 L L)) (N 126 L (N 254 L L)))) (N 117 (N 0 (N 0 L (N 245 L L)) (N 125 L (N 253
  L L))) (N 119 (N 0 L (N 247 L L)) (N 127 L (N 255 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256
  L L)) (N 248 L L)) (N 246 L (N 254 L L))) (N 245 (N 0 L (N 253 L L)) (N 247 L (N 255 L L))))) L
  L))))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 14
  (N 0 L (N 238 L L)) (N 222 L (N 254 L L)))) (N 13 (N 0 (N 0 L (N 237 L L)) (N 221 L (N 253 L L)))
  (N 15 (N 0 L (N 239 L L)) (N 223 L (N 255 L L)))))) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0
  (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 142 (N 0 L (N 238 L L))
  (N 222 L (N 254 L L)))) (N 141 (N 0 (N 0 L (N 237 L L)) (N 221 L (N 253 L L))) (N 143 (N 0 L (N
  239 L L)) (N 223 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L
  L)) (N 208 L (N 240 L L))) (N 78 (N 0 L (N 238 L L)) (N 222 L (N 254 L L)))) (N 77 (N 0 (N 0 L (N
  237 L L)) (N 221 L (N 253 L L))) (N 79 (N 0 L (N 239 L L)) (N 223 L (N 255 L L)))))) L (N (16, (N
  0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 206 (N 0 L (N 238 L
  L)) (N 222 L (N 254 L L)))) (N 205 (N 0 (N 0 L (N 237 L L)) (N 221 L (N 253 L L))) (N 207 (N 0 L
  (N 239 L L)) (N 223 L (N 255 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N
  192 L L)) (N 48 L (N 240 L L))) (N 46 (N 0 L (N 238 L L)) (N 190 L (N 254 L L)))) (N 45 (N 0 (N 0
  L (N 237 L L)) (N 189 L (N 253 L L))) (N 47 (N 0 L (N 239 L L)) (N 191 L (N 255 L L)))))) (N (0,
  L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 176 L (N 240 L L))) (N 174 (N
  0 L (N 238 L L)) (N 190 L (N 254 L L)))) (N 173 (N 0 (N 0 L (N 237 L L)) (N 189 L (N 253 L L))) (N
  175 (N 0 L (N 239 L L)) (N 191 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256
  L L)) (N 128 L L)) (N 112 L (N 240 L L))) (N 110 (N 0 L (N 238 L L)) (N 126 L (N 254 L L)))) (N
  109 (N 0 (N 0 L (N 237 L L)) (N 125 L (N 253 L L))) (N 111 (N 0 L (N 239 L L)) (N 127 L (N 255 L
  L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 238 L (N 254 L L))) (N 237 (N
  0 L (N 253 L L)) (N 239 L (N 255 L L))))) L L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L))
  (N 192 L L)) (N 32 L (N 224 L L))) (N 30 (N 0 L (N 222 L L)) (N 190 L (N 254 L L)))) (N 29 (N 0 (N
  0 L (N 221 L L)) (N 189 L (N 253 L L))) (N 31 (N 0 L (N 223 L L)) (N 191 L (N 255 L L)))))) (N (0,
  L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 160 L (N 224 L L)))
  (N 158 (N 0 L (N 222 L L)) (N 190 L (N 254 L L)))) (N 157 (N 0 (N 0 L (N 221 L L)) (N 189 L (N 253
  L L))) (N 159 (N 0 L (N 223 L L)) (N 191 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0
  L (N 256 L L)) (N 128 L L)) (N 96 L (N 224 L L))) (N 94 (N 0 L (N 222 L L)) (N 126 L (N 254 L
  L)))) (N 93 (N 0 (N 0 L (N 221 L L)) (N 125 L (N 253 L L))) (N 95 (N 0 L (N 223 L L)) (N 127 L (N
  255 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 222 L (N 254 L L))) (N
  221 (N 0 L (N 253 L L)) (N 223 L (N 255 L L))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256
  L L)) (N 128 L L)) (N 64 L (N 192 L L))) (N 62 (N 0 L (N 190 L L)) (N 126 L (N 254 L L)))) (N 61
  (N 0 (N 0 L (N 189 L L)) (N 125 L (N 253 L L))) (N 63 (N 0 L (N 191 L L)) (N 127 L (N 255 L
  L)))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 190 L (N 254 L L)))
  (N 189 (N 0 L (N 253 L L)) (N 191 L (N 255 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 128 L L)) (N 126 L (N 254 L L))) (N 125 (N 0 L (N 253 L L)) (N 127 L (N 255 L L))))) L (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 254 L L)) (N 253 L (N 255 L L)))) L L))))))) (N (16, (N 0 (N
  0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 48 L (N 240 L L))) (N 12 (N 0 L (N 204 L L)) (N 60
  L (N 252 L L)))) (N 3 (N 0 (N 0 L (N 195 L L)) (N 51 L (N 243 L L))) (N 15 (N 0 L (N 207 L L)) (N
  63 L (N 255 L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0
  (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 176 L (N 240 L L))) (N 140 (N 0 L (N 204 L L)) (N 188 L
  (N 252 L L)))) (N 131 (N 0 (N 0 L (N 195 L L)) (N 179 L (N 243 L L))) (N 143 (N 0 L (N 207 L L))
  (N 191 L (N 255 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N
  112 L (N 240 L L))) (N 76 (N 0 L (N 204 L L)) (N 124 L (N 252 L L)))) (N 67 (N 0 (N 0 L (N 195 L
  L)) (N 115 L (N 243 L L))) (N 79 (N 0 L (N 207 L L)) (N 127 L (N 255 L L)))))) L (N (8, (N 0 (N 0
  (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 204 L (N 252 L L))) (N 195 (N 0 L (N 243 L L)) (N 207 L
  (N 255 L L))))) L L))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 44 L (N 252 L
  L))) (N 35 (N 0 L (N 243 L L)) (N 47 L (N 255 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N
  256 L L)) (N 240 L L)) (N 172 L (N 252 L L))) (N 163 (N 0 L (N 243 L L)) (N 175 L (N 255 L L)))))
  L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 108 L (N 252 L L))) (N 99 (N 0 L
  (N 243 L L)) (N 111 L (N 255 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N
  236 L (N 252 L L))) (N 227 (N 0 L (N 243 L L)) (N 239 L (N 255 L L))))) L L)))) (N (8, (N 0 (N 0
  (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 28 L (N 252 L L))) (N 19 (N 0 L (N 243 L L)) (N 31 L (N
  255 L L))))) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 156 L
  (N 252 L L))) (N 147 (N 0 L (N 243 L L)) (N 159 L (N 255 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0
  L (N 256 L L)) (N 224 L L)) (N 92 L (N 252 L L))) (N 83 (N 0 L (N 243 L L)) (N 95 L (N 255 L
  L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 220 L (N 252 L L))) (N 211 (N 0
  L (N 243 L L)) (N 223 L (N 255 L L))))) L L))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L
  L)) (N 60 L (N 252 L L))) (N 51 (N 0 L (N 243 L L)) (N 63 L (N 255 L L))))) (N (0, L) L (N (8, (N
  0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 188 L (N 252 L L))) (N 179 (N 0 L (N 243 L L)) (N
  191 L (N 255 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 124 L (N 252
  L L))) (N 115 (N 0 L (N 243 L L)) (N 127 L (N 255 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 252 L L)) (N 243 L (N 255 L L)))) L L))))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N
  11 L (N 255 L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L
  L)) (N 139 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 75 L (N 255
  L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 203 L (N 255 L L)))) L L))) (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 43 L (N 255 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N
  0 L (N 256 L L)) (N 252 L L)) (N 171 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 252 L L)) (N 107 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 235 L
  (N 255 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 27 L (N 255 L L)))) (N
  (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 155 L (N 255 L L)))) L L))
  (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 91 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 252 L L)) (N 219 L (N 255 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N
  252 L L)) (N 59 L (N 255 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N
  187 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 123 L (N 255 L
  L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 251 L (N 255 L L)))) L L)))))) (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 7 L (N 255 L L)))) (N (0, L) (N (0, L) (N (0, L) (N
  (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 135 L (N 255 L L)))) L L)) (N (4, (N
  0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 71 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 248 L L)) (N 199 L (N 255 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L))
  (N 39 L (N 255 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 167 L (N
  255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 103 L (N 255 L L)))) L (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 231 L (N 255 L L)))) L L)))) (N (4, (N 0 (N 0 (N
  0 L (N 256 L L)) (N 248 L L)) (N 23 L (N 255 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 248 L L)) (N 151 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N
  248 L L)) (N 87 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 215 L (N
  255 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 55 L (N 255 L L)))) (N (0,
  L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 183 L (N 255 L L)))) L L)) (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 119 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 248 L L)) (N 247 L (N 255 L L)))) L L))))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L
  L)) (N 15 L (N 255 L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N
  240 L L)) (N 143 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 79 L
  (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 207 L (N 255 L L)))) L L)))
  (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 47 L (N 255 L L)))) (N (0, L) L (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 175 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256
  L L)) (N 240 L L)) (N 111 L (N 255 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N
  239 L (N 255 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 31 L (N 255 L
  L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 159 L (N 255 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 95 L (N 255 L L)))) L (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 223 L (N 255 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N
  256 L L)) (N 192 L L)) (N 63 L (N 255 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N
  192 L L)) (N 191 L (N 255 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 127 L
  (N 255 L L)))) L (N (2, (N 0 (N 0 L (N 256 L L)) (N 255 L L))) L L)))))))) (N (8, (N 0 (N 0 (N 0
  (N 0 L (N 256 L L)) (N 240 L L)) (N 12 L (N 252 L L))) (N 2 (N 0 L (N 242 L L)) (N 14 L (N 254 L
  L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 240 L L)) (N 140 L (N 252 L L))) (N 130 (N 0 L (N 242 L L)) (N 142 L (N 254 L
  L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 76 L (N 252 L L))) (N 66 (N
  0 L (N 242 L L)) (N 78 L (N 254 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L))
  (N 204 L (N 252 L L))) (N 194 (N 0 L (N 242 L L)) (N 206 L (N 254 L L))))) L L))) (N (8, (N 0 (N 0
  (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 44 L (N 252 L L))) (N 34 (N 0 L (N 242 L L)) (N 46 L (N
  254 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 172 L (N 252 L
  L))) (N 162 (N 0 L (N 242 L L)) (N 174 L (N 254 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256
  L L)) (N 240 L L)) (N 108 L (N 252 L L))) (N 98 (N 0 L (N 242 L L)) (N 110 L (N 254 L L))))) L (N
  (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 236 L (N 252 L L))) (N 226 (N 0 L (N 242 L
  L)) (N 238 L (N 254 L L))))) L L)))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 28
  L (N 252 L L))) (N 18 (N 0 L (N 242 L L)) (N 30 L (N 254 L L))))) (N (0, L) (N (0, L) L (N (8, (N
  0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 156 L (N 252 L L))) (N 146 (N 0 L (N 242 L L)) (N
  158 L (N 254 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 92 L (N 252
  L L))) (N 82 (N 0 L (N 242 L L)) (N 94 L (N 254 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 224 L L)) (N 220 L (N 252 L L))) (N 210 (N 0 L (N 242 L L)) (N 222 L (N 254 L L))))) L L)))
  (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 60 L (N 252 L L))) (N 50 (N 0 L (N 242 L
  L)) (N 62 L (N 254 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N
  188 L (N 252 L L))) (N 178 (N 0 L (N 242 L L)) (N 190 L (N 254 L L))))) L L)) (N (8, (N 0 (N 0 (N
  0 (N 0 L (N 256 L L)) (N 128 L L)) (N 124 L (N 252 L L))) (N 114 (N 0 L (N 242 L L)) (N 126 L (N
  254 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 242 L (N 254 L L)))) L L)))))
  (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 10 L (N 254 L L)))) (N (0, L) (N (0, L) (N
  (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 138 L (N 254 L L)))) L L)) (N (4, (N
  0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 74 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 252 L L)) (N 202 L (N 254 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L))
  (N 42 L (N 254 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 170 L (N
  254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 106 L (N 254 L L)))) L (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 234 L (N 254 L L)))) L L)))) (N (4, (N 0 (N 0 (N
  0 L (N 256 L L)) (N 252 L L)) (N 26 L (N 254 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 252 L L)) (N 154 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N
  252 L L)) (N 90 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 218 L (N
  254 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 58 L (N 254 L L)))) (N (0,
  L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 186 L (N 254 L L)))) L L)) (N (4, (N 0
  (N 0 (N 0 L (N 256 L L)) (N 252 L L)) (N 122 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 252 L L)) (N 250 L (N 254 L L)))) L L)))))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L
  L)) (N 6 L (N 254 L L)))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256
  L L)) (N 248 L L)) (N 134 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L))
  (N 70 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 198 L (N 254 L L))))
  L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 38 L (N 254 L L)))) (N (0, L) L (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 166 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 248 L L)) (N 102 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L
  L)) (N 230 L (N 254 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 22 L (N
  254 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 150 L (N
  254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 86 L (N 254 L L)))) L (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 214 L (N 254 L L)))) L L))) (N (4, (N 0 (N 0 (N
  0 L (N 256 L L)) (N 248 L L)) (N 54 L (N 254 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 248 L L)) (N 182 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L))
  (N 118 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 246 L (N 254 L
  L)))) L L))))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 14 L (N 254 L L)))) (N (0, L)
  (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 142 L (N 254 L L)))) L
  L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 78 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N
  0 L (N 256 L L)) (N 240 L L)) (N 206 L (N 254 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 240 L L)) (N 46 L (N 254 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L))
  (N 174 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 110 L (N 254 L
  L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 238 L (N 254 L L)))) L L)))) (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 30 L (N 254 L L)))) (N (0, L) (N (0, L) L (N (4, (N
  0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 158 L (N 254 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N
  256 L L)) (N 224 L L)) (N 94 L (N 254 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L))
  (N 222 L (N 254 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 62 L (N 254 L
  L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 190 L (N 254 L L)))) L L))
  (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 126 L (N 254 L L)))) L (N (2, (N 0 (N 0 L (N
  256 L L)) (N 254 L L))) L L))))))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N
  208 L (N 240 L L))) (N 8 (N 0 L (N 232 L L)) (N 216 L (N 248 L L)))) (N 4 (N 0 (N 0 L (N 228 L L))
  (N 212 L (N 244 L L))) (N 12 (N 0 L (N 236 L L)) (N 220 L (N 252 L L)))))) (N (0, L) (N (0, L) (N
  (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L
  (N 240 L L))) (N 136 (N 0 L (N 232 L L)) (N 216 L (N 248 L L)))) (N 132 (N 0 (N 0 L (N 228 L L))
  (N 212 L (N 244 L L))) (N 140 (N 0 L (N 236 L L)) (N 220 L (N 252 L L)))))) L L)) (N (16, (N 0 (N
  0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L))) (N 72 (N 0 L (N 232 L L)) (N
  216 L (N 248 L L)))) (N 68 (N 0 (N 0 L (N 228 L L)) (N 212 L (N 244 L L))) (N 76 (N 0 L (N 236 L
  L)) (N 220 L (N 252 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N
  208 L (N 240 L L))) (N 200 (N 0 L (N 232 L L)) (N 216 L (N 248 L L)))) (N 196 (N 0 (N 0 L (N 228 L
  L)) (N 212 L (N 244 L L))) (N 204 (N 0 L (N 236 L L)) (N 220 L (N 252 L L)))))) L L))) (N (16, (N
  0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 48 L (N 240 L L))) (N 40 (N 0 L (N 232 L L))
  (N 184 L (N 248 L L)))) (N 36 (N 0 (N 0 L (N 228 L L)) (N 180 L (N 244 L L))) (N 44 (N 0 L (N 236
  L L)) (N 188 L (N 252 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192
  L L)) (N 176 L (N 240 L L))) (N 168 (N 0 L (N 232 L L)) (N 184 L (N 248 L L)))) (N 164 (N 0 (N 0 L
  (N 228 L L)) (N 180 L (N 244 L L))) (N 172 (N 0 L (N 236 L L)) (N 188 L (N 252 L L)))))) L L)) (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 112 L (N 240 L L))) (N 104 (N 0 L (N
  232 L L)) (N 120 L (N 248 L L)))) (N 100 (N 0 (N 0 L (N 228 L L)) (N 116 L (N 244 L L))) (N 108 (N
  0 L (N 236 L L)) (N 124 L (N 252 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L
  L)) (N 232 L (N 248 L L))) (N 228 (N 0 L (N 244 L L)) (N 236 L (N 252 L L))))) L L)))) (N (16, (N
  0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 32 L (N 224 L L))) (N 24 (N 0 L (N 216 L L))
  (N 184 L (N 248 L L)))) (N 20 (N 0 (N 0 L (N 212 L L)) (N 180 L (N 244 L L))) (N 28 (N 0 L (N 220
  L L)) (N 188 L (N 252 L L)))))) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 192 L L)) (N 160 L (N 224 L L))) (N 152 (N 0 L (N 216 L L)) (N 184 L (N 248 L L)))) (N 148
  (N 0 (N 0 L (N 212 L L)) (N 180 L (N 244 L L))) (N 156 (N 0 L (N 220 L L)) (N 188 L (N 252 L
  L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 96 L (N 224 L L)))
  (N 88 (N 0 L (N 216 L L)) (N 120 L (N 248 L L)))) (N 84 (N 0 (N 0 L (N 212 L L)) (N 116 L (N 244 L
  L))) (N 92 (N 0 L (N 220 L L)) (N 124 L (N 252 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L
  L)) (N 224 L L)) (N 216 L (N 248 L L))) (N 212 (N 0 L (N 244 L L)) (N 220 L (N 252 L L))))) L L)))
  (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 64 L (N 192 L L))) (N 56 (N 0 L (N
  184 L L)) (N 120 L (N 248 L L)))) (N 52 (N 0 (N 0 L (N 180 L L)) (N 116 L (N 244 L L))) (N 60 (N 0
  L (N 188 L L)) (N 124 L (N 252 L L)))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N
  192 L L)) (N 184 L (N 248 L L))) (N 180 (N 0 L (N 244 L L)) (N 188 L (N 252 L L))))) L L)) (N (8,
  (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 120 L (N 248 L L))) (N 116 (N 0 L (N 244 L L))
  (N 124 L (N 252 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 248 L L)) (N 244 L (N 252 L
  L)))) L L))))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 12 L (N 252 L L)))) (N (0, L)
  (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 140 L (N 252 L L)))) L
  L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 76 L (N 252 L L)))) L (N (4, (N 0 (N 0 (N
  0 L (N 256 L L)) (N 240 L L)) (N 204 L (N 252 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 240 L L)) (N 44 L (N 252 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L))
  (N 172 L (N 252 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 108 L (N 252 L
  L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 236 L (N 252 L L)))) L L)))) (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 28 L (N 252 L L)))) (N (0, L) (N (0, L) L (N (4, (N
  0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 156 L (N 252 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N
  256 L L)) (N 224 L L)) (N 92 L (N 252 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L))
  (N 220 L (N 252 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 60 L (N 252 L
  L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 188 L (N 252 L L)))) L L))
  (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 124 L (N 252 L L)))) L (N (2, (N 0 (N 0 L (N
  256 L L)) (N 252 L L))) L L)))))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 8 L (N 248
  L L)))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L
  L)) (N 136 L (N 248 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 72 L (N 248
  L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 200 L (N 248 L L)))) L L))) (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 40 L (N 248 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N
  0 L (N 256 L L)) (N 240 L L)) (N 168 L (N 248 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 240 L L)) (N 104 L (N 248 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 240 L L)) (N 232 L
  (N 248 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 24 L (N 248 L L)))) (N
  (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 152 L (N 248 L L)))) L L))
  (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 88 L (N 248 L L)))) L (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 224 L L)) (N 216 L (N 248 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N
  192 L L)) (N 56 L (N 248 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N
  184 L (N 248 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 120 L (N 248 L
  L)))) L (N (2, (N 0 (N 0 L (N 256 L L)) (N 248 L L))) L L))))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 128 L L)) (N 64 L (N 192 L L))) (N 32 (N 0 L (N 160 L L)) (N 96 L (N 224 L L))))
  (N 16 (N 0 (N 0 L (N 144 L L)) (N 80 L (N 208 L L))) (N 48 (N 0 L (N 176 L L)) (N 112 L (N 240 L
  L)))))) (N (0, L) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N
  160 L (N 224 L L))) (N 144 (N 0 L (N 208 L L)) (N 176 L (N 240 L L))))) L L)) (N (8, (N 0 (N 0 (N
  0 (N 0 L (N 256 L L)) (N 128 L L)) (N 96 L (N 224 L L))) (N 80 (N 0 L (N 208 L L)) (N 112 L (N 240
  L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 224 L L)) (N 208 L (N 240 L L)))) L L))) (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 48 L (N 240 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N
  0 L (N 256 L L)) (N 192 L L)) (N 176 L (N 240 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 256 L L))
  (N 128 L L)) (N 112 L (N 240 L L)))) L (N (2, (N 0 (N 0 L (N 256 L L)) (N 240 L L))) L L)))) (N
  (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 32 L (N 224 L L)))) (N (0, L) (N (0, L) L (N (4,
  (N 0 (N 0 (N 0 L (N 256 L L)) (N 192 L L)) (N 160 L (N 224 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 256 L L)) (N 128 L L)) (N 96 L (N 224 L L)))) L (N (2, (N 0 (N 0 L (N 256 L L)) (N 224 L L))) L
  L))) (N (4, (N 0 (N 0 (N 0 L (N 256 L L)) (N 128 L L)) (N 64 L (N 192 L L)))) (N (0, L) L (N (2,
  (N 0 (N 0 L (N 256 L L)) (N 192 L L))) L L)) (N (2, (N 0 (N 0 L (N 256 L L)) (N 128 L L))) L (N
  (1, (N 0 L (N 256 L L))) L L)))))))))

set_option maxRecDepth 200000 in
private theorem a8_ok : checkTable 256 1 a8Tbl = true := by decide

private theorem a8_val {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 256) :
    value 256 a b = tblLookup 256 a8Tbl a b :=
  checkTable_spec (by omega) (by omega) a8_ok a b ha1 ha2 hb1 hb2

private def a9HiTbl : BTree (ℕ × BTree ℕ) :=
  (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N
  (256, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 320 L (N 448 L
  L))) (N 288 (N 0 L (N 416 L L)) (N 352 L (N 480 L L)))) (N 272 (N 0 (N 0 L (N 400 L L)) (N 336 L
  (N 464 L L))) (N 304 (N 0 L (N 432 L L)) (N 368 L (N 496 L L))))) (N 264 (N 0 (N 0 (N 0 L (N 392 L
  L)) (N 328 L (N 456 L L))) (N 296 (N 0 L (N 424 L L)) (N 360 L (N 488 L L)))) (N 280 (N 0 (N 0 L
  (N 408 L L)) (N 344 L (N 472 L L))) (N 312 (N 0 L (N 440 L L)) (N 376 L (N 504 L L)))))) (N 260 (N
  0 (N 0 (N 0 (N 0 L (N 388 L L)) (N 324 L (N 452 L L))) (N 292 (N 0 L (N 420 L L)) (N 356 L (N 484
  L L)))) (N 276 (N 0 (N 0 L (N 404 L L)) (N 340 L (N 468 L L))) (N 308 (N 0 L (N 436 L L)) (N 372 L
  (N 500 L L))))) (N 268 (N 0 (N 0 (N 0 L (N 396 L L)) (N 332 L (N 460 L L))) (N 300 (N 0 L (N 428 L
  L)) (N 364 L (N 492 L L)))) (N 284 (N 0 (N 0 L (N 412 L L)) (N 348 L (N 476 L L))) (N 316 (N 0 L
  (N 444 L L)) (N 380 L (N 508 L L))))))) (N 258 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 386 L L)) (N 322 L (N
  450 L L))) (N 290 (N 0 L (N 418 L L)) (N 354 L (N 482 L L)))) (N 274 (N 0 (N 0 L (N 402 L L)) (N
  338 L (N 466 L L))) (N 306 (N 0 L (N 434 L L)) (N 370 L (N 498 L L))))) (N 266 (N 0 (N 0 (N 0 L (N
  394 L L)) (N 330 L (N 458 L L))) (N 298 (N 0 L (N 426 L L)) (N 362 L (N 490 L L)))) (N 282 (N 0 (N
  0 L (N 410 L L)) (N 346 L (N 474 L L))) (N 314 (N 0 L (N 442 L L)) (N 378 L (N 506 L L)))))) (N
  262 (N 0 (N 0 (N 0 (N 0 L (N 390 L L)) (N 326 L (N 454 L L))) (N 294 (N 0 L (N 422 L L)) (N 358 L
  (N 486 L L)))) (N 278 (N 0 (N 0 L (N 406 L L)) (N 342 L (N 470 L L))) (N 310 (N 0 L (N 438 L L))
  (N 374 L (N 502 L L))))) (N 270 (N 0 (N 0 (N 0 L (N 398 L L)) (N 334 L (N 462 L L))) (N 302 (N 0 L
  (N 430 L L)) (N 366 L (N 494 L L)))) (N 286 (N 0 (N 0 L (N 414 L L)) (N 350 L (N 478 L L))) (N 318
  (N 0 L (N 446 L L)) (N 382 L (N 510 L L)))))))) (N 257 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 385 L
  L)) (N 321 L (N 449 L L))) (N 289 (N 0 L (N 417 L L)) (N 353 L (N 481 L L)))) (N 273 (N 0 (N 0 L
  (N 401 L L)) (N 337 L (N 465 L L))) (N 305 (N 0 L (N 433 L L)) (N 369 L (N 497 L L))))) (N 265 (N
  0 (N 0 (N 0 L (N 393 L L)) (N 329 L (N 457 L L))) (N 297 (N 0 L (N 425 L L)) (N 361 L (N 489 L
  L)))) (N 281 (N 0 (N 0 L (N 409 L L)) (N 345 L (N 473 L L))) (N 313 (N 0 L (N 441 L L)) (N 377 L
  (N 505 L L)))))) (N 261 (N 0 (N 0 (N 0 (N 0 L (N 389 L L)) (N 325 L (N 453 L L))) (N 293 (N 0 L (N
  421 L L)) (N 357 L (N 485 L L)))) (N 277 (N 0 (N 0 L (N 405 L L)) (N 341 L (N 469 L L))) (N 309 (N
  0 L (N 437 L L)) (N 373 L (N 501 L L))))) (N 269 (N 0 (N 0 (N 0 L (N 397 L L)) (N 333 L (N 461 L
  L))) (N 301 (N 0 L (N 429 L L)) (N 365 L (N 493 L L)))) (N 285 (N 0 (N 0 L (N 413 L L)) (N 349 L
  (N 477 L L))) (N 317 (N 0 L (N 445 L L)) (N 381 L (N 509 L L))))))) (N 259 (N 0 (N 0 (N 0 (N 0 (N
  0 L (N 387 L L)) (N 323 L (N 451 L L))) (N 291 (N 0 L (N 419 L L)) (N 355 L (N 483 L L)))) (N 275
  (N 0 (N 0 L (N 403 L L)) (N 339 L (N 467 L L))) (N 307 (N 0 L (N 435 L L)) (N 371 L (N 499 L
  L))))) (N 267 (N 0 (N 0 (N 0 L (N 395 L L)) (N 331 L (N 459 L L))) (N 299 (N 0 L (N 427 L L)) (N
  363 L (N 491 L L)))) (N 283 (N 0 (N 0 L (N 411 L L)) (N 347 L (N 475 L L))) (N 315 (N 0 L (N 443 L
  L)) (N 379 L (N 507 L L)))))) (N 263 (N 0 (N 0 (N 0 (N 0 L (N 391 L L)) (N 327 L (N 455 L L))) (N
  295 (N 0 L (N 423 L L)) (N 359 L (N 487 L L)))) (N 279 (N 0 (N 0 L (N 407 L L)) (N 343 L (N 471 L
  L))) (N 311 (N 0 L (N 439 L L)) (N 375 L (N 503 L L))))) (N 271 (N 0 (N 0 (N 0 L (N 399 L L)) (N
  335 L (N 463 L L))) (N 303 (N 0 L (N 431 L L)) (N 367 L (N 495 L L)))) (N 287 (N 0 (N 0 L (N 415 L
  L)) (N 351 L (N 479 L L))) (N 319 (N 0 L (N 447 L L)) (N 383 L (N 511 L L)))))))))) L L)) (N (256,
  (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 192 L (N 448 L L))) (N
  160 (N 0 L (N 416 L L)) (N 224 L (N 480 L L)))) (N 144 (N 0 (N 0 L (N 400 L L)) (N 208 L (N 464 L
  L))) (N 176 (N 0 L (N 432 L L)) (N 240 L (N 496 L L))))) (N 136 (N 0 (N 0 (N 0 L (N 392 L L)) (N
  200 L (N 456 L L))) (N 168 (N 0 L (N 424 L L)) (N 232 L (N 488 L L)))) (N 152 (N 0 (N 0 L (N 408 L
  L)) (N 216 L (N 472 L L))) (N 184 (N 0 L (N 440 L L)) (N 248 L (N 504 L L)))))) (N 132 (N 0 (N 0
  (N 0 (N 0 L (N 388 L L)) (N 196 L (N 452 L L))) (N 164 (N 0 L (N 420 L L)) (N 228 L (N 484 L L))))
  (N 148 (N 0 (N 0 L (N 404 L L)) (N 212 L (N 468 L L))) (N 180 (N 0 L (N 436 L L)) (N 244 L (N 500
  L L))))) (N 140 (N 0 (N 0 (N 0 L (N 396 L L)) (N 204 L (N 460 L L))) (N 172 (N 0 L (N 428 L L)) (N
  236 L (N 492 L L)))) (N 156 (N 0 (N 0 L (N 412 L L)) (N 220 L (N 476 L L))) (N 188 (N 0 L (N 444 L
  L)) (N 252 L (N 508 L L))))))) (N 130 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 386 L L)) (N 194 L (N 450 L
  L))) (N 162 (N 0 L (N 418 L L)) (N 226 L (N 482 L L)))) (N 146 (N 0 (N 0 L (N 402 L L)) (N 210 L
  (N 466 L L))) (N 178 (N 0 L (N 434 L L)) (N 242 L (N 498 L L))))) (N 138 (N 0 (N 0 (N 0 L (N 394 L
  L)) (N 202 L (N 458 L L))) (N 170 (N 0 L (N 426 L L)) (N 234 L (N 490 L L)))) (N 154 (N 0 (N 0 L
  (N 410 L L)) (N 218 L (N 474 L L))) (N 186 (N 0 L (N 442 L L)) (N 250 L (N 506 L L)))))) (N 134 (N
  0 (N 0 (N 0 (N 0 L (N 390 L L)) (N 198 L (N 454 L L))) (N 166 (N 0 L (N 422 L L)) (N 230 L (N 486
  L L)))) (N 150 (N 0 (N 0 L (N 406 L L)) (N 214 L (N 470 L L))) (N 182 (N 0 L (N 438 L L)) (N 246 L
  (N 502 L L))))) (N 142 (N 0 (N 0 (N 0 L (N 398 L L)) (N 206 L (N 462 L L))) (N 174 (N 0 L (N 430 L
  L)) (N 238 L (N 494 L L)))) (N 158 (N 0 (N 0 L (N 414 L L)) (N 222 L (N 478 L L))) (N 190 (N 0 L
  (N 446 L L)) (N 254 L (N 510 L L)))))))) (N 129 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 385 L L)) (N
  193 L (N 449 L L))) (N 161 (N 0 L (N 417 L L)) (N 225 L (N 481 L L)))) (N 145 (N 0 (N 0 L (N 401 L
  L)) (N 209 L (N 465 L L))) (N 177 (N 0 L (N 433 L L)) (N 241 L (N 497 L L))))) (N 137 (N 0 (N 0 (N
  0 L (N 393 L L)) (N 201 L (N 457 L L))) (N 169 (N 0 L (N 425 L L)) (N 233 L (N 489 L L)))) (N 153
  (N 0 (N 0 L (N 409 L L)) (N 217 L (N 473 L L))) (N 185 (N 0 L (N 441 L L)) (N 249 L (N 505 L
  L)))))) (N 133 (N 0 (N 0 (N 0 (N 0 L (N 389 L L)) (N 197 L (N 453 L L))) (N 165 (N 0 L (N 421 L
  L)) (N 229 L (N 485 L L)))) (N 149 (N 0 (N 0 L (N 405 L L)) (N 213 L (N 469 L L))) (N 181 (N 0 L
  (N 437 L L)) (N 245 L (N 501 L L))))) (N 141 (N 0 (N 0 (N 0 L (N 397 L L)) (N 205 L (N 461 L L)))
  (N 173 (N 0 L (N 429 L L)) (N 237 L (N 493 L L)))) (N 157 (N 0 (N 0 L (N 413 L L)) (N 221 L (N 477
  L L))) (N 189 (N 0 L (N 445 L L)) (N 253 L (N 509 L L))))))) (N 131 (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  387 L L)) (N 195 L (N 451 L L))) (N 163 (N 0 L (N 419 L L)) (N 227 L (N 483 L L)))) (N 147 (N 0 (N
  0 L (N 403 L L)) (N 211 L (N 467 L L))) (N 179 (N 0 L (N 435 L L)) (N 243 L (N 499 L L))))) (N 139
  (N 0 (N 0 (N 0 L (N 395 L L)) (N 203 L (N 459 L L))) (N 171 (N 0 L (N 427 L L)) (N 235 L (N 491 L
  L)))) (N 155 (N 0 (N 0 L (N 411 L L)) (N 219 L (N 475 L L))) (N 187 (N 0 L (N 443 L L)) (N 251 L
  (N 507 L L)))))) (N 135 (N 0 (N 0 (N 0 (N 0 L (N 391 L L)) (N 199 L (N 455 L L))) (N 167 (N 0 L (N
  423 L L)) (N 231 L (N 487 L L)))) (N 151 (N 0 (N 0 L (N 407 L L)) (N 215 L (N 471 L L))) (N 183 (N
  0 L (N 439 L L)) (N 247 L (N 503 L L))))) (N 143 (N 0 (N 0 (N 0 L (N 399 L L)) (N 207 L (N 463 L
  L))) (N 175 (N 0 L (N 431 L L)) (N 239 L (N 495 L L)))) (N 159 (N 0 (N 0 L (N 415 L L)) (N 223 L
  (N 479 L L))) (N 191 (N 0 L (N 447 L L)) (N 255 L (N 511 L L)))))))))) L (N (128, (N 0 (N 0 (N 0
  (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 416 L (N 480 L L))) (N 400 (N 0 L (N 464 L
  L)) (N 432 L (N 496 L L)))) (N 392 (N 0 (N 0 L (N 456 L L)) (N 424 L (N 488 L L))) (N 408 (N 0 L
  (N 472 L L)) (N 440 L (N 504 L L))))) (N 388 (N 0 (N 0 (N 0 L (N 452 L L)) (N 420 L (N 484 L L)))
  (N 404 (N 0 L (N 468 L L)) (N 436 L (N 500 L L)))) (N 396 (N 0 (N 0 L (N 460 L L)) (N 428 L (N 492
  L L))) (N 412 (N 0 L (N 476 L L)) (N 444 L (N 508 L L)))))) (N 386 (N 0 (N 0 (N 0 (N 0 L (N 450 L
  L)) (N 418 L (N 482 L L))) (N 402 (N 0 L (N 466 L L)) (N 434 L (N 498 L L)))) (N 394 (N 0 (N 0 L
  (N 458 L L)) (N 426 L (N 490 L L))) (N 410 (N 0 L (N 474 L L)) (N 442 L (N 506 L L))))) (N 390 (N
  0 (N 0 (N 0 L (N 454 L L)) (N 422 L (N 486 L L))) (N 406 (N 0 L (N 470 L L)) (N 438 L (N 502 L
  L)))) (N 398 (N 0 (N 0 L (N 462 L L)) (N 430 L (N 494 L L))) (N 414 (N 0 L (N 478 L L)) (N 446 L
  (N 510 L L))))))) (N 385 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 449 L L)) (N 417 L (N 481 L L))) (N 401 (N
  0 L (N 465 L L)) (N 433 L (N 497 L L)))) (N 393 (N 0 (N 0 L (N 457 L L)) (N 425 L (N 489 L L))) (N
  409 (N 0 L (N 473 L L)) (N 441 L (N 505 L L))))) (N 389 (N 0 (N 0 (N 0 L (N 453 L L)) (N 421 L (N
  485 L L))) (N 405 (N 0 L (N 469 L L)) (N 437 L (N 501 L L)))) (N 397 (N 0 (N 0 L (N 461 L L)) (N
  429 L (N 493 L L))) (N 413 (N 0 L (N 477 L L)) (N 445 L (N 509 L L)))))) (N 387 (N 0 (N 0 (N 0 (N
  0 L (N 451 L L)) (N 419 L (N 483 L L))) (N 403 (N 0 L (N 467 L L)) (N 435 L (N 499 L L)))) (N 395
  (N 0 (N 0 L (N 459 L L)) (N 427 L (N 491 L L))) (N 411 (N 0 L (N 475 L L)) (N 443 L (N 507 L
  L))))) (N 391 (N 0 (N 0 (N 0 L (N 455 L L)) (N 423 L (N 487 L L))) (N 407 (N 0 L (N 471 L L)) (N
  439 L (N 503 L L)))) (N 399 (N 0 (N 0 L (N 463 L L)) (N 431 L (N 495 L L))) (N 415 (N 0 L (N 479 L
  L)) (N 447 L (N 511 L L))))))))) L L))) (N (256, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N
  512 L L)) (N 256 L L)) (N 128 L (N 384 L L))) (N 96 (N 0 L (N 352 L L)) (N 224 L (N 480 L L)))) (N
  80 (N 0 (N 0 L (N 336 L L)) (N 208 L (N 464 L L))) (N 112 (N 0 L (N 368 L L)) (N 240 L (N 496 L
  L))))) (N 72 (N 0 (N 0 (N 0 L (N 328 L L)) (N 200 L (N 456 L L))) (N 104 (N 0 L (N 360 L L)) (N
  232 L (N 488 L L)))) (N 88 (N 0 (N 0 L (N 344 L L)) (N 216 L (N 472 L L))) (N 120 (N 0 L (N 376 L
  L)) (N 248 L (N 504 L L)))))) (N 68 (N 0 (N 0 (N 0 (N 0 L (N 324 L L)) (N 196 L (N 452 L L))) (N
  100 (N 0 L (N 356 L L)) (N 228 L (N 484 L L)))) (N 84 (N 0 (N 0 L (N 340 L L)) (N 212 L (N 468 L
  L))) (N 116 (N 0 L (N 372 L L)) (N 244 L (N 500 L L))))) (N 76 (N 0 (N 0 (N 0 L (N 332 L L)) (N
  204 L (N 460 L L))) (N 108 (N 0 L (N 364 L L)) (N 236 L (N 492 L L)))) (N 92 (N 0 (N 0 L (N 348 L
  L)) (N 220 L (N 476 L L))) (N 124 (N 0 L (N 380 L L)) (N 252 L (N 508 L L))))))) (N 66 (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 322 L L)) (N 194 L (N 450 L L))) (N 98 (N 0 L (N 354 L L)) (N 226 L (N 482 L
  L)))) (N 82 (N 0 (N 0 L (N 338 L L)) (N 210 L (N 466 L L))) (N 114 (N 0 L (N 370 L L)) (N 242 L (N
  498 L L))))) (N 74 (N 0 (N 0 (N 0 L (N 330 L L)) (N 202 L (N 458 L L))) (N 106 (N 0 L (N 362 L L))
  (N 234 L (N 490 L L)))) (N 90 (N 0 (N 0 L (N 346 L L)) (N 218 L (N 474 L L))) (N 122 (N 0 L (N 378
  L L)) (N 250 L (N 506 L L)))))) (N 70 (N 0 (N 0 (N 0 (N 0 L (N 326 L L)) (N 198 L (N 454 L L))) (N
  102 (N 0 L (N 358 L L)) (N 230 L (N 486 L L)))) (N 86 (N 0 (N 0 L (N 342 L L)) (N 214 L (N 470 L
  L))) (N 118 (N 0 L (N 374 L L)) (N 246 L (N 502 L L))))) (N 78 (N 0 (N 0 (N 0 L (N 334 L L)) (N
  206 L (N 462 L L))) (N 110 (N 0 L (N 366 L L)) (N 238 L (N 494 L L)))) (N 94 (N 0 (N 0 L (N 350 L
  L)) (N 222 L (N 478 L L))) (N 126 (N 0 L (N 382 L L)) (N 254 L (N 510 L L)))))))) (N 65 (N 0 (N 0
  (N 0 (N 0 (N 0 (N 0 L (N 321 L L)) (N 193 L (N 449 L L))) (N 97 (N 0 L (N 353 L L)) (N 225 L (N
  481 L L)))) (N 81 (N 0 (N 0 L (N 337 L L)) (N 209 L (N 465 L L))) (N 113 (N 0 L (N 369 L L)) (N
  241 L (N 497 L L))))) (N 73 (N 0 (N 0 (N 0 L (N 329 L L)) (N 201 L (N 457 L L))) (N 105 (N 0 L (N
  361 L L)) (N 233 L (N 489 L L)))) (N 89 (N 0 (N 0 L (N 345 L L)) (N 217 L (N 473 L L))) (N 121 (N
  0 L (N 377 L L)) (N 249 L (N 505 L L)))))) (N 69 (N 0 (N 0 (N 0 (N 0 L (N 325 L L)) (N 197 L (N
  453 L L))) (N 101 (N 0 L (N 357 L L)) (N 229 L (N 485 L L)))) (N 85 (N 0 (N 0 L (N 341 L L)) (N
  213 L (N 469 L L))) (N 117 (N 0 L (N 373 L L)) (N 245 L (N 501 L L))))) (N 77 (N 0 (N 0 (N 0 L (N
  333 L L)) (N 205 L (N 461 L L))) (N 109 (N 0 L (N 365 L L)) (N 237 L (N 493 L L)))) (N 93 (N 0 (N
  0 L (N 349 L L)) (N 221 L (N 477 L L))) (N 125 (N 0 L (N 381 L L)) (N 253 L (N 509 L L))))))) (N
  67 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 323 L L)) (N 195 L (N 451 L L))) (N 99 (N 0 L (N 355 L L)) (N 227
  L (N 483 L L)))) (N 83 (N 0 (N 0 L (N 339 L L)) (N 211 L (N 467 L L))) (N 115 (N 0 L (N 371 L L))
  (N 243 L (N 499 L L))))) (N 75 (N 0 (N 0 (N 0 L (N 331 L L)) (N 203 L (N 459 L L))) (N 107 (N 0 L
  (N 363 L L)) (N 235 L (N 491 L L)))) (N 91 (N 0 (N 0 L (N 347 L L)) (N 219 L (N 475 L L))) (N 123
  (N 0 L (N 379 L L)) (N 251 L (N 507 L L)))))) (N 71 (N 0 (N 0 (N 0 (N 0 L (N 327 L L)) (N 199 L (N
  455 L L))) (N 103 (N 0 L (N 359 L L)) (N 231 L (N 487 L L)))) (N 87 (N 0 (N 0 L (N 343 L L)) (N
  215 L (N 471 L L))) (N 119 (N 0 L (N 375 L L)) (N 247 L (N 503 L L))))) (N 79 (N 0 (N 0 (N 0 L (N
  335 L L)) (N 207 L (N 463 L L))) (N 111 (N 0 L (N 367 L L)) (N 239 L (N 495 L L)))) (N 95 (N 0 (N
  0 L (N 351 L L)) (N 223 L (N 479 L L))) (N 127 (N 0 L (N 383 L L)) (N 255 L (N 511 L L))))))))))
  (N (0, L) L (N (128, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 352 L
  (N 480 L L))) (N 336 (N 0 L (N 464 L L)) (N 368 L (N 496 L L)))) (N 328 (N 0 (N 0 L (N 456 L L))
  (N 360 L (N 488 L L))) (N 344 (N 0 L (N 472 L L)) (N 376 L (N 504 L L))))) (N 324 (N 0 (N 0 (N 0 L
  (N 452 L L)) (N 356 L (N 484 L L))) (N 340 (N 0 L (N 468 L L)) (N 372 L (N 500 L L)))) (N 332 (N 0
  (N 0 L (N 460 L L)) (N 364 L (N 492 L L))) (N 348 (N 0 L (N 476 L L)) (N 380 L (N 508 L L)))))) (N
  322 (N 0 (N 0 (N 0 (N 0 L (N 450 L L)) (N 354 L (N 482 L L))) (N 338 (N 0 L (N 466 L L)) (N 370 L
  (N 498 L L)))) (N 330 (N 0 (N 0 L (N 458 L L)) (N 362 L (N 490 L L))) (N 346 (N 0 L (N 474 L L))
  (N 378 L (N 506 L L))))) (N 326 (N 0 (N 0 (N 0 L (N 454 L L)) (N 358 L (N 486 L L))) (N 342 (N 0 L
  (N 470 L L)) (N 374 L (N 502 L L)))) (N 334 (N 0 (N 0 L (N 462 L L)) (N 366 L (N 494 L L))) (N 350
  (N 0 L (N 478 L L)) (N 382 L (N 510 L L))))))) (N 321 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 449 L L)) (N
  353 L (N 481 L L))) (N 337 (N 0 L (N 465 L L)) (N 369 L (N 497 L L)))) (N 329 (N 0 (N 0 L (N 457 L
  L)) (N 361 L (N 489 L L))) (N 345 (N 0 L (N 473 L L)) (N 377 L (N 505 L L))))) (N 325 (N 0 (N 0 (N
  0 L (N 453 L L)) (N 357 L (N 485 L L))) (N 341 (N 0 L (N 469 L L)) (N 373 L (N 501 L L)))) (N 333
  (N 0 (N 0 L (N 461 L L)) (N 365 L (N 493 L L))) (N 349 (N 0 L (N 477 L L)) (N 381 L (N 509 L
  L)))))) (N 323 (N 0 (N 0 (N 0 (N 0 L (N 451 L L)) (N 355 L (N 483 L L))) (N 339 (N 0 L (N 467 L
  L)) (N 371 L (N 499 L L)))) (N 331 (N 0 (N 0 L (N 459 L L)) (N 363 L (N 491 L L))) (N 347 (N 0 L
  (N 475 L L)) (N 379 L (N 507 L L))))) (N 327 (N 0 (N 0 (N 0 L (N 455 L L)) (N 359 L (N 487 L L)))
  (N 343 (N 0 L (N 471 L L)) (N 375 L (N 503 L L)))) (N 335 (N 0 (N 0 L (N 463 L L)) (N 367 L (N 495
  L L))) (N 351 (N 0 L (N 479 L L)) (N 383 L (N 511 L L))))))))) L L)) (N (128, (N 0 (N 0 (N 0 (N 0
  (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 224 L (N 480 L L))) (N 208 (N 0 L (N 464 L L))
  (N 240 L (N 496 L L)))) (N 200 (N 0 (N 0 L (N 456 L L)) (N 232 L (N 488 L L))) (N 216 (N 0 L (N
  472 L L)) (N 248 L (N 504 L L))))) (N 196 (N 0 (N 0 (N 0 L (N 452 L L)) (N 228 L (N 484 L L))) (N
  212 (N 0 L (N 468 L L)) (N 244 L (N 500 L L)))) (N 204 (N 0 (N 0 L (N 460 L L)) (N 236 L (N 492 L
  L))) (N 220 (N 0 L (N 476 L L)) (N 252 L (N 508 L L)))))) (N 194 (N 0 (N 0 (N 0 (N 0 L (N 450 L
  L)) (N 226 L (N 482 L L))) (N 210 (N 0 L (N 466 L L)) (N 242 L (N 498 L L)))) (N 202 (N 0 (N 0 L
  (N 458 L L)) (N 234 L (N 490 L L))) (N 218 (N 0 L (N 474 L L)) (N 250 L (N 506 L L))))) (N 198 (N
  0 (N 0 (N 0 L (N 454 L L)) (N 230 L (N 486 L L))) (N 214 (N 0 L (N 470 L L)) (N 246 L (N 502 L
  L)))) (N 206 (N 0 (N 0 L (N 462 L L)) (N 238 L (N 494 L L))) (N 222 (N 0 L (N 478 L L)) (N 254 L
  (N 510 L L))))))) (N 193 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 449 L L)) (N 225 L (N 481 L L))) (N 209 (N
  0 L (N 465 L L)) (N 241 L (N 497 L L)))) (N 201 (N 0 (N 0 L (N 457 L L)) (N 233 L (N 489 L L))) (N
  217 (N 0 L (N 473 L L)) (N 249 L (N 505 L L))))) (N 197 (N 0 (N 0 (N 0 L (N 453 L L)) (N 229 L (N
  485 L L))) (N 213 (N 0 L (N 469 L L)) (N 245 L (N 501 L L)))) (N 205 (N 0 (N 0 L (N 461 L L)) (N
  237 L (N 493 L L))) (N 221 (N 0 L (N 477 L L)) (N 253 L (N 509 L L)))))) (N 195 (N 0 (N 0 (N 0 (N
  0 L (N 451 L L)) (N 227 L (N 483 L L))) (N 211 (N 0 L (N 467 L L)) (N 243 L (N 499 L L)))) (N 203
  (N 0 (N 0 L (N 459 L L)) (N 235 L (N 491 L L))) (N 219 (N 0 L (N 475 L L)) (N 251 L (N 507 L
  L))))) (N 199 (N 0 (N 0 (N 0 L (N 455 L L)) (N 231 L (N 487 L L))) (N 215 (N 0 L (N 471 L L)) (N
  247 L (N 503 L L)))) (N 207 (N 0 (N 0 L (N 463 L L)) (N 239 L (N 495 L L))) (N 223 (N 0 L (N 479 L
  L)) (N 255 L (N 511 L L))))))))) L (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N
  480 L L)) (N 464 L (N 496 L L))) (N 456 (N 0 L (N 488 L L)) (N 472 L (N 504 L L)))) (N 452 (N 0 (N
  0 L (N 484 L L)) (N 468 L (N 500 L L))) (N 460 (N 0 L (N 492 L L)) (N 476 L (N 508 L L))))) (N 450
  (N 0 (N 0 (N 0 L (N 482 L L)) (N 466 L (N 498 L L))) (N 458 (N 0 L (N 490 L L)) (N 474 L (N 506 L
  L)))) (N 454 (N 0 (N 0 L (N 486 L L)) (N 470 L (N 502 L L))) (N 462 (N 0 L (N 494 L L)) (N 478 L
  (N 510 L L)))))) (N 449 (N 0 (N 0 (N 0 (N 0 L (N 481 L L)) (N 465 L (N 497 L L))) (N 457 (N 0 L (N
  489 L L)) (N 473 L (N 505 L L)))) (N 453 (N 0 (N 0 L (N 485 L L)) (N 469 L (N 501 L L))) (N 461 (N
  0 L (N 493 L L)) (N 477 L (N 509 L L))))) (N 451 (N 0 (N 0 (N 0 L (N 483 L L)) (N 467 L (N 499 L
  L))) (N 459 (N 0 L (N 491 L L)) (N 475 L (N 507 L L)))) (N 455 (N 0 (N 0 L (N 487 L L)) (N 471 L
  (N 503 L L))) (N 463 (N 0 L (N 495 L L)) (N 479 L (N 511 L L)))))))) L L)))) (N (0, L) (N (0, L)
  (N (0, L) L (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 304 L (N 496
  L L))) (N 296 (N 0 L (N 488 L L)) (N 440 L (N 504 L L)))) (N 292 (N 0 (N 0 L (N 484 L L)) (N 436 L
  (N 500 L L))) (N 300 (N 0 L (N 492 L L)) (N 444 L (N 508 L L))))) (N 290 (N 0 (N 0 (N 0 L (N 482 L
  L)) (N 434 L (N 498 L L))) (N 298 (N 0 L (N 490 L L)) (N 442 L (N 506 L L)))) (N 294 (N 0 (N 0 L
  (N 486 L L)) (N 438 L (N 502 L L))) (N 302 (N 0 L (N 494 L L)) (N 446 L (N 510 L L)))))) (N 289 (N
  0 (N 0 (N 0 (N 0 L (N 481 L L)) (N 433 L (N 497 L L))) (N 297 (N 0 L (N 489 L L)) (N 441 L (N 505
  L L)))) (N 293 (N 0 (N 0 L (N 485 L L)) (N 437 L (N 501 L L))) (N 301 (N 0 L (N 493 L L)) (N 445 L
  (N 509 L L))))) (N 291 (N 0 (N 0 (N 0 L (N 483 L L)) (N 435 L (N 499 L L))) (N 299 (N 0 L (N 491 L
  L)) (N 443 L (N 507 L L)))) (N 295 (N 0 (N 0 L (N 487 L L)) (N 439 L (N 503 L L))) (N 303 (N 0 L
  (N 495 L L)) (N 447 L (N 511 L L)))))))) L L)) (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512
  L L)) (N 448 L L)) (N 176 L (N 496 L L))) (N 168 (N 0 L (N 488 L L)) (N 440 L (N 504 L L)))) (N
  164 (N 0 (N 0 L (N 484 L L)) (N 436 L (N 500 L L))) (N 172 (N 0 L (N 492 L L)) (N 444 L (N 508 L
  L))))) (N 162 (N 0 (N 0 (N 0 L (N 482 L L)) (N 434 L (N 498 L L))) (N 170 (N 0 L (N 490 L L)) (N
  442 L (N 506 L L)))) (N 166 (N 0 (N 0 L (N 486 L L)) (N 438 L (N 502 L L))) (N 174 (N 0 L (N 494 L
  L)) (N 446 L (N 510 L L)))))) (N 161 (N 0 (N 0 (N 0 (N 0 L (N 481 L L)) (N 433 L (N 497 L L))) (N
  169 (N 0 L (N 489 L L)) (N 441 L (N 505 L L)))) (N 165 (N 0 (N 0 L (N 485 L L)) (N 437 L (N 501 L
  L))) (N 173 (N 0 L (N 493 L L)) (N 445 L (N 509 L L))))) (N 163 (N 0 (N 0 (N 0 L (N 483 L L)) (N
  435 L (N 499 L L))) (N 171 (N 0 L (N 491 L L)) (N 443 L (N 507 L L)))) (N 167 (N 0 (N 0 L (N 487 L
  L)) (N 439 L (N 503 L L))) (N 175 (N 0 L (N 495 L L)) (N 447 L (N 511 L L)))))))) L (N (64, (N 0
  (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 432 L (N 496 L L))) (N 424 (N 0 L (N
  488 L L)) (N 440 L (N 504 L L)))) (N 420 (N 0 (N 0 L (N 484 L L)) (N 436 L (N 500 L L))) (N 428 (N
  0 L (N 492 L L)) (N 444 L (N 508 L L))))) (N 418 (N 0 (N 0 (N 0 L (N 482 L L)) (N 434 L (N 498 L
  L))) (N 426 (N 0 L (N 490 L L)) (N 442 L (N 506 L L)))) (N 422 (N 0 (N 0 L (N 486 L L)) (N 438 L
  (N 502 L L))) (N 430 (N 0 L (N 494 L L)) (N 446 L (N 510 L L)))))) (N 417 (N 0 (N 0 (N 0 (N 0 L (N
  481 L L)) (N 433 L (N 497 L L))) (N 425 (N 0 L (N 489 L L)) (N 441 L (N 505 L L)))) (N 421 (N 0 (N
  0 L (N 485 L L)) (N 437 L (N 501 L L))) (N 429 (N 0 L (N 493 L L)) (N 445 L (N 509 L L))))) (N 419
  (N 0 (N 0 (N 0 L (N 483 L L)) (N 435 L (N 499 L L))) (N 427 (N 0 L (N 491 L L)) (N 443 L (N 507 L
  L)))) (N 423 (N 0 (N 0 L (N 487 L L)) (N 439 L (N 503 L L))) (N 431 (N 0 L (N 495 L L)) (N 447 L
  (N 511 L L)))))))) L L))) (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L))
  (N 112 L (N 496 L L))) (N 104 (N 0 L (N 488 L L)) (N 376 L (N 504 L L)))) (N 100 (N 0 (N 0 L (N
  484 L L)) (N 372 L (N 500 L L))) (N 108 (N 0 L (N 492 L L)) (N 380 L (N 508 L L))))) (N 98 (N 0 (N
  0 (N 0 L (N 482 L L)) (N 370 L (N 498 L L))) (N 106 (N 0 L (N 490 L L)) (N 378 L (N 506 L L)))) (N
  102 (N 0 (N 0 L (N 486 L L)) (N 374 L (N 502 L L))) (N 110 (N 0 L (N 494 L L)) (N 382 L (N 510 L
  L)))))) (N 97 (N 0 (N 0 (N 0 (N 0 L (N 481 L L)) (N 369 L (N 497 L L))) (N 105 (N 0 L (N 489 L L))
  (N 377 L (N 505 L L)))) (N 101 (N 0 (N 0 L (N 485 L L)) (N 373 L (N 501 L L))) (N 109 (N 0 L (N
  493 L L)) (N 381 L (N 509 L L))))) (N 99 (N 0 (N 0 (N 0 L (N 483 L L)) (N 371 L (N 499 L L))) (N
  107 (N 0 L (N 491 L L)) (N 379 L (N 507 L L)))) (N 103 (N 0 (N 0 L (N 487 L L)) (N 375 L (N 503 L
  L))) (N 111 (N 0 L (N 495 L L)) (N 383 L (N 511 L L)))))))) (N (0, L) L (N (64, (N 0 (N 0 (N 0 (N
  0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 368 L (N 496 L L))) (N 360 (N 0 L (N 488 L L)) (N
  376 L (N 504 L L)))) (N 356 (N 0 (N 0 L (N 484 L L)) (N 372 L (N 500 L L))) (N 364 (N 0 L (N 492 L
  L)) (N 380 L (N 508 L L))))) (N 354 (N 0 (N 0 (N 0 L (N 482 L L)) (N 370 L (N 498 L L))) (N 362 (N
  0 L (N 490 L L)) (N 378 L (N 506 L L)))) (N 358 (N 0 (N 0 L (N 486 L L)) (N 374 L (N 502 L L))) (N
  366 (N 0 L (N 494 L L)) (N 382 L (N 510 L L)))))) (N 353 (N 0 (N 0 (N 0 (N 0 L (N 481 L L)) (N 369
  L (N 497 L L))) (N 361 (N 0 L (N 489 L L)) (N 377 L (N 505 L L)))) (N 357 (N 0 (N 0 L (N 485 L L))
  (N 373 L (N 501 L L))) (N 365 (N 0 L (N 493 L L)) (N 381 L (N 509 L L))))) (N 355 (N 0 (N 0 (N 0 L
  (N 483 L L)) (N 371 L (N 499 L L))) (N 363 (N 0 L (N 491 L L)) (N 379 L (N 507 L L)))) (N 359 (N 0
  (N 0 L (N 487 L L)) (N 375 L (N 503 L L))) (N 367 (N 0 L (N 495 L L)) (N 383 L (N 511 L L))))))))
  L L)) (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 240 L (N 496 L
  L))) (N 232 (N 0 L (N 488 L L)) (N 248 L (N 504 L L)))) (N 228 (N 0 (N 0 L (N 484 L L)) (N 244 L
  (N 500 L L))) (N 236 (N 0 L (N 492 L L)) (N 252 L (N 508 L L))))) (N 226 (N 0 (N 0 (N 0 L (N 482 L
  L)) (N 242 L (N 498 L L))) (N 234 (N 0 L (N 490 L L)) (N 250 L (N 506 L L)))) (N 230 (N 0 (N 0 L
  (N 486 L L)) (N 246 L (N 502 L L))) (N 238 (N 0 L (N 494 L L)) (N 254 L (N 510 L L)))))) (N 225 (N
  0 (N 0 (N 0 (N 0 L (N 481 L L)) (N 241 L (N 497 L L))) (N 233 (N 0 L (N 489 L L)) (N 249 L (N 505
  L L)))) (N 229 (N 0 (N 0 L (N 485 L L)) (N 245 L (N 501 L L))) (N 237 (N 0 L (N 493 L L)) (N 253 L
  (N 509 L L))))) (N 227 (N 0 (N 0 (N 0 L (N 483 L L)) (N 243 L (N 499 L L))) (N 235 (N 0 L (N 491 L
  L)) (N 251 L (N 507 L L)))) (N 231 (N 0 (N 0 L (N 487 L L)) (N 247 L (N 503 L L))) (N 239 (N 0 L
  (N 495 L L)) (N 255 L (N 511 L L)))))))) L (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N
  496 L L)) (N 488 L (N 504 L L))) (N 484 (N 0 L (N 500 L L)) (N 492 L (N 508 L L)))) (N 482 (N 0 (N
  0 L (N 498 L L)) (N 490 L (N 506 L L))) (N 486 (N 0 L (N 502 L L)) (N 494 L (N 510 L L))))) (N 481
  (N 0 (N 0 (N 0 L (N 497 L L)) (N 489 L (N 505 L L))) (N 485 (N 0 L (N 501 L L)) (N 493 L (N 509 L
  L)))) (N 483 (N 0 (N 0 L (N 499 L L)) (N 491 L (N 507 L L))) (N 487 (N 0 L (N 503 L L)) (N 495 L
  (N 511 L L))))))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (64, (N 0 (N 0 (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 288 L (N 480 L L))) (N 280 (N 0 L (N 472 L L)) (N
  440 L (N 504 L L)))) (N 276 (N 0 (N 0 L (N 468 L L)) (N 436 L (N 500 L L))) (N 284 (N 0 L (N 476 L
  L)) (N 444 L (N 508 L L))))) (N 274 (N 0 (N 0 (N 0 L (N 466 L L)) (N 434 L (N 498 L L))) (N 282 (N
  0 L (N 474 L L)) (N 442 L (N 506 L L)))) (N 278 (N 0 (N 0 L (N 470 L L)) (N 438 L (N 502 L L))) (N
  286 (N 0 L (N 478 L L)) (N 446 L (N 510 L L)))))) (N 273 (N 0 (N 0 (N 0 (N 0 L (N 465 L L)) (N 433
  L (N 497 L L))) (N 281 (N 0 L (N 473 L L)) (N 441 L (N 505 L L)))) (N 277 (N 0 (N 0 L (N 469 L L))
  (N 437 L (N 501 L L))) (N 285 (N 0 L (N 477 L L)) (N 445 L (N 509 L L))))) (N 275 (N 0 (N 0 (N 0 L
  (N 467 L L)) (N 435 L (N 499 L L))) (N 283 (N 0 L (N 475 L L)) (N 443 L (N 507 L L)))) (N 279 (N 0
  (N 0 L (N 471 L L)) (N 439 L (N 503 L L))) (N 287 (N 0 L (N 479 L L)) (N 447 L (N 511 L L))))))))
  L L)) (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 160 L (N 480 L
  L))) (N 152 (N 0 L (N 472 L L)) (N 440 L (N 504 L L)))) (N 148 (N 0 (N 0 L (N 468 L L)) (N 436 L
  (N 500 L L))) (N 156 (N 0 L (N 476 L L)) (N 444 L (N 508 L L))))) (N 146 (N 0 (N 0 (N 0 L (N 466 L
  L)) (N 434 L (N 498 L L))) (N 154 (N 0 L (N 474 L L)) (N 442 L (N 506 L L)))) (N 150 (N 0 (N 0 L
  (N 470 L L)) (N 438 L (N 502 L L))) (N 158 (N 0 L (N 478 L L)) (N 446 L (N 510 L L)))))) (N 145 (N
  0 (N 0 (N 0 (N 0 L (N 465 L L)) (N 433 L (N 497 L L))) (N 153 (N 0 L (N 473 L L)) (N 441 L (N 505
  L L)))) (N 149 (N 0 (N 0 L (N 469 L L)) (N 437 L (N 501 L L))) (N 157 (N 0 L (N 477 L L)) (N 445 L
  (N 509 L L))))) (N 147 (N 0 (N 0 (N 0 L (N 467 L L)) (N 435 L (N 499 L L))) (N 155 (N 0 L (N 475 L
  L)) (N 443 L (N 507 L L)))) (N 151 (N 0 (N 0 L (N 471 L L)) (N 439 L (N 503 L L))) (N 159 (N 0 L
  (N 479 L L)) (N 447 L (N 511 L L)))))))) L (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 448 L L)) (N 416 L (N 480 L L))) (N 408 (N 0 L (N 472 L L)) (N 440 L (N 504 L L)))) (N 404
  (N 0 (N 0 L (N 468 L L)) (N 436 L (N 500 L L))) (N 412 (N 0 L (N 476 L L)) (N 444 L (N 508 L
  L))))) (N 402 (N 0 (N 0 (N 0 L (N 466 L L)) (N 434 L (N 498 L L))) (N 410 (N 0 L (N 474 L L)) (N
  442 L (N 506 L L)))) (N 406 (N 0 (N 0 L (N 470 L L)) (N 438 L (N 502 L L))) (N 414 (N 0 L (N 478 L
  L)) (N 446 L (N 510 L L)))))) (N 401 (N 0 (N 0 (N 0 (N 0 L (N 465 L L)) (N 433 L (N 497 L L))) (N
  409 (N 0 L (N 473 L L)) (N 441 L (N 505 L L)))) (N 405 (N 0 (N 0 L (N 469 L L)) (N 437 L (N 501 L
  L))) (N 413 (N 0 L (N 477 L L)) (N 445 L (N 509 L L))))) (N 403 (N 0 (N 0 (N 0 L (N 467 L L)) (N
  435 L (N 499 L L))) (N 411 (N 0 L (N 475 L L)) (N 443 L (N 507 L L)))) (N 407 (N 0 (N 0 L (N 471 L
  L)) (N 439 L (N 503 L L))) (N 415 (N 0 L (N 479 L L)) (N 447 L (N 511 L L)))))))) L L))) (N (64,
  (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 96 L (N 480 L L))) (N 88 (N 0 L
  (N 472 L L)) (N 376 L (N 504 L L)))) (N 84 (N 0 (N 0 L (N 468 L L)) (N 372 L (N 500 L L))) (N 92
  (N 0 L (N 476 L L)) (N 380 L (N 508 L L))))) (N 82 (N 0 (N 0 (N 0 L (N 466 L L)) (N 370 L (N 498 L
  L))) (N 90 (N 0 L (N 474 L L)) (N 378 L (N 506 L L)))) (N 86 (N 0 (N 0 L (N 470 L L)) (N 374 L (N
  502 L L))) (N 94 (N 0 L (N 478 L L)) (N 382 L (N 510 L L)))))) (N 81 (N 0 (N 0 (N 0 (N 0 L (N 465
  L L)) (N 369 L (N 497 L L))) (N 89 (N 0 L (N 473 L L)) (N 377 L (N 505 L L)))) (N 85 (N 0 (N 0 L
  (N 469 L L)) (N 373 L (N 501 L L))) (N 93 (N 0 L (N 477 L L)) (N 381 L (N 509 L L))))) (N 83 (N 0
  (N 0 (N 0 L (N 467 L L)) (N 371 L (N 499 L L))) (N 91 (N 0 L (N 475 L L)) (N 379 L (N 507 L L))))
  (N 87 (N 0 (N 0 L (N 471 L L)) (N 375 L (N 503 L L))) (N 95 (N 0 L (N 479 L L)) (N 383 L (N 511 L
  L)))))))) (N (0, L) L (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N
  352 L (N 480 L L))) (N 344 (N 0 L (N 472 L L)) (N 376 L (N 504 L L)))) (N 340 (N 0 (N 0 L (N 468 L
  L)) (N 372 L (N 500 L L))) (N 348 (N 0 L (N 476 L L)) (N 380 L (N 508 L L))))) (N 338 (N 0 (N 0 (N
  0 L (N 466 L L)) (N 370 L (N 498 L L))) (N 346 (N 0 L (N 474 L L)) (N 378 L (N 506 L L)))) (N 342
  (N 0 (N 0 L (N 470 L L)) (N 374 L (N 502 L L))) (N 350 (N 0 L (N 478 L L)) (N 382 L (N 510 L
  L)))))) (N 337 (N 0 (N 0 (N 0 (N 0 L (N 465 L L)) (N 369 L (N 497 L L))) (N 345 (N 0 L (N 473 L
  L)) (N 377 L (N 505 L L)))) (N 341 (N 0 (N 0 L (N 469 L L)) (N 373 L (N 501 L L))) (N 349 (N 0 L
  (N 477 L L)) (N 381 L (N 509 L L))))) (N 339 (N 0 (N 0 (N 0 L (N 467 L L)) (N 371 L (N 499 L L)))
  (N 347 (N 0 L (N 475 L L)) (N 379 L (N 507 L L)))) (N 343 (N 0 (N 0 L (N 471 L L)) (N 375 L (N 503
  L L))) (N 351 (N 0 L (N 479 L L)) (N 383 L (N 511 L L)))))))) L L)) (N (64, (N 0 (N 0 (N 0 (N 0 (N
  0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 224 L (N 480 L L))) (N 216 (N 0 L (N 472 L L)) (N 248 L
  (N 504 L L)))) (N 212 (N 0 (N 0 L (N 468 L L)) (N 244 L (N 500 L L))) (N 220 (N 0 L (N 476 L L))
  (N 252 L (N 508 L L))))) (N 210 (N 0 (N 0 (N 0 L (N 466 L L)) (N 242 L (N 498 L L))) (N 218 (N 0 L
  (N 474 L L)) (N 250 L (N 506 L L)))) (N 214 (N 0 (N 0 L (N 470 L L)) (N 246 L (N 502 L L))) (N 222
  (N 0 L (N 478 L L)) (N 254 L (N 510 L L)))))) (N 209 (N 0 (N 0 (N 0 (N 0 L (N 465 L L)) (N 241 L
  (N 497 L L))) (N 217 (N 0 L (N 473 L L)) (N 249 L (N 505 L L)))) (N 213 (N 0 (N 0 L (N 469 L L))
  (N 245 L (N 501 L L))) (N 221 (N 0 L (N 477 L L)) (N 253 L (N 509 L L))))) (N 211 (N 0 (N 0 (N 0 L
  (N 467 L L)) (N 243 L (N 499 L L))) (N 219 (N 0 L (N 475 L L)) (N 251 L (N 507 L L)))) (N 215 (N 0
  (N 0 L (N 471 L L)) (N 247 L (N 503 L L))) (N 223 (N 0 L (N 479 L L)) (N 255 L (N 511 L L))))))))
  L (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 472 L (N 504 L L))) (N 468
  (N 0 L (N 500 L L)) (N 476 L (N 508 L L)))) (N 466 (N 0 (N 0 L (N 498 L L)) (N 474 L (N 506 L L)))
  (N 470 (N 0 L (N 502 L L)) (N 478 L (N 510 L L))))) (N 465 (N 0 (N 0 (N 0 L (N 497 L L)) (N 473 L
  (N 505 L L))) (N 469 (N 0 L (N 501 L L)) (N 477 L (N 509 L L)))) (N 467 (N 0 (N 0 L (N 499 L L))
  (N 475 L (N 507 L L))) (N 471 (N 0 L (N 503 L L)) (N 479 L (N 511 L L))))))) L L)))) (N (0, L) (N
  (0, L) (N (0, L) L (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 320 L
  (N 448 L L))) (N 312 (N 0 L (N 440 L L)) (N 376 L (N 504 L L)))) (N 308 (N 0 (N 0 L (N 436 L L))
  (N 372 L (N 500 L L))) (N 316 (N 0 L (N 444 L L)) (N 380 L (N 508 L L))))) (N 306 (N 0 (N 0 (N 0 L
  (N 434 L L)) (N 370 L (N 498 L L))) (N 314 (N 0 L (N 442 L L)) (N 378 L (N 506 L L)))) (N 310 (N 0
  (N 0 L (N 438 L L)) (N 374 L (N 502 L L))) (N 318 (N 0 L (N 446 L L)) (N 382 L (N 510 L L)))))) (N
  305 (N 0 (N 0 (N 0 (N 0 L (N 433 L L)) (N 369 L (N 497 L L))) (N 313 (N 0 L (N 441 L L)) (N 377 L
  (N 505 L L)))) (N 309 (N 0 (N 0 L (N 437 L L)) (N 373 L (N 501 L L))) (N 317 (N 0 L (N 445 L L))
  (N 381 L (N 509 L L))))) (N 307 (N 0 (N 0 (N 0 L (N 435 L L)) (N 371 L (N 499 L L))) (N 315 (N 0 L
  (N 443 L L)) (N 379 L (N 507 L L)))) (N 311 (N 0 (N 0 L (N 439 L L)) (N 375 L (N 503 L L))) (N 319
  (N 0 L (N 447 L L)) (N 383 L (N 511 L L)))))))) L L)) (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 256 L L)) (N 192 L (N 448 L L))) (N 184 (N 0 L (N 440 L L)) (N 248 L (N 504 L
  L)))) (N 180 (N 0 (N 0 L (N 436 L L)) (N 244 L (N 500 L L))) (N 188 (N 0 L (N 444 L L)) (N 252 L
  (N 508 L L))))) (N 178 (N 0 (N 0 (N 0 L (N 434 L L)) (N 242 L (N 498 L L))) (N 186 (N 0 L (N 442 L
  L)) (N 250 L (N 506 L L)))) (N 182 (N 0 (N 0 L (N 438 L L)) (N 246 L (N 502 L L))) (N 190 (N 0 L
  (N 446 L L)) (N 254 L (N 510 L L)))))) (N 177 (N 0 (N 0 (N 0 (N 0 L (N 433 L L)) (N 241 L (N 497 L
  L))) (N 185 (N 0 L (N 441 L L)) (N 249 L (N 505 L L)))) (N 181 (N 0 (N 0 L (N 437 L L)) (N 245 L
  (N 501 L L))) (N 189 (N 0 L (N 445 L L)) (N 253 L (N 509 L L))))) (N 179 (N 0 (N 0 (N 0 L (N 435 L
  L)) (N 243 L (N 499 L L))) (N 187 (N 0 L (N 443 L L)) (N 251 L (N 507 L L)))) (N 183 (N 0 (N 0 L
  (N 439 L L)) (N 247 L (N 503 L L))) (N 191 (N 0 L (N 447 L L)) (N 255 L (N 511 L L)))))))) L (N
  (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 440 L (N 504 L L))) (N 436 (N 0
  L (N 500 L L)) (N 444 L (N 508 L L)))) (N 434 (N 0 (N 0 L (N 498 L L)) (N 442 L (N 506 L L))) (N
  438 (N 0 L (N 502 L L)) (N 446 L (N 510 L L))))) (N 433 (N 0 (N 0 (N 0 L (N 497 L L)) (N 441 L (N
  505 L L))) (N 437 (N 0 L (N 501 L L)) (N 445 L (N 509 L L)))) (N 435 (N 0 (N 0 L (N 499 L L)) (N
  443 L (N 507 L L))) (N 439 (N 0 L (N 503 L L)) (N 447 L (N 511 L L))))))) L L))) (N (64, (N 0 (N 0
  (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 128 L (N 384 L L))) (N 120 (N 0 L (N 376 L
  L)) (N 248 L (N 504 L L)))) (N 116 (N 0 (N 0 L (N 372 L L)) (N 244 L (N 500 L L))) (N 124 (N 0 L
  (N 380 L L)) (N 252 L (N 508 L L))))) (N 114 (N 0 (N 0 (N 0 L (N 370 L L)) (N 242 L (N 498 L L)))
  (N 122 (N 0 L (N 378 L L)) (N 250 L (N 506 L L)))) (N 118 (N 0 (N 0 L (N 374 L L)) (N 246 L (N 502
  L L))) (N 126 (N 0 L (N 382 L L)) (N 254 L (N 510 L L)))))) (N 113 (N 0 (N 0 (N 0 (N 0 L (N 369 L
  L)) (N 241 L (N 497 L L))) (N 121 (N 0 L (N 377 L L)) (N 249 L (N 505 L L)))) (N 117 (N 0 (N 0 L
  (N 373 L L)) (N 245 L (N 501 L L))) (N 125 (N 0 L (N 381 L L)) (N 253 L (N 509 L L))))) (N 115 (N
  0 (N 0 (N 0 L (N 371 L L)) (N 243 L (N 499 L L))) (N 123 (N 0 L (N 379 L L)) (N 251 L (N 507 L
  L)))) (N 119 (N 0 (N 0 L (N 375 L L)) (N 247 L (N 503 L L))) (N 127 (N 0 L (N 383 L L)) (N 255 L
  (N 511 L L)))))))) (N (0, L) L (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L))
  (N 376 L (N 504 L L))) (N 372 (N 0 L (N 500 L L)) (N 380 L (N 508 L L)))) (N 370 (N 0 (N 0 L (N
  498 L L)) (N 378 L (N 506 L L))) (N 374 (N 0 L (N 502 L L)) (N 382 L (N 510 L L))))) (N 369 (N 0
  (N 0 (N 0 L (N 497 L L)) (N 377 L (N 505 L L))) (N 373 (N 0 L (N 501 L L)) (N 381 L (N 509 L L))))
  (N 371 (N 0 (N 0 L (N 499 L L)) (N 379 L (N 507 L L))) (N 375 (N 0 L (N 503 L L)) (N 383 L (N 511
  L L))))))) L L)) (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 248 L (N 504
  L L))) (N 244 (N 0 L (N 500 L L)) (N 252 L (N 508 L L)))) (N 242 (N 0 (N 0 L (N 498 L L)) (N 250 L
  (N 506 L L))) (N 246 (N 0 L (N 502 L L)) (N 254 L (N 510 L L))))) (N 241 (N 0 (N 0 (N 0 L (N 497 L
  L)) (N 249 L (N 505 L L))) (N 245 (N 0 L (N 501 L L)) (N 253 L (N 509 L L)))) (N 243 (N 0 (N 0 L
  (N 499 L L)) (N 251 L (N 507 L L))) (N 247 (N 0 L (N 503 L L)) (N 255 L (N 511 L L))))))) L (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 500 L (N 508 L L))) (N 498 (N 0 L (N
  506 L L)) (N 502 L (N 510 L L)))) (N 497 (N 0 (N 0 L (N 505 L L)) (N 501 L (N 509 L L))) (N 499 (N
  0 L (N 507 L L)) (N 503 L (N 511 L L)))))) L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N
  (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 268 L (N 508 L L))) (N
  266 (N 0 L (N 506 L L)) (N 494 L (N 510 L L)))) (N 265 (N 0 (N 0 L (N 505 L L)) (N 493 L (N 509 L
  L))) (N 267 (N 0 L (N 507 L L)) (N 495 L (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 496 L L)) (N 140 L (N 508 L L))) (N 138 (N 0 L (N 506 L L)) (N 494 L (N 510 L
  L)))) (N 137 (N 0 (N 0 L (N 505 L L)) (N 493 L (N 509 L L))) (N 139 (N 0 L (N 507 L L)) (N 495 L
  (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 396 L (N 508 L
  L))) (N 394 (N 0 L (N 506 L L)) (N 494 L (N 510 L L)))) (N 393 (N 0 (N 0 L (N 505 L L)) (N 493 L
  (N 509 L L))) (N 395 (N 0 L (N 507 L L)) (N 495 L (N 511 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0
  (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 76 L (N 508 L L))) (N 74 (N 0 L (N 506 L L)) (N 494 L (N
  510 L L)))) (N 73 (N 0 (N 0 L (N 505 L L)) (N 493 L (N 509 L L))) (N 75 (N 0 L (N 507 L L)) (N 495
  L (N 511 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 332
  L (N 508 L L))) (N 330 (N 0 L (N 506 L L)) (N 494 L (N 510 L L)))) (N 329 (N 0 (N 0 L (N 505 L L))
  (N 493 L (N 509 L L))) (N 331 (N 0 L (N 507 L L)) (N 495 L (N 511 L L)))))) L L)) (N (16, (N 0 (N
  0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 204 L (N 508 L L))) (N 202 (N 0 L (N 506 L L)) (N
  494 L (N 510 L L)))) (N 201 (N 0 (N 0 L (N 505 L L)) (N 493 L (N 509 L L))) (N 203 (N 0 L (N 507 L
  L)) (N 495 L (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N
  460 L (N 508 L L))) (N 458 (N 0 L (N 506 L L)) (N 494 L (N 510 L L)))) (N 457 (N 0 (N 0 L (N 505 L
  L)) (N 493 L (N 509 L L))) (N 459 (N 0 L (N 507 L L)) (N 495 L (N 511 L L)))))) L L)))) (N (0, L)
  (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 300 L (N 508
  L L))) (N 298 (N 0 L (N 506 L L)) (N 494 L (N 510 L L)))) (N 297 (N 0 (N 0 L (N 505 L L)) (N 493 L
  (N 509 L L))) (N 299 (N 0 L (N 507 L L)) (N 495 L (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N
  0 (N 0 L (N 512 L L)) (N 496 L L)) (N 172 L (N 508 L L))) (N 170 (N 0 L (N 506 L L)) (N 494 L (N
  510 L L)))) (N 169 (N 0 (N 0 L (N 505 L L)) (N 493 L (N 509 L L))) (N 171 (N 0 L (N 507 L L)) (N
  495 L (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 428 L (N
  508 L L))) (N 426 (N 0 L (N 506 L L)) (N 494 L (N 510 L L)))) (N 425 (N 0 (N 0 L (N 505 L L)) (N
  493 L (N 509 L L))) (N 427 (N 0 L (N 507 L L)) (N 495 L (N 511 L L)))))) L L))) (N (16, (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 108 L (N 508 L L))) (N 106 (N 0 L (N 506 L L)) (N
  494 L (N 510 L L)))) (N 105 (N 0 (N 0 L (N 505 L L)) (N 493 L (N 509 L L))) (N 107 (N 0 L (N 507 L
  L)) (N 495 L (N 511 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L
  L)) (N 364 L (N 508 L L))) (N 362 (N 0 L (N 506 L L)) (N 494 L (N 510 L L)))) (N 361 (N 0 (N 0 L
  (N 505 L L)) (N 493 L (N 509 L L))) (N 363 (N 0 L (N 507 L L)) (N 495 L (N 511 L L)))))) L L)) (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 236 L (N 508 L L))) (N 234 (N 0 L (N
  506 L L)) (N 494 L (N 510 L L)))) (N 233 (N 0 (N 0 L (N 505 L L)) (N 493 L (N 509 L L))) (N 235 (N
  0 L (N 507 L L)) (N 495 L (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N
  496 L L)) (N 492 L (N 508 L L))) (N 490 (N 0 L (N 506 L L)) (N 494 L (N 510 L L)))) (N 489 (N 0 (N
  0 L (N 505 L L)) (N 493 L (N 509 L L))) (N 491 (N 0 L (N 507 L L)) (N 495 L (N 511 L L)))))) L
  L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L))
  (N 480 L L)) (N 284 L (N 508 L L))) (N 282 (N 0 L (N 506 L L)) (N 478 L (N 510 L L)))) (N 281 (N 0
  (N 0 L (N 505 L L)) (N 477 L (N 509 L L))) (N 283 (N 0 L (N 507 L L)) (N 479 L (N 511 L L)))))) L
  L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 156 L (N 508 L L))) (N 154 (N
  0 L (N 506 L L)) (N 478 L (N 510 L L)))) (N 153 (N 0 (N 0 L (N 505 L L)) (N 477 L (N 509 L L))) (N
  155 (N 0 L (N 507 L L)) (N 479 L (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 480 L L)) (N 412 L (N 508 L L))) (N 410 (N 0 L (N 506 L L)) (N 478 L (N 510 L L)))) (N 409
  (N 0 (N 0 L (N 505 L L)) (N 477 L (N 509 L L))) (N 411 (N 0 L (N 507 L L)) (N 479 L (N 511 L
  L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 92 L (N 508 L L)))
  (N 90 (N 0 L (N 506 L L)) (N 478 L (N 510 L L)))) (N 89 (N 0 (N 0 L (N 505 L L)) (N 477 L (N 509 L
  L))) (N 91 (N 0 L (N 507 L L)) (N 479 L (N 511 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0
  (N 0 L (N 512 L L)) (N 480 L L)) (N 348 L (N 508 L L))) (N 346 (N 0 L (N 506 L L)) (N 478 L (N 510
  L L)))) (N 345 (N 0 (N 0 L (N 505 L L)) (N 477 L (N 509 L L))) (N 347 (N 0 L (N 507 L L)) (N 479 L
  (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 220 L (N
  508 L L))) (N 218 (N 0 L (N 506 L L)) (N 478 L (N 510 L L)))) (N 217 (N 0 (N 0 L (N 505 L L)) (N
  477 L (N 509 L L))) (N 219 (N 0 L (N 507 L L)) (N 479 L (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0
  (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 476 L (N 508 L L))) (N 474 (N 0 L (N 506 L L)) (N 478 L
  (N 510 L L)))) (N 473 (N 0 (N 0 L (N 505 L L)) (N 477 L (N 509 L L))) (N 475 (N 0 L (N 507 L L))
  (N 479 L (N 511 L L)))))) L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0
  L (N 512 L L)) (N 448 L L)) (N 316 L (N 508 L L))) (N 314 (N 0 L (N 506 L L)) (N 446 L (N 510 L
  L)))) (N 313 (N 0 (N 0 L (N 505 L L)) (N 445 L (N 509 L L))) (N 315 (N 0 L (N 507 L L)) (N 447 L
  (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 188 L (N
  508 L L))) (N 186 (N 0 L (N 506 L L)) (N 446 L (N 510 L L)))) (N 185 (N 0 (N 0 L (N 505 L L)) (N
  445 L (N 509 L L))) (N 187 (N 0 L (N 507 L L)) (N 447 L (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0
  (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 444 L (N 508 L L))) (N 442 (N 0 L (N 506 L L)) (N 446 L
  (N 510 L L)))) (N 441 (N 0 (N 0 L (N 505 L L)) (N 445 L (N 509 L L))) (N 443 (N 0 L (N 507 L L))
  (N 447 L (N 511 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N
  124 L (N 508 L L))) (N 122 (N 0 L (N 506 L L)) (N 382 L (N 510 L L)))) (N 121 (N 0 (N 0 L (N 505 L
  L)) (N 381 L (N 509 L L))) (N 123 (N 0 L (N 507 L L)) (N 383 L (N 511 L L)))))) (N (0, L) L (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 380 L (N 508 L L))) (N 378 (N 0 L (N
  506 L L)) (N 382 L (N 510 L L)))) (N 377 (N 0 (N 0 L (N 505 L L)) (N 381 L (N 509 L L))) (N 379 (N
  0 L (N 507 L L)) (N 383 L (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L))
  (N 256 L L)) (N 252 L (N 508 L L))) (N 250 (N 0 L (N 506 L L)) (N 254 L (N 510 L L)))) (N 249 (N 0
  (N 0 L (N 505 L L)) (N 253 L (N 509 L L))) (N 251 (N 0 L (N 507 L L)) (N 255 L (N 511 L L)))))) L
  (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 506 L (N 510 L L))) (N 505 (N 0 L (N 509
  L L)) (N 507 L (N 511 L L))))) L L))))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0,
  L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 264 L (N 504 L L))) (N 262 (N
  0 L (N 502 L L)) (N 494 L (N 510 L L)))) (N 261 (N 0 (N 0 L (N 501 L L)) (N 493 L (N 509 L L))) (N
  263 (N 0 L (N 503 L L)) (N 495 L (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512
  L L)) (N 496 L L)) (N 136 L (N 504 L L))) (N 134 (N 0 L (N 502 L L)) (N 494 L (N 510 L L)))) (N
  133 (N 0 (N 0 L (N 501 L L)) (N 493 L (N 509 L L))) (N 135 (N 0 L (N 503 L L)) (N 495 L (N 511 L
  L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 392 L (N 504 L L))) (N
  390 (N 0 L (N 502 L L)) (N 494 L (N 510 L L)))) (N 389 (N 0 (N 0 L (N 501 L L)) (N 493 L (N 509 L
  L))) (N 391 (N 0 L (N 503 L L)) (N 495 L (N 511 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0
  L (N 512 L L)) (N 496 L L)) (N 72 L (N 504 L L))) (N 70 (N 0 L (N 502 L L)) (N 494 L (N 510 L
  L)))) (N 69 (N 0 (N 0 L (N 501 L L)) (N 493 L (N 509 L L))) (N 71 (N 0 L (N 503 L L)) (N 495 L (N
  511 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 328 L (N
  504 L L))) (N 326 (N 0 L (N 502 L L)) (N 494 L (N 510 L L)))) (N 325 (N 0 (N 0 L (N 501 L L)) (N
  493 L (N 509 L L))) (N 327 (N 0 L (N 503 L L)) (N 495 L (N 511 L L)))))) L L)) (N (16, (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 200 L (N 504 L L))) (N 198 (N 0 L (N 502 L L)) (N
  494 L (N 510 L L)))) (N 197 (N 0 (N 0 L (N 501 L L)) (N 493 L (N 509 L L))) (N 199 (N 0 L (N 503 L
  L)) (N 495 L (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N
  456 L (N 504 L L))) (N 454 (N 0 L (N 502 L L)) (N 494 L (N 510 L L)))) (N 453 (N 0 (N 0 L (N 501 L
  L)) (N 493 L (N 509 L L))) (N 455 (N 0 L (N 503 L L)) (N 495 L (N 511 L L)))))) L L)))) (N (0, L)
  (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 296 L (N 504
  L L))) (N 294 (N 0 L (N 502 L L)) (N 494 L (N 510 L L)))) (N 293 (N 0 (N 0 L (N 501 L L)) (N 493 L
  (N 509 L L))) (N 295 (N 0 L (N 503 L L)) (N 495 L (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N
  0 (N 0 L (N 512 L L)) (N 496 L L)) (N 168 L (N 504 L L))) (N 166 (N 0 L (N 502 L L)) (N 494 L (N
  510 L L)))) (N 165 (N 0 (N 0 L (N 501 L L)) (N 493 L (N 509 L L))) (N 167 (N 0 L (N 503 L L)) (N
  495 L (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 424 L (N
  504 L L))) (N 422 (N 0 L (N 502 L L)) (N 494 L (N 510 L L)))) (N 421 (N 0 (N 0 L (N 501 L L)) (N
  493 L (N 509 L L))) (N 423 (N 0 L (N 503 L L)) (N 495 L (N 511 L L)))))) L L))) (N (16, (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 104 L (N 504 L L))) (N 102 (N 0 L (N 502 L L)) (N
  494 L (N 510 L L)))) (N 101 (N 0 (N 0 L (N 501 L L)) (N 493 L (N 509 L L))) (N 103 (N 0 L (N 503 L
  L)) (N 495 L (N 511 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L
  L)) (N 360 L (N 504 L L))) (N 358 (N 0 L (N 502 L L)) (N 494 L (N 510 L L)))) (N 357 (N 0 (N 0 L
  (N 501 L L)) (N 493 L (N 509 L L))) (N 359 (N 0 L (N 503 L L)) (N 495 L (N 511 L L)))))) L L)) (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 232 L (N 504 L L))) (N 230 (N 0 L (N
  502 L L)) (N 494 L (N 510 L L)))) (N 229 (N 0 (N 0 L (N 501 L L)) (N 493 L (N 509 L L))) (N 231 (N
  0 L (N 503 L L)) (N 495 L (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N
  496 L L)) (N 488 L (N 504 L L))) (N 486 (N 0 L (N 502 L L)) (N 494 L (N 510 L L)))) (N 485 (N 0 (N
  0 L (N 501 L L)) (N 493 L (N 509 L L))) (N 487 (N 0 L (N 503 L L)) (N 495 L (N 511 L L)))))) L
  L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L))
  (N 480 L L)) (N 280 L (N 504 L L))) (N 278 (N 0 L (N 502 L L)) (N 478 L (N 510 L L)))) (N 277 (N 0
  (N 0 L (N 501 L L)) (N 477 L (N 509 L L))) (N 279 (N 0 L (N 503 L L)) (N 479 L (N 511 L L)))))) L
  L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 152 L (N 504 L L))) (N 150 (N
  0 L (N 502 L L)) (N 478 L (N 510 L L)))) (N 149 (N 0 (N 0 L (N 501 L L)) (N 477 L (N 509 L L))) (N
  151 (N 0 L (N 503 L L)) (N 479 L (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 480 L L)) (N 408 L (N 504 L L))) (N 406 (N 0 L (N 502 L L)) (N 478 L (N 510 L L)))) (N 405
  (N 0 (N 0 L (N 501 L L)) (N 477 L (N 509 L L))) (N 407 (N 0 L (N 503 L L)) (N 479 L (N 511 L
  L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 88 L (N 504 L L)))
  (N 86 (N 0 L (N 502 L L)) (N 478 L (N 510 L L)))) (N 85 (N 0 (N 0 L (N 501 L L)) (N 477 L (N 509 L
  L))) (N 87 (N 0 L (N 503 L L)) (N 479 L (N 511 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0
  (N 0 L (N 512 L L)) (N 480 L L)) (N 344 L (N 504 L L))) (N 342 (N 0 L (N 502 L L)) (N 478 L (N 510
  L L)))) (N 341 (N 0 (N 0 L (N 501 L L)) (N 477 L (N 509 L L))) (N 343 (N 0 L (N 503 L L)) (N 479 L
  (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 216 L (N
  504 L L))) (N 214 (N 0 L (N 502 L L)) (N 478 L (N 510 L L)))) (N 213 (N 0 (N 0 L (N 501 L L)) (N
  477 L (N 509 L L))) (N 215 (N 0 L (N 503 L L)) (N 479 L (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0
  (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 472 L (N 504 L L))) (N 470 (N 0 L (N 502 L L)) (N 478 L
  (N 510 L L)))) (N 469 (N 0 (N 0 L (N 501 L L)) (N 477 L (N 509 L L))) (N 471 (N 0 L (N 503 L L))
  (N 479 L (N 511 L L)))))) L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0
  L (N 512 L L)) (N 448 L L)) (N 312 L (N 504 L L))) (N 310 (N 0 L (N 502 L L)) (N 446 L (N 510 L
  L)))) (N 309 (N 0 (N 0 L (N 501 L L)) (N 445 L (N 509 L L))) (N 311 (N 0 L (N 503 L L)) (N 447 L
  (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 184 L (N
  504 L L))) (N 182 (N 0 L (N 502 L L)) (N 446 L (N 510 L L)))) (N 181 (N 0 (N 0 L (N 501 L L)) (N
  445 L (N 509 L L))) (N 183 (N 0 L (N 503 L L)) (N 447 L (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0
  (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 440 L (N 504 L L))) (N 438 (N 0 L (N 502 L L)) (N 446 L
  (N 510 L L)))) (N 437 (N 0 (N 0 L (N 501 L L)) (N 445 L (N 509 L L))) (N 439 (N 0 L (N 503 L L))
  (N 447 L (N 511 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N
  120 L (N 504 L L))) (N 118 (N 0 L (N 502 L L)) (N 382 L (N 510 L L)))) (N 117 (N 0 (N 0 L (N 501 L
  L)) (N 381 L (N 509 L L))) (N 119 (N 0 L (N 503 L L)) (N 383 L (N 511 L L)))))) (N (0, L) L (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 376 L (N 504 L L))) (N 374 (N 0 L (N
  502 L L)) (N 382 L (N 510 L L)))) (N 373 (N 0 (N 0 L (N 501 L L)) (N 381 L (N 509 L L))) (N 375 (N
  0 L (N 503 L L)) (N 383 L (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L))
  (N 256 L L)) (N 248 L (N 504 L L))) (N 246 (N 0 L (N 502 L L)) (N 254 L (N 510 L L)))) (N 245 (N 0
  (N 0 L (N 501 L L)) (N 253 L (N 509 L L))) (N 247 (N 0 L (N 503 L L)) (N 255 L (N 511 L L)))))) L
  (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 502 L (N 510 L L))) (N 501 (N 0 L (N 509
  L L)) (N 503 L (N 511 L L))))) L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 464 L (N 496 L L))) (N 270 (N 0 L (N
  494 L L)) (N 478 L (N 510 L L)))) (N 269 (N 0 (N 0 L (N 493 L L)) (N 477 L (N 509 L L))) (N 271 (N
  0 L (N 495 L L)) (N 479 L (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L))
  (N 480 L L)) (N 464 L (N 496 L L))) (N 142 (N 0 L (N 494 L L)) (N 478 L (N 510 L L)))) (N 141 (N 0
  (N 0 L (N 493 L L)) (N 477 L (N 509 L L))) (N 143 (N 0 L (N 495 L L)) (N 479 L (N 511 L L)))))) L
  (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 464 L (N 496 L L))) (N 398 (N 0 L
  (N 494 L L)) (N 478 L (N 510 L L)))) (N 397 (N 0 (N 0 L (N 493 L L)) (N 477 L (N 509 L L))) (N 399
  (N 0 L (N 495 L L)) (N 479 L (N 511 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 480 L L)) (N 464 L (N 496 L L))) (N 78 (N 0 L (N 494 L L)) (N 478 L (N 510 L L)))) (N 77 (N
  0 (N 0 L (N 493 L L)) (N 477 L (N 509 L L))) (N 79 (N 0 L (N 495 L L)) (N 479 L (N 511 L L))))))
  (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 464 L (N 496 L L))) (N
  334 (N 0 L (N 494 L L)) (N 478 L (N 510 L L)))) (N 333 (N 0 (N 0 L (N 493 L L)) (N 477 L (N 509 L
  L))) (N 335 (N 0 L (N 495 L L)) (N 479 L (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 480 L L)) (N 464 L (N 496 L L))) (N 206 (N 0 L (N 494 L L)) (N 478 L (N 510 L
  L)))) (N 205 (N 0 (N 0 L (N 493 L L)) (N 477 L (N 509 L L))) (N 207 (N 0 L (N 495 L L)) (N 479 L
  (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 464 L (N 496 L
  L))) (N 462 (N 0 L (N 494 L L)) (N 478 L (N 510 L L)))) (N 461 (N 0 (N 0 L (N 493 L L)) (N 477 L
  (N 509 L L))) (N 463 (N 0 L (N 495 L L)) (N 479 L (N 511 L L)))))) L L)))) (N (0, L) (N (0, L) (N
  (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 304 L (N 496 L L))) (N
  302 (N 0 L (N 494 L L)) (N 446 L (N 510 L L)))) (N 301 (N 0 (N 0 L (N 493 L L)) (N 445 L (N 509 L
  L))) (N 303 (N 0 L (N 495 L L)) (N 447 L (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 448 L L)) (N 176 L (N 496 L L))) (N 174 (N 0 L (N 494 L L)) (N 446 L (N 510 L
  L)))) (N 173 (N 0 (N 0 L (N 493 L L)) (N 445 L (N 509 L L))) (N 175 (N 0 L (N 495 L L)) (N 447 L
  (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 432 L (N 496 L
  L))) (N 430 (N 0 L (N 494 L L)) (N 446 L (N 510 L L)))) (N 429 (N 0 (N 0 L (N 493 L L)) (N 445 L
  (N 509 L L))) (N 431 (N 0 L (N 495 L L)) (N 447 L (N 511 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0
  (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 112 L (N 496 L L))) (N 110 (N 0 L (N 494 L L)) (N 382 L
  (N 510 L L)))) (N 109 (N 0 (N 0 L (N 493 L L)) (N 381 L (N 509 L L))) (N 111 (N 0 L (N 495 L L))
  (N 383 L (N 511 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L))
  (N 368 L (N 496 L L))) (N 366 (N 0 L (N 494 L L)) (N 382 L (N 510 L L)))) (N 365 (N 0 (N 0 L (N
  493 L L)) (N 381 L (N 509 L L))) (N 367 (N 0 L (N 495 L L)) (N 383 L (N 511 L L)))))) L L)) (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 240 L (N 496 L L))) (N 238 (N 0 L (N
  494 L L)) (N 254 L (N 510 L L)))) (N 237 (N 0 (N 0 L (N 493 L L)) (N 253 L (N 509 L L))) (N 239 (N
  0 L (N 495 L L)) (N 255 L (N 511 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L
  L)) (N 494 L (N 510 L L))) (N 493 (N 0 L (N 509 L L)) (N 495 L (N 511 L L))))) L L))))) (N (0, L)
  (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N
  288 L (N 480 L L))) (N 286 (N 0 L (N 478 L L)) (N 446 L (N 510 L L)))) (N 285 (N 0 (N 0 L (N 477 L
  L)) (N 445 L (N 509 L L))) (N 287 (N 0 L (N 479 L L)) (N 447 L (N 511 L L)))))) L L)) (N (16, (N 0
  (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 160 L (N 480 L L))) (N 158 (N 0 L (N 478 L L))
  (N 446 L (N 510 L L)))) (N 157 (N 0 (N 0 L (N 477 L L)) (N 445 L (N 509 L L))) (N 159 (N 0 L (N
  479 L L)) (N 447 L (N 511 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L))
  (N 416 L (N 480 L L))) (N 414 (N 0 L (N 478 L L)) (N 446 L (N 510 L L)))) (N 413 (N 0 (N 0 L (N
  477 L L)) (N 445 L (N 509 L L))) (N 415 (N 0 L (N 479 L L)) (N 447 L (N 511 L L)))))) L L))) (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 96 L (N 480 L L))) (N 94 (N 0 L (N
  478 L L)) (N 382 L (N 510 L L)))) (N 93 (N 0 (N 0 L (N 477 L L)) (N 381 L (N 509 L L))) (N 95 (N 0
  L (N 479 L L)) (N 383 L (N 511 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 384 L L)) (N 352 L (N 480 L L))) (N 350 (N 0 L (N 478 L L)) (N 382 L (N 510 L L)))) (N 349
  (N 0 (N 0 L (N 477 L L)) (N 381 L (N 509 L L))) (N 351 (N 0 L (N 479 L L)) (N 383 L (N 511 L
  L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 224 L (N 480 L L)))
  (N 222 (N 0 L (N 478 L L)) (N 254 L (N 510 L L)))) (N 221 (N 0 (N 0 L (N 477 L L)) (N 253 L (N 509
  L L))) (N 223 (N 0 L (N 479 L L)) (N 255 L (N 511 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512
  L L)) (N 480 L L)) (N 478 L (N 510 L L))) (N 477 (N 0 L (N 509 L L)) (N 479 L (N 511 L L))))) L
  L)))) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L))
  (N 320 L (N 448 L L))) (N 318 (N 0 L (N 446 L L)) (N 382 L (N 510 L L)))) (N 317 (N 0 (N 0 L (N
  445 L L)) (N 381 L (N 509 L L))) (N 319 (N 0 L (N 447 L L)) (N 383 L (N 511 L L)))))) L L)) (N
  (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 192 L (N 448 L L))) (N 190 (N 0 L (N
  446 L L)) (N 254 L (N 510 L L)))) (N 189 (N 0 (N 0 L (N 445 L L)) (N 253 L (N 509 L L))) (N 191 (N
  0 L (N 447 L L)) (N 255 L (N 511 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L
  L)) (N 446 L (N 510 L L))) (N 445 (N 0 L (N 509 L L)) (N 447 L (N 511 L L))))) L L))) (N (16, (N 0
  (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 128 L (N 384 L L))) (N 126 (N 0 L (N 382 L L))
  (N 254 L (N 510 L L)))) (N 125 (N 0 (N 0 L (N 381 L L)) (N 253 L (N 509 L L))) (N 127 (N 0 L (N
  383 L L)) (N 255 L (N 511 L L)))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L
  L)) (N 382 L (N 510 L L))) (N 381 (N 0 L (N 509 L L)) (N 383 L (N 511 L L))))) L L)) (N (8, (N 0
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 254 L (N 510 L L))) (N 253 (N 0 L (N 509 L L)) (N
  255 L (N 511 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 510 L L)) (N 509 L (N 511 L L))))
  L L)))))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0
  (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 304 L (N 496 L L))) (N 268 (N 0 L (N 460 L L))
  (N 316 L (N 508 L L)))) (N 259 (N 0 (N 0 L (N 451 L L)) (N 307 L (N 499 L L))) (N 271 (N 0 L (N
  463 L L)) (N 319 L (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L
  L)) (N 176 L (N 496 L L))) (N 140 (N 0 L (N 460 L L)) (N 188 L (N 508 L L)))) (N 131 (N 0 (N 0 L
  (N 451 L L)) (N 179 L (N 499 L L))) (N 143 (N 0 L (N 463 L L)) (N 191 L (N 511 L L)))))) L (N (16,
  (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 432 L (N 496 L L))) (N 396 (N 0 L (N 460 L
  L)) (N 444 L (N 508 L L)))) (N 387 (N 0 (N 0 L (N 451 L L)) (N 435 L (N 499 L L))) (N 399 (N 0 L
  (N 463 L L)) (N 447 L (N 511 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N
  384 L L)) (N 112 L (N 496 L L))) (N 76 (N 0 L (N 460 L L)) (N 124 L (N 508 L L)))) (N 67 (N 0 (N 0
  L (N 451 L L)) (N 115 L (N 499 L L))) (N 79 (N 0 L (N 463 L L)) (N 127 L (N 511 L L)))))) (N (0,
  L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 368 L (N 496 L L))) (N 332 (N
  0 L (N 460 L L)) (N 380 L (N 508 L L)))) (N 323 (N 0 (N 0 L (N 451 L L)) (N 371 L (N 499 L L))) (N
  335 (N 0 L (N 463 L L)) (N 383 L (N 511 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512
  L L)) (N 256 L L)) (N 240 L (N 496 L L))) (N 204 (N 0 L (N 460 L L)) (N 252 L (N 508 L L)))) (N
  195 (N 0 (N 0 L (N 451 L L)) (N 243 L (N 499 L L))) (N 207 (N 0 L (N 463 L L)) (N 255 L (N 511 L
  L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 460 L (N 508 L L))) (N 451 (N
  0 L (N 499 L L)) (N 463 L (N 511 L L))))) L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0
  (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 300 L (N 508 L L))) (N 291 (N 0 L (N 499 L L)) (N 303 L
  (N 511 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 172 L (N 508 L
  L))) (N 163 (N 0 L (N 499 L L)) (N 175 L (N 511 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 496 L L)) (N 428 L (N 508 L L))) (N 419 (N 0 L (N 499 L L)) (N 431 L (N 511 L L))))) L L)))
  (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 108 L (N 508 L L))) (N 99 (N 0 L (N 499
  L L)) (N 111 L (N 511 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L))
  (N 364 L (N 508 L L))) (N 355 (N 0 L (N 499 L L)) (N 367 L (N 511 L L))))) L L)) (N (8, (N 0 (N 0
  (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 236 L (N 508 L L))) (N 227 (N 0 L (N 499 L L)) (N 239 L
  (N 511 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 492 L (N 508 L L))) (N
  483 (N 0 L (N 499 L L)) (N 495 L (N 511 L L))))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L)
  L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 284 L (N 508 L L))) (N 275 (N 0 L (N
  499 L L)) (N 287 L (N 511 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N
  156 L (N 508 L L))) (N 147 (N 0 L (N 499 L L)) (N 159 L (N 511 L L))))) L (N (8, (N 0 (N 0 (N 0 (N
  0 L (N 512 L L)) (N 480 L L)) (N 412 L (N 508 L L))) (N 403 (N 0 L (N 499 L L)) (N 415 L (N 511 L
  L))))) L L))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 92 L (N 508 L L))) (N 83
  (N 0 L (N 499 L L)) (N 95 L (N 511 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L))
  (N 480 L L)) (N 348 L (N 508 L L))) (N 339 (N 0 L (N 499 L L)) (N 351 L (N 511 L L))))) L L)) (N
  (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 220 L (N 508 L L))) (N 211 (N 0 L (N 499 L
  L)) (N 223 L (N 511 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 476 L (N
  508 L L))) (N 467 (N 0 L (N 499 L L)) (N 479 L (N 511 L L))))) L L)))) (N (0, L) (N (0, L) (N (0,
  L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 316 L (N 508 L L))) (N 307 (N 0 L
  (N 499 L L)) (N 319 L (N 511 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L))
  (N 188 L (N 508 L L))) (N 179 (N 0 L (N 499 L L)) (N 191 L (N 511 L L))))) L (N (8, (N 0 (N 0 (N 0
  (N 0 L (N 512 L L)) (N 448 L L)) (N 444 L (N 508 L L))) (N 435 (N 0 L (N 499 L L)) (N 447 L (N 511
  L L))))) L L))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 124 L (N 508 L L))) (N
  115 (N 0 L (N 499 L L)) (N 127 L (N 511 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 384 L L)) (N 380 L (N 508 L L))) (N 371 (N 0 L (N 499 L L)) (N 383 L (N 511 L L))))) L L))
  (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 252 L (N 508 L L))) (N 243 (N 0 L (N 499
  L L)) (N 255 L (N 511 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 499 L (N 511
  L L)))) L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N
  512 L L)) (N 508 L L)) (N 267 L (N 511 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L
  L)) (N 139 L (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 395 L (N 511 L
  L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 75 L (N 511 L L)))) (N (0, L) L
  (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 331 L (N 511 L L)))) L L)) (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 508 L L)) (N 203 L (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  508 L L)) (N 459 L (N 511 L L)))) L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 508 L L)) (N 299 L (N 511 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  508 L L)) (N 171 L (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 427 L (N
  511 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 107 L (N 511 L L)))) (N
  (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 363 L (N 511 L L)))) L L)) (N (4, (N
  0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 235 L (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 508 L L)) (N 491 L (N 511 L L)))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4,
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 283 L (N 511 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 508 L L)) (N 155 L (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L
  L)) (N 411 L (N 511 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 91 L (N
  511 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 347 L (N 511 L L))))
  L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 219 L (N 511 L L)))) L (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 508 L L)) (N 475 L (N 511 L L)))) L L)))) (N (0, L) (N (0, L) (N (0, L) L
  (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 315 L (N 511 L L)))) L L)) (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 508 L L)) (N 187 L (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  508 L L)) (N 443 L (N 511 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 123
  L (N 511 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 379 L (N 511 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 251 L (N 511 L L)))) L (N (4, (N
  0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 507 L (N 511 L L)))) L L))))))) (N (0, L) (N (0, L) (N
  (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 263 L
  (N 511 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 135 L (N 511 L L)))) L
  (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 391 L (N 511 L L)))) L L))) (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 504 L L)) (N 71 L (N 511 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512
  L L)) (N 504 L L)) (N 327 L (N 511 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L))
  (N 199 L (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 455 L (N 511 L
  L)))) L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N
  295 L (N 511 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 167 L (N 511 L
  L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 423 L (N 511 L L)))) L L))) (N (4, (N
  0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 103 L (N 511 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0
  L (N 512 L L)) (N 504 L L)) (N 359 L (N 511 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  504 L L)) (N 231 L (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 487 L (N
  511 L L)))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 504 L L)) (N 279 L (N 511 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L))
  (N 151 L (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 407 L (N 511 L
  L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 87 L (N 511 L L)))) (N (0, L) L
  (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 343 L (N 511 L L)))) L L)) (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 504 L L)) (N 215 L (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  504 L L)) (N 471 L (N 511 L L)))) L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 504 L L)) (N 311 L (N 511 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  504 L L)) (N 183 L (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 439 L (N
  511 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 119 L (N 511 L L)))) (N
  (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 375 L (N 511 L L)))) L L)) (N (4, (N
  0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 247 L (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 504 L L)) (N 503 L (N 511 L L)))) L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0,
  L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 271 L (N 511 L L)))) L L)) (N (4, (N 0
  (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 143 L (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 496 L L)) (N 399 L (N 511 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L))
  (N 79 L (N 511 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 335 L (N
  511 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 207 L (N 511 L L)))) L (N
  (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 463 L (N 511 L L)))) L L)))) (N (0, L) (N (0, L)
  (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 303 L (N 511 L L)))) L L)) (N (4,
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 175 L (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N
  512 L L)) (N 496 L L)) (N 431 L (N 511 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496
  L L)) (N 111 L (N 511 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 367
  L (N 511 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 239 L (N 511 L L)))) L
  (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 495 L (N 511 L L)))) L L))))) (N (0, L) (N
  (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 287 L (N 511 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 159 L (N 511 L L)))) L (N (4, (N
  0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 415 L (N 511 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N
  512 L L)) (N 480 L L)) (N 95 L (N 511 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  480 L L)) (N 351 L (N 511 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 223 L
  (N 511 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 479 L (N 511 L L)))) L L))))
  (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 319 L (N 511
  L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 191 L (N 511 L L)))) L (N (4,
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 447 L (N 511 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 384 L L)) (N 127 L (N 511 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L))
  (N 384 L L)) (N 383 L (N 511 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N
  255 L (N 511 L L)))) L (N (2, (N 0 (N 0 L (N 512 L L)) (N 511 L L))) L L))))))))) (N (0, L) (N (0,
  L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N
  512 L L)) (N 496 L L)) (N 268 L (N 508 L L))) (N 258 (N 0 L (N 498 L L)) (N 270 L (N 510 L L)))))
  L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 140 L (N 508 L L))) (N 130 (N 0 L
  (N 498 L L)) (N 142 L (N 510 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N
  396 L (N 508 L L))) (N 386 (N 0 L (N 498 L L)) (N 398 L (N 510 L L))))) L L))) (N (8, (N 0 (N 0 (N
  0 (N 0 L (N 512 L L)) (N 496 L L)) (N 76 L (N 508 L L))) (N 66 (N 0 L (N 498 L L)) (N 78 L (N 510
  L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 332 L (N 508 L L)))
  (N 322 (N 0 L (N 498 L L)) (N 334 L (N 510 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 496 L L)) (N 204 L (N 508 L L))) (N 194 (N 0 L (N 498 L L)) (N 206 L (N 510 L L))))) L (N
  (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 460 L (N 508 L L))) (N 450 (N 0 L (N 498 L
  L)) (N 462 L (N 510 L L))))) L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 496 L L)) (N 300 L (N 508 L L))) (N 290 (N 0 L (N 498 L L)) (N 302 L (N 510 L
  L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 172 L (N 508 L L))) (N 162
  (N 0 L (N 498 L L)) (N 174 L (N 510 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L
  L)) (N 428 L (N 508 L L))) (N 418 (N 0 L (N 498 L L)) (N 430 L (N 510 L L))))) L L))) (N (8, (N 0
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 108 L (N 508 L L))) (N 98 (N 0 L (N 498 L L)) (N 110
  L (N 510 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 364 L (N
  508 L L))) (N 354 (N 0 L (N 498 L L)) (N 366 L (N 510 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 496 L L)) (N 236 L (N 508 L L))) (N 226 (N 0 L (N 498 L L)) (N 238 L (N 510 L
  L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 492 L (N 508 L L))) (N 482 (N 0
  L (N 498 L L)) (N 494 L (N 510 L L))))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (8,
  (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 284 L (N 508 L L))) (N 274 (N 0 L (N 498 L L))
  (N 286 L (N 510 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 156 L (N
  508 L L))) (N 146 (N 0 L (N 498 L L)) (N 158 L (N 510 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N
  512 L L)) (N 480 L L)) (N 412 L (N 508 L L))) (N 402 (N 0 L (N 498 L L)) (N 414 L (N 510 L L)))))
  L L))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 92 L (N 508 L L))) (N 82 (N 0 L
  (N 498 L L)) (N 94 L (N 510 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480
  L L)) (N 348 L (N 508 L L))) (N 338 (N 0 L (N 498 L L)) (N 350 L (N 510 L L))))) L L)) (N (8, (N 0
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 220 L (N 508 L L))) (N 210 (N 0 L (N 498 L L)) (N
  222 L (N 510 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 476 L (N 508 L
  L))) (N 466 (N 0 L (N 498 L L)) (N 478 L (N 510 L L))))) L L)))) (N (0, L) (N (0, L) (N (0, L) L
  (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 316 L (N 508 L L))) (N 306 (N 0 L (N 498
  L L)) (N 318 L (N 510 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 188
  L (N 508 L L))) (N 178 (N 0 L (N 498 L L)) (N 190 L (N 510 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 448 L L)) (N 444 L (N 508 L L))) (N 434 (N 0 L (N 498 L L)) (N 446 L (N 510 L
  L))))) L L))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 124 L (N 508 L L))) (N 114
  (N 0 L (N 498 L L)) (N 126 L (N 510 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L))
  (N 384 L L)) (N 380 L (N 508 L L))) (N 370 (N 0 L (N 498 L L)) (N 382 L (N 510 L L))))) L L)) (N
  (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 252 L (N 508 L L))) (N 242 (N 0 L (N 498 L
  L)) (N 254 L (N 510 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 498 L (N 510 L
  L)))) L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512
  L L)) (N 508 L L)) (N 266 L (N 510 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L))
  (N 138 L (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 394 L (N 510 L
  L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 74 L (N 510 L L)))) (N (0, L) L
  (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 330 L (N 510 L L)))) L L)) (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 508 L L)) (N 202 L (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  508 L L)) (N 458 L (N 510 L L)))) L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 508 L L)) (N 298 L (N 510 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  508 L L)) (N 170 L (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 426 L (N
  510 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 106 L (N 510 L L)))) (N
  (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 362 L (N 510 L L)))) L L)) (N (4, (N
  0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 234 L (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 508 L L)) (N 490 L (N 510 L L)))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4,
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 282 L (N 510 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 508 L L)) (N 154 L (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L
  L)) (N 410 L (N 510 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 90 L (N
  510 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 346 L (N 510 L L))))
  L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 218 L (N 510 L L)))) L (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 508 L L)) (N 474 L (N 510 L L)))) L L)))) (N (0, L) (N (0, L) (N (0, L) L
  (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 314 L (N 510 L L)))) L L)) (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 508 L L)) (N 186 L (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  508 L L)) (N 442 L (N 510 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 122
  L (N 510 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 378 L (N 510 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 250 L (N 510 L L)))) L (N (4, (N
  0 (N 0 (N 0 L (N 512 L L)) (N 508 L L)) (N 506 L (N 510 L L)))) L L))))))) (N (0, L) (N (0, L) (N
  (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 262 L
  (N 510 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 134 L (N 510 L L)))) L
  (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 390 L (N 510 L L)))) L L))) (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 504 L L)) (N 70 L (N 510 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512
  L L)) (N 504 L L)) (N 326 L (N 510 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L))
  (N 198 L (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 454 L (N 510 L
  L)))) L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N
  294 L (N 510 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 166 L (N 510 L
  L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 422 L (N 510 L L)))) L L))) (N (4, (N
  0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 102 L (N 510 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0
  L (N 512 L L)) (N 504 L L)) (N 358 L (N 510 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  504 L L)) (N 230 L (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 486 L (N
  510 L L)))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 504 L L)) (N 278 L (N 510 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L))
  (N 150 L (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 406 L (N 510 L
  L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 86 L (N 510 L L)))) (N (0, L) L
  (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 342 L (N 510 L L)))) L L)) (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 504 L L)) (N 214 L (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  504 L L)) (N 470 L (N 510 L L)))) L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 504 L L)) (N 310 L (N 510 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  504 L L)) (N 182 L (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 438 L (N
  510 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 118 L (N 510 L L)))) (N
  (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 374 L (N 510 L L)))) L L)) (N (4, (N
  0 (N 0 (N 0 L (N 512 L L)) (N 504 L L)) (N 246 L (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 504 L L)) (N 502 L (N 510 L L)))) L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0,
  L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 270 L (N 510 L L)))) L L)) (N (4, (N 0
  (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 142 L (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 496 L L)) (N 398 L (N 510 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L))
  (N 78 L (N 510 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 334 L (N
  510 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 206 L (N 510 L L)))) L (N
  (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 462 L (N 510 L L)))) L L)))) (N (0, L) (N (0, L)
  (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 302 L (N 510 L L)))) L L)) (N (4,
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 174 L (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N
  512 L L)) (N 496 L L)) (N 430 L (N 510 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496
  L L)) (N 110 L (N 510 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 366
  L (N 510 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 238 L (N 510 L L)))) L
  (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 494 L (N 510 L L)))) L L))))) (N (0, L) (N
  (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 286 L (N 510 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 158 L (N 510 L L)))) L (N (4, (N
  0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 414 L (N 510 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N
  512 L L)) (N 480 L L)) (N 94 L (N 510 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  480 L L)) (N 350 L (N 510 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 222 L
  (N 510 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 478 L (N 510 L L)))) L L))))
  (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 318 L (N 510
  L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 190 L (N 510 L L)))) L (N (4,
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 446 L (N 510 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 384 L L)) (N 126 L (N 510 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L))
  (N 384 L L)) (N 382 L (N 510 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N
  254 L (N 510 L L)))) L (N (2, (N 0 (N 0 L (N 512 L L)) (N 510 L L))) L L)))))))) (N (0, L) (N (0,
  L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 480 L L)) (N 464 L (N 496 L L))) (N 264 (N 0 L (N 488 L L)) (N 472 L (N 504 L L)))) (N 260
  (N 0 (N 0 L (N 484 L L)) (N 468 L (N 500 L L))) (N 268 (N 0 L (N 492 L L)) (N 476 L (N 508 L
  L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 464 L (N 496 L L)))
  (N 136 (N 0 L (N 488 L L)) (N 472 L (N 504 L L)))) (N 132 (N 0 (N 0 L (N 484 L L)) (N 468 L (N 500
  L L))) (N 140 (N 0 L (N 492 L L)) (N 476 L (N 508 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 480 L L)) (N 464 L (N 496 L L))) (N 392 (N 0 L (N 488 L L)) (N 472 L (N 504 L
  L)))) (N 388 (N 0 (N 0 L (N 484 L L)) (N 468 L (N 500 L L))) (N 396 (N 0 L (N 492 L L)) (N 476 L
  (N 508 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 464 L (N
  496 L L))) (N 72 (N 0 L (N 488 L L)) (N 472 L (N 504 L L)))) (N 68 (N 0 (N 0 L (N 484 L L)) (N 468
  L (N 500 L L))) (N 76 (N 0 L (N 492 L L)) (N 476 L (N 508 L L)))))) (N (0, L) L (N (16, (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 464 L (N 496 L L))) (N 328 (N 0 L (N 488 L L)) (N
  472 L (N 504 L L)))) (N 324 (N 0 (N 0 L (N 484 L L)) (N 468 L (N 500 L L))) (N 332 (N 0 L (N 492 L
  L)) (N 476 L (N 508 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L))
  (N 464 L (N 496 L L))) (N 200 (N 0 L (N 488 L L)) (N 472 L (N 504 L L)))) (N 196 (N 0 (N 0 L (N
  484 L L)) (N 468 L (N 500 L L))) (N 204 (N 0 L (N 492 L L)) (N 476 L (N 508 L L)))))) L (N (16, (N
  0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 464 L (N 496 L L))) (N 456 (N 0 L (N 488 L
  L)) (N 472 L (N 504 L L)))) (N 452 (N 0 (N 0 L (N 484 L L)) (N 468 L (N 500 L L))) (N 460 (N 0 L
  (N 492 L L)) (N 476 L (N 508 L L)))))) L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 304 L (N 496 L L))) (N 296 (N 0 L (N 488 L L)) (N
  440 L (N 504 L L)))) (N 292 (N 0 (N 0 L (N 484 L L)) (N 436 L (N 500 L L))) (N 300 (N 0 L (N 492 L
  L)) (N 444 L (N 508 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L))
  (N 176 L (N 496 L L))) (N 168 (N 0 L (N 488 L L)) (N 440 L (N 504 L L)))) (N 164 (N 0 (N 0 L (N
  484 L L)) (N 436 L (N 500 L L))) (N 172 (N 0 L (N 492 L L)) (N 444 L (N 508 L L)))))) L (N (16, (N
  0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 432 L (N 496 L L))) (N 424 (N 0 L (N 488 L
  L)) (N 440 L (N 504 L L)))) (N 420 (N 0 (N 0 L (N 484 L L)) (N 436 L (N 500 L L))) (N 428 (N 0 L
  (N 492 L L)) (N 444 L (N 508 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N
  384 L L)) (N 112 L (N 496 L L))) (N 104 (N 0 L (N 488 L L)) (N 376 L (N 504 L L)))) (N 100 (N 0 (N
  0 L (N 484 L L)) (N 372 L (N 500 L L))) (N 108 (N 0 L (N 492 L L)) (N 380 L (N 508 L L)))))) (N
  (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 368 L (N 496 L L))) (N
  360 (N 0 L (N 488 L L)) (N 376 L (N 504 L L)))) (N 356 (N 0 (N 0 L (N 484 L L)) (N 372 L (N 500 L
  L))) (N 364 (N 0 L (N 492 L L)) (N 380 L (N 508 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 256 L L)) (N 240 L (N 496 L L))) (N 232 (N 0 L (N 488 L L)) (N 248 L (N 504 L
  L)))) (N 228 (N 0 (N 0 L (N 484 L L)) (N 244 L (N 500 L L))) (N 236 (N 0 L (N 492 L L)) (N 252 L
  (N 508 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 488 L (N 504 L L)))
  (N 484 (N 0 L (N 500 L L)) (N 492 L (N 508 L L))))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0,
  L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 288 L (N 480 L L))) (N 280 (N
  0 L (N 472 L L)) (N 440 L (N 504 L L)))) (N 276 (N 0 (N 0 L (N 468 L L)) (N 436 L (N 500 L L))) (N
  284 (N 0 L (N 476 L L)) (N 444 L (N 508 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512
  L L)) (N 448 L L)) (N 160 L (N 480 L L))) (N 152 (N 0 L (N 472 L L)) (N 440 L (N 504 L L)))) (N
  148 (N 0 (N 0 L (N 468 L L)) (N 436 L (N 500 L L))) (N 156 (N 0 L (N 476 L L)) (N 444 L (N 508 L
  L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 416 L (N 480 L L))) (N
  408 (N 0 L (N 472 L L)) (N 440 L (N 504 L L)))) (N 404 (N 0 (N 0 L (N 468 L L)) (N 436 L (N 500 L
  L))) (N 412 (N 0 L (N 476 L L)) (N 444 L (N 508 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0
  L (N 512 L L)) (N 384 L L)) (N 96 L (N 480 L L))) (N 88 (N 0 L (N 472 L L)) (N 376 L (N 504 L
  L)))) (N 84 (N 0 (N 0 L (N 468 L L)) (N 372 L (N 500 L L))) (N 92 (N 0 L (N 476 L L)) (N 380 L (N
  508 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 352 L (N
  480 L L))) (N 344 (N 0 L (N 472 L L)) (N 376 L (N 504 L L)))) (N 340 (N 0 (N 0 L (N 468 L L)) (N
  372 L (N 500 L L))) (N 348 (N 0 L (N 476 L L)) (N 380 L (N 508 L L)))))) L L)) (N (16, (N 0 (N 0
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 224 L (N 480 L L))) (N 216 (N 0 L (N 472 L L)) (N
  248 L (N 504 L L)))) (N 212 (N 0 (N 0 L (N 468 L L)) (N 244 L (N 500 L L))) (N 220 (N 0 L (N 476 L
  L)) (N 252 L (N 508 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 472 L (N
  504 L L))) (N 468 (N 0 L (N 500 L L)) (N 476 L (N 508 L L))))) L L)))) (N (0, L) (N (0, L) (N (0,
  L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 320 L (N 448 L L))) (N 312 (N
  0 L (N 440 L L)) (N 376 L (N 504 L L)))) (N 308 (N 0 (N 0 L (N 436 L L)) (N 372 L (N 500 L L))) (N
  316 (N 0 L (N 444 L L)) (N 380 L (N 508 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512
  L L)) (N 256 L L)) (N 192 L (N 448 L L))) (N 184 (N 0 L (N 440 L L)) (N 248 L (N 504 L L)))) (N
  180 (N 0 (N 0 L (N 436 L L)) (N 244 L (N 500 L L))) (N 188 (N 0 L (N 444 L L)) (N 252 L (N 508 L
  L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 440 L (N 504 L L))) (N 436 (N
  0 L (N 500 L L)) (N 444 L (N 508 L L))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L))
  (N 256 L L)) (N 128 L (N 384 L L))) (N 120 (N 0 L (N 376 L L)) (N 248 L (N 504 L L)))) (N 116 (N 0
  (N 0 L (N 372 L L)) (N 244 L (N 500 L L))) (N 124 (N 0 L (N 380 L L)) (N 252 L (N 508 L L)))))) (N
  (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 376 L (N 504 L L))) (N 372 (N 0
  L (N 500 L L)) (N 380 L (N 508 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L
  L)) (N 248 L (N 504 L L))) (N 244 (N 0 L (N 500 L L)) (N 252 L (N 508 L L))))) L (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 504 L L)) (N 500 L (N 508 L L)))) L L)))))) (N (0, L) (N (0, L) (N (0, L)
  (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 268 L (N 508 L L)))) L
  L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 140 L (N 508 L L)))) L (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 496 L L)) (N 396 L (N 508 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 496 L L)) (N 76 L (N 508 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L
  L)) (N 332 L (N 508 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 204 L (N
  508 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 460 L (N 508 L L)))) L L)))) (N
  (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 300 L (N 508 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 172 L (N 508 L L)))) L (N (4, (N
  0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 428 L (N 508 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N
  512 L L)) (N 496 L L)) (N 108 L (N 508 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  496 L L)) (N 364 L (N 508 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 236 L
  (N 508 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 492 L (N 508 L L)))) L
  L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L))
  (N 284 L (N 508 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 156 L (N 508 L
  L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 412 L (N 508 L L)))) L L))) (N (4, (N
  0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 92 L (N 508 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 480 L L)) (N 348 L (N 508 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  480 L L)) (N 220 L (N 508 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 476 L (N
  508 L L)))) L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L
  L)) (N 316 L (N 508 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 188 L (N
  508 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 444 L (N 508 L L)))) L L))) (N
  (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 124 L (N 508 L L)))) (N (0, L) L (N (4, (N 0 (N
  0 (N 0 L (N 512 L L)) (N 384 L L)) (N 380 L (N 508 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 256 L L)) (N 252 L (N 508 L L)))) L (N (2, (N 0 (N 0 L (N 512 L L)) (N 508 L L))) L
  L))))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N
  512 L L)) (N 496 L L)) (N 264 L (N 504 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L
  L)) (N 136 L (N 504 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 392 L (N 504 L
  L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 72 L (N 504 L L)))) (N (0, L) L
  (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 328 L (N 504 L L)))) L L)) (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 496 L L)) (N 200 L (N 504 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  496 L L)) (N 456 L (N 504 L L)))) L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 496 L L)) (N 296 L (N 504 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  496 L L)) (N 168 L (N 504 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 424 L (N
  504 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 104 L (N 504 L L)))) (N
  (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 360 L (N 504 L L)))) L L)) (N (4, (N
  0 (N 0 (N 0 L (N 512 L L)) (N 496 L L)) (N 232 L (N 504 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 496 L L)) (N 488 L (N 504 L L)))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4,
  (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 280 L (N 504 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L
  (N 512 L L)) (N 480 L L)) (N 152 L (N 504 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L
  L)) (N 408 L (N 504 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 88 L (N
  504 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 344 L (N 504 L L))))
  L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 480 L L)) (N 216 L (N 504 L L)))) L (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 480 L L)) (N 472 L (N 504 L L)))) L L)))) (N (0, L) (N (0, L) (N (0, L) L
  (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 312 L (N 504 L L)))) L L)) (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 448 L L)) (N 184 L (N 504 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  448 L L)) (N 440 L (N 504 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 120
  L (N 504 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 376 L (N 504 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 248 L (N 504 L L)))) L (N (2, (N
  0 (N 0 L (N 512 L L)) (N 504 L L))) L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L
  (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 320 L (N 448 L L))) (N 288 (N 0 L
  (N 416 L L)) (N 352 L (N 480 L L)))) (N 272 (N 0 (N 0 L (N 400 L L)) (N 336 L (N 464 L L))) (N 304
  (N 0 L (N 432 L L)) (N 368 L (N 496 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 256 L L)) (N 192 L (N 448 L L))) (N 160 (N 0 L (N 416 L L)) (N 224 L (N 480 L L)))) (N 144
  (N 0 (N 0 L (N 400 L L)) (N 208 L (N 464 L L))) (N 176 (N 0 L (N 432 L L)) (N 240 L (N 496 L
  L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 416 L (N 480 L L))) (N 400 (N
  0 L (N 464 L L)) (N 432 L (N 496 L L))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 512 L L))
  (N 256 L L)) (N 128 L (N 384 L L))) (N 96 (N 0 L (N 352 L L)) (N 224 L (N 480 L L)))) (N 80 (N 0
  (N 0 L (N 336 L L)) (N 208 L (N 464 L L))) (N 112 (N 0 L (N 368 L L)) (N 240 L (N 496 L L)))))) (N
  (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 352 L (N 480 L L))) (N 336 (N 0
  L (N 464 L L)) (N 368 L (N 496 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L
  L)) (N 224 L (N 480 L L))) (N 208 (N 0 L (N 464 L L)) (N 240 L (N 496 L L))))) L (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 480 L L)) (N 464 L (N 496 L L)))) L L)))) (N (0, L) (N (0, L) (N (0, L) L
  (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 304 L (N 496 L L)))) L L)) (N (4, (N 0 (N 0
  (N 0 L (N 512 L L)) (N 448 L L)) (N 176 L (N 496 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N
  448 L L)) (N 432 L (N 496 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 112
  L (N 496 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 368 L (N 496 L
  L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 240 L (N 496 L L)))) L (N (2, (N
  0 (N 0 L (N 512 L L)) (N 496 L L))) L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0
  (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N 288 L (N 480 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512
  L L)) (N 448 L L)) (N 160 L (N 480 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 448 L L)) (N
  416 L (N 480 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 96 L (N 480 L
  L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 384 L L)) (N 352 L (N 480 L L)))) L L))
  (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L)) (N 224 L (N 480 L L)))) L (N (2, (N 0 (N 0 L (N
  512 L L)) (N 480 L L))) L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 512 L
  L)) (N 384 L L)) (N 320 L (N 448 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 512 L L)) (N 256 L L))
  (N 192 L (N 448 L L)))) L (N (2, (N 0 (N 0 L (N 512 L L)) (N 448 L L))) L L))) (N (4, (N 0 (N 0 (N
  0 L (N 512 L L)) (N 256 L L)) (N 128 L (N 384 L L)))) (N (0, L) L (N (2, (N 0 (N 0 L (N 512 L L))
  (N 384 L L))) L L)) (N (2, (N 0 (N 0 L (N 512 L L)) (N 256 L L))) L (N (1, (N 0 L (N 512 L L))) L
  L))))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1000000 in
private theorem a9Hi_ok : checkTable 512 64 a9HiTbl = true := by decide

private theorem a9_val {a b : ℕ} (ha1 : 64 ≤ a) (ha2 : a ≤ 512) (hb1 : 1 ≤ b) (hb2 : b ≤ 512) :
    value 512 a b = tblLookup 512 a9HiTbl a b :=
  checkTable_spec (by omega) (by omega) a9Hi_ok a b ha1 ha2 hb1 hb2

end LaverTablesA8A9

/-! ## Section 2. Exact Stage-8 Action & Critical-Point Identities -/

section Stage8Identities

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

/-- Exact action equality for `A_8` products whenever either side lies strictly below `γ 8`. -/
private theorem act_app_eq_of_a8_lt_gamma_eight (z : Self ho) {a b c : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 256)
    (heq : tblLookup 256 a8Tbl a b = c) (x : Set.Iio o)
    (hlt : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x < gamma (Alg) z 8 ∨
           (Alg).act (num (Alg) z c) x < gamma (Alg) z 8) :
    (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x = (Alg).act (num (Alg) z c) x := by
  have hv : value 256 a b = c := (a8_val ha1 ha2 hb1 hb2).trans heq
  rcases hlt with h1 | h2
  · have hhigh : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x <
        (Alg).crit (num (Alg) z 256) := h1
    have hag := RealizeAbstractTables.table_mul (Alg) z 256 hhigh a b (by omega) ha2 (by omega) hb2
    rw [hv] at hag
    exact hag.act x (.inl le_rfl)
  · have hhigh : (Alg).act (num (Alg) z c) x < (Alg).crit (num (Alg) z 256) := h2
    have hag := RealizeAbstractTables.table_mul (Alg) z 256 hhigh a b (by omega) ha2 (by omega) hb2
    rw [hv] at hag
    exact hag.act x (.inr le_rfl)

/-- If `a *_8 b = 256`, then `a(crit b) ≥ γ 8`. -/
private theorem act_crit_ge_gamma_eight_of_a8_top (z : Self ho) {a b : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 256)
    (heq : tblLookup 256 a8Tbl a b = 256) :
    gamma (Alg) z 8 ≤ (Alg).act (num (Alg) z a) ((Alg).crit (num (Alg) z b)) := by
  by_contra! hlt
  have hhigh : (Alg).crit ((Alg).app (num (Alg) z a) (num (Alg) z b)) <
      (Alg).crit (num (Alg) z 256) := by
    rwa [(Alg).crit_app]
  have hv : value 256 a b = 256 := (a8_val ha1 ha2 hb1 hb2).trans heq
  have hag := RealizeAbstractTables.table_mul (Alg) z 256 hhigh a b (by omega) ha2 (by omega) hb2
  rw [hv] at hag
  exact hhigh.ne (hag.crit (.inl le_rfl))

private theorem k1_eq_gamma_one (z : Self ho) :
    (Alg).act z ((Alg).crit z) = gamma (Alg) z 1 := by
  change (Alg).act z ((Alg).crit z) = (Alg).crit ((Alg).app z z)
  rw [(Alg).crit_app]

private theorem crit_num_four (z : Self ho) : (Alg).crit (num (Alg) z 4) = gamma (Alg) z 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by rfl]; rfl

private theorem crit_num_eight (z : Self ho) : (Alg).crit (num (Alg) z 8) = gamma (Alg) z 3 := by
  rw [show (8 : ℕ) = 2 ^ 3 by rfl]; rfl

private theorem crit_num_sixteen (z : Self ho) : (Alg).crit (num (Alg) z 16) = gamma (Alg) z 4 := by
  rw [show (16 : ℕ) = 2 ^ 4 by rfl]; rfl

private theorem crit_num_32 (z : Self ho) : (Alg).crit (num (Alg) z 32) = gamma (Alg) z 5 := by
  rw [show (32 : ℕ) = 2 ^ 5 by rfl]; rfl

private theorem crit_num_64 (z : Self ho) : (Alg).crit (num (Alg) z 64) = gamma (Alg) z 6 := by
  rw [show (64 : ℕ) = 2 ^ 6 by rfl]; rfl

private theorem crit_num_128 (z : Self ho) : (Alg).crit (num (Alg) z 128) = gamma (Alg) z 7 := by
  rw [show (128 : ℕ) = 2 ^ 7 by rfl]; rfl

private theorem crit_num_256 (z : Self ho) : (Alg).crit (num (Alg) z 256) = gamma (Alg) z 8 := by
  rw [show (256 : ℕ) = 2 ^ 8 by rfl]; rfl

private theorem crit_num_eq_of_a8 (z : Self ho) {a b c k : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 256)
    (heq : tblLookup 256 a8Tbl a b = c)
    (hca : gamma (Alg) z k < (Alg).crit (num (Alg) z a))
    (hcb : (Alg).crit (num (Alg) z b) = gamma (Alg) z k)
    (hk8 : k < 8) :
    (Alg).crit (num (Alg) z c) = gamma (Alg) z k := by
  have hv : value 256 a b = c := (a8_val ha1 ha2 hb1 hb2).trans heq
  have hhigh : gamma (Alg) z k < (Alg).crit (num (Alg) z 256) := by
    change gamma (Alg) z k < gamma (Alg) z 8
    exact RealizeAbstractTables.strict (Alg) z hk8
  have hag := RealizeAbstractTables.table_mul (Alg) z 256 hhigh a b (by omega) ha2 (by omega) hb2
  rw [hv] at hag
  have hcrit : (Alg).crit ((Alg).app (num (Alg) z a) (num (Alg) z b)) = gamma (Alg) z k := by
    rw [(Alg).crit_app, hcb]
    exact (Alg).crit_fix (num (Alg) z a) (gamma (Alg) z k) hca
  rw [← hcrit]
  exact (hag.crit (.inl hcrit.le)).symm

private theorem crit_num_twelve (z : Self ho) : (Alg).crit (num (Alg) z 12) = gamma (Alg) z 2 :=
  crit_num_eq_of_a8 z (a := 8) (b := 4) (c := 12) (k := 2)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    ((crit_num_eight z).symm ▸ RealizeAbstractTables.strict (Alg) z (show 2 < 3 by decide))
    (crit_num_four z) (by omega)

private theorem crit_num_48 (z : Self ho) : (Alg).crit (num (Alg) z 48) = gamma (Alg) z 4 :=
  crit_num_eq_of_a8 z (a := 32) (b := 16) (c := 48) (k := 4)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    ((crit_num_32 z).symm ▸ RealizeAbstractTables.strict (Alg) z (show 4 < 5 by decide))
    (crit_num_sixteen z) (by omega)

private theorem crit_num_112 (z : Self ho) : (Alg).crit (num (Alg) z 112) = gamma (Alg) z 4 :=
  crit_num_eq_of_a8 z (a := 64) (b := 48) (c := 112) (k := 4)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    ((crit_num_64 z).symm ▸ RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide))
    (crit_num_48 z) (by omega)

private theorem crit_num_192 (z : Self ho) : (Alg).crit (num (Alg) z 192) = gamma (Alg) z 6 :=
  crit_num_eq_of_a8 z (a := 128) (b := 64) (c := 192) (k := 6)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    ((crit_num_128 z).symm ▸ RealizeAbstractTables.strict (Alg) z (show 6 < 7 by decide))
    (crit_num_64 z) (by omega)

private theorem crit_num_208 (z : Self ho) : (Alg).crit (num (Alg) z 208) = gamma (Alg) z 4 :=
  crit_num_eq_of_a8 z (a := 192) (b := 16) (c := 208) (k := 4)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    ((crit_num_192 z).symm ▸ RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide))
    (crit_num_sixteen z) (by omega)

private theorem crit_num_240 (z : Self ho) : (Alg).crit (num (Alg) z 240) = gamma (Alg) z 4 :=
  crit_num_eq_of_a8 z (a := 128) (b := 112) (c := 240) (k := 4)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    ((crit_num_128 z).symm ▸ RealizeAbstractTables.strict (Alg) z (show 4 < 7 by decide))
    (crit_num_112 z) (by omega)

private theorem act_crit_eq_of_a8 (z : Self ho) {a b c k m : ℕ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ 256) (hb1 : 1 ≤ b) (hb2 : b ≤ 256)
    (heq : tblLookup 256 a8Tbl a b = c)
    (hcb : (Alg).crit (num (Alg) z b) = gamma (Alg) z k)
    (hcc : (Alg).crit (num (Alg) z c) = gamma (Alg) z m)
    (hm8 : m < 8) :
    (Alg).act (num (Alg) z a) (gamma (Alg) z k) = gamma (Alg) z m := by
  have hv : value 256 a b = c := (a8_val ha1 ha2 hb1 hb2).trans heq
  have hhigh : gamma (Alg) z m < (Alg).crit (num (Alg) z 256) := by
    change gamma (Alg) z m < gamma (Alg) z 8
    exact RealizeAbstractTables.strict (Alg) z hm8
  have hag := RealizeAbstractTables.table_mul (Alg) z 256 hhigh a b (by omega) ha2 (by omega) hb2
  rw [hv] at hag
  rw [← hcb, ← hcc, ← (Alg).crit_app]
  exact hag.crit (.inr hcc.le)

private theorem act_num_four_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 4) (gamma (Alg) z 2) = gamma (Alg) z 3 :=
  act_crit_eq_of_a8 z (a := 4) (b := 4) (c := 8) (k := 2) (m := 3)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    (crit_num_four z) (crit_num_eight z) (by omega)

private theorem act_num_four_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 4) (gamma (Alg) z 3) = gamma (Alg) z 4 :=
  act_crit_eq_of_a8 z (a := 4) (b := 8) (c := 240) (k := 3) (m := 4)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    (crit_num_eight z) (crit_num_240 z) (by omega)

private theorem act_num_three_k1 (z : Self ho) :
    (Alg).act (num (Alg) z 3) ((Alg).act z ((Alg).crit z)) = gamma (Alg) z 3 := by
  rw [k1_eq_gamma_one z]
  have hc2 : (Alg).crit (num (Alg) z 2) = gamma (Alg) z 1 := by
    rw [show (2 : ℕ) = 2 ^ 1 by rfl]; rfl
  exact act_crit_eq_of_a8 z (a := 3) (b := 2) (c := 8) (k := 1) (m := 3)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    hc2 (crit_num_eight z) (by omega)

private theorem act_num_fifteen_gamma_one (z : Self ho) :
    (Alg).act (num (Alg) z 15) (gamma (Alg) z 1) = gamma (Alg) z 5 := by
  have hc2 : (Alg).crit (num (Alg) z 2) = gamma (Alg) z 1 := by
    rw [show (2 : ℕ) = 2 ^ 1 by rfl]; rfl
  exact act_crit_eq_of_a8 z (a := 15) (b := 2) (c := 32) (k := 1) (m := 5)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    hc2 (crit_num_32 z) (by omega)

private theorem act_num_fifteen_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 15) (gamma (Alg) z 3) = gamma (Alg) z 7 :=
  act_crit_eq_of_a8 z (a := 15) (b := 8) (c := 128) (k := 3) (m := 7)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    (crit_num_eight z) (crit_num_128 z) (by omega)

private theorem act_num_sixteen_gamma_four (z : Self ho) :
    (Alg).act (num (Alg) z 16) (gamma (Alg) z 4) = gamma (Alg) z 5 :=
  act_crit_eq_of_a8 z (a := 16) (b := 16) (c := 32) (k := 4) (m := 5)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    (crit_num_sixteen z) (crit_num_32 z) (by omega)

private theorem act_num_sixteen_gamma_five (z : Self ho) :
    (Alg).act (num (Alg) z 16) (gamma (Alg) z 5) = gamma (Alg) z 6 :=
  act_crit_eq_of_a8 z (a := 16) (b := 32) (c := 192) (k := 5) (m := 6)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    (crit_num_32 z) (crit_num_192 z) (by omega)

private theorem act_num_48_gamma_four (z : Self ho) :
    (Alg).act (num (Alg) z 48) (gamma (Alg) z 4) = gamma (Alg) z 6 :=
  act_crit_eq_of_a8 z (a := 48) (b := 16) (c := 64) (k := 4) (m := 6)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    (crit_num_sixteen z) (crit_num_64 z) (by omega)

private theorem act_num_48_gamma_five (z : Self ho) :
    (Alg).act (num (Alg) z 48) (gamma (Alg) z 5) = gamma (Alg) z 7 :=
  act_crit_eq_of_a8 z (a := 48) (b := 32) (c := 128) (k := 5) (m := 7)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    (crit_num_32 z) (crit_num_128 z) (by omega)

private theorem act_num_64_gamma_six (z : Self ho) :
    (Alg).act (num (Alg) z 64) (gamma (Alg) z 6) = gamma (Alg) z 7 :=
  act_crit_eq_of_a8 z (a := 64) (b := 64) (c := 128) (k := 6) (m := 7)
    (by omega) (by omega) (by omega) (by omega) (by decide)
    (crit_num_64 z) (crit_num_128 z) (by omega)

set_option maxRecDepth 200000 in
/-- Exact `A_9` identity `64 *_9 128 = 256` yields `64(γ 7) = γ 8` unconditionally. -/
theorem act_num_64_gamma_seven (z : Self ho) :
    (Alg).act (num (Alg) z 64) (gamma (Alg) z 7) = gamma (Alg) z 8 := by
  have hv : value 512 64 128 = 256 := by
    rw [a9_val (by omega) (by omega) (by omega) (by omega)]
    decide
  have hhigh : gamma (Alg) z 8 < (Alg).crit (num (Alg) z 512) := by
    change gamma (Alg) z 8 < gamma (Alg) z 9
    exact RealizeAbstractTables.strict (Alg) z (show 8 < 9 by decide)
  have hag := RealizeAbstractTables.table_mul (Alg) z 512 hhigh 64 128
    (by omega) (by omega) (by omega) (by omega)
  rw [hv] at hag
  rw [← crit_num_128 z, ← crit_num_256 z, ← (Alg).crit_app]
  exact hag.crit (.inr le_rfl)

private theorem act_num_base_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 12) (gamma (Alg) z 2) = gamma (Alg) z 4 ∧
    (Alg).act (num (Alg) z 3) (gamma (Alg) z 2) = gamma (Alg) z 4 ∧
    (Alg).act (num (Alg) z 2) (gamma (Alg) z 2) = gamma (Alg) z 4 ∧
    (Alg).act (num (Alg) z 1) (gamma (Alg) z 2) = gamma (Alg) z 4 :=
  ⟨act_crit_eq_of_a8 z (a := 12) (b := 4) (c := 208) (k := 2) (m := 4)
      (by omega) (by omega) (by omega) (by omega) (by decide)
      (crit_num_four z) (crit_num_208 z) (by omega),
   act_crit_eq_of_a8 z (a := 3) (b := 4) (c := 208) (k := 2) (m := 4)
      (by omega) (by omega) (by omega) (by omega) (by decide)
      (crit_num_four z) (crit_num_208 z) (by omega),
   act_crit_eq_of_a8 z (a := 2) (b := 4) (c := 48) (k := 2) (m := 4)
      (by omega) (by omega) (by omega) (by omega) (by decide)
      (crit_num_four z) (crit_num_48 z) (by omega),
   act_crit_eq_of_a8 z (a := 1) (b := 4) (c := 240) (k := 2) (m := 4)
      (by omega) (by omega) (by omega) (by omega) (by decide)
      (crit_num_four z) (crit_num_240 z) (by omega)⟩

private theorem act_mul16_of_lt_gamma_four (z : Self ho) :
    ∀ q, 1 ≤ q → q ≤ 16 → ∀ y : Set.Iio o, y < gamma (Alg) z 4 →
      (Alg).act (num (Alg) z (16 * q)) y = y := by
  intro q hq1 hq16 y hy
  have hy5 : y < gamma (Alg) z 5 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 4 < 5 by decide))
  have hy6 : y < gamma (Alg) z 6 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 4 < 6 by decide))
  have hy7 : y < gamma (Alg) z 7 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 4 < 7 by decide))
  have hy8 : y < gamma (Alg) z 8 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 4 < 8 by decide))
  have h16 : (Alg).act (num (Alg) z 16) y = y := (Alg).crit_fix (num (Alg) z 16) y hy
  have h32 : (Alg).act (num (Alg) z 32) y = y := (Alg).crit_fix (num (Alg) z 32) y hy5
  have h64 : (Alg).act (num (Alg) z 64) y = y := (Alg).crit_fix (num (Alg) z 64) y hy6
  have h128 : (Alg).act (num (Alg) z 128) y = y := (Alg).crit_fix (num (Alg) z 128) y hy7
  have h256 : (Alg).act (num (Alg) z 256) y = y := (Alg).crit_fix (num (Alg) z 256) y hy8
  have hstep : ∀ a b c, 1 ≤ a → a ≤ 256 → 1 ≤ b → b ≤ 256 →
      tblLookup 256 a8Tbl a b = c →
      (Alg).act (num (Alg) z a) y = y → (Alg).act (num (Alg) z b) y = y →
      (Alg).act (num (Alg) z c) y = y := by
    intro a b c ha1 ha2 hb1 hb2 heq ha hb
    have happ : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) y = y := by
      conv_lhs => rw [← ha]
      rw [(Alg).act_app, hb, ha]
    have hlt : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) y < gamma (Alg) z 8 := by
      rw [happ]; exact hy8
    rw [← act_app_eq_of_a8_lt_gamma_eight z ha1 ha2 hb1 hb2 heq y (.inl hlt), happ]
  have h48 := hstep 32 16 48 (by omega) (by omega) (by omega) (by omega) (by decide) h32 h16
  have h80 := hstep 64 16 80 (by omega) (by omega) (by omega) (by omega) (by decide) h64 h16
  have h96 := hstep 64 32 96 (by omega) (by omega) (by omega) (by omega) (by decide) h64 h32
  have h112 := hstep 64 48 112 (by omega) (by omega) (by omega) (by omega) (by decide) h64 h48
  have h144 := hstep 128 16 144 (by omega) (by omega) (by omega) (by omega) (by decide) h128 h16
  have h160 := hstep 128 32 160 (by omega) (by omega) (by omega) (by omega) (by decide) h128 h32
  have h176 := hstep 128 48 176 (by omega) (by omega) (by omega) (by omega) (by decide) h128 h48
  have h192 := hstep 128 64 192 (by omega) (by omega) (by omega) (by omega) (by decide) h128 h64
  have h208 := hstep 128 80 208 (by omega) (by omega) (by omega) (by omega) (by decide) h128 h80
  have h224 := hstep 128 96 224 (by omega) (by omega) (by omega) (by omega) (by decide) h128 h96
  have h240 := hstep 128 112 240 (by omega) (by omega) (by omega) (by omega) (by decide) h128 h112
  interval_cases q
  · exact h16
  · exact h32
  · exact h48
  · exact h64
  · exact h80
  · exact h96
  · exact h112
  · exact h128
  · exact h144
  · exact h160
  · exact h176
  · exact h192
  · exact h208
  · exact h224
  · exact h240
  · exact h256

set_option maxRecDepth 200000 in
private theorem a8_mul16_add_ok :
    allRange 1 16 (fun q =>
      allRange 1 16 (fun r => tblLookup 256 a8Tbl (16 * q) r == 16 * q + r)) = true := by
  decide

private theorem a8_mul16_add {q r : ℕ} (hq1 : 1 ≤ q) (hq15 : q ≤ 15) (hr1 : 1 ≤ r) (hr15 : r ≤ 15) :
    tblLookup 256 a8Tbl (16 * q) r = 16 * q + r := by
  have h1 := allRange_spec a8_mul16_add_ok hq1 (by omega : q < 16)
  have h2 := allRange_spec h1 hr1 (by omega : r < 16)
  simpa using h2

/-- Master reduction on `x < γ 4`: for `1 ≤ q ≤ 15` and `1 ≤ r ≤ 15`,
    `(16q + r)(x) = (16q)(r(x))` whenever either side is `< γ 8`. -/
private theorem act_mul16_add_eq (z : Self ho) {q r : ℕ}
    (hq1 : 1 ≤ q) (hq15 : q ≤ 15) (hr1 : 1 ≤ r) (hr15 : r ≤ 15)
    {x : Set.Iio o} (hx : x < gamma (Alg) z 4)
    (hlt : (Alg).act (num (Alg) z (16 * q)) ((Alg).act (num (Alg) z r) x) < gamma (Alg) z 8 ∨
           (Alg).act (num (Alg) z (16 * q + r)) x < gamma (Alg) z 8) :
    (Alg).act (num (Alg) z (16 * q + r)) x =
      (Alg).act (num (Alg) z (16 * q)) ((Alg).act (num (Alg) z r) x) := by
  have hfix : (Alg).act (num (Alg) z (16 * q)) x = x :=
    act_mul16_of_lt_gamma_four z q hq1 (by omega) x hx
  have happ : (Alg).act ((Alg).app (num (Alg) z (16 * q)) (num (Alg) z r)) x =
      (Alg).act (num (Alg) z (16 * q)) ((Alg).act (num (Alg) z r) x) := by
    conv_lhs => rw [← hfix]
    rw [(Alg).act_app]
  rw [← happ]
  exact (act_app_eq_of_a8_lt_gamma_eight z (a := 16 * q) (b := r) (c := 16 * q + r)
    (by omega) (by omega) (by omega) (by omega) (a8_mul16_add hq1 hq15 hr1 hr15) x
    (by rwa [happ])).symm

/-- Tier-1 (`q` even), Tier-2 (`q ∈ {1,5,9,13}`), Tier-3 (`q ∈ {3,11}`), and Tier-4 (`q = 7`)
    action collapse on `[γ 4, γ 5)`. -/
private theorem act_mul16_tiers_of_lt_gamma_five (z : Self ho) {y : Set.Iio o}
    (hy : y < gamma (Alg) z 5) :
    (∀ q, 1 ≤ q → q ≤ 14 → q % 2 = 0 → (Alg).act (num (Alg) z (16 * q)) y = y) ∧
    (∀ q, q ≤ 14 → q % 4 = 1 → (Alg).act (num (Alg) z (16 * q)) y = (Alg).act (num (Alg) z 16) y) ∧
    (∀ q, q ≤ 14 → q % 8 = 3 → (Alg).act (num (Alg) z (16 * q)) y = (Alg).act (num (Alg) z 48) y) ∧
    (Alg).act (num (Alg) z 112) y = (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 48) y) := by
  have hy6 : y < gamma (Alg) z 6 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 6 by decide))
  have hy7 : y < gamma (Alg) z 7 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 7 by decide))
  have hy8 : y < gamma (Alg) z 8 := hy.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 8 by decide))
  have h32 : (Alg).act (num (Alg) z 32) y = y := (Alg).crit_fix (num (Alg) z 32) y hy
  have h64 : (Alg).act (num (Alg) z 64) y = y := (Alg).crit_fix (num (Alg) z 64) y hy6
  have h128 : (Alg).act (num (Alg) z 128) y = y := (Alg).crit_fix (num (Alg) z 128) y hy7
  have hstep : ∀ a b c, 1 ≤ a → a ≤ 256 → 1 ≤ b → b ≤ 256 →
      tblLookup 256 a8Tbl a b = c →
      (Alg).act (num (Alg) z a) y = y → (Alg).act (num (Alg) z b) y = y →
      (Alg).act (num (Alg) z c) y = y := by
    intro a b c ha1 ha2 hb1 hb2 heq ha hb
    have happ : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) y = y := by
      conv_lhs => rw [← ha]
      rw [(Alg).act_app, hb, ha]
    have hlt : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) y < gamma (Alg) z 8 := by
      rw [happ]; exact hy8
    rw [← act_app_eq_of_a8_lt_gamma_eight z ha1 ha2 hb1 hb2 heq y (.inl hlt), happ]
  have h96 := hstep 64 32 96 (by omega) (by omega) (by omega) (by omega) (by decide) h64 h32
  have h160 := hstep 128 32 160 (by omega) (by omega) (by omega) (by omega) (by decide) h128 h32
  have h192 := hstep 128 64 192 (by omega) (by omega) (by omega) (by omega) (by decide) h128 h64
  have h224 := hstep 128 96 224 (by omega) (by omega) (by omega) (by omega) (by decide) h128 h96
  have h16lt6 : (Alg).act (num (Alg) z 16) y < gamma (Alg) z 6 := by
    rw [← act_num_sixteen_gamma_five z]
    exact (Alg).act_strictMono (num (Alg) z 16) hy
  have h16lt7 : (Alg).act (num (Alg) z 16) y < gamma (Alg) z 7 :=
    h16lt6.trans (RealizeAbstractTables.strict (Alg) z (show 6 < 7 by decide))
  have h16lt8 : (Alg).act (num (Alg) z 16) y < gamma (Alg) z 8 :=
    h16lt6.trans (RealizeAbstractTables.strict (Alg) z (show 6 < 8 by decide))
  have h48lt7 : (Alg).act (num (Alg) z 48) y < gamma (Alg) z 7 := by
    rw [← act_num_48_gamma_five z]
    exact (Alg).act_strictMono (num (Alg) z 48) hy
  have h48lt8 : (Alg).act (num (Alg) z 48) y < gamma (Alg) z 8 :=
    h48lt7.trans (RealizeAbstractTables.strict (Alg) z (show 7 < 8 by decide))
  have h80 : (Alg).act (num (Alg) z 80) y = (Alg).act (num (Alg) z 16) y := by
    have happ : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 16)) y =
        (Alg).act (num (Alg) z 16) y := by
      conv_lhs => rw [← h64]
      rw [(Alg).act_app, (Alg).crit_fix (num (Alg) z 64) _ h16lt6]
    rw [← act_app_eq_of_a8_lt_gamma_eight z (a := 64) (b := 16) (c := 80)
      (by omega) (by omega) (by omega) (by omega) (by decide) y (.inl (by rw [happ]; exact h16lt8)), happ]
  have h144 : (Alg).act (num (Alg) z 144) y = (Alg).act (num (Alg) z 16) y := by
    have happ : (Alg).act ((Alg).app (num (Alg) z 128) (num (Alg) z 16)) y =
        (Alg).act (num (Alg) z 16) y := by
      conv_lhs => rw [← h128]
      rw [(Alg).act_app, (Alg).crit_fix (num (Alg) z 128) _ h16lt7]
    rw [← act_app_eq_of_a8_lt_gamma_eight z (a := 128) (b := 16) (c := 144)
      (by omega) (by omega) (by omega) (by omega) (by decide) y (.inl (by rw [happ]; exact h16lt8)), happ]
  have h208 : (Alg).act (num (Alg) z 208) y = (Alg).act (num (Alg) z 16) y := by
    have happ : (Alg).act ((Alg).app (num (Alg) z 192) (num (Alg) z 16)) y =
        (Alg).act (num (Alg) z 16) y := by
      conv_lhs => rw [← h192]
      rw [(Alg).act_app, (Alg).crit_fix (num (Alg) z 192) _ ((crit_num_192 z).symm ▸ h16lt6)]
    rw [← act_app_eq_of_a8_lt_gamma_eight z (a := 192) (b := 16) (c := 208)
      (by omega) (by omega) (by omega) (by omega) (by decide) y (.inl (by rw [happ]; exact h16lt8)), happ]
  have h176 : (Alg).act (num (Alg) z 176) y = (Alg).act (num (Alg) z 48) y := by
    have happ : (Alg).act ((Alg).app (num (Alg) z 128) (num (Alg) z 48)) y =
        (Alg).act (num (Alg) z 48) y := by
      conv_lhs => rw [← h128]
      rw [(Alg).act_app, (Alg).crit_fix (num (Alg) z 128) _ h48lt7]
    rw [← act_app_eq_of_a8_lt_gamma_eight z (a := 128) (b := 48) (c := 176)
      (by omega) (by omega) (by omega) (by omega) (by decide) y (.inl (by rw [happ]; exact h48lt8)), happ]
  have h112 : (Alg).act (num (Alg) z 112) y = (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 48) y) := by
    have h64_48_lt8 : (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 48) y) < gamma (Alg) z 8 := by
      rw [← act_num_64_gamma_seven z]
      exact (Alg).act_strictMono (num (Alg) z 64) h48lt7
    have happ : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 48)) y =
        (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 48) y) := by
      conv_lhs => rw [← h64]
      rw [(Alg).act_app]
    rw [← act_app_eq_of_a8_lt_gamma_eight z (a := 64) (b := 48) (c := 112)
      (by omega) (by omega) (by omega) (by omega) (by decide) y (.inl (by rw [happ]; exact h64_48_lt8)), happ]
  refine ⟨?_, ?_, ?_, h112⟩
  · intro q hq1 hq14 hev
    interval_cases q <;> simp_all
  · intro q hq14 hm4
    interval_cases q <;> simp_all
  · intro q hq14 hm8
    interval_cases q <;> simp_all

end Stage8Identities

/-! ## Section 3. Stage-8 `R5a..R5e` Band Rigidity on `[γ 2, σ)` -/

section R5BandEight

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private def isR5Live8 (m : ℕ) : Bool :=
  (m % 8 == 0) || (m % 16 == 4) || (m == 15) || (m == 79) || (m == 143) ||
  (decide (m / 16 ≤ 14) && ((m % 16 == 12) || (m % 16 == 3) || (m % 16 == 2) || (m % 16 == 1)))

set_option maxRecDepth 200000 in
private theorem a8_dead4_of_not_live :
    allRange 1 257 (fun m => isR5Live8 m || (tblLookup 256 a8Tbl m 4 == 256)) = true := by
  decide

private theorem sig_eq_sigOfRank_eight (z : Self ho) (K : ℕ) (x : Set.Iio o) (v : ℕ → Set.Iio o)
    (rk : Letters 8 → Option ℕ)
    (hv_mono : ∀ i j, i < j → j < K → v i < v j)
    (hv_lt : ∀ i, i < K → v i < gamma (Alg) z 8)
    (hmatch : ∀ a : Letters 8, match rk a with
      | none => gamma (Alg) z 8 ≤ output z 8 a x
      | some r => r < K ∧ output z 8 a x = v r) :
    sig z 8 x = sigOfRank 8 rk := by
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
  · simp only [sig, sigOfRank]
    have ha := hmatch a
    cases hr : rk a with
    | none => rw [hr] at ha; simp [ha.not_gt]
    | some r => rw [hr] at ha; simp [ha.2, hv_lt r ha.1]
  · simp only [sig, sigOfRank]
    have ha := hmatch a; have hb := hmatch b
    cases hra : rk a with
    | none => rw [hra] at ha; simp [ha.not_gt]
    | some r1 =>
      rw [hra] at ha
      cases hrb : rk b with
      | none => rw [hrb] at hb; simp [hb.not_gt]
      | some r2 =>
        rw [hrb] at hb
        simp only [ha.2, hb.2, hv_lt r1 ha.1, hv_lt r2 hb.1, and_true]
        by_cases hlt : r1 < r2
        · simp [hlt, (hv_lt_iff r1 r2 ha.1 hb.1).mpr hlt]
        · simp [hlt, (hv_lt_iff r1 r2 ha.1 hb.1).not.mpr hlt]

/-- Rank profile constructor for stage-8 `[γ 2, sigma z)` (`R5a..R5e`):
    `r 0, r 1, r 2, r 3` are the relative ranks of `12(x), 3(x), 2(x), 1(x)` in `Fin k`;
    `eq15 = true` (only for `R5a`) merges `15(x) = 143(x)` with `48(b(x))` and `79(x)` with
    `112(b(x))`, while `eq15 = false` (`R5b..R5e`) places `15(x) = 143(x)` strictly above
    `48(b(x))` at `2 + 3 * k` and `79(x)` strictly above `112(b(x))` at `2 + 4 * k + 1`. -/
def liftR5_8_nat (k : ℕ) (r : Fin 4 → ℕ) (eq15 : Bool) (m : ℕ) : Option ℕ :=
  let q := m / 16
  let rem := m % 16
  if m % 8 = 0 then some 0
  else if rem = 4 then some 1
  else if m = 15 ∨ m = 143 then some (if eq15 then 2 + 2 * k else 2 + 3 * k)
  else if m = 79 then some (if eq15 then 2 + 3 * k else 2 + 4 * k + 1)
  else if q ≤ 14 ∧ (rem = 12 ∨ rem = 3 ∨ rem = 2 ∨ rem = 1) then
    let idx : Fin 4 :=
      if rem = 12 then 0
      else if rem = 3 then 1
      else if rem = 2 then 2
      else 3
    if q % 2 = 0 then some (2 + r idx)
    else if q % 4 = 1 then some (2 + k + r idx)
    else if q % 8 = 3 then some (2 + 2 * k + r idx)
    else some (if eq15 then 2 + 3 * k + r idx else 2 + 3 * k + 1 + r idx)
  else none

def liftR5_8 (k : ℕ) (r : Fin 4 → ℕ) (eq15 : Bool) : Letters 8 → Option ℕ := fun a =>
  liftR5_8_nat k r eq15 (a.val + 1)

/-- The 5 canonical stage-8 rank profiles on `[γ 2, sigma z)` (`R5a..R5e`):
    all 5 have 111 live letters and 145 dead letters, with 6, 16, 16, 20, 20 rank classes. -/
def rk8_R5a : Letters 8 → Option ℕ := liftR5_8 1 ![0, 0, 0, 0] true
def rk8_R5b : Letters 8 → Option ℕ := liftR5_8 3 ![0, 2, 1, 1] false
def rk8_R5c : Letters 8 → Option ℕ := liftR5_8 3 ![0, 2, 0, 1] false
def rk8_R5d : Letters 8 → Option ℕ := liftR5_8 4 ![0, 3, 1, 2] false
def rk8_R5e : Letters 8 → Option ℕ := liftR5_8 4 ![0, 1, 2, 3] false

/-- The canonical, mover- and rank-independent stage-8 `[γ 2, sigma z)` atlas (5 signatures). -/
def canonicalR5Atlas8 : Finset (Signature 8) :=
  {sigOfRank 8 rk8_R5a, sigOfRank 8 rk8_R5b, sigOfRank 8 rk8_R5c,
   sigOfRank 8 rk8_R5d, sigOfRank 8 rk8_R5e}

/-- Exact cardinality of `canonicalR5Atlas8` (pure kernel `decide`, zero `native_decide`). -/
theorem canonicalR5Atlas8_card : canonicalR5Atlas8.card = 5 := by
  let L : List (Signature 8) :=
    [sigOfRank 8 rk8_R5a, sigOfRank 8 rk8_R5b, sigOfRank 8 rk8_R5c,
     sigOfRank 8 rk8_R5d, sigOfRank 8 rk8_R5e]
  let f : Signature 8 → Bool × Bool × Bool × Bool := fun s =>
    (s.2 ⟨11, by omega⟩ ⟨2, by omega⟩,
     s.2 ⟨11, by omega⟩ ⟨1, by omega⟩,
     s.2 ⟨1, by omega⟩ ⟨0, by omega⟩,
     s.2 ⟨2, by omega⟩ ⟨1, by omega⟩)
  have hnd : L.Nodup := List.Nodup.of_map f (by decide)
  have heq : canonicalR5Atlas8 = L.toFinset := by
    ext s; simp [canonicalR5Atlas8, L]
  rw [heq, List.toFinset_card_of_nodup hnd]
  rfl

private theorem act_num_three_of_lt_k1 (z : Self ho) {a : Set.Iio o}
    (ha : a < (Alg).act z ((Alg).crit z)) :
    (Alg).act (num (Alg) z 3) a = (Alg).act z ((Alg).act z a) := by
  have h2fix : (Alg).act (num (Alg) z 2) a = a := by
    refine (Alg).crit_fix (num (Alg) z 2) a ?_
    change a < (Alg).crit ((Alg).app z z)
    rwa [(Alg).crit_app]
  change (Alg).act ((Alg).app (num (Alg) z 2) z) a = _
  conv_lhs => rw [← h2fix]
  rw [(Alg).act_app]
  exact (self_app_eq_iff_mem_range z ((Alg).act z a)).mpr ⟨a, rfl⟩

private theorem act_num_fifteen_of_lt_k1 (z : Self ho) {a : Set.Iio o}
    (ha : a < (Alg).act z ((Alg).crit z))
    (h12lt : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) a) < gamma (Alg) z 8) :
    (Alg).act (num (Alg) z 15) a = (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) a) := by
  have ha2 : a < gamma (Alg) z 2 :=
    (k1_eq_gamma_one z ▸ ha).trans (RealizeAbstractTables.strict (Alg) z (show 1 < 2 by decide))
  have h12a : (Alg).act (num (Alg) z 12) a = a := by
    refine (Alg).crit_fix (num (Alg) z 12) a ?_
    rwa [crit_num_twelve z]
  have happ : (Alg).act ((Alg).app (num (Alg) z 12) (num (Alg) z 3)) a =
      (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) a) := by
    conv_lhs => rw [← h12a]
    rw [(Alg).act_app]
  rw [← happ]
  exact (act_app_eq_of_a8_lt_gamma_eight z (a := 12) (b := 3) (c := 15)
    (by omega) (by omega) (by omega) (by omega) (by decide) a
    (.inl (by rwa [happ]))).symm

private theorem r5a_base_eq_of_lt_k1 (z : Self ho) {a : Set.Iio o}
    (ha : a < (Alg).act z ((Alg).crit z)) :
    let y := (Alg).act (num (Alg) z 3) a
    (Alg).act (num (Alg) z 12) y = (Alg).act z y ∧
    (Alg).act (num (Alg) z 3) y = (Alg).act z y ∧
    (Alg).act (num (Alg) z 2) y = (Alg).act z y := by
  set y := (Alg).act (num (Alg) z 3) a
  have hy_eq : y = (Alg).act z ((Alg).act z a) := act_num_three_of_lt_k1 z ha
  have hy_lt3 : y < gamma (Alg) z 3 := by
    rw [← act_num_three_k1 z]
    exact (Alg).act_strictMono (num (Alg) z 3) ha
  have hza_lt_mu : (Alg).act z a < mu z := by
    refine (act_z_lt_gamma_three_iff z ((Alg).act z a)).mp ?_
    rwa [← hy_eq]
  have hy_lt_sig : y < sigma z := by
    rw [hy_eq]; exact act_z_lt_sigma z hza_lt_mu
  have h1y_lt8 : (Alg).act z y < gamma (Alg) z 8 :=
    ((act_z_lt_gamma_five_iff z y).mpr hy_lt_sig).trans
      (RealizeAbstractTables.strict (Alg) z (show 5 < 8 by decide))
  have h2y : (Alg).act (num (Alg) z 2) y = (Alg).act z y :=
    (self_app_eq_iff_mem_range z y).mpr ⟨(Alg).act z a, hy_eq.symm⟩
  have h2za : (Alg).act (num (Alg) z 2) ((Alg).act z a) = y := by
    rw [hy_eq]
    exact (self_app_eq_iff_mem_range z ((Alg).act z a)).mpr ⟨a, rfl⟩
  have h3y : (Alg).act (num (Alg) z 3) y = (Alg).act z y := by
    change (Alg).act ((Alg).app (num (Alg) z 2) z) y = _
    conv_lhs => rw [← h2za]
    rw [(Alg).act_app, ← hy_eq, h2y]
  have h12y : (Alg).act (num (Alg) z 12) y = (Alg).act z y := by
    have h33 : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) y =
        (Alg).act (num (Alg) z 3) y :=
      (self_app_eq_iff_mem_range (num (Alg) z 3) y).mpr ⟨a, rfl⟩
    have hlt : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) y < gamma (Alg) z 8 := by
      rw [h33, h3y]; exact h1y_lt8
    have heq := act_app_eq_of_a8_lt_gamma_eight z (a := 3) (b := 3) (c := 12)
      (by omega) (by omega) (by omega) (by omega) (by decide) y (.inl hlt)
    rw [← heq, h33, h3y]
  exact ⟨h12y, h3y, h2y⟩

/-- On `[γ 2, sigma z)`, if `x = 3(a)` (`R5a`), then `48(12(x)) = 15(x)`. -/
private theorem act_num_48_eq_fifteen_of_eq_three (z : Self ho) {x : Set.Iio o}
    (hhi : x < sigma z) (heq : x = (Alg).act (num (Alg) z 3) (adj (num (Alg) z 3) x)) :
    (Alg).act (num (Alg) z 48) ((Alg).act (num (Alg) z 12) x) =
      (Alg).act (num (Alg) z 15) x := by
  set a := adj (num (Alg) z 3) x
  have hx3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  have ha_lt : a < (Alg).act z ((Alg).crit z) := by
    by_contra! hge
    have h1 : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 3) a := by
      rw [← act_num_three_k1 z]
      exact ((Alg).act_strictMono (num (Alg) z 3)).monotone hge
    rw [← heq] at h1
    exact hx3.not_ge h1
  have h12eq1 : (Alg).act (num (Alg) z 12) x = (Alg).act z x := by
    have h := (r5a_base_eq_of_lt_k1 z ha_lt).1
    rwa [← heq] at h
  have h12lt8 : (Alg).act (num (Alg) z 12) ((Alg).act (num (Alg) z 3) a) < gamma (Alg) z 8 := by
    rw [← heq, h12eq1]
    exact ((act_z_lt_gamma_five_iff z x).mpr hhi).trans
      (RealizeAbstractTables.strict (Alg) z (show 5 < 8 by decide))
  have h15a : (Alg).act (num (Alg) z 15) a = (Alg).act (num (Alg) z 12) x := by
    rw [heq]; exact act_num_fifteen_of_lt_k1 z ha_lt h12lt8
  have h15x_lt8 : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 8 := by
    have h15lt7 : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 7 := by
      rw [← act_num_fifteen_gamma_three z]
      exact (Alg).act_strictMono (num (Alg) z 15) hx3
    exact h15lt7.trans (RealizeAbstractTables.strict (Alg) z (show 7 < 8 by decide))
  have happ : (Alg).act ((Alg).app (num (Alg) z 15) (num (Alg) z 3)) ((Alg).act (num (Alg) z 12) x) =
      (Alg).act (num (Alg) z 15) x := by
    rw [← h15a, (Alg).act_app, ← heq]
  rw [← happ]
  exact (act_app_eq_of_a8_lt_gamma_eight z (a := 15) (b := 3) (c := 48)
    (by omega) (by omega) (by omega) (by omega) (by decide) ((Alg).act (num (Alg) z 12) x)
    (.inl (by rwa [happ]))).symm

/-- On `[γ 2, sigma z)`, if `x < 3(adj 3 x)` (`R5b..R5e`), then `48(b(x)) < 15(x)`
    for every base numeral `b ∈ {12, 3, 2, 1}` whose output is `< γ 5`. -/
private theorem act_num_48_lt_fifteen_of_lt_three (z : Self ho) {x : Set.Iio o}
    (hhi : x < sigma z) (hlt : x < (Alg).act (num (Alg) z 3) (adj (num (Alg) z 3) x))
    {b : ℕ} (hb : b = 12 ∨ b = 3 ∨ b = 2 ∨ b = 1)
    (hblt5 : (Alg).act (num (Alg) z b) x < gamma (Alg) z 5) :
    (Alg).act (num (Alg) z 48) ((Alg).act (num (Alg) z b) x) <
      (Alg).act (num (Alg) z 15) x := by
  set a := adj (num (Alg) z 3) x
  have hx3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  have ha_le : a ≤ (Alg).act z ((Alg).crit z) := by
    refine (adj_le_iff (num (Alg) z 3) x _).mpr ?_
    rw [act_num_three_k1 z]; exact hx3.le
  have hbx_lt_15a : (Alg).act (num (Alg) z b) x < (Alg).act (num (Alg) z 15) a := by
    rcases eq_or_lt_of_le ha_le with ha_eq | ha_lt
    · rw [ha_eq, k1_eq_gamma_one z, act_num_fifteen_gamma_one z]
      exact hblt5
    · set y := (Alg).act (num (Alg) z 3) a
      have hy_lt3 : y < gamma (Alg) z 3 := by
        rw [← act_num_three_k1 z]
        exact (Alg).act_strictMono (num (Alg) z 3) ha_lt
      have hy_lt_sig : y < sigma z := by
        have hy_eq : y = (Alg).act z ((Alg).act z a) := act_num_three_of_lt_k1 z ha_lt
        have hza_lt_mu : (Alg).act z a < mu z := by
          refine (act_z_lt_gamma_three_iff z ((Alg).act z a)).mp ?_
          rwa [← hy_eq]
        rw [hy_eq]; exact act_z_lt_sigma z hza_lt_mu
      obtain ⟨h12y, h3y, h2y⟩ := r5a_base_eq_of_lt_k1 z ha_lt
      have h12lt8 : (Alg).act (num (Alg) z 12) y < gamma (Alg) z 8 := by
        rw [h12y]
        exact ((act_z_lt_gamma_five_iff z y).mpr hy_lt_sig).trans
          (RealizeAbstractTables.strict (Alg) z (show 5 < 8 by decide))
      have h15a : (Alg).act (num (Alg) z 15) a = (Alg).act z y := by
        rw [act_num_fifteen_of_lt_k1 z ha_lt h12lt8, h12y]
      rw [h15a]
      have hby_eq : (Alg).act (num (Alg) z b) y = (Alg).act z y := by
        rcases hb with rfl | rfl | rfl | rfl
        · exact h12y
        · exact h3y
        · exact h2y
        · rfl
      rw [← hby_eq]
      exact (Alg).act_strictMono (num (Alg) z b) hlt
  have happ_lt : (Alg).act ((Alg).app (num (Alg) z 15) (num (Alg) z 3))
      ((Alg).act (num (Alg) z b) x) < (Alg).act (num (Alg) z 15) x :=
    (act_app_lt_act_iff (num (Alg) z 15) (num (Alg) z 3) ((Alg).act (num (Alg) z b) x) x).mpr
      hbx_lt_15a
  have h15x_lt8 : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 8 := by
    have h15lt7 : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 7 := by
      rw [← act_num_fifteen_gamma_three z]
      exact (Alg).act_strictMono (num (Alg) z 15) hx3
    exact h15lt7.trans (RealizeAbstractTables.strict (Alg) z (show 7 < 8 by decide))
  have heq := act_app_eq_of_a8_lt_gamma_eight z (a := 15) (b := 3) (c := 48)
    (by omega) (by omega) (by omega) (by omega) (by decide) ((Alg).act (num (Alg) z b) x)
    (.inl (happ_lt.trans h15x_lt8))
  rwa [← heq]

/-- Uniform stage-8 signature lifting theorem on `[γ 2, sigma z)`:
    given the relative rank assignment `r : Fin 4 → ℕ` of `(12(x), 3(x), 2(x), 1(x))`
    into a strictly increasing `k`-tuple `u 0 < ... < u (k-1)` inside `[γ 4, γ 5)`,
    together with the `eq15` flag (`true` iff `x = 3(adj 3 x)`), `sig z 8 x` equals
    `sigOfRank 8 (liftR5_8 k r eq15)`. -/
private theorem sig_eight_eq_liftR5_8 (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z)
    (k : ℕ) (hk : 0 < k) (r : Fin 4 → ℕ) (hr : ∀ i : Fin 4, r i < k)
    (eq15 : Bool)
    (u : ℕ → Set.Iio o)
    (hu_mono : ∀ i j, i < j → j < k → u i < u j)
    (hu_lo : ∀ i, i < k → gamma (Alg) z 4 ≤ u i)
    (hu_hi : ∀ i, i < k → u i < gamma (Alg) z 5)
    (h12 : (Alg).act (num (Alg) z 12) x = u (r 0))
    (h3 : (Alg).act (num (Alg) z 3) x = u (r 1))
    (h2 : (Alg).act (num (Alg) z 2) x = u (r 2))
    (h1 : (Alg).act (num (Alg) z 1) x = u (r 3))
    (heq15 : if eq15 then
        k = 1 ∧ (Alg).act (num (Alg) z 48) (u 0) = (Alg).act (num (Alg) z 15) x
      else
        ∀ i, i < k → (Alg).act (num (Alg) z 48) (u i) < (Alg).act (num (Alg) z 15) x) :
    sig z 8 x = sigOfRank 8 (liftR5_8 k r eq15) := by
  have hx3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  have hx4 : x < gamma (Alg) z 4 := hx3.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 4 by decide))
  have hx6 : x < gamma (Alg) z 6 := hx3.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 6 by decide))
  have hx7 : x < gamma (Alg) z 7 := hx3.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 7 by decide))
  have hx8 : x < gamma (Alg) z 8 := hx3.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 8 by decide))
  have h15_lt7 : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 7 := by
    rw [← act_num_fifteen_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 15) hx3
  have h15_lt8 : (Alg).act (num (Alg) z 15) x < gamma (Alg) z 8 :=
    h15_lt7.trans (RealizeAbstractTables.strict (Alg) z (show 7 < 8 by decide))
  have h79_lt8 : (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 15) x) < gamma (Alg) z 8 := by
    rw [← act_num_64_gamma_seven z]
    exact (Alg).act_strictMono (num (Alg) z 64) h15_lt7
  have h143_eq : (Alg).act (num (Alg) z 143) x = (Alg).act (num (Alg) z 15) x := by
    have h128x : (Alg).act (num (Alg) z 128) x = x := (Alg).crit_fix (num (Alg) z 128) x hx7
    have happ : (Alg).act ((Alg).app (num (Alg) z 128) (num (Alg) z 15)) x =
        (Alg).act (num (Alg) z 15) x := by
      conv_lhs => rw [← h128x]
      rw [(Alg).act_app, (Alg).crit_fix (num (Alg) z 128) _ h15_lt7]
    rw [← act_app_eq_of_a8_lt_gamma_eight z (a := 128) (b := 15) (c := 143)
      (by omega) (by omega) (by omega) (by omega) (by decide) x (.inl (by rw [happ]; exact h15_lt8)), happ]
  have h79_eq : (Alg).act (num (Alg) z 79) x =
      (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 15) x) := by
    have h64x : (Alg).act (num (Alg) z 64) x = x := (Alg).crit_fix (num (Alg) z 64) x hx6
    have happ : (Alg).act ((Alg).app (num (Alg) z 64) (num (Alg) z 15)) x =
        (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 15) x) := by
      conv_lhs => rw [← h64x]
      rw [(Alg).act_app]
    rw [← act_app_eq_of_a8_lt_gamma_eight z (a := 64) (b := 15) (c := 79)
      (by omega) (by omega) (by omega) (by omega) (by decide) x (.inl (by rw [happ]; exact h79_lt8)), happ]
  have h01 : x < (Alg).act (num (Alg) z 4) x :=
    hx3.trans_le (act_num_four_gamma_two z ▸ ((Alg).act_strictMono (num (Alg) z 4)).monotone hlo)
  have h4_lt_g4 : (Alg).act (num (Alg) z 4) x < gamma (Alg) z 4 := by
    rw [← act_num_four_gamma_three z]
    exact (Alg).act_strictMono (num (Alg) z 4) hx3
  have h16u_ge5 : ∀ i, i < k → gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 16) (u i) := by
    intro i hi
    rw [← act_num_sixteen_gamma_four z]
    exact ((Alg).act_strictMono (num (Alg) z 16)).monotone (hu_lo i hi)
  have h16u_lt6 : ∀ i, i < k → (Alg).act (num (Alg) z 16) (u i) < gamma (Alg) z 6 := by
    intro i hi
    rw [← act_num_sixteen_gamma_five z]
    exact (Alg).act_strictMono (num (Alg) z 16) (hu_hi i hi)
  have h16u_lt8 : ∀ i, i < k → (Alg).act (num (Alg) z 16) (u i) < gamma (Alg) z 8 :=
    fun i hi => (h16u_lt6 i hi).trans (RealizeAbstractTables.strict (Alg) z (show 6 < 8 by decide))
  have h48u_ge6 : ∀ i, i < k → gamma (Alg) z 6 ≤ (Alg).act (num (Alg) z 48) (u i) := by
    intro i hi
    rw [← act_num_48_gamma_four z]
    exact ((Alg).act_strictMono (num (Alg) z 48)).monotone (hu_lo i hi)
  have h48u_lt7 : ∀ i, i < k → (Alg).act (num (Alg) z 48) (u i) < gamma (Alg) z 7 := by
    intro i hi
    rw [← act_num_48_gamma_five z]
    exact (Alg).act_strictMono (num (Alg) z 48) (hu_hi i hi)
  have h48u_lt8 : ∀ i, i < k → (Alg).act (num (Alg) z 48) (u i) < gamma (Alg) z 8 :=
    fun i hi => (h48u_lt7 i hi).trans (RealizeAbstractTables.strict (Alg) z (show 7 < 8 by decide))
  have h64_48u_ge7 : ∀ i, i < k →
      gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 48) (u i)) := by
    intro i hi
    rw [← act_num_64_gamma_six z]
    exact ((Alg).act_strictMono (num (Alg) z 64)).monotone (h48u_ge6 i hi)
  have h64_48u_lt8 : ∀ i, i < k →
      (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 48) (u i)) < gamma (Alg) z 8 := by
    intro i hi
    rw [← act_num_64_gamma_seven z]
    exact (Alg).act_strictMono (num (Alg) z 64) (h48u_lt7 i hi)
  let K : ℕ := if eq15 then 2 + 4 * k else 4 + 4 * k
  let v : ℕ → Set.Iio o := fun n =>
    if n = 0 then x
    else if n = 1 then (Alg).act (num (Alg) z 4) x
    else if n < 2 + k then u (n - 2)
    else if n < 2 + 2 * k then (Alg).act (num (Alg) z 16) (u (n - (2 + k)))
    else if n < 2 + 3 * k then (Alg).act (num (Alg) z 48) (u (n - (2 + 2 * k)))
    else if eq15 then
      (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 48) (u (n - (2 + 3 * k))))
    else if n = 2 + 3 * k then (Alg).act (num (Alg) z 15) x
    else if n < 3 + 4 * k then
      (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 48) (u (n - (3 + 3 * k))))
    else (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 15) x)
  have hv0 : v 0 = x := by simp [v]
  have hv1 : v 1 = (Alg).act (num (Alg) z 4) x := by simp [v]
  have hv_t1 : ∀ j, j < k → v (2 + j) = u j := by
    intro j hj
    simp only [v, show 2 + j ≠ 0 by omega, show 2 + j ≠ 1 by omega,
      show 2 + j < 2 + k by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have hv_t2 : ∀ j, j < k → v (2 + k + j) = (Alg).act (num (Alg) z 16) (u j) := by
    intro j hj
    simp only [v, show 2 + k + j ≠ 0 by omega, show 2 + k + j ≠ 1 by omega,
      show ¬ (2 + k + j < 2 + k) by omega, show 2 + k + j < 2 + 2 * k by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
  have hv_t3 : ∀ j, j < k → v (2 + 2 * k + j) = (Alg).act (num (Alg) z 48) (u j) := by
    intro j hj
    simp only [v, show 2 + 2 * k + j ≠ 0 by omega, show 2 + 2 * k + j ≠ 1 by omega,
      show ¬ (2 + 2 * k + j < 2 + k) by omega, show ¬ (2 + 2 * k + j < 2 + 2 * k) by omega,
      show 2 + 2 * k + j < 2 + 3 * k by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have hv_t4_true : eq15 = true → ∀ j, j < k →
      v (2 + 3 * k + j) = (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 48) (u j)) := by
    intro heq j hj
    simp only [v, show 2 + 3 * k + j ≠ 0 by omega, show 2 + 3 * k + j ≠ 1 by omega,
      show ¬ (2 + 3 * k + j < 2 + k) by omega, show ¬ (2 + 3 * k + j < 2 + 2 * k) by omega,
      show ¬ (2 + 3 * k + j < 2 + 3 * k) by omega, heq, ↓reduceIte, Nat.add_sub_cancel_left]
  have hv_15_false : eq15 = false → v (2 + 3 * k) = (Alg).act (num (Alg) z 15) x := by
    intro heq
    simp only [v, show 2 + 3 * k ≠ 0 by omega, show 2 + 3 * k ≠ 1 by omega,
      show ¬ (2 + 3 * k < 2 + k) by omega, show ¬ (2 + 3 * k < 2 + 2 * k) by omega,
      show ¬ (2 + 3 * k < 2 + 3 * k) by omega, heq, Bool.false_eq_true, ↓reduceIte]
  have hv_t4_false : eq15 = false → ∀ j, j < k →
      v (3 + 3 * k + j) = (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 48) (u j)) := by
    intro heq j hj
    simp only [v, show 3 + 3 * k + j ≠ 0 by omega, show 3 + 3 * k + j ≠ 1 by omega,
      show ¬ (3 + 3 * k + j < 2 + k) by omega, show ¬ (3 + 3 * k + j < 2 + 2 * k) by omega,
      show ¬ (3 + 3 * k + j < 2 + 3 * k) by omega, show 3 + 3 * k + j ≠ 2 + 3 * k by omega,
      show 3 + 3 * k + j < 3 + 4 * k by omega, heq, Bool.false_eq_true, ↓reduceIte,
      Nat.add_sub_cancel_left]
  have hv_79_false : eq15 = false →
      v (3 + 4 * k) = (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 15) x) := by
    intro heq
    simp only [v, show 3 + 4 * k ≠ 0 by omega, show 3 + 4 * k ≠ 1 by omega,
      show ¬ (3 + 4 * k < 2 + k) by omega, show ¬ (3 + 4 * k < 2 + 2 * k) by omega,
      show ¬ (3 + 4 * k < 2 + 3 * k) by omega, show 3 + 4 * k ≠ 2 + 3 * k by omega,
      show ¬ (3 + 4 * k < 3 + 4 * k) by omega, heq, Bool.false_eq_true, ↓reduceIte]
  have hv_lt : ∀ i, i < K → v i < gamma (Alg) z 8 := by
    intro i hi
    by_cases h0 : i = 0
    · rw [h0, hv0]; exact hx8
    · by_cases h1i : i = 1
      · rw [h1i, hv1]
        exact h4_lt_g4.trans (RealizeAbstractTables.strict (Alg) z (show 4 < 8 by decide))
      · by_cases ht1 : i < 2 + k
        · rw [show i = 2 + (i - 2) by omega, hv_t1 _ (by omega)]
          exact (hu_hi _ (by omega)).trans (RealizeAbstractTables.strict (Alg) z (show 5 < 8 by decide))
        · by_cases ht2 : i < 2 + 2 * k
          · rw [show i = 2 + k + (i - (2 + k)) by omega, hv_t2 _ (by omega)]
            exact h16u_lt8 _ (by omega)
          · by_cases ht3 : i < 2 + 3 * k
            · rw [show i = 2 + 2 * k + (i - (2 + 2 * k)) by omega, hv_t3 _ (by omega)]
              exact h48u_lt8 _ (by omega)
            · cases heq : eq15 with
              | true =>
                simp only [K, heq, ite_true] at hi
                rw [show i = 2 + 3 * k + (i - (2 + 3 * k)) by omega, hv_t4_true heq _ (by omega)]
                exact h64_48u_lt8 _ (by omega)
              | false =>
                simp only [K, heq, Bool.false_eq_true, ite_false] at hi
                by_cases h15i : i = 2 + 3 * k
                · rw [h15i, hv_15_false heq]; exact h15_lt8
                · by_cases ht4 : i < 3 + 4 * k
                  · rw [show i = 3 + 3 * k + (i - (3 + 3 * k)) by omega, hv_t4_false heq _ (by omega)]
                    exact h64_48u_lt8 _ (by omega)
                  · rw [show i = 3 + 4 * k by omega, hv_79_false heq]; exact h79_lt8
  have hv_step : ∀ i, i + 1 < K → v i < v (i + 1) := by
    intro i hi
    by_cases h0 : i = 0
    · rw [h0, hv0, hv1]; exact h01
    · by_cases h1i : i = 1
      · rw [h1i, hv1, show (1 : ℕ) + 1 = 2 + 0 by rfl, hv_t1 0 hk]
        exact h4_lt_g4.trans_le (hu_lo 0 hk)
      · by_cases ht1 : i + 1 < 2 + k
        · conv_lhs => rw [show i = 2 + (i - 2) by omega]
          conv_rhs => rw [show i + 1 = 2 + (i - 2 + 1) by omega]
          rw [hv_t1 _ (by omega), hv_t1 _ (by omega)]
          exact hu_mono _ _ (by omega) (by omega)
        · by_cases ht1e : i + 1 = 2 + k
          · conv_lhs => rw [show i = 2 + (k - 1) by omega]
            conv_rhs => rw [show i + 1 = 2 + k + 0 by omega]
            rw [hv_t1 _ (by omega), hv_t2 0 hk]
            exact (hu_hi _ (by omega)).trans_le (h16u_ge5 0 hk)
          · by_cases ht2 : i + 1 < 2 + 2 * k
            · conv_lhs => rw [show i = 2 + k + (i - (2 + k)) by omega]
              conv_rhs => rw [show i + 1 = 2 + k + (i - (2 + k) + 1) by omega]
              rw [hv_t2 _ (by omega), hv_t2 _ (by omega)]
              exact (Alg).act_strictMono (num (Alg) z 16) (hu_mono _ _ (by omega) (by omega))
            · by_cases ht2e : i + 1 = 2 + 2 * k
              · conv_lhs => rw [show i = 2 + k + (k - 1) by omega]
                conv_rhs => rw [show i + 1 = 2 + 2 * k + 0 by omega]
                rw [hv_t2 _ (by omega), hv_t3 0 hk]
                exact (h16u_lt6 _ (by omega)).trans_le (h48u_ge6 0 hk)
              · by_cases ht3 : i + 1 < 2 + 3 * k
                · conv_lhs => rw [show i = 2 + 2 * k + (i - (2 + 2 * k)) by omega]
                  conv_rhs => rw [show i + 1 = 2 + 2 * k + (i - (2 + 2 * k) + 1) by omega]
                  rw [hv_t3 _ (by omega), hv_t3 _ (by omega)]
                  exact (Alg).act_strictMono (num (Alg) z 48) (hu_mono _ _ (by omega) (by omega))
                · cases heq : eq15 with
                  | true =>
                    simp only [K, heq, ite_true] at hi
                    simp only [heq, ite_true] at heq15
                    conv_lhs => rw [show i = 2 + 2 * k + (k - 1) by omega]
                    conv_rhs => rw [show i + 1 = 2 + 3 * k + 0 by omega]
                    rw [hv_t3 _ (by omega), hv_t4_true heq 0 hk]
                    exact (h48u_lt7 _ (by omega)).trans_le (h64_48u_ge7 0 hk)
                  | false =>
                    simp only [K, heq, Bool.false_eq_true, ite_false] at hi
                    simp only [heq, Bool.false_eq_true, ite_false] at heq15
                    by_cases ht3e : i + 1 = 2 + 3 * k
                    · conv_lhs => rw [show i = 2 + 2 * k + (k - 1) by omega]
                      conv_rhs => rw [ht3e]
                      rw [hv_t3 _ (by omega), hv_15_false heq]
                      exact heq15 (k - 1) (by omega)
                    · by_cases h15e : i = 2 + 3 * k
                      · conv_lhs => rw [h15e]
                        conv_rhs => rw [show i + 1 = 3 + 3 * k + 0 by omega]
                        rw [hv_15_false heq, hv_t4_false heq 0 hk]
                        exact h15_lt7.trans_le (h64_48u_ge7 0 hk)
                      · by_cases ht4 : i + 1 < 3 + 4 * k
                        · conv_lhs => rw [show i = 3 + 3 * k + (i - (3 + 3 * k)) by omega]
                          conv_rhs => rw [show i + 1 = 3 + 3 * k + (i - (3 + 3 * k) + 1) by omega]
                          rw [hv_t4_false heq _ (by omega), hv_t4_false heq _ (by omega)]
                          exact (Alg).act_strictMono (num (Alg) z 64)
                            ((Alg).act_strictMono (num (Alg) z 48) (hu_mono _ _ (by omega) (by omega)))
                        · conv_lhs => rw [show i = 3 + 3 * k + (k - 1) by omega]
                          conv_rhs => rw [show i + 1 = 3 + 4 * k by omega]
                          rw [hv_t4_false heq _ (by omega), hv_79_false heq]
                          exact (Alg).act_strictMono (num (Alg) z 64) (heq15 (k - 1) (by omega))
  have hv_mono : ∀ i j, i < j → j < K → v i < v j := by
    intro i j hij hj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    induction d with
    | zero => exact hv_step i hj
    | succ d ih =>
      rw [show i + (d + 1) + 1 = (i + d + 1) + 1 by omega]
      exact (ih (by omega) (by omega)).trans (hv_step (i + d + 1) (by omega))
  have hbase_eval : ∀ (b : ℕ) (idx : Fin 4),
      (b = 12 ∨ b = 3 ∨ b = 2 ∨ b = 1) →
      (Alg).act (num (Alg) z b) x = u (r idx) →
      ∀ q, q ≤ 14 →
        (q % 2 = 0 → (Alg).act (num (Alg) z (16 * q + b)) x = u (r idx)) ∧
        (q % 4 = 1 → (Alg).act (num (Alg) z (16 * q + b)) x = (Alg).act (num (Alg) z 16) (u (r idx))) ∧
        (q % 8 = 3 → (Alg).act (num (Alg) z (16 * q + b)) x = (Alg).act (num (Alg) z 48) (u (r idx))) ∧
        (q = 7 → (Alg).act (num (Alg) z (16 * q + b)) x =
          (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 48) (u (r idx)))) := by
    intro b idx hb hbx q hq14
    have hb1 : 1 ≤ b := by rcases hb with rfl | rfl | rfl | rfl <;> omega
    have hb15 : b ≤ 15 := by rcases hb with rfl | rfl | rfl | rfl <;> omega
    have hri : r idx < k := hr idx
    have hult5 : u (r idx) < gamma (Alg) z 5 := hu_hi (r idx) hri
    have hult8 : u (r idx) < gamma (Alg) z 8 :=
      hult5.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 8 by decide))
    obtain ⟨ht1, ht2, ht3, ht4⟩ := act_mul16_tiers_of_lt_gamma_five z hult5
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hev
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · simpa using hbx
      · have hqact := ht1 q hqpos hq14 hev
        have hmul := act_mul16_add_eq z (q := q) (r := b) hqpos (by omega) hb1 hb15 hx4
          (.inl (by rw [hbx, hqact]; exact hult8))
        rw [hmul, hbx, hqact]
    · intro hm4
      have hqpos : 1 ≤ q := by omega
      have hqact := ht2 q hq14 hm4
      have hmul := act_mul16_add_eq z (q := q) (r := b) hqpos (by omega) hb1 hb15 hx4
        (.inl (by rw [hbx, hqact]; exact h16u_lt8 (r idx) hri))
      rw [hmul, hbx, hqact]
    · intro hm8
      have hqpos : 1 ≤ q := by omega
      have hqact := ht3 q hq14 hm8
      have hmul := act_mul16_add_eq z (q := q) (r := b) hqpos (by omega) hb1 hb15 hx4
        (.inl (by rw [hbx, hqact]; exact h48u_lt8 (r idx) hri))
      rw [hmul, hbx, hqact]
    · intro hq7
      subst hq7
      have hmul := act_mul16_add_eq z (q := 7) (r := b) (by omega) (by omega) hb1 hb15 hx4
        (.inl (by rw [hbx]; change (Alg).act (num (Alg) z 112) (u (r idx)) < gamma (Alg) z 8; rw [ht4]; exact h64_48u_lt8 (r idx) hri))
      rw [hmul, hbx]
      exact ht4
  refine sig_eq_sigOfRank_eight z K x v (liftR5_8 k r eq15) hv_mono hv_lt ?_
  intro a
  set m := a.val + 1
  have hm1 : 1 ≤ m := by omega
  have hm256 : m ≤ 256 := by have := a.isLt; omega
  have hout : output z 8 a x = (Alg).act (num (Alg) z m) x := rfl
  have hdead4 : tblLookup 256 a8Tbl m 4 = 256 → gamma (Alg) z 8 ≤ output z 8 a x := by
    intro htop
    rw [hout]
    have hge := act_crit_ge_gamma_eight_of_a8_top z hm1 hm256 (by omega) (by omega) htop
    exact hge.trans (((Alg).act_strictMono (num (Alg) z m)).monotone hlo)
  by_cases hmod8 : m % 8 = 0
  · have hrk : liftR5_8 k r eq15 a = some 0 := by
      change liftR5_8_nat k r eq15 m = some 0
      simp only [liftR5_8_nat, hmod8, ↓reduceIte]
    rw [hrk]
    refine ⟨by cases eq15 <;> simp [K], ?_⟩
    rw [hout, hv0]
    by_cases hmod16 : m % 16 = 0
    · rw [show m = 16 * (m / 16) by omega]
      exact act_mul16_of_lt_gamma_four z (m / 16) (by omega) (by omega) x hx4
    · by_cases hm8 : m = 8
      · rw [hm8]; exact (Alg).crit_fix (num (Alg) z 8) x ((crit_num_eight z).symm ▸ hx3)
      · rw [show m = 16 * (m / 16) + 8 by omega]
        have h8x : (Alg).act (num (Alg) z 8) x = x :=
          (Alg).crit_fix (num (Alg) z 8) x ((crit_num_eight z).symm ▸ hx3)
        have h16q : (Alg).act (num (Alg) z (16 * (m / 16))) ((Alg).act (num (Alg) z 8) x) = x := by
          rw [h8x]; exact act_mul16_of_lt_gamma_four z (m / 16) (by omega) (by omega) x hx4
        rw [act_mul16_add_eq z (q := m / 16) (r := 8) (by omega) (by omega) (by omega) (by omega)
          hx4 (.inl (by rw [h16q]; exact hx8)), h16q]
  · by_cases hrem4 : m % 16 = 4
    · have hrk : liftR5_8 k r eq15 a = some 1 := by
        change liftR5_8_nat k r eq15 m = some 1
        simp only [liftR5_8_nat, hmod8, hrem4, ↓reduceIte]
      rw [hrk]
      refine ⟨by cases eq15 <;> simp [K] <;> omega, ?_⟩
      rw [hout, hv1]
      by_cases hm4 : m = 4
      · rw [hm4]
      · rw [show m = 16 * (m / 16) + 4 by omega]
        have h16q : (Alg).act (num (Alg) z (16 * (m / 16))) ((Alg).act (num (Alg) z 4) x) =
            (Alg).act (num (Alg) z 4) x :=
          act_mul16_of_lt_gamma_four z (m / 16) (by omega) (by omega) _ h4_lt_g4
        rw [act_mul16_add_eq z (q := m / 16) (r := 4) (by omega) (by omega) (by omega) (by omega)
          hx4 (.inl (by rw [h16q]; exact h4_lt_g4.trans (RealizeAbstractTables.strict (Alg) z (show 4 < 8 by decide)))), h16q]
    · by_cases hm15 : m = 15 ∨ m = 143
      · have hrk : liftR5_8 k r eq15 a = some (if eq15 then 2 + 2 * k else 2 + 3 * k) := by
          change liftR5_8_nat k r eq15 m = _
          simp only [liftR5_8_nat, hmod8, hrem4, hm15, ↓reduceIte]
        rw [hrk]
        have hm_eq : output z 8 a x = (Alg).act (num (Alg) z 15) x := by
          rw [hout]
          rcases hm15 with h | h <;> rw [h]
          exact h143_eq
        cases h : eq15 with
        | true =>
          simp only [h, ite_true] at heq15 ⊢
          refine ⟨by simp [K, h]; omega, ?_⟩
          rw [hm_eq]
          have hvt : v (2 + 2 * k) = (Alg).act (num (Alg) z 48) (u 0) := by
            simpa using hv_t3 0 hk
          rw [hvt, heq15.2]
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          refine ⟨by simp [K, h]; omega, ?_⟩
          rw [hm_eq, hv_15_false h]
      · by_cases hm79 : m = 79
        · have hrk : liftR5_8 k r eq15 a = some (if eq15 then 2 + 3 * k else 2 + 4 * k + 1) := by
            change liftR5_8_nat k r eq15 m = _
            rw [hm79]
            simp [liftR5_8_nat]
          rw [hrk]
          have hm_eq : output z 8 a x = (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 15) x) := by
            rw [hout, hm79, h79_eq]
          cases h : eq15 with
          | true =>
            simp only [h, ite_true] at heq15 ⊢
            refine ⟨by simp [K, h]; omega, ?_⟩
            rw [hm_eq, ← heq15.2]
            simpa using (hv_t4_true h 0 hk).symm
          | false =>
            simp only [Bool.false_eq_true, ite_false]
            refine ⟨by simp [K, h]; omega, ?_⟩
            rw [hm_eq, show 2 + 4 * k + 1 = 3 + 4 * k by omega, hv_79_false h]
        · by_cases hbase : m / 16 ≤ 14 ∧ (m % 16 = 12 ∨ m % 16 = 3 ∨ m % 16 = 2 ∨ m % 16 = 1)
          · set q := m / 16
            set rem := m % 16
            have hm_decomp : m = 16 * q + rem := by omega
            have hq14 : q ≤ 14 := hbase.1
            have hrem := hbase.2
            let idx : Fin 4 :=
              if rem = 12 then 0
              else if rem = 3 then 1
              else if rem = 2 then 2
              else 3
            have hrem_eq : (Alg).act (num (Alg) z rem) x = u (r idx) := by
              rcases hrem with h | h | h | h <;> simp [idx, h, h12, h3, h2, h1]
            obtain ⟨he1, he2, he3, he4⟩ := hbase_eval rem idx hrem hrem_eq q hq14
            have hri : r idx < k := hr idx
            have hrk_base : liftR5_8 k r eq15 a =
                if q % 2 = 0 then some (2 + r idx)
                else if q % 4 = 1 then some (2 + k + r idx)
                else if q % 8 = 3 then some (2 + 2 * k + r idx)
                else some (if eq15 then 2 + 3 * k + r idx else 2 + 3 * k + 1 + r idx) := by
              change liftR5_8_nat k r eq15 m = _
              unfold liftR5_8_nat
              simp only [hmod8, hm15, hm79, ↓reduceIte]
              change (if rem = 4 then some 1
                else if q ≤ 14 ∧ (rem = 12 ∨ rem = 3 ∨ rem = 2 ∨ rem = 1) then
                  if q % 2 = 0 then some (2 + r idx)
                  else if q % 4 = 1 then some (2 + k + r idx)
                  else if q % 8 = 3 then some (2 + 2 * k + r idx)
                  else some (if eq15 then 2 + 3 * k + r idx else 2 + 3 * k + 1 + r idx)
                else none) = _
              simp only [hrem4, hbase, and_self, ↓reduceIte]
            rw [hrk_base]
            by_cases hq2 : q % 2 = 0
            · simp only [hq2, ↓reduceIte]
              refine ⟨by cases eq15 <;> simp [K] <;> omega, ?_⟩
              rw [hout, hm_decomp, he1 hq2, hv_t1 _ hri]
            · by_cases hq4 : q % 4 = 1
              · simp only [hq2, hq4, ↓reduceIte]
                refine ⟨by cases eq15 <;> simp [K] <;> omega, ?_⟩
                rw [hout, hm_decomp, he2 hq4, hv_t2 _ hri]
              · by_cases hq8 : q % 8 = 3
                · simp only [hq2, hq4, hq8, ↓reduceIte]
                  refine ⟨by cases eq15 <;> simp [K] <;> omega, ?_⟩
                  rw [hout, hm_decomp, he3 hq8, hv_t3 _ hri]
                · have hq7 : q = 7 := by omega
                  simp only [hq2, hq4, hq8, ↓reduceIte]
                  cases h : eq15 with
                  | true =>
                    simp only [ite_true]
                    refine ⟨by simp [K, h]; omega, ?_⟩
                    rw [hout, hm_decomp, he4 hq7, hv_t4_true h _ hri]
                  | false =>
                    simp only [Bool.false_eq_true, ite_false]
                    refine ⟨by simp [K, h]; omega, ?_⟩
                    rw [hout, hm_decomp, he4 hq7,
                      show 2 + 3 * k + 1 + r idx = 3 + 3 * k + r idx by omega,
                      hv_t4_false h _ hri]
          · have hrk : liftR5_8 k r eq15 a = none := by
              change liftR5_8_nat k r eq15 m = none
              simp only [liftR5_8_nat, hmod8, hrem4, hm15, hm79, hbase, ↓reduceIte]
            rw [hrk]
            have hns : isR5Live8 m = false := by
              unfold isR5Live8
              simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
                beq_eq_false_iff_ne]
              refine ⟨⟨⟨⟨⟨hmod8, hrem4⟩, fun h => hm15 (.inl h)⟩, hm79⟩, fun h => hm15 (.inr h)⟩, ?_⟩
              by_cases hq : m / 16 ≤ 14
              · right
                have hnr : ¬ (m % 16 = 12 ∨ m % 16 = 3 ∨ m % 16 = 2 ∨ m % 16 = 1) :=
                  fun h => hbase ⟨hq, h⟩
                omega
              · left; exact hq
            have hchk := allRange_spec a8_dead4_of_not_live hm1 (by omega : m < 257)
            simp only [hns, Bool.false_or, beq_iff_eq] at hchk
            exact hdead4 hchk

/-! ### Stage-5 `canonicalAtlas5` Bridge and Complete 5-Signature Classification -/

private def isR5Sig5 (s : Signature 5) : Bool :=
  s.1 ⟨0, by omega⟩ && s.2 ⟨7, by omega⟩ ⟨3, by omega⟩

private def isR5aPat (s : Signature 5) : Bool :=
  isR5Sig5 s &&
  s.1 ⟨11, by omega⟩ && s.1 ⟨2, by omega⟩ && s.1 ⟨1, by omega⟩ && s.1 ⟨0, by omega⟩ &&
  !s.2 ⟨11, by omega⟩ ⟨2, by omega⟩ && !s.2 ⟨2, by omega⟩ ⟨11, by omega⟩ &&
  !s.2 ⟨11, by omega⟩ ⟨1, by omega⟩ && !s.2 ⟨1, by omega⟩ ⟨11, by omega⟩ &&
  !s.2 ⟨11, by omega⟩ ⟨0, by omega⟩ && !s.2 ⟨0, by omega⟩ ⟨11, by omega⟩

private def isR5bPat (s : Signature 5) : Bool :=
  isR5Sig5 s &&
  s.1 ⟨11, by omega⟩ && s.1 ⟨2, by omega⟩ && s.1 ⟨1, by omega⟩ && s.1 ⟨0, by omega⟩ &&
  s.2 ⟨11, by omega⟩ ⟨1, by omega⟩ &&
  !s.2 ⟨1, by omega⟩ ⟨0, by omega⟩ && !s.2 ⟨0, by omega⟩ ⟨1, by omega⟩ &&
  s.2 ⟨0, by omega⟩ ⟨2, by omega⟩

private def isR5cPat (s : Signature 5) : Bool :=
  isR5Sig5 s &&
  s.1 ⟨11, by omega⟩ && s.1 ⟨2, by omega⟩ && s.1 ⟨1, by omega⟩ && s.1 ⟨0, by omega⟩ &&
  !s.2 ⟨11, by omega⟩ ⟨1, by omega⟩ && !s.2 ⟨1, by omega⟩ ⟨11, by omega⟩ &&
  s.2 ⟨1, by omega⟩ ⟨0, by omega⟩ &&
  s.2 ⟨0, by omega⟩ ⟨2, by omega⟩

private def isR5dPat (s : Signature 5) : Bool :=
  isR5Sig5 s &&
  s.1 ⟨11, by omega⟩ && s.1 ⟨2, by omega⟩ && s.1 ⟨1, by omega⟩ && s.1 ⟨0, by omega⟩ &&
  s.2 ⟨11, by omega⟩ ⟨1, by omega⟩ &&
  s.2 ⟨1, by omega⟩ ⟨0, by omega⟩ &&
  s.2 ⟨0, by omega⟩ ⟨2, by omega⟩

private def isR5ePat (s : Signature 5) : Bool :=
  isR5Sig5 s &&
  s.1 ⟨11, by omega⟩ && s.1 ⟨2, by omega⟩ && s.1 ⟨1, by omega⟩ && s.1 ⟨0, by omega⟩ &&
  s.2 ⟨11, by omega⟩ ⟨2, by omega⟩ &&
  s.2 ⟨2, by omega⟩ ⟨1, by omega⟩ &&
  s.2 ⟨1, by omega⟩ ⟨0, by omega⟩

private def isR5AnyPat (s : Signature 5) : Bool :=
  !isR5Sig5 s || isR5aPat s || isR5bPat s || isR5cPat s || isR5dPat s || isR5ePat s

private theorem canonicalAtlas5_r5_exhaust_bool :
    ¬ ∃ s ∈ canonicalAtlas5, isR5AnyPat s = false := by
  decide

private theorem canonicalAtlas5_r5_exhaust :
    ∀ s ∈ canonicalAtlas5, isR5Sig5 s = true →
      isR5aPat s = true ∨ isR5bPat s = true ∨ isR5cPat s = true ∨
      isR5dPat s = true ∨ isR5ePat s = true := by
  intro s hs hr5
  have h : isR5AnyPat s = true := by
    cases hb : isR5AnyPat s with
    | true => rfl
    | false => exact (canonicalAtlas5_r5_exhaust_bool ⟨s, hs, hb⟩).elim
  unfold isR5AnyPat at h
  simp only [hr5, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  rcases h with (((ha | hb) | hc) | hd) | he
  · exact Or.inl ha
  · exact Or.inr (Or.inl hb)
  · exact Or.inr (Or.inr (Or.inl hc))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hd)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr he)))

private theorem canonicalAtlas5_wit_a : ∃ s ∈ canonicalAtlas5, isR5aPat s = true := by decide
private theorem canonicalAtlas5_wit_b : ∃ s ∈ canonicalAtlas5, isR5bPat s = true := by decide
private theorem canonicalAtlas5_wit_c : ∃ s ∈ canonicalAtlas5, isR5cPat s = true := by decide
private theorem canonicalAtlas5_wit_d : ∃ s ∈ canonicalAtlas5, isR5dPat s = true := by decide
private theorem canonicalAtlas5_wit_e : ∃ s ∈ canonicalAtlas5, isR5ePat s = true := by decide

private theorem band_of_isR5Sig5 (z : Self ho) {x : Set.Iio o}
    (hs : isR5Sig5 (sig z 5 x) = true) :
    gamma (Alg) z 2 ≤ x ∧ x < sigma z := by
  simp only [isR5Sig5, Bool.and_eq_true] at hs
  have h1 : (Alg).act z x < gamma (Alg) z 5 := by
    have h := hs.1
    simp only [sig, output, decide_eq_true_eq] at h
    exact h
  have hhi : x < sigma z := (act_z_lt_gamma_five_iff z x).mp h1
  have h84 : (Alg).act (num (Alg) z 8) x < (Alg).act (num (Alg) z 4) x := by
    have h2 := hs.2
    simp only [sig, output, decide_eq_true_eq] at h2
    exact h2.1
  have hlo : gamma (Alg) z 2 ≤ x := by
    by_contra! hlt
    have h4x : (Alg).act (num (Alg) z 4) x = x :=
      (Alg).crit_fix (num (Alg) z 4) x ((crit_num_four z).symm ▸ hlt)
    have h8x : (Alg).act (num (Alg) z 8) x = x :=
      (Alg).crit_fix (num (Alg) z 8) x
        ((crit_num_eight z).symm ▸ hlt.trans (RealizeAbstractTables.strict (Alg) z (show 2 < 3 by decide)))
    rw [h4x, h8x] at h84
    exact lt_irrefl _ h84
  exact ⟨hlo, hhi⟩

private theorem isR5Sig5_of_band (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z) :
    isR5Sig5 (sig z 5 x) = true := by
  have hx3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
  have h1 : (Alg).act z x < gamma (Alg) z 5 := (act_z_lt_gamma_five_iff z x).mpr hhi
  have h8x : (Alg).act (num (Alg) z 8) x = x :=
    (Alg).crit_fix (num (Alg) z 8) x ((crit_num_eight z).symm ▸ hx3)
  have h01 : x < (Alg).act (num (Alg) z 4) x :=
    hx3.trans_le (act_num_four_gamma_two z ▸ ((Alg).act_strictMono (num (Alg) z 4)).monotone hlo)
  have h4_lt5 : (Alg).act (num (Alg) z 4) x < gamma (Alg) z 5 :=
    ((act_num_four_gamma_three z ▸ (Alg).act_strictMono (num (Alg) z 4) hx3).trans
      (RealizeAbstractTables.strict (Alg) z (show 4 < 5 by decide)))
  have hx5 : x < gamma (Alg) z 5 := hx3.trans (RealizeAbstractTables.strict (Alg) z (show 3 < 5 by decide))
  simp only [isR5Sig5, Bool.and_eq_true, sig, output, decide_eq_true_eq]
  exact ⟨h1, by rw [h8x]; exact ⟨h01, hx5, h4_lt5⟩⟩

private theorem sig5_lt_of_true (z : Self ho) {x : Set.Iio o} {a b : Letters 5}
    (h : (sig z 5 x).2 a b = true) :
    output z 5 a x < output z 5 b x := by
  simp only [sig, decide_eq_true_eq] at h; exact h.1

private theorem sig5_eq_of_not_lt (z : Self ho) {x : Set.Iio o} {a b : Letters 5}
    (ha : (sig z 5 x).1 a = true) (hb : (sig z 5 x).1 b = true)
    (h1 : (sig z 5 x).2 a b = false) (h2 : (sig z 5 x).2 b a = false) :
    output z 5 a x = output z 5 b x := by
  simp only [sig, decide_eq_true_eq] at ha hb
  simp only [sig, decide_eq_false_iff_not] at h1 h2
  have hle1 : ¬ (output z 5 a x < output z 5 b x) := fun h => h1 ⟨h, ha, hb⟩
  have hle2 : ¬ (output z 5 b x < output z 5 a x) := fun h => h2 ⟨h, hb, ha⟩
  exact le_antisymm (not_lt.mp hle2) (not_lt.mp hle1)

private theorem hlt_three_of_12_lt_3 (z : Self ho) {x : Set.Iio o}
    (hhi : x < sigma z) (hlt : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 3) x) :
    x < (Alg).act (num (Alg) z 3) (adj (num (Alg) z 3) x) := by
  have hle : x ≤ (Alg).act (num (Alg) z 3) (adj (num (Alg) z 3) x) :=
    le_act_adj (num (Alg) z 3) x
  rcases eq_or_lt_of_le hle with heq | hstrict
  · exfalso
    have h12_eq_3 : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 3) x := by
      have h33 : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) x =
          (Alg).act (num (Alg) z 3) x :=
        (self_app_eq_iff_mem_range (num (Alg) z 3) x).mpr ⟨adj (num (Alg) z 3) x, heq.symm⟩
      have h3lt8 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 8 := by
        have hx3 : x < gamma (Alg) z 3 := hhi.trans (sigma_lt_gamma_three z)
        have h3lt5 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by
          have ha_lt : adj (num (Alg) z 3) x < (Alg).act z ((Alg).crit z) := by
            by_contra! hge
            have h1 : gamma (Alg) z 3 ≤ (Alg).act (num (Alg) z 3) (adj (num (Alg) z 3) x) := by
              rw [← act_num_three_k1 z]
              exact ((Alg).act_strictMono (num (Alg) z 3)).monotone hge
            rw [← heq] at h1
            exact hx3.not_ge h1
          have h := (r5a_base_eq_of_lt_k1 z ha_lt).2.1
          rw [← heq] at h
          rw [h]
          exact (act_z_lt_gamma_five_iff z x).mpr hhi
        exact h3lt5.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 8 by decide))
      have heq33 := act_app_eq_of_a8_lt_gamma_eight z (a := 3) (b := 3) (c := 12)
        (by omega) (by omega) (by omega) (by omega) (by decide) x (.inl (by rw [h33]; exact h3lt8))
      rw [← heq33, h33]
    exact hlt.ne h12_eq_3
  · exact hstrict

private theorem sig_eight_of_R5a (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z) (hp : isR5aPat (sig z 5 x) = true) :
    sig z 8 x = sigOfRank 8 rk8_R5a := by
  obtain ⟨hb12, _, _, _⟩ := act_num_base_gamma_two z
  have hge12 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 12) x :=
    hb12 ▸ ((Alg).act_strictMono (num (Alg) z 12)).monotone hlo
  simp only [isR5aPat, Bool.and_eq_true, Bool.not_eq_true'] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h12l⟩, h3l⟩, h2l⟩, h1l⟩, h12_3a⟩, h12_3b⟩, h12_2a⟩, h12_2b⟩, h12_1a⟩, h12_1b⟩
  have e12_3 : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 3) x :=
    sig5_eq_of_not_lt z h12l h3l h12_3a h12_3b
  have e12_2 : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 2) x :=
    sig5_eq_of_not_lt z h12l h2l h12_2a h12_2b
  have e12_1 : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 1) x :=
    sig5_eq_of_not_lt z h12l h1l h12_1a h12_1b
  have h12lt5 : (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 := by simpa [sig, output] using h12l
  have hmem3 : x = (Alg).act (num (Alg) z 3) (adj (num (Alg) z 3) x) := by
    have hlt8 : (Alg).act (num (Alg) z 12) x < gamma (Alg) z 8 :=
      h12lt5.trans (RealizeAbstractTables.strict (Alg) z (show 5 < 8 by decide))
    have h33 : (Alg).act ((Alg).app (num (Alg) z 3) (num (Alg) z 3)) x =
        (Alg).act (num (Alg) z 3) x := by
      have heq := act_app_eq_of_a8_lt_gamma_eight z (a := 3) (b := 3) (c := 12)
        (by omega) (by omega) (by omega) (by omega) (by decide) x (.inr hlt8)
      rw [heq, e12_3]
    obtain ⟨a, ha⟩ := (self_app_eq_iff_mem_range (num (Alg) z 3) x).mp h33
    have hadj : adj (num (Alg) z 3) x = a := by
      refine le_antisymm ((adj_le_iff (num (Alg) z 3) x a).mpr ha.symm.le) ?_
      by_contra! hlt
      have := (Alg).act_strictMono (num (Alg) z 3) hlt
      rw [ha] at this
      exact (le_act_adj (num (Alg) z 3) x).not_gt this
    rw [hadj, ha]
  refine sig_eight_eq_liftR5_8 z hlo hhi 1 (by omega) ![0, 0, 0, 0]
    (fun i => by fin_cases i <;> decide) true (fun _ => (Alg).act (num (Alg) z 12) x)
    (fun i j hij hj => by omega)
    (fun _ _ => hge12)
    (fun _ _ => h12lt5)
    rfl e12_3.symm e12_2.symm e12_1.symm ?_
  simp only [↓reduceIte, true_and]
  exact act_num_48_eq_fifteen_of_eq_three z hhi hmem3

private theorem sig_eight_of_R5b (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z) (hp : isR5bPat (sig z 5 x) = true) :
    sig z 8 x = sigOfRank 8 rk8_R5b := by
  obtain ⟨hb12, hb3, hb2, hb1⟩ := act_num_base_gamma_two z
  have hge12 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 12) x :=
    hb12 ▸ ((Alg).act_strictMono (num (Alg) z 12)).monotone hlo
  have hge3 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 3) x :=
    hb3 ▸ ((Alg).act_strictMono (num (Alg) z 3)).monotone hlo
  have hge2 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 2) x :=
    hb2 ▸ ((Alg).act_strictMono (num (Alg) z 2)).monotone hlo
  simp only [isR5bPat, Bool.and_eq_true, Bool.not_eq_true'] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨_, h12l⟩, h3l⟩, h2l⟩, h1l⟩, h12_2⟩, h2_1a⟩, h2_1b⟩, h1_3⟩
  have lt12_2 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 2) x := sig5_lt_of_true z h12_2
  have e2_1 : (Alg).act (num (Alg) z 2) x = (Alg).act (num (Alg) z 1) x :=
    sig5_eq_of_not_lt z h2l h1l h2_1a h2_1b
  have lt1_3 : (Alg).act (num (Alg) z 1) x < (Alg).act (num (Alg) z 3) x := sig5_lt_of_true z h1_3
  have lt2_3 : (Alg).act (num (Alg) z 2) x < (Alg).act (num (Alg) z 3) x := e2_1.symm ▸ lt1_3
  have hlt3 := hlt_three_of_12_lt_3 z hhi (lt12_2.trans lt2_3)
  have h12lt5 : (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 := by simpa [sig, output] using h12l
  have h2lt5 : (Alg).act (num (Alg) z 2) x < gamma (Alg) z 5 := by simpa [sig, output] using h2l
  have h3lt5 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by simpa [sig, output] using h3l
  let u : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => (Alg).act (num (Alg) z 12) x
    | 1 => (Alg).act (num (Alg) z 2) x
    | _ => (Alg).act (num (Alg) z 3) x
  refine sig_eight_eq_liftR5_8 z hlo hhi 3 (by omega) ![0, 2, 1, 1]
    (fun i => by fin_cases i <;> decide) false u ?_ ?_ ?_ rfl rfl rfl e2_1.symm ?_
  · intro i j hij hj
    have hi : i < 3 := by omega
    interval_cases i <;> interval_cases j <;> simp only [u]
    · exact lt12_2
    · exact lt12_2.trans lt2_3
    · exact lt2_3
  · intro i hi; interval_cases i <;> assumption
  · intro i hi; interval_cases i <;> assumption
  · simp only [Bool.false_eq_true, ite_false]; intro i hi; interval_cases i
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inl rfl) h12lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inr (.inl rfl))) h2lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inl rfl)) h3lt5

private theorem sig_eight_of_R5c (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z) (hp : isR5cPat (sig z 5 x) = true) :
    sig z 8 x = sigOfRank 8 rk8_R5c := by
  obtain ⟨hb12, hb3, hb2, hb1⟩ := act_num_base_gamma_two z
  have hge12 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 12) x :=
    hb12 ▸ ((Alg).act_strictMono (num (Alg) z 12)).monotone hlo
  have hge3 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 3) x :=
    hb3 ▸ ((Alg).act_strictMono (num (Alg) z 3)).monotone hlo
  have hge1 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 1) x :=
    hb1 ▸ ((Alg).act_strictMono (num (Alg) z 1)).monotone hlo
  simp only [isR5cPat, Bool.and_eq_true, Bool.not_eq_true'] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨⟨_, h12l⟩, h3l⟩, h2l⟩, h1l⟩, h12_2a⟩, h12_2b⟩, h2_1⟩, h1_3⟩
  have e12_2 : (Alg).act (num (Alg) z 12) x = (Alg).act (num (Alg) z 2) x :=
    sig5_eq_of_not_lt z h12l h2l h12_2a h12_2b
  have lt2_1 : (Alg).act (num (Alg) z 2) x < (Alg).act (num (Alg) z 1) x := sig5_lt_of_true z h2_1
  have lt12_1 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 1) x := e12_2.symm ▸ lt2_1
  have lt1_3 : (Alg).act (num (Alg) z 1) x < (Alg).act (num (Alg) z 3) x := sig5_lt_of_true z h1_3
  have hlt3 := hlt_three_of_12_lt_3 z hhi (lt12_1.trans lt1_3)
  have h12lt5 : (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 := by simpa [sig, output] using h12l
  have h1lt5 : (Alg).act (num (Alg) z 1) x < gamma (Alg) z 5 := by simpa [sig, output] using h1l
  have h3lt5 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by simpa [sig, output] using h3l
  let u : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => (Alg).act (num (Alg) z 12) x
    | 1 => (Alg).act (num (Alg) z 1) x
    | _ => (Alg).act (num (Alg) z 3) x
  refine sig_eight_eq_liftR5_8 z hlo hhi 3 (by omega) ![0, 2, 0, 1]
    (fun i => by fin_cases i <;> decide) false u ?_ ?_ ?_ rfl rfl e12_2.symm rfl ?_
  · intro i j hij hj
    have hi : i < 3 := by omega
    interval_cases i <;> interval_cases j <;> simp only [u]
    · exact lt12_1
    · exact lt12_1.trans lt1_3
    · exact lt1_3
  · intro i hi; interval_cases i <;> assumption
  · intro i hi; interval_cases i <;> assumption
  · simp only [Bool.false_eq_true, ite_false]; intro i hi; interval_cases i
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inl rfl) h12lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inr (.inr rfl))) h1lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inl rfl)) h3lt5

private theorem sig_eight_of_R5d (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z) (hp : isR5dPat (sig z 5 x) = true) :
    sig z 8 x = sigOfRank 8 rk8_R5d := by
  obtain ⟨hb12, hb3, hb2, hb1⟩ := act_num_base_gamma_two z
  have hge12 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 12) x :=
    hb12 ▸ ((Alg).act_strictMono (num (Alg) z 12)).monotone hlo
  have hge3 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 3) x :=
    hb3 ▸ ((Alg).act_strictMono (num (Alg) z 3)).monotone hlo
  have hge2 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 2) x :=
    hb2 ▸ ((Alg).act_strictMono (num (Alg) z 2)).monotone hlo
  have hge1 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 1) x :=
    hb1 ▸ ((Alg).act_strictMono (num (Alg) z 1)).monotone hlo
  simp only [isR5dPat, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨_, h12l⟩, h3l⟩, h2l⟩, h1l⟩, h12_2⟩, h2_1⟩, h1_3⟩
  have lt12_2 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 2) x := sig5_lt_of_true z h12_2
  have lt2_1 : (Alg).act (num (Alg) z 2) x < (Alg).act (num (Alg) z 1) x := sig5_lt_of_true z h2_1
  have lt1_3 : (Alg).act (num (Alg) z 1) x < (Alg).act (num (Alg) z 3) x := sig5_lt_of_true z h1_3
  have hlt3 := hlt_three_of_12_lt_3 z hhi (lt12_2.trans (lt2_1.trans lt1_3))
  have h12lt5 : (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 := by simpa [sig, output] using h12l
  have h2lt5 : (Alg).act (num (Alg) z 2) x < gamma (Alg) z 5 := by simpa [sig, output] using h2l
  have h1lt5 : (Alg).act (num (Alg) z 1) x < gamma (Alg) z 5 := by simpa [sig, output] using h1l
  have h3lt5 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by simpa [sig, output] using h3l
  let u : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => (Alg).act (num (Alg) z 12) x
    | 1 => (Alg).act (num (Alg) z 2) x
    | 2 => (Alg).act (num (Alg) z 1) x
    | _ => (Alg).act (num (Alg) z 3) x
  refine sig_eight_eq_liftR5_8 z hlo hhi 4 (by omega) ![0, 3, 1, 2]
    (fun i => by fin_cases i <;> decide) false u ?_ ?_ ?_ rfl rfl rfl rfl ?_
  · intro i j hij hj
    have hi : i < 4 := by omega
    interval_cases i <;> interval_cases j <;> simp only [u]
    · exact lt12_2
    · exact lt12_2.trans lt2_1
    · exact lt12_2.trans (lt2_1.trans lt1_3)
    · exact lt2_1
    · exact lt2_1.trans lt1_3
    · exact lt1_3
  · intro i hi; interval_cases i <;> assumption
  · intro i hi; interval_cases i <;> assumption
  · simp only [Bool.false_eq_true, ite_false]; intro i hi; interval_cases i
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inl rfl) h12lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inr (.inl rfl))) h2lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inr (.inr rfl))) h1lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inl rfl)) h3lt5

private theorem sig_eight_of_R5e (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z) (hp : isR5ePat (sig z 5 x) = true) :
    sig z 8 x = sigOfRank 8 rk8_R5e := by
  obtain ⟨hb12, hb3, hb2, hb1⟩ := act_num_base_gamma_two z
  have hge12 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 12) x :=
    hb12 ▸ ((Alg).act_strictMono (num (Alg) z 12)).monotone hlo
  have hge3 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 3) x :=
    hb3 ▸ ((Alg).act_strictMono (num (Alg) z 3)).monotone hlo
  have hge2 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 2) x :=
    hb2 ▸ ((Alg).act_strictMono (num (Alg) z 2)).monotone hlo
  have hge1 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 1) x :=
    hb1 ▸ ((Alg).act_strictMono (num (Alg) z 1)).monotone hlo
  simp only [isR5ePat, Bool.and_eq_true] at hp
  rcases hp with ⟨⟨⟨⟨⟨⟨⟨_, h12l⟩, h3l⟩, h2l⟩, h1l⟩, h12_3⟩, h3_2⟩, h2_1⟩
  have lt12_3 : (Alg).act (num (Alg) z 12) x < (Alg).act (num (Alg) z 3) x := sig5_lt_of_true z h12_3
  have lt3_2 : (Alg).act (num (Alg) z 3) x < (Alg).act (num (Alg) z 2) x := sig5_lt_of_true z h3_2
  have lt2_1 : (Alg).act (num (Alg) z 2) x < (Alg).act (num (Alg) z 1) x := sig5_lt_of_true z h2_1
  have hlt3 := hlt_three_of_12_lt_3 z hhi lt12_3
  have h12lt5 : (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 := by simpa [sig, output] using h12l
  have h3lt5 : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 := by simpa [sig, output] using h3l
  have h2lt5 : (Alg).act (num (Alg) z 2) x < gamma (Alg) z 5 := by simpa [sig, output] using h2l
  have h1lt5 : (Alg).act (num (Alg) z 1) x < gamma (Alg) z 5 := by simpa [sig, output] using h1l
  let u : ℕ → Set.Iio o := fun i =>
    match i with
    | 0 => (Alg).act (num (Alg) z 12) x
    | 1 => (Alg).act (num (Alg) z 3) x
    | 2 => (Alg).act (num (Alg) z 2) x
    | _ => (Alg).act (num (Alg) z 1) x
  refine sig_eight_eq_liftR5_8 z hlo hhi 4 (by omega) ![0, 1, 2, 3]
    (fun i => by fin_cases i <;> decide) false u ?_ ?_ ?_ rfl rfl rfl rfl ?_
  · intro i j hij hj
    have hi : i < 4 := by omega
    interval_cases i <;> interval_cases j <;> simp only [u]
    · exact lt12_3
    · exact lt12_3.trans lt3_2
    · exact lt12_3.trans (lt3_2.trans lt2_1)
    · exact lt3_2
    · exact lt3_2.trans lt2_1
    · exact lt2_1
  · intro i hi; interval_cases i <;> assumption
  · intro i hi; interval_cases i <;> assumption
  · simp only [Bool.false_eq_true, ite_false]; intro i hi; interval_cases i
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inl rfl) h12lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inl rfl)) h3lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inr (.inl rfl))) h2lt5
    · exact act_num_48_lt_fifteen_of_lt_three z hhi hlt3 (.inr (.inr (.inr rfl))) h1lt5

private theorem sig_eight_of_pat (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (Alg) z 2 ≤ x) (hhi : x < sigma z) :
    (isR5aPat (sig z 5 x) = true → sig z 8 x = sigOfRank 8 rk8_R5a) ∧
    (isR5bPat (sig z 5 x) = true → sig z 8 x = sigOfRank 8 rk8_R5b) ∧
    (isR5cPat (sig z 5 x) = true → sig z 8 x = sigOfRank 8 rk8_R5c) ∧
    (isR5dPat (sig z 5 x) = true → sig z 8 x = sigOfRank 8 rk8_R5d) ∧
    (isR5ePat (sig z 5 x) = true → sig z 8 x = sigOfRank 8 rk8_R5e) :=
  ⟨sig_eight_of_R5a z hlo hhi, sig_eight_of_R5b z hlo hhi, sig_eight_of_R5c z hlo hhi,
   sig_eight_of_R5d z hlo hhi, sig_eight_of_R5e z hlo hhi⟩

/-- The stage-`n` signature atlas restricted to the `[γ 2, sigma z)` (`R5a..R5e`) band. -/
def R5BandAtlas {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) (n : ℕ) :
    Set (Signature n) :=
  {s | ∃ x : Set.Iio o, gamma (universeAlgebra ho) z 2 ≤ x ∧ x < sigma z ∧ sig z n x = s}

/-- **Exact Stage-8 `[γ 2, σ)` Band Classification**:
    `R5BandAtlas z 8` is unconditionally the 5-element canonical set `canonicalR5Atlas8`. -/
theorem r5BandAtlas_eight_eq_canonical (z : Self ho) :
    R5BandAtlas z 8 = (canonicalR5Atlas8 : Set (Signature 8)) := by
  ext s
  simp only [R5BandAtlas, Set.mem_setOf_eq, canonicalR5Atlas8, Finset.coe_insert,
    Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hlo, hhi, rfl⟩
    have hmem5 : sig z 5 x ∈ canonicalAtlas5 := by
      have h5 : sig z 5 x ∈ GeminiRecoverUnrelatedMovers2.Atlas z 5 := ⟨x, rfl⟩
      rw [GeminiRecoverUnrelatedMovers2.atlas_eq_canonical5 z] at h5
      exact h5
    have hcases := canonicalAtlas5_r5_exhaust (sig z 5 x) hmem5 (isR5Sig5_of_band z hlo hhi)
    obtain ⟨ha, hb, hc, hd, he⟩ := sig_eight_of_pat z hlo hhi
    rcases hcases with h | h | h | h | h
    · exact Or.inl (ha h)
    · exact Or.inr (Or.inl (hb h))
    · exact Or.inr (Or.inr (Or.inl (hc h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hd h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (he h))))
  · obtain ⟨sa, hsa, hpa⟩ := canonicalAtlas5_wit_a
    obtain ⟨sb, hsb, hpb⟩ := canonicalAtlas5_wit_b
    obtain ⟨sc, hsc, hpc⟩ := canonicalAtlas5_wit_c
    obtain ⟨sd, hsd, hpd⟩ := canonicalAtlas5_wit_d
    obtain ⟨se, hse, hpe⟩ := canonicalAtlas5_wit_e
    have extract : ∀ s5 ∈ canonicalAtlas5, isR5Sig5 s5 = true →
        ∃ x : Set.Iio o, gamma (Alg) z 2 ≤ x ∧ x < sigma z ∧ sig z 5 x = s5 := by
      intro s5 hs5 hr5
      have hmem : s5 ∈ GeminiRecoverUnrelatedMovers2.Atlas z 5 := by
        rw [GeminiRecoverUnrelatedMovers2.atlas_eq_canonical5 z]; exact hs5
      obtain ⟨x, hx⟩ := hmem
      obtain ⟨hlo, hhi⟩ := band_of_isR5Sig5 z (hx.symm ▸ hr5)
      exact ⟨x, hlo, hhi, hx⟩
    rintro (rfl | rfl | rfl | rfl | rfl)
    · have hr5 : isR5Sig5 sa = true := by simp only [isR5aPat, Bool.and_eq_true] at hpa; exact hpa.1.1.1.1.1.1.1.1.1.1
      obtain ⟨x, hlo, hhi, hx⟩ := extract sa hsa hr5
      exact ⟨x, hlo, hhi, (sig_eight_of_pat z hlo hhi).1 (hx.symm ▸ hpa)⟩
    · have hr5 : isR5Sig5 sb = true := by simp only [isR5bPat, Bool.and_eq_true] at hpb; exact hpb.1.1.1.1.1.1.1.1
      obtain ⟨x, hlo, hhi, hx⟩ := extract sb hsb hr5
      exact ⟨x, hlo, hhi, (sig_eight_of_pat z hlo hhi).2.1 (hx.symm ▸ hpb)⟩
    · have hr5 : isR5Sig5 sc = true := by simp only [isR5cPat, Bool.and_eq_true] at hpc; exact hpc.1.1.1.1.1.1.1.1
      obtain ⟨x, hlo, hhi, hx⟩ := extract sc hsc hr5
      exact ⟨x, hlo, hhi, (sig_eight_of_pat z hlo hhi).2.2.1 (hx.symm ▸ hpc)⟩
    · have hr5 : isR5Sig5 sd = true := by simp only [isR5dPat, Bool.and_eq_true] at hpd; exact hpd.1.1.1.1.1.1.1
      obtain ⟨x, hlo, hhi, hx⟩ := extract sd hsd hr5
      exact ⟨x, hlo, hhi, (sig_eight_of_pat z hlo hhi).2.2.2.1 (hx.symm ▸ hpd)⟩
    · have hr5 : isR5Sig5 se = true := by simp only [isR5ePat, Bool.and_eq_true] at hpe; exact hpe.1.1.1.1.1.1.1
      obtain ⟨x, hlo, hhi, hx⟩ := extract se hse hr5
      exact ⟨x, hlo, hhi, (sig_eight_of_pat z hlo hhi).2.2.2.2 (hx.symm ▸ hpe)⟩

/-- **Unconditional Cross-Rank Stage-8 `[γ 2, σ)` Band Atlas Invariance**:
    for any two limit ordinals `o, o'` (across arbitrary universes `u, v`) and any two strong
    movers `z : Self ho`, `z' : Self ho'`, `R5BandAtlas z 8 = R5BandAtlas z' 8`. -/
theorem r5BandAtlas_eight_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    R5BandAtlas z 8 = R5BandAtlas z' 8 := by
  rw [r5BandAtlas_eight_eq_canonical z, r5BandAtlas_eight_eq_canonical z']

/-- **No Stage-8 Separating Point in `[γ 2, σ)`**:
    if `sig z 8 x ∉ Atlas z' 8`, then `x` cannot lie in `[γ 2, sigma z)`. -/
theorem not_separating_in_R5_stage_eight {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hx : sig z 8 x ∉ Atlas z' 8) :
    ¬ (gamma (universeAlgebra ho) z 2 ≤ x ∧ x < sigma z) := by
  rintro ⟨hlo, hhi⟩
  have hmem : sig z 8 x ∈ R5BandAtlas z 8 := ⟨x, hlo, hhi, rfl⟩
  rw [r5BandAtlas_eight_eq z z'] at hmem
  obtain ⟨y, _, _, hy⟩ := hmem
  exact hx ⟨y, hy⟩

end R5BandEight

#print axioms canonicalR5Atlas8_card
#print axioms r5BandAtlas_eight_eq_canonical
#print axioms r5BandAtlas_eight_eq
#print axioms not_separating_in_R5_stage_eight

end LogicUnity.CrossRepo.GeminiRecoverR5BandEight
