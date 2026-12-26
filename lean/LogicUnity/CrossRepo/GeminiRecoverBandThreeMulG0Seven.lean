import LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers2
import LogicUnity.CrossRepo.GeminiRecoverTowerMonoid

/-!
# RECOVER: Unconditional Stage-7 `[γ 3, γ 3 * γ 0)` Atlas Lifting and Rigidity (Row 12)

Proves a general stage-5-to-stage-7 lifting law on the entire interval `[γ 3, γ 3 * γ 0)`
inside the stage-7 band `[γ 3, μ₄)` for any strong mover `z : Self ho` at any limit rank `o`,
generalizing and completing the unfinished `[γ 3, γ 3 + γ 3)` draft `GeminiRecoverBandThreeFourSeven`:

1. **Exact Stage-7 Multiplicative-Additive Shifting Law (`sig_seven_mul_add_gamma_three`)**:
   Every `x ∈ [γ 3, γ 3 * γ 0)` decomposes uniquely via ordinal division as `x = γ 3 * α + u`
   with `0 < α < γ 0` and `u < γ 3`. Because `γ 0 ≤ crit (num z m)` for all `m ≥ 1`, every
   numeral fixes `α`, and by `act_add` and `GeminiRecoverTowerMonoid.act_mul` the 31 live codes
   at `γ 3` in the pure-kernel verified table `A_7` (`N = 128`) partition into four disjoint
   ordinal layers:
   - Layer 0 (`[γ 3, γ 4)`): `{16, 32, 48, 64, 80, 96, 112, 128}`, all fixing `γ 3 * α + u`.
   - Layer 1 (`[γ 4, γ 5)`): `{4, 36, 68, 100} ↦ γ 4 * α + 4(u)` and `{8, 40, 72, 104} ↦ γ 4 * α + 8(u)`.
   - Layer 2 (`[γ 5, γ 6)`): `{20, 84} ↦ γ 5 * α + 4(u)`, `{24, 88} ↦ γ 5 * α + 8(u)`,
     `{12, 76} ↦ γ 5 * α + 12(u)`, and `{3, 67} ↦ γ 5 * α + 3(u)`.
   - Layer 3 (`[γ 6, γ 7)`): `{52, 56, 44, 35, 28, 19, 2}`, mapping to `γ 6 * α + off(u)` with
     `52 ↦ 4(u)`, `56 ↦ 8(u)`, `44 ↦ 12(u)`, `35 ↦ 3(u)`, `28 ↦ 16(12(u))`,
     `19 ↦ 16(3(u))`, `2 ↦ 2(u)`.
   All other 97 codes in `1..128` send `γ 3 * α + u` to `≥ γ 7`.
   Consequently, `sig z 7 (mulAddG3 z α hα u hu) = liftBand3From5 (sig z 5 u)` for an explicit
   mover- and rank-independent function `liftBand3From5 : Signature 5 → Signature 7`.

2. **Unconditional Cross-Rank Invariance (`band3MulG0Atlas_seven_eq`)**:
   `Band3MulG0Atlas z = ↑canonicalBand3LowAtlas7` for every limit ordinal `o` and strong mover
   `z : Self ho`. Hence for any two limit ordinals `o, o'` and any two strong movers
   `z : Self ho`, `z' : Self ho'`, `Band3MulG0Atlas z = Band3MulG0Atlas z'`, and no stage-7
   separating point `x` (`sig z 7 x ∉ Atlas z' 7`) lies in `[γ z 3, γ z 3 * γ z 0)`.
   The remaining open sub-band of stage 7 is `[γ z 3 * γ z 0, μ₄)`.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 2048

namespace LogicUnity.CrossRepo.GeminiRecoverBandThreeMulG0Seven

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables
open RealizeAbstractRestriction
open AppDyadicCritical hiding sig
open GeminiRecoverUnrelatedMovers2
open scoped Classical

universe u v

/-! ## Section 1. Kernel-Verified Table `A_7` (`N = 128`) -/

section TableCheck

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

private def a7Tbl : BTree (ℕ × BTree ℕ) :=
  (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 80 L (N 112 L L))) (N 72 (N 0 L (N 104 L L)) (N 88 L (N 120 L L)))) (N 68 (N 0 (N 0 L (N 100 L L)) (N 84 L (N 116 L L))) (N 76 (N 0 L (N 108 L L)) (N 92 L (N 124 L L))))) (N 66 (N 0 (N 0 (N 0 L (N 98 L L)) (N 82 L (N 114 L L))) (N 74 (N 0 L (N 106 L L)) (N 90 L (N 122 L L)))) (N 70 (N 0 (N 0 L (N 102 L L)) (N 86 L (N 118 L L))) (N 78 (N 0 L (N 110 L L)) (N 94 L (N 126 L L)))))) (N 65 (N 0 (N 0 (N 0 (N 0 L (N 97 L L)) (N 81 L (N 113 L L))) (N 73 (N 0 L (N 105 L L)) (N 89 L (N 121 L L)))) (N 69 (N 0 (N 0 L (N 101 L L)) (N 85 L (N 117 L L))) (N 77 (N 0 L (N 109 L L)) (N 93 L (N 125 L L))))) (N 67 (N 0 (N 0 (N 0 L (N 99 L L)) (N 83 L (N 115 L L))) (N 75 (N 0 L (N 107 L L)) (N 91 L (N 123 L L)))) (N 71 (N 0 (N 0 L (N 103 L L)) (N 87 L (N 119 L L))) (N 79 (N 0 L (N 111 L L)) (N 95 L (N 127 L L)))))))) L L)) (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 48 L (N 112 L L))) (N 40 (N 0 L (N 104 L L)) (N 56 L (N 120 L L)))) (N 36 (N 0 (N 0 L (N 100 L L)) (N 52 L (N 116 L L))) (N 44 (N 0 L (N 108 L L)) (N 60 L (N 124 L L))))) (N 34 (N 0 (N 0 (N 0 L (N 98 L L)) (N 50 L (N 114 L L))) (N 42 (N 0 L (N 106 L L)) (N 58 L (N 122 L L)))) (N 38 (N 0 (N 0 L (N 102 L L)) (N 54 L (N 118 L L))) (N 46 (N 0 L (N 110 L L)) (N 62 L (N 126 L L)))))) (N 33 (N 0 (N 0 (N 0 (N 0 L (N 97 L L)) (N 49 L (N 113 L L))) (N 41 (N 0 L (N 105 L L)) (N 57 L (N 121 L L)))) (N 37 (N 0 (N 0 L (N 101 L L)) (N 53 L (N 117 L L))) (N 45 (N 0 L (N 109 L L)) (N 61 L (N 125 L L))))) (N 35 (N 0 (N 0 (N 0 L (N 99 L L)) (N 51 L (N 115 L L))) (N 43 (N 0 L (N 107 L L)) (N 59 L (N 123 L L)))) (N 39 (N 0 (N 0 L (N 103 L L)) (N 55 L (N 119 L L))) (N 47 (N 0 L (N 111 L L)) (N 63 L (N 127 L L)))))))) L (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 104 L (N 120 L L))) (N 100 (N 0 L (N 116 L L)) (N 108 L (N 124 L L)))) (N 98 (N 0 (N 0 L (N 114 L L)) (N 106 L (N 122 L L))) (N 102 (N 0 L (N 118 L L)) (N 110 L (N 126 L L))))) (N 97 (N 0 (N 0 (N 0 L (N 113 L L)) (N 105 L (N 121 L L))) (N 101 (N 0 L (N 117 L L)) (N 109 L (N 125 L L)))) (N 99 (N 0 (N 0 L (N 115 L L)) (N 107 L (N 123 L L))) (N 103 (N 0 L (N 119 L L)) (N 111 L (N 127 L L))))))) L L))) (N (64, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 32 L (N 96 L L))) (N 24 (N 0 L (N 88 L L)) (N 56 L (N 120 L L)))) (N 20 (N 0 (N 0 L (N 84 L L)) (N 52 L (N 116 L L))) (N 28 (N 0 L (N 92 L L)) (N 60 L (N 124 L L))))) (N 18 (N 0 (N 0 (N 0 L (N 82 L L)) (N 50 L (N 114 L L))) (N 26 (N 0 L (N 90 L L)) (N 58 L (N 122 L L)))) (N 22 (N 0 (N 0 L (N 86 L L)) (N 54 L (N 118 L L))) (N 30 (N 0 L (N 94 L L)) (N 62 L (N 126 L L)))))) (N 17 (N 0 (N 0 (N 0 (N 0 L (N 81 L L)) (N 49 L (N 113 L L))) (N 25 (N 0 L (N 89 L L)) (N 57 L (N 121 L L)))) (N 21 (N 0 (N 0 L (N 85 L L)) (N 53 L (N 117 L L))) (N 29 (N 0 L (N 93 L L)) (N 61 L (N 125 L L))))) (N 19 (N 0 (N 0 (N 0 L (N 83 L L)) (N 51 L (N 115 L L))) (N 27 (N 0 L (N 91 L L)) (N 59 L (N 123 L L)))) (N 23 (N 0 (N 0 L (N 87 L L)) (N 55 L (N 119 L L))) (N 31 (N 0 L (N 95 L L)) (N 63 L (N 127 L L)))))))) (N (0, L) L (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 88 L (N 120 L L))) (N 84 (N 0 L (N 116 L L)) (N 92 L (N 124 L L)))) (N 82 (N 0 (N 0 L (N 114 L L)) (N 90 L (N 122 L L))) (N 86 (N 0 L (N 118 L L)) (N 94 L (N 126 L L))))) (N 81 (N 0 (N 0 (N 0 L (N 113 L L)) (N 89 L (N 121 L L))) (N 85 (N 0 L (N 117 L L)) (N 93 L (N 125 L L)))) (N 83 (N 0 (N 0 L (N 115 L L)) (N 91 L (N 123 L L))) (N 87 (N 0 L (N 119 L L)) (N 95 L (N 127 L L))))))) L L)) (N (32, (N 0 (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 56 L (N 120 L L))) (N 52 (N 0 L (N 116 L L)) (N 60 L (N 124 L L)))) (N 50 (N 0 (N 0 L (N 114 L L)) (N 58 L (N 122 L L))) (N 54 (N 0 L (N 118 L L)) (N 62 L (N 126 L L))))) (N 49 (N 0 (N 0 (N 0 L (N 113 L L)) (N 57 L (N 121 L L))) (N 53 (N 0 L (N 117 L L)) (N 61 L (N 125 L L)))) (N 51 (N 0 (N 0 L (N 115 L L)) (N 59 L (N 123 L L))) (N 55 (N 0 L (N 119 L L)) (N 63 L (N 127 L L))))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 116 L (N 124 L L))) (N 114 (N 0 L (N 122 L L)) (N 118 L (N 126 L L)))) (N 113 (N 0 (N 0 L (N 121 L L)) (N 117 L (N 125 L L))) (N 115 (N 0 L (N 123 L L)) (N 119 L (N 127 L L)))))) L L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 12 L (N 124 L L))) (N 10 (N 0 L (N 122 L L)) (N 110 L (N 126 L L)))) (N 9 (N 0 (N 0 L (N 121 L L)) (N 109 L (N 125 L L))) (N 11 (N 0 L (N 123 L L)) (N 111 L (N 127 L L)))))) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 76 L (N 124 L L))) (N 74 (N 0 L (N 122 L L)) (N 110 L (N 126 L L)))) (N 73 (N 0 (N 0 L (N 121 L L)) (N 109 L (N 125 L L))) (N 75 (N 0 L (N 123 L L)) (N 111 L (N 127 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 44 L (N 124 L L))) (N 42 (N 0 L (N 122 L L)) (N 110 L (N 126 L L)))) (N 41 (N 0 (N 0 L (N 121 L L)) (N 109 L (N 125 L L))) (N 43 (N 0 L (N 123 L L)) (N 111 L (N 127 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 108 L (N 124 L L))) (N 106 (N 0 L (N 122 L L)) (N 110 L (N 126 L L)))) (N 105 (N 0 (N 0 L (N 121 L L)) (N 109 L (N 125 L L))) (N 107 (N 0 L (N 123 L L)) (N 111 L (N 127 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 28 L (N 124 L L))) (N 26 (N 0 L (N 122 L L)) (N 94 L (N 126 L L)))) (N 25 (N 0 (N 0 L (N 121 L L)) (N 93 L (N 125 L L))) (N 27 (N 0 L (N 123 L L)) (N 95 L (N 127 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 92 L (N 124 L L))) (N 90 (N 0 L (N 122 L L)) (N 94 L (N 126 L L)))) (N 89 (N 0 (N 0 L (N 121 L L)) (N 93 L (N 125 L L))) (N 91 (N 0 L (N 123 L L)) (N 95 L (N 127 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 60 L (N 124 L L))) (N 58 (N 0 L (N 122 L L)) (N 62 L (N 126 L L)))) (N 57 (N 0 (N 0 L (N 121 L L)) (N 61 L (N 125 L L))) (N 59 (N 0 L (N 123 L L)) (N 63 L (N 127 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 122 L (N 126 L L))) (N 121 (N 0 L (N 125 L L)) (N 123 L (N 127 L L))))) L L))))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 8 L (N 120 L L))) (N 6 (N 0 L (N 118 L L)) (N 110 L (N 126 L L)))) (N 5 (N 0 (N 0 L (N 117 L L)) (N 109 L (N 125 L L))) (N 7 (N 0 L (N 119 L L)) (N 111 L (N 127 L L)))))) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 72 L (N 120 L L))) (N 70 (N 0 L (N 118 L L)) (N 110 L (N 126 L L)))) (N 69 (N 0 (N 0 L (N 117 L L)) (N 109 L (N 125 L L))) (N 71 (N 0 L (N 119 L L)) (N 111 L (N 127 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 40 L (N 120 L L))) (N 38 (N 0 L (N 118 L L)) (N 110 L (N 126 L L)))) (N 37 (N 0 (N 0 L (N 117 L L)) (N 109 L (N 125 L L))) (N 39 (N 0 L (N 119 L L)) (N 111 L (N 127 L L)))))) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 104 L (N 120 L L))) (N 102 (N 0 L (N 118 L L)) (N 110 L (N 126 L L)))) (N 101 (N 0 (N 0 L (N 117 L L)) (N 109 L (N 125 L L))) (N 103 (N 0 L (N 119 L L)) (N 111 L (N 127 L L)))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 24 L (N 120 L L))) (N 22 (N 0 L (N 118 L L)) (N 94 L (N 126 L L)))) (N 21 (N 0 (N 0 L (N 117 L L)) (N 93 L (N 125 L L))) (N 23 (N 0 L (N 119 L L)) (N 95 L (N 127 L L)))))) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 88 L (N 120 L L))) (N 86 (N 0 L (N 118 L L)) (N 94 L (N 126 L L)))) (N 85 (N 0 (N 0 L (N 117 L L)) (N 93 L (N 125 L L))) (N 87 (N 0 L (N 119 L L)) (N 95 L (N 127 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 56 L (N 120 L L))) (N 54 (N 0 L (N 118 L L)) (N 62 L (N 126 L L)))) (N 53 (N 0 (N 0 L (N 117 L L)) (N 61 L (N 125 L L))) (N 55 (N 0 L (N 119 L L)) (N 63 L (N 127 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 118 L (N 126 L L))) (N 117 (N 0 L (N 125 L L)) (N 119 L (N 127 L L))))) L L)))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 80 L (N 112 L L))) (N 14 (N 0 L (N 110 L L)) (N 94 L (N 126 L L)))) (N 13 (N 0 (N 0 L (N 109 L L)) (N 93 L (N 125 L L))) (N 15 (N 0 L (N 111 L L)) (N 95 L (N 127 L L)))))) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 80 L (N 112 L L))) (N 78 (N 0 L (N 110 L L)) (N 94 L (N 126 L L)))) (N 77 (N 0 (N 0 L (N 109 L L)) (N 93 L (N 125 L L))) (N 79 (N 0 L (N 111 L L)) (N 95 L (N 127 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 48 L (N 112 L L))) (N 46 (N 0 L (N 110 L L)) (N 62 L (N 126 L L)))) (N 45 (N 0 (N 0 L (N 109 L L)) (N 61 L (N 125 L L))) (N 47 (N 0 L (N 111 L L)) (N 63 L (N 127 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 110 L (N 126 L L))) (N 109 (N 0 L (N 125 L L)) (N 111 L (N 127 L L))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 32 L (N 96 L L))) (N 30 (N 0 L (N 94 L L)) (N 62 L (N 126 L L)))) (N 29 (N 0 (N 0 L (N 93 L L)) (N 61 L (N 125 L L))) (N 31 (N 0 L (N 95 L L)) (N 63 L (N 127 L L)))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 94 L (N 126 L L))) (N 93 (N 0 L (N 125 L L)) (N 95 L (N 127 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 62 L (N 126 L L))) (N 61 (N 0 L (N 125 L L)) (N 63 L (N 127 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 126 L L)) (N 125 L (N 127 L L)))) L L)))))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 48 L (N 112 L L))) (N 12 (N 0 L (N 76 L L)) (N 60 L (N 124 L L)))) (N 3 (N 0 (N 0 L (N 67 L L)) (N 51 L (N 115 L L))) (N 15 (N 0 L (N 79 L L)) (N 63 L (N 127 L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 76 L (N 124 L L))) (N 67 (N 0 L (N 115 L L)) (N 79 L (N 127 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 44 L (N 124 L L))) (N 35 (N 0 L (N 115 L L)) (N 47 L (N 127 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 108 L (N 124 L L))) (N 99 (N 0 L (N 115 L L)) (N 111 L (N 127 L L))))) L L))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 28 L (N 124 L L))) (N 19 (N 0 L (N 115 L L)) (N 31 L (N 127 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 92 L (N 124 L L))) (N 83 (N 0 L (N 115 L L)) (N 95 L (N 127 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 60 L (N 124 L L))) (N 51 (N 0 L (N 115 L L)) (N 63 L (N 127 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 115 L (N 127 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 11 L (N 127 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 75 L (N 127 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 43 L (N 127 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 107 L (N 127 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 27 L (N 127 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 91 L (N 127 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 59 L (N 127 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 123 L (N 127 L L)))) L L))))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 7 L (N 127 L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 71 L (N 127 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 39 L (N 127 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 103 L (N 127 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 23 L (N 127 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 87 L (N 127 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 55 L (N 127 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 119 L (N 127 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 15 L (N 127 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 79 L (N 127 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 47 L (N 127 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 111 L (N 127 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 31 L (N 127 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 95 L (N 127 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 63 L (N 127 L L)))) L (N (2, (N 0 (N 0 L (N 128 L L)) (N 127 L L))) L L))))))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 12 L (N 124 L L))) (N 2 (N 0 L (N 114 L L)) (N 14 L (N 126 L L))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 76 L (N 124 L L))) (N 66 (N 0 L (N 114 L L)) (N 78 L (N 126 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 44 L (N 124 L L))) (N 34 (N 0 L (N 114 L L)) (N 46 L (N 126 L L))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 108 L (N 124 L L))) (N 98 (N 0 L (N 114 L L)) (N 110 L (N 126 L L))))) L L))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 28 L (N 124 L L))) (N 18 (N 0 L (N 114 L L)) (N 30 L (N 126 L L))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 92 L (N 124 L L))) (N 82 (N 0 L (N 114 L L)) (N 94 L (N 126 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 60 L (N 124 L L))) (N 50 (N 0 L (N 114 L L)) (N 62 L (N 126 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 114 L (N 126 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 10 L (N 126 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 74 L (N 126 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 42 L (N 126 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 106 L (N 126 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 26 L (N 126 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 90 L (N 126 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 58 L (N 126 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 124 L L)) (N 122 L (N 126 L L)))) L L))))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 6 L (N 126 L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 70 L (N 126 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 38 L (N 126 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 102 L (N 126 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 22 L (N 126 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 86 L (N 126 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 54 L (N 126 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 118 L (N 126 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 14 L (N 126 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 78 L (N 126 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 46 L (N 126 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 110 L (N 126 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 30 L (N 126 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 94 L (N 126 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 62 L (N 126 L L)))) L (N (2, (N 0 (N 0 L (N 128 L L)) (N 126 L L))) L L)))))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 80 L (N 112 L L))) (N 8 (N 0 L (N 104 L L)) (N 88 L (N 120 L L)))) (N 4 (N 0 (N 0 L (N 100 L L)) (N 84 L (N 116 L L))) (N 12 (N 0 L (N 108 L L)) (N 92 L (N 124 L L)))))) (N (0, L) (N (0, L) (N (0, L) (N (0, L) L (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 80 L (N 112 L L))) (N 72 (N 0 L (N 104 L L)) (N 88 L (N 120 L L)))) (N 68 (N 0 (N 0 L (N 100 L L)) (N 84 L (N 116 L L))) (N 76 (N 0 L (N 108 L L)) (N 92 L (N 124 L L)))))) L L)) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 48 L (N 112 L L))) (N 40 (N 0 L (N 104 L L)) (N 56 L (N 120 L L)))) (N 36 (N 0 (N 0 L (N 100 L L)) (N 52 L (N 116 L L))) (N 44 (N 0 L (N 108 L L)) (N 60 L (N 124 L L)))))) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 104 L (N 120 L L))) (N 100 (N 0 L (N 116 L L)) (N 108 L (N 124 L L))))) L L))) (N (16, (N 0 (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 32 L (N 96 L L))) (N 24 (N 0 L (N 88 L L)) (N 56 L (N 120 L L)))) (N 20 (N 0 (N 0 L (N 84 L L)) (N 52 L (N 116 L L))) (N 28 (N 0 L (N 92 L L)) (N 60 L (N 124 L L)))))) (N (0, L) L (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 88 L (N 120 L L))) (N 84 (N 0 L (N 116 L L)) (N 92 L (N 124 L L))))) L L)) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 56 L (N 120 L L))) (N 52 (N 0 L (N 116 L L)) (N 60 L (N 124 L L))))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 120 L L)) (N 116 L (N 124 L L)))) L L)))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 12 L (N 124 L L)))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 76 L (N 124 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 44 L (N 124 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 108 L (N 124 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 28 L (N 124 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 92 L (N 124 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 60 L (N 124 L L)))) L (N (2, (N 0 (N 0 L (N 128 L L)) (N 124 L L))) L L))))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 8 L (N 120 L L)))) (N (0, L) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 72 L (N 120 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 40 L (N 120 L L)))) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 112 L L)) (N 104 L (N 120 L L)))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 24 L (N 120 L L)))) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 88 L (N 120 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 56 L (N 120 L L)))) L (N (2, (N 0 (N 0 L (N 128 L L)) (N 120 L L))) L L)))) (N (8, (N 0 (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 32 L (N 96 L L))) (N 16 (N 0 L (N 80 L L)) (N 48 L (N 112 L L))))) (N (0, L) (N (0, L) L (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 96 L L)) (N 80 L (N 112 L L)))) L L)) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 48 L (N 112 L L)))) L (N (2, (N 0 (N 0 L (N 128 L L)) (N 112 L L))) L L))) (N (4, (N 0 (N 0 (N 0 L (N 128 L L)) (N 64 L L)) (N 32 L (N 96 L L)))) (N (0, L) L (N (2, (N 0 (N 0 L (N 128 L L)) (N 96 L L))) L L)) (N (2, (N 0 (N 0 L (N 128 L L)) (N 64 L L))) L (N (1, (N 0 L (N 128 L L))) L L))))))))



private theorem a7_table_ok : checkTable 128 1 a7Tbl = true := by decide

private theorem value128_eq {a b : ℕ} (ha1 : 1 ≤ a) (ha2 : a ≤ 128) (hb1 : 1 ≤ b) (hb2 : b ≤ 128) :
    value 128 a b = tblLookup 128 a7Tbl a b :=
  checkTable_spec (by decide) (by decide) a7_table_ok a b ha1 ha2 hb1 hb2

end TableCheck

/-! ## Section 2. Local Congruence below `γ 7`, Critical Shifts, and `addG3` Lifting -/

section LiftingLaws

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

private theorem gamma_lt (z : Self ho) {i j : ℕ} (h : i < j) :
    gamma (Alg) z i < gamma (Alg) z j :=
  RealizeAbstractTables.strict (Alg) z h

private theorem eq_of_match_lt {α : Type*} [LinearOrder α] {γ u v : α}
    (h : RealizeAbstractRestriction.MatchAt γ u v) (hu : u < γ) : v = u :=
  (h (.inl hu.le)).symm

private theorem crit_num_2 (z : Self ho) : (Alg).crit (num (Alg) z 2) = gamma (Alg) z 1 := rfl
private theorem crit_num_4 (z : Self ho) : (Alg).crit (num (Alg) z 4) = gamma (Alg) z 2 := rfl
private theorem crit_num_8 (z : Self ho) : (Alg).crit (num (Alg) z 8) = gamma (Alg) z 3 := rfl
private theorem crit_num_16 (z : Self ho) : (Alg).crit (num (Alg) z 16) = gamma (Alg) z 4 := rfl
private theorem crit_num_32 (z : Self ho) : (Alg).crit (num (Alg) z 32) = gamma (Alg) z 5 := rfl
private theorem crit_num_64 (z : Self ho) : (Alg).crit (num (Alg) z 64) = gamma (Alg) z 6 := rfl
private theorem crit_num_128 (z : Self ho) : (Alg).crit (num (Alg) z 128) = gamma (Alg) z 7 := rfl

private theorem agree_mul_below_seven (z : Self ho) {γ : Set.Iio o} (hγ : γ < gamma (Alg) z 7)
    {a b c : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 128) (hb : 1 ≤ b) (hb' : b ≤ 128)
    (heq : tblLookup 128 a7Tbl a b = c) :
    RealizeAbstractRestriction.Agree (Alg) γ
      ((Alg).app (num (Alg) z a) (num (Alg) z b)) (num (Alg) z c) := by
  have hval : value 128 a b = c := (value128_eq ha ha' hb hb').trans heq
  rw [← hval]
  exact RealizeAbstractTables.table_mul (Alg) z 128 (by rwa [crit_num_128]) a b ha ha' hb hb'

private theorem eq_of_app_lt_seven (z : Self ho) {a b c : ℕ}
    (ha : 1 ≤ a) (ha' : a ≤ 128) (hb : 1 ≤ b) (hb' : b ≤ 128)
    (heq : tblLookup 128 a7Tbl a b = c) {x : Set.Iio o}
    (hx : x < (Alg).crit (num (Alg) z a))
    (hlt : (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) < gamma (Alg) z 7) :
    (Alg).act (num (Alg) z c) x = (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) := by
  have hact := (agree_mul_below_seven z hlt ha ha' hb hb' heq).act x
  have hfix : (Alg).act (num (Alg) z a) x = x := (Alg).crit_fix (num (Alg) z a) x hx
  have hlhs : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x =
      (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) := by
    conv_lhs => rw [← hfix]
    exact (Alg).act_app _ _ x
  rw [hlhs] at hact
  exact (hact (.inl le_rfl)).symm

private theorem eq_of_rhs_lt_seven (z : Self ho) {a b c : ℕ}
    (ha : 1 ≤ a) (ha' : a ≤ 128) (hb : 1 ≤ b) (hb' : b ≤ 128)
    (heq : tblLookup 128 a7Tbl a b = c) {x : Set.Iio o}
    (hx : x < (Alg).crit (num (Alg) z a))
    (hlt : (Alg).act (num (Alg) z c) x < gamma (Alg) z 7) :
    (Alg).act (num (Alg) z c) x = (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) := by
  have hact := (agree_mul_below_seven z hlt ha ha' hb hb' heq).act x
  have hfix : (Alg).act (num (Alg) z a) x = x := (Alg).crit_fix (num (Alg) z a) x hx
  have hlhs : (Alg).act ((Alg).app (num (Alg) z a) (num (Alg) z b)) x =
      (Alg).act (num (Alg) z a) ((Alg).act (num (Alg) z b) x) := by
    conv_lhs => rw [← hfix]
    exact (Alg).act_app _ _ x
  rw [hlhs] at hact
  exact (hact (.inr le_rfl)).symm

private theorem ge_seven_of_value128_eq (z : Self ho) {a : ℕ}
    (ha : 1 ≤ a) (ha' : a ≤ 128) (heq : tblLookup 128 a7Tbl a 8 = 128) :
    gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z a) (gamma (Alg) z 3) := by
  by_contra! hlt
  have hagree := agree_mul_below_seven z hlt ha ha' (by decide) (by decide) heq
  have hcrit := hagree.crit
  rw [(Alg).crit_app, crit_num_8, crit_num_128] at hcrit
  have := hcrit (.inl le_rfl)
  exact hlt.ne this

private theorem crit_add_of_pow (z : Self ho) {p q : ℕ}
    (_hq : 1 ≤ q) (hlt : (Alg).crit (num (Alg) z q) < (Alg).crit (num (Alg) z p))
    (hsum : (Alg).app (num (Alg) z p) (num (Alg) z q) = num (Alg) z (p + q)) :
    (Alg).crit (num (Alg) z (p + q)) = (Alg).crit (num (Alg) z q) := by
  rw [← hsum, (Alg).crit_app]
  exact (Alg).crit_fix _ _ hlt

private theorem act_num_16_crit_lt_gamma_five (z : Self ho) :
    (Alg).crit (num (Alg) z 96) = gamma (Alg) z 5 := by
  have hagree := RealizeAbstractTables.wrap (Alg) z 6
    (RealizeAbstractTables.ladder (Alg) z 6) 32 (by decide) (by decide)
  rw [show (2 ^ 6 + 32 : ℕ) = 96 from rfl, show (2 ^ 6 : ℕ) = 64 from rfl] at hagree
  have hc := hagree.crit
  rw [(Alg).crit_app, crit_num_32] at hc
  have hfix : (Alg).act (num (Alg) z 64) (gamma (Alg) z 5) = gamma (Alg) z 5 :=
    (Alg).crit_fix _ _ (by rw [crit_num_64]; exact gamma_lt z (by decide))
  rw [hfix] at hc
  exact hc (.inr (gamma_lt z (by decide)).le)

private theorem crit_num_112 (z : Self ho) :
    (Alg).crit (num (Alg) z 112) = gamma (Alg) z 4 := by
  have hagree := RealizeAbstractTables.wrap (Alg) z 6
    (RealizeAbstractTables.ladder (Alg) z 6) 48 (by decide) (by decide)
  rw [show (2 ^ 6 + 48 : ℕ) = 112 from rfl, show (2 ^ 6 : ℕ) = 64 from rfl] at hagree
  have hc48 : (Alg).crit (num (Alg) z 48) = gamma (Alg) z 4 := by
    have hw := RealizeAbstractTables.wrap (Alg) z 5
      (RealizeAbstractTables.ladder (Alg) z 5) 16 (by decide) (by decide)
    rw [show (2 ^ 5 + 16 : ℕ) = 48 from rfl, show (2 ^ 5 : ℕ) = 32 from rfl] at hw
    have hcw := hw.crit
    rw [(Alg).crit_app, crit_num_16,
      (Alg).crit_fix _ _ (by rw [crit_num_32]; exact gamma_lt z (by decide))] at hcw
    exact hcw (.inr (gamma_lt z (by decide)).le)
  have hc := hagree.crit
  rw [(Alg).crit_app, hc48,
    (Alg).crit_fix _ _ (by rw [crit_num_64]; exact gamma_lt z (by decide))] at hc
  exact hc (.inr (gamma_lt z (by decide)).le)

private theorem crit_num_80 (z : Self ho) :
    (Alg).crit (num (Alg) z 80) = gamma (Alg) z 4 := by
  have hagree := RealizeAbstractTables.wrap (Alg) z 6
    (RealizeAbstractTables.ladder (Alg) z 6) 16 (by decide) (by decide)
  rw [show (2 ^ 6 + 16 : ℕ) = 80 from rfl, show (2 ^ 6 : ℕ) = 64 from rfl] at hagree
  have hc := hagree.crit
  rw [(Alg).crit_app, crit_num_16,
    (Alg).crit_fix _ _ (by rw [crit_num_64]; exact gamma_lt z (by decide))] at hc
  exact hc (.inr (gamma_lt z (by decide)).le)

private theorem act_num_two_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 2) (gamma (Alg) z 3) = gamma (Alg) z 6 := by
  have h := agree_mul_below_seven z (gamma_lt z (by decide : 6 < 7))
    (a := 2) (b := 8) (c := 64) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc := h.crit
  rw [(Alg).crit_app, crit_num_8, crit_num_64] at hc
  exact hc (.inr le_rfl)

private theorem act_num_three_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 3) (gamma (Alg) z 3) = gamma (Alg) z 5 := by
  have h := agree_mul_below_seven z (gamma_lt z (by decide : 5 < 7))
    (a := 3) (b := 8) (c := 96) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc := h.crit
  rw [(Alg).crit_app, crit_num_8, act_num_16_crit_lt_gamma_five] at hc
  exact hc (.inr le_rfl)

private theorem act_num_twelve_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 12) (gamma (Alg) z 3) = gamma (Alg) z 5 := by
  have h := agree_mul_below_seven z (gamma_lt z (by decide : 5 < 7))
    (a := 12) (b := 8) (c := 96) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc := h.crit
  rw [(Alg).crit_app, crit_num_8, act_num_16_crit_lt_gamma_five] at hc
  exact hc (.inr le_rfl)

private theorem act_num_four_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 4) (gamma (Alg) z 3) = gamma (Alg) z 4 := by
  have h := agree_mul_below_seven z (gamma_lt z (by decide : 4 < 7))
    (a := 4) (b := 8) (c := 112) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc := h.crit
  rw [(Alg).crit_app, crit_num_8, crit_num_112] at hc
  exact hc (.inr le_rfl)

private theorem act_num_eight_gamma_three (z : Self ho) :
    (Alg).act (num (Alg) z 8) (gamma (Alg) z 3) = gamma (Alg) z 4 := by
  have h := agree_mul_below_seven z (gamma_lt z (by decide : 4 < 7))
    (a := 8) (b := 8) (c := 112) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc := h.crit
  rw [(Alg).crit_app, crit_num_8, crit_num_112] at hc
  exact hc (.inr le_rfl)

private theorem act_num_sixteen_gamma_four (z : Self ho) :
    (Alg).act (num (Alg) z 16) (gamma (Alg) z 4) = gamma (Alg) z 5 := by
  have h := agree_mul_below_seven z (gamma_lt z (by decide : 5 < 7))
    (a := 16) (b := 16) (c := 32) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc := h.crit
  rw [(Alg).crit_app, crit_num_16, crit_num_32] at hc
  exact hc (.inr le_rfl)

private theorem act_num_thirtytwo_gamma_five (z : Self ho) :
    (Alg).act (num (Alg) z 32) (gamma (Alg) z 5) = gamma (Alg) z 6 := by
  have h := agree_mul_below_seven z (gamma_lt z (by decide : 6 < 7))
    (a := 32) (b := 32) (c := 64) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc := h.crit
  rw [(Alg).crit_app, crit_num_32, crit_num_64] at hc
  exact hc (.inr le_rfl)

private theorem act_num_sixteen_gamma_five (z : Self ho) :
    (Alg).act (num (Alg) z 16) (gamma (Alg) z 5) = gamma (Alg) z 6 := by
  have h := agree_mul_below_seven z (gamma_lt z (by decide : 6 < 7))
    (a := 16) (b := 32) (c := 64) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc := h.crit
  rw [(Alg).crit_app, crit_num_32, crit_num_64] at hc
  exact hc (.inr le_rfl)

private theorem act_num_four_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 4) (gamma (Alg) z 2) = gamma (Alg) z 3 := by
  have h := agree_mul_below_seven z (gamma_lt z (by decide : 3 < 7))
    (a := 4) (b := 4) (c := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc := h.crit
  rw [(Alg).crit_app, crit_num_4, crit_num_8] at hc
  exact hc (.inr le_rfl)

private theorem act_num_three_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 3) (gamma (Alg) z 2) = gamma (Alg) z 4 := by
  have h := agree_mul_below_seven z (gamma_lt z (by decide : 4 < 7))
    (a := 3) (b := 4) (c := 80) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc := h.crit
  rw [(Alg).crit_app, crit_num_4, crit_num_80] at hc
  exact hc (.inr le_rfl)

private theorem act_num_twelve_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 12) (gamma (Alg) z 2) = gamma (Alg) z 4 := by
  have h := agree_mul_below_seven z (gamma_lt z (by decide : 4 < 7))
    (a := 12) (b := 4) (c := 80) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc := h.crit
  rw [(Alg).crit_app, crit_num_4, crit_num_80] at hc
  exact hc (.inr le_rfl)

private theorem crit_num_48 (z : Self ho) :
    (Alg).crit (num (Alg) z 48) = gamma (Alg) z 4 := by
  have hw := RealizeAbstractTables.wrap (Alg) z 5
    (RealizeAbstractTables.ladder (Alg) z 5) 16 (by decide) (by decide)
  rw [show (2 ^ 5 + 16 : ℕ) = 48 from rfl, show (2 ^ 5 : ℕ) = 32 from rfl] at hw
  have hcw := hw.crit
  rw [(Alg).crit_app, crit_num_16,
    (Alg).crit_fix _ _ (by rw [crit_num_32]; exact gamma_lt z (by decide))] at hcw
  exact hcw (.inr (gamma_lt z (by decide)).le)

private theorem act_num_two_gamma_two (z : Self ho) :
    (Alg).act (num (Alg) z 2) (gamma (Alg) z 2) = gamma (Alg) z 4 := by
  have h := agree_mul_below_seven z (gamma_lt z (by decide : 4 < 7))
    (a := 2) (b := 4) (c := 48) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc := h.crit
  rw [(Alg).crit_app, crit_num_4, crit_num_48] at hc
  exact hc (.inr le_rfl)

private theorem act_num_sixteen_lt_gamma_six_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 16) x < gamma (Alg) z 6 ↔ x < gamma (Alg) z 5 := by
  rw [← act_num_sixteen_gamma_five z]; exact ((Alg).act_strictMono (num (Alg) z 16)).lt_iff_lt

private theorem act_num_thirtytwo_lt_gamma_six_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 32) x < gamma (Alg) z 6 ↔ x < gamma (Alg) z 5 := by
  rw [← act_num_thirtytwo_gamma_five z]; exact ((Alg).act_strictMono (num (Alg) z 32)).lt_iff_lt

private theorem act_num_three_lt_gamma_five_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 ↔ x < gamma (Alg) z 3 := by
  rw [← act_num_three_gamma_three z]; exact ((Alg).act_strictMono (num (Alg) z 3)).lt_iff_lt

private theorem act_num_twelve_lt_gamma_five_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 12) x < gamma (Alg) z 5 ↔ x < gamma (Alg) z 3 := by
  rw [← act_num_twelve_gamma_three z]; exact ((Alg).act_strictMono (num (Alg) z 12)).lt_iff_lt

private theorem act_num_four_lt_gamma_four_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 4) x < gamma (Alg) z 4 ↔ x < gamma (Alg) z 3 := by
  rw [← act_num_four_gamma_three z]; exact ((Alg).act_strictMono (num (Alg) z 4)).lt_iff_lt

private theorem act_num_eight_lt_gamma_four_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 8) x < gamma (Alg) z 4 ↔ x < gamma (Alg) z 3 := by
  rw [← act_num_eight_gamma_three z]; exact ((Alg).act_strictMono (num (Alg) z 8)).lt_iff_lt

private theorem act_num_two_lt_gamma_six_iff (z : Self ho) (x : Set.Iio o) :
    (Alg).act (num (Alg) z 2) x < gamma (Alg) z 6 ↔ x < gamma (Alg) z 3 := by
  rw [← act_num_two_gamma_three z]; exact ((Alg).act_strictMono (num (Alg) z 2)).lt_iff_lt

/-! ### `addG3`, exact 4-layer shifting law, and `19(u) < 2(u)` on `[σ, γ 3)` -/

private theorem add_lt_gamma_four (z : Self ho) {a b : Set.Iio o}
    (ha : a < gamma (Alg) z 4) (hb : b < gamma (Alg) z 4) :
    a.val + b.val < (gamma (Alg) z 4).val :=
  add_lt_crit (num (Alg) z 16) (by rwa [crit_num_16]) (by rwa [crit_num_16])

private theorem add_lt_gamma_five (z : Self ho) {a b : Set.Iio o}
    (ha : a < gamma (Alg) z 5) (hb : b < gamma (Alg) z 5) :
    a.val + b.val < (gamma (Alg) z 5).val :=
  add_lt_crit (num (Alg) z 32) (by rwa [crit_num_32]) (by rwa [crit_num_32])

private theorem add_lt_gamma_six (z : Self ho) {a b : Set.Iio o}
    (ha : a < gamma (Alg) z 6) (hb : b < gamma (Alg) z 6) :
    a.val + b.val < (gamma (Alg) z 6).val :=
  add_lt_crit (num (Alg) z 64) (by rwa [crit_num_64]) (by rwa [crit_num_64])

private theorem add_lt_gamma_seven (z : Self ho) {a b : Set.Iio o}
    (ha : a < gamma (Alg) z 7) (hb : b < gamma (Alg) z 7) :
    a.val + b.val < (gamma (Alg) z 7).val :=
  add_lt_crit (num (Alg) z 128) (by rwa [crit_num_128]) (by rwa [crit_num_128])

private theorem mul_lt_gamma_four (z : Self ho) {a b : Set.Iio o}
    (ha : a < gamma (Alg) z 4) (hb : b < gamma (Alg) z 4) :
    a.val * b.val < (gamma (Alg) z 4).val :=
  GeminiRecoverTowerMonoid.mul_lt_crit (num (Alg) z 16) (by rwa [crit_num_16]) (by rwa [crit_num_16])

private theorem mul_lt_gamma_five (z : Self ho) {a b : Set.Iio o}
    (ha : a < gamma (Alg) z 5) (hb : b < gamma (Alg) z 5) :
    a.val * b.val < (gamma (Alg) z 5).val :=
  GeminiRecoverTowerMonoid.mul_lt_crit (num (Alg) z 32) (by rwa [crit_num_32]) (by rwa [crit_num_32])

private theorem mul_lt_gamma_six (z : Self ho) {a b : Set.Iio o}
    (ha : a < gamma (Alg) z 6) (hb : b < gamma (Alg) z 6) :
    a.val * b.val < (gamma (Alg) z 6).val :=
  GeminiRecoverTowerMonoid.mul_lt_crit (num (Alg) z 64) (by rwa [crit_num_64]) (by rwa [crit_num_64])

private theorem mul_lt_gamma_seven (z : Self ho) {a b : Set.Iio o}
    (ha : a < gamma (Alg) z 7) (hb : b < gamma (Alg) z 7) :
    a.val * b.val < (gamma (Alg) z 7).val :=
  GeminiRecoverTowerMonoid.mul_lt_crit (num (Alg) z 128) (by rwa [crit_num_128]) (by rwa [crit_num_128])

private theorem gamma_zero_le_crit_num (z : Self ho) :
    ∀ m : ℕ, 1 ≤ m → gamma (Alg) z 0 ≤ (Alg).crit (num (Alg) z m)
  | 0, hm => by omega
  | 1, _ => by
    change (Alg).crit z ≤ (Alg).crit z
    exact le_rfl
  | m + 2, _ => by
    change gamma (Alg) z 0 ≤ (Alg).crit ((Alg).app (num (Alg) z (m + 1)) z)
    rw [(Alg).crit_app]
    exact ((Alg).act_strictMono (num (Alg) z (m + 1))).le_apply

private theorem act_num_fix_lt_gamma_zero (z : Self ho) {m : ℕ} (hm : 1 ≤ m)
    {α : Set.Iio o} (hα : α < gamma (Alg) z 0) :
    (Alg).act (num (Alg) z m) α = α :=
  (Alg).crit_fix _ _ (hα.trans_le (gamma_zero_le_crit_num z m hm))

private theorem act_num_mul_add (z : Self ho) {m : ℕ} (hm : 1 ≤ m)
    {a α u : Set.Iio o} (hα : α < gamma (Alg) z 0)
    (hmul : a.val * α.val < o) (hadd : a.val * α.val + u.val < o) :
    ((Alg).act (num (Alg) z m) ⟨a.val * α.val + u.val, hadd⟩).val =
      ((Alg).act (num (Alg) z m) a).val * α.val + ((Alg).act (num (Alg) z m) u).val := by
  have h1 := act_add (num (Alg) z m) ⟨a.val * α.val, hmul⟩ u hadd
  have h2 := GeminiRecoverTowerMonoid.act_mul (num (Alg) z m) a α hmul
  rw [h1, h2, act_num_fix_lt_gamma_zero z hm hα]

/-- The ordinal `γ 3 * α + u` (valid for all `α < γ 0` and `u < γ 3`, landing strictly below `γ 4`). -/
noncomputable def mulAddG3 (z : Self ho) (α : Set.Iio o) (hα : α < gamma (Alg) z 0)
    (u : Set.Iio o) (hu : u < gamma (Alg) z 3) : Set.Iio o :=
  ⟨(gamma (Alg) z 3).val * α.val + u.val,
    (add_lt_gamma_four z
      (a := ⟨(gamma (Alg) z 3).val * α.val,
        (mul_lt_gamma_four z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
          (gamma (Alg) z 4).prop⟩)
      (mul_lt_gamma_four z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide))))
      (hu.trans (gamma_lt z (by decide)))).trans (gamma (Alg) z 4).prop⟩

private theorem mulAddG3_lt_gamma_four (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    mulAddG3 z α hα u hu < gamma (Alg) z 4 :=
  add_lt_gamma_four z
    (a := ⟨(gamma (Alg) z 3).val * α.val,
      (mul_lt_gamma_four z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
        (gamma (Alg) z 4).prop⟩)
    (mul_lt_gamma_four z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide))))
    (hu.trans (gamma_lt z (by decide)))

private theorem le_mul_of_pos {a α : Ordinal.{u}} (hα_pos : (0 : Ordinal.{u}) < α) :
    a ≤ a * α := by
  have h1 : (1 : Ordinal.{u}) ≤ α := Order.one_le_iff_pos.mpr hα_pos
  calc a = a * 1 := (mul_one a).symm
    _ ≤ a * α := mul_le_mul_right h1 a

private theorem gamma_three_le_mulAddG3 (z : Self ho) {α : Set.Iio o}
    (hα_pos : (0 : Ordinal.{u}) < α.val) (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    gamma (Alg) z 3 ≤ mulAddG3 z α hα u hu :=
  (le_mul_of_pos hα_pos).trans le_self_add

/-- Exact action of `num 16k` (`k ∈ 1..7`) and `num 128` on `γ 3 * α + u`. -/
private theorem crit_num_16k_ge_gamma_four (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    gamma (Alg) z 4 ≤ (Alg).crit (num (Alg) z (16 * k)) := by
  have h16 : gamma (Alg) z 4 ≤ (Alg).crit (num (Alg) z 16) := by rw [crit_num_16]
  match k with
  | 1 => exact h16
  | 2 => rw [show 16 * 2 = 32 from rfl, crit_num_32]; exact (gamma_lt z (by decide)).le
  | 3 =>
    have hw := RealizeAbstractTables.wrap (Alg) z 5
      (RealizeAbstractTables.ladder (Alg) z 5) 16 (by decide) (by decide)
    rw [show (2 ^ 5 + 16 : ℕ) = 48 from rfl, show (2 ^ 5 : ℕ) = 32 from rfl] at hw
    have hc := hw.crit
    rw [(Alg).crit_app, crit_num_16,
      (Alg).crit_fix _ _ (by rw [crit_num_32]; exact gamma_lt z (by decide))] at hc
    rw [show 16 * 3 = 48 from rfl, hc (.inr (gamma_lt z (by decide)).le)]
  | 4 => rw [show 16 * 4 = 64 from rfl, crit_num_64]; exact (gamma_lt z (by decide)).le
  | 5 => rw [show 16 * 5 = 80 from rfl, crit_num_80]
  | 6 => rw [show 16 * 6 = 96 from rfl, act_num_16_crit_lt_gamma_five]; exact (gamma_lt z (by decide)).le
  | 7 => rw [show 16 * 7 = 112 from rfl, crit_num_112]
  | 8 => rw [show 16 * 8 = 128 from rfl, crit_num_128]; exact (gamma_lt z (by decide)).le

private theorem act_num_16k_mulAddG3 (z : Self ho) {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z (16 * k)) (mulAddG3 z α hα u hu) = mulAddG3 z α hα u hu :=
  (Alg).crit_fix _ _ ((mulAddG3_lt_gamma_four z hα hu).trans_le (crit_num_16k_ge_gamma_four z hk1 hk8))

private noncomputable def shiftMulG4 (z : Self ho) (α : Set.Iio o) (hα : α < gamma (Alg) z 0)
    (y : Set.Iio o) (hy : y < gamma (Alg) z 4) : Set.Iio o :=
  ⟨(gamma (Alg) z 4).val * α.val + y.val,
    (add_lt_gamma_five z
      (a := ⟨(gamma (Alg) z 4).val * α.val,
        (mul_lt_gamma_five z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
          (gamma (Alg) z 5).prop⟩)
      (mul_lt_gamma_five z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide))))
      (hy.trans (gamma_lt z (by decide)))).trans (gamma (Alg) z 5).prop⟩

private noncomputable def shiftMulG5 (z : Self ho) (α : Set.Iio o) (hα : α < gamma (Alg) z 0)
    (y : Set.Iio o) (hy : y < gamma (Alg) z 5) : Set.Iio o :=
  ⟨(gamma (Alg) z 5).val * α.val + y.val,
    (add_lt_gamma_six z
      (a := ⟨(gamma (Alg) z 5).val * α.val,
        (mul_lt_gamma_six z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
          (gamma (Alg) z 6).prop⟩)
      (mul_lt_gamma_six z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide))))
      (hy.trans (gamma_lt z (by decide)))).trans (gamma (Alg) z 6).prop⟩

private noncomputable def shiftMulG6 (z : Self ho) (α : Set.Iio o) (hα : α < gamma (Alg) z 0)
    (y : Set.Iio o) (hy : y < gamma (Alg) z 6) : Set.Iio o :=
  ⟨(gamma (Alg) z 6).val * α.val + y.val,
    (add_lt_gamma_seven z
      (a := ⟨(gamma (Alg) z 6).val * α.val,
        (mul_lt_gamma_seven z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
          (gamma (Alg) z 7).prop⟩)
      (mul_lt_gamma_seven z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide))))
      (hy.trans (gamma_lt z (by decide)))).trans (gamma (Alg) z 7).prop⟩

private theorem shiftMulG4_lt_gamma_five (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {y : Set.Iio o} (hy : y < gamma (Alg) z 4) :
    shiftMulG4 z α hα y hy < gamma (Alg) z 5 :=
  add_lt_gamma_five z
    (a := ⟨(gamma (Alg) z 4).val * α.val,
      (mul_lt_gamma_five z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
        (gamma (Alg) z 5).prop⟩)
    (mul_lt_gamma_five z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide))))
    (hy.trans (gamma_lt z (by decide)))

private theorem shiftMulG5_lt_gamma_six (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {y : Set.Iio o} (hy : y < gamma (Alg) z 5) :
    shiftMulG5 z α hα y hy < gamma (Alg) z 6 :=
  add_lt_gamma_six z
    (a := ⟨(gamma (Alg) z 5).val * α.val,
      (mul_lt_gamma_six z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
        (gamma (Alg) z 6).prop⟩)
    (mul_lt_gamma_six z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide))))
    (hy.trans (gamma_lt z (by decide)))

private theorem shiftMulG6_lt_gamma_seven (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {y : Set.Iio o} (hy : y < gamma (Alg) z 6) :
    shiftMulG6 z α hα y hy < gamma (Alg) z 7 :=
  add_lt_gamma_seven z
    (a := ⟨(gamma (Alg) z 6).val * α.val,
      (mul_lt_gamma_seven z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
        (gamma (Alg) z 7).prop⟩)
    (mul_lt_gamma_seven z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide))))
    (hy.trans (gamma_lt z (by decide)))

private theorem act_num_32_shiftMulG5 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {y : Set.Iio o} (hy : y < gamma (Alg) z 5) :
    (Alg).act (num (Alg) z 32) (shiftMulG5 z α hα y hy) =
      shiftMulG6 z α hα y (hy.trans (gamma_lt z (by decide))) := by
  have hfix : (Alg).act (num (Alg) z 32) y = y :=
    (Alg).crit_fix _ _ (by rwa [crit_num_32])
  apply Subtype.ext
  have hmul : (gamma (Alg) z 5).val * α.val < o :=
    (mul_lt_gamma_six z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
      (gamma (Alg) z 6).prop
  rw [show shiftMulG5 z α hα y hy = ⟨(gamma (Alg) z 5).val * α.val + y.val, (shiftMulG5 z α hα y hy).prop⟩ from rfl,
    act_num_mul_add z (by decide) hα hmul (shiftMulG5 z α hα y hy).prop,
    act_num_thirtytwo_gamma_five, hfix]
  rfl

private theorem act_num_16_shiftMulG4 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {y : Set.Iio o} (hy : y < gamma (Alg) z 4) :
    (Alg).act (num (Alg) z 16) (shiftMulG4 z α hα y hy) =
      shiftMulG5 z α hα y (hy.trans (gamma_lt z (by decide))) := by
  have hfix : (Alg).act (num (Alg) z 16) y = y :=
    (Alg).crit_fix _ _ (by rwa [crit_num_16])
  apply Subtype.ext
  have hmul : (gamma (Alg) z 4).val * α.val < o :=
    (mul_lt_gamma_five z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
      (gamma (Alg) z 5).prop
  rw [show shiftMulG4 z α hα y hy = ⟨(gamma (Alg) z 4).val * α.val + y.val, (shiftMulG4 z α hα y hy).prop⟩ from rfl,
    act_num_mul_add z (by decide) hα hmul (shiftMulG4 z α hα y hy).prop,
    act_num_sixteen_gamma_four, hfix]
  rfl

private theorem act_num_80_eq_16 (z : Self ho) {y : Set.Iio o} (hy : y < gamma (Alg) z 5) :
    (Alg).act (num (Alg) z 80) y = (Alg).act (num (Alg) z 16) y := by
  have h16y_lt : (Alg).act (num (Alg) z 16) y < gamma (Alg) z 6 :=
    (act_num_sixteen_lt_gamma_six_iff z y).mpr hy
  have hfix : (Alg).act (num (Alg) z 64) ((Alg).act (num (Alg) z 16) y) =
      (Alg).act (num (Alg) z 16) y :=
    (Alg).crit_fix _ _ (by rw [crit_num_64]; exact h16y_lt)
  have h := eq_of_app_lt_seven z (a := 64) (b := 16) (c := 80)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_64]; exact hy.trans (gamma_lt z (by decide)))
    (by rw [hfix]; exact h16y_lt.trans (gamma_lt z (by decide)))
  rwa [hfix] at h

private theorem act_num_19_eq_16_3 (z : Self ho) {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 19) u = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) u) := by
  have h3u : (Alg).act (num (Alg) z 3) u < gamma (Alg) z 5 :=
    (act_num_three_lt_gamma_five_iff z u).mpr hu
  have h16 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) u) < gamma (Alg) z 6 :=
    (act_num_sixteen_lt_gamma_six_iff z _).mpr h3u
  exact eq_of_app_lt_seven z (a := 16) (b := 3) (c := 19)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_16]; exact hu.trans (gamma_lt z (by decide)))
    (h16.trans (gamma_lt z (by decide)))

private theorem act_num_28_eq_16_12 (z : Self ho) {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 28) u = (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) u) := by
  have h12u : (Alg).act (num (Alg) z 12) u < gamma (Alg) z 5 :=
    (act_num_twelve_lt_gamma_five_iff z u).mpr hu
  have h16 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) u) < gamma (Alg) z 6 :=
    (act_num_sixteen_lt_gamma_six_iff z _).mpr h12u
  exact eq_of_app_lt_seven z (a := 16) (b := 12) (c := 28)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_16]; exact hu.trans (gamma_lt z (by decide)))
    (h16.trans (gamma_lt z (by decide)))

private theorem act_num_20_eq_4 (z : Self ho) {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 20) u = (Alg).act (num (Alg) z 4) u := by
  have h4u : (Alg).act (num (Alg) z 4) u < gamma (Alg) z 4 :=
    (act_num_four_lt_gamma_four_iff z u).mpr hu
  have hfix : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 4) u) =
      (Alg).act (num (Alg) z 4) u :=
    (Alg).crit_fix _ _ (by rwa [crit_num_16])
  have h := eq_of_app_lt_seven z (a := 16) (b := 4) (c := 20)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_16]; exact hu.trans (gamma_lt z (by decide)))
    (by rw [hfix]; exact h4u.trans (gamma_lt z (by decide)))
  rwa [hfix] at h

private theorem act_num_24_eq_8 (z : Self ho) {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 24) u = (Alg).act (num (Alg) z 8) u := by
  have h8u : (Alg).act (num (Alg) z 8) u < gamma (Alg) z 4 :=
    (act_num_eight_lt_gamma_four_iff z u).mpr hu
  have hfix : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 8) u) =
      (Alg).act (num (Alg) z 8) u :=
    (Alg).crit_fix _ _ (by rwa [crit_num_16])
  have h := eq_of_app_lt_seven z (a := 16) (b := 8) (c := 24)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_16]; exact hu.trans (gamma_lt z (by decide)))
    (by rw [hfix]; exact h8u.trans (gamma_lt z (by decide)))
  rwa [hfix] at h

private theorem act_num_35_eq_3 (z : Self ho) {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 35) u = (Alg).act (num (Alg) z 3) u := by
  have h3u : (Alg).act (num (Alg) z 3) u < gamma (Alg) z 5 :=
    (act_num_three_lt_gamma_five_iff z u).mpr hu
  have hfix : (Alg).act (num (Alg) z 32) ((Alg).act (num (Alg) z 3) u) =
      (Alg).act (num (Alg) z 3) u :=
    (Alg).crit_fix _ _ (by rwa [crit_num_32])
  have h := eq_of_app_lt_seven z (a := 32) (b := 3) (c := 35)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_32]; exact hu.trans (gamma_lt z (by decide)))
    (by rw [hfix]; exact h3u.trans (gamma_lt z (by decide)))
  rwa [hfix] at h

private theorem act_num_44_eq_12 (z : Self ho) {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 44) u = (Alg).act (num (Alg) z 12) u := by
  have h12u : (Alg).act (num (Alg) z 12) u < gamma (Alg) z 5 :=
    (act_num_twelve_lt_gamma_five_iff z u).mpr hu
  have hfix : (Alg).act (num (Alg) z 32) ((Alg).act (num (Alg) z 12) u) =
      (Alg).act (num (Alg) z 12) u :=
    (Alg).crit_fix _ _ (by rwa [crit_num_32])
  have h := eq_of_app_lt_seven z (a := 32) (b := 12) (c := 44)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_32]; exact hu.trans (gamma_lt z (by decide)))
    (by rw [hfix]; exact h12u.trans (gamma_lt z (by decide)))
  rwa [hfix] at h

private theorem act_num_52_eq_4 (z : Self ho) {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 52) u = (Alg).act (num (Alg) z 4) u := by
  have h20u : (Alg).act (num (Alg) z 20) u = (Alg).act (num (Alg) z 4) u := act_num_20_eq_4 z hu
  have h4u : (Alg).act (num (Alg) z 4) u < gamma (Alg) z 4 :=
    (act_num_four_lt_gamma_four_iff z u).mpr hu
  have hfix : (Alg).act (num (Alg) z 32) ((Alg).act (num (Alg) z 20) u) =
      (Alg).act (num (Alg) z 4) u := by
    rw [h20u]; exact (Alg).crit_fix _ _ (by rw [crit_num_32]; exact h4u.trans (gamma_lt z (by decide)))
  have h := eq_of_app_lt_seven z (a := 32) (b := 20) (c := 52)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_32]; exact hu.trans (gamma_lt z (by decide)))
    (by rw [hfix]; exact h4u.trans (gamma_lt z (by decide)))
  rwa [hfix] at h

private theorem act_num_56_eq_8 (z : Self ho) {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 56) u = (Alg).act (num (Alg) z 8) u := by
  have h24u : (Alg).act (num (Alg) z 24) u = (Alg).act (num (Alg) z 8) u := act_num_24_eq_8 z hu
  have h8u : (Alg).act (num (Alg) z 8) u < gamma (Alg) z 4 :=
    (act_num_eight_lt_gamma_four_iff z u).mpr hu
  have hfix : (Alg).act (num (Alg) z 32) ((Alg).act (num (Alg) z 24) u) =
      (Alg).act (num (Alg) z 8) u := by
    rw [h24u]; exact (Alg).crit_fix _ _ (by rw [crit_num_32]; exact h8u.trans (gamma_lt z (by decide)))
  have h := eq_of_app_lt_seven z (a := 32) (b := 24) (c := 56)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_32]; exact hu.trans (gamma_lt z (by decide)))
    (by rw [hfix]; exact h8u.trans (gamma_lt z (by decide)))
  rwa [hfix] at h

/-! ### Exact evaluation for each of the 31 live codes on `mulAddG3 z α hα u hu` -/

private theorem out_4 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 4) (mulAddG3 z α hα u hu) =
      shiftMulG4 z α hα ((Alg).act (num (Alg) z 4) u) ((act_num_four_lt_gamma_four_iff z u).mpr hu) := by
  apply Subtype.ext
  have hmul : (gamma (Alg) z 3).val * α.val < o :=
    (mul_lt_gamma_four z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
      (gamma (Alg) z 4).prop
  rw [show mulAddG3 z α hα u hu = ⟨(gamma (Alg) z 3).val * α.val + u.val, (mulAddG3 z α hα u hu).prop⟩ from rfl,
    act_num_mul_add z (by decide) hα hmul (mulAddG3 z α hα u hu).prop,
    act_num_four_gamma_three]; rfl

private theorem out_8 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 8) (mulAddG3 z α hα u hu) =
      shiftMulG4 z α hα ((Alg).act (num (Alg) z 8) u) ((act_num_eight_lt_gamma_four_iff z u).mpr hu) := by
  apply Subtype.ext
  have hmul : (gamma (Alg) z 3).val * α.val < o :=
    (mul_lt_gamma_four z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
      (gamma (Alg) z 4).prop
  rw [show mulAddG3 z α hα u hu = ⟨(gamma (Alg) z 3).val * α.val + u.val, (mulAddG3 z α hα u hu).prop⟩ from rfl,
    act_num_mul_add z (by decide) hα hmul (mulAddG3 z α hα u hu).prop,
    act_num_eight_gamma_three]; rfl

private theorem out_3 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 3) (mulAddG3 z α hα u hu) =
      shiftMulG5 z α hα ((Alg).act (num (Alg) z 3) u) ((act_num_three_lt_gamma_five_iff z u).mpr hu) := by
  apply Subtype.ext
  have hmul : (gamma (Alg) z 3).val * α.val < o :=
    (mul_lt_gamma_four z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
      (gamma (Alg) z 4).prop
  rw [show mulAddG3 z α hα u hu = ⟨(gamma (Alg) z 3).val * α.val + u.val, (mulAddG3 z α hα u hu).prop⟩ from rfl,
    act_num_mul_add z (by decide) hα hmul (mulAddG3 z α hα u hu).prop,
    act_num_three_gamma_three]; rfl

private theorem out_12 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 12) (mulAddG3 z α hα u hu) =
      shiftMulG5 z α hα ((Alg).act (num (Alg) z 12) u) ((act_num_twelve_lt_gamma_five_iff z u).mpr hu) := by
  apply Subtype.ext
  have hmul : (gamma (Alg) z 3).val * α.val < o :=
    (mul_lt_gamma_four z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
      (gamma (Alg) z 4).prop
  rw [show mulAddG3 z α hα u hu = ⟨(gamma (Alg) z 3).val * α.val + u.val, (mulAddG3 z α hα u hu).prop⟩ from rfl,
    act_num_mul_add z (by decide) hα hmul (mulAddG3 z α hα u hu).prop,
    act_num_twelve_gamma_three]; rfl

private theorem out_2 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 2) (mulAddG3 z α hα u hu) =
      shiftMulG6 z α hα ((Alg).act (num (Alg) z 2) u) ((act_num_two_lt_gamma_six_iff z u).mpr hu) := by
  apply Subtype.ext
  have hmul : (gamma (Alg) z 3).val * α.val < o :=
    (mul_lt_gamma_four z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
      (gamma (Alg) z 4).prop
  rw [show mulAddG3 z α hα u hu = ⟨(gamma (Alg) z 3).val * α.val + u.val, (mulAddG3 z α hα u hu).prop⟩ from rfl,
    act_num_mul_add z (by decide) hα hmul (mulAddG3 z α hα u hu).prop,
    act_num_two_gamma_three]; rfl

private theorem out_20 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 20) (mulAddG3 z α hα u hu) =
      shiftMulG5 z α hα ((Alg).act (num (Alg) z 4) u)
        (((act_num_four_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))) := by
  have h4 := out_4 z hα hu
  have h16 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 4) (mulAddG3 z α hα u hu)) =
      shiftMulG5 z α hα ((Alg).act (num (Alg) z 4) u)
        (((act_num_four_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))) := by
    rw [h4]
    exact act_num_16_shiftMulG4 z hα ((act_num_four_lt_gamma_four_iff z u).mpr hu)
  have h := eq_of_app_lt_seven z (a := 16) (b := 4) (c := 20)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_16]; exact mulAddG3_lt_gamma_four z hα hu)
    (by rw [h16]; exact (shiftMulG5_lt_gamma_six z hα _).trans (gamma_lt z (by decide)))
  rwa [h16] at h

private theorem out_24 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 24) (mulAddG3 z α hα u hu) =
      shiftMulG5 z α hα ((Alg).act (num (Alg) z 8) u)
        (((act_num_eight_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))) := by
  have h8 := out_8 z hα hu
  have h16 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 8) (mulAddG3 z α hα u hu)) =
      shiftMulG5 z α hα ((Alg).act (num (Alg) z 8) u)
        (((act_num_eight_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))) := by
    rw [h8]
    exact act_num_16_shiftMulG4 z hα ((act_num_eight_lt_gamma_four_iff z u).mpr hu)
  have h := eq_of_app_lt_seven z (a := 16) (b := 8) (c := 24)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_16]; exact mulAddG3_lt_gamma_four z hα hu)
    (by rw [h16]; exact (shiftMulG5_lt_gamma_six z hα _).trans (gamma_lt z (by decide)))
  rwa [h16] at h

private theorem out_19 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 19) (mulAddG3 z α hα u hu) =
      shiftMulG6 z α hα ((Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) u))
        ((act_num_sixteen_lt_gamma_six_iff z _).mpr ((act_num_three_lt_gamma_five_iff z u).mpr hu)) := by
  have h3 := out_3 z hα hu
  have h3u : (Alg).act (num (Alg) z 3) u < gamma (Alg) z 5 :=
    (act_num_three_lt_gamma_five_iff z u).mpr hu
  have h16 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) (mulAddG3 z α hα u hu)) =
      shiftMulG6 z α hα ((Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) u))
        ((act_num_sixteen_lt_gamma_six_iff z _).mpr h3u) := by
    rw [h3]
    apply Subtype.ext
    have hmul : (gamma (Alg) z 5).val * α.val < o :=
      (mul_lt_gamma_six z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
        (gamma (Alg) z 6).prop
    rw [show shiftMulG5 z α hα ((Alg).act (num (Alg) z 3) u) h3u =
          ⟨(gamma (Alg) z 5).val * α.val + ((Alg).act (num (Alg) z 3) u).val,
            (shiftMulG5 z α hα _ h3u).prop⟩ from rfl,
      act_num_mul_add z (by decide) hα hmul (shiftMulG5 z α hα _ h3u).prop,
      act_num_sixteen_gamma_five]; rfl
  have h := eq_of_app_lt_seven z (a := 16) (b := 3) (c := 19)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_16]; exact mulAddG3_lt_gamma_four z hα hu)
    (by rw [h16]; exact shiftMulG6_lt_gamma_seven z hα _)
  rwa [h16] at h

private theorem out_28 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 28) (mulAddG3 z α hα u hu) =
      shiftMulG6 z α hα ((Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) u))
        ((act_num_sixteen_lt_gamma_six_iff z _).mpr ((act_num_twelve_lt_gamma_five_iff z u).mpr hu)) := by
  have h12 := out_12 z hα hu
  have h12u : (Alg).act (num (Alg) z 12) u < gamma (Alg) z 5 :=
    (act_num_twelve_lt_gamma_five_iff z u).mpr hu
  have h16 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) (mulAddG3 z α hα u hu)) =
      shiftMulG6 z α hα ((Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) u))
        ((act_num_sixteen_lt_gamma_six_iff z _).mpr h12u) := by
    rw [h12]
    apply Subtype.ext
    have hmul : (gamma (Alg) z 5).val * α.val < o :=
      (mul_lt_gamma_six z (gamma_lt z (by decide)) (hα.trans (gamma_lt z (by decide)))).trans
        (gamma (Alg) z 6).prop
    rw [show shiftMulG5 z α hα ((Alg).act (num (Alg) z 12) u) h12u =
          ⟨(gamma (Alg) z 5).val * α.val + ((Alg).act (num (Alg) z 12) u).val,
            (shiftMulG5 z α hα _ h12u).prop⟩ from rfl,
      act_num_mul_add z (by decide) hα hmul (shiftMulG5 z α hα _ h12u).prop,
      act_num_sixteen_gamma_five]; rfl
  have h := eq_of_app_lt_seven z (a := 16) (b := 12) (c := 28)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_16]; exact mulAddG3_lt_gamma_four z hα hu)
    (by rw [h16]; exact shiftMulG6_lt_gamma_seven z hα _)
  rwa [h16] at h

private theorem out_35 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 35) (mulAddG3 z α hα u hu) =
      shiftMulG6 z α hα ((Alg).act (num (Alg) z 3) u)
        (((act_num_three_lt_gamma_five_iff z u).mpr hu).trans (gamma_lt z (by decide))) := by
  have h3 := out_3 z hα hu
  have h32 : (Alg).act (num (Alg) z 32) ((Alg).act (num (Alg) z 3) (mulAddG3 z α hα u hu)) =
      shiftMulG6 z α hα ((Alg).act (num (Alg) z 3) u)
        (((act_num_three_lt_gamma_five_iff z u).mpr hu).trans (gamma_lt z (by decide))) := by
    rw [h3]; exact act_num_32_shiftMulG5 z hα ((act_num_three_lt_gamma_five_iff z u).mpr hu)
  have h := eq_of_app_lt_seven z (a := 32) (b := 3) (c := 35)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_32]; exact (mulAddG3_lt_gamma_four z hα hu).trans (gamma_lt z (by decide)))
    (by rw [h32]; exact shiftMulG6_lt_gamma_seven z hα _)
  rwa [h32] at h

private theorem out_44 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 44) (mulAddG3 z α hα u hu) =
      shiftMulG6 z α hα ((Alg).act (num (Alg) z 12) u)
        (((act_num_twelve_lt_gamma_five_iff z u).mpr hu).trans (gamma_lt z (by decide))) := by
  have h12 := out_12 z hα hu
  have h32 : (Alg).act (num (Alg) z 32) ((Alg).act (num (Alg) z 12) (mulAddG3 z α hα u hu)) =
      shiftMulG6 z α hα ((Alg).act (num (Alg) z 12) u)
        (((act_num_twelve_lt_gamma_five_iff z u).mpr hu).trans (gamma_lt z (by decide))) := by
    rw [h12]; exact act_num_32_shiftMulG5 z hα ((act_num_twelve_lt_gamma_five_iff z u).mpr hu)
  have h := eq_of_app_lt_seven z (a := 32) (b := 12) (c := 44)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_32]; exact (mulAddG3_lt_gamma_four z hα hu).trans (gamma_lt z (by decide)))
    (by rw [h32]; exact shiftMulG6_lt_gamma_seven z hα _)
  rwa [h32] at h

private theorem out_52 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 52) (mulAddG3 z α hα u hu) =
      shiftMulG6 z α hα ((Alg).act (num (Alg) z 4) u)
        (((act_num_four_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))) := by
  have h20 := out_20 z hα hu
  have h32 : (Alg).act (num (Alg) z 32) ((Alg).act (num (Alg) z 20) (mulAddG3 z α hα u hu)) =
      shiftMulG6 z α hα ((Alg).act (num (Alg) z 4) u)
        (((act_num_four_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))) := by
    rw [h20]
    exact act_num_32_shiftMulG5 z hα (((act_num_four_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide)))
  have h := eq_of_app_lt_seven z (a := 32) (b := 20) (c := 52)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_32]; exact (mulAddG3_lt_gamma_four z hα hu).trans (gamma_lt z (by decide)))
    (by rw [h32]; exact shiftMulG6_lt_gamma_seven z hα _)
  rwa [h32] at h

private theorem out_56 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 56) (mulAddG3 z α hα u hu) =
      shiftMulG6 z α hα ((Alg).act (num (Alg) z 8) u)
        (((act_num_eight_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))) := by
  have h24 := out_24 z hα hu
  have h32 : (Alg).act (num (Alg) z 32) ((Alg).act (num (Alg) z 24) (mulAddG3 z α hα u hu)) =
      shiftMulG6 z α hα ((Alg).act (num (Alg) z 8) u)
        (((act_num_eight_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))) := by
    rw [h24]
    exact act_num_32_shiftMulG5 z hα (((act_num_eight_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide)))
  have h := eq_of_app_lt_seven z (a := 32) (b := 24) (c := 56)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [crit_num_32]; exact (mulAddG3_lt_gamma_four z hα hu).trans (gamma_lt z (by decide)))
    (by rw [h32]; exact shiftMulG6_lt_gamma_seven z hα _)
  rwa [h32] at h

private theorem out_eq_via_fix (z : Self ho) {p q c : ℕ}
    (hp : 1 ≤ p) (hp' : p ≤ 128) (hq : 1 ≤ q) (hq' : q ≤ 128)
    (heq : tblLookup 128 a7Tbl p q = c)
    {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3)
    (hp_crit : gamma (Alg) z 4 ≤ (Alg).crit (num (Alg) z p))
    (hfix_lt : (Alg).act (num (Alg) z q) (mulAddG3 z α hα u hu) < (Alg).crit (num (Alg) z p))
    (h7 : (Alg).act (num (Alg) z q) (mulAddG3 z α hα u hu) < gamma (Alg) z 7) :
    (Alg).act (num (Alg) z c) (mulAddG3 z α hα u hu) = (Alg).act (num (Alg) z q) (mulAddG3 z α hα u hu) := by
  have hfix : (Alg).act (num (Alg) z p) ((Alg).act (num (Alg) z q) (mulAddG3 z α hα u hu)) =
      (Alg).act (num (Alg) z q) (mulAddG3 z α hα u hu) :=
    (Alg).crit_fix _ _ hfix_lt
  have h := eq_of_app_lt_seven z hp hp' hq hq' heq
    ((mulAddG3_lt_gamma_four z hα hu).trans_le hp_crit) (by rwa [hfix])
  rwa [hfix] at h

private theorem out_36 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 36) (mulAddG3 z α hα u hu) = (Alg).act (num (Alg) z 4) (mulAddG3 z α hα u hu) :=
  out_eq_via_fix z (p := 32) (q := 4) (c := 36) (by decide) (by decide) (by decide) (by decide) (by decide) hα hu
    (by rw [crit_num_32]; exact (gamma_lt z (by decide)).le)
    (by rw [out_4 z hα hu, crit_num_32]; exact shiftMulG4_lt_gamma_five z hα _)
    (by rw [out_4 z hα hu]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide)))

private theorem out_68 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 68) (mulAddG3 z α hα u hu) = (Alg).act (num (Alg) z 4) (mulAddG3 z α hα u hu) :=
  out_eq_via_fix z (p := 64) (q := 4) (c := 68) (by decide) (by decide) (by decide) (by decide) (by decide) hα hu
    (by rw [crit_num_64]; exact (gamma_lt z (by decide)).le)
    (by rw [out_4 z hα hu, crit_num_64]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide)))
    (by rw [out_4 z hα hu]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide)))

private theorem out_100 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 100) (mulAddG3 z α hα u hu) = (Alg).act (num (Alg) z 4) (mulAddG3 z α hα u hu) :=
  out_eq_via_fix z (p := 96) (q := 4) (c := 100) (by decide) (by decide) (by decide) (by decide) (by decide) hα hu
    (by rw [act_num_16_crit_lt_gamma_five]; exact (gamma_lt z (by decide)).le)
    (by rw [out_4 z hα hu, act_num_16_crit_lt_gamma_five]; exact shiftMulG4_lt_gamma_five z hα _)
    (by rw [out_4 z hα hu]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide)))

private theorem out_40 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 40) (mulAddG3 z α hα u hu) = (Alg).act (num (Alg) z 8) (mulAddG3 z α hα u hu) :=
  out_eq_via_fix z (p := 32) (q := 8) (c := 40) (by decide) (by decide) (by decide) (by decide) (by decide) hα hu
    (by rw [crit_num_32]; exact (gamma_lt z (by decide)).le)
    (by rw [out_8 z hα hu, crit_num_32]; exact shiftMulG4_lt_gamma_five z hα _)
    (by rw [out_8 z hα hu]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide)))

private theorem out_72 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 72) (mulAddG3 z α hα u hu) = (Alg).act (num (Alg) z 8) (mulAddG3 z α hα u hu) :=
  out_eq_via_fix z (p := 64) (q := 8) (c := 72) (by decide) (by decide) (by decide) (by decide) (by decide) hα hu
    (by rw [crit_num_64]; exact (gamma_lt z (by decide)).le)
    (by rw [out_8 z hα hu, crit_num_64]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide)))
    (by rw [out_8 z hα hu]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide)))

private theorem out_104 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 104) (mulAddG3 z α hα u hu) = (Alg).act (num (Alg) z 8) (mulAddG3 z α hα u hu) :=
  out_eq_via_fix z (p := 96) (q := 8) (c := 104) (by decide) (by decide) (by decide) (by decide) (by decide) hα hu
    (by rw [act_num_16_crit_lt_gamma_five]; exact (gamma_lt z (by decide)).le)
    (by rw [out_8 z hα hu, act_num_16_crit_lt_gamma_five]; exact shiftMulG4_lt_gamma_five z hα _)
    (by rw [out_8 z hα hu]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide)))

private theorem out_84 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 84) (mulAddG3 z α hα u hu) = (Alg).act (num (Alg) z 20) (mulAddG3 z α hα u hu) :=
  out_eq_via_fix z (p := 64) (q := 20) (c := 84) (by decide) (by decide) (by decide) (by decide) (by decide) hα hu
    (by rw [crit_num_64]; exact (gamma_lt z (by decide)).le)
    (by rw [out_20 z hα hu, crit_num_64]; exact shiftMulG5_lt_gamma_six z hα _)
    (by rw [out_20 z hα hu]; exact (shiftMulG5_lt_gamma_six z hα _).trans (gamma_lt z (by decide)))

private theorem out_88 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 88) (mulAddG3 z α hα u hu) = (Alg).act (num (Alg) z 24) (mulAddG3 z α hα u hu) :=
  out_eq_via_fix z (p := 64) (q := 24) (c := 88) (by decide) (by decide) (by decide) (by decide) (by decide) hα hu
    (by rw [crit_num_64]; exact (gamma_lt z (by decide)).le)
    (by rw [out_24 z hα hu, crit_num_64]; exact shiftMulG5_lt_gamma_six z hα _)
    (by rw [out_24 z hα hu]; exact (shiftMulG5_lt_gamma_six z hα _).trans (gamma_lt z (by decide)))

private theorem out_76 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 76) (mulAddG3 z α hα u hu) = (Alg).act (num (Alg) z 12) (mulAddG3 z α hα u hu) :=
  out_eq_via_fix z (p := 64) (q := 12) (c := 76) (by decide) (by decide) (by decide) (by decide) (by decide) hα hu
    (by rw [crit_num_64]; exact (gamma_lt z (by decide)).le)
    (by rw [out_12 z hα hu, crit_num_64]; exact shiftMulG5_lt_gamma_six z hα _)
    (by rw [out_12 z hα hu]; exact (shiftMulG5_lt_gamma_six z hα _).trans (gamma_lt z (by decide)))

private theorem out_67 (z : Self ho) {α : Set.Iio o} (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 67) (mulAddG3 z α hα u hu) = (Alg).act (num (Alg) z 3) (mulAddG3 z α hα u hu) :=
  out_eq_via_fix z (p := 64) (q := 3) (c := 67) (by decide) (by decide) (by decide) (by decide) (by decide) hα hu
    (by rw [crit_num_64]; exact (gamma_lt z (by decide)).le)
    (by rw [out_3 z hα hu, crit_num_64]; exact shiftMulG5_lt_gamma_six z hα _)
    (by rw [out_3 z hα hu]; exact (shiftMulG5_lt_gamma_six z hα _).trans (gamma_lt z (by decide)))

/-! ### `19(u) < 2(u)` on `[σ, γ 3)` via universal supremum equivariance -/

private theorem form_sup_upper :
    Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y => ∀ i : Space o, belongs (y ()) i → objMem i (p 1) →
        ∃ w : Space o, Hierarchy.read (p 0) i = w ∧ objMem w (p 2)) := by
  apply Form.allObj
  apply Form.imp (Form.hold () (Sum.inr ()))
  apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 1))
  apply Form.exObj
  apply Form.conj (Form.value (Sum.inl (Sum.inl 0)) (Sum.inl (Sum.inr ())) (Sum.inr ()))
  exact Form.member (Sum.inr ()) (Sum.inl (Sum.inl 2))

private theorem form_sup_cofinal :
    Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y => ∀ u : Space o, belongs (y ()) u → objMem u (p 2) →
        ∃ i : Space o, belongs (y ()) i ∧ objMem i (p 1) ∧
          ∃ w : Space o, Hierarchy.read (p 0) i = w ∧ objMem u w) := by
  apply Form.allObj
  apply Form.imp (Form.hold () (Sum.inr ()))
  apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 2))
  apply Form.exObj
  apply Form.conj (Form.hold () (Sum.inr ()))
  apply Form.conj (Form.member (Sum.inr ()) (Sum.inl (Sum.inl 1)))
  apply Form.exObj
  apply Form.conj (Form.value (Sum.inl (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inr ())) (Sum.inr ()))
  exact Form.member (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ())

private theorem act_sup_of_strict_sup (g h : Self ho) {b s : Set.Iio o}
    (hupper : ∀ y : Set.Iio o, y < b → (Alg).act h y < s)
    (hcof : ∀ u : Set.Iio o, u < s → ∃ y : Set.Iio o, y < b ∧ u < (Alg).act h y) :
    (∀ w : Set.Iio o, w < (Alg).act g b → (Alg).act ((Alg).app g h) w < (Alg).act g s) ∧
    (∀ u : Set.Iio o, u < (Alg).act g s →
      ∃ w : Set.Iio o, w < (Alg).act g b ∧ u < (Alg).act ((Alg).app g h) w) := by
  obtain ⟨a, ha⟩ := Horizon.code h.val b
  have hrep := Horizon.represented g.val h.val b a ha
  have hgb : g.val.val (levels o b) = levels o ((Alg).act g b) := (Horizon.point_index g.val b).symm
  have hgs : g.val.val (levels o s) = levels o ((Alg).act g s) := (Horizon.point_index g.val s).symm
  have h1base : ∀ i : Space o, belongs (hierarchy o) i → objMem i (levels o b) →
      ∃ w : Space o, Hierarchy.read a i = w ∧ objMem w (levels o s) := by
    intro i hi hib
    obtain ⟨y, rfl⟩ := in_hierarchy.mp hi
    have hyb : y < b := level_lt.mp hib
    have hread : Hierarchy.read a (levels o y) = levels o ((Alg).act h y) := by
      have hr := ha (levels o y) hib
      exact hr.trans (Horizon.point_index h.val y).symm
    exact ⟨levels o ((Alg).act h y), hread, level_lt.mpr (hupper y hyb)⟩
  have h2base : ∀ u : Space o, belongs (hierarchy o) u → objMem u (levels o s) →
      ∃ i : Space o, belongs (hierarchy o) i ∧ objMem i (levels o b) ∧
        ∃ w : Space o, Hierarchy.read a i = w ∧ objMem u w := by
    intro u hu hus
    obtain ⟨ξ, rfl⟩ := in_hierarchy.mp hu
    obtain ⟨y, hyb, hξy⟩ := hcof ξ (level_lt.mp hus)
    have hread : Hierarchy.read a (levels o y) = levels o ((Alg).act h y) := by
      have hr := ha (levels o y) (level_lt.mpr hyb)
      exact hr.trans (Horizon.point_index h.val y).symm
    exact ⟨levels o y, in_hierarchy.mpr ⟨y, rfl⟩, level_lt.mpr hyb,
      levels o ((Alg).act h y), hread, level_lt.mpr hξy⟩
  have h1t := (Strong.form g.prop form_sup_upper ![a, levels o b, levels o s]).mp h1base
  have h2t := (Strong.form g.prop form_sup_cofinal ![a, levels o b, levels o s]).mp h2base
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1t h2t
  constructor
  · intro w hw
    have hmem : objMem (levels o w) (g.val.val (levels o b)) := by rw [hgb]; exact level_lt.mpr hw
    obtain ⟨v, hvread, hvlt⟩ := h1t (levels o w) (in_hierarchy.mpr ⟨w, rfl⟩) hmem
    have hrepw : Hierarchy.read (g.val.val a) (levels o w) =
        levels o ((Alg).act ((Alg).app g h) w) := by
      have hr := hrep (levels o w) (level_lt.mpr hw)
      exact hr.trans (Horizon.point_index ((Alg).app g h).val w).symm
    rw [← hvread, hrepw, hgs] at hvlt
    exact level_lt.mp hvlt
  · intro u hu
    have hmem : objMem (levels o u) (g.val.val (levels o s)) := by rw [hgs]; exact level_lt.mpr hu
    obtain ⟨i, hi, hib, v, hvread, huv⟩ := h2t (levels o u) (in_hierarchy.mpr ⟨u, rfl⟩) hmem
    obtain ⟨w, rfl⟩ := in_hierarchy.mp hi
    rw [hgb] at hib
    have hwb : w < (Alg).act g b := level_lt.mp hib
    have hrepw : Hierarchy.read (g.val.val a) (levels o w) =
        levels o ((Alg).act ((Alg).app g h) w) := by
      have hr := hrep (levels o w) (level_lt.mpr hwb)
      exact hr.trans (Horizon.point_index ((Alg).app g h).val w).symm
    rw [← hvread, hrepw] at huv
    exact ⟨w, hwb, level_lt.mp huv⟩

private theorem act_mu_eq_mu_app (g h : Self ho) :
    (Alg).act g (mu h) = mu ((Alg).app g h) := by
  have hk1 : (Alg).act g ((Alg).act h ((Alg).crit h)) =
      (Alg).act ((Alg).app g h) ((Alg).crit ((Alg).app g h)) := by
    rw [(Alg).crit_app, (Alg).act_app]
  obtain ⟨hup, hcof⟩ := act_sup_of_strict_sup g h (b := (Alg).act h ((Alg).crit h)) (s := mu h)
    (fun y hy => act_z_lt_mu h hy) (fun u hu => lt_mu_exists h hu)
  rw [hk1] at hup hcof
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨w, hw, hlt'⟩ := hcof (mu ((Alg).app g h)) hlt
    exact hlt'.not_ge (act_z_le_mu ((Alg).app g h) hw)
  · by_contra! hlt
    obtain ⟨w, hw, hlt'⟩ := lt_mu_exists ((Alg).app g h) hlt
    exact hlt'.not_ge (hup w hw).le

private theorem mu4_lt_mu3 (z : Self ho) : mu (num (Alg) z 4) < mu (num (Alg) z 3) := by
  have heq4 : (Alg).app (num (Alg) z 3) z = num (Alg) z 4 := rfl
  rw [← heq4, ← act_mu_eq_mu_app (num (Alg) z 3) z]
  have hc2 : (Alg).crit (num (Alg) z 2) = gamma (Alg) z 1 := crit_num_2 z
  have hc3 : (Alg).crit (num (Alg) z 3) = gamma (Alg) z 0 := by
    change (Alg).crit ((Alg).app (num (Alg) z 2) z) = gamma (Alg) z 0
    rw [(Alg).crit_app]
    exact (Alg).crit_fix (num (Alg) z 2) (gamma (Alg) z 0) (by rw [hc2]; exact gamma_lt z (by decide))
  have hk1 : (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3)) = gamma (Alg) z 2 := by
    rw [hc3]
    change (Alg).act ((Alg).app (num (Alg) z 2) z) (gamma (Alg) z 0) = gamma (Alg) z 2
    change (Alg).act (num (Alg) z 3) ((Alg).crit z) = gamma (Alg) z 2
    rw [← (Alg).crit_app (num (Alg) z 3) z, heq4]
    exact crit_num_4 z
  exact act_z_lt_mu (num (Alg) z 3) (by
    change mu z < (Alg).act (num (Alg) z 3) ((Alg).crit (num (Alg) z 3))
    rw [hk1]
    have hfix0 : (Alg).act (num (Alg) z 2) ((Alg).crit z) = (Alg).crit z :=
      (Alg).crit_fix (num (Alg) z 2) (gamma (Alg) z 0) (by rw [hc2]; exact gamma_lt z (by decide))
    have hk2_eq : (Alg).act z ((Alg).act z ((Alg).crit z)) = gamma (Alg) z 2 := by
      rw [← hk1, hc3]
      change (Alg).act z ((Alg).act z ((Alg).crit z)) = (Alg).act (num (Alg) z 3) ((Alg).crit z)
      have h1 : (Alg).act (num (Alg) z 3) ((Alg).crit z) =
          (Alg).act (num (Alg) z 2) ((Alg).act z ((Alg).crit z)) := by
        change (Alg).act ((Alg).app (num (Alg) z 2) z) ((Alg).crit z) = _
        conv_lhs => rw [← hfix0]
        rw [(Alg).act_app]
      rw [h1]
      change (Alg).act z ((Alg).act z ((Alg).crit z)) =
        (Alg).act ((Alg).app z z) ((Alg).act z ((Alg).crit z))
      rw [(Alg).act_app]
    rw [← hk2_eq]
    exact mu_lt_k2 z)

private theorem act_num_nineteen_lt_two_of_ge_sigma (z : Self ho) {x : Set.Iio o}
    (hlo : sigma z ≤ x) (hhi : x < gamma (Alg) z 3) :
    (Alg).act (num (Alg) z 19) x < (Alg).act (num (Alg) z 2) x := by
  have h3x : (Alg).act (num (Alg) z 3) x < gamma (Alg) z 5 :=
    (act_num_three_lt_gamma_five_iff z x).mpr hhi
  have h16_3x : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) x) < gamma (Alg) z 6 :=
    (act_num_sixteen_lt_gamma_six_iff z _).mpr h3x
  have h34_80 := (agree_mul_below_seven z (h16_3x.trans (gamma_lt z (by decide)))
    (a := 3) (b := 4) (c := 80) (by decide) (by decide) (by decide) (by decide) (by decide)).act
      ((Alg).act (num (Alg) z 3) x)
  rw [(Alg).act_app, act_num_80_eq_16 z h3x] at h34_80
  have h19 : (Alg).act (num (Alg) z 19) x =
      (Alg).act (num (Alg) z 3) ((Alg).act (num (Alg) z 4) x) := by
    rw [act_num_19_eq_16_3 z hhi]
    exact (h34_80 (.inr le_rfl)).symm
  rw [h19]
  obtain ⟨hup, _⟩ := act_sup_of_strict_sup (num (Alg) z 2) z (b := mu z) (s := sigma z)
    (fun y hy => act_z_lt_sigma z hy)
    (fun u hu => lt_sigma_exists z hu)
  rw [act_mu_eq_mu_app (num (Alg) z 2) z] at hup
  have h4x_lt : (Alg).act (num (Alg) z 4) x < mu (num (Alg) z 3) :=
    (act_z_lt_mu (num (Alg) z 4) (by
      change x < (Alg).act (num (Alg) z 4) (gamma (Alg) z 2)
      rwa [act_num_four_gamma_two])).trans (mu4_lt_mu3 z)
  exact (hup _ h4x_lt).trans_le (((Alg).act_strictMono (num (Alg) z 2)).monotone hlo)

end LiftingLaws

/-! ## Section 3. Stage-5-to-Stage-7 Lifting Function and Main Rigidity Theorems -/

section MainTheorems

variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}

local notation "Alg" => universeAlgebra ho

/-- Layer index in `[0, 4]` for `m ∈ 1..128` acting on `mulAddG3 z α hα u hu` (`4` = `≥ γ 7`, dead). -/
def layerOf7 (m : ℕ) : ℕ :=
  match m with
  | 16 | 32 | 48 | 64 | 80 | 96 | 112 | 128 => 0
  | 4 | 36 | 68 | 100 | 8 | 40 | 72 | 104 => 1
  | 20 | 84 | 24 | 88 | 12 | 76 | 3 | 67 => 2
  | 52 | 56 | 44 | 35 | 28 | 19 | 2 => 3
  | _ => 4

/-- Stage-5 representative letter (`0`-indexed) for each live code in `1..128`. -/
def rep5Of7 (m : ℕ) : Letters 5 :=
  match m with
  | 4 | 36 | 68 | 100 | 20 | 84 | 52 => ⟨3, by decide⟩
  | 8 | 40 | 72 | 104 | 24 | 88 | 56 => ⟨7, by decide⟩
  | 12 | 76 | 44 | 28 => ⟨11, by decide⟩
  | 3 | 67 | 35 | 19 => ⟨2, by decide⟩
  | 2 => ⟨1, by decide⟩
  | _ => ⟨0, by decide⟩

/-- Layer-3 sub-block index determined purely by `sig z 5 u` (for `u < γ 3`). -/
private def sub3Case2 (m : ℕ) : ℕ :=
  match m with
  | 52 | 56 => 0
  | 44 | 35 | 2 => 1
  | _ => 2

private def sub3Case3 (m : ℕ) : ℕ :=
  match m with
  | 52 | 56 => 0
  | 44 | 35 => 1
  | 28 | 19 => 2
  | _ => 3

def sub3Of7 (s : Signature 5) (m : ℕ) : ℕ :=
  if s.1 ⟨18, by decide⟩ then 0
  else if s.1 ⟨1, by decide⟩ then sub3Case2 m
  else sub3Case3 m

private lemma sub3Of7_eq_zero {s : Signature 5} (h : s.1 ⟨18, by decide⟩ = true) (m : ℕ) :
    sub3Of7 s m = 0 := by
  unfold sub3Of7
  rw [if_pos (by convert h)]

private lemma sub3Of7_eq_case2 {s : Signature 5} (h1 : s.1 ⟨18, by decide⟩ = false)
    (h2 : s.1 ⟨1, by decide⟩ = true) (m : ℕ) :
    sub3Of7 s m = sub3Case2 m := by
  unfold sub3Of7
  rw [if_neg (by rw [show s.1 ⟨18, _⟩ = false from h1]; decide),
      if_pos (by convert h2)]

private lemma sub3Of7_eq_case3 {s : Signature 5} (h1 : s.1 ⟨18, by decide⟩ = false)
    (h2 : s.1 ⟨1, by decide⟩ = false) (m : ℕ) :
    sub3Of7 s m = sub3Case3 m := by
  unfold sub3Of7
  rw [if_neg (by rw [show s.1 ⟨18, _⟩ = false from h1]; decide),
      if_neg (by rw [show s.1 ⟨1, _⟩ = false from h2]; decide)]

/-- Purely combinatorial, mover- and rank-independent stage-5-to-stage-7 lifting map
    on `[γ 3, γ 3 * γ 0)`. -/
def liftBand3From5 (s : Signature 5) : Signature 7 :=
  (fun a => decide (layerOf7 (a.val + 1) < 4),
   fun a b =>
     let m1 := a.val + 1
     let m2 := b.val + 1
     let l1 := layerOf7 m1
     let l2 := layerOf7 m2
     if l1 < 4 && l2 < 4 then
       if l1 < l2 then true
       else if l2 < l1 then false
       else match l1 with
         | 0 => false
         | 1 => s.2 (rep5Of7 m1) (rep5Of7 m2)
         | 2 => s.2 (rep5Of7 m1) (rep5Of7 m2)
         | 3 =>
           let b1 := sub3Of7 s m1
           let b2 := sub3Of7 s m2
           if b1 < b2 then true
           else if b2 < b1 then false
           else s.2 (rep5Of7 m1) (rep5Of7 m2)
         | _ => false
     else false)

/-- Stage-7 atlas on `[γ 3, γ 3 * γ 0)`. -/
def Band3MulG0Atlas (z : Self ho) : Set (Signature 7) :=
  {s | ∃ x : Set.Iio o,
    (gamma (Alg) z 3).val ≤ x.val ∧
    x.val < (gamma (Alg) z 3).val * (gamma (Alg) z 0).val ∧
    s = sig z 7 x}

/-- Canonical, mover- and rank-independent stage-7 atlas on `[γ 3, γ 3 * γ 0)`. -/
def canonicalBand3LowAtlas7 : Finset (Signature 7) :=
  (canonicalAtlas5.filter (fun s => s.1 ⟨2, by decide⟩)).image liftBand3From5

/-- Helper: every dead code in `1..128` sends `mulAddG3 z α hα u hu` (`α > 0`) to `≥ γ 7`. -/
private theorem dead_code_ge_seven (z : Self ho) {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ 128) (hd : layerOf7 m = 4)
    {α : Set.Iio o} (hα_pos : (0 : Ordinal.{u}) < α.val) (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    gamma (Alg) z 7 ≤ (Alg).act (num (Alg) z m) (mulAddG3 z α hα u hu) := by
  have hval : tblLookup 128 a7Tbl m 8 = 128 := by
    revert m hm1 hm2 hd; decide
  exact (ge_seven_of_value128_eq z hm1 hm2 hval).trans
    (((Alg).act_strictMono (num (Alg) z m)).monotone (gamma_three_le_mulAddG3 z hα_pos hα hu))

/-- Helper: for `u < γ 3`, `sig z 5 u` determines whether `u < γ 2`, `γ 2 ≤ u < σ`, or `σ ≤ u < γ 3`. -/
private theorem lt_gamma_two_iff_nineteen_lt (z : Self ho) {u : Set.Iio o}
    (hu : u < gamma (Alg) z 3) :
    u < gamma (Alg) z 2 ↔ (Alg).act (num (Alg) z 19) u < gamma (Alg) z 5 := by
  rw [act_num_19_eq_16_3 z hu]
  have h3_lt_g4 : (Alg).act (num (Alg) z 3) u < gamma (Alg) z 4 ↔ u < gamma (Alg) z 2 := by
    rw [← act_num_three_gamma_two z]; exact ((Alg).act_strictMono (num (Alg) z 3)).lt_iff_lt
  constructor
  · intro h
    have h3 := h3_lt_g4.mpr h
    rw [(Alg).crit_fix _ _ (by rwa [crit_num_16])]
    exact h3.trans (gamma_lt z (by decide))
  · intro h
    by_contra! hge
    have h3ge : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 3) u := by
      rw [← act_num_three_gamma_two z]
      exact ((Alg).act_strictMono (num (Alg) z 3)).monotone hge
    have h16ge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) u) := by
      rw [← act_num_sixteen_gamma_four z]
      exact ((Alg).act_strictMono (num (Alg) z 16)).monotone h3ge
    exact h.not_ge h16ge

private theorem canonical5_twelve_lt_three {s : Signature 5} (hs : s ∈ canonicalAtlas5)
    (h3 : s.1 ⟨2, by decide⟩ = true) (h2 : s.1 ⟨1, by decide⟩ = false) :
    s.2 ⟨11, by decide⟩ ⟨2, by decide⟩ = true := by
  simp only [canonicalAtlas5, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | decide | (exfalso; revert h3 h2; decide)

private theorem twelve_lt_three_of_ge_sigma (z : Self ho) {u : Set.Iio o}
    (hhi : u < gamma (Alg) z 3) (hge : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 2) u) :
    (Alg).act (num (Alg) z 12) u < (Alg).act (num (Alg) z 3) u := by
  have hmem : sig z 5 u ∈ canonicalAtlas5 := by
    rw [← Finset.mem_coe, ← atlas_eq_canonical5 z]; exact ⟨u, rfl⟩
  have h3 : (sig z 5 u).1 ⟨2, by decide⟩ = true := by
    change decide (output z 5 ⟨2, by decide⟩ u < gamma (Alg) z 5) = true
    exact decide_eq_true ((act_num_three_lt_gamma_five_iff z u).mpr hhi)
  have h2 : (sig z 5 u).1 ⟨1, by decide⟩ = false := by
    change decide (output z 5 ⟨1, by decide⟩ u < gamma (Alg) z 5) = false
    exact decide_eq_false hge.not_gt
  have h12_3 : (sig z 5 u).2 ⟨11, by decide⟩ ⟨2, by decide⟩ = true :=
    canonical5_twelve_lt_three hmem h3 h2
  simp only [sig, decide_eq_true_eq] at h12_3
  exact h12_3.1

private theorem lt_sigma_iff_two_lt_g5 (z : Self ho) {u : Set.Iio o} :
    u < sigma z ↔ (Alg).act (num (Alg) z 2) u < gamma (Alg) z 5 := by
  rw [← act_num_two_lt_gamma_five_iff z u]

/-- Layer-by-layer exact output formula for any live code `a : Letters 7` on `mulAddG3 z α hα u hu`. -/
private theorem out_lt_gamma_seven_of_layer (z : Self ho)
    {α : Set.Iio o} (hα_pos : (0 : Ordinal.{u}) < α.val) (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) (a : Letters 7) :
    output z 7 a (mulAddG3 z α hα u hu) < gamma (Alg) z 7 ↔ layerOf7 (a.val + 1) < 4 := by
  have hm1 : 1 ≤ a.val + 1 := by omega
  have hm2 : a.val + 1 ≤ 128 := by omega
  by_cases h : layerOf7 (a.val + 1) < 4
  · refine ⟨fun _ => h, fun _ => ?_⟩
    have hcases : a.val + 1 ∈ ([16,32,48,64,80,96,112,128,4,36,68,100,8,40,72,104,20,84,24,88,12,76,3,67,52,56,44,35,28,19,2] : List ℕ) := by
      have : ∀ m, 1 ≤ m → m ≤ 128 → layerOf7 m < 4 →
          m ∈ ([16,32,48,64,80,96,112,128,4,36,68,100,8,40,72,104,20,84,24,88,12,76,3,67,52,56,44,35,28,19,2] : List ℕ) := by decide
      exact this _ hm1 hm2 h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
    change (Alg).act (num (Alg) z (a.val + 1)) (mulAddG3 z α hα u hu) < gamma (Alg) z 7
    rcases hcases with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
    · rw [he, show (16 : ℕ) = 16 * 1 from rfl, act_num_16k_mulAddG3 z (by decide) (by decide) hα hu]; exact (mulAddG3_lt_gamma_four z hα hu).trans (gamma_lt z (by decide))
    · rw [he, show (32 : ℕ) = 16 * 2 from rfl, act_num_16k_mulAddG3 z (by decide) (by decide) hα hu]; exact (mulAddG3_lt_gamma_four z hα hu).trans (gamma_lt z (by decide))
    · rw [he, show (48 : ℕ) = 16 * 3 from rfl, act_num_16k_mulAddG3 z (by decide) (by decide) hα hu]; exact (mulAddG3_lt_gamma_four z hα hu).trans (gamma_lt z (by decide))
    · rw [he, show (64 : ℕ) = 16 * 4 from rfl, act_num_16k_mulAddG3 z (by decide) (by decide) hα hu]; exact (mulAddG3_lt_gamma_four z hα hu).trans (gamma_lt z (by decide))
    · rw [he, show (80 : ℕ) = 16 * 5 from rfl, act_num_16k_mulAddG3 z (by decide) (by decide) hα hu]; exact (mulAddG3_lt_gamma_four z hα hu).trans (gamma_lt z (by decide))
    · rw [he, show (96 : ℕ) = 16 * 6 from rfl, act_num_16k_mulAddG3 z (by decide) (by decide) hα hu]; exact (mulAddG3_lt_gamma_four z hα hu).trans (gamma_lt z (by decide))
    · rw [he, show (112 : ℕ) = 16 * 7 from rfl, act_num_16k_mulAddG3 z (by decide) (by decide) hα hu]; exact (mulAddG3_lt_gamma_four z hα hu).trans (gamma_lt z (by decide))
    · rw [he, show (128 : ℕ) = 16 * 8 from rfl, act_num_16k_mulAddG3 z (by decide) (by decide) hα hu]; exact (mulAddG3_lt_gamma_four z hα hu).trans (gamma_lt z (by decide))
    · rw [he, out_4 z hα hu]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_36 z hα hu, out_4 z hα hu]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_68 z hα hu, out_4 z hα hu]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_100 z hα hu, out_4 z hα hu]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_8 z hα hu]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_40 z hα hu, out_8 z hα hu]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_72 z hα hu, out_8 z hα hu]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_104 z hα hu, out_8 z hα hu]; exact (shiftMulG4_lt_gamma_five z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_20 z hα hu]; exact (shiftMulG5_lt_gamma_six z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_84 z hα hu, out_20 z hα hu]; exact (shiftMulG5_lt_gamma_six z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_24 z hα hu]; exact (shiftMulG5_lt_gamma_six z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_88 z hα hu, out_24 z hα hu]; exact (shiftMulG5_lt_gamma_six z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_12 z hα hu]; exact (shiftMulG5_lt_gamma_six z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_76 z hα hu, out_12 z hα hu]; exact (shiftMulG5_lt_gamma_six z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_3 z hα hu]; exact (shiftMulG5_lt_gamma_six z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_67 z hα hu, out_3 z hα hu]; exact (shiftMulG5_lt_gamma_six z hα _).trans (gamma_lt z (by decide))
    · rw [he, out_52 z hα hu]; exact shiftMulG6_lt_gamma_seven z hα _
    · rw [he, out_56 z hα hu]; exact shiftMulG6_lt_gamma_seven z hα _
    · rw [he, out_44 z hα hu]; exact shiftMulG6_lt_gamma_seven z hα _
    · rw [he, out_35 z hα hu]; exact shiftMulG6_lt_gamma_seven z hα _
    · rw [he, out_28 z hα hu]; exact shiftMulG6_lt_gamma_seven z hα _
    · rw [he, out_19 z hα hu]; exact shiftMulG6_lt_gamma_seven z hα _
    · rw [he, out_2 z hα hu]; exact shiftMulG6_lt_gamma_seven z hα _
  · refine ⟨fun hlt => ?_, fun h' => (h h').elim⟩
    have h4 : layerOf7 (a.val + 1) = 4 := by
      have : ∀ m, 1 ≤ m → m ≤ 128 → ¬ layerOf7 m < 4 → layerOf7 m = 4 := by decide
      exact this _ hm1 hm2 h
    exact (hlt.not_ge (dead_code_ge_seven z hm1 hm2 h4 hα_pos hα hu)).elim

/-- **Exact Stage-5-to-Stage-7 Multiplicative-Additive Shifting Theorem (`sig_seven_mul_add_gamma_three`)**:
    For every limit rank `o`, strong mover `z : Self ho`, `0 < α < γ z 0`, and `u < γ z 3`,
    `sig z 7 (mulAddG3 z α hα u hu) = liftBand3From5 (sig z 5 u)`. -/
theorem sig_seven_mul_add_gamma_three (z : Self ho)
    {α : Set.Iio o} (hα_pos : (0 : Ordinal.{u}) < α.val) (hα : α < gamma (Alg) z 0)
    {u : Set.Iio o} (hu : u < gamma (Alg) z 3) :
    sig z 7 (mulAddG3 z α hα u hu) = liftBand3From5 (sig z 5 u) := by
  have hlt_all := out_lt_gamma_seven_of_layer z hα_pos hα hu
  have hval_live : ∀ a : Letters 7, layerOf7 (a.val + 1) < 4 →
      output z 7 a (mulAddG3 z α hα u hu) < gamma (Alg) z 7 :=
    fun a ha => (hlt_all a).mpr ha
  ext a b
  · simp only [sig, liftBand3From5, decide_eq_decide]
    exact hlt_all a
  · simp only [sig, liftBand3From5]
    by_cases h1 : layerOf7 (a.val + 1) < 4
    · by_cases h2 : layerOf7 (b.val + 1) < 4
      · simp only [decide_eq_true h1, decide_eq_true h2, Bool.and_self, ↓reduceIte]
        have ho1 : output z 7 a (mulAddG3 z α hα u hu) < gamma (Alg) z 7 := hval_live a h1
        have ho2 : output z 7 b (mulAddG3 z α hα u hu) < gamma (Alg) z 7 := hval_live b h2
        simp only [ho1, ho2, true_and]
        have hband : ∀ c : Letters 7, layerOf7 (c.val + 1) < 4 →
            (layerOf7 (c.val + 1) = 0 → output z 7 c (mulAddG3 z α hα u hu) = mulAddG3 z α hα u hu) ∧
            (layerOf7 (c.val + 1) = 1 → (gamma (Alg) z 4).val ≤ (output z 7 c (mulAddG3 z α hα u hu)).val ∧
              output z 7 c (mulAddG3 z α hα u hu) < gamma (Alg) z 5) ∧
            (layerOf7 (c.val + 1) = 2 → (gamma (Alg) z 5).val ≤ (output z 7 c (mulAddG3 z α hα u hu)).val ∧
              output z 7 c (mulAddG3 z α hα u hu) < gamma (Alg) z 6) ∧
            (layerOf7 (c.val + 1) = 3 → (gamma (Alg) z 6).val ≤ (output z 7 c (mulAddG3 z α hα u hu)).val ∧
              output z 7 c (mulAddG3 z α hα u hu) < gamma (Alg) z 7) := by
          intro c hc
          have hc1 : 1 ≤ c.val + 1 := by omega
          have hc2 : c.val + 1 ≤ 128 := by omega
          have hmem : c.val + 1 ∈ ([16,32,48,64,80,96,112,128,4,36,68,100,8,40,72,104,20,84,24,88,12,76,3,67,52,56,44,35,28,19,2] : List ℕ) := by
            have : ∀ m, 1 ≤ m → m ≤ 128 → layerOf7 m < 4 →
                m ∈ ([16,32,48,64,80,96,112,128,4,36,68,100,8,40,72,104,20,84,24,88,12,76,3,67,52,56,44,35,28,19,2] : List ℕ) := by decide
            exact this _ hc1 hc2 hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          change (layerOf7 (c.val + 1) = 0 → (Alg).act (num (Alg) z (c.val + 1)) (mulAddG3 z α hα u hu) = mulAddG3 z α hα u hu) ∧
            (layerOf7 (c.val + 1) = 1 → (gamma (Alg) z 4).val ≤ ((Alg).act (num (Alg) z (c.val + 1)) (mulAddG3 z α hα u hu)).val ∧
              (Alg).act (num (Alg) z (c.val + 1)) (mulAddG3 z α hα u hu) < gamma (Alg) z 5) ∧
            (layerOf7 (c.val + 1) = 2 → (gamma (Alg) z 5).val ≤ ((Alg).act (num (Alg) z (c.val + 1)) (mulAddG3 z α hα u hu)).val ∧
              (Alg).act (num (Alg) z (c.val + 1)) (mulAddG3 z α hα u hu) < gamma (Alg) z 6) ∧
            (layerOf7 (c.val + 1) = 3 → (gamma (Alg) z 6).val ≤ ((Alg).act (num (Alg) z (c.val + 1)) (mulAddG3 z α hα u hu)).val ∧
              (Alg).act (num (Alg) z (c.val + 1)) (mulAddG3 z α hα u hu) < gamma (Alg) z 7)
          rcases hmem with he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he | he
          · rw [he]; exact ⟨fun _ => act_num_16k_mulAddG3 z (k := 1) (by decide) (by decide) hα hu, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he]; exact ⟨fun _ => act_num_16k_mulAddG3 z (k := 2) (by decide) (by decide) hα hu, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he]; exact ⟨fun _ => act_num_16k_mulAddG3 z (k := 3) (by decide) (by decide) hα hu, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he]; exact ⟨fun _ => act_num_16k_mulAddG3 z (k := 4) (by decide) (by decide) hα hu, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he]; exact ⟨fun _ => act_num_16k_mulAddG3 z (k := 5) (by decide) (by decide) hα hu, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he]; exact ⟨fun _ => act_num_16k_mulAddG3 z (k := 6) (by decide) (by decide) hα hu, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he]; exact ⟨fun _ => act_num_16k_mulAddG3 z (k := 7) (by decide) (by decide) hα hu, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he]; exact ⟨fun _ => act_num_16k_mulAddG3 z (k := 8) (by decide) (by decide) hα hu, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_4 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG4_lt_gamma_five z hα _⟩, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_36 z hα hu, out_4 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG4_lt_gamma_five z hα _⟩, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_68 z hα hu, out_4 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG4_lt_gamma_five z hα _⟩, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_100 z hα hu, out_4 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG4_lt_gamma_five z hα _⟩, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_8 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG4_lt_gamma_five z hα _⟩, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_40 z hα hu, out_8 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG4_lt_gamma_five z hα _⟩, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_72 z hα hu, out_8 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG4_lt_gamma_five z hα _⟩, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_104 z hα hu, out_8 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG4_lt_gamma_five z hα _⟩, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_20 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG5_lt_gamma_six z hα _⟩, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_84 z hα hu, out_20 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG5_lt_gamma_six z hα _⟩, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_24 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG5_lt_gamma_six z hα _⟩, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_88 z hα hu, out_24 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG5_lt_gamma_six z hα _⟩, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_12 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG5_lt_gamma_six z hα _⟩, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_76 z hα hu, out_12 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG5_lt_gamma_six z hα _⟩, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_3 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG5_lt_gamma_six z hα _⟩, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_67 z hα hu, out_3 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG5_lt_gamma_six z hα _⟩, by intro h; simp [layerOf7] at h⟩
          · rw [he, out_52 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG6_lt_gamma_seven z hα _⟩⟩
          · rw [he, out_56 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG6_lt_gamma_seven z hα _⟩⟩
          · rw [he, out_44 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG6_lt_gamma_seven z hα _⟩⟩
          · rw [he, out_35 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG6_lt_gamma_seven z hα _⟩⟩
          · rw [he, out_28 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG6_lt_gamma_seven z hα _⟩⟩
          · rw [he, out_19 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG6_lt_gamma_seven z hα _⟩⟩
          · rw [he, out_2 z hα hu]; exact ⟨by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, by intro h; simp [layerOf7] at h, fun _ => ⟨(le_mul_of_pos hα_pos).trans le_self_add, shiftMulG6_lt_gamma_seven z hα _⟩⟩
        have hlt_of_layer : ∀ {c d : Letters 7},
            layerOf7 (c.val + 1) < layerOf7 (d.val + 1) → layerOf7 (d.val + 1) < 4 →
            output z 7 c (mulAddG3 z α hα u hu) < output z 7 d (mulAddG3 z α hα u hu) := by
          intro c d hcd hd
          have hc : layerOf7 (c.val + 1) < 4 := hcd.trans hd
          have hbc := hband c hc
          have hbd := hband d hd
          rcases (show layerOf7 (c.val + 1) = 0 ∨ layerOf7 (c.val + 1) = 1 ∨ layerOf7 (c.val + 1) = 2 by omega) with hl | hl | hl
          · have heq := hbc.1 hl
            rw [heq]
            have hlt4 := mulAddG3_lt_gamma_four z hα hu
            rcases (show layerOf7 (d.val + 1) = 1 ∨ layerOf7 (d.val + 1) = 2 ∨ layerOf7 (d.val + 1) = 3 by omega) with hd' | hd' | hd'
            · exact hlt4.trans_le (hbd.2.1 hd').1
            · exact (hlt4.trans (gamma_lt z (by decide))).trans_le (hbd.2.2.1 hd').1
            · exact (hlt4.trans (gamma_lt z (by decide))).trans_le (hbd.2.2.2 hd').1
          · have hlt5 := (hbc.2.1 hl).2
            rcases (show layerOf7 (d.val + 1) = 2 ∨ layerOf7 (d.val + 1) = 3 by omega) with hd' | hd'
            · exact hlt5.trans_le (hbd.2.2.1 hd').1
            · exact (hlt5.trans (gamma_lt z (by decide))).trans_le (hbd.2.2.2 hd').1
          · have hlt6 := (hbc.2.2.1 hl).2
            have hd' : layerOf7 (d.val + 1) = 3 := by omega
            exact hlt6.trans_le (hbd.2.2.2 hd').1
        by_cases hlt : layerOf7 (a.val + 1) < layerOf7 (b.val + 1)
        · simp only [hlt, ↓reduceIte, decide_eq_true (hlt_of_layer hlt h2), and_true]
        · by_cases hgt : layerOf7 (b.val + 1) < layerOf7 (a.val + 1)
          · simp only [hlt, hgt, ↓reduceIte, decide_eq_false (hlt_of_layer hgt h1).not_gt, and_true]
          · have heq : layerOf7 (a.val + 1) = layerOf7 (b.val + 1) := by omega
            simp only [heq]
            match hb : layerOf7 (b.val + 1) with
            | 0 =>
              rw [(hband a (by omega)).1 (heq.trans hb), (hband b h2).1 hb]
              simp
            | 1 =>
              have hval1 : ∀ c : Letters 7, layerOf7 (c.val + 1) = 1 →
                  (output z 7 c (mulAddG3 z α hα u hu)).val =
                    (gamma (Alg) z 4).val * α.val + (output z 5 (rep5Of7 (c.val + 1)) u).val ∧
                  output z 5 (rep5Of7 (c.val + 1)) u < gamma (Alg) z 5 := by
                intro c hc
                have hm : c.val + 1 ∈ ([4,36,68,100,8,40,72,104] : List ℕ) := by
                  have : ∀ m, 1 ≤ m → m ≤ 128 → layerOf7 m = 1 →
                      m ∈ ([4,36,68,100,8,40,72,104] : List ℕ) := by decide
                  exact this _ (by omega) (by omega) hc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                change ((Alg).act (num (Alg) z (c.val + 1)) (mulAddG3 z α hα u hu)).val =
                  (gamma (Alg) z 4).val * α.val + (output z 5 (rep5Of7 (c.val + 1)) u).val ∧
                  output z 5 (rep5Of7 (c.val + 1)) u < gamma (Alg) z 5
                rcases hm with he | he | he | he | he | he | he | he
                · rw [he, out_4 z hα hu]; exact ⟨rfl, ((act_num_four_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))⟩
                · rw [he, out_36 z hα hu, out_4 z hα hu]; exact ⟨rfl, ((act_num_four_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))⟩
                · rw [he, out_68 z hα hu, out_4 z hα hu]; exact ⟨rfl, ((act_num_four_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))⟩
                · rw [he, out_100 z hα hu, out_4 z hα hu]; exact ⟨rfl, ((act_num_four_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))⟩
                · rw [he, out_8 z hα hu]; exact ⟨rfl, ((act_num_eight_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))⟩
                · rw [he, out_40 z hα hu, out_8 z hα hu]; exact ⟨rfl, ((act_num_eight_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))⟩
                · rw [he, out_72 z hα hu, out_8 z hα hu]; exact ⟨rfl, ((act_num_eight_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))⟩
                · rw [he, out_104 z hα hu, out_8 z hα hu]; exact ⟨rfl, ((act_num_eight_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))⟩
              obtain ⟨ha_v, ha_lt⟩ := hval1 a (heq.trans hb)
              obtain ⟨hb_v, hb_lt⟩ := hval1 b hb
              simp only [ha_lt, hb_lt, and_true, lt_irrefl, ↓reduceIte, decide_eq_decide]
              change (output z 7 a (mulAddG3 z α hα u hu)).val < (output z 7 b (mulAddG3 z α hα u hu)).val ↔
                (output z 5 (rep5Of7 (a.val + 1)) u).val < (output z 5 (rep5Of7 (b.val + 1)) u).val
              rw [ha_v, hb_v, add_lt_add_iff_left]
            | 2 =>
              have hval2 : ∀ c : Letters 7, layerOf7 (c.val + 1) = 2 →
                  (output z 7 c (mulAddG3 z α hα u hu)).val =
                    (gamma (Alg) z 5).val * α.val + (output z 5 (rep5Of7 (c.val + 1)) u).val ∧
                  output z 5 (rep5Of7 (c.val + 1)) u < gamma (Alg) z 5 := by
                intro c hc
                have hm : c.val + 1 ∈ ([20,84,24,88,12,76,3,67] : List ℕ) := by
                  have : ∀ m, 1 ≤ m → m ≤ 128 → layerOf7 m = 2 →
                      m ∈ ([20,84,24,88,12,76,3,67] : List ℕ) := by decide
                  exact this _ (by omega) (by omega) hc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                change ((Alg).act (num (Alg) z (c.val + 1)) (mulAddG3 z α hα u hu)).val =
                  (gamma (Alg) z 5).val * α.val + (output z 5 (rep5Of7 (c.val + 1)) u).val ∧
                  output z 5 (rep5Of7 (c.val + 1)) u < gamma (Alg) z 5
                rcases hm with he | he | he | he | he | he | he | he
                · rw [he, out_20 z hα hu]; exact ⟨rfl, ((act_num_four_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))⟩
                · rw [he, out_84 z hα hu, out_20 z hα hu]; exact ⟨rfl, ((act_num_four_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))⟩
                · rw [he, out_24 z hα hu]; exact ⟨rfl, ((act_num_eight_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))⟩
                · rw [he, out_88 z hα hu, out_24 z hα hu]; exact ⟨rfl, ((act_num_eight_lt_gamma_four_iff z u).mpr hu).trans (gamma_lt z (by decide))⟩
                · rw [he, out_12 z hα hu]; exact ⟨rfl, (act_num_twelve_lt_gamma_five_iff z u).mpr hu⟩
                · rw [he, out_76 z hα hu, out_12 z hα hu]; exact ⟨rfl, (act_num_twelve_lt_gamma_five_iff z u).mpr hu⟩
                · rw [he, out_3 z hα hu]; exact ⟨rfl, (act_num_three_lt_gamma_five_iff z u).mpr hu⟩
                · rw [he, out_67 z hα hu, out_3 z hα hu]; exact ⟨rfl, (act_num_three_lt_gamma_five_iff z u).mpr hu⟩
              obtain ⟨ha_v, ha_lt⟩ := hval2 a (heq.trans hb)
              obtain ⟨hb_v, hb_lt⟩ := hval2 b hb
              simp only [ha_lt, hb_lt, and_true, lt_irrefl, ↓reduceIte, decide_eq_decide]
              change (output z 7 a (mulAddG3 z α hα u hu)).val < (output z 7 b (mulAddG3 z α hα u hu)).val ↔
                (output z 5 (rep5Of7 (a.val + 1)) u).val < (output z 5 (rep5Of7 (b.val + 1)) u).val
              rw [ha_v, hb_v, add_lt_add_iff_left]
            | 3 =>
              let off3 : Letters 7 → Set.Iio o := fun c =>
                match c.val + 1 with
                | 52 => (Alg).act (num (Alg) z 4) u
                | 56 => (Alg).act (num (Alg) z 8) u
                | 44 => (Alg).act (num (Alg) z 12) u
                | 35 => (Alg).act (num (Alg) z 3) u
                | 28 => (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) u)
                | 19 => (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) u)
                | _ => (Alg).act (num (Alg) z 2) u
              have hoff3 : ∀ c : Letters 7, layerOf7 (c.val + 1) = 3 →
                  (output z 7 c (mulAddG3 z α hα u hu)).val = (gamma (Alg) z 6).val * α.val + (off3 c).val := by
                intro c hc
                have hm : c.val + 1 ∈ ([52,56,44,35,28,19,2] : List ℕ) := by
                  have : ∀ m, 1 ≤ m → m ≤ 128 → layerOf7 m = 3 →
                      m ∈ ([52,56,44,35,28,19,2] : List ℕ) := by decide
                  exact this _ (by omega) (by omega) hc
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                change ((Alg).act (num (Alg) z (c.val + 1)) (mulAddG3 z α hα u hu)).val =
                  (gamma (Alg) z 6).val * α.val + (off3 c).val
                rcases hm with he | he | he | he | he | he | he
                · rw [he, out_52 z hα hu]; simp [off3, he]; rfl
                · rw [he, out_56 z hα hu]; simp [off3, he]; rfl
                · rw [he, out_44 z hα hu]; simp [off3, he]; rfl
                · rw [he, out_35 z hα hu]; simp [off3, he]; rfl
                · rw [he, out_28 z hα hu]; simp [off3, he]; rfl
                · rw [he, out_19 z hα hu]; simp [off3, he]; rfl
                · rw [he, out_2 z hα hu]; simp [off3, he]; rfl
              simp only [and_true]
              change decide (output z 7 a (mulAddG3 z α hα u hu) < output z 7 b (mulAddG3 z α hα u hu)) = _
              have hdec3 : decide (output z 7 a (mulAddG3 z α hα u hu) < output z 7 b (mulAddG3 z α hα u hu)) =
                  decide (off3 a < off3 b) := by
                rw [decide_eq_decide]
                change (output z 7 a (mulAddG3 z α hα u hu)).val < (output z 7 b (mulAddG3 z α hα u hu)).val ↔
                  (off3 a).val < (off3 b).val
                rw [hoff3 a (heq.trans hb), hoff3 b hb, add_lt_add_iff_left]
              rw [hdec3]
              have h4_lt : (Alg).act (num (Alg) z 4) u < gamma (Alg) z 4 := (act_num_four_lt_gamma_four_iff z u).mpr hu
              have h8_lt : (Alg).act (num (Alg) z 8) u < gamma (Alg) z 4 := (act_num_eight_lt_gamma_four_iff z u).mpr hu
              have h12_lt5 : (Alg).act (num (Alg) z 12) u < gamma (Alg) z 5 := (act_num_twelve_lt_gamma_five_iff z u).mpr hu
              have h3_lt5 : (Alg).act (num (Alg) z 3) u < gamma (Alg) z 5 := (act_num_three_lt_gamma_five_iff z u).mpr hu
              by_cases hu2 : u < gamma (Alg) z 2
              · -- Case 1: u < γ 2
                have h19_true : (sig z 5 u).1 ⟨18, by decide⟩ = true := by
                  change decide (output z 5 ⟨18, by decide⟩ u < gamma (Alg) z 5) = true
                  exact decide_eq_true ((lt_gamma_two_iff_nineteen_lt z hu).mp hu2)
                have h3_lt4 : (Alg).act (num (Alg) z 3) u < gamma (Alg) z 4 := by
                  rw [← act_num_three_gamma_two z]; exact (Alg).act_strictMono _ hu2
                have h12_lt4 : (Alg).act (num (Alg) z 12) u < gamma (Alg) z 4 := by
                  rw [← act_num_twelve_gamma_two z]; exact (Alg).act_strictMono _ hu2
                have h2_lt4 : (Alg).act (num (Alg) z 2) u < gamma (Alg) z 4 := by
                  rw [← act_num_two_gamma_two z]; exact (Alg).act_strictMono _ hu2
                have hoff_eq : ∀ c : Letters 7, layerOf7 (c.val + 1) = 3 →
                    off3 c = output z 5 (rep5Of7 (c.val + 1)) u ∧
                    output z 5 (rep5Of7 (c.val + 1)) u < gamma (Alg) z 5 := by
                  intro c hc
                  have hm : c.val + 1 ∈ ([52,56,44,35,28,19,2] : List ℕ) := by
                    have : ∀ m, 1 ≤ m → m ≤ 128 → layerOf7 m = 3 →
                        m ∈ ([52,56,44,35,28,19,2] : List ℕ) := by decide
                    exact this _ (by omega) (by omega) hc
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                  rcases hm with he | he | he | he | he | he | he
                  · simp [off3, rep5Of7, he, output]; exact h4_lt.trans (gamma_lt z (i := 4) (j := 5) (by decide))
                  · simp [off3, rep5Of7, he, output]; exact h8_lt.trans (gamma_lt z (i := 4) (j := 5) (by decide))
                  · simp [off3, rep5Of7, he, output]; exact h12_lt5
                  · simp [off3, rep5Of7, he, output]; exact h3_lt5
                  · simp [off3, rep5Of7, he, output]
                    exact ⟨(Alg).crit_fix _ _ (by rwa [crit_num_16]), h12_lt5⟩
                  · simp [off3, rep5Of7, he, output]
                    exact ⟨(Alg).crit_fix _ _ (by rwa [crit_num_16]), h3_lt5⟩
                  · simp [off3, rep5Of7, he, output]; exact h2_lt4.trans (gamma_lt z (by decide))
                obtain ⟨hea, hpa⟩ := hoff_eq a (heq.trans hb)
                obtain ⟨heb, hpb⟩ := hoff_eq b hb
                have hzero := sub3Of7_eq_zero h19_true
                simp only [sig] at hzero
                simp only [hzero, lt_irrefl, ↓reduceIte, hea, heb, hpa, hpb, and_true]
              · push Not at hu2
                have h19_false : (sig z 5 u).1 ⟨18, by decide⟩ = false := by
                  change decide (output z 5 ⟨18, by decide⟩ u < gamma (Alg) z 5) = false
                  exact decide_eq_false (fun hlt => hu2.not_gt ((lt_gamma_two_iff_nineteen_lt z hu).mpr hlt))
                have h3_ge4 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 3) u := by
                  rw [← act_num_three_gamma_two z]; exact ((Alg).act_strictMono _).monotone hu2
                have h12_ge4 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 12) u := by
                  rw [← act_num_twelve_gamma_two z]; exact ((Alg).act_strictMono _).monotone hu2
                have h2_ge4 : gamma (Alg) z 4 ≤ (Alg).act (num (Alg) z 2) u := by
                  rw [← act_num_two_gamma_two z]; exact ((Alg).act_strictMono _).monotone hu2
                have h19_ge5 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) u) := by
                  rw [← act_num_sixteen_gamma_four z]; exact ((Alg).act_strictMono _).monotone h3_ge4
                have h28_ge5 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) u) := by
                  rw [← act_num_sixteen_gamma_four z]; exact ((Alg).act_strictMono _).monotone h12_ge4
                have hm_sub : ∀ c : Letters 7, layerOf7 (c.val + 1) = 3 →
                    c.val + 1 ∈ ([52,56,44,35,28,19,2] : List ℕ) := by
                  intro c hc
                  have : ∀ m, 1 ≤ m → m ≤ 128 → layerOf7 m = 3 →
                      m ∈ ([52,56,44,35,28,19,2] : List ℕ) := by decide
                  exact this _ (by omega) (by omega) hc
                have hma := hm_sub a (heq.trans hb)
                have hmb := hm_sub b hb
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hma hmb
                by_cases hus : u < sigma z
                · -- Case 2: γ 2 ≤ u < σ (`2(u) < γ 5`)
                  have h2_lt5 : (Alg).act (num (Alg) z 2) u < gamma (Alg) z 5 :=
                    (lt_sigma_iff_two_lt_g5 z).mp hus
                  have h2_true : (sig z 5 u).1 ⟨1, by decide⟩ = true := by
                    change decide (output z 5 ⟨1, by decide⟩ u < gamma (Alg) z 5) = true
                    exact decide_eq_true h2_lt5
                  have hbd : ∀ c : Letters 7, layerOf7 (c.val + 1) = 3 →
                      (sub3Case2 (c.val + 1) = 0 → off3 c < gamma (Alg) z 4) ∧
                      (sub3Case2 (c.val + 1) = 1 → gamma (Alg) z 4 ≤ off3 c ∧ off3 c < gamma (Alg) z 5) ∧
                      (sub3Case2 (c.val + 1) = 2 → gamma (Alg) z 5 ≤ off3 c) := by
                    intro c hc
                    have hmc := hm_sub c hc
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmc
                    rcases hmc with he | he | he | he | he | he | he <;>
                      simp [sub3Case2, off3, he]
                    · exact h4_lt
                    · exact h8_lt
                    · exact ⟨h12_ge4, h12_lt5⟩
                    · exact ⟨h3_ge4, h3_lt5⟩
                    · exact h28_ge5
                    · exact h19_ge5
                    · exact ⟨h2_ge4, h2_lt5⟩
                  have hsub_lt : ∀ {c d : Letters 7}, layerOf7 (c.val + 1) = 3 → layerOf7 (d.val + 1) = 3 →
                      sub3Case2 (c.val + 1) < sub3Case2 (d.val + 1) → off3 c < off3 d := by
                    intro c d hc hd hlt'
                    have hbc := hbd c hc
                    have hbd' := hbd d hd
                    have hle2 : ∀ m ∈ ([52,56,44,35,28,19,2] : List ℕ), sub3Case2 m ≤ 2 := by decide
                    have hdle := hle2 _ (hm_sub d hd)
                    rcases (show sub3Case2 (c.val + 1) = 0 ∨ sub3Case2 (c.val + 1) = 1 by omega) with h0 | h1'
                    · by_cases hd1 : sub3Case2 (d.val + 1) = 1
                      · exact (hbc.1 h0).trans_le (hbd'.2.1 hd1).1
                      · have hd2 : sub3Case2 (d.val + 1) = 2 := by omega
                        exact ((hbc.1 h0).trans (gamma_lt z (by decide))).trans_le (hbd'.2.2 hd2)
                    · have hd2 : sub3Case2 (d.val + 1) = 2 := by omega
                      exact (hbc.2.1 h1').2.trans_le (hbd'.2.2 hd2)
                  have hsub_eq := sub3Of7_eq_case2 h19_false h2_true
                  simp only [sig] at hsub_eq
                  simp only [hsub_eq, lt_irrefl, ↓reduceIte]
                  by_cases hs1 : sub3Case2 (a.val + 1) < sub3Case2 (b.val + 1)
                  · simp only [hs1, ↓reduceIte, decide_eq_true (hsub_lt (heq.trans hb) hb hs1)]
                  · by_cases hs2 : sub3Case2 (b.val + 1) < sub3Case2 (a.val + 1)
                    · simp only [hs1, hs2, ↓reduceIte, decide_eq_false (hsub_lt hb (heq.trans hb) hs2).not_gt]
                    · simp only [hs1, hs2, ↓reduceIte]
                      have hseq : sub3Case2 (a.val + 1) = sub3Case2 (b.val + 1) := by omega
                      rcases hma with hea | hea | hea | hea | hea | hea | hea <;>
                      rcases hmb with heb | heb | heb | heb | heb | heb | heb <;>
                      simp [sub3Case2, hea, heb] at hseq ⊢ <;>
                      simp [off3, rep5Of7, hea, heb, output, h4_lt.trans (gamma_lt z (i := 4) (j := 5) (by decide)),
                        h8_lt.trans (gamma_lt z (i := 4) (j := 5) (by decide)), h12_lt5, h3_lt5, h2_lt5,
                        ((Alg).act_strictMono (num (Alg) z 16)).lt_iff_lt]
                · -- Case 3: σ ≤ u < γ 3 (`2(u) ≥ γ 5`)
                  push Not at hus
                  have h2_ge5 : gamma (Alg) z 5 ≤ (Alg).act (num (Alg) z 2) u := by
                    by_contra! hlt'
                    exact hus.not_gt ((lt_sigma_iff_two_lt_g5 z).mpr hlt')
                  have h2_false : (sig z 5 u).1 ⟨1, by decide⟩ = false := by
                    change decide (output z 5 ⟨1, by decide⟩ u < gamma (Alg) z 5) = false
                    exact decide_eq_false h2_ge5.not_gt
                  have h19_lt_2 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 3) u) <
                      (Alg).act (num (Alg) z 2) u := by
                    rw [← act_num_19_eq_16_3 z hu]
                    exact act_num_nineteen_lt_two_of_ge_sigma z hus hu
                  have h12_lt_3 : (Alg).act (num (Alg) z 12) u < (Alg).act (num (Alg) z 3) u :=
                    twelve_lt_three_of_ge_sigma z hu h2_ge5
                  have h28_lt_2 : (Alg).act (num (Alg) z 16) ((Alg).act (num (Alg) z 12) u) <
                      (Alg).act (num (Alg) z 2) u :=
                    (((Alg).act_strictMono (num (Alg) z 16)).lt_iff_lt.mpr h12_lt_3).trans h19_lt_2
                  have hsub_lt : ∀ {c d : Letters 7}, layerOf7 (c.val + 1) = 3 → layerOf7 (d.val + 1) = 3 →
                      sub3Case3 (c.val + 1) < sub3Case3 (d.val + 1) → off3 c < off3 d := by
                    intro c d hc hd hlt'
                    have hmc := hm_sub c hc
                    have hmd := hm_sub d hd
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmc hmd
                    rcases hmc with hec | hec | hec | hec | hec | hec | hec <;>
                    rcases hmd with hed | hed | hed | hed | hed | hed | hed <;>
                    simp [sub3Case3, hec, hed] at hlt' <;>
                    simp [off3, hec, hed]
                    · exact h4_lt.trans_le h12_ge4
                    · exact h4_lt.trans_le h3_ge4
                    · exact (h4_lt.trans (gamma_lt z (i := 4) (j := 5) (by decide))).trans_le h28_ge5
                    · exact (h4_lt.trans (gamma_lt z (i := 4) (j := 5) (by decide))).trans_le h19_ge5
                    · exact (h4_lt.trans (gamma_lt z (i := 4) (j := 5) (by decide))).trans_le h2_ge5
                    · exact h8_lt.trans_le h12_ge4
                    · exact h8_lt.trans_le h3_ge4
                    · exact (h8_lt.trans (gamma_lt z (i := 4) (j := 5) (by decide))).trans_le h28_ge5
                    · exact (h8_lt.trans (gamma_lt z (i := 4) (j := 5) (by decide))).trans_le h19_ge5
                    · exact (h8_lt.trans (gamma_lt z (i := 4) (j := 5) (by decide))).trans_le h2_ge5
                    · exact h12_lt5.trans_le h28_ge5
                    · exact h12_lt5.trans_le h19_ge5
                    · exact h12_lt5.trans_le h2_ge5
                    · exact h3_lt5.trans_le h28_ge5
                    · exact h3_lt5.trans_le h19_ge5
                    · exact h3_lt5.trans_le h2_ge5
                    · exact h28_lt_2
                    · exact h19_lt_2
                  have hsub_eq := sub3Of7_eq_case3 h19_false h2_false
                  simp only [sig] at hsub_eq
                  simp only [hsub_eq, lt_irrefl, ↓reduceIte]
                  by_cases hs1 : sub3Case3 (a.val + 1) < sub3Case3 (b.val + 1)
                  · simp only [hs1, ↓reduceIte, decide_eq_true (hsub_lt (heq.trans hb) hb hs1)]
                  · by_cases hs2 : sub3Case3 (b.val + 1) < sub3Case3 (a.val + 1)
                    · simp only [hs1, hs2, ↓reduceIte, decide_eq_false (hsub_lt hb (heq.trans hb) hs2).not_gt]
                    · simp only [hs1, hs2, ↓reduceIte]
                      have hseq : sub3Case3 (a.val + 1) = sub3Case3 (b.val + 1) := by omega
                      rcases hma with hea | hea | hea | hea | hea | hea | hea <;>
                      rcases hmb with heb | heb | heb | heb | heb | heb | heb <;>
                      simp [sub3Case3, hea, heb] at hseq ⊢ <;>
                      simp [off3, rep5Of7, hea, heb, output, h4_lt.trans (gamma_lt z (i := 4) (j := 5) (by decide)),
                        h8_lt.trans (gamma_lt z (i := 4) (j := 5) (by decide)), h12_lt5, h3_lt5,
                        ((Alg).act_strictMono (num (Alg) z 16)).lt_iff_lt]
            | n + 4 => omega
      · simp only [decide_eq_true h1, decide_eq_false h2, Bool.and_false]
        have ho2 : ¬ output z 7 b (mulAddG3 z α hα u hu) < gamma (Alg) z 7 := fun h => h2 ((hlt_all b).mp h)
        exact decide_eq_false (fun h => ho2 h.2.2)
    · simp only [decide_eq_false h1, Bool.false_and]
      have ho1 : ¬ output z 7 a (mulAddG3 z α hα u hu) < gamma (Alg) z 7 := fun h => h1 ((hlt_all a).mp h)
      exact decide_eq_false (fun h => ho1 h.2.1)

/-- Exact identification of `Band3MulG0Atlas z` with `↑canonicalBand3LowAtlas7`. -/
theorem band3MulG0Atlas_eq_canonical (z : Self ho) :
    Band3MulG0Atlas z = (canonicalBand3LowAtlas7 : Set (Signature 7)) := by
  ext s
  simp only [Band3MulG0Atlas, canonicalBand3LowAtlas7, Finset.mem_coe, Finset.mem_image,
    Finset.mem_filter, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, hlo, hhi, rfl⟩
    have hg0_pos : (0 : Ordinal.{u}) < (gamma (Alg) z 0).val :=
      Ordinal.omega0_pos.trans (Strong.above_omega (a := z.val) z.prop)
    have hg3_pos : (0 : Ordinal.{u}) < (gamma (Alg) z 3).val :=
      hg0_pos.trans (gamma_lt z (by decide))
    have hg3_ne : (gamma (Alg) z 3).val ≠ 0 := hg3_pos.ne'
    let αval := x.val / (gamma (Alg) z 3).val
    let uval := x.val % (gamma (Alg) z 3).val
    have hα_lt : αval < (gamma (Alg) z 0).val := (Ordinal.lt_mul_iff_div_lt hg3_ne).mp hhi
    have hu_lt : uval < (gamma (Alg) z 3).val := Ordinal.mod_lt x.val hg3_ne
    have hdecomp : (gamma (Alg) z 3).val * αval + uval = x.val := Ordinal.div_add_mod x.val (gamma (Alg) z 3).val
    have hα_pos : (0 : Ordinal.{u}) < αval := by
      by_contra! hle
      have h0 : αval = 0 := nonpos_iff_eq_zero.mp hle
      rw [h0, mul_zero, zero_add] at hdecomp
      exact (hdecomp.symm ▸ hu_lt).not_ge hlo
    let α : Set.Iio o := ⟨αval, hα_lt.trans (gamma (Alg) z 0).prop⟩
    let u : Set.Iio o := ⟨uval, hu_lt.trans (gamma (Alg) z 3).prop⟩
    have hx_eq : x = mulAddG3 z α hα_lt u hu_lt := Subtype.ext hdecomp.symm
    refine ⟨sig z 5 u, ⟨?_, ?_⟩, ?_⟩
    · rw [← Finset.mem_coe, ← atlas_eq_canonical5 z]; exact ⟨u, rfl⟩
    · change decide (output z 5 ⟨2, by decide⟩ u < gamma (Alg) z 5) = true
      exact decide_eq_true ((act_num_three_lt_gamma_five_iff z u).mpr hu_lt)
    · rw [hx_eq, sig_seven_mul_add_gamma_three z hα_pos hα_lt hu_lt]
  · rintro ⟨t, ⟨ht, h3⟩, rfl⟩
    rw [← Finset.mem_coe, ← atlas_eq_canonical5 z] at ht
    obtain ⟨u, rfl⟩ := ht
    change decide (output z 5 ⟨2, by decide⟩ u < gamma (Alg) z 5) = true at h3
    have hu : u < gamma (Alg) z 3 := (act_num_three_lt_gamma_five_iff z u).mp (of_decide_eq_true h3)
    have h1_lt_w : (1 : Ordinal.{u}) < Ordinal.omega0 := by simp
    have h2_lt_w : (2 : Ordinal.{u}) < Ordinal.omega0 := by
      simpa [Nat.cast_ofNat] using Ordinal.natCast_lt_omega0 2
    have hw_lt_g0 : Ordinal.omega0 < (gamma (Alg) z 0).val :=
      Strong.above_omega (a := z.val) z.prop
    have h1_lt_g0 : (1 : Ordinal.{u}) < (gamma (Alg) z 0).val := h1_lt_w.trans hw_lt_g0
    let oneIio : Set.Iio o := ⟨1, h1_lt_g0.trans (gamma (Alg) z 0).prop⟩
    have h1_pos : (0 : Ordinal.{u}) < oneIio.val := zero_lt_one
    refine ⟨mulAddG3 z oneIio h1_lt_g0 u hu, gamma_three_le_mulAddG3 z h1_pos h1_lt_g0 hu, ?_,
      (sig_seven_mul_add_gamma_three z h1_pos h1_lt_g0 hu).symm⟩
    show (gamma (Alg) z 3).val * 1 + u.val < (gamma (Alg) z 3).val * (gamma (Alg) z 0).val
    rw [mul_one]
    have h2_lt_g0 : (2 : Ordinal.{u}) < (gamma (Alg) z 0).val := h2_lt_w.trans hw_lt_g0
    have hg3_pos : (0 : Ordinal.{u}) < (gamma (Alg) z 3).val :=
      (Ordinal.omega0_pos.trans hw_lt_g0).trans (gamma_lt z (i := 0) (j := 3) (by decide))
    calc (gamma (Alg) z 3).val + u.val
        < (gamma (Alg) z 3).val + (gamma (Alg) z 3).val := (add_lt_add_iff_left _).mpr hu
      _ = (gamma (Alg) z 3).val * 2 := (Ordinal.mul_two _).symm
      _ < (gamma (Alg) z 3).val * (gamma (Alg) z 0).val := mul_lt_mul_of_pos_left h2_lt_g0 hg3_pos

/-- **Unconditional Cross-Rank Band Rigidity (`band3MulG0Atlas_seven_eq`)**:
    For any two limit ordinals `o, o'` and any two strong movers `z : Self ho`, `z' : Self ho'`,
    the stage-7 signature atlas on `[γ 3, γ 3 * γ 0)` is completely identical. -/
theorem band3MulG0Atlas_seven_eq {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    Band3MulG0Atlas z = Band3MulG0Atlas z' := by
  rw [band3MulG0Atlas_eq_canonical z, band3MulG0Atlas_eq_canonical z']

/-- **Separating-Point Exclusion (`separating_not_in_band3_mul_g0_stage_seven`)**:
    No stage-7 separating point between any two strong movers at any two limit ranks
    lies in `[γ z 3, γ z 3 * γ z 0)`. -/
theorem separating_not_in_band3_mul_g0_stage_seven {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hsep : sig z 7 x ∉ Atlas z' 7) :
    ¬ ((gamma (Alg) z 3).val ≤ x.val ∧
       x.val < (gamma (Alg) z 3).val * (gamma (Alg) z 0).val) := by
  rintro ⟨hlo, hhi⟩
  have hmem : sig z 7 x ∈ Band3MulG0Atlas z := ⟨x, hlo, hhi, rfl⟩
  rw [band3MulG0Atlas_seven_eq z z'] at hmem
  obtain ⟨y, _, _, hsig⟩ := hmem
  exact hsep ⟨y, hsig.symm⟩

end MainTheorems

#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeMulG0Seven.sig_seven_mul_add_gamma_three
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeMulG0Seven.band3MulG0Atlas_eq_canonical
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeMulG0Seven.band3MulG0Atlas_seven_eq
#print axioms LogicUnity.CrossRepo.GeminiRecoverBandThreeMulG0Seven.separating_not_in_band3_mul_g0_stage_seven
