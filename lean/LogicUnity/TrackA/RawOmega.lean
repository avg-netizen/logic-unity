import LogicUnity.TrackA.RawRank3
import LogicUnity.TrackA.OmegaPattern

/-!
# LogicUnity.TrackA.RawOmega

Ranks of literal patterns under Qi's operations on their rows (notes A-R27).

The patterns `Σ_k` (k roots and the base-critical continuation row) and `Σ_ω` are outside
the class of `RawRank3.lean` — their last row has critical point at the base row 2 — but
three transient steps, computed here by the kernel, lead into it (for `Σ_ω`: to a pattern
whose terms are in it).

* `raw_rank_sigma2`, `raw_rank_sigma3`, `raw_rank_sigma4` — ranks `ε₀`, `φ(2,0)`, `φ(3,0)`.
* `raw_rank_sigmaOmega` — the six-row pattern
  `(0,1,2)/1 (0,1,2,3)/1 (0,1,2,3,4)/2 (0,1,2,3,4,5)/3 (0,1,2,5,6)/2 (2,5,6,7)/1`
  has rank `φ(ω, 0)`.
-/

namespace LogicUnity.TrackA.Raw

open Ordinal U3

/-- Three transient steps. -/
theorem rank_trans3 {p p1 p2 p3 : Pat} {α : Ordinal.{0}} (c0 : case p = .M) (m0 : M p = some p1)
    (c1 : case p1 = .M) (m1 : M p1 = some p2) (c2 : case p2 = .M) (m2 : M p2 = some p3)
    (h : HasRankRaw p3 α) : HasRankRaw p α :=
  HasRankRaw.trans c0 m0 (HasRankRaw.trans c1 m1 (HasRankRaw.trans c2 m2 h))

/-! ### `Σ_2`, `Σ_3`, `Σ_4` -/

theorem top_sigmaEnd (k : ℕ) : Top (sigmaEnd k) :=
  Top.child (top_rep3 Top.nil Mid.nil (k + 1))
    (Mid.child Mid.nil (Ok.unit Ok.nil (OkF.root (okF_trs k) Ok.nil)))

/-- The end pattern of `Σ_{k+2}` has rank `φ(k+1, 0)` on its literal rows, for every `k`. -/
theorem raw_rank_sigmaEnd (k : ℕ) :
    HasRankRaw (pat3 (sigmaEnd k)) (veblen ((k : Ordinal.{0}) + 1) 0) := by
  rw [← t3_sigmaEnd]; exact raw_theorem_J3 (top_sigmaEnd k)

/-- **`Σ_2` has rank `ε₀`.** -/
theorem raw_rank_sigma2 :
    HasRankRaw [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 4, 5], 2),
      ([2, 4, 5, 6], 1)] (veblen 1 0) := by
  have h := raw_rank_sigmaEnd 0
  have e : pat3 (sigmaEnd 0) = [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 4, 5], 2), ([0, 1, 2, 4, 5, 6], 3), ([4, 5, 6, 7], 1), ([0, 1, 2, 6, 7, 8], 3)] := by
    decide
  have c : ((0 : ℕ) : Ordinal.{0}) + 1 = 1 := by norm_num
  rw [e, c] at h
  exact rank_trans3 (by decide)
    (by decide : M _ = some [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 4, 5], 2), ([0, 1, 2, 4, 5, 6], 3), ([0, 1, 2, 4, 5, 6, 7], 3)])
    (by decide)
    (by decide : M _ = some [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 4, 5], 2), ([0, 1, 2, 4, 5, 6], 3), ([4, 5, 6, 7], 1), ([4, 5, 6, 7, 8], 2)])
    (by decide) (by decide) h

/-- **`Σ_3` has rank `φ(2, 0)`.** -/
theorem raw_rank_sigma3 :
    HasRankRaw [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 4, 5], 2),
      ([0, 1, 2, 5, 6], 2), ([2, 5, 6, 7], 1)] (veblen 2 0) := by
  have h := raw_rank_sigmaEnd 1
  have e : pat3 (sigmaEnd 1) = [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 4, 5], 2), ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 5, 6, 7], 3), ([5, 6, 7, 8], 1),
      ([5, 6, 7, 8, 9], 2), ([0, 1, 2, 7, 9, 10], 3)] := by
    decide
  have c : ((1 : ℕ) : Ordinal.{0}) + 1 = 2 := by norm_num
  rw [e, c] at h
  exact rank_trans3 (by decide)
    (by decide : M _ = some [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 4, 5], 2), ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 5, 6, 7], 3),
      ([0, 1, 2, 5, 6, 7, 8], 3)])
    (by decide)
    (by decide : M _ = some [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 4, 5], 2), ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 5, 6, 7], 3), ([5, 6, 7, 8], 1),
      ([5, 6, 7, 8, 9], 2), ([5, 6, 7, 9, 10], 2)])
    (by decide) (by decide) h

/-- **`Σ_4` has rank `φ(3, 0)`.** -/
theorem raw_rank_sigma4 :
    HasRankRaw [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 4, 5], 2),
      ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 6, 7], 2), ([2, 6, 7, 8], 1)] (veblen 3 0) := by
  have h := raw_rank_sigmaEnd 2
  have e : pat3 (sigmaEnd 2) = [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 4, 5], 2), ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 6, 7], 2), ([0, 1, 2, 6, 7, 8], 3),
      ([6, 7, 8, 9], 1), ([6, 7, 8, 9, 10], 2), ([6, 7, 8, 10, 11], 2),
      ([0, 1, 2, 8, 11, 12], 3)] := by
    decide
  have c : ((2 : ℕ) : Ordinal.{0}) + 1 = 3 := by norm_num
  rw [e, c] at h
  exact rank_trans3 (by decide)
    (by decide : M _ = some [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 4, 5], 2), ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 6, 7], 2), ([0, 1, 2, 6, 7, 8], 3),
      ([0, 1, 2, 6, 7, 8, 9], 3)])
    (by decide)
    (by decide : M _ = some [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 4, 5], 2), ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 6, 7], 2), ([0, 1, 2, 6, 7, 8], 3),
      ([6, 7, 8, 9], 1), ([6, 7, 8, 9, 10], 2), ([6, 7, 8, 10, 11], 2), ([6, 7, 8, 11, 12], 2)])
    (by decide) (by decide) h

/-! ### `Σ_ω` -/

theorem app3_trs (N : ℕ) : ∀ M : ℕ, app3 (trs N) (trs M) = trs (N + M)
  | 0 => rfl
  | M + 1 => by
    show U3.tr (app3 (trs N) (trs M)) = U3.tr (trs (N + M))
    rw [app3_trs N M]

theorem dbl_trs : ∀ (m N : ℕ), dbl m (trs N) = trs (N * 2 ^ m)
  | 0, N => by simp [dbl]
  | m + 1, N => by
    show dbl m (app3 (trs N) (trs N)) = _
    rw [app3_trs, dbl_trs m (N + N)]
    have e : (N + N) * 2 ^ m = N * 2 ^ (m + 1) := by ring
    rw [e]

/-- The rows of the end pattern of `Σ_ω` before its transfer row. -/
def preOmega : Pat :=
  [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3),
    ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 5, 6, 7], 3), ([5, 6, 7, 8], 1)]

/-- The end pattern of `Σ_ω`: its last row is a limit row under the transfer row. -/
def piOmega : Pat := preOmega ++ [([5, 6, 7, 8, 9], 2), ([0, 1, 2, 8, 9, 10], 3)]

theorem pat3_omegaSeq (n : ℕ) :
    pat3 (omegaSeq rootOmega n) = preOmega ++ enc3 (trs n) 7 5 6 8 := rfl

/-- The `m`-th term of the end pattern: `2^m` transfer rows. -/
theorem E_piOmega (m : ℕ) : E piOmega m = some (pat3 (omegaSeq rootOmega (2 ^ m))) := by
  have e : piOmega = (preOmega ++ enc3 (trs 1) 7 5 6 8) ++ [([0, 1, 2, 8, 9, 10], 3)] := rfl
  have h8 : fromEnd [0, 1, 2, 8, 9, 10] 3 = 8 := rfl
  rw [e, E_concat, h8,
    Eiter_block3 (pre := preOmega) (a := 7) (u := 5) (v := 6) (a0 := 8) rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) m (trs 1), dbl_trs, one_mul, pat3_omegaSeq]

/-- **The six-row pattern `Σ_ω` has rank `φ(ω, 0)` under Qi's operations on its literal
rows.** -/
theorem raw_rank_sigmaOmega :
    HasRankRaw [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2), ([0, 1, 2, 3, 4, 5], 3),
      ([0, 1, 2, 5, 6], 2), ([2, 5, 6, 7], 1)] (veblen ω 0) := by
  have hlim : HasRankRaw piOmega (⨆ m : ℕ, veblen ((2 ^ (m + 1) : ℕ) : Ordinal.{0}) 0) :=
    HasRankRaw.lim (fun m => veblen ((2 ^ (m + 1) : ℕ) : Ordinal.{0}) 0)
      (fun m => pat3 (omegaSeq rootOmega (2 ^ (m + 1)))) (by decide)
      (fun m => E_piOmega (m + 1)) (fun m => by
        have h := raw_theorem_J3 (top_omegaSeq top_rootOmega (2 ^ (m + 1)))
        rwa [t3_omegaSeq (t3_rootOmega ▸ omega_lt_opow) (Nat.two_pow_pos _)] at h)
  have hs : (⨆ m : ℕ, veblen ((2 ^ (m + 1) : ℕ) : Ordinal.{0}) 0) = veblen ω 0 :=
    iSup_veblen_nat (f := fun m => 2 ^ (m + 1)) fun m =>
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m))
  rw [hs] at hlim
  exact rank_trans3 (by decide)
    (by decide : M _ = some [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 3, 4, 5], 3), ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 5, 6, 7], 3),
      ([0, 1, 2, 5, 6, 7, 8], 3)])
    (by decide)
    (by decide : M _ = some [([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([0, 1, 2, 3, 4], 2),
      ([0, 1, 2, 3, 4, 5], 3), ([0, 1, 2, 5, 6], 2), ([0, 1, 2, 5, 6, 7], 3), ([5, 6, 7, 8], 1),
      ([5, 6, 7, 8, 9], 2), ([5, 6, 7, 8, 9, 10], 3)])
    (by decide) (by decide : M _ = some piOmega) hlim

end LogicUnity.TrackA.Raw

#print axioms LogicUnity.TrackA.Raw.raw_rank_sigma4
#print axioms LogicUnity.TrackA.Raw.raw_rank_sigmaOmega
