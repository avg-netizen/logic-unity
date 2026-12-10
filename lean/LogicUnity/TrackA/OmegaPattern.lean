import LogicUnity.TrackA.TransferRange

/-!
# LogicUnity.TrackA.OmegaPattern

The fundamental sequences of three patterns of rank `φ(ω, 0)` (notes A-R25).

The pattern `Σ_ω = N(0) N(3) N(0) C(2,5)` (six rows) reaches, by three transient steps of
Qi's operations, a pattern of limit type whose `m`-th term is

    N(0) N(3) N(0) N(5) C(5,6) T(5,6,7)^(2^m)

(executed, `code/relocate.py`). These terms have rows `N`, `C`, `T`; here their terms
`omegaSeq r n` are evaluated: rank `φ(n, 0)` for `n ≥ 1`, with supremum `φ(ω, 0)` along
any unbounded sequence of `n`.

* `rank_omegaSeq` — `HasRankU3 (omegaSeq r n) (veblen n 0)` for `0 < n`, `t3 r < ω ^ ω`.
* `sigmaOmega_limit`, `thetaOmega_limit`, `sigmaOneOmega_limit` — the three sequences.
-/

namespace LogicUnity.TrackA

open Ordinal Order U3

theorem D_succ_zero (n : ℕ) : D (n + 1) 0 = veblen ((n : Ordinal.{0}) + 1) 0 := by
  have e : D (n + 1) 0 = S n 0 := by
    show Hier (D n) (ω ^ (0 : Ordinal.{0})) 0 = _
    rw [opow_zero]; rfl
  rw [e, S_zero]

/-- A unit at an empty node whose limit forest is `n` transfer markers. -/
def markers (n : ℕ) : U3 := .unit .nil (trs n)

theorem t3_markers {n : ℕ} (hn : 0 < n) : t3 (markers n) = veblen (n : Ordinal.{0}) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero hn.ne'
  show op3 (trs (k + 1)) 0 = _
  rw [op3_trs, Nat.cast_succ]; exact D_succ_zero k

/-- Roots `r`, then a root whose child carries the unit with `n` markers. -/
def omegaSeq (r : U3) (n : ℕ) : U3 := .child r (.child .nil (markers n))

theorem top_omegaSeq {r : U3} (hr : Top r) (n : ℕ) : Top (omegaSeq r n) :=
  Top.child hr (Mid.child Mid.nil (Ok.unit Ok.nil (okF_trs n)))

theorem t3_omegaSeq {r : U3} (hlt : t3 r < ω ^ ω) {n : ℕ} (hn : 0 < n) :
    t3 (omegaSeq r n) = veblen (n : Ordinal.{0}) 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_succ_of_ne_zero hn.ne'
  show t3 r + ω ^ ((0 : Ordinal.{0}) + ω ^ t3 (markers (k + 1))) = _
  rw [t3_markers (Nat.succ_pos k), Nat.cast_succ, zero_add, opow_veblen_succ, opow_veblen_succ]
  have h1 : (ω : Ordinal.{0}) ≤ veblen ((k : Ordinal.{0}) + 1) 0 := by
    have := opow_le_opow_right omega0_pos (Order.one_le_iff_pos.2
      (veblen_pos : (0 : Ordinal.{0}) < veblen ((k : Ordinal.{0}) + 1) 0))
    rwa [opow_one, opow_veblen_succ] at this
  have h2 : ω ^ ω ≤ veblen ((k : Ordinal.{0}) + 1) 0 := by
    have := opow_le_opow_right omega0_pos h1
    rwa [opow_veblen_succ] at this
  exact add_of_omega0_opow_le hlt h2

/-- **The patterns `… C T^n` have rank `φ(n, 0)`.** -/
theorem rank_omegaSeq {r : U3} (hr : Top r) (hlt : t3 r < ω ^ ω) {n : ℕ} (hn : 0 < n) :
    HasRankU3 (omegaSeq r n) (veblen (n : Ordinal.{0}) 0) := by
  rw [← t3_omegaSeq hlt hn]; exact theorem_J3 (top_omegaSeq hr n).ok

/-- Along any unbounded sequence of levels the supremum is `φ(ω, 0)`. -/
theorem iSup_veblen_nat {f : ℕ → ℕ} (hf : ∀ m, m ≤ f m) :
    ⨆ m : ℕ, veblen ((f m : ℕ) : Ordinal.{0}) 0 = veblen ω 0 := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro m
    exact veblen_zero_le_veblen_zero.2 (natCast_lt_omega0 _).le
  · rw [← iSup_veblen_succ]
    apply Ordinal.iSup_le
    intro k
    have h : (k : Ordinal.{0}) + 1 ≤ ((f (k + 1) : ℕ) : Ordinal.{0}) := by
      rw [← Nat.cast_succ]; exact Nat.cast_le.2 (hf (k + 1))
    exact (veblen_zero_le_veblen_zero.2 h).trans
      (Ordinal.le_iSup (fun m : ℕ => veblen ((f m : ℕ) : Ordinal.{0}) 0) (k + 1))

/-- A root with one child: the canonical pattern of ω. -/
def rootOmega : U3 := .child .nil (.child .nil .nil)

theorem top_rootOmega : Top rootOmega := Top.child Top.nil (Mid.child Mid.nil Ok.nil)

theorem t3_rootOmega : t3 rootOmega = ω := by
  show (0 : Ordinal.{0}) + ω ^ ((0 : Ordinal.{0}) + ω ^ (0 : Ordinal.{0})) = ω
  simp only [zero_add, opow_zero, opow_one]

/-- A leaf root, then a root with one child. -/
def rootOneOmega : U3 := .child (.child .nil .nil) (.child .nil .nil)

theorem top_rootOneOmega : Top rootOneOmega :=
  Top.child (Top.child Top.nil Mid.nil) (Mid.child Mid.nil Ok.nil)

theorem t3_rootOneOmega : t3 rootOneOmega = ω := by
  show ((0 : Ordinal.{0}) + ω ^ (0 : Ordinal.{0})) +
    ω ^ ((0 : Ordinal.{0}) + ω ^ (0 : Ordinal.{0})) = ω
  simp only [zero_add, opow_zero, opow_one, one_add_omega0]

theorem omega_lt_opow : (ω : Ordinal.{0}) < ω ^ ω := by
  have := (opow_lt_opow_iff_right one_lt_omega0).2 one_lt_omega0
  rwa [opow_one] at this

/-- **The fundamental sequence of `Σ_ω = N(0) N(3) N(0) C(2,5)`**: ranks `φ(2^m, 0)`,
supremum `φ(ω, 0)`. -/
theorem sigmaOmega_limit :
    (∀ m : ℕ, HasRankU3 (omegaSeq rootOmega (2 ^ m)) (veblen ((2 ^ m : ℕ) : Ordinal.{0}) 0)) ∧
    ⨆ m : ℕ, veblen ((2 ^ m : ℕ) : Ordinal.{0}) 0 = veblen ω 0 :=
  ⟨fun m => rank_omegaSeq top_rootOmega (t3_rootOmega ▸ omega_lt_opow) (Nat.two_pow_pos m),
    iSup_veblen_nat fun _ => Nat.lt_two_pow_self.le⟩

/-- **The fundamental sequence of `Θ_ω = N(0) N(3) C(3,4) T(3,4,5) N(6)`.** -/
theorem thetaOmega_limit :
    (∀ m : ℕ, HasRankU3 (omegaSeq .nil (2 ^ m)) (veblen ((2 ^ m : ℕ) : Ordinal.{0}) 0)) ∧
    ⨆ m : ℕ, veblen ((2 ^ m : ℕ) : Ordinal.{0}) 0 = veblen ω 0 :=
  ⟨fun m => rank_omegaSeq Top.nil (opow_pos _ omega0_pos) (Nat.two_pow_pos m),
    iSup_veblen_nat fun _ => Nat.lt_two_pow_self.le⟩

/-- **The fundamental sequence of `N(0) N(0) N(4) N(0) C(2,6)`**: ranks `φ(2^m + 1, 0)`. -/
theorem sigmaOneOmega_limit :
    (∀ m : ℕ, HasRankU3 (omegaSeq rootOneOmega (2 ^ m + 1))
      (veblen ((2 ^ m + 1 : ℕ) : Ordinal.{0}) 0)) ∧
    ⨆ m : ℕ, veblen ((2 ^ m + 1 : ℕ) : Ordinal.{0}) 0 = veblen ω 0 :=
  ⟨fun _ => rank_omegaSeq top_rootOneOmega (t3_rootOneOmega ▸ omega_lt_opow) (Nat.succ_pos _),
    iSup_veblen_nat fun _ => Nat.lt_two_pow_self.le.trans (Nat.le_succ _)⟩

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.sigmaOmega_limit
#print axioms LogicUnity.TrackA.thetaOmega_limit
#print axioms LogicUnity.TrackA.sigmaOneOmega_limit
