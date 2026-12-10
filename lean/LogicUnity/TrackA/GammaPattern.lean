import LogicUnity.TrackA.RankFive
import LogicUnity.TrackA.MarkerRange

/-!
# LogicUnity.TrackA.GammaPattern

A term of rank `Γ₀` (notes A-R32): the term of the end pattern of the seven-row pattern
`N(0) N(3) N(0) N(0) C(2,6)` (LU-A-C11) — a unit at an empty node whose limit forest is a
marker with a pending copy, followed by a leaf limit row.

* `t5_pendUnits` — `n` units, each with the marker with a pending copy, have value
  `pendSeq n` (`0, φ(ω,0), φ(φ(ω,0),0), …`).
* `rank_pendUnits` — and that is their rank.
* `rank_gamma5` — that unit, placed on a child of a root, has rank `Γ₀`.
* `rank_gammaEnd` — the term of the end pattern itself (with its three roots) has rank
  exactly `Γ₀`.
-/

namespace LogicUnity.TrackA

open Ordinal Order U5

/-- Root, child, and on the child the items `X`. -/
def place5 (X : U5) : U5 := .child .nil (.child .nil X)

theorem ok_place5 {X : U5} (h : Ok X) : Ok (place5 X) := Ok.child Ok.nil (Ok.child Ok.nil h)

theorem t5_place5 (X : U5) : t5 (place5 X) = ω ^ ω ^ t5 X := by
  show (0 : Ordinal.{0}) + ω ^ ((0 : Ordinal.{0}) + ω ^ t5 X) = _
  rw [zero_add, zero_add]

/-- The limit forest "one marker with a pending copy". -/
def pendMarker : U5 := .trc .nil .nil

theorem okF_pendMarker : OkF pendMarker := OkF.trc OkF.nil Ok.nil

/-- Its operator: at a node of value `s`, `ω ^ ω ^ s` markers. -/
theorem op5_pendMarker (s : Ordinal.{0}) : op5 pendMarker s = DD (ω ^ ω ^ s) s := by
  show MH (fun t : Ordinal.{0} => t + ω ^ t) (ω ^ ((0 : Ordinal.{0}) + ω ^ s)) s = _
  rw [zero_add, MH_start]

theorem iter_pendMarker : ∀ n : ℕ, (op5 pendMarker)^[n] 0 = pendSeq n
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', iter_pendMarker n, op5_pendMarker]; rfl

/-- `n` units with the marker with a pending copy, at an empty node. -/
def pendUnits (n : ℕ) : U5 := repUnit5 n .nil pendMarker

theorem ok_pendUnits (n : ℕ) : Ok (pendUnits n) := ok_repUnit5 Ok.nil okF_pendMarker n

theorem t5_pendUnits (n : ℕ) : t5 (pendUnits n) = pendSeq n := by
  show t5 (repUnit5 n .nil pendMarker) = _
  rw [t5_repUnit5]
  exact iter_pendMarker n

theorem pendSeq_eps (j : ℕ) : ω ^ pendSeq (j + 1) = pendSeq (j + 1) := by
  rw [pendSeq_succ]; exact gamSeq_eps j

/-- **The terms of the fundamental sequence have ranks `φ(ω,0), φ(φ(ω,0),0), …`.** -/
theorem rank_pendUnits (j : ℕ) : HasRankU5 (place5 (pendUnits (j + 1))) (gamSeq j) := by
  have h := theorem_J5 (ok_place5 (ok_pendUnits (j + 1)))
  rwa [t5_place5, t5_pendUnits, pendSeq_eps, pendSeq_eps, pendSeq_succ] at h

theorem iSup_pendSeq_all : ⨆ n : ℕ, pendSeq n = Γ₀ := by
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro n
    cases n with
    | zero => exact zero_le
    | succ n =>
      rw [← iSup_pendSeq]
      exact Ordinal.le_iSup (fun j : ℕ => pendSeq (j + 1)) n
  · rw [← iSup_pendSeq]
    apply Ordinal.iSup_le
    intro j
    exact Ordinal.le_iSup pendSeq (j + 1)

/-- The unit at an empty node: marker with a pending copy, then a leaf limit row. -/
def gammaUnit : U5 := .unit .nil (.child pendMarker .nil)

theorem ok_gammaUnit : Ok gammaUnit := Ok.unit Ok.nil (OkF.root okF_pendMarker Ok.nil)

theorem t5_gammaUnit : t5 gammaUnit = Γ₀ := by
  show Hier (op5 pendMarker) (ω ^ (0 : Ordinal.{0})) 0 = _
  rw [opow_zero, Hier_one]
  have e : (fun n : ℕ => (op5 pendMarker)^[n] 0) = pendSeq := funext iter_pendMarker
  rw [e]
  exact iSup_pendSeq_all

/-- **The term of the end pattern of `N(0) N(3) N(0) N(0) C(2,6)` has rank `Γ₀`.** -/
theorem rank_gamma5 : HasRankU5 (place5 gammaUnit) Γ₀ := by
  have h := theorem_J5 (ok_place5 ok_gammaUnit)
  rwa [t5_place5, t5_gammaUnit, opow_gam, opow_gam] at h

/-- Its rank is exactly `Γ₀`. -/
theorem rank_gamma5_iff (α : Ordinal.{0}) : HasRankU5 (place5 gammaUnit) α ↔ α = Γ₀ :=
  ⟨fun h => hasRankU5_unique h rank_gamma5, fun h => h ▸ rank_gamma5⟩

/-! ### The end pattern itself -/

/-- The roots before the last root of the end pattern: a root with a child, a root. -/
def gammaRoots : U5 := .child (.child .nil (.child .nil .nil)) .nil

/-- The term of the end pattern of `N(0) N(3) N(0) N(0) C(2,6)`:
`N(0) N(3) N(0) N(0) N(6) C(6,7) T(6,7,8) K(6,7,8,9) N(8)`. -/
def gammaEnd : U5 := .child gammaRoots (.child .nil gammaUnit)

theorem ok_gammaEnd : Ok gammaEnd :=
  Ok.child (Ok.child (Ok.child Ok.nil (Ok.child Ok.nil Ok.nil)) Ok.nil)
    (Ok.child Ok.nil ok_gammaUnit)

theorem t5_gammaRoots : t5 gammaRoots = ω + 1 := by
  show ((0 : Ordinal.{0}) + ω ^ ((0 : Ordinal.{0}) + ω ^ (0 : Ordinal.{0}))) + ω ^ (0 : Ordinal.{0})
    = ω + 1
  simp only [zero_add, opow_zero, opow_one]

theorem omega_lt_gam : (ω : Ordinal.{0}) < Γ₀ :=
  lt_of_le_of_lt omega_le_eps0 (veblen_lt_gam one_lt_gam gam_pos)

theorem t5_gammaEnd : t5 gammaEnd = Γ₀ := by
  show t5 gammaRoots + ω ^ ((0 : Ordinal.{0}) + ω ^ t5 gammaUnit) = Γ₀
  rw [t5_gammaRoots, t5_gammaUnit, zero_add, opow_gam, opow_gam]
  have h : (ω : Ordinal.{0}) + 1 < ω ^ (Γ₀ : Ordinal.{0}) := by
    rw [opow_gam]; exact prin_gam omega_lt_gam one_lt_gam
  exact add_of_omega0_opow_le h (le_of_eq opow_gam)

/-- **The term of the end pattern of the seven-row pattern has rank exactly `Γ₀`.** -/
theorem rank_gammaEnd (α : Ordinal.{0}) : HasRankU5 gammaEnd α ↔ α = Γ₀ := by
  rw [hasRankU5_iff ok_gammaEnd, t5_gammaEnd]

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.rank_gamma5
#print axioms LogicUnity.TrackA.rank_gammaEnd
