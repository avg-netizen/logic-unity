import LogicUnity.CrossRepo.RoadCrossRootWqoFprog
import LogicUnity.CrossRepo.RoadCrossRootWqoXlow

/-!
# CROSS-ROOT: examples for the sequences at `ε_x`, `x` below `ζ_0`

`x = ω^ω+1`, `ω^ω·2`, `ω^e` with `ω < e < ε₀` (so `ω^(ω^2)`, `ω^(ω^ω)`), `ε₀`, and **`ex_jump`**: at `x = ε₀·ω` the rule fails with one copy more.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
variable {P : Pat} {x c e r : O} {n m k i j : ℕ} {u v w p : CNam}

theorem zet_big : ∀ j, Compose.tower j < zet 0 := fun j =>
  (Compose.tower_strict (Nat.lt_succ_self j)).trans_le ((Ordinal.le_iSup Compose.tower (j+1)).trans_eq Compose.tower_sup)
theorem below_zet (h : x ≤ ε_ (ε_ 0)) : x < zet 0 := by
  refine h.trans_lt ?_
  have : ε_ (ε_ 0) = Compose.tower 2 := by rw [Compose.tower_succ,Compose.tower_succ]; rfl
  rw [this]; exact zet_big 2
theorem pow_below (h : e < ε_ 0) : (ω:O)^e < zet 0 := below_zet (by
  have a : (ω:O)^e < ε_ 0 := by rw [← eps_pow 0]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr h
  exact a.le.trans (epsilon_jump.normal.strictMono.monotone zero_le))
theorem om_low : (ω:O)^(ω:O) < ε_ 0 := by
  conv_rhs => rw [← eps_pow]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr (omega0_lt_epsilon 0)

/-- `ε_(ω^ω+1)[n]`: a tower of `N+1` powers of ω with top `ε_(ω^ω)·2`. -/
theorem ex_succ (eu : u.ord = ε_ ((ω:O)^(ω:O)+1)) (n : ℕ) : (CNam.fs u n).ord = tw (2^(n+1)+1) (ε_ ((ω:O)^(ω:O))*2) := by
  refine fs_eps_succ (below_zet ?_) eu n
  rw [← Order.succ_eq_add_one]
  exact (Order.succ_le_of_lt om_low).trans (epsilon_jump.normal.strictMono.monotone zero_le)

/-- `ε_(ω^ω·2)[n] = ε_(ω^ω+ω^(N-1))`. -/
theorem ex_two (eu : u.ord = ε_ ((ω:O)^(ω:O)+ω^(ω:O))) (n : ℕ) : (CNam.fs u n).ord = ε_ ((ω:O)^(ω:O)+ω^((2^(n+1)-1 : ℕ) : O)) := by
  refine free_zero.drop (.inl rfl) ?_ (fun r _ l => zet_first (below_zet ?_) r l) ⟨rfl,dvd_rfl⟩ eu n
  · exact lt_of_lt_of_le (opow_pos _ omega0_pos) le_self_add
  · have p := isPrincipal_add_omega0_opow (ε_ (0:O))
    rw [eps_pow] at p
    exact (p om_low om_low).le.trans (epsilon_jump.normal.strictMono.monotone zero_le)

/-- A power `ω^e`, `ω < e < ε₀`: `ε_(ω^e)[n] = ε_(ω^e[n])`. So at `ω^(ω^2)` and `ω^(ω^ω)`. -/
theorem ex_pow (l : (ω:O) < e) (h : e < ε_ 0) (ew : w.ord = ω^e) (eu : u.ord = ε_ (ω^e)) (n : ℕ) : (CNam.fs u n).ord = ε_ (CNam.fs w n).ord := by
  refine fs_eps_rule (pow_below h) (c:=0) ⟨(zero_add _).symm,dvd_zero _⟩ (omega0_pos.trans l).ne' l.ne' (fun j q => ?_) ew eu n
  rw [Compose.tower_succ] at q
  have a : ε_ (0:O) ≤ ε_ (Compose.tower j)*ω := (epsilon_jump.normal.strictMono.monotone zero_le).trans (Ordinal.le_mul_left _ omega0_pos)
  have b : (ω:O)^e < ε_ 0 := by rw [← eps_pow 0]; exact (opow_lt_opow_iff_right one_lt_omega0).mpr h
  exact absurd (a.trans_eq q.symm) (not_le.mpr b)

/-- `ε_(ε₀)[n] = ε_(ε₀[n])`. -/
theorem ex_top (ew : w.ord = ε_ 0) (eu : u.ord = ε_ (ε_ 0)) (n : ℕ) : (CNam.fs u n).ord = ε_ (CNam.fs w n).ord := by
  refine fs_eps_rule (below_zet (epsilon_jump.normal.strictMono.monotone zero_le)) (c:=0) (e:=ε_ 0) ⟨by rw [zero_add,eps_pow],dvd_zero _⟩ (epsilon_pos 0).ne' (omega0_lt_epsilon 0).ne' (fun j q => ?_) ew eu n
  have a : ε_ (0:O) ≤ Compose.tower (j+1) := by rw [Compose.tower_succ]; exact epsilon_jump.normal.strictMono.monotone zero_le
  have p : (0:O) < Compose.tower (j+1) := (epsilon_pos 0).trans_le a
  have b : Compose.tower (j+1)*1 < Compose.tower (j+1)*ω := (mul_lt_mul_iff_right₀ p).mpr one_lt_omega0
  rw [mul_one] at b
  exact absurd q (a.trans_lt b).ne

/-- **The guess fails at `ε₀·ω`**: there the call of `ε_x` has one copy more, not one less. -/
theorem ex_jump : ∃ u w : CNam, w.ord = ε_ 0*ω ∧ u.ord = ε_ w.ord ∧ ∀ n, (CNam.fs u n).ord = ε_ (ε_ 0*((2^(n+1)+1 : ℕ) : O)) ∧ (CNam.fs w n).ord = ε_ 0*((2^(n+1) : ℕ) : O) := by
  have t1 : Compose.tower (0+1) = ε_ 0 := by rw [Compose.tower_succ]; rfl
  have w1 : (topN 0).mulW.ord = ε_ 0*ω := by rw [CNam.ord_mulW,ord_topN,t1]
  obtain ⟨u,hu⟩ := CNam.ord_onto (x:=ε_ (ε_ 0*ω)) (Wide.height_index (w1 ▸ (topN 0).mulW.ord_lt))
  refine ⟨u,(topN 0).mulW,w1,by rw [hu,w1],fun n => ?_⟩
  have := fs_eps_jump 0 (w:=(topN 0).mulW) (by rw [w1,t1]) (by rw [t1]; exact hu) n
  rwa [t1] at this

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ex_succ
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ex_two
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ex_pow
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ex_top
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ex_jump
