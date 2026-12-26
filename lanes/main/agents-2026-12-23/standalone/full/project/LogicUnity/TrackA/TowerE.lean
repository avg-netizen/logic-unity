-- Origin: logic-unity, module LogicUnity.TrackA.TowerE; 61 of 112 lines, cut by cut.py.
-- Author: Claude Fable 5.2 (co-author line of the commit).
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Veblen
import LogicUnity.TrackA.ForestRank

/-! # TowerE

14 of the 16 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.TrackA:
`PhiW`, `iSup_PhiW_fund`.
-/

namespace LogicUnity.TrackA

open Ordinal

/-- Children of the second node in the expansion of `W(j+1)`. -/
def K : ℕ → F
  | 0 => F.snoc F.nil F.nil
  | j + 1 => F.snoc (K j) (K j)

/-- The expansion of `W(j+1)`: a root with one child whose children are `K j`. -/
def PhiW (j : ℕ) : F := F.snoc F.nil (F.snoc F.nil (K j))

theorem K_zero_o : (K 0).o = 1 := by simp [K, F.o]

theorem K_succ_o (j : ℕ) : (K (j + 1)).o = (K j).o + ω ^ (K j).o := rfl

theorem PhiW_o (j : ℕ) : (PhiW j).o = ω ^ ω ^ (K j).o := by simp [PhiW, F.o]

theorem omega_opow_lt_eps {a : Ordinal.{0}} (h : a < ε₀) : ω ^ a < ε₀ := by
  have := (opow_lt_opow_iff_right one_lt_omega0).2 h
  rwa [omega0_opow_epsilon] at this

theorem K_lt_eps : ∀ j, (K j).o < ε₀
  | 0 => by
    rw [K_zero_o]
    exact_mod_cast natCast_lt_epsilon 1 0
  | j + 1 => by
    rw [K_succ_o]
    have h := K_lt_eps j
    have hp : IsPrincipal (· + ·) (ω ^ (ε₀ : Ordinal.{0})) := isPrincipal_add_omega0_opow _
    rw [omega0_opow_epsilon] at hp
    exact hp h (omega_opow_lt_eps h)

theorem PhiW_lt_eps (j : ℕ) : (PhiW j).o < ε₀ := by
  rw [PhiW_o]
  exact omega_opow_lt_eps (omega_opow_lt_eps (K_lt_eps j))

theorem tower_le_K : ∀ j, (fun a : Ordinal.{0} => ω ^ a)^[j + 1] 0 ≤ (K j).o
  | 0 => by simp [K_zero_o]
  | j + 1 => by
    rw [Function.iterate_succ_apply', K_succ_o]
    exact le_trans (opow_le_opow_right omega0_pos (tower_le_K j)) le_add_self

theorem K_mono : Monotone fun j => (K j).o :=
  monotone_nat_of_le_succ fun j => by
    rw [K_succ_o]; exact le_self_add

theorem PhiW_mono : Monotone fun j => (PhiW j).o := by
  intro i j hij
  simp only [PhiW_o]
  exact opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos (K_mono hij))

theorem K_le_PhiW (j : ℕ) : (K j).o ≤ (PhiW j).o := by
  rw [PhiW_o]
  exact (right_le_opow _ one_lt_omega0).trans (right_le_opow _ one_lt_omega0)

/-- A sequence of indices that is unbounded picks out a subsequence with supremum `ε₀`. -/
theorem iSup_PhiW_of_unbounded (g : ℕ → ℕ) (hg : ∀ n, n ≤ g n) :
    ⨆ m, (PhiW (g m)).o = ε₀ := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun m => (PhiW_lt_eps _).le
  · apply le_of_forall_lt
    intro o ho
    obtain ⟨n, hn⟩ := lt_epsilon_zero.1 ho
    have h1 : (fun a : Ordinal.{0} => ω ^ a)^[n] 0 ≤ (fun a : Ordinal.{0} => ω ^ a)^[n + 1] 0 := by
      rw [Function.iterate_succ_apply']
      exact right_le_opow _ one_lt_omega0
    calc o < (fun a : Ordinal.{0} => ω ^ a)^[n] 0 := hn
      _ ≤ (K n).o := h1.trans (tower_le_K n)
      _ ≤ (PhiW n).o := K_le_PhiW n
      _ ≤ (PhiW (g n)).o := PhiW_mono (hg n)
      _ ≤ _ := Ordinal.le_iSup (fun m => (PhiW (g m)).o) n

/-- The same along the fundamental sequence `p_ep.E(m) = W(2 ^ m)`, `m ≥ 1`. -/
theorem iSup_PhiW_fund : ⨆ m, (PhiW (2 ^ (m + 1) - 1)).o = ε₀ :=
  iSup_PhiW_of_unbounded (fun m => 2 ^ (m + 1) - 1) fun n => by
    have := Nat.lt_two_pow_self (n := n + 1)
    omega

end LogicUnity.TrackA
