-- Origin: logic-unity, module LogicUnity.CrossRepo.ConeWilkenUpperWindow; 52 of 94 lines, cut by cut.py.
-- Author: Codex (note A-R1804, which presents the file).
import LogicUnity.CrossRepo.ConeWilkenUpperNest
import LogicUnity.CrossRepo.Wilken2021Segment

/-! # ConeWilkenUpperWindow

15 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.ConeWilkenUpper:
`block`, `lower`, `bound`, `separate`, `Visible`, `visible_old`, `visible_zero`, `Visible.add`, `strict`,
`higher`, `top_lt`.
-/

namespace LogicUnity.CrossRepo.ConeWilkenUpper

open Ordinal Wilken2021

open scoped Ordinal

private abbrev O := Ordinal.{0}

variable {Ω : ℕ → O} {N m k j i : ℕ} {a b u v x y : O}

variable (L : Ladder Ω)

include L

noncomputable def block (Ω : ℕ → O) (N j : ℕ) (x : O) :=
  Ω N * ((N-1-j : ℕ) : O) + x

noncomputable def lower (Ω : ℕ → O) (N j : ℕ) (x : O) := nest Ω N j (block Ω N j x)

theorem block_good (h : 0 < N) (j : ℕ) (p : Good Ω N x) :
    Good Ω N (block Ω N j x) := add_good L (mul_good L h _) p

theorem bound (hk : k < N) (p : Good Ω N x) :
    T Ω (N+1) 0 (lower Ω N k x) ∧ lower Ω N k x < Ω (k+1) :=
  nest_spec L hk.le (block_good L (Nat.zero_lt_of_lt hk) k p)

theorem separate (e : i < j) (hj : j < N) (p : Good Ω N x) (y : O) :
    lower Ω N i x < lower Ω N j y :=
  ((bound L (e.trans hj) p).2.trans_le (L.strictMono.monotone e)).trans_le
    (nest_base L hj _)

omit L in
theorem early (e : k < j) (hj : j < N) (l : x < Ω N) (y : O) :
    block Ω N j x < block Ω N k y := by
  have d : ((N-1-j+1 : ℕ) : O) ≤ ((N-1-k : ℕ) : O) := by exact_mod_cast (by omega : N-1-j+1 ≤ N-1-k)
  have u := mul_le_mul_right d (Ω N)
  rw [Nat.cast_succ,mul_add_one] at u
  exact ((add_lt_add_iff_left _).mpr l).trans_le (u.trans le_self_add)

def Visible (Ω : ℕ → O) (N k : ℕ) (v x : O) := Seen Ω N k (block Ω N k v) x

theorem visible_old (hk : k < N) (p : Good Ω N v)
    (h : x < lower Ω N k v) : Visible Ω N k v x := by
  intro m km hm
  rcases km.eq_or_lt with rfl|km
  · exact Hull.lowβ h
  exact Hull.lowΩ ((h.trans (bound L hk p).2).trans_le (L.strictMono.monotone km))

theorem visible_zero (N k : ℕ) (v : O) : Visible Ω N k v 0 :=
  fun _ _ _ => Hull.zero_mem L

omit L in
theorem Visible.add (p : Visible Ω N k v x) (q : Visible Ω N k v y) :
    Visible Ω N k v (x+y) :=
  fun m l h => Hull.add (p m l h) (q m l h)

theorem block_visible (p : Visible Ω N k v x) (j : ℕ) :
    Visible Ω N k v (block Ω N j x) :=
  fun m l h => Hull.add (mul_hull L h _ _ _) (p m l h)

theorem strict (hk : k < N) (p : Good Ω N x) (q : Good Ω N v)
    (w : Visible Ω N k v x) (e : x < v) : lower Ω N k x < lower Ω N k v :=
  nest_lt L (block_good L (Nat.zero_lt_of_lt hk) k p) (block_good L (Nat.zero_lt_of_lt hk) k q)
    ((add_lt_add_iff_left _).mpr e) (block_visible L w k)

theorem higher (p : Good Ω N x) (q : Good Ω N v)
    (w : Visible Ω N k v x) (e : k < j) (hj : j < N) (l : x < Ω N) :
    Visible Ω N k v (lower Ω N j x) := by
  have f := block_visible L w j
  have r := block_good L (Nat.zero_lt_of_lt hj) j p
  intro m km hm
  rcases lt_trichotomy j m with g|rfl|g
  · exact Hull.lowΩ ((bound L hj p).2.trans_le (L.strictMono.monotone g))
  · exact Hull.lowβ (nest_lt L r (block_good L (Nat.zero_lt_of_lt hj) k q)
      (early e hj l v) (fun t u => f t (km.trans u)))
  · exact nest_hull L r (f m km hm) g

theorem top_lt (h : 0 < N) : lower Ω N 0 (Ω N) < thetaSup Ω (N+1) 0 := by
  have d := bound L h (top_good L h)
  exact (T_iff_lt_thetaSup L (by omega) d.2).mp d.1

end LogicUnity.CrossRepo.ConeWilkenUpper
