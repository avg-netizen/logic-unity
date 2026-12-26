-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceSums; 63 of 98 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceLift

/-! # HeightWilkenTraceSums

10 of the 10 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Align`, `Align.symm`, `Align.le`, `Align.of_lt`, `Align.of_eq`, `Align.shift`, `Align.absorb`, `Related`,
`script_order`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

open Wilken2021

open ConeWilkenCompare (Frame Param)

open DotBuchholzWilken (Principal)

variable {F : Frame}

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

structure Align (u v x y : O) : Prop where
  lt : u < v → x < y
  eq : u = v → x = y
  gt : v < u → y < x

theorem Align.symm (p : Align u v x y) : Align v u y x :=
  ⟨p.gt, fun h => (p.eq h.symm).symm, p.lt⟩

theorem Align.le (p : Align u v x y) (h : u ≤ v) : x ≤ y :=
  h.eq_or_lt.elim (fun q => (p.eq q).le) (fun q => (p.lt q).le)

theorem Align.of_lt (h : u < v) (q : x < y) : Align u v x y :=
  ⟨fun _ => q, fun e => (h.ne e).elim, fun e => (lt_asymm e h).elim⟩

theorem Align.of_eq (h : u = v) (q : x = y) : Align u v x y :=
  ⟨fun e => (e.ne h).elim, fun _ => q, fun e => (e.ne h.symm).elim⟩

theorem Align.shift (p : Align u v x y) (a b : O) : Align (a+u) (a+v) (b+x) (b+y) :=
  ⟨fun h => (add_lt_add_iff_left _).mpr (p.lt ((add_lt_add_iff_left _).mp h)),
    fun h => congrArg (b+·) (p.eq (add_left_cancel h)),
    fun h => (add_lt_add_iff_left _).mpr (p.gt ((add_lt_add_iff_left _).mp h))⟩

theorem Align.absorb (p : Align u v x y) (a : c+v = v) (b : d+y = y) :
    Align (c+u) v (d+x) y := by
  have t := p.shift c d
  rwa [a, b] at t

theorem Align.stretch (p : Align (atom N j s) (atom N k t) x y)
    (a : Valid F N j s x) (b : Valid F N k t y) (ji : j ≤ i) (ki : k ≤ i) :
    Align (atom N j s) (atom N k t) (stretch F N i j x) (stretch F N i k y) := by
  refine ⟨fun h => a.stretch_lt b ji ki (p.lt h), ?_,
    fun h => b.stretch_lt a ki ji (p.gt h)⟩
  intro h
  rw [le_antisymm (rank_le h.le) (rank_le h.ge), p.eq h]

def Related (F : Frame) (N n : ℕ) : Prop :=
  ∀ {j k s t x y}, width s + width t < n → Node F N j s x → Node F N k t y →
    Align (atom N j s) (atom N k t) x y

theorem script_order (H : Related F N n) (a : Script F N i s x) (b : Script F N i t y)
    (h : width s + width t ≤ n) : Align (mass N s) (mass N t) x y := by
  induction m : width s + width t using Nat.strong_induction_on generalizing s t x y with
  | h r ih =>
    cases a with
    | nil =>
      cases b with
      | nil => exact .of_eq rfl rfl
      | cons _ p _ =>
        exact .of_lt ((atom_principal ..).1.trans_le le_self_add)
          (p.valid.stretch_principal.1.trans_le le_self_add)
    | @cons _ j a r u v ji xj xs =>
      cases b with
      | nil =>
        exact (Align.of_lt ((atom_principal ..).1.trans_le le_self_add)
          (xj.valid.stretch_principal.1.trans_le le_self_add)).symm
      | @cons _ k p z c d ki yk ys =>
        simp only [width] at m h
        have q := (H (by omega) xj yk).stretch xj.valid yk.valid ji ki
        rcases lt_trichotomy (atom N j a) (atom N k p) with l|e|l
        · have f := ih (width r + width (.cons k p z)) (by rw [width]; omega)
            xs (.cons ki yk ys) (by rw [width]; omega) rfl
          exact f.absorb (c := atom N j a) (d := stretch F N i j u)
            (by rw [mass_cons, ← add_assoc, (atom_principal ..).2.add_eq_right l])
            (by rw [← add_assoc, yk.valid.stretch_principal.2.add_eq_right (q.lt l)])
        · have f := ih (width r + width z) (by omega) xs ys (by omega) rfl
          rw [mass_cons, mass_cons, e, q.eq e]
          exact f.shift _ _
        · have f := ih (width (.cons j a r) + width z) (by rw [width]; omega)
            (.cons ji xj xs) ys (by rw [width]; omega) rfl
          exact (f.symm.absorb (c := atom N k p) (d := stretch F N i k c)
            (by rw [mass_cons, ← add_assoc, (atom_principal ..).2.add_eq_right l])
            (by rw [← add_assoc, xj.valid.stretch_principal.2.add_eq_right (q.gt l)])).symm

end LogicUnity.CrossRepo.HeightWilkenTrace
