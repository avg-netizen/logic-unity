-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTracePower; 49 of 78 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceComponents
import LogicUnity.CrossRepo.HeightWilkenTraceSums

/-! # HeightWilkenTracePower

4 of the 4 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`powers_compare`, `powers_seen`, `powers_lt`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

open ConeBuchholzNCardinal hiding O

open O6Gain2 (E ep plus pow)

open ConeDownUniformLower (psiN_mono)

open DotBuchholzWilken (Principal)

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

theorem Align.power (p : Align u v x y) : Align (ω ^ u) (ω ^ v) (ω ^ x) (ω ^ y) := by
  have m := (isNormal_opow one_lt_omega0).strictMono
  exact ⟨fun h => m (p.lt (m.lt_iff_lt.mp h)),
    fun h => congrArg _ (p.eq (m.injective h)), fun h => m (p.gt (m.lt_iff_lt.mp h))⟩

theorem powers_compare {f g : Trace → O} {r s : List Trace}
    (h : ∀ a ∈ r, ∀ b ∈ s, Align (f a) (f b) (g a) (g b)) :
    Align (powers f r) (powers f s) (powers g r) (powers g s) := by
  induction r generalizing s with
  | nil =>
    cases s with
    | nil => exact .of_eq rfl rfl
    | cons a t =>
      rw [powers_cons, powers_cons]
      exact .of_lt ((opow_pos _ omega0_pos).trans_le le_self_add)
        ((opow_pos _ omega0_pos).trans_le le_self_add)
  | cons a r ir =>
    induction s with
    | nil =>
      rw [powers_cons, powers_cons]
      exact (Align.of_lt ((opow_pos _ omega0_pos).trans_le le_self_add)
        ((opow_pos _ omega0_pos).trans_le le_self_add)).symm
    | cons b s hs =>
      have l := h _ List.mem_cons_self _ List.mem_cons_self
      have right := fun x hx y hy => h x hx y (List.mem_cons_of_mem b hy)
      have left := fun x hx y hy => h x (List.mem_cons_of_mem a hx) y hy
      rcases lt_trichotomy (ω ^ f a) (ω ^ f b) with p|p|p
      · exact (ir left).absorb (c := ω ^ f a) (d := ω ^ g a)
          (by rw [powers_cons, ← add_assoc, (isPrincipal_add_omega0_opow _).add_eq_right p])
          (by rw [powers_cons, ← add_assoc,
            (isPrincipal_add_omega0_opow _).add_eq_right (l.power.lt p)])
      · rw [powers_cons, powers_cons, powers_cons, powers_cons, p, l.power.eq p]
        exact (ir (fun x hx y hy => left x hx y (List.mem_cons_of_mem _ hy))).shift _ _
      · exact ((hs right).symm.absorb (c := ω ^ f b) (d := ω ^ g b)
          (by rw [powers_cons, ← add_assoc, (isPrincipal_add_omega0_opow _).add_eq_right p])
          (by rw [powers_cons, ← add_assoc,
            (isPrincipal_add_omega0_opow _).add_eq_right (l.power.gt p)])).symm

open ConeWilkenCompare (Seen seen_zero)

theorem powers_seen {f : Trace → O} {r : List Trace}
    (h : ∀ a ∈ r, Seen N i d (f a)) : Seen N i d (powers f r) := by
  induction r with
  | nil => exact seen_zero ..
  | cons a r ih =>
    exact .add (.exp (h _ List.mem_cons_self)) (ih (fun _ h' => h _ (List.mem_cons_of_mem _ h')))

theorem powers_lt {f : Trace → O} {r : List Trace} (p : E x)
    (h : ∀ a ∈ r, f a < x) : powers f r < x := by
  induction r with
  | nil => exact ep p
  | cons a r ih =>
    exact plus p (pow p (h _ List.mem_cons_self))
      (ih (fun _ h' => h _ (List.mem_cons_of_mem _ h')))

end LogicUnity.CrossRepo.HeightWilkenTrace
