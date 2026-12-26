-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceLift; 42 of 78 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTraceValid

/-! # HeightWilkenTraceLift

6 of the 6 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Valid.principal`, `Valid.separate`, `Valid.stretch_principal`, `Valid.stretch_base`, `Valid.stretch_lt`.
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

theorem Valid.base (h : Valid F N j a x) : F.Ω j ≤ x := by
  obtain ⟨_, _, _, rfl⟩ := h.parse
  exact Omega_le_theta h.rank F.ladder

theorem Valid.principal (h : Valid F N j a x) : Principal x := by
  obtain ⟨_, _, _, rfl⟩ := h.parse
  exact ⟨(F.ladder.pos _).trans_le h.base, theta_principal h.rank F.ladder⟩

theorem Valid.separate (p : Valid F N j a x) (q : Valid F N k t y) (l : j < k) : x < y :=
  (p.low.trans_le (F.ladder.strictMono.monotone l)).trans_le q.base

theorem Valid.stretch_principal (h : Valid F N j a x) : Principal (stretch F N i j x) := by
  unfold stretch
  split
  · rename_i p
    exact ⟨(F.ladder.pos _).trans_le (Omega_le_theta p.2 F.ladder), theta_principal p.2 F.ladder⟩
  · exact h.principal

theorem Valid.stretch_base (h : Valid F N j a x) (ji : j ≤ i) (hi : i < N) :
    F.Ω i ≤ stretch F N i j x := by
  rcases ji.eq_or_lt with rfl|l
  · simpa [stretch] using h.base
  · rw [stretch, if_pos ⟨l, hi⟩]
    exact Omega_le_theta hi F.ladder

theorem Valid.stretch_lt (h : Valid F N j a x) (g : Valid F N k t y)
    (ji : j ≤ i) (ki : k ≤ i) (xy : x < y) :
    stretch F N i j x < stretch F N i k y := by
  unfold stretch
  split
  · rename_i p
    have l := h.low.trans_le (F.ladder.strictMono.monotone p.1)
    split
    · exact theta_lt_theta p.2 xy (theta_bound p.2 g.term)
        (Hull.lowΩ l) (theta_bound p.2 h.term)
    · rename_i m
      obtain rfl := ki.eq_or_lt.resolve_right (fun l => m ⟨l,p.2⟩)
      obtain ⟨v, b, _, e⟩ := g.parse
      rw [e]
      exact theta_lt_theta g.rank (l.trans_le b) (e ▸ g.low) (Hull.lowΩ l)
        (theta_bound p.2 h.term)
  · rename_i p
    split
    · rename_i q
      have e := ji.eq_or_lt.resolve_right (fun l => p ⟨l,q.2⟩)
      exact (lt_asymm xy (g.separate h (q.1.trans_eq e.symm))).elim
    · exact xy

end LogicUnity.CrossRepo.HeightWilkenTrace
