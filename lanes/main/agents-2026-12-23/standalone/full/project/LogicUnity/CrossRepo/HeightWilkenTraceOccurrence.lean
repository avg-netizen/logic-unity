-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceOccurrence; 76 of 121 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-19.
import LogicUnity.CrossRepo.HeightWilkenTracePlay

/-! # HeightWilkenTraceOccurrence

15 of the 15 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`blank`, `blank_iff`, `Occ`, `Exposed`, `Occ.exposed`, `Exposed.here`, `Exposed.rest`, `Exposed.inner`,
`Occ.width_le`, `Occ.short`, `Exposed.short`, `Occ.legal`, `Exposed.legal`, `Occ.take`, `Exposed.take`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

def blank : Trace → Bool
  | .nil => true
  | .cons .. => false

theorem blank_iff : blank t = true ↔ t = .nil := by cases t <;> simp [blank]

inductive Occ (j : ℕ) (a : Trace) : Bool → Trace → Prop
  | here {r : Trace} : Occ j a (blank r) (.cons j a r)
  | rest {r p : Trace} {k : ℕ} {h : Bool} : Occ j a h r → Occ j a h (.cons k p r)
  | inner {r p : Trace} {k : ℕ} {h : Bool} :
      j ≤ k → Occ j a h p → Occ j a (h && blank r) (.cons k p r)

def Exposed (j : ℕ) (a t : Trace) : Prop := ∃ h, Occ j a h t

variable {h : Bool}

theorem Occ.exposed (p : Occ j a h t) : Exposed j a t := ⟨_, p⟩

theorem Exposed.here (j : ℕ) (a r : Trace) : Exposed j a (.cons j a r) := Occ.here.exposed

theorem Exposed.rest (p : Exposed j a t) : Exposed j a (.cons k s t) := by
  obtain ⟨_, g⟩ := p
  exact g.rest.exposed

theorem Exposed.inner (p : Exposed j a t) (jk : j ≤ k) : Exposed j a (.cons k t r) := by
  obtain ⟨_, g⟩ := p
  exact (g.inner jk).exposed

theorem Occ.width_le (p : Occ j a h t) : width (single j a) ≤ width t := by
  induction p with
  | @here r =>
    have w : 2 ≤ width r := by
      cases r with
      | nil => exact le_rfl
      | cons k p q => rw [width]; have := width_pos p; omega
    simp only [single, width]
    omega
  | rest _ ih => rw [width]; omega
  | inner _ _ ih => rw [width]; omega

theorem Occ.short (p : Occ j a h t) : width a < width t := by
  have w := p.width_le
  simp only [single, width] at w
  omega

theorem Exposed.short (p : Exposed j a t) : width a < width t := by
  obtain ⟨_, g⟩ := p
  exact g.short

theorem Occ.legal (p : Occ j a h t) (v : Legal N i t) :
    j < N ∧ Legal N (j+1) a := by
  induction p generalizing i with
  | here => exact ⟨v.parts.2.1, v.parts.2.2.1⟩
  | rest _ ih => exact ih v.parts.2.2.2
  | inner _ _ ih => exact ih v.parts.2.2.1

theorem Exposed.legal (p : Exposed j a t) (v : Legal N i t) :
    j < N ∧ Legal N (j+1) a := by
  obtain ⟨_, g⟩ := p
  exact g.legal v

theorem Occ.take (p : Occ j a h t) (pl : Play R A i t u y) :
    ∃ w ≤ y, (h = false → w < y) ∧ Play R A j (single j a) u w := by
  induction p generalizing A i u y with
  | @here r =>
    cases pl with
    | @cons _ _ _ _ _ _ _ d _ _ l z b g q =>
      refine ⟨d, q.le, ?_, .cons le_rfl l z b g (.nil le_rfl)⟩
      intro nf
      exact q.lt fun er => by rw [er] at nf; contradiction
  | rest _ ih =>
    cases pl with
    | cons _ l _ b _ q =>
      obtain ⟨w, wy, f, t⟩ := ih q
      exact ⟨w, wy, f, t.weaken (l.le.trans b.le)⟩
  | @inner r p k h jk _ ih =>
    cases pl with
    | cons _ l _ b _ q =>
      obtain ⟨w, wd, f, t⟩ := ih b
      refine ⟨w, wd.trans q.le, ?_,
        (t.congr fun _ lj => install_before (lj.trans_le jk)).weaken l.le⟩
      intro nf
      by_cases hr : r = .nil
      · rw [hr, blank, Bool.and_true] at nf
        exact (f nf).trans_le q.le
      · exact wd.trans_lt (q.lt hr)

theorem Exposed.take (p : Exposed j a t) (pl : Play R A i t u y) :
    Play R A j (single j a) u y := by
  obtain ⟨_, g⟩ := p
  obtain ⟨_, wy, _, q⟩ := g.take pl
  exact q.extend wy

end LogicUnity.CrossRepo.HeightWilkenTrace
