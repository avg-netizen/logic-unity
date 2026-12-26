-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceSmaller; 63 of 103 lines, cut by cut.py.
-- Author: Codex (note A-R1814, which presents the file).
import LogicUnity.CrossRepo.HeightWilkenTraceHull
import LogicUnity.CrossRepo.HeightWilkenTraceOrder
import LogicUnity.CrossRepo.HeightWilkenTraceReady

/-! # HeightWilkenTraceSmaller

8 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Marker`, `Marker.play`, `mass_le_single`, `Marker.prepared`, `Marker.smaller`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

variable {q p w : Trace}

structure Marker (R : Rows) (A : ℕ → O) (j : ℕ) (t : Trace) (c d : O) : Prop where
  links : Links R A j c
  body : Play R (install A j c) (j+1) t c d
  reach : R 1 c d

theorem Marker.play (P : Marker R A j t c d) (v : u < c) :
    Play R A j (single j t) u d := .cons le_rfl v P.links P.body P.reach (.nil le_rfl)

theorem mass_lt_single (v : Legal N (j+1) s) (l : call N j s < call N j t) :
    mass N (single j s) < mass N (single j t) := by
  rw [mass_single, mass_single]
  exact v.strict l

theorem mass_le_single (l : call N j s ≤ call N j t) :
    mass N (single j s) ≤ mass N (single j t) := by
  rw [mass_single, mass_single]
  exact atom_mono l

variable (hR : presents (· ≤ 2) false R)

include hR

theorem Marker.cof (P : Marker R A j t c d) (H : Transfer R N n) (o : Ordered A j)
    (b : width (single j s) + width (single j t) < n) (hj : j < N)
    (vs : Legal N (j+1) s) (vt : Legal N (j+1) t) (ready : Ready R A j s)
    (l : call N j s < call N j t) : Cof R A j s c := by
  intro v vc
  obtain ⟨e, ed, pl⟩ := H.strict b o (vs.single hj) (vt.single hj) ready.single
    (P.play vc) (mass_lt_single vs l)
  exact pl.reflect hR P.reach (fun _ h => (P.links _ h).1) vc ed

theorem Marker.prepared (P : Marker R A j t c d) (H : Transfer R N n) (o : Ordered A j)
    (b : width (single j s) + width (single j t) ≤ n) (hj : j < N)
    (vs : Legal N (j+1) s) (vt : Legal N (j+1) t) (ready : Ready R A j s)
    (l : Low N j (call N j t) s) : Ready R (install A j c) (j+1) s := by
  apply ready.install
  intro a ga
  apply P.cof hR H o _ hj (ga.legal vs).2 vt (ready.inner le_rfl ga) (l a ga)
  have w := ga.short
  simp only [single, width] at b ⊢
  omega

theorem Marker.from_occ (P : Marker R A j t c d) (H : Transfer R N n) (o : Ordered A j)
    (b : width (single j s) + width (single j t) ≤ n) (hj : j < N)
    (vs : Legal N (j+1) s) (vt : Legal N (j+1) t) (ready : Ready R A j s)
    {f : Bool} (g : Occ j a f t) (le : call N j s ≤ call N j a)
    (strict : f = true → call N j s < call N j a) : Cof R A j s c := by
  obtain ⟨w, wd, edge, pl⟩ := g.take P.body
  have v := (g.legal vt).2
  have h : width (single j s) + width (single j a) < n := by
    have q := g.short
    simp only [single, width] at b ⊢
    omega
  intro u uc
  have avail : Play R A j (single j a) u w :=
    (pl.congr fun _ l => install_before l).weaken uc.le
  obtain ⟨e, ew, before, q⟩ := H h o (vs.single hj) (v.single hj) ready.single avail
    (mass_le_single le)
  apply q.reflect hR P.reach (fun _ l => (P.links _ l).1) uc
  cases f
  · exact ew.trans_lt (edge rfl)
  · exact (before (mass_lt_single vs (strict rfl))).trans_le wd

theorem Marker.smaller (P : Marker R A j t c d) (H : Transfer R N n) (o : Ordered A j)
    (b : width (single j s) + width (single j t) ≤ n) (hj : j < N)
    (vs : Legal N (j+1) s) (vt : Legal N (j+1) t) (ready : Ready R A j s)
    (l : call N j s < call N j t) : Cof R A j s c := by
  rcases call_cases l with u|⟨a, g, le⟩|⟨a, g, lt⟩
  · have r := P.prepared hR H o b hj vs vt ready (Low.from_lt l)
    have f : width s + width t < n := by simp only [single, width] at b; omega
    obtain ⟨e, ed, pl⟩ := H.strict f (o.install le_rfl P.links) vs vt r P.body u
    exact cof_of_shorter hR P.links P.reach pl ed
  · exact P.from_occ hR H o b hj vs vt ready g le (by simp)
  · exact P.from_occ hR H o b hj vs vt ready g lt.le (fun _ => lt)

end LogicUnity.CrossRepo.HeightWilkenTrace
