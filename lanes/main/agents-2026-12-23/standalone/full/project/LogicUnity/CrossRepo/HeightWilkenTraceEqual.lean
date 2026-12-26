-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceEqual; 49 of 84 lines, cut by cut.py.
-- Author: Codex (note A-R1814, which presents the file).
import LogicUnity.CrossRepo.HeightWilkenTraceFill
import LogicUnity.CrossRepo.HeightWilkenTraceJumpBound
import LogicUnity.CrossRepo.HeightWilkenTraceSmaller

/-! # HeightWilkenTraceEqual

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Marker.equal`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a z : Trace}

variable {R : Rows} {A B : ℕ → O}

variable {q p w : Trace}

variable (hR : presents (· ≤ 2) false R)

include hR

theorem Marker.insert (P : Marker R A j t c d) (H : Transfer R N n) (o : Ordered A j)
    (b : width (single j s) + width (single j t) ≤ n) (hj : j < N)
    (vs : Legal N (j+1) s) (vt : Legal N (j+1) t) (ready : Ready R A j s)
    (l : call N j s = call N j t) (g : Low N j (call N j t) t)
    (D : Jump j q s z) (e : call N j t = call N j q) (uc : u < c) :
    Play R A j (single j s) u d := by
  obtain ⟨vz, mz⟩ := D.prepare vs vt g l e
  have budget := D.budget
  have small : Low N j (call N j t) z := by
    rintro a ⟨_, h⟩
    exact ((D.lower le_rfl h).lt_call N).trans_eq l
  have bz : width (single j z) + width (single j t) ≤ n := by
    simp only [single, width] at b ⊢
    omega
  have prep := P.prepared hR H o bz hj vz vt (ready.changed D) small
  have f : width z + width t < n := by simp only [single, width] at bz; omega
  have pl := H.weak f (o.install le_rfl P.links) vz vt prep P.body mz
  apply D.fill hR P.links uc P.reach pl
  intro v vc
  have qv := (D.old.legal vs).2
  have bq : width (single j q) + width (single j t) < n := by
    have w := D.old.short
    simp only [single, width] at b ⊢
    omega
  exact H.weak bq o (qv.single hj) (vt.single hj)
    (ready.inner le_rfl D.old.exposed).single (P.play vc) (mass_le_single e.symm.le)

theorem Marker.equal (P : Marker R A j t c d) (H : Transfer R N n) (o : Ordered A j)
    (b : width (single j s) + width (single j t) ≤ n) (hj : j < N)
    (vs : Legal N (j+1) s) (vt : Legal N (j+1) t) (ready : Ready R A j s)
    (l : call N j s = call N j t) (uc : u < c) :
    Play R A j (single j s) u d := by
  rcases low_or_last N j t with g|⟨a, p, e⟩
  · rcases low_or_last N j s with h|⟨a, p, e⟩
    · have prep := P.prepared hR H o b hj vs vt ready (l ▸ h)
      have f : width s + width t < n := by simp only [single, width] at b; omega
      have le : mass N s ≤ mass N t := Low.mass_of_le (l.symm ▸ g) l.le
      exact .cons le_rfl uc P.links (H.weak f (o.install le_rfl P.links) vs vt prep P.body le)
        P.reach (.nil le_rfl)
    · obtain ⟨q, z, D, h⟩ := p.jump N
      have eq := le_antisymm ((l.symm.trans e).trans_le h) ((D.old.le_call N).trans_eq l)
      exact P.insert hR H o b hj vs vt ready l g D eq uc
  · have pl : Play R A j (single j a) u d :=
      ((p.exposed.take P.body).congr fun _ k => install_before k).weaken uc.le
    have small : width (single j s) + width (single j a) < n := by
      have w := p.short
      simp only [single, width] at b ⊢
      omega
    exact H.weak small o (vs.single hj) ((p.legal vt).2.single hj) ready.single pl
      (mass_le_single (l.trans e).le)

end LogicUnity.CrossRepo.HeightWilkenTrace
