-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceBound; 2 of 109 lines, cut by cut.py.
-- Author: Codex (note A-R1814, which presents the file).
import LogicUnity.CrossRepo.HeightWilkenTracePlay

/-! # HeightWilkenTraceBound

1 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`Ended`.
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

def Ended (R : Rows) (N : ℕ) (y : O) : Prop :=
  ∃ t, Legal N 0 t ∧ IsLeast {z | Play R (fun _ => 0) 0 t 0 z} y

end LogicUnity.CrossRepo.HeightWilkenTrace
