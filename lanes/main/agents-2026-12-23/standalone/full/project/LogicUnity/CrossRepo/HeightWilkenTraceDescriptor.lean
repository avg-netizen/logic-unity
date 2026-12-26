-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceDescriptor; 11 of 32 lines, cut by cut.py.
-- Author: Codex (note A-R1817, which presents the file).
import LogicUnity.CrossRepo.HeightWilkenTraceGapWord

/-! # HeightWilkenTraceDescriptor

9 of the 9 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`TailCode`, `Side`, `Descriptor`, `TailLE`, `SideLE`, `DescriptorLE`, `TailSet`, `SideSet`, `DescriptorSet`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal

open scoped Ordinal

variable {N i j k l n m : ℕ}

universe u

variable {α : Type u}

abbrev TailCode (α : Type u) := α × List (ℕ × α)

abbrev Side (α : Type u) := α × TailCode α

abbrev Descriptor (α : Type u) := Side α × List (ℕ × Side α)

def TailLE (E : α → α → Prop) (s t : TailCode α) := E s.1 t.1 ∧ Gap E s.2 t.2

def SideLE (E : α → α → Prop) (s t : Side α) := E s.1 t.1 ∧ TailLE E s.2 t.2

def DescriptorLE (E : α → α → Prop) (s t : Descriptor α) :=
  SideLE E s.1 t.1 ∧ Gap (SideLE E) s.2 t.2

def TailSet (N : ℕ) (S : Set α) : Set (TailCode α) := S ×ˢ Alphabet N S

def SideSet (N : ℕ) (S : Set α) : Set (Side α) := S ×ˢ TailSet N S

def DescriptorSet (N : ℕ) (S : Set α) : Set (Descriptor α) :=
  SideSet N S ×ˢ Alphabet N (SideSet N S)

end LogicUnity.CrossRepo.HeightWilkenTrace
