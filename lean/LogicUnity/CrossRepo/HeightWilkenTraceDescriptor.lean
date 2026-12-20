import LogicUnity.CrossRepo.HeightWilkenTraceGapWord

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns
open HeightWilkenPattern (O Trace width width_pos single install install_same install_before
  Links Ordered)
open scoped Ordinal

variable {N i j k l n m : ℕ} {x y u v b c d e : O}
variable {t s r a z : Trace}
variable {R : Rows} {A B : ℕ → O}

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

