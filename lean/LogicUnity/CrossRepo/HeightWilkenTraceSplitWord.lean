import LogicUnity.CrossRepo.HeightWilkenTraceHigman
import LogicUnity.CrossRepo.HeightWilkenTraceDescriptor

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal
open HeightWilkenPattern (O)
open scoped Ordinal

variable {a b c d x y : O}

variable {α β γ : Type 1} {E : α → α → Prop} {F : β → β → Prop}
variable {S T : Set α} {U : Set β}

/-!
# Cutting at the lowest allowed rank

A word on ranks from k up to N has a prefix of strictly greater
ranks, followed by blocks each consisting of one k and a word of
greater ranks. A scattered matching of the blocks gives a gap
matching, since the entire skipped part has rank at least k.
-/

abbrev Blocks (α : Type 1) := List (α × List (ℕ × α))

def Layer (k N : ℕ) (S : Set α) : Set (List (ℕ × α)) :=
  Words {p | k ≤ p.1 ∧ p.1 < N ∧ p.2 ∈ S}

def concatBlocks (k : ℕ) : Blocks α → List (ℕ × α)
  | [] => []
  | (a,r)::xs => (k,a) :: (r ++ concatBlocks k xs)

def assemble (k : ℕ) (p : List (ℕ × α) × Blocks α) : List (ℕ × α) :=
  p.1 ++ concatBlocks k p.2

variable {k N : ℕ} {xs ys : List (ℕ × α)} {us vs : Blocks α}

theorem split_layer (m : xs ∈ Layer k N S) :
    xs ∈ assemble k '' (Layer (k+1) N S ×ˢ Words (S ×ˢ Layer (k+1) N S)) := by
  induction xs with
  | nil => exact ⟨([],[]),⟨by simp [Layer,Words],by simp [Words]⟩,rfl⟩
  | cons p xs ih =>
    obtain ⟨l,x⟩ := Words.parts m
    obtain ⟨⟨r,us⟩,⟨hr,hu⟩,e⟩ := ih x
    obtain ⟨i,a⟩ := p
    change r ++ concatBlocks k us = xs at e
    subst xs
    obtain ⟨ki,hi,ha⟩ := l
    rcases (show k ≤ i from ki).eq_or_lt with rfl|h
    · exact ⟨([],(a,r)::us),⟨by simp [Layer,Words],Words.cons ⟨ha,hr⟩ hu⟩,rfl⟩
    · exact ⟨((i,a)::r,us),⟨Words.cons ⟨h,hi,ha⟩ hr,hu⟩,rfl⟩

theorem Gap.before {ws : List (ℕ × α)} (p : Gap E (concatBlocks k us) ws)
    (m : ys ∈ Layer (k+1) N S) :
    Gap E (concatBlocks k us) (ys ++ ws) := by
  cases us with
  | nil => exact .nil
  | cons x us =>
    obtain ⟨a,r⟩ := x
    induction ys with
    | nil => exact p
    | cons b ys ih =>
      obtain ⟨i,t⟩ := b
      obtain ⟨⟨h,_,_⟩,g⟩ := Words.parts m
      exact .skip (Nat.le_of_succ_le h) (ih g)

theorem Gap.follow (h : Gap E xs ys) (m : ys ∈ Layer (k+1) N S)
    (g : Gap E (concatBlocks k us) (concatBlocks k vs)) :
    Gap E (xs ++ concatBlocks k us) (ys ++ concatBlocks k vs) := by
  induction h with
  | nil => exact g.before m
  | skip l _ ih => exact .skip l (ih (Words.parts m).2)
  | take e _ ih => exact .take e (ih (Words.parts m).2)

theorem Gap.blocks (p : Scattered (Both E (Gap E)) us vs)
    (m : vs ∈ Words (S ×ˢ Layer (k+1) N S)) :
    Gap E (concatBlocks k us) (concatBlocks k vs) := by
  induction p with
  | nil => exact .nil
  | @skip us vs z _ ih =>
    obtain ⟨a,r⟩ := z
    obtain ⟨⟨_,hr⟩,h⟩ := Words.parts m
    have t := (ih h).before hr
    cases us with
    | nil => exact .nil
    | cons u us =>
      obtain ⟨b,s⟩ := u
      exact .skip le_rfl t
  | @take us vs x y e _ ih =>
    obtain ⟨a,r⟩ := x
    obtain ⟨b,s⟩ := y
    obtain ⟨⟨_,hs⟩,h⟩ := Words.parts m
    exact .take e.1 (e.2.follow hs (ih h))

theorem assemble_mono {p q : List (ℕ × α) × Blocks α}
    (m : q ∈ Layer (k+1) N S ×ˢ Words (S ×ˢ Layer (k+1) N S))
    (h : Both (Gap E) (Scattered (Both E (Gap E))) p q) :
    Gap E (assemble k p) (assemble k q) := h.1.follow m.1 (.blocks h.2 m.2)

end LogicUnity.CrossRepo.HeightWilkenTrace

#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.split_layer
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.Gap.blocks
#print axioms LogicUnity.CrossRepo.HeightWilkenTrace.assemble_mono

