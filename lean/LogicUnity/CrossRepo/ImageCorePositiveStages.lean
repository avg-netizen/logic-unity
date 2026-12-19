import LogicUnity.CrossRepo.ImageCoreTerminal

/-!
# All positive stages separate the proper entries

After one more positive stage even the truth of each terminal
extension is constant. Both assertions use the original Fact.
-/

namespace LogicUnity.CrossRepo.ImageCoreBlocks

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse ImageCorePosCollapseAndTruncation

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}
local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg


noncomputable def positive (reg : Reg Ω) (n : ℕ) := posNext^[n] (botI reg)

def Blocks (a : Ω) :=
  ∀ p < a, ∃ r, (Set.Iio r).Countable ∧ r ≤ p ∧ p < posNext r ∧ posNext r ≤ a

theorem Blocks.step (h : Blocks a) (t : (Set.Iio a).Countable) (u : a ≤ posNext a) :
    Blocks (posNext a) := by
  intro p l
  rcases lt_or_ge p a with b|b
  · obtain ⟨r,c,i,v,w⟩ := h p b
    exact ⟨r,c,i,v,w.trans u⟩
  exact ⟨a,t,b,l,le_rfl⟩

include reg

theorem positive_succ (n : ℕ) : positive reg (n+1) = posNext (positive reg n) :=
  Function.iterate_succ_apply' ..

theorem positive_countable (n : ℕ) : (Set.Iio (positive reg n)).Countable :=
  iterPosNext_countable reg n

theorem positive_mono : Monotone (positive reg) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [positive_succ]
  exact (posNext_spec reg (positive_countable reg _)).1

theorem positive_blocks (n : ℕ) : Blocks (positive reg n) := by
  induction n with
  | zero => exact fun p l => ((botI_le reg p).not_gt l).elim
  | succ n ih =>
    rw [positive_succ]
    exact ih.step (positive_countable reg _) (posNext_spec reg (positive_countable reg _)).1

theorem least_blocks : Blocks (leastPosCoreI reg) := by
  intro p b
  have i : (Set.Iio p).Countable := (Iio_leastPosCoreI_countable reg).mono fun _ r => r.trans b
  refine ⟨p,i,le_rfl,(posNext_spec reg i).1.lt_of_ne ?_,posNext_le_leastPosCoreI reg b.le⟩
  exact fun e => b.not_ge (leastPosCoreI_le reg ((posNext_eq_iff reg i).mp e.symm))

theorem Blocks.safe (h : Blocks a) (b : p < a) : Safe p a := by
  obtain ⟨r,c,i,v,w⟩ := h p b
  intro xs d l e k t x s
  exact (safe_next reg c i v e k t _ s).trans_le w

theorem Blocks.below (h : Blocks a) (t : Fact zs l)
    (v : l+2 ≤ zs.length) (y : ∃ x ∈ zs, x < a) : ∀ x ∈ zs.dropLast, x < a := by
  obtain ⟨x,j,y⟩ := y
  obtain ⟨i,b,rfl⟩ := List.mem_iff_getElem.mp j
  have g : zs[0]'(by omega) < a :=
    (low_of_at (fact_shape t).1 b (Nat.zero_le _) le_rfl).trans_lt y
  obtain ⟨r,c,k,d,w⟩ := h _ g
  exact fun _ z => (below_all reg c t (by omega) k d _ z).trans_le w

theorem Blocks.tops (h : Blocks a) (v : ∀ x ∈ xs, x < a)
    (m : PosCovers a c) (k : PosCovers a d) :
    Fact (xs ++ [c]) l ↔ Fact (xs ++ [d]) l := by
  cases xs with
  | nil =>
    have n (z : Ω) : ¬Fact ([] ++ [z]) l := by
      intro t
      have s := (fact_shape t).2
      simp at s
      omega
    exact iff_of_false (n _) (n _)
  | cons p w => exact constant k m (h.safe reg (v p List.mem_cons_self)) rfl v

theorem positive_tops (v : ∀ x ∈ xs, x < positive reg n)
    (m : positive reg (n+1) ≤ c) (k : positive reg (n+1) ≤ d) :
    Fact (xs ++ [c]) l ↔ Fact (xs ++ [d]) l := by
  rw [positive_succ] at m k
  have t := (posNext_spec reg (positive_countable reg n)).2.1
  exact (positive_blocks reg n).tops reg v (posCovers_mono_right m t) (posCovers_mono_right k t)


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Blocks.step
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.positive_succ
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.positive_countable
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.positive_mono
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.positive_blocks
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.least_blocks
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Blocks.safe
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Blocks.below
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Blocks.tops
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.positive_tops
