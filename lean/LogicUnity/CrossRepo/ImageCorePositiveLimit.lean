import LogicUnity.CrossRepo.ImageCoreStageSplice
import LogicUnity.CrossRepo.ImageCorePosStageOne
import LogicUnity.CrossRepo.ImageCorePosCollapse

/-!
# The precise positive limit needed for signed closure

The three formulations of the positive step agree. A proper
limit of positive iterates admits signed restart, including at
a signed stage that lands exactly on that limit.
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

open ImageCoreSignedRestart

include reg

theorem agree (t : (Set.Iio a).Countable) :
    posNext a = ImageCorePosStageOne.posNext a ∧
    posNext a = ImageCorePosCollapse.posNext a := by
  have d := posNext_spec reg t
  have e := ImageCorePosStageOne.posNext_spec reg t
  have f := ImageCorePosCollapse.posNext_spec reg t
  exact ⟨le_antisymm (d.2.2.1 _ e.2.1) (e.2.2.2 _ d.1 d.2.1),
    le_antisymm (d.2.2.1 _ f.2.1) (f.2.2.2 _ d.1 d.2.1)⟩

theorem agree_iter (n : ℕ) :
    positive reg n = ImageCorePosStageOne.posNext^[n] (botI reg) ∧
    positive reg n = ImageCorePosCollapse.posNext^[n] (botI reg) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [positive_succ,Function.iterate_succ_apply',Function.iterate_succ_apply',←ih.1,←ih.2]
    exact agree reg (positive_countable reg _)

theorem cofinal (b : p < leastPosCoreI reg) : ∃ n, p < positive reg n := by
  obtain ⟨t,_,r,k,_,_⟩ := ImageCorePosStageOne.posStage_core reg (Iio_botI_countable reg)
  obtain ⟨n,h⟩ := r p (b.trans_le (leastPosCoreI_le reg k))
  exact ⟨n,h.trans_eq (agree_iter reg n).1.symm⟩

theorem positive_isLUB : IsLUB (Set.range (positive reg)) (leastPosCoreI reg) := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact iterPosNext_le_leastPosCoreI reg n
  intro b r
  by_contra! e
  obtain ⟨n,h⟩ := cofinal reg e
  exact h.not_ge (r (Set.mem_range_self n))

theorem room_iff (u : botI reg < d) :
    Room d ↔ d = leastPosCoreI reg ∧ ∀ n, positive reg n < d := by
  constructor
  · intro h
    have e : d ≤ leastPosCoreI reg := by
      by_contra! b
      obtain ⟨a,_,t,k,_,_⟩ := h _ b
      obtain ⟨r,_,l,i,_⟩ := k _ t
      exact i.not_ge (posNext_le_leastPosCoreI reg l)
    have v : PosCoreI d := by
      classical
      intro F
      let G := insert (botI reg) (F.filter (· < d))
      have q : G.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
      have l : G.max' q < d := (Finset.mem_insert.mp (G.max'_mem q)).elim
        (fun t => t.trans_lt u) (fun z => (Finset.mem_filter.mp z).2)
      obtain ⟨a,b,t,_,k,r⟩ := h _ l
      obtain ⟨f,w,y⟩ := k F
      refine ⟨f,⟨w.1,?_,w.2.2⟩,fun _ i => (y _ i).trans r⟩
      intro x j b
      exact w.2.1 _ j ((Finset.le_max' G x (Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨j,b⟩))).trans_lt t)
    refine ⟨le_antisymm e (leastPosCoreI_le reg v),?_⟩
    intro n
    induction n with
    | zero => exact u
    | succ n ih =>
      obtain ⟨a,b,t,_,k,r⟩ := h _ ih
      rw [positive_succ]
      exact ((posNext_spec reg (positive_countable reg _)).2.2.1 b
        (posCovers_mono_left t.le k)).trans_lt r
  rintro ⟨rfl,v⟩ p b
  obtain ⟨n,w⟩ := cofinal reg b
  exact ⟨positive reg n,positive reg (n+1),w,positive_blocks reg n,
    positive_succ reg n ▸ (posNext_spec reg (positive_countable reg n)).2.1,v (n+1)⟩

theorem signed_limit (e : S = leastPosCoreI reg) (v : ∀ n, positive reg n < S) : S = C :=
  collapse_of_room reg ((room_iff reg (botI_lt_stageOneI reg)).mpr ⟨e,v⟩)

theorem signed_gap_at_limit (e : S = leastPosCoreI reg) (g : S < C) :
    ∃ n, positive reg n = S ∧ positive reg (n+1) = S := by
  by_contra! b
  apply g.ne
  apply signed_limit reg e
  intro n
  have d : positive reg n ≤ S := (iterPosNext_le_leastPosCoreI reg n).trans_eq e.symm
  exact d.lt_of_ne fun q => b n q (le_antisymm
    ((iterPosNext_le_leastPosCoreI reg _).trans_eq e.symm)
    (q ▸ positive_mono reg (Nat.le_succ n)))


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.agree
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.agree_iter
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.cofinal
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.positive_isLUB
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.room_iff
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.signed_limit
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.signed_gap_at_limit
