import LogicUnity.CrossRepo.CodexRecoverCuts

/-!
# Transfer on every pair of words, on two arbitrary points

The projection into the lower action commutes with every generated word.
It preserves movement and thus takes a common strictly moving value to
another common strictly moving value. This works for arbitrary finite
families. Combined with ordinal separation this gives full signed recovery
on two words, of any shifts, without a hypothesis on their critical points.
-/

namespace LogicUnity.CrossRepo.CodexRecoverTwo

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts
open DotRecoverFullOreActual DotRecoverFullActualLowerAge DotRecoverFullGapQuotient
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o
local notation "Cmp'" => universeComp ho'
local notation "O'" => Set.Iio o'

/-- A word carries the two ordinals to opposite sides of a critical
point. Both the word and the critical point are arbitrary. -/
def Split (z : Self ho) (x y : O) : Prop :=
  ∃ u v, atPoint z u x < cp z v ∧ cp z v ≤ atPoint z u y

theorem Split.lt {z : Self ho} {x y : O} (h : Split z x y) : x < y := by
  obtain ⟨u,v,l,r⟩ := h
  exact ((actual z).strict u).lt_iff_lt.mp (l.trans_le r)

theorem project_move (z : Self ho) (z' : Self ho') (a : Code) {x : O}
    (h : x < atPoint z a x) : project z z' x < project z z' (atPoint z a x) := by
  have hx : cp z a ≤ x := le_of_not_gt fun p => h.ne' ((Alg).crit_fix _ _ p)
  rw [project_act]
  exact low_moves _ _ ((project_crit z z' a x).mp hx)

theorem split_move (z : Self ho) (a : Code) {x : O} (h : x < atPoint z a x) :
    Split z x (atPoint z a x) :=
  (project_lt_iff z z _ _).mp (project_move z z a h)

/-- Distinct comparisons need separation only when tested by the pattern.
There is no restriction on the number of points or words. -/
theorem transfer_split (z : Self ho) (z' : Self ho') {ι : Type} [Finite ι]
    {W : Set Code} (hW : W.Finite) {P : Pattern ι} {x : ι → O}
    (showing : Shows Cmp z W P x)
    (order : ∀ i j, x i < x j → Split z (x i) (x j))
    (edges : ∀ a ∈ W, ∀ i j, atPoint z a (x i) ≠ x j →
      Split z (atPoint z a (x i)) (x j) ∨ Split z (x j) (atPoint z a (x i))) :
    Observes Cmp' z' W P := by
  apply (lower_observes_iff z' hW P).mp
  refine ⟨project z z' ∘ x,fun i j => ?_,fun a ha i j => ?_⟩
  · exact ((project_lt_iff z z' (x i) (x j)).trans
      (Iff.intro Split.lt (order i j))).trans (showing.1 _ _)
  · change low z' a (project z z' (x i)) = project z z' (x j) ↔ _
    rw [← project_act]
    apply Iff.trans _ (showing.2 _ ha _ _)
    constructor
    · intro h
      by_contra he
      rcases edges a ha i j he with p|p
      · exact ((project_lt_iff z z' _ _).mpr p).ne h
      · exact ((project_lt_iff z z' _ _).mpr p).ne' h
    · exact congrArg (project z z')

/-- Every word of the family has the same strictly moving value. -/
def Common (z : Self ho) (W : Set Code) : Prop :=
  ∃ x y : O, x < y ∧ ∀ a ∈ W, atPoint z a x = y

def commonPattern : Pattern (Fin 2) where
  lt i j := i = 0 ∧ j = 1
  move _ i j := i = 0 ∧ j = 1

theorem common_transfer (z : Self ho) (z' : Self ho') {W : Set Code}
    (hW : W.Finite) (ne : W.Nonempty) (h : Common z W) : Common z' W := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨x,y,lt,all⟩ := h
  let l := project z z' x
  let r := project z z' y
  have lr : l < r := by
    have e := all a ha
    have hl := project_move z z' a (lt.trans_eq e.symm)
    rw [e] at hl
    exact hl
  have lower : LowerObserves z' W commonPattern := by
    refine ⟨![l,r],fun i j => ?_,fun b hb i j => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [commonPattern,lr,lr.not_gt]
    · have bl : low z' b l = r := (project_act z z' b x).symm.trans
        (congrArg (project z z') (all b hb))
      have br : r < low z' b r := bl.symm.trans_lt (lower_strict (actual z') b lr)
      fin_cases i <;> fin_cases j
      · exact iff_of_false (fun e => lr.ne' (bl.symm.trans e)) (by simp [commonPattern])
      · exact iff_of_true bl (by simp [commonPattern])
      · exact iff_of_false (lr.trans br).ne' (by simp [commonPattern])
      · exact iff_of_false br.ne' (by simp [commonPattern])
  obtain ⟨p,hp⟩ := (lower_observes_iff z' hW commonPattern).mp lower
  exact ⟨p 0,p 1,(hp.1 _ _).mpr ⟨rfl,rfl⟩,fun b hb => (hp.2 b hb _ _).mpr ⟨rfl,rfl⟩⟩

theorem common_iff (z : Self ho) (z' : Self ho') {W : Set Code} (hW : W.Finite) :
    Common z W ↔ Common z' W := by
  rcases W.eq_empty_or_nonempty with h|h
  · subst W
    exact iff_of_true ⟨_,_,(Alg).crit_lt z,by simp⟩
      ⟨_,_,(universeAlgebra ho').crit_lt z',by simp⟩
  · exact ⟨common_transfer z z' hW h,common_transfer z' z hW h⟩

theorem common_pair (z : Self ho) (a b : Code) :
    Common z {a,b} ↔
      ∃ x : O, max (cp z a) (cp z b) ≤ x ∧ atPoint z a x = atPoint z b x := by
  constructor
  · rintro ⟨x,y,lt,h⟩
    have bound (c : Code) (hc : c ∈ ({a,b} : Set Code)) : cp z c ≤ x :=
      le_of_not_gt fun p => lt.ne (((Alg).crit_fix _ _ p).symm.trans (h c hc))
    exact ⟨x,max_le (bound a (by simp)) (bound b (by simp)),
      (h a (by simp)).trans (h b (by simp)).symm⟩
  · rintro ⟨x,h,eq⟩
    refine ⟨x,atPoint z b x,
      GeminiRecoverCompCoinc.act_gt_self_of_crit_le _ ((le_max_right _ _).trans h),?_⟩
    simp only [Set.forall_mem_insert,Set.mem_singleton_iff,forall_eq]
    exact ⟨eq,trivial⟩

/-- Complete signed two-point observations for any two mixed words,
including all unequal shifts and all equal critical points. -/
theorem two_words (z : Self ho) (z' : Self ho') (a b : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({a,b} : Set Code) P ↔ Observes Cmp' z' ({a,b} : Set Code) P := by
  apply (two_iff_coinc z z' a b).mpr _ P
  rw [← common_pair,← common_pair]
  exact common_iff z z' ((Set.finite_singleton b).insert a)

#print axioms transfer_split
#print axioms common_iff
#print axioms two_words
end LogicUnity.CrossRepo.CodexRecoverTwo
