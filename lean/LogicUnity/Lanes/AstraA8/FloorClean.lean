import LogicUnity.Lanes.AstraA8.RemoteCopy
import LogicUnity.Lanes.AstraA7.Floor
import LogicUnity.CrossRepo.RawUnderExact

/-! Locate the literal intersection of the clean calculus and
the five-row problem, without assuming the floor grammar. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}

open LogicUnity.Lanes.AstraA7 (Floor.F Stages.startTape)
open RawUnderExact RawRelativeClosure RawNodeProjection RawPointerAccessible

def landing := base++[nodeRow 0 3,nodeRow 3 4]
def floorCap := landing++[([0,1,2,3,4,5,6],3)]
def floorEntry := landing++[([3,4,5,6],1)]
def floorNode := landing++[nodeRow 4 5]

theorem pure_pre (u : Pure P) (pre : Q<+:P) : Pure Q := by
  obtain ⟨U,rfl⟩ := pre
  have eq := congrArg (List.take Q.length) (show (Q++U).map skeletal=Q++U from u)
  rwa [←List.map_take,List.take_left] at eq

theorem small_floor (h : Under Floor.F P) :
    Stages.startTape 1<+:P ∨ P=floorCap ∨ P=floorEntry ∨ Pure P := by
  have anc (U) (u : Under Floor.F U) : Valid U ∧ Stable U := by
    induction u with
    | self => exact ⟨valid_iff_syntax.mpr (by decide),stable_of_local (by decide)⟩
    | pre _ e b ih => exact ⟨ih.1.prefix b e,stable_prefix ih.1 ih.2 e⟩
    | step _ g ih => exact ⟨raw_call_valid ih.1 g.choose_spec,raw_stable ih.1 ih.2 g⟩
  induction h with
  | self => exact .inl (List.prefix_append ..)
  | @pre U Q u a b ih =>
    by_cases eq : Q=U
    · rwa [eq]
    have proper : Q<+:U.dropLast := List.prefix_of_prefix_length_le a (List.dropLast_prefix _)
      (by have l := mt a.eq_of_length_le eq;rw [List.length_dropLast];omega)
    rcases ih with keep|rfl|rfl|plain
    · rcases le_or_gt (Stages.startTape 1).length Q.length with le|lt
      · exact .inl (List.prefix_of_prefix_length_le keep a le)
      exact .inr (.inr (.inr (pure_pre (P:=(Stages.startTape 1).dropLast) rfl
        (List.prefix_of_prefix_length_le a ((List.dropLast_prefix _).trans keep)
          (by rw [List.length_dropLast];omega)))))
    · exact .inr (.inr (.inr (pure_pre (P:=landing) rfl proper)))
    · exact .inr (.inr (.inr (pure_pre (P:=landing) rfl proper)))
    exact .inr (.inr (.inr (pure_pre plain a)))
  | @step U Q u g ih =>
    obtain ⟨v,s⟩ := anc U u
    rcases ih with keep|rfl|rfl|plain
    · rcases keep.length_le.eq_or_lt with eq|lt
      · obtain rfl := keep.eq_of_length eq
        exact .inr (.inl (step_M (by decide) (show M (Stages.startTape 1)=some floorCap by decide)
          g.choose_spec))
      exact .inl ((List.prefix_of_prefix_length_le keep (List.dropLast_prefix _)
        (by rw [List.length_dropLast];omega)).trans (stable_step_prefix v s g))
    · exact .inr (.inr (.inl (step_M (by decide) (show M floorCap=some floorEntry by decide)
        g.choose_spec)))
    · rw [step_M (by decide) (show M floorEntry=some floorNode by decide) g.choose_spec]
      exact .inr (.inr (.inr rfl))
    exact .inr (.inr (.inr (pure_closed v plain g)))

theorem floor_clean (h : Under Floor.F P) (c : Clean P) :
    P=floorEntry ∨ Pure P := by
  rcases small_floor h with e|rfl|w
  · exact ((show ¬Clean (Stages.startTape 1) by decide) (clean_pre c e)).elim
  · exact ((show ¬Clean floorCap by decide) c).elim
  exact w

theorem floor_clean_rank (h : Under Floor.F P) (v : Valid P) (c : Clean P) : Ranked P := by
  rcases floor_clean h c with rfl|u
  · exact colored_ranked (by decide)
  exact pure_ranked _ v u

#print axioms pure_pre
#print axioms small_floor
#print axioms floor_clean
#print axioms floor_clean_rank
end LogicUnity.Lanes.AstraA8.Transform

