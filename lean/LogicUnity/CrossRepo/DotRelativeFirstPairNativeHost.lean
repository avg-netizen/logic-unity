import LogicUnity.CrossRepo.DotRelativeFirstPairResolved
import LogicUnity.CrossRepo.DotWilkenHeightTerminalChainRecursion

namespace LogicUnity.CrossRepo.DotRelativeFirstPairNativeHost
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A rel2 admissible_epsilon)
open RnCarlson2016Part1Sec2 (AddIndec)
open RnCarlsonRow2Recurrence
open RnChainVeblenCube
open DotRelativeFirstPair
open DotRelativeFirstPairResolved
open RelativeBelowEpsilon (NextEps exists_nextEps)
open DotWilkenHeight

private theorem chainTop_zero_iff {ρ t : O} :
    RelativeChainTop ρ 0 t ↔ ∃ x, ProperPair ρ x t := by
  constructor
  · rintro ⟨g,S,E,last⟩
    have h : nativeChainLast (n:=0)=(1:Fin 2) := by apply Fin.ext; rfl
    rw [h] at last
    exact ⟨g 0,(S (by decide : (0:Fin 2)<1)).trans_eq last,
      last ▸ E 0 1 (by decide)⟩
  · rintro ⟨x,xt,r⟩
    let g : Fin 2→O := ![x,t]
    refine ⟨g,?_,?_,?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [g]
    · intro i j h
      fin_cases i <;> fin_cases j
      · exact rel2_refl _ _
      · exact r
      · exact False.elim ((by decide : ¬(1:Fin 2)≤0) h)
      · exact rel2_refl _ _
    · rfl

/-- Exact target test in the terminal chart of a specified outer epsilon.
Uses the actual first relative pair, not an assumed template or `μ ≥ d`. -/
theorem terminal_has_pair_iff {R : Rows} (hR : presents (·≤2) false R)
    {α d : O} (aa : α<A) (ep : (ω:O)^α=α) (H : NextEps α d) :
    (∃ t, RelativeChainTop α 0 t ∧
      liftChart R α (nuVal R α (muVal R α)) t ≤ lh2 R (nuVal R α (muVal R α))) ↔
    liftChart R α (nuVal R α (muVal R α)) (d*(ω+1)) ≤ lh2 R (nuVal R α (muVal R α)) := by
  have indec : AddIndec α := ⟨zero_lt_one.trans (admissible_epsilon ep).1,
    ep ▸ Ordinal.isPrincipal_add_omega0_opow α⟩
  obtain ⟨pair,first⟩ := firstPair_nextEps indec H
  have mono := (chart_strictMono (v:=nuVal R α (muVal R α)) hR aa ep).monotone
  constructor
  · rintro ⟨t,C,reach⟩
    obtain ⟨x,X⟩ := chainTop_zero_iff.1 C
    exact (mono (first x t X).2).trans reach
  · intro reach
    exact ⟨_,chainTop_zero_iff.2 ⟨_,pair⟩,reach⟩

/-- Exact description of the first native component hosting a proper
three-point row-two chain, expressed as an ordinal terminal chart test. -/
theorem first_native_three_chain_host {R : Rows} (hR : presents (·≤2) false R) :
    IsLeast {α : O | α<A ∧ (ω:O)^α=α ∧ ∃ d, NextEps α d ∧
      liftChart R α (nuVal R α (muVal R α)) (d*(ω+1)) ≤ lh2 R (nuVal R α (muVal R α))}
      (nativeChainIndex 1) := by
  have I := native_chain_first_terminal_host hR 0
  obtain ⟨aA,ep,C⟩ := I.1
  obtain ⟨d,D⟩ := exists_nextEps (nativeChainIndex 1)
  refine ⟨⟨aA,ep,d,D,(terminal_has_pair_iff hR aA ep D).1 C⟩,?_⟩
  rintro α ⟨aA,ep,d,D,h⟩
  exact I.2 ⟨aA,ep,(terminal_has_pair_iff hR aA ep D).2 h⟩

#print axioms terminal_has_pair_iff
#print axioms first_native_three_chain_host
end LogicUnity.CrossRepo.DotRelativeFirstPairNativeHost
