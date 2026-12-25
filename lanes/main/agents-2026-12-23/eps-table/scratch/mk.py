import re
P='lanes/main/agents-2026-12-23/'
src=open(P+'eps-block-next/scratch/DraftCopy.lean').read().split('\n')
L=lambda a,b:'\n'.join(src[a-1:b])
def rep(s,a,b,n=1):
    assert s.count(a)==n,(a,s.count(a)); return s.replace(a,b)
opens='''namespace LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawFrozenSuffixCopy RawIsolatedProduct RawTransientClosure RawAffineTransient
open BOPath.Successor Mixed.Normal
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open GeminiCrossRootEpsBlocks (attach_pairAt_eq_upgrade)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
'''
# module 1: grammar, soundness, decoders, table
tab=L(255,679)
# replace the whole decoder lemma for lists by a direct one
i=tab.index('theorem decodeProg_onto'); j=tab.index('/-- **Computable atom table above')
tab=tab[:i]+'''theorem decodeList_onto (prog : List EpsStep) :
    ∃ (fuel : ℕ) (cs : List ℕ), ∀ f ≥ fuel, cs.map (decodeEpsStep f) = prog := by
  induction prog with
  | nil => exact ⟨0, [], fun _ _ => rfl⟩
  | cons s ss ih =>
    obtain ⟨fs, ns, hns⟩ := decodeEpsStep_onto s
    obtain ⟨fss, cs, hcs⟩ := ih
    refine ⟨max fs fss, ns :: cs, fun f hf => ?_⟩
    rw [List.map_cons, hns f (le_trans (le_max_left _ _) hf), hcs f (le_trans (le_max_right _ _) hf)]

theorem decodeProg_onto (prog : List EpsStep) : ∃ fuel n, ∀ f ≥ fuel, decodeProg f n = prog := by
  obtain ⟨fuel, cs, h⟩ := decodeList_onto prog
  refine ⟨fuel, Encodable.encode cs, fun f hf => ?_⟩
  rw [decodeProg, Encodable.encodek, Option.getD_some]
  exact h f hf

'''+tab[j:]
h1='''import LogicUnity.CrossRepo.GeminiCrossRootEpsBlocks
/-!
# CROSS-ROOT: a table of blocks for the epsilon numbers from C on (the table)

**Source.** This file and `RoadCrossRootEpsTabAll` are taken from an unfinished draft by Gemini, `GeminiCrossRootEpsBlocksComp` (claim `2026-12-23-2020-gemini-cross-root-eps-blocks-computable`), which did not check. The grammar, the table, the statements and the plan of the proofs are Gemini's. Claude (Opus 5.6) left out the part below ζ₀ and repaired the proofs that failed (`decodeProg_onto` here).

* `EpsStep`: one step from a block of epsilon rank to another; `runProg`: a list of steps, from the block of C.
* `progOk`, with a budget: the blocks used as data in the steps are found in the cone of the chain.
* `aboveCoreTab T₀ k`: decodes `k` to a budget and a list of steps, checks it, and gives the block.
* **`aboveCoreTab_ok`**: every entry has an epsilon number as rank, and its ε-jump lies in the cone. (Every number is reached: next file.)
-/
'''
t1=h1+opens+tab+'''
end LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.progOk_sound
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.decodeProg_onto
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.aboveCoreTab_ok
'''
open(P+'eps-table/scratch/RoadCrossRootEpsTab.lean','w').write(t1)
# module 2: completeness
helpers=L(52,94)
helpers+='''

private theorem reaches_step_of_ne {A B : Pat} (h : Reaches A B) (hne : A ≠ B) :
    ∃ R, StepR rawStep R A ∧ Reaches R B := by
  cases h with
  | refl => exact absurd rfl hne
  | tail w step => exact ⟨_, step, w⟩
'''
allp=L(681,1425)
allp=allp[:allp.index('/-- Specialization: `dBase')] if '/-- Specialization: `dBase' in allp else allp
allp=rep(allp,'''    obtain ⟨f₁, hf₁⟩ := hp
    obtain ⟨f₂, hf₂⟩ := hV
    obtain ⟨f₃, hf₃⟩ := inscribeIter_ok hp hV hbs n
''','''    obtain ⟨f₃, hf₃⟩ := inscribeIter_ok hp hV hbs n
    obtain ⟨f₁, hf₁⟩ := hp
    obtain ⟨f₂, hf₂⟩ := hV
''')
allp=rep(allp,'''  have h := compCovPos_extend_acc g₀ (raw_calls_accessible hV.rank) hV rV (.refl _)
    ⟨0, rfl⟩''','''  have h := compCovPos_extend_acc g₀ (raw_calls_accessible hV.rank) hV rV (.refl _)
    (p := .zero) ⟨0, rfl⟩''')
allp=rep(allp,'    reached_of_inplace g₀ n dX','    (stem_root T₀ n).trans (InPlace.reaches dX (ceiling_block (support g₀ n)))')
allp=rep(allp,'(.tail (.refl _) ⟨','(.tail .refl ⟨',4)
allp=rep(allp,'''  rw [Nat.unpair_pair, hdec f (le_max_left _ _)]
  dsimp only
''','''  rw [Nat.unpair_pair]
  dsimp only
  rw [hdec f (le_max_left _ _)]
''')
h2='''import RoadCrossRootEpsTab
/-!
# CROSS-ROOT: a table of blocks for the epsilon numbers from C on (every number is reached)

From the same draft by Gemini as `RoadCrossRootEpsTab`; see there. The proof follows `GeminiCrossRootEpsBlocks.eps_advance_in_cone` and keeps the list of steps.

* `CompCoversBase T₀ b F`: over a block of epsilon rank z, every epsilon number from z on and below the next value of F is given by a checked list of steps.
* **`aboveCoreTab_complete`**: with this for the base itself, every epsilon number from C on and below H is the rank of a table entry. `epsTab_all`: the case of the plain ε-jump, without hypotheses.
-/
'''
t2=h2+opens+helpers+'\n'+allp+'''
/-- **The table of the chain.** Every entry is a block of epsilon rank whose ε-jump lies in the cone, and every epsilon number from C on and below H is the rank of an entry. -/
theorem epsTab_all : AtomsOk epsStep (aboveCoreTab epsStep) ∧
    ∀ a, coreBound ≤ ε_ a → ε_ a < height εF → ∃ k, Block (aboveCoreTab epsStep k) (ε_ a) :=
  ⟨aboveCoreTab_ok epsilon_jump, fun a lo hi =>
    aboveCoreTab_complete epsilon_jump compCoversBase_eps lo hi (omega0_opow_epsilon a)⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.aboveCoreTab_complete
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Compose.EpsTab.epsTab_all
'''
open(P+'eps-table/scratch/RoadCrossRootEpsTabAll.lean','w').write(t2)
