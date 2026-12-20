import LogicUnity.CrossRepo.ImageCoreCofinalLiftChainWitness

/-!
# Arbitrarily long all-width chains with a common root without contact

Choose the least starting point passing the prescribed tests after
a stopped successor. Contact at its component root would give an
earlier row extending beyond reach to that active root. Nesting
would then give an equally long chain earlier, still passing all
the tests.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


open ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

theorem stopped_root_after (v : Stopped p) (l : p ≤ x) :
    p ≤ reachRoot reg x := by
  have t := reach_reachRoot reg x
  exact le_of_not_gt fun h => v _ h (t.trim h.le l)

include reg in
theorem reach_tests (v : Stopped p) (l : p ≤ x) (s : ∀ a ∈ F, a < p) (t : Reach x y) :
    Tests F d x ↔ Tests F d y := by
  have m := (reach_reachRoot reg x).trans t
  have k := stopped_reachRoot reg x
  have low (a) (i : a ∈ F) := (s _ i).trans_le (stopped_root_after reg v l)
  unfold Tests
  rw [low_type k low m (reach_reachRoot reg x).1 t.1,low_type k low m m.1 le_rfl]

theorem no_contact_chain (n : ℕ) (low : ∀ z ∈ F, z ≤ b) (bd : b < D) :
    ∃ r x y, b < r ∧ Stopped r ∧ ¬ Contact r ∧ Tests F D r ∧
      r < x ∧ WideChain reg n x y ∧ Reach r (crest reg y) ∧ crest reg y < D := by
  obtain ⟨p,u,l,v,z,j⟩ := stopped_successor reg bd
  let A := {x | p ≤ x ∧ Tests F D x ∧ ∃ y, WideChain reg n x y}
  have small (a) (m : a ∈ F) := (low _ m).trans_lt l
  obtain ⟨a,c,m,_,w⟩ := wide_chain_below reg n (fun _ i => (small _ i).trans u) u
  have ia : a ∈ A := ⟨m.1.le,m.2.2,c,w⟩
  let x := wellFounded_lt.min A ⟨a,ia⟩
  have ix : x ∈ A := wellFounded_lt.min_mem A _
  obtain ⟨y,o⟩ := ix.2.2
  have xd : x < D := (wellFounded_lt.min_le ia).trans_lt m.2.1
  let r := reachRoot reg x
  have s : Stopped r := stopped_reachRoot reg _
  have reach : Reach r x := reach_reachRoot reg _
  have pr : p ≤ r := stopped_root_after reg v ix.1
  have test : Tests F D r := (reach_tests reg v pr small reach).mpr ix.2.1
  have rx := reach.1.lt_of_ne (fun e => o.ends.not_sparse (e ▸ sparse_of_stopped s))
  refine ⟨r,x,y,l.trans_le pr,s,?_,test,rx,o,reach.trans o.ends.reach,
    (reach_le_reachMax reg xd o.ends.reach).trans_lt (reachMax_lt_D reg xd)⟩
  intro k
  have lt := pr.lt_of_ne (fun e => k.no_prev _ (e ▸ j))
  obtain ⟨a',b',h,_,g,i⟩ := k.wide reg (F:=insert p F) (fun _ o =>
    (Finset.mem_insert.mp o).elim (fun e => e.trans_lt lt)
      (fun m => (small _ m).trans lt))
  have ar := (triple_shape h).1.trans (triple_shape h).2
  have ad := ar.trans (rx.trans xd)
  have e : Beyond reg a' b' r := ⟨ad,h,lt_of_not_ge (fun l =>
    s _ ar ((reach_reachMax reg ad).trim ar.le l))⟩
  have active : Active r := ⟨x,rx,reach⟩
  obtain ⟨t,pt,ca⟩ := (e.nest active (n+1)).chain (g _ (Finset.mem_insert_self _ _))
  have fa : Tests F D a' := fun xs k h =>
    i.subset (Finset.subset_insert _ _) _ _ (test xs k h)
  have ft := (reach_tests reg v pt.le small ca.ends.pin.reach).mpr fa
  exact wellFounded_lt.not_lt_min A (show t ∈ A from ⟨pt.le,ft,a',ca⟩)
    (ca.ends.pin.lt.trans (ar.trans rx))


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.stopped_root_after
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.reach_tests
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.no_contact_chain
