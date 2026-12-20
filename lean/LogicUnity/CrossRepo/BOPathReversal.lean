import LogicUnity.CrossRepo.BOPathSound

/-!
# Local and global reversals for Carlson's infinitary calculus

At a proposed height w, consistency for pseudoderivations is precisely
accessibility of w. This uses the actual waiting rule of CInf and
holds for arbitrary cut sets. No well-order assumption on r is used.
-/

namespace LogicUnity.CrossRepo.BOPath.Notation
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open Alexander313.Carlson (coreBound)
open HeightWilkenTrace (rank_coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}


open CarlsonRankedBetaCalculus
open Classical

namespace Semantics

variable {W : Type*} {r : W → W → Prop} {w : W}

theorem wait (bad : ¬Acc r w) (Γ : Sequent) (cuts : Set IFormula) :
    (Γ,w) ∈ PseudoderivableSet (RankedProd (CInf cuts) r) := by
  let X := {q : Sequent × W | ¬Acc r q.2}
  refine lemma_2_1_part2 (X:=X) ?_ (show (Γ,w) ∈ X from bad)
  rintro ⟨Δ,u⟩ h
  have k : ∃ z, r z u ∧ ¬Acc r z := by
    by_contra! a
    exact h (Acc.intro u a)
  obtain ⟨z,p,m⟩ := k
  refine ⟨{(Δ,z)},⟨{Δ},CInfRule.wait,?_,?_⟩,?_⟩
  · exact Set.image_singleton
  · rintro _ e
    obtain rfl := Set.mem_singleton_iff.mp e
    exact p
  · exact Set.singleton_subset_iff.mpr m

theorem local_iff (r : W → W → Prop) (w : W) (cuts : Set IFormula) :
    (∅,w) ∉ PseudoderivableSet (RankedProd (CInf cuts) r) ↔ Acc r w := by
  constructor
  · exact fun h => by_contra fun bad => h (wait bad _ _)
  intro a p
  obtain ⟨A,m,_⟩ := sound (fun _ => False) a p
  exact Finset.notMem_empty A m

theorem wf_iff (r : W → W → Prop) (cuts : Set IFormula) :
    WellFounded r ↔ ∀ w, (∅,w) ∉ PseudoderivableSet (RankedProd (CInf cuts) r) :=
  ⟨fun h w => (local_iff r w cuts).mpr (h.apply w),
    fun h => ⟨fun w => (local_iff r w cuts).mp (h w)⟩⟩

theorem valid_iff_accessible (r : W → W → Prop) (w : W) (cuts : Set IFormula) :
    (∀ Γ : Sequent, (Γ,w) ∈ PseudoderivableSet (RankedProd (CInf cuts) r) →
      ∀ v, sat v Γ) ↔ Acc r w := by
  constructor
  · intro h
    apply (local_iff r w cuts).mp
    intro p
    obtain ⟨A,m,_⟩ := h _ p (fun _ => False)
    exact Finset.notMem_empty A m
  exact fun a _ h v => sound v a h

theorem no_empty (cuts : Set IFormula) (c : Code) :
    (∅,c) ∉ PseudoderivableSet (onCodes (CInf cuts)) :=
  (wf_iff _ cuts).mp Code.wf c

end Semantics


end LogicUnity.CrossRepo.BOPath.Notation

#print axioms LogicUnity.CrossRepo.BOPath.Notation.Semantics.wait
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Semantics.local_iff
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Semantics.wf_iff
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Semantics.valid_iff_accessible
#print axioms LogicUnity.CrossRepo.BOPath.Notation.Semantics.no_empty
