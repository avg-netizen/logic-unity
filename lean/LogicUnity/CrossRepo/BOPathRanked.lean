import LogicUnity.CrossRepo.BOPathOrder
import LogicUnity.CrossRepo.CarlsonRankedBetaCalculus

/-!
# Exact transport of ranked proofs along the BO notation

Both directions hold for arbitrary rule systems, including rules with
infinitely many premises. Each premise is assigned its own smaller
code. Uniform bounds on the sizes of their names are unnecessary.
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

variable {S W : Type*} {C : RuleSystem S} {r : W → W → Prop} {s : S} {w : W}

theorem ranked_step :
    Derivable (RankedProd C r) (s,w) ↔
      ∃ P, (P,s) ∈ C ∧ ∀ p ∈ P, ∃ v, r v w ∧ Derivable (RankedProd C r) (p,v) := by
  constructor
  · intro h
    cases h with
    | @step Q _ hQ hD =>
      obtain ⟨P,hP,t,m⟩ := hQ
      refine ⟨P,hP,fun p hp => ?_⟩
      rw [← t] at hp
      obtain ⟨⟨p',v⟩,k,e⟩ := hp
      change p' = p at e
      subst p'
      exact ⟨v,m _ k,hD _ k⟩
  rintro ⟨P,hP,d⟩
  let Q := {q : S × W | q.1 ∈ P ∧ r q.2 w ∧ Derivable (RankedProd C r) q}
  have f : Prod.fst '' Q = P := by
    apply Set.Subset.antisymm
    · exact fun _ ⟨_,h,e⟩ => e ▸ h.1
    intro p hp
    obtain ⟨v,h,g⟩ := d p hp
    exact ⟨(p,v),⟨hp,h,g⟩,rfl⟩
  exact .step (P:=Q) ⟨P,hP,f,fun _ h => h.2.1⟩ (fun _ h => h.2.2)

def onCodes (C : RuleSystem S) := RankedProd C ((· < ·) : Code → Code → Prop)

theorem transport (C : RuleSystem S) (s : S) (c : Code) :
    Derivable (onCodes C) (s,c) ↔
      Derivable (RankedProd C ((· < ·) : O → O → Prop)) (s,c.val) := by
  induction c using Code.induction generalizing s with
  | step c ih =>
    unfold onCodes
    rw [ranked_step,ranked_step]
    constructor
    · rintro ⟨P,h,t⟩
      refine ⟨P,h,fun p m => ?_⟩
      obtain ⟨d,l,v⟩ := t p m
      exact ⟨d.val,(d.lt c).mp l,(ih d l p).mp v⟩
    rintro ⟨P,h,t⟩
    refine ⟨P,h,fun p m => ?_⟩
    obtain ⟨a,l,v⟩ := t p m
    obtain ⟨d,rfl⟩ := Code.onto (l.trans c.below)
    have u := (d.lt c).mpr l
    exact ⟨d,u,(ih d u p).mpr v⟩

theorem pseudo (C : RuleSystem S) :
    PseudoderivableSet (onCodes C) = DerivableSet (onCodes C) :=
  pseudoderivableSet_rankedProd_eq_derivableSet C Code.wf

theorem pseudo_iff (C : RuleSystem S) (s : S) (c : Code) :
    (s,c) ∈ PseudoderivableSet (onCodes C) ↔
      Derivable (RankedProd C ((· < ·) : O → O → Prop)) (s,c.val) := by
  rw [pseudo]
  exact transport C s c

theorem unlabelled (C : RuleSystem S) (s : S) :
    (∃ c : Code, (s,c) ∈ PseudoderivableSet (onCodes C)) ↔
      ∃ a < coreBound, Derivable (RankedProd C ((· < ·) : O → O → Prop)) (s,a) := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c.val,c.below,(pseudo_iff C s c).mp h⟩
  rintro ⟨a,l,h⟩
  obtain ⟨c,rfl⟩ := Code.onto l
  exact ⟨c,(pseudo_iff C s c).mpr h⟩


end LogicUnity.CrossRepo.BOPath.Notation

#print axioms LogicUnity.CrossRepo.BOPath.Notation.ranked_step
#print axioms LogicUnity.CrossRepo.BOPath.Notation.transport
#print axioms LogicUnity.CrossRepo.BOPath.Notation.pseudo
#print axioms LogicUnity.CrossRepo.BOPath.Notation.pseudo_iff
#print axioms LogicUnity.CrossRepo.BOPath.Notation.unlabelled
