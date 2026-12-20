import LogicUnity.CrossRepo.BOPathSeriesCutoff

/-!
# Ranked inference on all nested cones

Every derivation below the supremum has a literal raw height.
This equivalence uses no effectiveness hypothesis on the rules
or on the individual premise sets.
-/

namespace LogicUnity.CrossRepo.BOPath.Series
open LogicUnity.TrackA.Raw
open RawCallOrder RawLiteralReach RawRankCutCertificates
open Primrec
open Notation (pathOf number path_number number_path)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {i j m n k : ℕ} {x y a b : O} {P Q : Pat}
variable {xs ys : List ℕ}

open CarlsonRankedBetaCalculus

variable {p : ℕ → Pat} {f : ℕ → O}
variable {S : Type*}

def ranked (p : ℕ → Pat) (C : RuleSystem S) := RankedProd C (precedes p)

theorem Chain.wf (h : Chain p f) : WellFounded (precedes p) :=
  h.iso.toRelEmbedding.wellFounded wellFounded_lt

theorem Chain.proof (h : Chain p f) (C : RuleSystem S) (s : S) (i : ℕ) :
    Derivable (ranked p C) (s,i) ↔
      Derivable (RankedProd C ((· < ·) : O → O → Prop)) (s,h.val i) := by
  induction i using h.wf.induction generalizing s with
  | h i ih =>
    unfold ranked
    rw [Notation.ranked_step,Notation.ranked_step]
    constructor
    · rintro ⟨P,k,t⟩
      refine ⟨P,k,fun q m => ?_⟩
      obtain ⟨j,l,d⟩ := t q m
      exact ⟨h.val j,h.ord.mp l,(ih j l q).mp d⟩
    rintro ⟨P,k,t⟩
    refine ⟨P,k,fun q m => ?_⟩
    obtain ⟨a,l,d⟩ := t q m
    obtain ⟨j,rfl⟩ := h.onto (l.trans (h.val_lt i))
    exact ⟨j,h.ord.mpr l,(ih j (h.ord.mpr l) q).mpr d⟩

theorem Chain.pseudo (h : Chain p f) (C : RuleSystem S) (s : S) (i : ℕ) :
    (s,i) ∈ PseudoderivableSet (ranked p C) ↔
      Derivable (RankedProd C ((· < ·) : O → O → Prop)) (s,h.val i) := by
  unfold ranked
  rw [pseudoderivableSet_rankedProd_eq_derivableSet C h.wf]
  exact h.proof C s i

theorem consistent (i : ℕ) (cuts : Set IFormula) :
    (∅,i) ∉ PseudoderivableSet (ranked Above.tape (CInf cuts)) :=
  (Notation.Semantics.wf_iff _ cuts).mp system.wf i


end LogicUnity.CrossRepo.BOPath.Series

#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.wf
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.proof
#print axioms LogicUnity.CrossRepo.BOPath.Series.Chain.pseudo
#print axioms LogicUnity.CrossRepo.BOPath.Series.consistent
