import LogicUnity.CrossRepo.RoadCrossRootIncOmega

/-!
# CROSS-ROOT: the limit tapes, split by deletions

`nodel_limit_split`: a valid ranked limit tape either reaches a deletion case, or has no
deletion in its cone, starts with the stem, and is an ω-pointer tape whose body starts with
the leaf row or a closing row over the stem. The third shape of `limit_split` has no member
of the second kind. `rest_split` restates the residue of `allCode13` accordingly.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RawIsolatedProduct
open scoped Ordinal
private abbrev O := Ordinal.{0}

/-- **The limit tapes, split by deletions.** -/
theorem nodel_limit_split {P : Pat} (v : Valid P) (h : Raw.case P = .limit) (rk : Ranked P) :
    (∃ Q, Reaches P Q ∧ Raw.case Q = .del) ∨
    (NoDel P ∧ stem <+: P ∧
      ((∃ D, P = omegaPointer (nodeRow 0 3 :: D)) ∨ ∃ U S, P = stem ++ closeAt U S)) := by
  by_cases d : ∃ Q, Reaches P Q ∧ Raw.case Q = .del
  · exact .inl d
  right
  have nd : NoDel P := fun Q rq c => d ⟨Q,rq,c⟩
  have len : 3 ≤ P.length := by
    have b := v.base_len
    by_contra l
    have eq : P.length = 2 := by omega
    simp [Raw.case,eq] at h
  have st := noDel_stem v rk len nd
  refine ⟨nd,st,?_⟩
  rcases limit_split v h with ⟨D,rfl⟩|c|⟨ns,_⟩
  · left
    rcases D with _|⟨d0,D⟩
    · exact absurd v omega_empty
    · refine ⟨D,?_⟩
      obtain ⟨t,ht⟩ := st
      have e2 := congrArg (fun l : Pat => l[2]?) ht
      have a : (stem ++ t)[2]? = some (nodeRow 0 3) := rfl
      have b : (omegaPointer (d0 :: D))[2]? = some d0 := rfl
      have e : nodeRow 0 3 = d0 := Option.some.inj (a.symm.trans (e2.trans b))
      rw [e]
  · exact .inr c
  · exact absurd st ns

/-- **The residue of `allCode13`, split.** A target outside Codex's sums and outside the
class of `allCode13` reaches a deletion, or is deletion-free of one of two forms over the
stem. -/
theorem rest_split {P : Pat} {x : O} (tg : Target P x) (h : Raw.case P = .limit) :
    (∃ Q, Reaches P Q ∧ Raw.case Q = .del) ∨
    (NoDel P ∧ ((∃ D, P = omegaPointer (nodeRow 0 3 :: D)) ∨ ∃ U S, P = stem ++ closeAt U S)) := by
  rcases nodel_limit_split tg.1 h ⟨x,tg.2.1⟩ with d|⟨nd,_,c⟩
  · exact .inl d
  · exact .inr ⟨nd,c⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.nodel_limit_split
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rest_split
