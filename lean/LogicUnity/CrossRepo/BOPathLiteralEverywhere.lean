import LogicUnity.CrossRepo.BOPathLiteralGlobal
import LogicUnity.CrossRepo.BOPathLiteralPreface

/-!
# A primitive recursive comparison on all of ℕ for each infinite raw rank

Cut at b − ω to allow for the initial ω of unused numbers.
No control of the numerical sparsity of accepted addresses is required.
-/

namespace LogicUnity.CrossRepo.BOPath.Literal
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RankLowerBounds (LitLT litLT_isWellOrder rank_lt_literal_type)
open Order (IsSuccLimit)
variable {c d : O} {f g : List ℕ → O}

open Primrec
open Notation (pathOf number path_number number_path)
variable {X : Type} [Primcodable X]

variable {l : Row → Bool}
open JointPinsFullDemandReduction (allRankSup)

def Presents (l : Row → Bool) (b : O) :=
  PrimrecRel (before l) ∧ ∃ w : IsWellOrder ℕ (before l), @Ordinal.type _ _ w=b

theorem present (p : Primrec (fun j=>l (pathOf j))) (h : ω≤b)
    (c : ∃ w : IsWellOrder _ (On l), @Ordinal.type _ _ w=b-ω) : Presents l b := by
  obtain ⟨w,e⟩ := c
  letI := w
  obtain ⟨v,g⟩ := prefaced (l:=l)
  exact ⟨before_pr p,v,g.trans (by rw [e,Ordinal.add_sub_cancel_of_le h])⟩

theorem trim (h : ω≤b) : b-ω≤b :=
  (le_add_self).trans_eq (Ordinal.add_sub_cancel_of_le h)

theorem exact_everywhere (r : HasRankRaw P a) (h : ω≤b) (t : b≤a) :
    ∃ i,tree P (pathOf i)=true ∧ Presents (below (tree P) i) b := by
  obtain ⟨i,g,c⟩ := segment r ((trim h).trans t)
  exact ⟨i,g,present ((below_pr (tree_pr.comp (const P) Primrec.id)).comp
    (const i) Primrec.id) h c⟩

theorem global_everywhere (H : ∀ P,Valid P→Ranked P) (h : ω≤b) (t : b≤allRankSup) :
    ∃ i,inOrder i=true ∧ Presents (below universalLive i) b := by
  obtain ⟨i,g,p,_,c⟩ := global_segment H ((trim h).trans t)
  exact ⟨i,g,present p h c⟩

theorem everywhere_iff :
    PrimrecRel (before universalLive) ∧
      (WellFounded (before universalLive) ↔ ∀ P,Valid P→Ranked P) := by
  refine ⟨before_pr inOrder_pr,fun H=>common_iff.mp (unpreface H),?_⟩
  intro H
  letI : IsWellOrder _ (Branch universalLive) :=
    universal_isWellOrder (fun P v=>H P (valid_iff_syntax.mpr v))
  letI := (numberIso universalLive).toRelEmbedding.isWellOrder
  obtain ⟨w,_⟩ := prefaced (l:=universalLive)
  exact w.wf

end LogicUnity.CrossRepo.BOPath.Literal

#print axioms LogicUnity.CrossRepo.BOPath.Literal.present
#print axioms LogicUnity.CrossRepo.BOPath.Literal.trim
#print axioms LogicUnity.CrossRepo.BOPath.Literal.exact_everywhere
#print axioms LogicUnity.CrossRepo.BOPath.Literal.global_everywhere
#print axioms LogicUnity.CrossRepo.BOPath.Literal.everywhere_iff
