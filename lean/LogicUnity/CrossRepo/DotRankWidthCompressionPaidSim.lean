import LogicUnity.CrossRepo.RawPaidHeight
import LogicUnity.CrossRepo.RankLinkedStable

namespace LogicUnity.CrossRepo.DotRankWidthCompressionPaidSim
open Ordinal Relation
open scoped Ordinal
open LogicUnity.TrackA.Raw RawMacroLeaves RawNumericLeaves RawCallOrder RawPaidHeight
open RawRankCutCertificates RawLiteralReach RankLinked BOPath.Above.Product
noncomputable section
private abbrev O := Ordinal.{0}

/-- A paid edge is exactly a rank-bearing step in the compressed tree.
All preceding raw calls that do not reach a successor may be bundled
with that paid step. No epsilon or deletion-free hypothesis. -/
theorem paid_strict {P Q : Pat} {a b : O} (R : HasRankRaw P a)
    (T : HasRankRaw Q b) (H : PaidEnd Q P) : b<a := by
  have L := Ordinal.le_iSup (fun q : {q // PaidEnd q P}=>value q.1+1) ⟨Q,H⟩
  change value Q+1≤weighted P at L
  rw [←rank_weighted R,value_eq T] at L
  exact Order.add_one_le_iff.mp L

/-- Source paid paths need only be matched by a target paid path and
arbitrary finite cleanup. Neither administrative M calls nor prior E
expansions need individual matches. -/
def PaidSim (S : Pat→Pat→Prop) : Prop :=
  ∀ P C,S P C → ∀ Q,PaidEnd Q P →
    ∃ K D,PaidEnd K C ∧ Reaches K D ∧ S Q D

theorem exact_rank_domination {S : Pat→Pat→Prop} (H : PaidSim S)
    {P C : Pat} {a b : O} (R : HasRankRaw P a) (T : HasRankRaw C b)
    (L : S P C) : a≤b := by
  have A := (raw_rank_compresses R).1
  induction A generalizing C a b with
  | intro P _ ih =>
    rw [rank_weighted R]
    apply Ordinal.iSup_le
    intro Q
    obtain ⟨K,D,E,F,G⟩ := H P C L Q Q.property
    obtain ⟨u,U⟩ := paid_ranked_endpoint E ⟨b,T⟩
    obtain ⟨v,Vu,V⟩ := rank_below_reaches U F
    obtain ⟨w,W⟩ := paid_ranked_endpoint Q.property ⟨a,R⟩
    have Wv := ih Q Q.property W V G
    have Hv : v<b := Vu.trans_lt (paid_strict T U E)
    have Wb := Wv.trans_lt Hv
    rw [value_eq W]
    exact Order.add_one_le_of_lt Wb

/-- Cofinality under a paid-path relation. In contrast to the
semantic-reset criterion, the target may contain deletions and need
not be a limit root, and the relation works at every ordinal. -/
def PaidCompression (n : ℕ) : Prop :=
    ∀ U a,Tape U a → ∃ (V : Pat) (b : O) (S : Pat→Pat→Prop),
      Tape V b ∧ Width n V ∧ PaidSim S ∧ S (stem++U) (stem++V)

theorem paid_compression_W {n : ℕ} (H : PaidCompression n)
    (R : ClaudeRank2Sum.LinkedRanked) : BOPath.Projection.stableSup=linkedSup n := by
  refine le_antisymm ?_ (csSup_le' (upper n))
  rw [stable_eq R]
  apply Ordinal.iSup_le
  intro m
  unfold linkedSup
  apply csSup_le'
  rintro a ⟨U,T,_⟩
  obtain ⟨V,b,S,Sv,W,HS,L⟩ := H U a T
  exact (exact_rank_domination HS T.rank Sv.rank L).trans (le_linkedSup ⟨V,Sv,W⟩)

#print axioms paid_strict
#print axioms exact_rank_domination
#print axioms paid_compression_W
end
end LogicUnity.CrossRepo.DotRankWidthCompressionPaidSim
