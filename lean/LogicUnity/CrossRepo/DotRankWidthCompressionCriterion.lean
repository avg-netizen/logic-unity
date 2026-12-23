import LogicUnity.CrossRepo.DotRankWidthUpperSemanticExact
import LogicUnity.CrossRepo.RankLinkedStable

namespace LogicUnity.CrossRepo.DotRankWidthCompressionCriterion
open Relation Ordinal
open scoped Ordinal
open LogicUnity.TrackA.Raw RawCallOrder RawBLPWellFormed RawMacroLeaves
open RawRankCutCertificates RawLiteralReach
open BOPath BOPath.Projection BOPath.Above BOPath.Above.Product
open DotRankWidthUpperSemanticReset DotRankWidthUpperSemanticExact
open RankLinked
noncomputable section
private abbrev O := Ordinal.{0}

/-- A simulation need only match semantic resets, not the intervening
strict drops in the pure shadow. Every matched reset must consume a
nonempty actual call path. The relation need not be functional. -/
def ResetSim (S : Pat → Pat → Prop) : Prop :=
  ∀ P C, S P C → ∀ Q, Reset Q P →
    ∃ D, TransGen (StepR rawStep) D C ∧ S Q D

theorem sim_height {S : Pat → Pat → Prop} (H : ResetSim S)
    {P C : Pat} (T : S P C) (A : Acc Reset P)
    (B : Acc (StepR rawStep) C) : height P ≤ calls C := by
  induction A generalizing C with
  | intro P f ih =>
    rw [height_eq (.intro _ f),(Acc.intro P f).rank_eq]
    apply Ordinal.iSup_le
    intro Q
    obtain ⟨D,M,J⟩ := H P C T Q Q.property
    have A' := B.transGen.inv M
    have A'' : Acc (StepR rawStep) D :=
      Subrelation.accessible (fun e => TransGen.single e) A'
    have L := ih Q Q.property J A''
    apply Order.succ_le_of_lt
    exact ((height_eq ((Acc.intro P f).inv Q.property)).symm.trans_le L).trans_lt
      (calls_drop B M)

theorem rank_le_controller {S : Pat → Pat → Prop} (H : ResetSim S)
    {P C : Pat} {a b : O} (V : Valid P) (R : HasRankRaw P a)
    (E : ω^a = a) (G : ε₀<a) (K : Root C)
    (R' : HasRankRaw C b) (L : case C = .limit) (T : S P C) : a ≤ b :=
  (fixed_point_height_lower V R E G).trans
    ((sim_height H T ((ranked_iff_reset V).mp ⟨a,R⟩) (raw_calls_accessible R')).trans_eq
      (calls_exact K R' L))

/-- Sufficient concrete compression test for W. No requirement to simulate
uncountably many ordinals or every valid tape. -/
def Compression (n : ℕ) : Prop :=
  ∀ U a, Tape U a → ω^a = a → ε₀<a →
    ∃ (V : Pat) (b : O) (S : Pat → Pat → Prop), Tape V b ∧ Width n V ∧
      Root (stem++V) ∧ case (stem++V)=.limit ∧ ResetSim S ∧ S (stem++U) (stem++V)

theorem compression_linked (h : 6 ≤ n) (K : Compression n) (m : ℕ) :
    linkedSup m ≤ linkedSup n := by
  unfold linkedSup
  apply csSup_le'
  rintro a ⟨U,T,w⟩
  have h6 : 6 ≤ m+6 := by omega
  have M : a ∈ ranks (m+6) := ⟨U,T,width_mono (by omega) w⟩
  obtain ⟨c,Hc,Lc,Ec⟩ := next_eps h6 M
  obtain ⟨e,He,Le,Ee⟩ := next_eps h6 (core_mem h6)
  let d := max c e
  have Hd : d ∈ ranks (m+6) := by
    rcases le_total c e with H|H
    · simpa [d,max_eq_right H] using He
    · simpa [d,max_eq_left H] using Hc
  have Ed : ω^d=d := by
    rcases le_total c e with H|H
    · simpa [d,max_eq_right H] using Ee
    · simpa [d,max_eq_left H] using Ec
  have Gd : ε₀<d := (BOPath.Series.core_large.trans Le).trans_le (le_max_right _ _)
  obtain ⟨D,TD,_⟩ := Hd
  obtain ⟨V,b,S,TV,W,RV,LV,HS,ST⟩ := K D d TD Ed Gd
  exact (Lc.le.trans (le_max_left _ _)).trans
    ((rank_le_controller HS TD.valid TD.rank Ed Gd RV TV.rank LV ST).trans
      (le_linkedSup ⟨V,TV,W⟩))

theorem compression_W (h : 6 ≤ n) (K : Compression n) (R : ClaudeRank2Sum.LinkedRanked) :
    stableSup = linkedSup n := by
  refine le_antisymm ?_ (csSup_le' (upper n))
  rw [stable_eq R]
  exact Ordinal.iSup_le (compression_linked h K)

#print axioms sim_height
#print axioms rank_le_controller
#print axioms compression_linked
#print axioms compression_W

end
end LogicUnity.CrossRepo.DotRankWidthCompressionCriterion
