import LogicUnity.CrossRepo.RoadCrossRootUniqBack
import LogicUnity.CrossRepo.RoadCrossRootUniqImage
import LogicUnity.CrossRepo.RoadCrossRootOpsRunName
/-! Seventh audit: `joint_gap` with a tape of the recursive class of the same rank; and why "the Hardy function of the rank" needs a cone. -/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawFrozenSuffixCopy RawIsolatedProduct
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-- No tape of the recursive class has rank 1: all its ranks are epsilon numbers. -/
theorem class_not_one {Q : Pat} (h : TreeIn Q) : ¬ HasRankRaw Q 1 := fun r => by
  obtain ⟨D,_,_,e⟩ := class_ranks.mp ⟨Q,h,r⟩
  have k := D.rank_eps
  rw [e,opow_one] at k
  exact one_lt_omega0.ne' k
/-- The statement of `joint_gap` as it stands holds already because of the tape `stem` of rank 1, for which the last clause is empty. -/
theorem gap_empty (n : ℕ) : ∃ (P : Pat) (x : O), OrdZ P ∧ Stable P ∧ HasRankRaw P x ∧
    ∀ Q, TreeIn Q → HasRankRaw Q x → P.length+n ≤ Q.length := by
  refine ⟨stem,1,?_,?_,small_ranks.1,fun Q h r => absurd r (class_not_one h)⟩
  · have h : ((askF 8 stem).bind id).isSome = true := by decide +kernel
    cases e : askF 8 stem with
    | none => rw [e] at h; exact absurd h (by simp)
    | some u => cases u with
      | none => rw [e] at h; exact absurd h (by simp)
      | some t => exact ordL_iff.mp (askF_in 8 e)
  · exact leaf_body.stable
/-- Every `ε_n` is the rank of a tape of the recursive class. -/
theorem class_eps (n : ℕ) : ∃ Q, TreeIn Q ∧ HasRankRaw Q (ε_ (n:O)) := by
  have rp : (NONote.ofNat n).repr = ((n : ℕ):O) := nat_repr _
  exact class_ranks.mpr ⟨.low (NONote.ofNat n),trivial,.inl (by rw [rp]; exact nat_low _),by change ε_ (NONote.ofNat n).repr = _; rw [rp]⟩
/-- **The statement meant**: at some rank both classes have tapes, and one of `OrdZ` is at least `n` rows shorter than all of the recursive class. -/
theorem joint_gap_both (n : ℕ) : ∃ (P Q : Pat) (x : O), OrdZ P ∧ Stable P ∧ HasRankRaw P x ∧ TreeIn Q ∧ HasRankRaw Q x ∧
    ∀ Q, TreeIn Q → HasRankRaw Q x → P.length+n ≤ Q.length := by
  obtain ⟨⟨P,o,s,r,e,_⟩,f⟩ := eps_joint (n:=2*(n+1)) (m:=n+1) (Nat.succ_pos n) (by omega)
  obtain ⟨Q,q,rq⟩ := class_eps (2*(n+1))
  exact ⟨P,Q,_,o,s,r,q,rq,fun Q' h h' => by have := f Q' h h'; omega⟩
/-- **Two tapes of `OrdK` of rank ω whose runs with only rule 3 counted end at different numbers**, for every start. So "the Hardy function of the rank" has a
meaning only along the sequences of a cone. -/
theorem run_two_seqs : HasRankRaw tapW ω ∧ HasRankRaw shiftT ω ∧ OrdK tapW ∧ OrdK shiftT ∧
    (∀ r k, runK 0 0 tapW r k = k+2^(k+1)) ∧ ∀ r k, runK 0 0 shiftT r k = k+2^(k+1)+1 := by
  have b := leaf_body
  have eC : stem ++ chainN 1 = omegaPointer Above.leaf := by decide
  have eD : base++(Above.leaf++[nodeRow 3 4]) = omegaPointer Above.leaf := by decide
  have h := chain_root 1
  rw [eC] at h
  have vD : Valid (base++(Above.leaf++[nodeRow 3 4])) := eD ▸ h.valid
  have rD : Ranked (base++(Above.leaf++[nodeRow 3 4])) := eD ▸ h.ranked
  refine ⟨small_ranks.2.2.1,two_seqs.2.1.2.2.1,two_seqs.1.1,two_seqs.2.1.1,fun r k => by rw [run_tapW]; omega,fun r k => ?_⟩
  have s := run_sum (t:=0) (d:=0) (U:=stem) (D:=Above.leaf++[nodeRow 3 4]) b.valid b.stable ⟨_,small_ranks.1⟩ vD (chain_iso 1) rD r k
  have q : runK 0 0 (base++(Above.leaf++[nodeRow 3 4])) rD k = k+2^(k+1) := by
    have g : ∀ P, P = tapW → ∀ r : Ranked P, runK 0 0 P r k = k+2^(k+1) := by
      rintro _ rfl r; rw [run_tapW]; omega
    exact g _ eD rD
  refine s.trans ?_
  rw [q,run_stem]
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen in
#print axioms gap_empty
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.joint_gap_both
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.run_two_seqs
