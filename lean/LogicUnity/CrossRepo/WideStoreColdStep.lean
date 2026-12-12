import LogicUnity.CrossRepo.WideStoreControl
import LogicUnity.CrossRepo.WidePacketMacro

/-! Cold opening is the literal finite-copy rule, with
a complete typed archive recorded for every copy. -/
namespace LogicUnity.CrossRepo.WideStoreColdStep

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideStoreControl WideArchiveStore WideArchiveBudget
open LogicUnity.CrossRepo.WidePackedChildStep WidePackedWord WidePackedX WideXDrain
open LogicUnity.CrossRepo.WideNormalizationTrace WidePacketMacro

noncomputable def coldFan {Q : Pat} {k d : ℕ} (V : ColdWord Q k d)
    (D : Store k V.older V.u V.v V.owner d) (ok : D.linked) (nonempty : V.packed.word≠[]) :
    Fan (WideStoreControl.State.x (ColdWord.frame V) V.packed D ok nonempty (Or.inl rfl)) := by
  classical
  choose S word exp _ layout owner using (fun m=>ColdWord.outer_E_withBand V m)
  let F := ColdWord.frame V
  let cnt (m : ℕ) := 2^(m+1)-1
  let native (m : ℕ) := archiveBlocks F V.packed D (Or.inr ⟨rfl,rfl⟩) (Or.inl rfl) (cnt m)
  let moved (m : ℕ) : Store k (S m).older V.u V.v (S m).owner d :=
    Eq.mp (congrArg₂ (fun P p=>Store k P V.u V.v p d) (layout m).symm (owner m).symm) (native m)
  have linked (m : ℕ) : (moved m).linked :=
    (Store.linked_cast (native m) (layout m).symm (owner m).symm).mpr
      (archive_linked F V.packed D (Or.inr ⟨rfl,rfl⟩) (Or.inl rfl) ok (cnt m))
  have live (m : ℕ) : (S m).packed.word≠[] := fun e=>nonempty ((word m).symm.trans e)
  let child (m : ℕ) : WideStoreControl.State k := .opened (S m) (moved m) (linked m) (live m)
  refine ⟨ℕ,child,?_,?_,?_,?_⟩
  · intro m
    apply budget_lower
    have tokens : (moved m).tokens=(native m).tokens :=
      Store.tokens_cast (native m) (layout m).symm (owner m).symm
    change tape ((moved m).tokens++[⟨(S m).packed.word,.opened⟩])<
      tape (D.tokens++[⟨V.packed.word,.liveX 0⟩])
    rw [tokens,word]
    change tape ((archiveBlocks F V.packed D _ _ (cnt m)).tokens++_ )<_
    rw [archive_tokens]
    exact cold_E D.tokens V.packed.word (cnt m)
  · intro m h
    exact (Store.good_cast (native m) (layout m).symm (owner m).symm).mpr
      (archive_good F V.packed D (Or.inr ⟨rfl,rfl⟩) (Or.inl rfl) h ok nonempty (cnt m))
  · intro α
    change HasRankRaw F.pattern α ↔ _
    have ex (m : ℕ) : E F.pattern (m+1)=some (S m).pattern := by rw [ColdWord.frame_shape]; exact exp m
    exact limit_rank_iff_replay F.is_limit ex (fun m=>Replay.done (S m).pattern)
  · intro m
    have ex : E F.pattern (m+1)=some (S m).pattern := by rw [ColdWord.frame_shape]; exact exp m
    exact RawLiteralReach.Reaches.openAt F.is_limit ex

end LogicUnity.CrossRepo.WideStoreColdStep

#print axioms LogicUnity.CrossRepo.WideStoreColdStep.coldFan
