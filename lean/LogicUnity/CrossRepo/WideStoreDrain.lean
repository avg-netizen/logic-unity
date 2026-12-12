import LogicUnity.CrossRepo.WideStoreCoherence
import LogicUnity.CrossRepo.WidePackedX

/-! The exact X drain extends the full source-backed
store at each choice, preserving its linked base. -/
namespace LogicUnity.CrossRepo.WideStoreDrain

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideArchiveStore WideArchiveFrame WideBareRibbon WideBandOrigin
open LogicUnity.CrossRepo.WideXDrain WidePackedWord WidePackedX
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

theorem Store.origin {k P u v p d} : (D : Store k P u v p d) → D.linked → Nonempty (Origin D.band)
  | .native _ _,bad => False.elim bad
  | .seed _ O _ _,_ => ⟨O⟩
  | .cell B C prior,ok => by
    obtain ⟨O⟩ := WideStoreDrain.Store.origin prior ok
    exact ⟨O.extend B ⟨C.frame.band,C.split.symm⟩⟩

def drainStore {s t u v k d : ℕ} :
    ∀ (n : ℕ) (F : XFrame s t n) (K : Packed F.older F.window u v F.owner k d)
      (D : Store k F.older u v F.owner d) (older : t+1<u) (x : Choices n),
      Store k (xDrain n F x).older u v (xDrain n F x).owner d
  | 0,_,_,D,_,_ => D
  | n+1,F,K,D,old,x => drainStore n (F.next x.1) (K.shift (List.prefix_append ..) (F.shiftBy x.1))
      (archiveBlocks F K D (Or.inl old) (Or.inr old) (XFrame.cutCount x.1)) old x.2

theorem drain_linked {s t u v k d : ℕ} :
    ∀ (n : ℕ) (F : XFrame s t n) (K : Packed F.older F.window u v F.owner k d)
      (D : Store k F.older u v F.owner d) (old : t+1<u) (x : Choices n),
      D.linked → (drainStore n F K D old x).linked
  | 0,_,_,_,_,_,ok => ok
  | n+1,F,K,D,old,x,ok =>
    drain_linked n (F.next x.1) (K.shift (List.prefix_append ..) (F.shiftBy x.1))
      (archiveBlocks F K D (Or.inl old) (Or.inr old) (XFrame.cutCount x.1)) old x.2
      (archive_linked F K D (Or.inl old) (Or.inr old) ok (XFrame.cutCount x.1))

theorem drain_good {s t u v k d : ℕ} :
    ∀ (n : ℕ) (F : XFrame s t n) (K : Packed F.older F.window u v F.owner k d)
      (D : Store k F.older u v F.owner d) (old : t+1<u) (x : Choices n),
      D.linked → D.good → K.word≠[] → (drainStore n F K D old x).good
  | 0,_,_,_,_,_,_,ok,_ => ok
  | n+1,F,K,D,old,x,link,ok,word =>
    drain_good n (F.next x.1) (K.shift (List.prefix_append ..) (F.shiftBy x.1))
      (archiveBlocks F K D (Or.inl old) (Or.inr old) (XFrame.cutCount x.1)) old x.2
      (archive_linked F K D (Or.inl old) (Or.inr old) link (XFrame.cutCount x.1))
      (archive_good F K D (Or.inl old) (Or.inr old) ok link word (XFrame.cutCount x.1)) word

theorem Store.good_depth_cast {k P u v p d d'} (D : Store k P u v p d) (h : d=d') :
    (Eq.mp (congrArg (Store k P u v p) h) D).good ↔ D.good := by
  cases h
  rfl

theorem Store.depth_cast {k P u v p d d'} (D : Store k P u v p d) (h : d=d') :
    (Eq.mp (congrArg (Store k P u v p) h) D).linked ↔ D.linked := by
  cases h
  rfl

end LogicUnity.CrossRepo.WideStoreDrain

#print axioms LogicUnity.CrossRepo.WideStoreDrain.Store.origin
#print axioms LogicUnity.CrossRepo.WideStoreDrain.drain_linked
