import LogicUnity.CrossRepo.WideLastXArchive
import LogicUnity.CrossRepo.WidePackedChildStep

/-! Every archived layout cell, not only the final
one-X cell, carries its literal frame and its earlier
prefix. Copying a block changes addresses, not its
word or collar count. -/
namespace LogicUnity.CrossRepo.WideArchiveFrame

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideBareRibbon WideBareBandBuild WideXDrain WideHeadHistory
open LogicUnity.CrossRepo.WidePackedWord WidePackedX WidePackedChildStep WideMixedLimit
open LogicUnity.CrossRepo.WideCompletionWord

def XFrame.atCopy {s t n : ℕ} (F : XFrame s t n) (q : ℕ) : XFrame s t n where
  older := F.older++F.layout.blocks F.owner q
  window := F.window.map (mapRow (sh F.owner (F.layout.width*q)))
  owner := F.owner+F.layout.width*q
  start := F.start+F.layout.width*q
  head_lo := F.head_lo
  head_order := F.head_order
  owner_lo := F.owner_lo.trans_le (by omega)
  owner_at := by
    have length := F.layout.blocks_len (a:=F.owner) le_rfl q
    simp only [List.length_append,length]
    have := F.owner_at
    omega
  start_at := by simp [F.start_at,add_right_comm]
  nonempty := Nat.add_lt_add_right F.nonempty _
  bounded := by
    intro r hr x hx
    obtain ⟨old,ho,rfl⟩ := List.mem_map.mp hr
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have h := F.bounded old ho z hz
    unfold sh
    split_ifs <;> omega
  stableOlder := F.stableBlocks _
  localWindow := by
    intro r hr hs
    obtain ⟨old,mem,rfl⟩ := List.mem_map.mp hr
    have ln := F.layout.blocks_len (a:=F.owner) le_rfl q
    have h := local_shift (D:=F.layout.blocks F.owner q)
      F.owner_at (F.localWindow old mem (by simpa [mapRow,suitable] using hs))
    rwa [ln] at h
  headDepth := F.headDepth
  history := F.history.extend (List.prefix_append ..)
  base_in_older := F.base_in_older.trans (List.prefix_append ..)

theorem XFrame.at_copy_snoc {s t n : ℕ} (F : XFrame s t n) (q : ℕ) :
    F.older++F.layout.blocks F.owner (q+1)=(XFrame.atCopy F q).older++(XFrame.atCopy F q).band := by
  let G := XFrame.atCopy F q
  have last : F.layout.atRow (F.owner+F.layout.width*q)=G.band := by
    change (F.window++xRows s t F.owner F.start n).map
      (mapRow (sh F.owner (F.owner+F.layout.width*q-F.owner)))=_
    rw [Nat.add_sub_cancel_left,List.map_append,
      xRows_shift s t F.owner F.start n (F.layout.width*q) F.head_order F.owner_lo F.nonempty]
    rfl
  rw [Layout.blocks,last]
  simp only [G,XFrame.atCopy,List.append_assoc]

structure Cell (P : Pat) (u v p k d : ℕ) where
  s : ℕ
  t : ℕ
  n : ℕ
  reader : n=0 ∨ t+1<u
  frame : XFrame s t n
  earlierOwner : frame.owner<p
  priorBand : Band frame.older u v frame.owner
  packed : Packed frame.older frame.window u v frame.owner k d
  split : P=frame.older++frame.band

def atCopyCell {s t u v n k d : ℕ} (F : XFrame s t n)
    (K : Packed F.older F.window u v F.owner k d) (B : Band F.older u v F.owner)
    (reader : t+1<u ∨ (s=u ∧ t=v)) (old : n=0 ∨ t+1<u) (q : ℕ) :
    Cell (F.older++F.layout.blocks F.owner (q+1)) u v (F.owner+F.layout.width*(q+1)) k d :=
  ⟨s,t,n,old,XFrame.atCopy F q,by
    change F.owner+F.layout.width*q<F.owner+F.layout.width*(q+1)
    rw [Nat.mul_succ]
    have := F.layout.pos
    omega,
    append_layout F B K reader q,K.shift (List.prefix_append ..) (F.layout.width*q),
    XFrame.at_copy_snoc F q⟩

theorem atCopyCell_word {s t u v n k d : ℕ} (F : XFrame s t n)
    (K : Packed F.older F.window u v F.owner k d) (B : Band F.older u v F.owner)
    (reader : t+1<u ∨ (s=u ∧ t=v)) (old : n=0 ∨ t+1<u) (q : ℕ) :
    (atCopyCell F K B reader old q).packed.word=K.word := rfl

end LogicUnity.CrossRepo.WideArchiveFrame

#print axioms LogicUnity.CrossRepo.WideArchiveFrame.XFrame.at_copy_snoc
#print axioms LogicUnity.CrossRepo.WideArchiveFrame.atCopyCell
