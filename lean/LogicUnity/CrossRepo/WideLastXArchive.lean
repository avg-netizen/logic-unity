import LogicUnity.CrossRepo.WideRereadCollar
import LogicUnity.CrossRepo.WideBareX

/-! The final stage of every positive X drain leaves
an actual one-X archived frame immediately before its
cold owner. -/
namespace LogicUnity.CrossRepo.WideLastXArchive

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideXDrain WideBareX WideBareRibbon WideBareBandBuild
open LogicUnity.CrossRepo.WidePackedWord WidePackedX WideRereadCollar WideBareExit
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

structure EndX (U : Pat) (u v p k d : ℕ) where
  s : ℕ
  t : ℕ
  olderReader : t+1<u
  frame : XFrame s t 1
  earlierOwner : frame.owner<p
  packing : Packed frame.older frame.window u v frame.owner k d
  band : Band frame.older u v frame.owner
  split : U=frame.older++frame.band

def EndX.collar {P : Pat} {H : HeadExit P} {k d : ℕ}
    (A : EndX H.earlier H.u H.v H.parent k d) : Collar H k d 0 :=
  ⟨A.s,A.t,A.olderReader,A.frame,A.packing,A.band,A.split⟩

def setCount {s t n : ℕ} (F : XFrame s t n) (r : ℕ) : XFrame s t r where
  older := F.older
  window := F.window
  owner := F.owner
  start := F.start
  head_lo := F.head_lo
  head_order := F.head_order
  owner_lo := F.owner_lo
  owner_at := F.owner_at
  start_at := F.start_at
  nonempty := F.nonempty
  bounded := F.bounded
  stableOlder := F.stableOlder
  localWindow := F.localWindow
  headDepth := F.headDepth
  history := F.history
  base_in_older := F.base_in_older

theorem finalX {s t u v k d : ℕ} (F : XFrame s t 1) (K : Packed F.older F.window u v F.owner k d)
    (B : Band F.older u v F.owner) (old : t+1<u) (m : ℕ) :
    ∃ E : EndX (F.next m).older u v (F.next m).owner k d,E.packing.word=K.word := by
  let q := 2^(m+1)-2
  have count : XFrame.cutCount m=q+1 := by
    have h : 1<2^(m+1) := by rw [pow_succ]; have := Nat.two_pow_pos m; omega
    unfold XFrame.cutCount
    dsimp [q]
    omega
  let G := freeze F q
  let A := setCount G 1
  have bound : A.owner<(F.next m).owner := by
    change F.owner+F.layout.width*q<F.owner+F.layout.width*XFrame.cutCount m
    rw [count,Nat.mul_succ]
    have h := F.layout.pos
    omega
  let J := K.shift (Q:=G.older) (List.prefix_append ..) (F.layout.width*q)
  let C := append_layout F B K (Or.inl old) q
  have rows : (F.next m).older=A.older++A.band := by
    change F.older++F.layout.blocks F.owner (XFrame.cutCount m)=A.older++A.band
    rw [count,freeze_band]
    simp [A,G,setCount,XFrame.prefixRows,XFrame.band,List.append_assoc]
  exact ⟨⟨s,t,old,A,bound,J,C,rows⟩,rfl⟩

theorem drain_lastX {s t u v k d : ℕ} :
    ∀ (n : ℕ) (F : XFrame s t (n+1)) (K : Packed F.older F.window u v F.owner k d)
      (B : Band F.older u v F.owner) (old : t+1<u) (x : Choices (n+1)),
      ∃ E : EndX (xDrain (n+1) F x).older u v (xDrain (n+1) F x).owner k d,E.packing.word=K.word
  | 0,F,K,B,old,x => finalX F K B old x.1
  | n+1,F,K,B,old,x =>
    drain_lastX n (F.next x.1) (K.shift (List.prefix_append ..) (F.shiftBy x.1))
      (append_layout F B K (Or.inl old) (XFrame.cutCount x.1)) old x.2

theorem drain_lastX_pos {s t u v k d n : ℕ} (pos : 0<n)
    (F : XFrame s t n) (K : Packed F.older F.window u v F.owner k d)
    (B : Band F.older u v F.owner) (old : t+1<u) (x : Choices n) :
    ∃ E : EndX (xDrain n F x).older u v (xDrain n F x).owner k d,
      E.packing.word=(packDrain n F K x).word := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨E,eq⟩ := drain_lastX n F K B old x
    exact ⟨E,eq.trans (packDrain_word (n+1) F K x).symm⟩

end LogicUnity.CrossRepo.WideLastXArchive

#print axioms LogicUnity.CrossRepo.WideLastXArchive.drain_lastX
