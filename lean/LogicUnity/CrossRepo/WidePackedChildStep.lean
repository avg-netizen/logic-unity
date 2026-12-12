import LogicUnity.CrossRepo.WidePackedX
import LogicUnity.CrossRepo.WideRenewalReplay
import LogicUnity.CrossRepo.WideBareBandBuild

/-! An outer E at the cold owner shifts the entire packed
word. If the last packet has a child, the next actual E
is the packet-local descent, not another outer copy. -/
namespace LogicUnity.CrossRepo.WidePackedChildStep

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WidePackedX WidePackedWord WideCoreDeletion WideHeadHistory
open LogicUnity.CrossRepo.WideXDrain WideRenewalReplay WideCompletionWord
open LogicUnity.CrossRepo.WidePacketWord WideMixedLimit WideLimitPair
open LogicUnity.CrossRepo.WideBareRibbon WideBareBandBuild

def ColdWord.frame {Q : Pat} {k depth : ℕ} (V : ColdWord Q k depth) : XFrame V.u V.v 0 where
  older := V.older
  window := V.window
  owner := V.owner
  start := V.start
  head_lo := V.packed.history.addresses.1
  head_order := V.packed.history.addresses.2
  owner_lo := by have := V.packed.before; omega
  owner_at := V.owner_at
  start_at := V.start_at
  nonempty := by have := V.start_at; have := List.length_pos_of_ne_nil V.packed.nonempty; omega
  bounded := V.bounded
  stableOlder := V.stableOlder
  localWindow := V.localWindow
  headDepth := depth
  history := V.packed.history
  base_in_older := V.base_in_older

theorem ColdWord.frame_shape {Q : Pat} {k depth : ℕ} (V : ColdWord Q k depth) :
    (ColdWord.frame V).pattern=Q := by
  have e : (ColdWord.frame V).pattern=(V.older++V.window)++[nodeRow V.owner V.start] := by
    simp [ColdWord.frame,XFrame.pattern,XFrame.prefixRows,xRows]
  exact e.trans V.shape.symm

structure Opened {Q : Pat} {k depth : ℕ} (V : ColdWord Q k depth) where
  older : Pat
  window : Pat
  owner : ℕ
  older_at : older.length+1=owner
  stable : Stable older
  earlier : V.older<+:older
  packed : Packed older window V.u V.v owner k depth

def Opened.pattern {Q : Pat} {k depth : ℕ} {V : ColdWord Q k depth} (S : Opened V) : Pat :=
  S.older++S.window

theorem ColdWord.outer_E_withBand {Q : Pat} {k depth : ℕ} (V : ColdWord Q k depth) (m : ℕ) :
    ∃ S : Opened V,S.packed.word=V.packed.word ∧ E Q (m+1)=some S.pattern ∧
      (Nonempty (Band V.older V.u V.v V.owner)→Nonempty (Band S.older V.u V.v S.owner)) ∧
      S.older=V.older++(ColdWord.frame V).layout.blocks V.owner (2^(m+1)-1) ∧
      S.owner=V.owner+(ColdWord.frame V).layout.width*(2^(m+1)-1) := by
  let F := ColdWord.frame V
  let n := 2^(m+1)-1
  let d := F.layout.width*n
  let P := V.older++F.layout.blocks F.owner n
  have len : (F.layout.blocks F.owner n).length=d := F.layout.blocks_len le_rfl _
  have atP : P.length+1=V.owner+d := by
    have := V.owner_at
    simp only [P,List.length_append,len]
    omega
  have st : Stable P := F.stableBlocks n
  have ep : V.older<+:P := List.prefix_append ..
  let W := V.window.map (mapRow (sh V.owner d))
  let S : Opened V := ⟨P,W,V.owner+d,atP,st,ep,V.packed.shift ep d⟩
  have count : n+1=2^(m+1) := by dsimp [n]; have := Nat.two_pow_pos (m+1); omega
  have e := XFrame.copy_all F (m+1)
  rw [←count,Layout.blocks,←List.append_assoc] at e
  have map : F.layout.atRow (F.owner+F.layout.width*n)=W := by
    change ((F.window++xRows V.u V.v F.owner F.start 0).map
      (mapRow (sh F.owner (F.owner+F.layout.width*n-F.owner))))=_
    rw [xRows,List.append_nil,Nat.add_sub_cancel_left]
    rfl
  change E F.pattern (m+1)=some (P++F.layout.atRow (F.owner+F.layout.width*n)) at e
  rw [map,ColdWord.frame_shape V] at e
  refine ⟨S,rfl,e,?_,rfl,rfl⟩
  rintro ⟨band⟩
  exact ⟨append_layout F band V.packed (Or.inr ⟨rfl,rfl⟩) n⟩

theorem ColdWord.outer_E {Q : Pat} {k depth : ℕ} (V : ColdWord Q k depth) (m : ℕ) :
    ∃ S : Opened V,S.packed.word=V.packed.word ∧ E Q (m+1)=some S.pattern := by
  obtain ⟨S,word,e,_,_,_⟩ := ColdWord.outer_E_withBand V m
  exact ⟨S,word,e⟩

def Opened.packetPrefix {Q : Pat} {k depth : ℕ} {V : ColdWord Q k depth}
    (S : Opened V) (w : List ℕ) : Pat :=
  (S.older++[core S.packed.head.p S.packed.head.q V.u V.v S.owner])++
    rows V.u V.v S.owner k (S.owner+1) w

theorem Opened.prefix_at {Q : Pat} {k depth : ℕ} {V : ColdWord Q k depth}
    (S : Opened V) (w : List ℕ) :
    (S.packetPrefix w).length+1=S.owner+1+span k w := by
  have := S.older_at
  simp only [Opened.packetPrefix,List.length_append,List.length_singleton,rows_length]
  omega

theorem Opened.packet_end {Q : Pat} {k depth : ℕ} {V : ColdWord Q k depth}
    (S : Opened V) (w : List ℕ) (d : ℕ) (eq : S.packed.word=w++[d]) :
    S.pattern=S.packetPrefix w++packet V.u V.v S.owner k (S.owner+1+span k w) d := by
  rw [Opened.pattern,S.packed.shape,eq,rows_append]
  simp [Opened.packetPrefix,rows,List.append_assoc]

theorem Opened.child_E {Q : Pat} {k depth : ℕ} {V : ColdWord Q k depth}
    (S : Opened V) (w : List ℕ) (d m : ℕ) (eq : S.packed.word=w++[d+1]) :
    case S.pattern=.limit ∧
    E S.pattern (m+1)=some ((S.older++[core S.packed.head.p S.packed.head.q V.u V.v S.owner])++
      rows V.u V.v S.owner k (S.owner+1) (w++List.replicate (2^(m+1)) d)) ∧
    archiveWeight (w++List.replicate (2^(m+1)) d)<archiveWeight S.packed.word := by
  let B := S.packetPrefix w
  let a := S.owner+1+span k w
  have baseB : base<+:B := V.base_in_older.trans (S.earlier.trans
    ((List.prefix_append ..).trans (List.prefix_append ..)))
  have step := E_packet B V.u V.v S.owner k a d (m+1) (S.prefix_at w)
    S.packed.history.addresses.2 S.packed.before (by dsimp [a]; omega)
  have out : (B++rows V.u V.v S.owner k a (List.replicate (2^(m+1)) d))=
      (S.older++[core S.packed.head.p S.packed.head.q V.u V.v S.owner])++
      rows V.u V.v S.owner k (S.owner+1) (w++List.replicate (2^(m+1)) d) := by
    rw [rows_append]
    simp [B,a,Opened.packetPrefix,List.append_assoc]
  refine ⟨?_,?_,?_⟩
  · obtain ⟨D,er⟩ := baseB
    have endShape : S.pattern=base++(D++WideRenewedWarm.warmAt V.u V.v S.owner a k++
        children a (a+3*k+6) d)++[nodeRow a (a+3*k+6+d)] := by
      rw [S.packet_end w (d+1) eq]
      change B++packet V.u V.v S.owner k a (d+1)=_
      simp [packet,children,←er,List.append_assoc]
    rw [endShape,case_node]
    simp [show a≠0 by dsimp [a]; omega]

  · rw [S.packet_end w (d+1) eq,←out]
    exact step
  · rw [eq]
    exact packet_word_descends w d (2^(m+1))

end LogicUnity.CrossRepo.WidePackedChildStep

#print axioms LogicUnity.CrossRepo.WidePackedChildStep.ColdWord.outer_E
#print axioms LogicUnity.CrossRepo.WidePackedChildStep.Opened.child_E
