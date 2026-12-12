import LogicUnity.CrossRepo.WideBareExit

/-! Opened singleton words have a certified complete archive
of their only warm packet immediately below the active owner. -/
namespace LogicUnity.CrossRepo.WideLastWarmClone

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WidePackedChildStep WidePackedX WidePackedWord WideXDrain WideBareRibbon
open LogicUnity.CrossRepo.WideBareBandBuild WideBareExit WideMixedLimit

structure WarmTail (U : Pat) (u v p k d : ℕ) where
  prefixRows : Pat
  window : Pat
  owner : ℕ
  boundary : prefixRows.length+1=owner
  baseIn : base<+:prefixRows
  before : owner<p
  stable : Stable prefixRows
  band : Band prefixRows u v owner
  packing : Packed prefixRows window u v owner k d
  single : packing.word=[0]
  split : U=prefixRows++window

structure WarmHeadExit (P : Pat) (k : ℕ) where
  head : HeadExit P
  depth : ℕ
  tail : WarmTail head.earlier head.u head.v head.parent k depth

theorem outer_last_warm {Q : Pat} {k d : ℕ} {V : ColdWord Q k d} {S : Opened V}
    (m : ℕ) (B : Band V.older V.u V.v V.owner) (word : V.packed.word=[0])
    (shape : S.older=V.older++(ColdWord.frame V).layout.blocks V.owner (2^(m+1)-1))
    (owner : S.owner=V.owner+(ColdWord.frame V).layout.width*(2^(m+1)-1)) :
    Nonempty (WarmTail S.older V.u V.v S.owner k d) := by
  let F := ColdWord.frame V
  have lower : 1<2^(m+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show 2^(m+1)-1≠0 by omega)
  let D := V.older++F.layout.blocks V.owner n
  let q := V.owner+F.layout.width*n
  have ln := F.layout.blocks_len (a:=V.owner) le_rfl n
  have atD : D.length+1=q := by
    have h := V.owner_at
    simp only [D,List.length_append,ln,q]
    omega
  let K := V.packed.shift (Q:=D) (List.prefix_append ..) (F.layout.width*n)
  have width : q<S.owner := by
    rw [owner,hn,Nat.mul_succ]
    have h : 0<F.layout.width := F.layout.pos
    change q<V.owner+(F.layout.width*n+F.layout.width)
    dsimp [q]
    omega
  have band : Band D V.u V.v q := append_layout F B V.packed (Or.inr ⟨rfl,rfl⟩) n
  refine ⟨⟨D,_,q,atD,V.base_in_older.trans (List.prefix_append ..),width,F.stableBlocks n,band,K,word,?_⟩⟩
  rw [shape,hn,Layout.blocks,←List.append_assoc]
  congr 1
  change ((V.window++xRows V.u V.v V.owner V.start 0).map
    (mapRow (sh V.owner (q-V.owner))))=_
  rw [xRows,List.append_nil,show q-V.owner=F.layout.width*n by simp [q]]

end LogicUnity.CrossRepo.WideLastWarmClone

#print axioms LogicUnity.CrossRepo.WideLastWarmClone.outer_last_warm
