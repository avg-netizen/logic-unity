import LogicUnity.CrossRepo.WidePackedX
import LogicUnity.CrossRepo.WideWindowX

/-! An empty packet word contributes zero ordinal gain
even when arbitrarily many archived X bands precede it. -/
namespace LogicUnity.CrossRepo.WideBareX

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideXDrain WideWindowX WidePackedWord WideHeadHistory
open LogicUnity.CrossRepo.WideWarmBottom WideWarmExit WideNormalizationTrace WideMixedLimit

def freeze {u v n : ℕ} (F : XFrame u v (n+1)) (q : ℕ) : XFrame u v n where
  older := F.older++F.layout.blocks F.owner q
  window := F.window.map (mapRow (sh F.owner (F.layout.width*q)))
  owner := F.owner+F.layout.width*q
  start := F.start+F.layout.width*q
  head_lo := F.head_lo
  head_order := F.head_order
  owner_lo := F.owner_lo.trans_le (by omega)
  owner_at := by
    have ln := F.layout.blocks_len (a:=F.owner) (by rfl) q
    simp only [List.length_append,ln]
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

theorem freeze_choice {u v n : ℕ} (F : XFrame u v (n+1)) (m : ℕ) :
    freeze F (XFrame.cutCount m)=F.next m := rfl

theorem freeze_band {u v n : ℕ} (F : XFrame u v (n+1)) (q : ℕ) :
    let G := freeze F q
    F.older++F.layout.blocks F.owner (q+1)=
      G.prefixRows++xRows u v G.owner G.start (n+1) := by
  let G := freeze F q
  have last : F.layout.atRow (F.owner+F.layout.width*q)=G.window++xRows u v G.owner G.start (n+1) := by
    change (F.window++xRows u v F.owner F.start (n+1)).map
      (mapRow (sh F.owner (F.owner+F.layout.width*q-F.owner)))=_
    rw [Nat.add_sub_cancel_left,List.map_append,
      xRows_shift u v F.owner F.start (n+1) (F.layout.width*q) F.head_order F.owner_lo F.nonempty]
    rfl
  change F.older++F.layout.blocks F.owner (q+1)=_
  rw [Layout.blocks,last]
  simp only [G,freeze,XFrame.prefixRows,List.append_assoc]

theorem bare_X_rank {u v s t k depth : ℕ} :
    ∀ (n : ℕ) (F : XFrame u v n) (K : Packed F.older F.window s t F.owner k depth),
      K.word=[] → ∀ α : Ordinal.{0},HasRankRaw F.pattern α ↔ HasRankRaw F.older α
  | 0,F,K,empty,α => by
    have one : F.window.length=1 := by rw [K.empty_word empty,List.length_singleton]
    have endPt : F.start=F.owner+1 := by have := F.start_at; omega
    change HasRankRaw ((F.older++F.window++xRows u v F.owner F.start 0)++[nodeRow F.owner (F.start+0)]) α ↔ _
    rw [xRows,List.append_nil,Nat.add_zero,endPt]
    exact K.empty_core_rank empty F.owner_at F.base_in_older
  | n+1,F,K,empty,α => by
    have archive (q : ℕ) (β : Ordinal.{0}) :
        HasRankRaw (F.older++F.layout.blocks F.owner q) β ↔ HasRankRaw F.older β := by
      induction q with
      | zero => simp [Layout.blocks]
      | succ q ih =>
        let G := freeze F q
        let H := K.shift (Q:=(F.older++F.layout.blocks F.owner q)) (List.prefix_append ..)
          (F.layout.width*q)
        have pp : G.older<+:G.prefixRows := List.prefix_append ..
        have run := (G.history.extend pp).mixed_child G.owner G.start n
          (by have := G.owner_lo; omega) (G.base_in_older.trans pp) G.stablePrefix
        have out : Replay (G.headDepth+1)
            (F.older++F.layout.blocks F.owner (q+1)) G.pattern := by
          rw [freeze_band F q]
          exact run
        exact out.rank_iff.trans ((bare_X_rank n G H empty β).trans ih)
    have atChild (m : ℕ) (β : Ordinal.{0}) :
        HasRankRaw (F.next m).pattern β ↔ HasRankRaw F.older β := by
      let q := XFrame.cutCount m
      let G := freeze F q
      let H := K.shift (Q:=(F.older++F.layout.blocks F.owner q)) (List.prefix_append ..)
        (F.layout.width*q)
      rw [←freeze_choice]
      exact (bare_X_rank n G H empty β).trans (archive q β)
    classical
    choose B e replay using F.E_then_M
    rw [limit_rank_iff_replay F.is_limit e replay]
    constructor
    · rintro ⟨f,hf,e⟩
      have all (m : ℕ) := (atChild m _).mp (hf m)
      have supEq : (⨆ m,f m)=f 0 :=
        le_antisymm (Ordinal.iSup_le (fun m=>(hasRankRaw_unique (all m) (all 0)).le)) (Ordinal.le_iSup f 0)
      rw [e,supEq]
      exact all 0
    · intro rank
      exact ⟨fun _=>α,fun m=>(atChild m α).mpr rank,by simp⟩

theorem mixed_bare_rank {P : Pat} {u v a c d : ℕ} (K : BottomWindow P a c)
    (old : History K.older u v d) (older : v+2<a) (baseOld : base<+:K.older)
    {s t k depth : ℕ} (pack : Packed K.older K.window s t a k depth) (empty : pack.word=[])
    (α : Ordinal.{0}) :
    HasRankRaw (mixedLimit P u v a c) α ↔ HasRankRaw K.older α := by
  classical
  have ep : K.older<+:P := ⟨K.window,K.shape.symm⟩
  have lim : case (mixedLimit P u v a c)=.limit := by
    obtain ⟨D,e⟩ := (baseOld.trans ep).trans (List.prefix_append P [firstRow u v a c])
    change case ((P++[firstRow u v a c])++[nodeRow c (c+1)])=.limit
    rw [←e,case_node]
    have := K.nonempty
    simp [show c≠0 by omega]
  choose B e run using frame_open K old older baseOld
  rw [limit_rank_iff_replay lim e run]
  have atChild (m : ℕ) (β : Ordinal.{0}) :
      HasRankRaw (frameOfWindow K old older baseOld (2^(m+1)-1)).pattern β ↔
        HasRankRaw K.older β :=
    bare_X_rank _ (frameOfWindow K old older baseOld _) pack empty β
  constructor
  · rintro ⟨f,hf,e⟩
    have all (m : ℕ) := (atChild m _).mp (hf m)
    have eq : (⨆ m,f m)=f 0 :=
      le_antisymm (Ordinal.iSup_le (fun m=>(hasRankRaw_unique (all m) (all 0)).le)) (Ordinal.le_iSup f 0)
    rw [e,eq]
    exact all 0
  · intro rank
    exact ⟨fun _=>α,fun m=>(atChild m α).mpr rank,by simp⟩

end LogicUnity.CrossRepo.WideBareX

#print axioms LogicUnity.CrossRepo.WideBareX.bare_X_rank
#print axioms LogicUnity.CrossRepo.WideBareX.mixed_bare_rank
