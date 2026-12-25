import LogicUnity.CrossRepo.DotRankWidthFiveReplaySeamLift
import LogicUnity.CrossRepo.DotRankWidthFiveReplayAliasChain

namespace LogicUnity.CrossRepo.DotRankWidthFiveReplay
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawPairEncoding
open DotRankWidthFiveSeam DotRankWidthFiveSeam.Typed

/-- There is no rank hypothesis on a terminal alias. The finite
alias chain certifies the replacement in every stable extension. -/
theorem ladder_local_equiv {H:Pat} {u:Header} {p:ℕ} (q:Ladder H u)
    (up:u.d<p):Typed.LocalEquiv p u.h u.b u.c u.d H:=by
  intro A r s e v st
  have pre:H<+:H++A:=List.prefix_append ..
  cases e with
  | root => exact ⟨v,fun _=>Iff.rfl⟩
  | node hi lo => exact ⟨v,fun _=>Iff.rfl⟩
  | pair hi xy yn => exact ⟨v,fun _=>Iff.rfl⟩
  | @nodeAlias z hi lo =>
    have vv:=ladder_node_valid q pre (up.trans_le hi) lo rfl v st
    exact ⟨vv,fun _=>ladder_node_rank q pre (up.trans_le hi) lo rfl v st⟩
  | @pairAlias x y hi xy yn =>
    have vv:=ladder_face_valid q pre (up.trans_le hi) xy yn rfl v st
    exact ⟨vv,fun _=>ladder_face_rank q pre (up.trans_le hi) xy yn rfl v st⟩

/-- An arbitrary finite suffix of roots, native pointers/relays, and
header node/face aliases has the rank of its normalized suffix whenever
that normalized rank exists. This is a full rank derivation lifting,
not a theorem about a single last row or a bounded run. -/
theorem ladder_rank_from_normalized {H P Q:Pat} {u:Header} {p:ℕ} {α:Ordinal.{0}}
    (q:Ladder H u) (baseH:base<+:H) (sH:Stable H) (pin:p=H.length+1)
    (p3:3≤p) (uh:u.h<p) (up:u.d<p)
    (aligned:Generic.Aligned (PairRel p u.h u.b u.c u.d) H P Q)
    (valid:Valid P) (rank:HasRankRaw Q α) : HasRankRaw P α:=by
  have ub:u.b<p:=by simp [Header.d] at up;omega
  have uc:u.c<p:=by simp [Header.c,Header.d] at *;omega
  exact sync_rank (fun _ _ a v=>typed_sync baseH sH pin p3 uh ub uc up (ladder_local_equiv q up) a v)
    rank aligned valid

#print axioms ladder_local_equiv
#print axioms ladder_rank_from_normalized
end LogicUnity.CrossRepo.DotRankWidthFiveReplay
