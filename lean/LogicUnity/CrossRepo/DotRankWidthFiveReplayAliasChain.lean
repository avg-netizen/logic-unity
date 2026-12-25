import LogicUnity.CrossRepo.DotRankWidthFiveReplayAlias

namespace LogicUnity.CrossRepo.DotRankWidthFiveReplay
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableCopy RawPairEncoding RawPairWords Band Packets RawCompletionPrefix
open RawCallOrder RawMacroLeaves

variable {P H:Pat} {u:Header} {z w n:ℕ} {α:Ordinal.{0}}

theorem base_face_alias (P:Pat) (row2:P[1]?=some ([0,1,2,3],1)) (zz:3<z) (zw:z<w)
    (wn:w<n) (at':P.length+1=n)
    (v:Valid (P++[faceM firstHeader z w n])) (st:Stable P):
    Raw.case (P++[faceM firstHeader z w n])=.M ∧
      M (P++[faceM firstHeader z w n])=some (P++[Stages.pair z w n]) := by
  have len:1<P.length:=(List.getElem?_eq_some_iff.mp row2).1
  have ok:ap ([0,1,2,3]:Row) (faceM firstHeader z w n).1 4=some (Stages.pair z w n).1:=by
    simp [ap,faceM,firstHeader,Header.c,Header.d,Stages.pair,fromEnd,apEntry,optMap,
      show ¬z=0 by omega,show ¬z=1 by omega,show ¬z=2 by omega,show ¬z=3 by omega,
      show ¬w=0 by omega,show ¬w=1 by omega,show ¬w=2 by omega,show ¬w=3 by omega,zz,zw,wn] <;> omega
  apply even_alias v st (t:=faceM firstHeader z w n) (i:=2)
    (by rfl) (by rfl) (by decide) (by omega) row2 ok rfl (by simp [Stages.pair,suitable])
  rw [faceM,kind_concat (by omega)]
  simp [firstHeader,Header.c,Header.d]

/-- The last nested node is an exact, finite chain of
transients to an ordinary native limit pointer. All
earlier rows are fixed, and validity/stability propagate. -/
theorem ladder_node_rank (q:Ladder H u) (pre:H<+:P) (uz:u.d<z) (zn:z<n) (at':P.length+1=n)
    (v:Valid (P++[nodeM u z n])) (st:Stable P):
    HasRankRaw (P++[nodeM u z n]) α ↔ HasRankRaw (P++[RawPairEncoding.rowOf (.ptr z) n]) α := by
  induction q with
  | base row2 => rfl
  | @next old h b older early hb node face ih =>
    have step:=node_alias (P:=P) (u:=old) early hb (by simpa [Header.d] using uz) zn at'
      (by obtain ⟨D,rfl⟩:=pre; rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp node).1]) v st
    have vv:=M_valid v step.2
    exact (RoadRank.FiveRows.call_iff step.1 step.2).trans (ih (early.trans (by simp [Header.d] at uz;omega)) vv)

/-- Every nested four-pair face is an exact finite chain of
transients to the ordinary four-entry relay, including the
native base face. No rank hypothesis is hidden. -/
theorem ladder_face_rank (q:Ladder H u) (pre:H<+:P) (uz:u.d<z) (zw:z<w) (wn:w<n)
    (at':P.length+1=n) (v:Valid (P++[faceM u z w n])) (st:Stable P):
    HasRankRaw (P++[faceM u z w n]) α ↔ HasRankRaw (P++[Stages.pair z w n]) α := by
  induction q with
  | base row2 =>
    have step:=base_face_alias P (by obtain ⟨D,rfl⟩:=pre;rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp row2).1])
      (by simpa [firstHeader,Header.d] using uz) zw wn at' v st
    exact RoadRank.FiveRows.call_iff step.1 step.2
  | @next old h b older early hb node face ih =>
    have step:=face_alias (P:=P) (u:=old) early hb (by simpa [Header.d] using uz) zw wn at'
      (by obtain ⟨D,rfl⟩:=pre;rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp face).1]) v st
    have vv:=M_valid v step.2
    exact (RoadRank.FiveRows.call_iff step.1 step.2).trans (ih (early.trans (by simp [Header.d] at uz;omega)) vv)

theorem ladder_node_valid (q:Ladder H u) (pre:H<+:P) (uz:u.d<z) (zn:z<n) (at':P.length+1=n)
    (v:Valid (P++[nodeM u z n])) (st:Stable P):
    Valid (P++[RawPairEncoding.rowOf (.ptr z) n]) := by
  induction q with
  | base _=>exact v
  | @next old h b older early hb node face ih =>
    have step:=node_alias (P:=P) (u:=old) early hb (by simpa [Header.d] using uz) zn at'
      (by obtain ⟨D,rfl⟩:=pre;rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp node).1]) v st
    exact ih (early.trans (by simp [Header.d] at uz;omega)) (M_valid v step.2)

theorem ladder_face_valid (q:Ladder H u) (pre:H<+:P) (uz:u.d<z) (zw:z<w) (wn:w<n)
    (at':P.length+1=n) (v:Valid (P++[faceM u z w n])) (st:Stable P):
    Valid (P++[Stages.pair z w n]) := by
  induction q with
  | base row2 =>
    have step:=base_face_alias P (by obtain ⟨D,rfl⟩:=pre;rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp row2).1])
      (by simpa [firstHeader,Header.d] using uz) zw wn at' v st
    exact M_valid v step.2
  | @next old h b older early hb node face ih =>
    have step:=face_alias (P:=P) (u:=old) early hb (by simpa [Header.d] using uz) zw wn at'
      (by obtain ⟨D,rfl⟩:=pre;rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp face).1]) v st
    exact ih (early.trans (by simp [Header.d] at uz;omega)) (M_valid v step.2)

#print axioms base_face_alias
#print axioms ladder_node_rank
#print axioms ladder_face_rank
#print axioms ladder_node_valid
#print axioms ladder_face_valid
end LogicUnity.CrossRepo.DotRankWidthFiveReplay
