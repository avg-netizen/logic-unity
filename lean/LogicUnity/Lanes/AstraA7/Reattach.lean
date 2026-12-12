import LogicUnity.Lanes.AstraA7.Limits

namespace LogicUnity.Lanes.AstraA7.Stages
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy Band
open LogicUnity.Lanes.AstraA6 (moves_rank_iff)

/-- T lists the insertion names in increasing order. Even the empty
list produces the original row as the final odd face of compBlock. -/
def packet (u v : ℕ) (T : Row) (b c : ℕ) : Pat :=
  compBlock ([u,v,b,c,c+1],2) c T

theorem packet_eq (u v : ℕ) (T : Row) (b c q : ℕ) :
    packet u v T b c ++ pairs b c (c+T.length+1) q =
      block (u::v::T) b c T.length q := by
  have even :
      (List.range T.length).map (fun k =>
        (completedCore ([u,v,b,c,c+1],2) (T.take (k+1))++List.range' (c+1) (k+1),2+k+1)) =
        evens (u::v::T) b c T.length := by
    unfold evens
    apply List.map_congr_left
    intro k _
    change ([u,v]++T.take (k+1)++[b,c]++List.range' (c+1) (k+1),2+k+1)=_
    rw [face,List.range'_succ (s:=c)]
    simp [List.append_assoc,show 2+k+1=k+3 by omega]
  have odd : (completedCore ([u,v,b,c,c+1],2) T++List.range' (c+1) (T.length+1),2+T.length)=
      cap (u::v::T) b c T.length := by
    change ([u,v]++T++[b,c]++List.range' (c+1) (T.length+1),2+T.length)=_
    rw [cap,List.range'_succ (s:=c)]
    simp [List.append_assoc,Nat.add_comm 2]
  unfold packet compBlock
  rw [even,odd,List.append_assoc];rfl

/-- A rank-preserving reattachment with a longer insertion list.
All earlier faces, as well as the final two faces, belong to the
single packet on the right. -/
theorem reattach {H : Pat} {T : Row} {u v b c q : ℕ} (hc : H.length+1=c)
    (lo : ∀ x∈u::v::T,x<b) (bc : b<c) (c3 : 3≤c) :
    let P := H++packet u v T b c++pairs b c (c+T.length+1) (q+1)
    let Z := P.dropLast
    let n := c+(T.length+1+q)
    let Q := Z++packet u v (T++[b]) c n++pairs c n (n+(T.length+1)+1) q
    Valid P → Stable P →
      case P=.M ∧ M P=some Q ∧ ∀ α, HasRankRaw P α ↔ HasRankRaw Q α := by
  intro P Z n Q vp sp
  have eq : P=H++block (u::v::T) b c T.length (q+1) := by
    rw [show P=H++_++_ from rfl,List.append_assoc,packet_eq]
  have z : Z=H++block (u::v::T) b c T.length q := by
    rw [show Z=P.dropLast from rfl,eq,splitLast,←List.append_assoc,List.dropLast_concat]
  have st := RawStableFrontier.stable_prefix vp sp (List.dropLast_prefix P)
  change Stable Z at st
  rw [z] at st
  rw [eq] at vp
  obtain ⟨a,m⟩ := grow hc (by simp) lo bc c3 vp st
  have e : Q=H++block (u::v::T) b c T.length q++block ((u::v::T)++[b]) c n (T.length+1) q := by
    unfold Q
    rw [z,List.append_assoc (H++_),←show (T++[b]).length=T.length+1 by simp,packet_eq]
    rfl
  rw [eq,e]
  exact ⟨a,m,fun _=>moves_rank_iff (k:=1) (by rw [moves,if_pos a,m];rfl)⟩

#print axioms packet_eq
#print axioms reattach

/-- Dropping privacy permits a cut at the marked row, after which its
image no longer contracts in place. -/
theorem split_witness :
    let Z := LogicUnity.Lanes.AstraA.Named.prefix4
    let P := Z++[pair 3 4 5]
    let t : R := ([0,1,2,4,5,6],2)
    Valid P ∧ Stable P ∧ case P=.M ∧ M P=some (Z++[t]) ∧
      case (Z++[t])=.M ∧ (M (Z++[t])).map List.length=some 6 ∧
      (Z++[Erase.shrink t]).length=5 := by
  exact ⟨valid_iff_syntax.mpr (by decide),stable_of_local (by decide),by decide⟩
#print axioms split_witness
end LogicUnity.Lanes.AstraA7.Stages
