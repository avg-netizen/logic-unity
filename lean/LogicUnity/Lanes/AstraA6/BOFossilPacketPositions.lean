import LogicUnity.Lanes.AstraA6.BOFossilPacketCount

/-! The previous packet count can be strengthened to exact addresses.
The marking rule is intrinsic to raw rows. In one actual earlier-owner
return the appended marks form a complete arithmetic progression. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def isFossilLink (a : ℕ) (r : Row × ℕ) : Bool := r.2==3 && r.1.contains a

def fossilPositions (a v : ℕ) : Pat→List ℕ
  | []=>[]
  | r::P=>if isFossilLink a r then v::fossilPositions a (v+1) P else fossilPositions a (v+1) P

theorem fossilPositions_append (a v : ℕ) (P Q : Pat) :
    fossilPositions a v (P++Q)=fossilPositions a v P++fossilPositions a (v+P.length) Q := by
  induction P generalizing v with
  | nil=>simp [fossilPositions]
  | cons r P ih=>
    simp only [List.cons_append,fossilPositions,List.length_cons,ih]
    rw [show v+1+P.length=v+(P.length+1) by omega]
    split <;> rfl

theorem fossilPositions_length (a v : ℕ) (P : Pat) :
    (fossilPositions a v P).length=fossilMarks a P := by
  induction P generalizing v with
  | nil=>rfl
  | cons r P ih=>
    simp only [fossilPositions,fossilMarks,List.countP_cons]
    split <;> simp_all [isFossilLink,fossilMarks,Nat.succ_eq_add_one]

private theorem fossilPositions_front (g : FossilPacketMode) (d a v idx : ℕ) :
    fossilPositions a idx (g.front d a v)=[idx] := by
  cases g <;> simp [fossilPositions,isFossilLink,FossilPacketMode.front,anchorOnlyBlock,templateBlocks,
    templateBlock,templateRows,escapeLink,escapeRollFive,escapeAnchor]

private theorem fossilPositions_clean {d a v : ℕ} {S : Pat}
    (H : TerminalTail d v S) (da : d+2<a) (av : a<v) (idx : ℕ) : fossilPositions a idx S=[] := by
  induction S generalizing idx with
  | nil=>rfl
  | cons r P ih=>
    have no : a∉r.1 := fun h=>((H r (by simp)).2 a h).elim (fun H=>da.not_ge H) (fun H=>av.not_ge H)
    simpa [fossilPositions,isFossilLink,no] using ih (fun r hr=>H r (List.mem_cons_of_mem _ hr)) (idx+1)

private theorem fossilPositions_shift {a v off : ℕ} (av : a<v) (P : Pat) (idx : ℕ) :
    fossilPositions a idx (P.map (mapRow (sh v off)))=fossilPositions a idx P := by
  have E (xs : Row) : (xs.map (sh v off)).contains a=xs.contains a := by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.contains_iff_mem]
    constructor
    · intro m
      obtain ⟨x,hx,e⟩ := List.mem_map.mp m
      have H : x=a := by unfold sh at e; split at e <;> omega
      exact H ▸ hx
    · intro m
      exact List.mem_map.mpr ⟨a,m,if_pos av⟩
  induction P generalizing idx with
  | nil=>rfl
  | cons z P ih=>simp only [List.map_cons,fossilPositions,isFossilLink,mapRow,E,ih] <;> rfl

theorem FossilPackets.mark_positions_add {g : FossilPacketMode} {d a start : ℕ}
    {S T : Pat} (old : FossilPackets g d a start S)
    (da : d+2<a) (av : a<start+S.length)
    (good : TerminalTail d (start+S.length) T) :
    fossilPositions a start (S++(g.front d a (start+S.length)++T))=
      fossilPositions a start S++[start+S.length] := by
  rw [fossilPositions_append,fossilPositions_append,fossilPositions_front,
    fossilPositions_clean good da av,List.append_nil]

private theorem fossilPositions_blocks (g : FossilPacketMode) {d a v : ℕ} {T : Pat}
    (H : TerminalTail d v T) (da : d+2<a) (av : a<v)
    (pos : 0<(g.front d a v++T).length)
    (bd : ∀ z∈g.front d a v++T,∀ x∈z.1,x≤v+(g.front d a v++T).length) (m idx : ℕ) :
    fossilPositions a idx ((suffixLayout v (g.front d a v++T) pos bd).blocks v m)=
      (List.range m).map (fun i=>idx+(g.front d a v++T).length*i) := by
  let L := suffixLayout v (g.front d a v++T) pos bd
  change fossilPositions a idx (L.blocks v m)=_
  have width : L.width=(g.front d a v++T).length := rfl
  induction m with
  | zero=>rfl
  | succ m ih=>
    rw [Layout.blocks,fossilPositions_append,ih,
      show L.atRow _=(g.front d a v++T).map (mapRow (sh v _)) from rfl,
      fossilPositions_shift av,fossilPositions_append,fossilPositions_front,
      fossilPositions_clean H da av,List.append_nil,List.range_succ,List.map_append,List.map_singleton,
      L.blocks_len (show L.floor≤v from le_rfl),width]

theorem FossilPacketMode.replication_packet_positions (g : FossilPacketMode) {d n : ℕ} (u v : EscapeSite d n)
    (T : Pat) (tail : TerminalTail d (g.cap u).h T)
    (bt : EntriesBounded ((g.cap u).pre++T)) (m : ℕ)
    (owner : (g.cap v).h=(g.cap u).h+fossilOffset ((g.cap u).pre++T) (g.cap u).h m)
    (step : E (((g.cap u).pre++T)++[nodeRow (g.cap u).h (((g.cap u).pre++T).length+1)]) (m+1)=
      some ((g.cap v).pre++T.map (mapRow (sh (g.cap u).h (fossilOffset ((g.cap u).pre++T) (g.cap u).h m))))) :
    fossilPositions u.h 1 v.pre=fossilPositions u.h 1 u.pre++
      (List.range (2^(m+1)-1)).map (fun i=>u.v+(g.front d u.h u.v++T).length*i) := by
  obtain ⟨pos,bd,e⟩ := g.exact_archived_copies u v T bt m owner step
  rw [e,fossilPositions_append,fossilPositions_blocks g (by simpa only [g.cap_h] using tail) u.dh u.hv]
  have uv := u.size
  rw [show 1+u.pre.length=u.v by omega]

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.replication_packet_positions
