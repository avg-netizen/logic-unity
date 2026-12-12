import LogicUnity.Lanes.AstraA6.BOFossilPackets

/-! The packet starts can be read directly from the raw tape.
Each positive older return adds exactly its prescribed number of
whole packets; neither raw length nor this count decreases. -/
namespace LogicUnity.Lanes.AstraA6
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.OpusA6 BlockAmplification

def fossilMarks (a : ℕ) (P : Pat) : ℕ :=
  P.countP (fun r=>r.2==3 && r.1.contains a)

private theorem fossilMarks_append (a : ℕ) (P Q : Pat) :
    fossilMarks a (P++Q)=fossilMarks a P+fossilMarks a Q := by
  simp only [fossilMarks,List.countP_append]

private theorem fossilMarks_front (g : FossilPacketMode) (d a v : ℕ) :
    fossilMarks a (g.front d a v)=1 := by
  cases g <;> simp [fossilMarks,FossilPacketMode.front,anchorOnlyBlock,templateBlocks,
    templateBlock,templateRows,escapeLink,escapeRollFive,escapeAnchor]

private theorem fossilMarks_clean {d a v : ℕ} {S : Pat}
    (H : TerminalTail d v S) (da : d+2<a) (av : a<v) : fossilMarks a S=0 := by
  unfold fossilMarks
  rw [List.countP_eq_zero]
  intro z hz
  have no : a∉z.1 := fun h=>((H z hz).2 a h).elim (fun H=>da.not_ge H) (fun H=>av.not_ge H)
  simp [no]

private theorem fossilMarks_shift {a v off : ℕ} (av : a<v) (P : Pat) :
    fossilMarks a (P.map (mapRow (sh v off)))=fossilMarks a P := by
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
  induction P with
  | nil=>rfl
  | cons z P ih=>
    simp only [List.map_cons,fossilMarks,List.countP_cons,mapRow,E] at ih ⊢
    rw [ih]

private theorem fossilMarks_blocks (g : FossilPacketMode) {d a v : ℕ} {T : Pat}
    (H : TerminalTail d v T) (da : d+2<a) (av : a<v)
    (pos : 0<(g.front d a v++T).length)
    (bd : ∀ z∈g.front d a v++T,∀ x∈z.1,x≤v+(g.front d a v++T).length) (m : ℕ) :
    fossilMarks a ((suffixLayout v (g.front d a v++T) pos bd).blocks v m)=m := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    rw [Layout.blocks,fossilMarks_append,ih]
    rw [show (suffixLayout v (g.front d a v++T) pos bd).atRow _ =
      (g.front d a v++T).map (mapRow (sh v _)) from rfl,
      fossilMarks_shift av,fossilMarks_append,fossilMarks_front,fossilMarks_clean H da av]

theorem FossilPacketMode.replication_packet_count (g : FossilPacketMode) {d n : ℕ} (u v : EscapeSite d n)
    (T : Pat) (tail : TerminalTail d (g.cap u).h T)
    (bt : EntriesBounded ((g.cap u).pre++T)) (m : ℕ)
    (owner : (g.cap v).h=(g.cap u).h+fossilOffset ((g.cap u).pre++T) (g.cap u).h m)
    (step : E (((g.cap u).pre++T)++[nodeRow (g.cap u).h (((g.cap u).pre++T).length+1)]) (m+1)=
      some ((g.cap v).pre++T.map (mapRow (sh (g.cap u).h (fossilOffset ((g.cap u).pre++T) (g.cap u).h m))))) :
    fossilMarks u.h v.pre=fossilMarks u.h u.pre+(2^(m+1)-1) := by
  obtain ⟨pos,bd,e⟩ := g.exact_archived_copies u v T bt m owner step
  rw [e,fossilMarks_append,fossilMarks_blocks g (by simpa only [g.cap_h] using tail) u.dh u.hv]

theorem FossilPacketMode.replication_packet_count_increases {d n : ℕ} (u v : EscapeSite d n)
    {m : ℕ} (H : fossilMarks u.h v.pre=fossilMarks u.h u.pre+(2^(m+1)-1)) :
    fossilMarks u.h u.pre<fossilMarks u.h v.pre := by
  have two : 2≤(2:ℕ)^(m+1) := by
    rw [pow_succ]
    have pp : 0<(2:ℕ)^m := by positivity
    omega
  omega

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.FossilPacketMode.replication_packet_count
