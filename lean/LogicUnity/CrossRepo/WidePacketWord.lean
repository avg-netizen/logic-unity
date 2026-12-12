import LogicUnity.CrossRepo.WideRenewedWarm
import LogicUnity.CrossRepo.WideArchiveTailKind

/-! Archive packets have a concrete length and a finite
ordinary child count. An E at the packet's own start lowers
that count, even when the older warm parent is elsewhere. -/
namespace LogicUnity.CrossRepo.WidePacketWord

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideRenewedWarm WideWarmRibbon WideCompletionWord
open LogicUnity.CrossRepo.WideHeadCompletion WideLimitPair WideSiblingDrain WideHeadEven WideHeadOdd
open LogicUnity.CrossRepo.WideWarmBottomSource

def packet (u v p k b d : ℕ) : Pat :=
  warmAt u v p b k++children b (b+3*k+6) d

def width (k d : ℕ) : ℕ := 3*k+6+d

def span (k : ℕ) (w : List ℕ) : ℕ := (w.map (width k)).sum

def rows (u v p k : ℕ) : ℕ → List ℕ → Pat
  | _,[] => []
  | b,d::ds => packet u v p k b d++rows u v p k (b+width k d) ds

theorem packet_length (u v p k b d : ℕ) : (packet u v p k b d).length=width k d := by
  simp [packet,warmAt_length,children_length,width]

theorem rows_length (u v p k b : ℕ) (w : List ℕ) : (rows u v p k b w).length=span k w := by
  induction w generalizing b with
  | nil => rfl
  | cons d w ih => simp [rows,packet_length,span,ih]

theorem rows_append (u v p k b : ℕ) (w z : List ℕ) :
    rows u v p k b (w++z)=rows u v p k b w++rows u v p k (b+span k w) z := by
  induction w generalizing b with
  | nil => simp [rows,span]
  | cons d w ih => simp [rows,ih,List.append_assoc,span,Nat.add_assoc]

theorem span_replicate (k d n : ℕ) : span k (List.replicate n d)=width k d*n := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    change width k d+span k (List.replicate n d)=_
    rw [ih,Nat.mul_succ,Nat.add_comm]

theorem warmAt_bound (u v p b k : ℕ) (uv : u<v) (vp : v+2<p) (pb : p≤b) :
    ∀ r∈warmAt u v p b k,∀ z∈r.1,z≤b+3*k+6 := by
  intro r hr z hz
  simp only [warmAt,List.mem_append,List.mem_singleton] at hr
  rcases hr with ((rfl|h)|h)|h
  · simp only [hook,WideCleanupMiddle.transferRequest,List.mem_cons,List.not_mem_nil,or_false] at hz
    omega
  · have t := ribbon_head_entries [u,v,v+1] [v+2] p (b+1) _ h _ hz
    simp only [List.mem_cons,List.not_mem_nil,or_false,List.length_singleton] at t
    omega
  · have t := tape_head_entries _ _ _ _ _ _ _ _ h _ hz
    omega
  · have t := pair_entries _ _ _ _ _ _ _ h _ hz
    omega

theorem warmAt_shift_internal (u v p k b t : ℕ) (uv : u<v) (vp : v+2<p) (pb : p<b) :
    (warmAt u v p b k).map (mapRow (sh b t))=warmAt u v p (b+t) k := by
  apply warmAt_map
  · simp [sh,show u<b by omega]
  · simp [sh,show v<b by omega]
  · simp [sh,show v+1<b by omega]
  · simp [sh,show v+2<b by omega]
  · simp [sh,pb]
  · intro i _
    simp [sh,show ¬b+i<b by omega]
    omega

theorem packet_shift_internal (u v p k b d t : ℕ) (uv : u<v) (vp : v+2<p) (pb : p<b) :
    (packet u v p k b d).map (mapRow (sh b t))=packet u v p k (b+t) d := by
  rw [packet,List.map_append,warmAt_shift_internal _ _ _ _ _ _ uv vp pb,
    children_shift _ _ _ _ (by omega : 3≤b) (by omega : b≤b+3*k+6)]
  rw [show b+3*k+6+t=b+t+3*k+6 by omega]
  rfl

theorem transported_packets (u v p k b d m : ℕ) (uv : u<v) (vp : v+2<p) (pb : p<b) :
    let W := warmAt u v p b k
    let c := b+3*k+6
    let len : b+W.length=c := by rw [warmAt_length]; omega
    transported W b c d m len (by omega) (warmAt_bound _ _ _ _ _ uv vp pb.le)=
      rows u v p k b (List.replicate (2^m) d) := by
  dsimp only
  let L := suffixLayout b (packet u v p k b d)
    (between_nonempty _ _ _ _ (by rw [warmAt_length]; omega) (by omega))
    (between_bound _ _ _ _ (by rw [warmAt_length]; omega) (by omega)
      (warmAt_bound _ _ _ _ _ uv vp pb.le))
  have lw : L.width=width k d := packet_length ..
  change L.blocks b (2^m)=_
  suffices ∀ n,L.blocks b n=rows u v p k b (List.replicate n d) from this _
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Layout.blocks,ih,List.replicate_add,rows_append,span_replicate,lw]
    change rows u v p k b (List.replicate n d)++
        (packet u v p k b d).map (mapRow (sh b (b+width k d*n-b)))=_
    rw [Nat.add_sub_cancel_left,packet_shift_internal _ _ _ _ _ _ _ uv vp pb]
    simp [rows]

/-- The positive child step implements actual tail-word
replacement, including the entire archived history that
is in the prefix P. -/
theorem E_packet (P : Pat) (u v p k b d m : ℕ) (atB : P.length+1=b)
    (uv : u<v) (vp : v+2<p) (pb : p<b) :
    E (P++packet u v p k b (d+1)) m=some (P++rows u v p k b (List.replicate (2^m) d)) := by
  let W := warmAt u v p b k
  let c := b+3*k+6
  have len : b+W.length=c := by rw [warmAt_length]; omega
  have bound := warmAt_bound u v p b k uv vp pb.le
  have move := second_E P W b c d m atB (by omega) len (by dsimp [c]; omega) bound
  have res := transported_packets u v p k b d m uv vp pb
  rw [res] at move
  simpa only [packet,List.append_assoc] using move

noncomputable def archiveWeight : List ℕ → Ordinal.{0}
  | [] => 0
  | d::ds => (ω:Ordinal)^d+archiveWeight ds

theorem weight_append (w z : List ℕ) : archiveWeight (w++z)=archiveWeight w+archiveWeight z := by
  induction w with
  | nil => simp [archiveWeight]
  | cons d w ih => simp [archiveWeight,ih,add_assoc]

theorem weight_replicate (n d : ℕ) : archiveWeight (List.replicate n d)=(ω:Ordinal)^d*n := by
  induction n with
  | zero => simp [archiveWeight]
  | succ n ih =>
    rw [List.replicate_add,weight_append,ih,Nat.cast_succ,mul_add_one]
    simp [archiveWeight]

theorem packet_word_descends (w : List ℕ) (d n : ℕ) :
    archiveWeight (w++List.replicate n d)<archiveWeight (w++[d+1]) := by
  rw [weight_append,weight_append,weight_replicate]
  simp only [archiveWeight,add_zero,pow_succ]
  apply add_lt_add_right
  exact (isNormal_mul_right (pos_iff_ne_zero.mpr (pow_ne_zero _ omega0_ne_zero))).strictMono (natCast_lt_omega0 n)

theorem warm_word_descends (w : List ℕ) : archiveWeight w<archiveWeight (w++[0]) := by
  rw [weight_append]
  simp [archiveWeight]

end LogicUnity.CrossRepo.WidePacketWord

#print axioms LogicUnity.CrossRepo.WidePacketWord.E_packet
#print axioms LogicUnity.CrossRepo.WidePacketWord.packet_word_descends
#print axioms LogicUnity.CrossRepo.WidePacketWord.warm_word_descends
