import LogicUnity.CrossRepo.WideNativeTransferReplay

/-! The completion’s final short request rereads a new
physical interval: the old last node, both promoted
rows, and every shifted copied word except its own
terminal request. -/
namespace LogicUnity.CrossRepo.WideNativeEchoSource

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideNativeColdCopy WideNativeTransfer WideNativeTransferComplete
open LogicUnity.CrossRepo.WideNativeTransferReplay WideCompletionWord WideArchive WideXDrain

def echoLo (a n : ℕ) : ℕ := a+2+3*n
def echoHi (a n : ℕ) : ℕ := a+4+6*n
def echoRequest (a n : ℕ) : Row×ℕ := ([a+1,echoLo a n,echoHi a n,echoHi a n+1],1)

def bumped (u v a n : ℕ) : Pat := (rest u v a n).map (mapRow (bump (a+3+3*n)))

theorem bumped_len (u v a n : ℕ) : (bumped u v a n).length=3*n := by
  simp [bumped,rest,repeatWord_length]

theorem bumped_last (u v a n : ℕ) (uv : u<v) (va : v+1<a) (positive : 0<n) :
    bumped u v a n=(bumped u v a n).dropLast++[echoRequest a n] := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero positive.ne'
  subst n
  unfold bumped rest
  rw [repeatWord_succ,List.map_append,List.map_append,List.map_append,
    List.map_singleton,List.map_singleton,List.map_singleton,List.dropLast_concat]
  congr 1
  simp only [mapRow,wideRequest,List.map_cons,List.map_nil,echoRequest,echoLo,echoHi]
  have a₁ : nativeAt u v a 2=v+1 := by simp [nativeAt]
  have a₂ : nativeAt u v a 3=a := by simp [nativeAt]
  have a₃ : nativeAt u v a (7+3*k)=a+4+3*k := by
    simp [nativeAt,show 7+3*k≠0 by omega,show 7+3*k≠1 by omega,show 7+3*k≠2 by omega]
    omega
  have a₄ : nativeAt u v a (7+3*k+1)=a+5+3*k := by
    simp [nativeAt,show 7+3*k+1≠0 by omega,show 7+3*k+1≠1 by omega,show 7+3*k+1≠2 by omega]
    omega
  simp only [a₁,a₂,a₃,a₄]
  simp [relocate,bump,show ¬a<v+1 by omega,show a≠v+1 by omega,
    show ¬a+4+3*k<v+1 by omega,show ¬a+5+3*k<v+1 by omega,
    show a+4+3*k≠v+1 by omega,show a+5+3*k≠v+1 by omega,
    show a+4+3*k≠a by omega,show a+5+3*k≠a by omega]
  repeat' first | split_ifs | omega | congr 1

def echoSource {u v : ℕ} (F : XFrame u v 0) (n : ℕ) : Pat :=
  [mapRow (nativeAt u v F.owner) (nodeRow 4 (5+3*n))]++
    promotedTransfer u v F.owner n++(bumped u v F.owner n).dropLast

theorem echo_shape {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (positive : 0<n) :
    corrected F n=(F.older++front u v F.owner n)++echoSource F n++[echoRequest F.owner n] := by
  unfold corrected echoSource
  rw [XFrame.prefixRows,form,bodyAt_split,←List.append_assoc,List.dropLast_concat]
  change ((F.older++(front u v F.owner n++[_]))++promotedTransfer u v F.owner n)++
    bumped u v F.owner n=_
  conv_lhs => rw [bumped_last u v F.owner n F.head_order F.owner_lo positive]
  simp only [List.append_assoc]

theorem echo_present {u v : ℕ} (F : XFrame u v 0) {n : ℕ}
    (form : F.window=bodyAt u v F.owner n) (positive : 0<n) :
    (⟨echoLo F.owner n,echoSource F n⟩ : Slice).Present (corrected F n).dropLast := by
  have addr : (F.older++front u v F.owner n).length+1=echoLo F.owner n := by
    have len := F.owner_at
    simp [front,repeatWord_length,echoLo]
    omega
  refine ⟨F.older++front u v F.owner n,[],addr,?_⟩
  rw [echo_shape F form positive,List.dropLast_concat,List.append_nil]

theorem echo_count {u v : ℕ} (F : XFrame u v 0) {n : ℕ} (positive : 0<n) :
    (echoSource F n).length=echoHi F.owner n-echoLo F.owner n := by
  simp only [echoSource,List.length_append,List.length_singleton,promotedTransfer,List.length_cons,
    List.length_nil,List.length_dropLast,bumped_len,echoHi,echoLo]
  omega

end LogicUnity.CrossRepo.WideNativeEchoSource

#print axioms LogicUnity.CrossRepo.WideNativeEchoSource.echo_present
#print axioms LogicUnity.CrossRepo.WideNativeEchoSource.echo_count
