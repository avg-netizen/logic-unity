import LogicUnity.CrossRepo.WideNativeThirdComplete

/-! Compose the transfer at a separated third head with the actual
positive launch. The old first two heads do not move. -/
namespace LogicUnity.CrossRepo.WideNativeCarrierTransfer

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeThirdComplete WideNativeThirdTransfer
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeArchiveWord WideNativeThirdPort WideNativeCarrierLink
open LogicUnity.CrossRepo.WideNormalizationTrace WideWarmExit
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)

def preRows {n : ℕ} (C : Carrier n) (z : List ℕ) : Pat :=
  (C.before++[lead C.s C.t C.p C.u C.v C.port])++tape3 C.u C.v C.port (C.port+1) n z

theorem prefix_stable {n : ℕ} (C : Carrier n) (z : List ℕ) :
    Stable (preRows C z) := by
  unfold preRows
  rw [List.append_assoc]
  apply stable_append_local C.stable
  intro r hr fit
  rcases List.mem_append.mp hr with first|old
  · obtain rfl := List.mem_singleton.mp first
    simp [lead,suitable] at fit
  · obtain ⟨j,l,rfl⟩ := tape3_roots _ _ _ _ _ _ r old fit
    change C.port≤C.v ∨ (C.port-1<(C.before++([lead C.s C.t C.p C.u C.v C.port]++
      tape3 C.u C.v C.port (C.port+1) n z)).length ∧
      completionPredecessor (C.before++([lead C.s C.t C.p C.u C.v C.port]++
      tape3 C.u C.v C.port (C.port+1) n z)) C.port≤C.v)
    rw [←List.append_assoc,C.pred]
    have h := C.addr
    exact Or.inr ⟨by simp only [List.length_append,List.length_singleton]; omega,le_rfl⟩

def frame {n : ℕ} (C : Carrier n) (z : List ℕ) : Frame where
  older := preRows C z
  u := C.u
  v := C.v
  w := C.port
  owner := C.port+1+span n z
  uv := C.u_v
  vw := C.v_port
  wa := by omega
  addr := by
    have h := C.addr
    simp only [preRows,List.length_append,List.length_singleton,tape3_length]
    omega
  stable := prefix_stable C z
  pred := C.pred _

theorem launch_transfer {n : ℕ} (C : Carrier n) (z : List ℕ) (h : C.word=z++[0]) (m : ℕ) :
    let D := C.copy (2^(m+1)-1)
    let F := frame D z
    E C.pattern (m+1)=some (physical F n) ∧
      Replay 1 (physical F n) (out F n) ∧ C.port<F.w := by
  let D := C.copy (2^(m+1)-1)
  have e := carrier_open_last C z h m
  exact ⟨e.1,transfer_step (frame D z) n,e.2⟩

end LogicUnity.CrossRepo.WideNativeCarrierTransfer

#print axioms LogicUnity.CrossRepo.WideNativeCarrierTransfer.launch_transfer
