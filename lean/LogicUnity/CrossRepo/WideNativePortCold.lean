import LogicUnity.CrossRepo.WideNativePortXLink

/-! At X count zero the final positive fan archives only
zero-count words, then opens the exact physical native body.
The archivized word from a positive-X carrier is still strictly
smaller, even after this unbounded fan. -/
namespace LogicUnity.CrossRepo.WideNativePortCold

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideFirstXDrain WideNativePortXLink
open LogicUnity.CrossRepo.WideMixedLimit WideNativeArchiveCarrier WideNativeArchiveWord
open LogicUnity.CrossRepo.WideNativeColdCopy (bodyAt bodyAt_shift)
open LogicUnity.CrossRepo.WideNativeThirdPort
open LogicUnity.CrossRepo.WideNativeThirdTransfer (physical)
open LogicUnity.CrossRepo.WideNativeCarrierTransfer (frame preRows)
open LogicUnity.CrossRepo.WideXDrain (xRows_shift)
open LogicUnity.CrossRepo.WideNativeWordBudget
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

def atCopy {s t n : ℕ} (F : FirstXFrame s t n) (q : ℕ) : FirstXFrame s t n where
  older := F.older++F.layout.blocks F.owner q
  window := F.window.map (mapRow (sh F.owner (F.layout.width*q)))
  owner := F.owner+F.layout.width*q
  start := F.start+F.layout.width*q
  head_lo := F.head_lo
  head_order := F.head_order
  owner_lo := F.owner_lo.trans_le (by omega)
  owner_at := by
    have length := F.layout.blocks_len (a:=F.owner) le_rfl q
    simp only [List.length_append,length]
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

theorem at_copy_snoc {s t n : ℕ} (F : FirstXFrame s t n) (q : ℕ) :
    F.older++F.layout.blocks F.owner (q+1)=(atCopy F q).older++(atCopy F q).band := by
  let G := atCopy F q
  have last : F.layout.atRow (F.owner+F.layout.width*q)=G.band := by
    change (F.window++xRows s t F.owner F.start n).map
      (mapRow (sh F.owner (F.owner+F.layout.width*q-F.owner)))=_
    rw [Nat.add_sub_cancel_left,List.map_append,
      xRows_shift s t F.owner F.start n (F.layout.width*q) F.head_order F.owner_lo F.nonempty]
    rfl
  rw [Layout.blocks,last]
  simp only [G,atCopy,List.append_assoc]

theorem zero_open {u v : ℕ} (F : FirstXFrame u v 0) (m : ℕ) :
    let D := atCopy F (FirstXFrame.cutCount m)
    E F.pattern (m+1)=some D.prefixRows := by
  let q := FirstXFrame.cutCount m
  let D := atCopy F q
  have count : q+1=2^(m+1) := by unfold q FirstXFrame.cutCount; have := Nat.two_pow_pos (m+1); omega
  have e := E_suffix F.owner_at (by have := F.owner_lo; have := F.head_order; omega)
    F.bandPositive F.bandBound (F.start+0) (m+1)
  have here : E F.pattern (m+1)=some (F.older++F.layout.blocks F.owner (2^(m+1))) := by
    simpa only [FirstXFrame.pattern,FirstXFrame.prefixRows,FirstXFrame.band,FirstXFrame.layout,List.append_assoc] using e
  rw [←count,at_copy_snoc] at here
  simpa only [D,FirstXFrame.prefixRows,FirstXFrame.band,xRows,List.append_nil] using here

def coldTape {n : ℕ} {C : Carrier n} {F : FirstXFrame C.u C.v 0}
    (T : Tape C F) (m : ℕ) : Tape C (atCopy F (FirstXFrame.cutCount m)) where
  word := T.word++List.replicate (FirstXFrame.cutCount m) 0
  shape := by
    simp only [atCopy,T.shape,words_append,List.append_assoc]
    rw [←T.owner_at,←copies_word F T.body]
  body := by
    change F.window.map (mapRow (sh F.owner (F.layout.width*(FirstXFrame.cutCount m))))=_
    rw [T.body,bodyAt_shift F.head_order F.owner_lo]
    rfl

theorem tape_physical {n : ℕ} {C : Carrier n} {F : FirstXFrame C.u C.v 0}
    (T : Tape C F) (adj : C.port=C.v+1) :
    F.prefixRows=WideNativeThirdTransfer.physical (frame C T.word) n := by
  have rows : F.older=preRows C T.word := by
    rw [T.shape]
    unfold preRows fixed
    rw [adj,tape3_eq]
  unfold FirstXFrame.prefixRows WideNativeThirdTransfer.physical
  rw [rows,T.body,T.owner_at]
  change _=preRows C T.word++body3 C.u C.v C.port (C.port+1+span n T.word) n
  rw [adj,body3_eq]

theorem cold_physical {n : ℕ} {C : Carrier n} {F : FirstXFrame C.u C.v 0}
    (T : Tape C F) (adj : C.port=C.v+1) (m : ℕ) :
    E F.pattern (m+1)=some (WideNativeThirdTransfer.physical (frame C (coldTape T m).word) n) := by
  rw [zero_open,tape_physical (coldTape T m) adj]

theorem cold_smaller {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (z : List ℕ) (k : ℕ)
    (h : C.word=z++[k+1]) (x : Choices k) (m : ℕ) :
    Replaces (coldTape (tapeDrain k _ (initialTape C adj z k) x) m).word C.word := by
  change Replaces ((tapeDrain k _ (initialTape C adj z k) x).word++
    List.replicate (FirstXFrame.cutCount m) 0) C.word
  rw [drain_word,h,List.append_assoc]
  refine .last z (k+1) _ ?_
  intro j hj
  rcases List.mem_append.mp hj with old|new
  · exact Nat.lt_succ_of_le (added_below k x j old)
  · rw [List.eq_of_mem_replicate new]
    omega

end LogicUnity.CrossRepo.WideNativePortCold

#print axioms LogicUnity.CrossRepo.WideNativePortCold.cold_physical
#print axioms LogicUnity.CrossRepo.WideNativePortCold.cold_smaller
