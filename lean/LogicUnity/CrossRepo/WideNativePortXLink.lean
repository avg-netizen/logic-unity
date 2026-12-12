import LogicUnity.CrossRepo.WideNativePortX
import LogicUnity.CrossRepo.WideFirstXDrain
import LogicUnity.CrossRepo.WideNativeWordBudget

/-! The literal X endpoint is a first-history drain frame.
Each further X choice archives only copies of the current
smaller X count, under the same retained carrier lead. -/
namespace LogicUnity.CrossRepo.WideNativePortXLink

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideNativePortX WideFirstXDrain WideNativeArchiveCarrier
open LogicUnity.CrossRepo.WideNativeArchiveWord WideNativeThirdPort WideMixedLimit
open LogicUnity.CrossRepo.WideNativeCarrierTransfer (frame preRows prefix_stable)
open LogicUnity.CrossRepo.WideNativeColdCopy (bodyAt bodyAt_length bodyAt_shift)
open LogicUnity.CrossRepo.WideNativePortRecallDescent (retained)
open LogicUnity.CrossRepo.WideNativePortRecallReplay (StemExtends)
open LogicUnity.CrossRepo.WideNativePortWarmLanding (carrier_limit)
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)
open LogicUnity.CrossRepo.WideNormalizationTrace

def fixed {n : ℕ} (C : Carrier n) : Pat := C.before++[lead C.s C.t C.p C.u C.v C.port]

theorem fixed_at {n : ℕ} (C : Carrier n) : (fixed C).length+1=C.port+1 := by
  simp [fixed,C.addr]

def firstFrame {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (z : List ℕ) (k : ℕ) :
    FirstXFrame C.u C.v k where
  older := preRows C z
  owner := owner C z
  start := start C z
  window := body3 C.u C.v C.port (owner C z) n
  head_lo := C.history.addresses.1
  head_order := C.u_v
  owner_lo := adj ▸ (frame C z).wa
  owner_at := (frame C z).addr
  start_at := by simp [start,body3_length,Nat.add_assoc]
  nonempty := by simp [start]; omega
  bounded := body3_entries C.u_v C.v_port (frame C z).wa
  stableOlder := prefix_stable C z
  localWindow := by
    intro p hp fit
    obtain ⟨j,l,rfl⟩ := body3_roots _ _ _ _ _ p hp fit
    change C.port≤C.v ∨ (C.port-1<(preRows C z++_).length ∧
      completionPredecessor (preRows C z++_) C.port≤C.v)
    have cp : completionPredecessor
        (preRows C z++body3 C.u C.v C.port (owner C z) n) C.port=C.v := by
      unfold preRows
      rw [List.append_assoc (C.before++[lead C.s C.t C.p C.u C.v C.port]),C.pred]
    rw [cp]
    have atC := C.addr
    exact Or.inr ⟨by simp only [preRows,List.length_append,List.length_singleton]; omega,le_rfl⟩
  headDepth := C.depth
  history := C.history.extend (retained C z)
  base_in_older := C.base_in.trans (retained C z)

theorem firstFrame_pattern {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (z : List ℕ) (k : ℕ) :
    (firstFrame C adj z k).pattern=drainLimit C z k := by
  unfold FirstXFrame.pattern FirstXFrame.prefixRows firstFrame drainLimit cut word3
  simp only [List.append_assoc]
  have e : x3 C.u C.v C.port (owner C z) (start C z) k=xRows C.u C.v (owner C z) (start C z) k := by
    rw [adj,x3_eq]
  dsimp only [start] at e
  rw [e]
  rfl

theorem firstFrame_body {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (z : List ℕ) (k : ℕ) :
    (firstFrame C adj z k).window=bodyAt C.u C.v (owner C z) n := by
  change body3 C.u C.v C.port (owner C z) n=_
  rw [adj,body3_eq]

theorem child_frame_with_stem {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (z : List ℕ) (k m : ℕ)
    (h : C.word=z++[k+1]) :
    ∃ (U : Carrier n) (adjU : U.port=U.v+1), U.word=C.word ∧ U.depth=C.depth ∧ StemExtends C U ∧
      ∃ Q,E C.pattern (m+1)=some Q ∧
        Replay (WideNativePortWarmLanding.copies m+C.depth+1) Q (firstFrame U adjU z k).pattern := by
  obtain ⟨U,b,w,d,stem,Q,eq,run⟩ := child_x_with_stem C adj z k m h
  exact ⟨U,b,w,d,stem,Q,eq,(firstFrame_pattern U b z k).symm ▸ run⟩

theorem child_frame {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (z : List ℕ) (k m : ℕ)
    (h : C.word=z++[k+1]) :
    ∃ (U : Carrier n) (adjU : U.port=U.v+1), U.word=C.word ∧ U.depth=C.depth ∧
      ∃ Q,E C.pattern (m+1)=some Q ∧
        Replay (WideNativePortWarmLanding.copies m+C.depth+1) Q (firstFrame U adjU z k).pattern := by
  obtain ⟨U,a,w,e,_,Q,eq,run⟩ := child_frame_with_stem C adj z k m h
  exact ⟨U,a,w,e,Q,eq,run⟩

structure Tape {n k : ℕ} (C : Carrier n) (F : FirstXFrame C.u C.v k) where
  word : List ℕ
  shape : F.older=fixed C++words C.u C.v (C.port+1) n word
  body : F.window=bodyAt C.u C.v F.owner n

theorem Tape.owner_at {n k : ℕ} {C : Carrier n} {F : FirstXFrame C.u C.v k} (T : Tape C F) :
    F.owner=C.port+1+span n T.word := by
  have a := F.owner_at
  rw [T.shape,List.length_append,words_length] at a
  have b := fixed_at C
  omega

def initialTape {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (z : List ℕ) (k : ℕ) :
    Tape C (firstFrame C adj z k) where
  word := z
  shape := by
    change preRows C z=fixed C++words C.u C.v (C.port+1) n z
    unfold preRows fixed
    rw [adj,tape3_eq]
  body := firstFrame_body C adj z k

theorem frame_band {u v k n : ℕ} (F : FirstXFrame u v k)
    (body : F.window=bodyAt u v F.owner n) :
    F.band=word u v F.owner n k := by
  have e := F.start_at
  rw [body,bodyAt_length] at e
  simp [FirstXFrame.band,word,body,←e,Nat.add_assoc]

theorem frame_width {u v k n : ℕ} (F : FirstXFrame u v k)
    (body : F.window=bodyAt u v F.owner n) : F.layout.width=width n k := by
  change F.band.length=_
  rw [frame_band F body,word_length]

theorem copies_word {u v k n : ℕ} (F : FirstXFrame u v k)
    (form : F.window=bodyAt u v F.owner n) (q : ℕ) :
    F.layout.blocks F.owner q=words u v F.owner n (List.replicate q k) := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Layout.blocks,ih,←replicate_snoc,words_append,span_replicate]
    change _++F.band.map (mapRow (sh F.owner (F.owner+F.layout.width*q-F.owner)))=_
    rw [Nat.add_sub_cancel_left,frame_width F form,frame_band F form,word_shift F.head_order F.owner_lo]
    simp [words]

def Tape.next {n k : ℕ} {C : Carrier n} {F : FirstXFrame C.u C.v (k+1)}
    (T : Tape C F) (m : ℕ) : Tape C (F.next m) where
  word := T.word++List.replicate (FirstXFrame.cutCount m) (k+1)
  shape := by
    simp only [FirstXFrame.next,T.shape,words_append,List.append_assoc]
    rw [←T.owner_at,←copies_word F T.body]
  body := by
    change F.window.map (mapRow (sh F.owner (F.shiftBy m)))=_
    rw [T.body,bodyAt_shift F.head_order F.owner_lo]
    rfl

def tapeDrain {n : ℕ} {C : Carrier n} :
    ∀ k (F : FirstXFrame C.u C.v k),Tape C F → (x : Choices k) → Tape C (xDrain k F x)
  | 0,_,T,_ => T
  | k+1,F,T,x => tapeDrain k (F.next x.1) (T.next x.1) x.2

def added : (k : ℕ) → Choices k → List ℕ
  | 0,_ => []
  | k+1,x => List.replicate (FirstXFrame.cutCount x.1) (k+1)++added k x.2

theorem added_below : ∀ k (x : Choices k), ∀ j∈added k x,j≤k
  | 0,_,j,h => by simp [added] at h
  | k+1,x,j,h => by
    rw [added] at h
    rcases List.mem_append.mp h with h|h
    · rw [List.eq_of_mem_replicate h]
    · exact (added_below k x.2 j h).trans (Nat.le_succ _)

theorem drain_word {n : ℕ} {C : Carrier n} :
    ∀ k (F : FirstXFrame C.u C.v k) (T : Tape C F) (x : Choices k),
      (tapeDrain k F T x).word=T.word++added k x
  | 0,_,_,_ => by simp [tapeDrain,added]
  | k+1,F,T,x => by
    rw [tapeDrain,drain_word k (F.next x.1),added]
    simp only [Tape.next,List.append_assoc]

theorem drain_smaller {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (z : List ℕ) (k : ℕ)
    (h : C.word=z++[k+1]) (x : Choices k) :
    WideNativeWordBudget.Replaces (tapeDrain k _ (initialTape C adj z k) x).word C.word := by
  rw [drain_word,h]
  exact .last z (k+1) (added k x) (fun j hj=>Nat.lt_succ_of_le (added_below k x j hj))

end LogicUnity.CrossRepo.WideNativePortXLink

#print axioms LogicUnity.CrossRepo.WideNativePortXLink.child_frame
#print axioms LogicUnity.CrossRepo.WideNativePortXLink.drain_smaller
