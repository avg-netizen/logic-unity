import LogicUnity.CrossRepo.WideNativePortRecallReplay

/-! Between the selected carrier and its next adjacent-head
return, the number of complete carrier copies before the
active body strictly decreases. The archive payload itself
is preserved throughout this deterministic descent. -/
namespace LogicUnity.CrossRepo.WideNativePortRecallDescent

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideNativeThirdTransfer (Frame physical)
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeArchiveWord WideNativeThirdPort
open LogicUnity.CrossRepo.WideNativeCarrierTransfer (frame preRows)
open LogicUnity.CrossRepo.WideNativePortBottomReturn (rest returned native_port_bottom older_in_pre)
open LogicUnity.CrossRepo.WideNativePortRecallReplay (StemExtends recall_step_with_stem)
open LogicUnity.CrossRepo.WideNativeBottomCopy (endAddress)
open LogicUnity.CrossRepo.WideNativeBottomSource (bareWarm_length)
open LogicUnity.CrossRepo.WideHeadCompletion (evens_length)
open LogicUnity.CrossRepo.WideNormalizationTrace

theorem rest_at (F : Frame) (P : Pat) {a c k : ℕ} (len : P.length+1=c) :
    (rest F P a c k).length+1=endAddress c k := by
  simp [rest,evens_length,bareWarm_length,endAddress]
  omega

theorem retained {n : ℕ} (C : Carrier n) (z : List ℕ) : C.before<+:(frame C z).older := by
  change C.before<+:preRows C z
  exact (List.prefix_append ..).trans (List.prefix_append ..)

theorem open_last {n : ℕ} (C : Carrier n) (z : List ℕ) (h : C.word=z++[0]) (d : ℕ) :
    C.before++C.layout.blocks C.port (d+1)=physical (frame (C.copy d) z) n := by
  rw [C.copy_snoc,(C.copy d).last_body z h]
  simp only [physical,frame,preRows,List.append_assoc]

theorem recall_decrease_with_stem {r : ℕ} (C : Carrier (2*r+1)) (adj : C.port=C.v+1)
    (z : List ℕ) (h : C.word=z++[0]) (d : ℕ) :
    ∃ N : Carrier (2*r+1), N.port=N.v+1 ∧ N.word=C.word ∧ N.depth=C.depth ∧ StemExtends C N ∧
      Replay (7*r+6) (physical (frame (C.copy (d+1)) z) (2*r+1))
        (physical (frame (N.copy d) z) (2*r+1)) := by
  let F := frame (C.copy (d+1)) z
  obtain ⟨P,a,c,run,st,old,len,ac,k⟩ := native_port_bottom F r
  let A := rest F P a c (2*r)
  have before : (C.copy (d+1)).before<+:A := (retained (C.copy (d+1)) z).trans old
  have lenA : A.length+1=endAddress c (2*r) := rest_at F P len
  have later : C.u<c+3 := by
    have pre := ((older_in_pre F (show 0<2*r+1 by omega)).trans k).length_le
    have owner := F.addr
    have uv := F.uv
    have vw := F.vw
    have wa := F.wa
    change C.u<F.v at uv
    omega
  have order : c+3<endAddress c (2*r) := by unfold endAddress; omega
  obtain ⟨N,nAdj,nWord,nu,nv,nd,stem,replay⟩ := recall_step_with_stem C adj (d+1) before st later order lenA
  have eq : N.before++N.layout.blocks N.port (d+1)=physical (frame (N.copy d) z) (2*r+1) :=
    open_last N z (nWord.trans h) d
  rw [eq] at replay
  exact ⟨N,nAdj,nWord,nd,stem,run.append replay⟩

theorem copy_zero {n : ℕ} (C : Carrier n) : C.copy 0=C := by
  cases C
  simp [Carrier.copy,Layout.blocks]

theorem descend_copies_with_stem {r : ℕ} (z : List ℕ) :
    ∀ (d : ℕ) (C : Carrier (2*r+1)),C.port=C.v+1 → C.word=z++[0] →
      ∃ N : Carrier (2*r+1), N.port=N.v+1 ∧ N.word=C.word ∧ N.depth=C.depth ∧ StemExtends C N ∧
        Replay (d*(7*r+6)) (physical (frame (C.copy d) z) (2*r+1))
          (physical (frame N z) (2*r+1))
  | 0,C,adj,h => by
    rw [copy_zero,Nat.zero_mul]
    exact ⟨C,adj,rfl,rfl,.refl _,.done _⟩
  | d+1,C,adj,h => by
    obtain ⟨N,a,w,depth,stem,run⟩ := recall_decrease_with_stem C adj z h d
    obtain ⟨T,b,w',depth',stem',tail⟩ := descend_copies_with_stem z d N a (w.trans h)
    refine ⟨T,b,w'.trans w,depth'.trans depth,stem.trans stem',?_⟩
    rw [show (d+1)*(7*r+6)=(7*r+6)+d*(7*r+6) by rw [Nat.succ_mul,Nat.add_comm]]
    exact run.append tail

theorem recall_decrease {r : ℕ} (C : Carrier (2*r+1)) (adj : C.port=C.v+1)
    (z : List ℕ) (h : C.word=z++[0]) (d : ℕ) :
    ∃ N : Carrier (2*r+1), N.port=N.v+1 ∧ N.word=C.word ∧ N.depth=C.depth ∧
      Replay (7*r+6) (physical (frame (C.copy (d+1)) z) (2*r+1))
        (physical (frame (N.copy d) z) (2*r+1)) := by
  obtain ⟨N,a,w,e,_,run⟩ := recall_decrease_with_stem C adj z h d
  exact ⟨N,a,w,e,run⟩

theorem descend_copies {r : ℕ} (z : List ℕ) (d : ℕ) (C : Carrier (2*r+1))
    (adj : C.port=C.v+1) (h : C.word=z++[0]) :
    ∃ N : Carrier (2*r+1), N.port=N.v+1 ∧ N.word=C.word ∧ N.depth=C.depth ∧
      Replay (d*(7*r+6)) (physical (frame (C.copy d) z) (2*r+1))
        (physical (frame N z) (2*r+1)) := by
  obtain ⟨N,a,w,e,_,run⟩ := descend_copies_with_stem z d C adj h
  exact ⟨N,a,w,e,run⟩

end LogicUnity.CrossRepo.WideNativePortRecallDescent

#print axioms LogicUnity.CrossRepo.WideNativePortRecallDescent.descend_copies
