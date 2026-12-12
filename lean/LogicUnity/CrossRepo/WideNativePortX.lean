import LogicUnity.CrossRepo.WideNativePortWarmLanding

/-! When the last archived word ends in a positive X count,
there is no preliminary warm sweep. The X row itself invokes
the same wide port recall; the active copy count decreases
until the third port becomes adjacent. -/
namespace LogicUnity.CrossRepo.WideNativePortX

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideNativeThirdPort WideNativeArchiveWord WideNativeArchiveCarrier
open LogicUnity.CrossRepo.WideNativeCarrierTransfer (frame preRows prefix_stable)
open LogicUnity.CrossRepo.WideNativeThirdTransfer (Frame)
open LogicUnity.CrossRepo.WideNativePortBottomSource (firstRow3)
open LogicUnity.CrossRepo.WideNativePortRecallReplay (StemExtends recall_step_with_stem)
open LogicUnity.CrossRepo.WideNativePortRecallDescent (copy_zero retained)
open LogicUnity.CrossRepo.WideNativePortWarmLanding (copies)
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)
open LogicUnity.CrossRepo.WideFirstHistory WideWarmExit WideNormalizationTrace

def owner {n : ℕ} (C : Carrier n) (z : List ℕ) : ℕ := (frame C z).owner

def start {n : ℕ} (C : Carrier n) (z : List ℕ) : ℕ := owner C z+3*n+4

def cut {n : ℕ} (C : Carrier n) (z : List ℕ) (k : ℕ) : Pat :=
  preRows C z++word3 C.u C.v C.port (owner C z) n k

def active {n : ℕ} (C : Carrier n) (z : List ℕ) (k : ℕ) : Pat :=
  cut C z k++[firstRow3 C.u C.v C.port (owner C z) (start C z+k)]

def drainLimit {n : ℕ} (C : Carrier n) (z : List ℕ) (k : ℕ) : Pat :=
  cut C z k++[nodeRow (owner C z) (start C z+k)]

theorem cut_at {n : ℕ} (C : Carrier n) (z : List ℕ) (k : ℕ) :
    (cut C z k).length+1=start C z+k := by
  have atF := (frame C z).addr
  change (preRows C z).length+1=owner C z at atF
  simp only [cut,start,word3,List.length_append,body3_length,x3_length]
  omega

theorem cut_keeps {n : ℕ} (C : Carrier n) (z : List ℕ) (k : ℕ) : C.before<+:cut C z k :=
  (retained C z).trans (List.prefix_append ..)

theorem cut_stable {n : ℕ} (C : Carrier n) (z : List ℕ) (k : ℕ) :
    Stable (cut C z k) := by
  unfold cut
  apply stable_append_local (prefix_stable C z)
  intro r hr fit
  rcases List.mem_append.mp hr with body|tail
  · obtain ⟨j,l,rfl⟩ := body3_roots _ _ _ _ _ r body fit
    change C.port≤C.v ∨ (C.port-1<(preRows C z++_).length ∧
      completionPredecessor (preRows C z++_) C.port≤C.v)
    have pred : completionPredecessor (preRows C z++word3 C.u C.v C.port (owner C z) n k) C.port=C.v := by
      unfold preRows
      rw [List.append_assoc (C.before++[lead C.s C.t C.p C.u C.v C.port]),C.pred]
    rw [pred]
    have atC := C.addr
    exact Or.inr ⟨by simp only [preRows,List.length_append,List.length_singleton]; omega,le_rfl⟩
  · rw [x3_even _ _ _ _ _ _ r tail] at fit
    cases fit

theorem physical_child {n : ℕ} (C : Carrier n) (z : List ℕ) (k d : ℕ)
    (h : C.word=z++[k+1]) :
    C.before++C.layout.blocks C.port (d+1)=active (C.copy d) z k := by
  let D := C.copy d
  rw [C.copy_snoc]
  have eq : D.word=z++[k+1] := h
  change D.before++D.band=active D z k
  rw [Carrier.band,eq,tape3_append]
  simp [tape3,word3,x3,active,cut,firstRow3,preRows,start,owner,frame,List.append_assoc]

theorem x_recall_decrease_with_stem {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1)
    (z : List ℕ) (k d : ℕ) (h : C.word=z++[k+1]) :
    ∃ N : Carrier n,N.port=N.v+1 ∧ N.word=C.word ∧ N.depth=C.depth ∧ StemExtends C N ∧
      Replay 1 (active (C.copy (d+1)) z k) (active (N.copy d) z k) := by
  let D := C.copy (d+1)
  have pre : D.before<+:cut D z k := cut_keeps D z k
  have later : C.u<owner D z := by
    have uv := D.u_v
    have vp := D.v_port
    have pos := (frame D z).wa
    exact uv.trans (vp.trans pos)
  have order : owner D z<start D z+k := by simp [start]; omega
  obtain ⟨N,adjN,wordN,uN,vN,depN,stem,run⟩ :=
    recall_step_with_stem C adj (d+1) pre (cut_stable D z k) later order (cut_at D z k)
  rw [physical_child N z k d (wordN.trans h)] at run
  exact ⟨N,adjN,wordN,depN,stem,run⟩

theorem x_descend_with_stem {n : ℕ} (z : List ℕ) (k : ℕ) :
    ∀ (d : ℕ) (C : Carrier n),C.port=C.v+1 → C.word=z++[k+1] →
      ∃ N : Carrier n,N.port=N.v+1 ∧ N.word=C.word ∧ N.depth=C.depth ∧ StemExtends C N ∧
        Replay d (active (C.copy d) z k) (active N z k)
  | 0,C,a,h => by
    rw [copy_zero]
    exact ⟨C,a,rfl,rfl,.refl _,.done _⟩
  | d+1,C,a,h => by
    obtain ⟨N,b,w,l,stem,step⟩ := x_recall_decrease_with_stem C a z k d h
    obtain ⟨T,c,w',l',stem',rest⟩ := x_descend_with_stem z k d N b (w.trans h)
    refine ⟨T,c,w'.trans w,l'.trans l,stem.trans stem',?_⟩
    simpa only [Nat.add_comm d 1] using step.append rest

theorem adjacent_x {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (z : List ℕ) (k : ℕ) :
    Replay (C.depth+1) (active C z k) (drainLimit C z k) := by
  have keep := cut_keeps C z k
  have big : (cut C z k).length≠1 := by
    have : 2≤(cut C z k).length := (C.base_in.trans keep).length_le
    omega
  have hist := C.history.extend keep
  have pos : 0<owner C z := by
    have := (frame C z).wa
    change C.port<owner C z at this
    omega
  have run := hist.first_return (owner C z) (start C z+k) pos big (cut_stable C z k)
  simpa only [active,adj,firstRow3,firstRow,WideWarmRibbon.X_head,drainLimit] using run

theorem child_x_with_stem {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (z : List ℕ) (k m : ℕ)
    (h : C.word=z++[k+1]) :
    ∃ U : Carrier n, U.port=U.v+1 ∧ U.word=C.word ∧ U.depth=C.depth ∧ StemExtends C U ∧
      ∃ Q,E C.pattern (m+1)=some Q ∧
        Replay (WideNativePortWarmLanding.copies m+C.depth+1) Q (drainLimit U z k) := by
  let d := WideNativePortWarmLanding.copies m
  have openEq := C.opens m
  change E C.pattern (m+1)=some ((C.copy d).before++(C.copy d).band) at openEq
  rw [←C.copy_snoc d,physical_child C z k d h] at openEq
  obtain ⟨U,adjU,wordU,dU,stem,replay⟩ := x_descend_with_stem z k d C adj h
  have finish := adjacent_x U adjU z k
  rw [dU] at finish
  refine ⟨U,adjU,wordU,dU,stem,_,openEq,?_⟩
  simpa only [Nat.add_assoc] using replay.append finish

theorem x_recall_decrease {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1)
    (z : List ℕ) (k d : ℕ) (h : C.word=z++[k+1]) :
    ∃ N : Carrier n,N.port=N.v+1 ∧ N.word=C.word ∧ N.depth=C.depth ∧
      Replay 1 (active (C.copy (d+1)) z k) (active (N.copy d) z k) := by
  obtain ⟨N,a,w,e,_,run⟩ := x_recall_decrease_with_stem C adj z k d h
  exact ⟨N,a,w,e,run⟩

theorem x_descend {n : ℕ} (z : List ℕ) (k d : ℕ) (C : Carrier n)
    (adj : C.port=C.v+1) (h : C.word=z++[k+1]) :
    ∃ N : Carrier n,N.port=N.v+1 ∧ N.word=C.word ∧ N.depth=C.depth ∧
      Replay d (active (C.copy d) z k) (active N z k) := by
  obtain ⟨N,a,w,e,_,run⟩ := x_descend_with_stem z k d C adj h
  exact ⟨N,a,w,e,run⟩

theorem child_x {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (z : List ℕ) (k m : ℕ)
    (h : C.word=z++[k+1]) :
    ∃ U : Carrier n, U.port=U.v+1 ∧ U.word=C.word ∧ U.depth=C.depth ∧
      ∃ Q,E C.pattern (m+1)=some Q ∧
        Replay (WideNativePortWarmLanding.copies m+C.depth+1) Q (drainLimit U z k) := by
  obtain ⟨N,a,w,e,_,Q,openEq,run⟩ := child_x_with_stem C adj z k m h
  exact ⟨N,a,w,e,Q,openEq,run⟩

end LogicUnity.CrossRepo.WideNativePortX

#print axioms LogicUnity.CrossRepo.WideNativePortX.x_descend
#print axioms LogicUnity.CrossRepo.WideNativePortX.child_x
