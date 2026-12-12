import LogicUnity.CrossRepo.WideRenewalCarry

/-! One further actual E from a zero-X limit reopens the
archived warm chart. Despite the shifted parent, the old
native owner still provides its literal predecessor. -/
namespace LogicUnity.CrossRepo.WideRenewalReplay

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideXDrain WideRenewalCarry WideRenewedWarm
open LogicUnity.CrossRepo.WideWarmRun WideNormalizationTrace WideXEndpoints
open LogicUnity.CrossRepo.WideAlternatingSeam WideMixedLimit
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)

theorem Carried.preWarm_at {u v n : ℕ} {F : XFrame u v n} (R : Carried F) :
    F.owner+R.preWarm.length=R.site := by
  have h := F.start_at
  rw [R.tail,List.length_append,warmAt_length] at h
  have := R.tail_at
  omega

theorem Carried.preWarm_pred {u v n : ℕ} {F : XFrame u v n} (R : Carried F) :
    completionPredecessor (F.older++R.preWarm) F.owner=R.lowV+2 := by
  have plen : 0<R.preWarm.length := by
    exact List.length_pos_of_ne_nil R.pre_nonempty
  have idx : F.owner-1<(F.older++R.preWarm).length := by
    have := F.owner_at
    simp only [List.length_append]
    omega
  have pred := R.predecessor
  rw [R.tail,←List.append_assoc,predecessor_append _ _ idx] at pred
  exact pred

theorem Carried.preWarm_local {u v n : ℕ} {F : XFrame u v n} (R : Carried F) :
    ∀ r∈R.preWarm,suitable r.1=true → Local (F.older++R.preWarm) r := by
  intro r hr fit
  have hw : r∈F.window := by rw [R.tail]; exact List.mem_append_left _ hr
  obtain ⟨_,hi,lo⟩ := R.anchors r hw fit
  unfold Local
  change _ ∨ (r.1.getD r.2 0-1<(F.older++R.preWarm).length ∧
    completionPredecessor (F.older++R.preWarm) (r.1.getD r.2 0)≤r.1.getD (r.2-1) 0)
  rw [hi,lo,Carried.preWarm_pred R]
  have pos : 0<R.preWarm.length := List.length_pos_of_ne_nil R.pre_nonempty
  exact Or.inr ⟨by simp only [List.length_append]; have := F.owner_at; omega,le_rfl⟩

theorem XFrame.copy_all {u v n : ℕ} (F : XFrame u v n) (m : ℕ) :
    E F.pattern m=some (F.older++F.layout.blocks F.owner (2^m)) := by
  simpa only [XFrame.pattern,XFrame.prefixRows,XFrame.band,XFrame.layout,List.append_assoc] using
    E_suffix F.owner_at (by have := F.owner_lo; have := F.head_order; omega)
      F.bandPositive F.bandBound (F.start+n) m

/-- At a renewed terminal the incoming tape width has not
changed. Only its address placement and the predecessor
witness determine this early replay. -/
theorem Carried.reopen {u v : ℕ} {F : XFrame u v 0} (R : Carried F) (m : ℕ) :
    ∃ C : HeadSite R.words,
      C.u=R.lowU ∧ C.v=R.lowV ∧
      E F.pattern (m+1)=some C.pattern ∧
      Replay (2*R.words+1) C.pattern (C.final R.words) := by
  let q := 2^(m+1)-1
  let d := F.layout.width*q
  let D := F.layout.blocks F.owner q
  let U := F.older++D
  let f := sh F.owner d
  let P := U++R.preWarm.map (mapRow f)
  have dlen : D.length=d := F.layout.blocks_len le_rfl q
  have ud : U.length+1=F.owner+d := by
    have := F.owner_at
    simp only [U,List.length_append,dlen]
    omega
  have atP : P.length+1=R.site+d := by
    have := Carried.preWarm_at R
    simp only [P,List.length_append,List.length_map]
    omega
  have stU : Stable U := F.stableBlocks q
  have stP : Stable P := by
    apply stable_append_local stU
    intro r hr fit
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    have old := Carried.preWarm_local R s hs (by simpa [mapRow,suitable] using fit)
    have h := local_shift (D:=D) F.owner_at old
    rwa [dlen] at h
  have pred : completionPredecessor P (F.owner+d)=R.lowV+2 :=
    pred_lower_shift F.older U R.preWarm F.owner (R.lowV+2) d F.owner_at ud
      (by have := R.before; omega) R.before (Carried.preWarm_pred R)
  let C := initialAt P R.lowU R.lowV (F.owner+d) (R.site+d) R.words atP
    R.ordered (by have := R.before; omega) (Nat.add_lt_add_right R.parent_before _) stP pred
  have cnt : q+1=2^(m+1) := by dsimp [q]; have := Nat.two_pow_pos (m+1); omega
  have out := XFrame.copy_all F (m+1)
  rw [←cnt,Layout.blocks,←List.append_assoc] at out
  have read : F.layout.atRow (F.owner+d)=
      R.preWarm.map (mapRow f)++warmAt R.lowU R.lowV (F.owner+d) (R.site+d) R.words := by
    change (F.window++xRows u v F.owner F.start 0).map
      (mapRow (sh F.owner (F.owner+d-F.owner)))=_
    rw [xRows,List.append_nil,Nat.add_sub_cancel_left,R.tail,List.map_append,
      warmAt_shift _ _ _ _ _ _ _ R.ordered R.before le_rfl R.parent_before.le]
  change E F.pattern (m+1)=some (U++F.layout.atRow (F.owner+d)) at out
  rw [read,←List.append_assoc] at out
  refine ⟨C,rfl,rfl,?_,C.run _⟩
  change E F.pattern (m+1)=some ((initialAt P R.lowU R.lowV (F.owner+d) (R.site+d)
    R.words atP R.ordered _ _ stP pred).pattern)
  rw [initialAt_pattern]
  exact out

theorem actual_cold_next_reopens (m l : ℕ) (x : WideSiblingDrain.Choices (2^(l+1)))
    (j : ℕ) (y : WideSiblingDrain.Choices (2^(j+1)-1)) (z : ℕ) :
    ∃ (k : ℕ) (C : HeadSite k), E (coldNext m l x j y) (z+1)=some C.pattern ∧
      Replay (2*k+1) C.pattern (C.final k) := by
  obtain ⟨u,v,F,eq,⟨R⟩⟩ := actual_cold_carries m l x j y
  obtain ⟨C,_,_,E',run⟩ := Carried.reopen R z
  exact ⟨R.words,C,eq.symm ▸ E',run⟩

end LogicUnity.CrossRepo.WideRenewalReplay

#print axioms LogicUnity.CrossRepo.WideRenewalReplay.Carried.reopen
#print axioms LogicUnity.CrossRepo.WideRenewalReplay.actual_cold_next_reopens
