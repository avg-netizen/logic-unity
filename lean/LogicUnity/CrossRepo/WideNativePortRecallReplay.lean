import LogicUnity.CrossRepo.WideNativePortRecallCopy

/-! The wide recall is a strict decrement of the active
archive-copy index, not a decrease of row address or length.
It reads the blocks strictly before the active one and opens
the last of those earlier blocks at its newly relocated head. -/
namespace LogicUnity.CrossRepo.WideNativePortRecallReplay

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideNativeThirdPort WideNativeArchiveCarrier
open LogicUnity.CrossRepo.WideNativePortBottomSource (firstRow3)
open LogicUnity.CrossRepo.WideNativePortRecallCopy
open LogicUnity.CrossRepo.WideWarmExit WideNormalizationTrace WideFirstHistory

theorem width_same {n : ℕ} {C : Carrier n} {Q : Pat} {a c : ℕ}
    (B : LiftRoot C Q a c) (keep : C.before<+:Q) (st : Stable Q)
    (later : C.u<a) (order : a<c) (addr : Q.length+1=c) :
    (transplanted B keep st later order addr).layout.width=C.layout.width := by
  change (transplanted B keep st later order addr).band.length=C.band.length
  rw [Carrier.band_length,Carrier.band_length]
  rfl

theorem band_map {n : ℕ} {C : Carrier n} {Q : Pat} {a c : ℕ}
    (B : LiftRoot C Q a c) (keep : C.before<+:Q) (st : Stable Q)
    (later : C.u<a) (order : a<c) (addr : Q.length+1=c) (adj : C.port=C.v+1) (d : ℕ) :
    let N := transplanted B keep st later order addr
    (C.copy d).band.map (mapRow (forward C.u C.v a c))=(N.copy d).band := by
  let N := transplanted B keep st later order addr
  let X := C.copy d
  let Y := N.copy d
  let f := forward C.u C.v a c
  have w_eq : N.layout.width=C.layout.width := width_same B keep st later order addr
  have aff (i : ℕ) : f (X.port+i)=Y.port+i := by
    change f (C.port+C.layout.width*d+i)=c+1+N.layout.width*d+i
    rw [w_eq,adj,show C.v+1+C.layout.width*d+i=C.v+(1+C.layout.width*d+i) by omega]
    rw [show f (C.v+(1+C.layout.width*d+i))=c+(1+C.layout.width*d+i) from f_aff C.u_v _]
    omega
  have fu : f X.u=Y.u := f_u _ _ _ _
  have fv : f X.v=Y.v := f_v C.u_v
  have f3 : f X.port=Y.port := by simpa only [Nat.add_zero] using aff 0
  have af (i : ℕ) : f (X.port+1+i)=Y.port+1+i := by
    simpa only [Nat.add_assoc] using aff (1+i)
  have fs := C.s_t
  have ft := C.t_p
  have fp := C.p_u
  have fix (x : ℕ) (h : x<C.u) : f x=x := if_pos h
  have head_eq : mapRow f (lead X.s X.t X.p X.u X.v X.port)=lead Y.s Y.t Y.p Y.u Y.v Y.port := by
    change mapRow f (lead C.s C.t C.p X.u X.v X.port)=lead C.s C.t C.p Y.u Y.v Y.port
    simp only [lead,mapRow,List.map_cons,List.map_nil,fix C.s (by omega),fix C.t (by omega),
      fix (C.t+1) (by omega),fix C.p fp,fu,fv,f3,aff 1]
  change X.band.map (mapRow f)=Y.band
  unfold Carrier.band
  rw [List.map_append,List.map_singleton,head_eq,tape3_map fu fv f3 _ af]
  rfl

theorem blocks_snoc {n : ℕ} (C : Carrier n) (j : ℕ) :
    C.layout.blocks C.port (j+1)=C.layout.blocks C.port j++(C.copy j).band := by
  rw [Layout.blocks]
  change C.layout.blocks C.port j++C.band.map (mapRow (sh C.port (C.port+C.layout.width*j-C.port)))=_
  rw [Nat.add_sub_cancel_left,C.band_shift]

theorem blocks_map {n : ℕ} {C : Carrier n} {Q : Pat} {a c : ℕ}
    (B : LiftRoot C Q a c) (keep : C.before<+:Q) (st : Stable Q)
    (later : C.u<a) (order : a<c) (addr : Q.length+1=c) (adj : C.port=C.v+1) (d : ℕ) :
    let N := transplanted B keep st later order addr
    (C.layout.blocks C.port d).map (mapRow (forward C.u C.v a c))=N.layout.blocks N.port d := by
  let N := transplanted B keep st later order addr
  change (C.layout.blocks C.port d).map (mapRow (forward C.u C.v a c))=N.layout.blocks N.port d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [blocks_snoc,blocks_snoc,List.map_append,ih,band_map B keep st later order addr adj]

/-- The moving head may change. The older stem and all its
source rows are retained exactly. -/
structure StemExtends {n : ℕ} (C N : Carrier n) : Prop where
  retained : C.before<+:N.before
  s : N.s=C.s
  t : N.t=C.t
  p : N.p=C.p

theorem StemExtends.refl {n : ℕ} (C : Carrier n) : StemExtends C C :=
  ⟨List.prefix_rfl,rfl,rfl,rfl⟩

theorem StemExtends.trans {n : ℕ} {C D N : Carrier n}
    (h : StemExtends C D) (k : StemExtends D N) : StemExtends C N :=
  ⟨h.retained.trans k.retained,k.s.trans h.s,k.t.trans h.t,k.p.trans h.p⟩

theorem StemExtends.atCopy {n : ℕ} (C : Carrier n) (d : ℕ) : StemExtends C (C.copy d) :=
  ⟨List.prefix_append ..,rfl,rfl,rfl⟩

theorem recall_step_with_stem {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (d : ℕ)
    {Q : Pat} {a c : ℕ} (keep : (C.copy d).before<+:Q) (st : Stable Q)
    (later : C.u<a) (order : a<c) (addr : Q.length+1=c) :
    ∃ N : Carrier n, N.port=N.v+1 ∧ N.word=C.word ∧
      N.u=a ∧ N.v=c ∧ N.depth=C.depth ∧ StemExtends C N ∧
      Replay 1 (Q++[firstRow3 C.u C.v (C.copy d).port a c])
        (N.before++N.layout.blocks N.port d) := by
  have old : C.before<+:Q := (List.prefix_append ..).trans keep
  obtain ⟨B⟩ := roots_exist C old later order addr
  let N := transplanted B old st later order addr
  let tag := firstRow3 C.u C.v (C.copy d).port a c
  have big : Q.length≠1 := by
    have pos : 2≤Q.length := (C.base_in.trans old).length_le
    omega
  have copied_exact : copied (Q++[tag])=some (N.before++N.layout.blocks N.port d) := by
    have cp := read_copied C adj B d keep big
    dsimp only at cp
    rw [blocks_map B old st later order addr adj d] at cp
    exact cp
  have stable := N.stableBlocks d
  have mv : M (Q++[tag])=some (N.before++N.layout.blocks N.port d) := by
    apply M_of_triv copied_exact
    intro r hr hs
    simpa only [List.append_nil] using stable [] r hr hs
  have u0 : C.u≠0 := by have := C.history.addresses.1; omega
  have cs := case_of_copy big copied_exact
    (by simp [tag,firstRow3,u0]) (by simp [tag,firstRow3])
  exact ⟨N,rfl,rfl,rfl,rfl,rfl,⟨old.trans (List.prefix_append ..),rfl,rfl,rfl⟩,.transient cs mv (.done _)⟩

theorem recall_step {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (d : ℕ)
    {Q : Pat} {a c : ℕ} (keep : (C.copy d).before<+:Q) (st : Stable Q)
    (later : C.u<a) (order : a<c) (addr : Q.length+1=c) :
    ∃ N : Carrier n, N.port=N.v+1 ∧ N.word=C.word ∧
      N.u=a ∧ N.v=c ∧ N.depth=C.depth ∧
      Replay 1 (Q++[firstRow3 C.u C.v (C.copy d).port a c])
        (N.before++N.layout.blocks N.port d) := by
  obtain ⟨N,a,w,u,v,d,_,run⟩ := recall_step_with_stem C adj d keep st later order addr
  exact ⟨N,a,w,u,v,d,run⟩

end LogicUnity.CrossRepo.WideNativePortRecallReplay

#print axioms LogicUnity.CrossRepo.WideNativePortRecallReplay.recall_step
