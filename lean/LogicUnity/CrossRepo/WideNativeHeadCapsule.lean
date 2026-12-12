import LogicUnity.CrossRepo.WideNativeHeadFan

/-! Every actual empty-carrier child makes at least one
short recall. The last recall copies just one earlier
lead, and leaves a two-slot capsule at the new head.
This is more restrictive than an arbitrary traced head. -/
namespace LogicUnity.CrossRepo.WideNativeHeadCapsule

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeEmptyLead WideNativeShortRecall
open LogicUnity.CrossRepo.WideNativeEmptyDescent
open LogicUnity.CrossRepo.WideNativePortRecallDescent (copy_zero)
open LogicUnity.CrossRepo.WideNativePortBottomSource (firstRow3)
open LogicUnity.CrossRepo.WideNormalizationTrace
open LogicUnity.CrossRepo.WideWarmExit WideWarmRibbon

structure Capsule {n : ℕ} (N : Carrier n) (h : ℕ) where
  prev : Carrier n
  adj : prev.port=prev.v+1
  blank : prev.word=[]
  trace : LeadTrace prev.before prev.s prev.t prev.p h
  image : ShortImage prev 1 N
  depth_eq : N.depth=prev.depth

theorem Capsule.middle_port {n h : ℕ} {N : Carrier n} (S : Capsule N h) :
    (S.prev.copy 1).port=S.prev.v+2 := by
  have one : S.prev.layout.width=1 := by
    change S.prev.band.length=1
    rw [Carrier.band_length,S.blank]
    rfl
  change S.prev.port+S.prev.layout.width*1=S.prev.v+2
  rw [one,S.adj]

theorem Capsule.before_eq {n h : ℕ} {N : Carrier n} (S : Capsule N h) :
    N.before=(S.prev.before++[lead S.prev.s S.prev.t S.prev.p S.prev.u S.prev.v S.prev.port])++
      [firstRow S.image.s S.image.t S.prev.v (S.prev.v+2)] := by
  have blank : S.prev.band=[lead S.prev.s S.prev.t S.prev.p S.prev.u S.prev.v S.prev.port] := by
    simp [Carrier.band,S.blank,WideNativeThirdPort.tape3]
  have one : (S.prev.copy 1).before=S.prev.before++S.prev.band := by
    have h := S.prev.copy_snoc 0
    rw [copy_zero] at h
    exact h
  rw [S.image.before_eq,one,S.middle_port,blank]
  rfl

theorem Capsule.anchors {n h : ℕ} {N : Carrier n} (S : Capsule N h) :
    N.u=S.prev.v ∧ N.v=S.prev.v+2 :=
  ⟨S.image.u_eq,S.image.v_eq.trans S.middle_port⟩

theorem loop_image {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (d : ℕ)
    (empty : C.word=[]) {h : ℕ} (H : LeadTrace C.before C.s C.t C.p h) :
    ∃ N : Carrier n,N.port=N.v+1 ∧ N.word=[] ∧ N.depth=C.depth ∧
      LeadTrace N.before N.s N.t N.p h ∧ Nonempty (ShortImage C (d+1) N) ∧
      Replay (h+2) (shortState (C.copy (d+1))) (shortState (N.copy d)) := by
  obtain ⟨N,a,w,e,trace,image,run⟩ := short_recall_with_image C adj (d+1) H
  have noneN := w.trans empty
  rw [N.copy_snoc] at run
  let U := N.copy d
  have en : U.word=[] := noneN
  rw [show (N.copy d).band=[lead U.s U.t U.p U.u U.v U.port] by
    change U.band=_
    simp [Carrier.band,en,WideNativeThirdPort.tape3]] at run
  have ret := lead_to_short (trace.extend (List.prefix_append N.before (N.layout.blocks N.port d)))
    U.u U.v U.port U.stable U.base_in
  have total := run.append ret
  rw [show 1+(h+1)=h+2 by omega] at total
  exact ⟨N,a,noneN,e,trace,image,total⟩

theorem descent_capsule {n h : ℕ} :
    ∀ d (C : Carrier n),C.port=C.v+1→C.word=[]→LeadTrace C.before C.s C.t C.p h →
      ∃ N : Carrier n,N.port=N.v+1 ∧ N.word=[] ∧ N.depth=C.depth ∧
        LeadTrace N.before N.s N.t N.p h ∧ Nonempty (Capsule N h) ∧
        Replay ((d+1)*(h+2)) (shortState (C.copy (d+1))) (shortState N)
  | 0,C,a,w,H => by
    obtain ⟨U,b,e,l,t,⟨image⟩,first⟩ := loop_image C a 0 w H
    rw [copy_zero] at first
    exact ⟨U,b,e,l,t,⟨⟨C,a,w,H,image,l⟩⟩,by simpa only [Nat.zero_add,Nat.one_mul] using first⟩
  | d+1,C,a,w,H => by
    obtain ⟨U,b,e,l,t,_,first⟩ := loop_image C a (d+1) w H
    obtain ⟨N,c,g,l',t',cap,rest⟩ := descent_capsule d U b e t
    refine ⟨N,c,g,l'.trans l,t',cap,?_⟩
    rw [show (d+1+1)*(h+2)=(h+2)+(d+1)*(h+2) by rw [Nat.succ_mul,Nat.add_comm]]
    exact first.append rest

theorem empty_to_capsule {n h : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (empty : C.word=[])
    (H : LeadTrace C.before C.s C.t C.p h) (m : ℕ) :
    ∃ N : Carrier n,N.port=N.v+1 ∧ N.word=[] ∧ N.depth=C.depth ∧
      LeadTrace N.before N.s N.t N.p h ∧ Nonempty (Capsule N h) ∧
      ∃ Q,E C.pattern (m+1)=some Q ∧
        Replay (h+1+WideNativePortWarmLanding.copies m*(h+2)+(C.depth+1)) Q (headLimit N) := by
  let q := WideNativePortWarmLanding.copies m
  have pos : 0<q := by
    unfold q WideNativePortWarmLanding.copies
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  obtain ⟨d,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  obtain ⟨Q,eq,first⟩ := empty_child C empty H m
  change Replay (h+1) Q (shortState (C.copy q)) at first
  rw [e] at first
  obtain ⟨N,a,w,dep,trace,cap,rest⟩ := descent_capsule (h:=h) d C adj empty H
  have finish : Replay (C.depth+1) (shortState N) (headLimit N) := by
    unfold shortState headLimit
    rw [a,←dep]
    exact short_finish N.history N.stable N.base_in
  have all := (first.append rest).append finish
  have ee : q=d+1 := e
  rw [←ee] at all
  exact ⟨N,a,w,dep,trace,cap,Q,eq,all⟩

end LogicUnity.CrossRepo.WideNativeHeadCapsule

#print axioms LogicUnity.CrossRepo.WideNativeHeadCapsule.empty_to_capsule
