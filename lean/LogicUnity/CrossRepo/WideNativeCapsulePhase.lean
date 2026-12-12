import LogicUnity.CrossRepo.WideHeadRowTrace

/-! The actual final two-slot capsule does not open an
arbitrary older window. Its next fan opens one first row,
one inherited lead, and a literal word of trailing first
rows. The older traces are retained in its prefix. -/
namespace LogicUnity.CrossRepo.WideNativeCapsulePhase

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeEmptyLead
open LogicUnity.CrossRepo.WideNativeEmptyDescent (headLimit)
open LogicUnity.CrossRepo.WideNativeHeadCapsule WideHeadRowTrace
open LogicUnity.CrossRepo.WideNativeHeadFan (replicas replicas_front replica_even first_fan)
open LogicUnity.CrossRepo.WideWarmExit WideNormalizationTrace
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.WideArchive (Slice)

structure Phase (h d : ℕ) where
  prefixRows : Pat
  a : ℕ
  j : ℕ
  s : ℕ
  t : ℕ
  g : ℕ
  l : ℕ
  p : ℕ
  old : 3<a
  ordered : a<j
  addr : prefixRows.length+1=j
  firstOrder : s<t
  firstBelow : t+2<a
  leadOrder : g<l
  leadCut : l+1<p
  leadBelow : p<a
  stable : Stable (prefixRows++[firstRow s t a j])
  baseFirst : base<+:(prefixRows++[firstRow s t a j])
  firstTrace : RowTrace (prefixRows++[firstRow s t a j]) s t d
  leadTrace : LeadTrace (prefixRows++[firstRow s t a j]) g l p h

def Phase.first {h d : ℕ} (F : Phase h d) : Row×ℕ := firstRow F.s F.t F.a F.j
def Phase.stem {h d : ℕ} (F : Phase h d) : Row×ℕ := lead F.g F.l F.p F.a F.j (F.j+1)
def Phase.firstPrefix {h d : ℕ} (F : Phase h d) : Pat := F.prefixRows++[F.first]
def Phase.band {h d : ℕ} (F : Phase h d) (q : ℕ) : Pat :=
  [F.first,F.stem]++replicas F.s F.t F.j (F.j+2) q
def Phase.pattern {h d : ℕ} (F : Phase h d) (q : ℕ) : Pat :=
  (F.prefixRows++F.band q)++[nodeRow F.j (F.j+2+q)]

theorem capsule_fan {n h : ℕ} {N : Carrier n} (adj : N.port=N.v+1)
    (S : Capsule N h) (m : ℕ) :
    ∃ (F : Phase h N.depth) (Q : Pat),E (headLimit N) (m+1)=some Q ∧
      Replay N.depth Q (F.pattern (WideNativePortWarmLanding.copies m)) := by
  let C := S.prev
  let U := S.image
  let q := WideNativePortWarmLanding.copies m
  have pos : 0<q := by
    unfold q WideNativePortWarmLanding.copies
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  have aEq : N.u=C.v := S.anchors.1
  have vEq : N.v=C.v+2 := S.anchors.2
  have newShape : N.before=(C.before++[lead C.s C.t C.p C.u C.v C.port])++
      [firstRow U.s U.t C.v (C.v+2)] := S.before_eq
  have newLen : N.before.length=C.v+2 := by
    have e := N.addr
    rw [adj,vEq] at e
    omega
  have CLen : C.before.length=C.v := by
    have e := C.addr
    have adjC : C.port=C.v+1 := S.adj
    rw [adjC] at e
    omega
  obtain ⟨A,B,atA,oldShape⟩ := U.source
  change A.length+1=C.v at atA
  change C.before=A++[firstRow U.s U.t C.u C.v]++B at oldShape
  have nil : B=[] := by
    apply List.length_eq_zero_iff.mp
    rw [oldShape,List.length_append,List.length_append,List.length_singleton] at CLen
    omega
  subst B
  rw [List.append_nil] at oldShape
  have rTrace := row_trace C.history U.source
  let F : Phase h N.depth := {
    prefixRows := A
    a := C.u
    j := C.v
    s := U.s
    t := U.t
    g := C.s
    l := C.t
    p := C.p
    old := C.history.addresses.1
    ordered := C.u_v
    addr := atA
    firstOrder := U.order
    firstBelow := U.below
    leadOrder := C.s_t
    leadCut := C.t_p
    leadBelow := C.p_u
    stable := oldShape ▸ C.stable
    baseFirst := oldShape ▸ C.base_in
    firstTrace := S.depth_eq.symm ▸ (oldShape ▸ rTrace)
    leadTrace := oldShape ▸ S.trace
  }
  have place : (C.before++[lead C.s C.t C.p C.u C.v C.port]).length+1=C.v+2 := by
    simp [CLen]
  have seen : (⟨C.v+2,[firstRow U.s U.t C.v (C.v+2)]⟩ : Slice).Present N.before :=
    ⟨C.before++[_],[],place,by simpa only [List.append_nil] using newShape⟩
  have far : U.t+2<C.v := U.below.trans C.u_v
  have gap : C.v<C.v+2 := by omega
  obtain ⟨openAt,addr⟩ := first_fan U.order far gap newLen seen m
  let P := N.before++replicas U.s U.t C.v (C.v+2+1) (q-1)
  have W : C.before<+:N.before := by
    rw [newShape]
    exact (List.prefix_append ..).trans (List.prefix_append ..)
  have keepP : C.before<+:P := W.trans (List.prefix_append ..)
  have rP := rTrace.extend keepP
  have baseP := C.base_in.trans keepP
  have stP : Stable P := stable_even_suffix N.stable (replica_even _ _ _ _ _)
  have mv := rP.peel C.v (C.v+2+q) (by have := C.u_v; omega) stP baseP
  rw [←S.depth_eq] at mv
  have e : P++[nodeRow C.v (C.v+2+q)]=F.pattern q := by
    have tail : [firstRow U.s U.t C.v (C.v+2)]++replicas U.s U.t C.v (C.v+2+1) (q-1)=
        replicas U.s U.t C.v (C.v+2) q := by
      have h := replicas_front U.s U.t C.v (C.v+2) (q-1)
      rw [show q-1+1=q by omega] at h
      exact h.symm
    dsimp only [P,Phase.pattern,Phase.band,Phase.first,Phase.stem,F]
    have adjC : C.port=C.v+1 := S.adj
    rw [newShape,oldShape,adjC,←tail]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [e] at mv
  have e0 : headLimit N=N.before++[nodeRow (C.v+2) (C.v+2+1)] := by rw [headLimit,adj,vEq]
  rw [←e0] at openAt
  exact ⟨F,_,openAt,mv⟩

end LogicUnity.CrossRepo.WideNativeCapsulePhase

#print axioms LogicUnity.CrossRepo.WideNativeCapsulePhase.capsule_fan
