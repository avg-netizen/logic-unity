import LogicUnity.CrossRepo.WideNativeArchiveCarrier

/-! The actual oldest native return lands on the typed
carrier. Its nonempty last segment is a zero-X body.
Every positive expansion gives a genuinely shifted port. -/
namespace LogicUnity.CrossRepo.WideNativeCarrierLink

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeCompanionReplay WideNativeCompanionSource WideNativeCompanionCopy
open LogicUnity.CrossRepo.WideNativeWarmReduce WideNativeColdCopy WideReadChart WideArchiveStore
open LogicUnity.CrossRepo.WideNativeArchiveWord WideNativeThirdPort WideNativeArchiveCarrier
open LogicUnity.CrossRepo.WideHeaderRequest WideFirstHistory WideCompletionWord

theorem tape_last_zero {P : Pat} (C : Chart P) (N : Native C.source C.u C.v C.parent) (i : Args) :
    ∃ z,(actualTape C N i).tape=z++[0] := by
  let z := (drain _ _ (initial C N _) i.2.1).tape
  let q := 2^(i.2.2+1)-1
  have pos : 0<q := by unfold q; rw [pow_succ]; have := Nat.two_pow_pos i.2.2; omega
  obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  refine ⟨z++List.replicate j 0,?_⟩
  change z++List.replicate q 0=_
  rw [e,←replicate_snoc,List.append_assoc]

theorem tape_image {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) (a c : ℕ) :
    image B a c=[lead B.s B.t B.p a c (c+1)]++tape3 a c (c+1) (c+2) N.index (actualTape C N i).tape := by
  let f := rename C.anchor C.site a c
  have uv := C.siteAbove
  have own : f C.anchor=a := by simp [f,rename]
  have prev : f C.site=c := by simp [f,rename,show ¬C.site<C.anchor by omega,show C.site≠C.anchor by omega]
  have third : f (C.site+1)=c+1 := by simpa only [Nat.add_zero] using affine uv 0
  have aff (i : ℕ) : f (C.site+2+i)=c+2+i := by
    change rename C.anchor C.site a c (C.site+2+i)=c+2+i
    rw [show C.site+2+i=C.site+1+(1+i) by omega,affine uv]
    omega
  change [lead B.s B.t B.p a c (c+1)]++B.archive.tape.map (mapRow f)=_
  rw [actualTape_cut B,←tape3_eq,tape3_map own prev third _ aff]

def carrier {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) {a c d : ℕ} (addr : Q.length=c)
    (st : Stable Q) (baseQ : base<+:Q) (H : FirstHistory Q a c d)
    (ca : C.site+2<a) : Carrier N.index where
  before := Q
  s := B.s
  t := B.t
  p := B.p
  u := a
  v := c
  port := c+1
  word := (actualTape C N i).tape
  s_t := B.head_order
  t_p := B.cut_order
  p_u := by
    have h := B.older
    have e := C.siteAbove
    omega
  u_v := H.addresses.2
  v_port := Nat.lt_succ_self _
  addr := by rw [addr]
  stable := st
  base_in := baseQ
  depth := d
  history := H

theorem carrier_pattern {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) {a c d : ℕ} (addr : Q.length=c)
    (st : Stable Q) (baseQ : base<+:Q) (H : FirstHistory Q a c d) (ca : C.site+2<a) :
    (carrier B addr st baseQ H ca).pattern=nextLimit B a c := by
  let tape := actualTape C N i
  have owner := tape.owner_at
  rw [C.fixedAt] at owner
  have e : destination C.site (cold C N i.1 i.2.1 i.2.2).owner c=c+1+1+span N.index tape.tape := by
    unfold destination
    omega
  simp only [Carrier.pattern,Carrier.band,Carrier.finish,carrier,nextLimit,e,tape_image B a c,tape]

theorem carrier_open_last {n : ℕ} (C : Carrier n) (z : List ℕ) (h : C.word=z++[0]) (m : ℕ) :
    let D := C.copy (2^(m+1)-1)
    let P := (D.before++[lead D.s D.t D.p D.u D.v D.port])++tape3 D.u D.v D.port (D.port+1) n z
    let a := D.port+1+span n z
    E C.pattern (m+1)=some (P++body3 D.u D.v D.port a n) ∧ C.port<D.port := by
  let D := C.copy (2^(m+1)-1)
  have openAt := C.opens m
  have last := D.last_body z h
  change E C.pattern (m+1)=some (D.before++D.band) at openAt
  rw [last] at openAt
  exact ⟨by simpa only [List.append_assoc] using openAt,C.port_strict m⟩

end LogicUnity.CrossRepo.WideNativeCarrierLink

#print axioms LogicUnity.CrossRepo.WideNativeCarrierLink.carrier_pattern
#print axioms LogicUnity.CrossRepo.WideNativeCarrierLink.carrier_open_last
