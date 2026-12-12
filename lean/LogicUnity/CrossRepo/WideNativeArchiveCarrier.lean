import LogicUnity.CrossRepo.WideNativeThirdPort

/-! The genuine limit returned by the oldest companion now
opens repeated native archive carriers. The rightmost
carrier has a shifted third head port and an actual
predecessor witness at that port. -/
namespace LogicUnity.CrossRepo.WideNativeArchiveCarrier

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideNativeArchiveWord WideNativeThirdPort WideCompletionWord
open LogicUnity.CrossRepo.WideFirstHistory
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)
open LogicUnity.CrossRepo.WideAlternatingSeam (predecessor_append)

def lead (s t p u v w : ℕ) : Row×ℕ := ([s,t,t+1,p,u,v,w,w+1],4)

structure Carrier (n : ℕ) where
  before : Pat
  s : ℕ
  t : ℕ
  p : ℕ
  u : ℕ
  v : ℕ
  port : ℕ
  word : List ℕ
  s_t : s<t
  t_p : t+1<p
  p_u : p<u
  u_v : u<v
  v_port : v<port
  addr : before.length+1=port
  stable : Stable before
  base_in : base<+:before
  depth : ℕ
  history : FirstHistory before u v depth

def Carrier.band {n : ℕ} (C : Carrier n) : Pat :=
  [lead C.s C.t C.p C.u C.v C.port]++tape3 C.u C.v C.port (C.port+1) n C.word

def Carrier.finish {n : ℕ} (C : Carrier n) : ℕ :=
  C.port+1+span n C.word

def Carrier.pattern {n : ℕ} (C : Carrier n) : Pat :=
  (C.before++C.band)++[nodeRow C.port C.finish]

theorem Carrier.band_length {n : ℕ} (C : Carrier n) :
    C.band.length=1+span n C.word := by simp [Carrier.band,tape3_length,Nat.add_comm]

theorem Carrier.band_pos {n : ℕ} (C : Carrier n) : 0<C.band.length := by
  rw [C.band_length]
  omega

theorem Carrier.band_bound {n : ℕ} (C : Carrier n) :
    ∀ r∈C.band,∀ x∈r.1,x≤C.port+C.band.length := by
  intro r hr x hx
  rw [C.band_length]
  simp only [Carrier.band,List.mem_append,List.mem_singleton] at hr
  rcases hr with rfl|old
  · have st := C.s_t
    have tp := C.t_p
    have pu := C.p_u
    have uv := C.u_v
    have vp := C.v_port
    simp only [lead,List.mem_cons,List.not_mem_nil,or_false] at hx
    omega
  · exact (tape3_entries C.u_v C.v_port (Nat.lt_succ_self _) _ r old x hx).trans (by omega)

theorem Carrier.pred {n : ℕ} (C : Carrier n) (D : Pat) :
    completionPredecessor ((C.before++[lead C.s C.t C.p C.u C.v C.port])++D) C.port=C.v := by
  unfold completionPredecessor
  have pos := C.addr
  rw [List.append_assoc C.before,List.getD_append_right _ _ _ _ (by omega),show C.port-1-C.before.length=0 by omega]
  rfl

theorem Carrier.local {n : ℕ} (C : Carrier n) :
    ∀ r∈C.band,suitable r.1=true → Local (C.before++C.band) r := by
  intro r hr fit
  simp only [Carrier.band,List.mem_append,List.mem_singleton] at hr
  rcases hr with rfl|old
  · simp [lead,suitable] at fit
  · obtain ⟨j,l,rfl⟩ := tape3_roots _ _ _ _ _ _ r old fit
    change C.port≤C.v ∨ (C.port-1<(C.before++C.band).length ∧
      completionPredecessor (C.before++C.band) C.port≤C.v)
    unfold Carrier.band
    rw [←List.append_assoc,C.pred]
    have h := C.addr
    exact Or.inr ⟨by simp only [List.length_append,List.length_singleton]; omega,le_rfl⟩

def Carrier.layout {n : ℕ} (C : Carrier n) : Layout :=
  suffixLayout C.port C.band C.band_pos C.band_bound

theorem Carrier.shift_lead {n : ℕ} (C : Carrier n) (d : ℕ) :
    mapRow (sh C.port d) (lead C.s C.t C.p C.u C.v C.port)=
      lead C.s C.t C.p C.u C.v (C.port+d) := by
  have st := C.s_t
  have tp := C.t_p
  have pu := C.p_u
  have uv := C.u_v
  have vp := C.v_port
  have fix (x : ℕ) (hx : x<C.port) : sh C.port d x=x := if_pos hx
  have high (x : ℕ) (hx : C.port≤x) : sh C.port d x=x+d := if_neg (not_lt.mpr hx)
  simp only [mapRow,lead,List.map_cons,List.map_nil,fix C.s (by omega),fix C.t (by omega),
    fix (C.t+1) (by omega),fix C.p (by omega),fix C.u (by omega),fix C.v vp,
    high _ le_rfl,high (C.port+1) (by omega)]
  rw [show C.port+1+d=C.port+d+1 by omega]

theorem Carrier.stableBlocks {n : ℕ} (C : Carrier n) :
    ∀ j, Stable (C.before++C.layout.blocks C.port j) := by
  intro j
  induction j with
  | zero => simpa only [Layout.blocks,List.append_nil] using C.stable
  | succ j ih =>
    let D := C.layout.blocks C.port j
    have len : D.length=C.layout.width*j := C.layout.blocks_len le_rfl j
    rw [Layout.blocks,←List.append_assoc]
    apply stable_append_local ih
    intro r hr hs
    change r∈C.band.map (mapRow (sh C.port (C.port+C.layout.width*j-C.port))) at hr
    rw [show C.port+C.layout.width*j-C.port=D.length by rw [len,Nat.add_sub_cancel_left]] at hr
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp hr
    have he := local_shift (D:=D) C.addr (C.local s mem (by simpa [mapRow,suitable] using hs))
    change Local ((C.before++D)++C.band.map
      (mapRow (sh C.port (C.port+C.layout.width*j-C.port)))) _
    rwa [show C.port+C.layout.width*j-C.port=D.length by rw [len,Nat.add_sub_cancel_left]]

def Carrier.copy {n : ℕ} (C : Carrier n) (d : ℕ) : Carrier n where
  before := C.before++C.layout.blocks C.port d
  s := C.s
  t := C.t
  p := C.p
  u := C.u
  v := C.v
  port := C.port+C.layout.width*d
  word := C.word
  s_t := C.s_t
  t_p := C.t_p
  p_u := C.p_u
  u_v := C.u_v
  v_port := C.v_port.trans_le (by omega)
  addr := by
    have h := C.addr
    rw [List.length_append,C.layout.blocks_len (a:=C.port) (by rfl) d]
    omega
  stable := C.stableBlocks d
  base_in := C.base_in.trans (List.prefix_append ..)
  depth := C.depth
  history := C.history.extend (List.prefix_append ..)

theorem Carrier.band_shift {n : ℕ} (C : Carrier n) (d : ℕ) :
    C.band.map (mapRow (sh C.port (C.layout.width*d)))=(C.copy d).band := by
  unfold Carrier.band
  rw [List.map_append,List.map_singleton,C.shift_lead,
    tape3_shift C.u_v C.v_port (by omega)]
  have e : C.port+1+C.layout.width*d=C.port+C.layout.width*d+1 := by omega
  rw [e]
  rfl

theorem Carrier.copy_snoc {n : ℕ} (C : Carrier n) (d : ℕ) :
    C.before++C.layout.blocks C.port (d+1)=(C.copy d).before++(C.copy d).band := by
  rw [Layout.blocks,←List.append_assoc]
  change (C.copy d).before++C.band.map (mapRow (sh C.port (C.port+C.layout.width*d-C.port)))=_
  rw [Nat.add_sub_cancel_left,C.band_shift]

theorem Carrier.opens {n : ℕ} (C : Carrier n) (m : ℕ) :
    let d := 2^(m+1)-1
    E C.pattern (m+1)=some ((C.copy d).before++(C.copy d).band) := by
  let d := 2^(m+1)-1
  have baseL : 2≤C.before.length := C.base_in.length_le
  have hi := C.addr
  have e := E_suffix C.addr (show 3≤C.port by omega) C.band_pos C.band_bound C.finish (m+1)
  have count : d+1=2^(m+1) := by dsimp [d]; have := Nat.two_pow_pos (m+1); omega
  change E C.pattern (m+1)=some (C.before++C.layout.blocks C.port (2^(m+1))) at e
  rwa [←count,C.copy_snoc] at e

theorem Carrier.port_strict {n : ℕ} (C : Carrier n) (m : ℕ) :
    C.port<(C.copy (2^(m+1)-1)).port := by
  have w : 0<C.layout.width := C.band_pos
  have ht : 0<2^(m+1)-1 := by
    rw [pow_succ]
    have := Nat.two_pow_pos m
    omega
  change C.port<C.port+C.layout.width*(2^(m+1)-1)
  exact Nat.lt_add_of_pos_right (Nat.mul_pos w ht)

theorem Carrier.last_body {n : ℕ} (C : Carrier n) (z : List ℕ) (h : C.word=z++[0]) :
    C.band=([lead C.s C.t C.p C.u C.v C.port]++tape3 C.u C.v C.port (C.port+1) n z)++
      body3 C.u C.v C.port (C.port+1+span n z) n := by
  unfold Carrier.band
  rw [h,tape3_append]
  simp [tape3,word3,x3,List.append_assoc]

end LogicUnity.CrossRepo.WideNativeArchiveCarrier

#print axioms LogicUnity.CrossRepo.WideNativeArchiveCarrier.Carrier.opens
#print axioms LogicUnity.CrossRepo.WideNativeArchiveCarrier.Carrier.port_strict
