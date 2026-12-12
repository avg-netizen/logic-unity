import LogicUnity.CrossRepo.WideNativePortTailSource

/-! The earlier tape recalled by a warm terminal becomes
a new carrier at the fresh adjacent head. The first copied
root follows the certified first-row history to its limit. -/
namespace LogicUnity.CrossRepo.WideNativePortTailReplay

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeArchiveWord WideNativeThirdPort
open LogicUnity.CrossRepo.WideNativeCarrierTransfer (frame)
open LogicUnity.CrossRepo.WideNativeCompanionSource (rootRow)
open LogicUnity.CrossRepo.WideCompanionRootReturn (first_root_return)
open LogicUnity.CrossRepo.WideNativePortTailSource
open LogicUnity.CrossRepo.WideNativePortWarmLanding (Landing)
open LogicUnity.CrossRepo.WideHeaderRequest (hook rename affine map_hook hook_replay)
open LogicUnity.CrossRepo.WideFirstHistory WideWarmExit WideNormalizationTrace
open LogicUnity.CrossRepo.WideCleanupPair (stable_append_local)
open LogicUnity.CrossRepo.WideArchive (Slice)

def rebased {n : ℕ} (C : Carrier n) (z : List ℕ) {Q : Pat} {a c d : ℕ}
    (hist : FirstHistory Q a c d) (addr : Q.length=c) (st : Stable Q)
    (baseQ : base<+:Q) (later : C.u<a) : Carrier n where
  before := Q
  s := C.s
  t := C.t
  p := C.p
  u := a
  v := c
  port := c+1
  word := z
  s_t := C.s_t
  t_p := C.t_p
  p_u := C.p_u.trans later
  u_v := hist.addresses.2
  v_port := Nat.lt_succ_self _
  addr := by rw [addr]
  stable := st
  base_in := baseQ
  depth := d
  history := hist

theorem image {n : ℕ} (C : Carrier n) (adj : C.port=C.v+1) (z : List ℕ)
    {Q : Pat} {a c d : ℕ} (hist : FirstHistory Q a c d) (addr : Q.length=c)
    (st : Stable Q) (baseQ : base<+:Q) (later : C.u<a) :
    let N := rebased C z hist addr st baseQ later
    (source C z).rows.map (mapRow (rename C.u C.v a c))=N.band++[rootRow a c N.finish] := by
  let N := rebased C z hist addr st baseQ later
  let f := rename C.u C.v a c
  have uv := C.u_v
  have fu : f C.u=a := by simp [f,rename]
  have fv : f C.v=c := by
    simp [f,rename,show ¬C.v<C.u by omega,show C.v≠C.u by omega]
  have af (i : ℕ) : f (C.port+i)=N.port+i := by
    change rename C.u C.v a c (C.port+i)=c+1+i
    rw [adj,affine uv]
  have f1 : f C.port=c+1 := by simpa only [Nat.add_zero,N,rebased] using af 0
  have aff (i : ℕ) : f (C.port+1+i)=N.port+1+i := by
    simpa only [Nat.add_assoc] using af (1+i)
  have fj : f (frame C z).owner=N.finish := aff (span n z)
  have fj1 : f ((frame C z).owner+1)=N.finish+1 := by
    change f (C.port+1+span n z+1)=N.port+1+span n z+1
    simpa only [Nat.add_assoc] using aff (span n z+1)
  have leadEq : mapRow f (lead C.s C.t C.p C.u C.v C.port)=lead N.s N.t N.p N.u N.v N.port := by
    rw [adj]
    exact map_hook C.s_t C.t_p C.p_u uv
  change ((withWord C z).band++[rootRow C.u C.v (frame C z).owner]).map (mapRow f)=_
  unfold Carrier.band
  simp only [withWord,List.map_append,List.map_singleton]
  rw [leadEq,tape3_map fu fv f1 _ aff]
  have fLow : f (C.v+1)=c+1 := by rw [←adj]; exact f1
  simp only [rootRow,mapRow,List.map_cons,List.map_nil,fu,fv,fLow,fj,fj1]
  rfl

theorem replay {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ} (W : Landing C z)
    (adj : C.port=C.v+1) {Q : Pat} {a c d : ℕ}
    (hist : FirstHistory Q a c d) (addr : Q.length=c) (st : Stable Q)
    (keep : W.chart.older<+:Q) (later : C.u<a) :
    let N := rebased C z hist addr st (W.chart.base_in_older.trans keep) later
    Replay (d+2) (Q++[hook C.u C.v ((frame C z).owner+1) a c]) N.pattern := by
  let N := rebased C z hist addr st (W.chart.base_in_older.trans keep) later
  let R := rootRow a c N.finish
  let B := Q++N.band
  let S := source C z
  let f := rename C.u C.v a c
  have bigger : Q.length≠1 := by
    have : 2≤Q.length := N.base_in.length_le
    omega
  have bBig : B.length≠1 := by
    have low : 2≤Q.length := N.base_in.length_le
    dsimp only [B]; simp only [List.length_append]; omega
  have iv := image C adj z hist addr st (W.chart.base_in_older.trans keep) later
  have img : S.rows.map (mapRow f)=N.band++[R] := iv
  have localBand (r : Row×ℕ) (hr : r∈N.band) (fit : suitable r.1=true) : Local B r :=
    N.local r hr fit
  have stableB : Stable B := stable_append_local st localBand
  have rootLoc : Local (B++[R]) R := by
    change c+1≤c ∨ (c+1-1<(B++[R]).length ∧ completionPredecessor (B++[R]) (c+1)≤c)
    have p := N.pred (tape3 N.u N.v N.port (N.port+1) (2*r+1) N.word++[R])
    change completionPredecessor ((Q++[lead N.s N.t N.p N.u N.v N.port])++
      (tape3 N.u N.v N.port (N.port+1) (2*r+1) N.word++[R])) (c+1)=c at p
    have e : B++[R]=(Q++[lead N.s N.t N.p N.u N.v N.port])++
      (tape3 N.u N.v N.port (N.port+1) (2*r+1) N.word++[R]) := by simp [B,Carrier.band,List.append_assoc]
    rw [e,p]
    exact Or.inr ⟨by simp only [List.length_append,List.length_singleton]; omega,le_rfl⟩
  have localImg : ∀ x∈S.rows.map (mapRow f),suitable x.1=true→Local (Q++S.rows.map (mapRow f)) x := by
    rw [img,←List.append_assoc]
    intro x hx fit
    rcases List.mem_append.mp hx with band|root
    · exact local_append (localBand x band fit) [R]
    · obtain rfl := List.mem_singleton.mp root
      exact rootLoc
  have bigPort : C.v+1<(frame C z).owner+1 := by
    have h := (frame C z).wa
    change C.port<(frame C z).owner at h
    omega
  have call := hook_replay Q S C.u C.v ((frame C z).owner+1) a c C.u_v bigPort adj
    (source_stop C z) (source_present W adj keep) bigger (source_names C adj z) st localImg
  rw [img,←List.append_assoc] at call
  have retr := first_root_return (hist.extend (List.prefix_append Q N.band)) N.finish bBig stableB
  have all := call.append retr
  rw [show 1+(d+1)=d+2 by omega] at all
  exact all

end LogicUnity.CrossRepo.WideNativePortTailReplay

#print axioms LogicUnity.CrossRepo.WideNativePortTailReplay.replay
