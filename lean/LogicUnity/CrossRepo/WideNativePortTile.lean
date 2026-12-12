import LogicUnity.CrossRepo.WideNativePortWarmLanding
import LogicUnity.CrossRepo.WideNativeCompanionExit

/-! Reuse the checked warm-header grammar at an adjacent
native landing. Its terminal tag is the actual retained
native source, not an assumed rankable boundary atom. -/
namespace LogicUnity.CrossRepo.WideNativePortTile

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeArchiveCarrier
open LogicUnity.CrossRepo.WideNativeCarrierTransfer (frame)
open LogicUnity.CrossRepo.WideNativeThirdTransfer (Frame)
open LogicUnity.CrossRepo.WideNativeMovedEcho (cut_shape)
open LogicUnity.CrossRepo.WideNativeMovedRun (preRows)
open LogicUnity.CrossRepo.WideNativeEchoSource (echoLo echoHi)
open LogicUnity.CrossRepo.WideNativePortWarmLanding
open LogicUnity.CrossRepo.WideBareWarmFan WideBareWarmSource WideBareWarmAtom WideBareWarmTile
open LogicUnity.CrossRepo.WideHeaderTileView WideHeaderTicket WideHeaderTicketMove WideHeaderMachine
open LogicUnity.CrossRepo.WideNativeCompanionExit
open LogicUnity.CrossRepo.WideHeaderRequest (hook)
open LogicUnity.CrossRepo.WideFirstHistory WideWarmRibbon WideWarmExit WideCompletionWord
open LogicUnity.CrossRepo.WideHeadCompletion (evens_length evens_unsuitable)
open LogicUnity.CrossRepo.WideWarmPair (evens_extend_public)
open LogicUnity.CrossRepo.WideNativePortRecallDescent (retained)
open LogicUnity.CrossRepo.WideArchive (Slice)
open LogicUnity.CrossRepo.RawMacroLeaves RawNumericLeaves

theorem fault_exists (F : Frame) (k : ℕ) :
    Nonempty (Fault (preRows F (k+1)) F.u F.v (F.owner+1) (echoLo F.owner (k+1))) := by
  let n := k+1
  let R := WideNativeThirdTransfer.src F n
  have present := WideNativeThirdTransfer.present F n
  have p : WideNativeThirdTransfer.cut F n<+:preRows F n := by
    unfold preRows
    rw [cut_shape F (show 0<n by dsimp [n]; omega)]
    exact ((List.prefix_append ..).trans (List.prefix_append ..)).trans (List.prefix_append ..)
  have stop : F.owner+1+R.length=echoLo F.owner n := by
    simp [R,WideNativeThirdTransfer.src,repeatWord_length,echoLo]
    omega
  have hit : ∃ r∈R,F.owner∈r.1 := by
    let row := wideRequest (7+3*k)
    have mem : row∈repeatWord n := by
      unfold n
      rw [repeatWord_succ]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    let f := WideNativeThirdPort.at3 F.u F.v F.w F.owner
    refine ⟨mapRow f row,List.mem_map.mpr ⟨row,List.mem_append_right _ mem,rfl⟩,?_⟩
    change F.owner∈row.1.map f
    have h : f 3=F.owner := by simp [f,WideNativeThirdPort.at3]
    exact List.mem_map.mpr ⟨3,by simp [row,wideRequest],h⟩
  have va : F.v+1<F.owner := by have := F.vw; have := F.wa; omega
  exact ⟨⟨R,present.extend p,stop,F.owner,va,by omega,F.uv,hit⟩⟩

def atomPrefix {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ} (W : Landing C z) : Pat :=
  W.prefixRows++evens [C.u,C.v,C.port] [(frame C z).owner+1] W.a W.c

theorem old_upper {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ} (W : Landing C z) :
    C.v+2<W.a ∧ (frame C z).owner+1<echoLo (frame C z).owner (2*r+1) ∧
      echoLo (frame C z).owner (2*r+1)<W.a := by
  have a := W.anchor_after
  have wa := (frame C z).wa
  change C.port<(frame C z).owner at wa
  have vp := C.v_port
  unfold echoLo echoHi at *
  omega

theorem before_first {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ} (W : Landing C z)
    (adj : C.port=C.v+1) :
    (⟨W.c,[firstRow C.u C.v W.a W.c]⟩ : Slice).Present W.older := by
  let p := (frame C z).owner+1
  let H := echoLo (frame C z).owner (2*r+1)
  refine ⟨W.prefixRows,[evenHead [C.u,C.v,C.port] [p,H] W.a W.c 1,
    evenHead [C.u,C.v,C.port] [p,H] W.a W.c 2],W.addr,?_⟩
  simp [Landing.older,adj,p,H,evens,evenHead,firstRow,X_head,List.range_succ,List.range']

def stamp {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ} (W : Landing C z)
    (adj : C.port=C.v+1) : Stamp W.chart where
  atomPrefix := atomPrefix W
  s := C.u
  t := C.v
  p := (frame C z).owner+1
  h := echoLo (frame C z).owner (2*r+1)
  d := C.depth+1
  head_older := (old_upper W).1
  anchors := (old_upper W).2
  atom_order := C.u_v
  firstHistory := by
    have keep : C.before<+:W.older :=
      (retained C z).trans (W.earlier.trans (List.prefix_append ..))
    exact .shifted (C.history.extend keep) (old_upper W).1 W.order (before_first W adj)
  addr := by
    have a := W.addr
    change (atomPrefix W).length+1=W.c+2
    simp only [atomPrefix,List.length_append,evens_length,List.length_cons,List.length_nil]
    omega
  shape := by
    let p := (frame C z).owner+1
    let H := echoLo (frame C z).owner (2*r+1)
    change W.prefixRows++evens [C.u,C.v,C.port] [p,H] W.a W.c=
      (W.prefixRows++evens [C.u,C.v,C.port] [p] W.a W.c)++
        [atomAt C.u C.v p H W.a W.c (W.c+2)]
    rw [adj,show [p,H]=[p]++[H] by rfl,evens_extend_public,List.append_assoc]
    exact congrArg (fun x=>W.prefixRows++(evens [C.u,C.v,C.v+1] [p] W.a W.c++[x]))
      (atom_evenHead C.u C.v p H W.a W.c)
  base_owner := rfl

noncomputable def tile {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ}
    (W : Landing C z) (adj : C.port=C.v+1) : Tile (2*r) where
  chart := W.chart
  stamp := stamp W adj
  stableBefore := stable_even_suffix W.stablePrefix (evens_unsuitable _ _ _ _ rfl)
  baseBefore := C.base_in.trans ((retained C z).trans (W.earlier.trans (List.prefix_append ..)))
  fault := (Classical.choice (fault_exists (frame C z) (2*r))).extend
    (W.native_in.trans (List.prefix_append ..))

noncomputable def header {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ}
    (W : Landing C z) (adj : C.port=C.v+1) : HeaderBase (tile W adj) where
  beforeCompanion := W.prefixRows++[firstRow C.u C.v W.a W.c]
  s := C.u
  t := C.v
  readStop := (frame C z).owner+1
  head_order := C.u_v
  old_cut := by
    have vp := C.v_port
    have h := (frame C z).wa
    change C.port<(frame C z).owner at h
    change C.v+1<(frame C z).owner+1
    omega
  head_gap := (old_upper W).2.1.trans (old_upper W).2.2
  atV := by change (W.prefixRows++[_]).length+1=W.c+1; simp [W.addr]
  parent_eq := rfl
  shape := by
    simp [tile,stamp,atomPrefix,Landing.chart,adj,evens,evenHead,firstRow,X_head,hook,List.range_succ,
      List.range',List.append_assoc]

theorem header_tag {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ}
    (W : Landing C z) (adj : C.port=C.v+1) :
    baseTag (header W adj)=⟨C.u,C.v,(frame C z).owner+1⟩ := rfl

theorem warm_numeric {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ}
    (W : Landing C z) (adj : C.port=C.v+1) {α : Ordinal.{0}} :
    HasRankRaw W.chart.pattern α ↔
      (∀ i : WarmCalls (header W adj),Ranked i.2.1) ∧
        α=⨆ i : WarmCalls (header W adj),value i.2.1 :=
  launch_rank_numeric (header W adj)

end LogicUnity.CrossRepo.WideNativePortTile

#print axioms LogicUnity.CrossRepo.WideNativePortTile.warm_numeric
