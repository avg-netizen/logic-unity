import LogicUnity.CrossRepo.WideNativePortRecallDescent
import LogicUnity.CrossRepo.WideBareWarmFan
import LogicUnity.CrossRepo.RawNumericLeaves

/-! A terminal zero-X body now gives an exact reduction
of the carrier's positive children to bare-warm charts.
The rank of those charts is intentionally not assumed. -/
namespace LogicUnity.CrossRepo.WideNativePortWarmLanding

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeThirdTransfer (Frame physical)
open LogicUnity.CrossRepo.WideNativeArchiveCarrier WideNativeArchiveWord
open LogicUnity.CrossRepo.WideNativeCarrierTransfer (frame)
open LogicUnity.CrossRepo.WideNativePortRecallDescent (retained open_last descend_copies rest_at)
open LogicUnity.CrossRepo.WideNativePortBottomReturn (rest returned native_port_bottom_detailed older_in_pre)
open LogicUnity.CrossRepo.WideNativePortBottomSource (firstRow3)
open LogicUnity.CrossRepo.WideNativePortBottomCopy (prior_even_pred)
open LogicUnity.CrossRepo.WideNativeBottomCopy (endAddress)
open LogicUnity.CrossRepo.WideNativeBottomSource (bareWarm)
open LogicUnity.CrossRepo.WideNativeEchoSource (echoLo echoHi)
open LogicUnity.CrossRepo.WideBareWarmFan WideFirstHistory WideWarmRibbon
open LogicUnity.CrossRepo.WideWarmExit WideNormalizationTrace RawNumericLeaves
open LogicUnity.CrossRepo.WideHeadCompletion (evens_length evens_unsuitable)
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)

structure Landing {r : ℕ} (C : Carrier (2*r+1)) (z : List ℕ) where
  prefixRows : Pat
  a : ℕ
  c : ℕ
  addr : prefixRows.length+1=c
  order : a<c
  earlier : (frame C z).older<+:prefixRows
  native_in : WideNativeMovedRun.preRows (frame C z) (2*r+1)<+:prefixRows
  anchor_after : echoHi (frame C z).owner (2*r+1)+1≤a
  stablePrefix : Stable prefixRows
  stable : Stable (rest (frame C z) prefixRows a c (2*r))

def Landing.older {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ} (W : Landing C z) : Pat :=
  W.prefixRows++evens [C.u,C.v,C.port] [(frame C z).owner+1,echoLo (frame C z).owner (2*r+1)] W.a W.c

def Landing.chart {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ}
    (W : Landing C z) : Chart (2*r) where
  older := W.older
  u := W.a
  v := W.c
  parent := W.c+2
  owner := W.c+3
  head_order := W.order
  parent_gap := by omega
  owner_gap := by omega
  owner_at := by
    have h := W.addr
    simp [Landing.older,evens_length]
    omega
  stable := stable_even_suffix W.stablePrefix (evens_unsuitable _ _ _ _ rfl)
  predecessor := by
    have h := prior_even_pred W.prefixRows [] C.u C.v C.port ((frame C z).owner+1)
      (echoLo (frame C z).owner (2*r+1)) W.a W.c W.addr
    simpa only [Landing.older,List.append_nil] using h
  base_in_older := C.base_in.trans ((retained C z).trans (W.earlier.trans (List.prefix_append ..)))

theorem adjacent_landing {r : ℕ} (C : Carrier (2*r+1)) (z : List ℕ) (adj : C.port=C.v+1) :
    ∃ W : Landing C z, Replay (7*r+C.depth+6) (physical (frame C z) (2*r+1)) W.chart.pattern := by
  let F := frame C z
  obtain ⟨P,a,c,run,st,old,len,ac,k,stP,after⟩ := native_port_bottom_detailed F r
  have earlier := (older_in_pre F (show 0<2*r+1 by omega)).trans k
  let W : Landing C z := ⟨P,a,c,len,ac,earlier,k,after,stP,st⟩
  let Q := rest F P a c (2*r)
  have keep : C.before<+:Q := (retained C z).trans old
  have big : Q.length≠1 := by
    have lower : 2≤Q.length := (C.base_in.trans keep).length_le
    omega
  have hist := C.history.extend keep
  have next := hist.first_return (c+3) (endAddress c (2*r)) (by omega) big st
  have eq : returned F P a c (2*r)=Q++[firstRow C.u C.v (c+3) (endAddress c (2*r))] := by
    unfold returned
    change Q++[firstRow3 C.u C.v C.port (c+3) (endAddress c (2*r))]=_
    rw [adj]
    rfl
  rw [←eq] at next
  have result := run.append next
  rw [show 7*r+5+(C.depth+1)=7*r+C.depth+6 by omega] at result
  refine ⟨W,?_⟩
  have eq' : W.chart.pattern=Q++[nodeRow (c+3) (endAddress c (2*r))] := by
    change Q++[nodeRow (c+3) (c+3+3*(2*r)+5)]=_
    rw [show c+3+3*(2*r)+5=endAddress c (2*r) by unfold endAddress; omega]
  rw [eq']
  exact result

theorem carrier_limit {n : ℕ} (C : Carrier n) : case C.pattern=.limit := by
  obtain ⟨D,e⟩ := C.base_in.trans (List.prefix_append C.before C.band)
  have nonzero : C.port≠0 := by have := C.v_port; omega
  unfold Carrier.pattern
  rw [←e,case_node]
  simp [nonzero]

abbrev copies (m : ℕ) := 2^(m+1)-1

structure ChildLanding {r : ℕ} (C : Carrier (2*r+1)) (m : ℕ) where
  child : Pat
  chart : Chart (2*r)
  opened : E C.pattern (m+1)=some child
  replay : Replay (copies m*(7*r+6)+(7*r+C.depth+6)) child chart.pattern

theorem child_landing {r : ℕ} (C : Carrier (2*r+1)) (adj : C.port=C.v+1)
    (z : List ℕ) (h : C.word=z++[0]) (m : ℕ) : Nonempty (ChildLanding C m) := by
  let d := copies m
  have openEq := C.opens m
  change E C.pattern (m+1)=some ((C.copy d).before++(C.copy d).band) at openEq
  have beforeEq := C.copy_snoc d
  rw [←beforeEq,open_last C z h] at openEq
  obtain ⟨N,nAdj,nWord,nD,run⟩ := descend_copies (r:=r) z d C adj h
  obtain ⟨W,finish⟩ := adjacent_landing N z nAdj
  rw [nD] at finish
  exact ⟨⟨_,W.chart,openEq,run.append finish⟩⟩

theorem zero_tail_numeric {r : ℕ} (C : Carrier (2*r+1)) (L : ∀ m,ChildLanding C m)
    {α : Ordinal.{0}} :
    HasRankRaw C.pattern α ↔
      ∃ f : ℕ→Ordinal.{0},(∀ m,HasRankRaw (L m).chart.pattern (f m)) ∧ α=⨆ m,f m := by
  exact limit_rank_iff_replay (carrier_limit C) (fun m=>(L m).opened) (fun m=>(L m).replay)

end LogicUnity.CrossRepo.WideNativePortWarmLanding

#print axioms LogicUnity.CrossRepo.WideNativePortWarmLanding.child_landing
#print axioms LogicUnity.CrossRepo.WideNativePortWarmLanding.zero_tail_numeric
