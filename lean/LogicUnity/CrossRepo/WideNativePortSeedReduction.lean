import LogicUnity.CrossRepo.WideNativePortReduction

/-! The wide seed's native exits enter the checked carrier
reduction. Thus empty adjacent carriers are a sufficient
remaining target for this seed, not an assertion of their
ranks or of general I-1. -/
namespace LogicUnity.CrossRepo.WideNativePortSeedReduction

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeCompanionExit WideNativeCompanionSource WideNativeCompanionReplay
open LogicUnity.CrossRepo.WideNativeWarmReduce WideArchiveStore WideReadChart
open LogicUnity.CrossRepo.WideNativeCarrierLink WideNativeArchiveCarrier
open LogicUnity.CrossRepo.WideNativePortReduction
open LogicUnity.CrossRepo.WideHeaderTicket WideHeaderTicketMove WideHeaderMachine
open LogicUnity.CrossRepo.WideHeaderRequest (hook)
open LogicUnity.CrossRepo.WideNormalizationTrace RawMacroLeaves RawNumericLeaves

theorem leaf_entry {P : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (R : Returned C N i) (m : ℕ)
    (l : Leaves (grammar (N.index/2) (baseTag (actualBase R))) (launch (actualBase R) m).state) :
    ∃ K : Carrier N.index,K.port=K.v+1 ∧ ∃ k,Replay k l.1 K.pattern := by
  obtain ⟨D,eq,kept⟩ := retained_native R m l
  obtain ⟨S⟩ := source_exists C N i R kept
  have baseQ := (returned_base R).trans kept
  have late : C.site+2<D.a := by
    have h := D.prior
    have e : (baseTag (actualBase R)).v=C.site :=
      congrArg Tag.v (actualBase_tag R)
    change (baseTag (actualBase R)).v+2<D.a at h
    rwa [e] at h
  let K := carrier S D.addr D.stable baseQ D.first late
  have h := complete S D.addr D.first D.stable baseQ
  have shape : (packed D).pattern=
      D.prefixRows++[hook C.anchor C.site ((cold C N i.1 i.2.1 i.2.2).owner+1) D.a D.c] := by
    change (fun x : Tag=>D.prefixRows++[hook x.u x.v x.stop D.a D.c]) (baseTag (actualBase R))=_
    exact congrArg (fun x : Tag=>D.prefixRows++[hook x.u x.v x.stop D.a D.c]) (actualBase_tag R)
  rw [←carrier_pattern S D.addr D.stable baseQ D.first late] at h
  rw [eq,shape]
  exact ⟨K,rfl,_,h.1⟩

theorem odd_carrier_rank {n : ℕ} (C : Carrier n) (odd : ∃ r,n=2*r+1) (adj : C.port=C.v+1)
    (empty : ∀ r (K : Carrier (2*r+1)),K.port=K.v+1→K.word=[]→Ranked K.pattern) :
    Ranked C.pattern := by
  obtain ⟨r,eq⟩ := odd
  subst n
  exact ((ranks_iff_empty r).mpr (empty r)) C adj

theorem seed_of_empty_carriers
    (empty : ∀ r (K : Carrier (2*r+1)),K.port=K.v+1→K.word=[]→Ranked K.pattern) :
    Ranked LogicUnity.CrossRepo.WideCompletionWord.seed := by
  have all (i : AllNativeCompanions) : Ranked i.2.2.1 := by
    let L := leafTerminal i.1.1
    let R := warm L.chart L.native i.1.2
    obtain ⟨K,adj,k,run⟩ := leaf_entry R i.2.1 i.2.2
    exact replay_ranked run (odd_carrier_rank K L.native.oddIndex adj empty)
  exact ⟨_,seed_native_companion_numeric.mpr ⟨all,rfl⟩⟩

end LogicUnity.CrossRepo.WideNativePortSeedReduction

#print axioms LogicUnity.CrossRepo.WideNativePortSeedReduction.seed_of_empty_carriers
