import LogicUnity.CrossRepo.WideCompanionRootReturn

/-! The oldest companion reopens precisely the archived
native tape. Its translated first root peels to a genuine
limit, so the next rank problem is on that archive. -/
namespace LogicUnity.CrossRepo.WideNativeCompanionReplay

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeCompanionCopy WideNativeCompanionSource WideCompanionRootReturn
open LogicUnity.CrossRepo.WideNativeCompanionExit WideNativeWarmReduce WideNativeColdCopy
open LogicUnity.CrossRepo.WideNativeBottomReturn WideNativeAlternating WideArchiveStore WideXDrain
open LogicUnity.CrossRepo.WideHeaderMachine WideHeaderTicket WideHeaderTicketMove WideHeaderRequest
open LogicUnity.CrossRepo.WideReadChart WideCompletionWord WideNormalizationTrace WideFirstHistory
open LogicUnity.CrossRepo.RawNumericLeaves

def nextLimit {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) (a c : ℕ) : Pat :=
  (Q++image B a c)++[nodeRow (c+1) (destination C.site (cold C N i.1 i.2.1 i.2.2).owner c)]

theorem complete {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) {a c d : ℕ}
    (len : Q.length=c) (hist : FirstHistory Q a c d) (st : Stable Q) (baseQ : base<+:Q) :
    let j := (cold C N i.1 i.2.1 i.2.2).owner
    Replay (d+2) (Q++[hook C.anchor C.site (j+1) a c]) (nextLimit B a c) ∧
      case (nextLimit B a c)=.limit ∧ Stable (nextLimit B a c).dropLast := by
  let j := (cold C N i.1 i.2.1 i.2.2).owner
  let R := Q++image B a c
  have qlen : 2≤Q.length := baseQ.length_le
  have large : Q.length≠1 := by omega
  have larger : R.length≠1 := by simp only [R,List.length_append]; omega
  have ft := hist.extend (List.prefix_append Q (image B a c))
  obtain ⟨first,ready⟩ := native_copy B a c len large st
  have rest := first_root_return ft (destination C.site j c) larger ready
  have all := first.append rest
  have lim : case (nextLimit B a c)=.limit := by
    obtain ⟨D,e⟩ := baseQ.trans (List.prefix_append Q (image B a c))
    unfold nextLimit
    rw [←e,case_node]
    simp
  refine ⟨?_,lim,?_⟩
  · rw [show 1+(d+1)=d+2 by omega] at all
    exact all
  · unfold nextLimit
    rw [List.dropLast_concat]
    exact ready

theorem returned_base {P : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (R : Returned C N i) : base<+:R.prefixRows := by
  let F := cold C N i.1 i.2.1 i.2.2
  obtain ⟨r,e⟩ := N.oddIndex
  have form := cold_eq C N i
  rw [e] at form
  have keep := older_retained F (k:=2*r) form
  rw [←e] at keep
  exact F.base_in_older.trans (keep.trans R.retained)

theorem actual_companion_replay {P : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (R : Returned C N i) (m : ℕ)
    (l : Leaves (grammar (N.index/2) (baseTag (actualBase R))) (launch (actualBase R) m).state) :
    ∃ (D : CallData (Book.root : Book (N.index/2) (baseTag (actualBase R)) (baseTag (actualBase R))))
      (S : ReadSource C N i D.prefixRows),
      Replay (D.d+2) l.1 (nextLimit S D.a D.c) ∧
      case (nextLimit S D.a D.c)=.limit ∧ Stable (nextLimit S D.a D.c).dropLast := by
  obtain ⟨D,eq,kept⟩ := retained_native R m l
  obtain ⟨source⟩ := source_exists C N i R kept
  have run := complete source D.addr D.first D.stable ((returned_base R).trans kept)
  have code : (packed D).pattern=
      D.prefixRows++[hook C.anchor C.site ((cold C N i.1 i.2.1 i.2.2).owner+1) D.a D.c] := by
    change (fun x : Tag=>D.prefixRows++[hook x.u x.v x.stop D.a D.c]) (baseTag (actualBase R))=_
    exact congrArg (fun x : Tag=>D.prefixRows++[hook x.u x.v x.stop D.a D.c]) (actualBase_tag R)
  rw [eq,code]
  exact ⟨D,source,run⟩

end LogicUnity.CrossRepo.WideNativeCompanionReplay

#print axioms LogicUnity.CrossRepo.WideNativeCompanionReplay.actual_companion_replay
