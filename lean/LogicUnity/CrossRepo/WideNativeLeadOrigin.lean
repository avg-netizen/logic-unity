import LogicUnity.CrossRepo.WideNativeRootSource
import LogicUnity.CrossRepo.WideNativeEmptyDescent

/-! The general carrier interface allows arbitrary older
stems. The gates reached by the wide seed are stricter:
their stem is the literal companion row of an actual
head history, so the empty-lead peel applies. -/
namespace LogicUnity.CrossRepo.WideNativeLeadOrigin

open LogicUnity.CrossRepo.WideNativeRootSource

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeEmptyLead WideNativeArchiveCarrier
open LogicUnity.CrossRepo.WideHeadHistory WideWarmExit
open LogicUnity.CrossRepo.WideNativeCompanionExit WideNativeCompanionSource WideNativeCompanionReplay
open LogicUnity.CrossRepo.WideNativeWarmReduce WideArchiveStore WideReadChart
open LogicUnity.CrossRepo.WideNativeCarrierLink WideNativePortSeedReduction
open LogicUnity.CrossRepo.WideHeaderRequest (hook)
open LogicUnity.CrossRepo.WideHeaderTicket WideHeaderTicketMove WideHeaderMachine
open LogicUnity.CrossRepo.WideNormalizationTrace RawMacroLeaves RawNumericLeaves
open LogicUnity.CrossRepo.WideArchive (Slice)

theorem one_at {P : Pat} {i : ℕ} {r : Row×ℕ} (h : (⟨i,[r]⟩ : Slice).Present P) :
    P[i-1]?=some r := by
  obtain ⟨L,R,addr,e⟩ := h
  change L.length+1=i at addr
  change P=L++[r]++R at e
  rw [e,←addr,Nat.add_sub_cancel]
  simp [List.append_assoc]

theorem unique_one {P : Pat} {i : ℕ} {r s : Row×ℕ}
    (h : (⟨i,[r]⟩ : Slice).Present P) (k : (⟨i,[s]⟩ : Slice).Present P) :
    r=s := Option.some.inj ((one_at h).symm.trans (one_at k))

theorem hook_head_eq {s t p s' t' p' a c : ℕ}
    (h : hook s t p a c=hook s' t' p' a c) :
    s=s' ∧ t=t' ∧ p=p' := by
  simp only [hook,Prod.mk.injEq,List.cons.injEq,true_and,and_true] at h
  exact ⟨h.1,h.2.1,h.2.2.2⟩

theorem trace_at_hook {P Q : Pat} {u v d s t p : ℕ} (H : History P u v d) (keep : P<+:Q)
    (read : (⟨v+1,[hook s t p u v]⟩ : Slice).Present Q) :
    LeadTrace Q s t p d := by
  cases H with
  | native lo uv fst snd =>
    have nativeRow : (⟨v+1,[hook 0 1 3 u v]⟩ : Slice).Present Q := snd.extend keep
    obtain ⟨rfl,rfl,rfl⟩ := hook_head_eq (unique_one read nativeRow)
    exact .native
  | @shifted a b u v d prev lo uv pair =>
    have previousRow : (⟨v+1,[hook a b (b+2) u v]⟩ : Slice).Present Q :=
      (split_pair pair).2.extend keep
    obtain ⟨rfl,rfl,rfl⟩ := hook_head_eq (unique_one read previousRow)
    exact .history (prev.extend keep)

theorem chart_prefix_retained {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (R : Returned C N i) (kept : R.prefixRows<+:Q) :
    C.fixed<+:Q := by
  let F := cold C N i.1 i.2.1 i.2.2
  let A := native_archive C N i
  have base : C.fixed<+:F.older := by rw [A.shape]; exact List.prefix_append ..
  obtain ⟨r,e⟩ := N.oddIndex
  have form := cold_eq C N i
  rw [e] at form
  have prev := WideNativeBottomReturn.older_retained F (k:=2*r) form
  rw [←e] at prev
  exact base.trans (prev.trans (R.retained.trans kept))

theorem source_lead_trace {P Q : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (B : ReadSource C N i Q) (keep : C.fixed<+:Q) :
    LeadTrace Q B.s B.t B.p C.depth := by
  obtain ⟨L,D,addr,e⟩ := B.present
  refine trace_at_hook C.history keep ⟨L,B.archive.tape++
    [rootRow C.anchor C.site (cold C N i.1 i.2.1 i.2.2).owner]++D,addr,?_⟩
  simpa only [List.append_assoc] using e

theorem leaf_has_ancestry_source {P : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (R : Returned C N i) (m : ℕ)
    (l : Leaves (grammar (N.index/2) (baseTag (actualBase R))) (launch (actualBase R) m).state) :
    ∃ K : Carrier N.index,K.port=K.v+1 ∧ LeadTrace K.before K.s K.t K.p C.depth ∧
      CertifiedSource (N.index/2) K.before K.u K.v K.p K.word ∧
      ∃ k,Replay k l.1 K.pattern := by
  obtain ⟨D,eq,kept,entry⟩ := retained_native_entry R m l
  obtain ⟨S⟩ := source_exists C N i R kept
  have baseQ := (returned_base R).trans kept
  have late : C.site+2<D.a := by
    have h := D.prior
    have e : (baseTag (actualBase R)).v=C.site := congrArg Tag.v (actualBase_tag R)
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
  have bound : K.p<(baseTag (actualBase R)).stop := by
    rw [actualBase_tag]
    change S.p<(cold C N i.1 i.2.1 i.2.2).owner+1
    have low := S.older
    have cap := (cold C N i.1 i.2.1 i.2.2).owner_lo
    have head := C.siteAbove
    omega
  let rootSrc := Source.initial R
  have keepRoot : rootSrc.prefix<+:D.entryPrefix := by
    rw [entry,evenInitial_older]
    exact List.prefix_append ..
  exact ⟨K,rfl,source_lead_trace S (chart_prefix_retained R kept),
    ⟨D.origin,D.early,⟨D.oldU,D.oldV,_,D.entryPrefix,D.cold trivial,D.oldRow,bound,rootSrc,rfl,keepRoot⟩⟩,_,h.1⟩

theorem leaf_has_ancestry {P : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent}
    {i : Args} (R : Returned C N i) (m : ℕ)
    (l : Leaves (grammar (N.index/2) (baseTag (actualBase R))) (launch (actualBase R) m).state) :
    ∃ K : Carrier N.index,K.port=K.v+1 ∧ LeadTrace K.before K.s K.t K.p C.depth ∧
      ∃ k,Replay k l.1 K.pattern := by
  obtain ⟨K,adj,trace,src,k,run⟩ := leaf_has_ancestry_source R m l
  exact ⟨K,adj,trace,k,run⟩

end LogicUnity.CrossRepo.WideNativeLeadOrigin

#print axioms LogicUnity.CrossRepo.WideNativeLeadOrigin.leaf_has_ancestry
