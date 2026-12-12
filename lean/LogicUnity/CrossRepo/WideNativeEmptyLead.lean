import LogicUnity.CrossRepo.WideNativePortSeedReduction

/-! An empty carrier consists of one old companion lead.
With literal companion ancestry, its head requests peel
to a short row even when the active third port has moved. -/
namespace LogicUnity.CrossRepo.WideNativeEmptyLead

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeArchiveCarrier
open LogicUnity.CrossRepo.WideHeadHistory
open LogicUnity.CrossRepo.WideWarmExit WideNormalizationTrace
open LogicUnity.CrossRepo.WideArchive (Slice)

def shortZ (u v w : ℕ) : Row×ℕ := ([u,v,w,w+1],1)

inductive LeadTrace (P : Pat) : ℕ→ℕ→ℕ→ℕ→Prop
  | native : LeadTrace P 0 1 3 0
  | history {s t d : ℕ} : History P s t d → LeadTrace P s t (t+2) (d+1)

theorem LeadTrace.extend {P Q : Pat} {s t p d : ℕ} (H : LeadTrace P s t p d) (keep : P<+:Q) :
    LeadTrace Q s t p d := by
  cases H with
  | native => exact .native
  | history h => exact .history (h.extend keep)

theorem access {s t u v w : ℕ} (st : s<t) :
    (∀ x<s,apEntry (lead s t (t+2) u v w).1 4 x=some x) ∧
      apEntry (lead s t (t+2) u v w).1 4 s=some u ∧
      apEntry (lead s t (t+2) u v w).1 4 t=some v ∧
      apEntry (lead s t (t+2) u v w).1 4 (t+1)=some w ∧
      apEntry (lead s t (t+2) u v w).1 4 (t+2)=some (w+1) := by
  constructor
  · intro x hx
    simp [apEntry,lead,fromEnd,show ¬t+2<x by omega,hx]
  · refine ⟨?_,?_,?_,?_⟩
    · simp [apEntry,lead,fromEnd,show ¬t+2<s by omega,show s<t+1 by omega]
    · simp [apEntry,lead,fromEnd,show ¬t+2<t by omega,show ¬t<s by omega,
        show t<t+1 by omega,show t≠s by omega,show s≠t by omega]
    · simp [apEntry,lead,fromEnd,show ¬t+1<s by omega]
    · simp [apEntry,lead,fromEnd,show ¬t+2<s by omega,show ¬t+2<t+1 by omega]
      omega

theorem historical_map {s t a c u v w : ℕ} (st : s<t) (ta : t+2<a) (ac : a<c) :
    ap (lastRow s t a c).1 (lead a c (c+2) u v w).1 4 =
      some (lead s t (t+2) u v w).1 := by
  obtain ⟨fix,fa,fc,fc1,fc2⟩ := access (u:=u) (v:=v) (w:=w) ac
  rw [ap,if_neg (by simp [lead,fromEnd])]
  change optMap (apEntry (lead a c (c+2) u v w).1 4) [s,t,t+1,t+2,a,c,c+1,c+2]=_
  simp only [optMap,fix s (by omega),fix t (by omega),fix (t+1) (by omega),fix (t+2) ta,fa,fc,fc1,fc2]
  rfl

theorem first_map {a c u v w : ℕ} (a3 : 3<a) (ac : a<c) :
    ap ([0,1,2,3,a,c,c+1,c+2] : Row) (lead a c (c+2) u v w).1 4 =
      some (lead 0 1 3 u v w).1 := by
  obtain ⟨fix,fa,fc,fc1,fc2⟩ := access (u:=u) (v:=v) (w:=w) ac
  rw [ap,if_neg (by simp [lead,fromEnd])]
  simp only [optMap,fix 0 (by omega),fix 1 (by omega),fix 2 (by omega),fix 3 a3,fa,fc,fc1,fc2]
  rfl

theorem last_return {P : Pat} {s t d : ℕ} (H : History P s t d)
    (u v w : ℕ) (size : P.length≠1) (st : Stable P) :
    Replay (d+1) (P++[lead s t (t+2) u v w]) (P++[lead 0 1 3 u v w]) := by
  induction H with
  | native lo uv first last =>
    have cp := one_copy (i:=_+1) rfl rfl (by change 6≤8; decide) size last (first_map (u:=u) (v:=v) (w:=w) lo uv) rfl
    exact step_from_copy size st cp (by simp [lead,suitable]) (by simp [lead]) (by simp [lead])
  | shifted prev gap ord pair ih =>
    obtain ⟨_,row⟩ := split_pair pair
    have cp := one_copy (i:=_+1) rfl rfl (by change 6≤8; decide) size row
      (historical_map (u:=u) (v:=v) (w:=w) prev.addresses.2 gap ord) rfl
    have one := step_from_copy size st cp (by simp [lead,suitable]) (by simp [lead]) (by simp [lead])
    simpa only [Nat.add_comm] using one.append ih

theorem short_map (u v w : ℕ) :
    ap ([0,1,2,3] : Row) (lead 0 1 3 u v w).1 4=some (shortZ u v w).1 := by
  obtain ⟨_,a,b,c,d⟩ := access (u:=u) (v:=v) (w:=w) (show (0:ℕ)<1 by decide)
  rw [ap,if_neg (by simp [lead,fromEnd])]
  have c' : apEntry (lead 0 1 3 u v w).1 4 2=some w := c
  have d' : apEntry (lead 0 1 3 u v w).1 4 3=some (w+1) := d
  simp only [shortZ,optMap,a,b,c',d']

theorem base_to_short {P : Pat} (u v w : ℕ) (s : Stable P) (h : base<+:P) :
    Replay 1 (P++[lead 0 1 3 u v w]) (P++[shortZ u v w]) := by
  have big : P.length≠1 := by have e : 2≤P.length := h.length_le; omega
  obtain ⟨D,e⟩ := h
  have row : (⟨2,[([0,1,2,3],1)]⟩ : Slice).Present P :=
    ⟨[([0,1,2],1)],D,rfl,by simpa only [base,List.append_assoc,List.cons_append,List.nil_append] using e.symm⟩
  have cp := one_copy (i:=2) rfl rfl (by decide : 6≤8) big row (short_map u v w) (by rfl)
  exact step_from_copy big s cp (by simp [shortZ,suitable]) (by simp [lead]) (by simp [lead])

theorem lead_to_short {P : Pat} {s t p d : ℕ} (H : LeadTrace P s t p d)
    (u v w : ℕ) (st : Stable P) (baseP : base<+:P) :
    Replay (d+1) (P++[lead s t p u v w]) (P++[shortZ u v w]) := by
  have big : P.length≠1 := by have h : 2≤P.length := baseP.length_le; omega
  cases H with
  | native => exact base_to_short u v w st baseP
  | history h => exact (last_return h u v w big st).append (base_to_short u v w st baseP)

theorem empty_child {n : ℕ} (C : Carrier n) (e : C.word=[]) {h : ℕ}
    (trace : LeadTrace C.before C.s C.t C.p h) (m : ℕ) :
    let d := WideNativePortWarmLanding.copies m
    let K := C.copy d
    ∃ Q,E C.pattern (m+1)=some Q ∧
      Replay (h+1) Q (K.before++[shortZ K.u K.v K.port]) := by
  let d := WideNativePortWarmLanding.copies m
  let K := C.copy d
  have traceK : LeadTrace K.before K.s K.t K.p h := trace.extend (List.prefix_append ..)
  have eK : K.word=[] := e
  have openAt := C.opens m
  change E C.pattern (m+1)=some (K.before++K.band) at openAt
  rw [show K.band=[lead K.s K.t K.p K.u K.v K.port] by simp [Carrier.band,eK,WideNativeThirdPort.tape3]] at openAt
  exact ⟨_,openAt,lead_to_short traceK _ _ _ K.stable K.base_in⟩

end LogicUnity.CrossRepo.WideNativeEmptyLead

#print axioms LogicUnity.CrossRepo.WideNativeEmptyLead.empty_child
