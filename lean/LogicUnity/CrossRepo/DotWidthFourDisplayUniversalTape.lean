import LogicUnity.CrossRepo.DotWidthFourDisplayAllWidths

/-! A computable family of tapes such that certificates for these alone give certificates for all tapes of the same width (`universal_iff_cert`).
(Header added when filed, N:integrate-evening.) That these tapes have certificates is not proved, also not at width 4, where all of them have ranks. -/

namespace LogicUnity.CrossRepo.DotWidthFourDisplay

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.ReflectionCertificates
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.DisplayWidth

def tryDemand (N n:ℕ) (L:List ℕ) (b c l:ℕ) : Option (Demand N n) :=
  haveI : Decidable (Legal n (L.length+2) l) := by
    unfold Legal StepAllowed
    infer_instance
  if h:(L++[b,c]).Pairwise (·<·) then
    if hc:c<N then
      if hl:Legal n (L.length+2) l then some ⟨L,b,c,l,h,hc,hl⟩ else none
    else none
  else none

def requests (N n:ℕ) : List (Demand N n) :=
  ((List.range (n-1)).flatMap fun k => (List.range N).sublistsLen k).flatMap fun L =>
    (List.range N).flatMap fun b =>
      (List.range N).flatMap fun c =>
        (List.range n).filterMap fun l => tryDemand N n L b c l

theorem mem_requests {N n:ℕ} (d:Demand N n) : d∈requests N n := by
  have inc := (List.pairwise_append.mp d.inc).1
  have sub := LogicUnity.CrossRepo.SubtleReflection.sublist_range inc
    (fun x hx => (d.left_lt hx).trans (d.bc.trans d.range))
  have hl : d.left.length<n-1 := by have := d.legal.2.1; omega
  have memL : d.left∈(List.range (n-1)).flatMap (fun k => (List.range N).sublistsLen k) :=
    List.mem_flatMap.mpr ⟨d.left.length,List.mem_range.mpr hl,List.mem_sublistsLen.mpr ⟨sub,rfl⟩⟩
  refine List.mem_flatMap.mpr ⟨d.left,memL,?_⟩
  refine List.mem_flatMap.mpr ⟨d.b,List.mem_range.mpr (d.bc.trans d.range),?_⟩
  refine List.mem_flatMap.mpr ⟨d.c,List.mem_range.mpr d.range,?_⟩
  refine List.mem_filterMap.mpr ⟨d.l,List.mem_range.mpr ((legal_bounds d.legal).2.trans_le d.legal.2.1),?_⟩
  simp [tryDemand,d.inc,d.range,d.legal]

/-- A fully computable initial padding, independent of certificate choices. -/
def pad : ℕ → Pat
  | 0 => base
  | k+1 => let Q := pad k; Q++[expansionTag 0 Q.length]

theorem pad_spec (N:ℕ) : Valid (pad N) ∧ N≤(pad N).length+1 ∧
    ∀ r∈pad N,r.1.length≤4 := by
  induction N with
  | zero =>
    refine ⟨valid_iff_syntax.mpr (by decide),by simp [pad,base],?_⟩
    intro r hr
    simp [pad,base] at hr
    rcases hr with rfl|rfl <;> decide
  | succ N ih =>
    obtain ⟨v,sz,w⟩ := ih
    refine ⟨valid_snoc v (expansionTag_at (by omega)),by simp [pad];omega,?_⟩
    intro r hr
    simp only [pad,List.mem_append,List.mem_singleton] at hr
    rcases hr with hr|rfl
    · exact w r hr
    · change 3≤4;decide

def addRequests {N n:ℕ} (Q:Pat) : List (Demand N n) → Pat
  | [] => Q
  | d::D =>
    let P := addRequests Q D
    P++d.plain P.length

theorem addRequests_spec {N n:ℕ} (hn:4≤n) (D:List (Demand N n))
    {Q:Pat} (v:Valid Q) (hN:N≤Q.length+1) (w:∀ r∈Q,r.1.length≤n) :
    let P := addRequests Q D
    Valid P ∧ (∀ r∈P,r.1.length≤n) ∧ Q<+:P ∧ Q.length≤P.length ∧
      ∀ (S:Sys O) (θ:ℕ→O), Cert S P θ →
      ∀ d∈D,S.Fact (d.row.map θ) d.l := by
  induction D with
  | nil =>
    exact ⟨v,w,List.prefix_rfl,le_rfl,by simp⟩
  | cons d D ih =>
    let P := addRequests Q D
    obtain ⟨vP,wP,pre,len,real⟩ := ih
    change Q.length≤P.length at len
    have NP : N≤P.length+1 := hN.trans (by omega)
    let R := P++d.plain P.length
    change Valid R ∧ (∀ r∈R,r.1.length≤n) ∧ Q<+:R ∧ Q.length≤R.length ∧
      ∀ (S:Sys O) (θ:ℕ→O), Cert S R θ →
      ∀ x∈d::D,S.Fact (x.row.map θ) x.l
    refine ⟨d.plain_valid vP NP,?_,pre.trans (List.prefix_append ..),by simp [R];omega,?_⟩
    · intro r hr
      rcases List.mem_append.mp hr with hr|hr
      · exact wP r hr
      · exact d.plain_width hn _ hr
    · intro S θ cert x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|hx
      · exact x.plain_realized NP cert (by simp [R,Demand.plain])
          (by intro r hr; exact List.mem_append_right _ hr)
      · exact real S θ (cert_prefix cert) _ hx

/-- One explicit computable tape for each width and requested chart length. -/
def universalTape (n N:ℕ) : Pat := addRequests (pad N) (requests N n)

theorem universalTape_spec {n N:ℕ} (hn:4≤n) :
    Valid (universalTape n N) ∧ (∀ r∈universalTape n N,r.1.length≤n) ∧
    N≤(universalTape n N).length+1 ∧
    ∀ (S:Sys O) (θ:ℕ→O), Cert S (universalTape n N) θ →
    ∀ d:Demand N n,S.Fact (d.row.map θ) d.l := by
  obtain ⟨v,sz,w⟩ := pad_spec N
  obtain ⟨vP,wP,_,len,real⟩ := addRequests_spec hn (requests N n) v sz
    (fun r hr => (w r hr).trans hn)
  refine ⟨vP,wP,sz.trans ?_,fun S θ cf d => real S θ cf d (mem_requests d)⟩
  exact Nat.succ_le_succ len

def UniversalCert (n:ℕ) : Prop :=
  ∀ N,∃ (S:Sys O) (θ:ℕ→O), ChainImage S ∧ Cert S (universalTape n N) θ

theorem cert_of_universal {n:ℕ} (hn:4≤n) (h:UniversalCert n) : HasLong n := by
  intro N
  obtain ⟨v,_,sz,real⟩ := universalTape_spec (N:=N) hn
  obtain ⟨S,θ,C,cc⟩ := h N
  let ys := (List.range N).map θ
  have py : ys.Pairwise (·<·) := List.pairwise_map.mpr
    (List.pairwise_lt_range.imp_of_mem fun _ hj ij =>
      cc.mono _ _ ij ((List.mem_range.mp hj).le.trans sz))
  refine ⟨S,ys,C,by simp [ys],py,?_⟩
  intro B l pb sub leg
  have sl : B.Sublist ys := List.sublist_of_subperm_of_pairwise (pb.nodup.subperm sub) pb py
  obtain ⟨K,ks,eq⟩ := List.sublist_map_iff.mp sl
  have incK : K.Pairwise (·<·) := List.pairwise_lt_range.sublist ks
  have bdK : ∀ x∈K,x<N := fun x hx => List.mem_range.mp (ks.subset hx)
  have gl : Legal n K.length l := by rw [eq] at leg; simpa using leg
  obtain ⟨d,ed,dl⟩ := demand_of_row incK bdK gl
  simpa [ed,dl,←eq] using real S θ cc d

/-- The certificate existence problem is exactly the single explicit
universal family, with no quantification over arbitrary valid tape shapes. -/
theorem universal_iff_cert {n:ℕ} (hn:4≤n) : UniversalCert n ↔ HasCert n :=
  ⟨fun h => (cert_of_universal hn h).cert,fun h N =>
    let ⟨v,w,_⟩ := universalTape_spec (N:=N) hn
    h _ v w⟩

/-- Each member of the width-four universal family is ranked unconditionally.
What remains is precisely its system certificate, not termination. -/
theorem universal_four_ranked (N:ℕ) :
    LogicUnity.CrossRepo.RawMacroLeaves.Ranked (universalTape 4 N) := by
  obtain ⟨v,w,_⟩ := universalTape_spec (n:=4) (N:=N) (by decide)
  exact width_four _ v w

theorem four_converse_iff_universal : CertConverse 4 ↔ UniversalCert 4 :=
  ⟨fun h => (universal_iff_cert (by decide)).mpr (h width_four),
    fun h _ => (universal_iff_cert (by decide)).mp h⟩

#print axioms mem_requests
#print axioms universalTape_spec
#print axioms cert_of_universal
#print axioms universal_iff_cert
#print axioms universal_four_ranked
#print axioms four_converse_iff_universal
end LogicUnity.CrossRepo.DotWidthFourDisplay
