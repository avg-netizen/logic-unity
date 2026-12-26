import LogicUnity.CrossRepo.DotWidthFourDisplayDemand

namespace LogicUnity.CrossRepo.DotWidthFourDisplay

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.ReflectionCertificates
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.DisplayWidth

/-- All demands on a finite initial segment form a finite type. We encode
the strictly increasing prefix by its set and the remaining data by bounded
numbers. Thus the one tape can carry *every* demand, not just a chosen list. -/
theorem Demand.finite (N n:ℕ) : Finite (Demand N n) := by
  classical
  let pack : Demand N n → (↥((Finset.range N).powerset) × Fin N × Fin N × Fin n) :=
    fun d => (⟨d.left.toFinset,Finset.mem_powerset.mpr (by
      intro x hx
      exact Finset.mem_range.mpr ((d.left_lt (List.mem_toFinset.mp hx)).trans
        (d.bc.trans d.range)))⟩,⟨d.b,d.bc.trans d.range⟩,⟨d.c,d.range⟩,
      ⟨d.l,(legal_bounds d.legal).2.trans_le d.legal.2.1⟩)
  refine Finite.of_injective pack ?_
  intro a b e
  have ep : a.left.toFinset=b.left.toFinset :=
    congrArg (fun t : ↥((Finset.range N).powerset) × Fin N × Fin N × Fin n => t.1.val) e
  have eb : a.b=b.b := congrArg (fun t : ↥((Finset.range N).powerset) × Fin N × Fin N × Fin n => t.2.1.val) e
  have ec : a.c=b.c := congrArg (fun t : ↥((Finset.range N).powerset) × Fin N × Fin N × Fin n => t.2.2.1.val) e
  have el : a.l=b.l := congrArg (fun t : ↥((Finset.range N).powerset) × Fin N × Fin N × Fin n => t.2.2.2.val) e
  have eL : a.left=b.left := List.Pairwise.eq_of_mem_iff (List.pairwise_append.mp a.inc).1
    (List.pairwise_append.mp b.inc).1 (fun x => by rw [← List.mem_toFinset,ep,List.mem_toFinset])
  cases a
  cases b
  simp_all

theorem pad_exists (N n:ℕ) (hn:4≤n) :
    ∃ Q:Pat,Valid Q ∧ N≤Q.length+1 ∧ ∀ r∈Q,r.1.length≤n := by
  induction N with
  | zero =>
    refine ⟨base,valid_iff_syntax.mpr (by decide),by simp [base],?_⟩
    intro r hr
    simp [base] at hr
    rcases hr with rfl|rfl
    exacts [by change 3≤n;omega,hn]
  | succ N ih =>
    obtain ⟨Q,v,sz,w⟩ := ih
    let r := expansionTag 0 Q.length
    refine ⟨Q++[r],valid_snoc v (expansionTag_at (by omega)),by simp;omega,?_⟩
    intro s hs
    simp only [List.mem_append,List.mem_singleton] at hs
    rcases hs with hs|rfl
    · exact w s hs
    · change 3≤n
      omega

/-- Simultaneous realization of every demand on N addresses. -/
theorem all_demands {N n:ℕ} (hn:5≤n) (h:HasCert n) :
    ∃ (S:Sys O) (θ:ℕ→O), ChainImage S ∧
      (∀ i j,i<j → j<N → θ i<θ j) ∧
      ∀ d:Demand N n,S.Fact (d.row.map θ) d.l := by
  classical
  letI : Finite (Demand N n) := Demand.finite N n
  letI : Fintype (Demand N n) := Fintype.ofFinite _
  obtain ⟨Q,v,sz,w⟩ := pad_exists N n (by omega)
  obtain ⟨P,vP,wP,_,len,real⟩ := encode_demands hn (Finset.univ : Finset (Demand N n)).toList v sz w
  obtain ⟨S,θ,C,cert⟩ := h P vP wP
  refine ⟨S,θ,C,fun i j ij jN => cert.mono i j ij (by omega),?_⟩
  intro d
  exact real S θ cert d (by simp)

theorem demand_of_row {N n:ℕ} {B:List ℕ} {l:ℕ}
    (inc:B.Pairwise (·<·)) (bd:∀ x∈B,x<N) (leg:Legal n B.length l) :
    ∃ d:Demand N n,d.row=B ∧ d.l=l := by
  have ne : B≠[] := by intro e; subst B; simp [Legal] at leg
  let c := B.getLast ne
  let V := B.dropLast
  have vs : V++[c]=B := List.dropLast_append_getLast ne
  have nev : V≠[] := by
    intro e
    have len := congrArg List.length vs
    simp [e] at len
    have := leg.1
    omega
  let b := V.getLast nev
  let L := V.dropLast
  have ls : L++[b]=V := List.dropLast_append_getLast nev
  have eq : L++[b,c]=B := by rw [show [b,c]=[b]++[c] by rfl,←List.append_assoc,ls,vs]
  have inc' : (L++[b,c]).Pairwise (·<·) := eq.symm ▸ inc
  have bc : c<N := bd c (by rw [←eq];simp)
  have legal' : Legal n (L.length+2) l := by
    rw [←eq] at leg
    simpa using leg
  exact ⟨⟨L,b,c,l,inc',bc,legal'⟩,eq,rfl⟩

/-- A certificate for every width-n tape already yields an arbitrarily long
common chart, for n≥5. This closes the previous LongConverse/CertConverse
distinction on all those widths, without assuming rank existence. -/
theorem long_of_cert {n:ℕ} (hn:5≤n) (h:HasCert n) : HasLong n := by
  intro N
  obtain ⟨S,θ,C,inc,all⟩ := all_demands (N:=N) hn h
  let ys := (List.range N).map θ
  have py : ys.Pairwise (·<·) := List.pairwise_map.mpr
    (List.pairwise_lt_range.imp_of_mem fun _ hj ij => inc _ _ ij (List.mem_range.mp hj))
  refine ⟨S,ys,C,by simp [ys],py,?_⟩
  intro B l pb sub leg
  have sl : B.Sublist ys := List.sublist_of_subperm_of_pairwise (pb.nodup.subperm sub) pb py
  obtain ⟨K,ks,eq⟩ := List.sublist_map_iff.mp sl
  have incK : K.Pairwise (·<·) := List.pairwise_lt_range.sublist ks
  have bdK : ∀ x∈K,x<N := fun x hx => List.mem_range.mp (ks.subset hx)
  have gl : Legal n K.length l := by rw [eq] at leg; simpa using leg
  obtain ⟨d,ed,dl⟩ := demand_of_row incK bdK gl
  simpa [ed,dl,←eq] using all d

theorem cert_iff_long {n:ℕ} (hn:5≤n) : HasCert n ↔ HasLong n :=
  ⟨long_of_cert hn,HasLong.cert⟩

theorem certConverse_iff_longConverse {n:ℕ} (hn:5≤n) :
    CertConverse n ↔ LongConverse n :=
  ⟨fun h w => long_of_cert hn (h w),fun h w => (h w).cert⟩

#print axioms Demand.finite
#print axioms all_demands
#print axioms long_of_cert
#print axioms cert_iff_long
#print axioms certConverse_iff_longConverse
end LogicUnity.CrossRepo.DotWidthFourDisplay
