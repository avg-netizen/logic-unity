import LogicUnity.CrossRepo.DotWidthFourDisplayPlain

/-! For `n ≥ 4`: certificates for all tapes of width `n` exist exactly if long charts of width `n` exist (`cert_iff_long_plain`).
(Header added when filed, N:integrate-evening.) Only the equivalence is proved, for no `n` that either side holds. -/
namespace LogicUnity.CrossRepo.DotWidthFourDisplay
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.CrossRepo.ReflectionCertificates
open LogicUnity.CrossRepo.ReflectionCompletion
open LogicUnity.CrossRepo.DisplayWidth
/-- Simultaneous realization of every demand on N addresses. -/
theorem all_demands_plain {N n:ℕ} (hn:4≤n) (h:HasCert n) :
    ∃ (S:Sys O) (θ:ℕ→O), ChainImage S ∧
      (∀ i j,i<j → j<N → θ i<θ j) ∧
      ∀ d:Demand N n,S.Fact (d.row.map θ) d.l := by
  classical
  letI : Finite (Demand N n) := Demand.finite N n
  letI : Fintype (Demand N n) := Fintype.ofFinite _
  obtain ⟨Q,v,sz,w⟩ := pad_exists N n (by omega)
  obtain ⟨P,vP,wP,_,len,real⟩ := encode_plain_demands hn (Finset.univ : Finset (Demand N n)).toList v sz w
  obtain ⟨S,θ,C,cert⟩ := h P vP wP
  refine ⟨S,θ,C,fun i j ij jN => cert.mono i j ij (by omega),?_⟩
  intro d
  exact real S θ cert d (by simp)

/-- A certificate for every width-n tape already yields an arbitrarily long
common chart, for n≥4. This closes the previous LongConverse/CertConverse
distinction on all those widths, without assuming rank existence. -/
theorem long_of_cert_plain {n:ℕ} (hn:4≤n) (h:HasCert n) : HasLong n := by
  intro N
  obtain ⟨S,θ,C,inc,all⟩ := all_demands_plain (N:=N) hn h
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

theorem cert_iff_long_plain {n:ℕ} (hn:4≤n) : HasCert n ↔ HasLong n :=
  ⟨long_of_cert_plain hn,HasLong.cert⟩

theorem certConverse_iff_longConverse_plain {n:ℕ} (hn:4≤n) :
    CertConverse n ↔ LongConverse n :=
  ⟨fun h w => long_of_cert_plain hn (h w),fun h w => (h w).cert⟩


/-- Width four is no longer a separate certificate versus long-chart question.
Ranks at width four are already proved without any hypothesis. -/
theorem width_four_converse_exact :
    CertConverse 4 ↔ HasLong 4 :=
  ⟨fun h => long_of_cert_plain (by decide) (h width_four),fun h _ => h.cert⟩

#print axioms all_demands_plain
#print axioms long_of_cert_plain
#print axioms cert_iff_long_plain
#print axioms certConverse_iff_longConverse_plain
#print axioms width_four_converse_exact
end LogicUnity.CrossRepo.DotWidthFourDisplay
