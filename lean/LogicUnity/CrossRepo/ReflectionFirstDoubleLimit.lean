import LogicUnity.CrossRepo.ReflectionPostLimitUniform

/-! Exact reduction at the first double-limit cap. Native rows here
can only come from one particular map, with no moving prefix. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstDoubleLimit

open Ordinal Order WaveBoundary IteratedRoofScales FiniteScaleGeometry FiniteScaleGrid
open AllFiniteScales UnboundedScaleCore PostLimitUniform
open PureTailChart (pushCap)
open FirstLongWave (terminal_fact_from_pushCap)
open FirstLongExact (terminal_cap_of_length)
abbrev O := Ordinal.{0}
noncomputable def target : O := limit+limit

theorem source_lt : limit < target := lt_add_of_pos_right _ limit_isLimit.pos

theorem older (z : O) (zt : z<target) : Exact z := exact_below_double zt

theorem no_step_one {xs : List O} (last : xs.getLast?=some target) : ¬ Fact xs 1 :=
  no_one older _ last

theorem all_cofinal_at_target (k : ℕ) : cofinal (AtScale k) target := by
  have eq : grid k (limit+limit)=target := by
    rw [grid_add_limit,grid_limit,target]
  have hh := grid_limit_roofs (m:=k) (i:=limit+limit) (c:=target)
    older eq.le (isSuccLimit_add _ limit_isLimit)
  exact eq ▸ hh

theorem source_exact {e : O} {high : Bool} (et : e<target) (g : Map Fact e target high)
    (cap : (g.fn ⟨e,(show e≤e from le_rfl)⟩).val=target) : e=limit := by
  apply le_antisymm _ (LimitSource.source_at_least_limit source_lt.le g)
  by_contra! above
  let d := e-limit
  have sum : limit+d=e := Ordinal.add_sub_cancel_of_le above.le
  have small : d < limit := (isNormal_add_right limit).strictMono.lt_iff_lt.mp (by rwa [sum])
  obtain ⟨n,nd⟩ := AllFiniteScales.cut_cofinal small
  have etop := sum ▸ (isNormal_add_right limit).strictMono.monotone nd.le
  have co := (scale_cofinality_at_caps g cap (n+1)).mp (all_cofinal_at_target (n+1))
  obtain ⟨z,lz,ze,sz⟩ := co limit above
  obtain ⟨h,nh,i,rfl⟩ := (scales_exact (c:=target) older _ (ze.trans et)).mp sz
  exact excluded_high nh lz.le ze.le etop

def CapShift : Prop :=
  ∃ f : Map Fact limit target true, f.fn=pushCap source_lt

theorem exact_at_target {xs : List O} {l : ℕ} (last : xs.getLast?=some target) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
      xs.head?=some limit ∧ CapShift := by
  constructor
  · intro row
    obtain ⟨e,head,len,steps,et,g,cap,fix⟩ :=
      terminal_cap_of_length (terminal older last row) last row
    have eqe := source_exact et g cap
    subst e
    · refine ⟨(fact_shape row).1.1,len,steps,head,g,?_⟩
      funext x
      apply Subtype.ext
      rcases lt_or_eq_of_le (show x.val≤limit from x.prop) with old|top
      · have eq := PureTailChart.pushCap_old source_lt x old
        rw [eq]
        exact fix x old
      · have eq : x=(⟨limit,(show limit≤limit from le_rfl)⟩ : Point limit) := Subtype.ext top
        rw [eq,PureTailChart.pushCap_top]; exact cap
  · rintro ⟨inc,len,steps,head,f,eq⟩
    exact terminal_fact_from_pushCap source_lt f eq head last inc len steps

theorem wave_iff : Fact [limit,limit+1,target] 2 ↔ CapShift := by
  have a := lt_add_one limit
  have b : limit+1<target :=
    (isNormal_add_right limit).strictMono (one_lt_omega0.trans_le
      (Ordinal.right_le_opow _ rho_gt_one))
  exact (exact_at_target rfl).trans ⟨fun p => p.2.2.2.2,
    fun sh => ⟨by simp [a,b,a.trans b],rfl,by decide,rfl,sh⟩⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstDoubleLimit

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstDoubleLimit.source_exact
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstDoubleLimit.exact_at_target
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstDoubleLimit.wave_iff
