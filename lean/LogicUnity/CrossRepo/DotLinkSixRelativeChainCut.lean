import LogicUnity.CrossRepo.DotLinkSixCanonicalChains

namespace LogicUnity.CrossRepo.DotLinkSixRelativeChainCut
open Ordinal Cardinal OriginalProblems.Patterns
open scoped Ordinal Cardinal
open DotAnswerCoreWall (O rel1)
open DotWilkenHeight DotLinkSixCanonicalChains DotLinkSixRelativeWall DotLinkSixRegularCutSupply
open RelativeKappaWallRecurrence RelativeMinShift
open RnCarlson2016Part1Sec2 (AddIndec)
open RnKappaRecursion RnChainVeblenCube
open Alexander313.Carlson (coreBound)

noncomputable def indexCut (ρ : O) (p : AddIndec ρ) : O :=
  ⨆ d : ℕ, firstIndex ρ p d

noncomputable def chainCut (ρ : O) : O :=
  ⨆ d : ℕ, firstTop ρ d

theorem index_lt_cut {ρ : O} (p : AddIndec ρ) (d : ℕ) :
    firstIndex ρ p d < indexCut ρ p :=
  (firstIndex_strictMono ρ p (Nat.lt_succ_self d)).trans_le (Ordinal.le_iSup (firstIndex ρ p) (d+1))

theorem top_strictMono {ρ : O} (p : 0<ρ) : StrictMono (firstTop ρ) :=
  strictMono_nat_of_lt_succ fun d=>
    (first_roots_walls_interlace p d).1.trans_le (first_roots_walls_interlace p d).2

theorem top_lt_cut {ρ : O} (p : 0<ρ) (d : ℕ) : firstTop ρ d<chainCut ρ :=
  (top_strictMono p (Nat.lt_succ_self d)).trans_le (Ordinal.le_iSup (firstTop ρ) (d+1))

theorem indexCut_isSuccLimit {ρ : O} (p : AddIndec ρ) : Order.IsSuccLimit (indexCut ρ p) := by
  refine Ordinal.isSuccLimit_iff.2
    ⟨((bot_le : (0:O)≤firstIndex ρ p 0).trans_lt (index_lt_cut p 0)).ne',?_⟩
  intro y h
  obtain ⟨d,yd⟩ := Ordinal.lt_iSup_iff.1 h.lt
  exact h.2 yd (index_lt_cut p d)

theorem indexCut_epsilon {ρ : O} (p : AddIndec ρ) : (ω:O)^(indexCut ρ p)=indexCut ρ p := by
  have lim := indexCut_isSuccLimit p
  refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
  rw [(Ordinal.isNormal_opow one_lt_omega0).apply_of_isSuccLimit lim]
  apply Ordinal.iSup_le
  intro a
  obtain ⟨d,lt⟩ := Ordinal.lt_iSup_iff.1 a.2
  have e := (DotRelativeSecondEpsilon.fixed_index_is_later_epsilon p (firstIndex_spec ρ p d).2.2).2
  exact (((Ordinal.isNormal_opow one_lt_omega0).strictMono lt).trans_eq e).le.trans
    (index_lt_cut p d).le

theorem has_before_indexCut {ρ : O} (p : AddIndec ρ) {x : O} (h : x < indexCut ρ p) :
    HasRelKappa ρ x := by
  obtain ⟨d,lt⟩ := Ordinal.lt_iSup_iff.1 h
  exact hasRelKappa_of_lt (firstIndex_spec ρ p d).1 lt

/-- Suprema of chain roots, chain walls, and relative κ at the
index cut agree. This identifies the chain cut as a genuine
relative first-row minimum, not just an ordinal supremum. -/
theorem kappa_indexCut_eq_chainCut {ρ : O} (p : AddIndec ρ) :
    HasRelKappa ρ (indexCut ρ p) ∧ relKappa ρ (indexCut ρ p)=chainCut ρ := by
  have lim := indexCut_isSuccLimit p
  have H : ∀ x < indexCut ρ p, HasRelKappa ρ x := fun _ h=>has_before_indexCut p h
  refine ⟨hasRelKappa_limit lim H,?_⟩
  rw [relKappa_limit_eq_iSup_lh p.pos lim H]
  apply le_antisymm
  · apply Ordinal.iSup_le
    intro i
    obtain ⟨d,lt⟩ := Ordinal.lt_iSup_iff.1 i.2
    have K := firstIndex_spec ρ p d
    exact ((relLh_lt_relKappa_of_lt p.pos K.1 lt).trans_eq K.2.1).le.trans
      ((relRoot_le (DotAnswerCoreWall.rel1_refl ρ (firstTop ρ d))).trans (top_lt_cut p.pos d).le)
  · apply Ordinal.iSup_le
    intro d
    have K := firstIndex_spec ρ p d
    have W := (least_relative_chain_is_witnessed_wall p.pos (firstTop_spec p.pos d)).1
    have eq : relLh ρ (relKappa ρ (firstIndex ρ p d))=firstTop ρ d :=
      relLh_eq_of_isLh (K.2.1.symm ▸ W)
    exact eq.symm.trans_le (Ordinal.le_iSup (fun i : Set.Iio (indexCut ρ p)=>relLh ρ (relKappa ρ i.val))
      ⟨_,index_lt_cut p d⟩)

theorem chainCut_minimum {ρ : O} (p : AddIndec ρ) : RnKappaIndex.Min1 (rel1 ρ) (chainCut ρ) :=
  let D := kappa_indexCut_eq_chainCut p
  D.2 ▸ relKappa_min1 D.1

theorem earlier_walls_below_chainCut {ρ : O} (p : AddIndec ρ) {i : O} (h : i < indexCut ρ p) :
    relLh ρ (relKappa ρ i)<chainCut ρ :=
  let D := kappa_indexCut_eq_chainCut p
  (relLh_lt_relKappa_of_lt p.pos D.1 h).trans_eq D.2

theorem chainCut_below_regular {κ : Cardinal.{0}} (reg : κ.IsRegular) (unc : ℵ₀<κ)
    {ρ : O} (p : 0<ρ) (ρb : ρ<κ.ord) : chainCut ρ<κ.ord := by
  obtain ⟨M,Mb,H⟩ := simultaneous_chain_top_bound reg unc ρb
  refine (Ordinal.iSup_le fun d=>?_).trans_lt Mb
  obtain ⟨t,tM,T⟩ := H ρ p le_rfl d
  exact ((firstTop_spec p d).2 T).trans tM

theorem base_one_cuts {R : Rows} (hR : presents (·≤2) false R) (p : AddIndec (1:O)) :
    indexCut 1 p=DotAnswerCoreWall.A ∧ chainCut 1=coreBound := by
  constructor
  · simp only [indexCut,firstIndex_one_eq_native hR _ p,iSup_nativeChainIndex]
  · simp only [chainCut,firstTop_one_eq_native hR,HeightChainReachUpsilon.coreBound_eq_iSup_chainValue]

theorem chainCut_is_least_all_lengths {ρ : O} (p : 0<ρ) :
    IsLeast {x : O | ∀ d : ℕ, ∃ t<x, RelativeChainTop ρ d t} (chainCut ρ) := by
  refine ⟨fun d=>⟨firstTop ρ d,top_lt_cut p d,(firstTop_spec p d).1⟩,?_⟩
  intro y Y
  apply Ordinal.iSup_le
  intro d
  obtain ⟨t,ty,T⟩ := Y d
  exact (((firstTop_spec p d).2 T).trans_lt ty).le

theorem relative_cuts_cof_omega {ρ : O} (p : AddIndec ρ) :
    (indexCut ρ p).cof=ℵ₀ ∧ (chainCut ρ).cof=ℵ₀ :=
  ⟨HeightChainReachUpsilon.cof_iSup_nat_of_strictMono (firstIndex_strictMono ρ p),
    HeightChainReachUpsilon.cof_iSup_nat_of_strictMono (top_strictMono p.pos)⟩

theorem indexCut_le_chainCut {ρ : O} (p : AddIndec ρ) : indexCut ρ p≤chainCut ρ :=
  let D := kappa_indexCut_eq_chainCut p
  (le_relKappa D.1).trans_eq D.2

#print axioms indexCut_epsilon
#print axioms kappa_indexCut_eq_chainCut
#print axioms chainCut_minimum
#print axioms earlier_walls_below_chainCut
#print axioms chainCut_below_regular
#print axioms base_one_cuts
#print axioms chainCut_is_least_all_lengths
#print axioms relative_cuts_cof_omega
#print axioms indexCut_le_chainCut
end LogicUnity.CrossRepo.DotLinkSixRelativeChainCut
