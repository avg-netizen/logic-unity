import LogicUnity.CrossRepo.DotLinkSixRegularCutSupply
import LogicUnity.CrossRepo.DotLinkSixRelativeSpine
import LogicUnity.CrossRepo.DotLinkSixNativeThreshold
import LogicUnity.CrossRepo.DotWilkenHeightPureAgreement

namespace LogicUnity.CrossRepo.DotLinkSixCanonicalChains
open Classical Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O rel1 rel2)
open DotWilkenHeight DotLinkSixRegularCutSupply DotLinkSixRelativeWall
open DotLinkSixRelativeNormalization DotLinkSixRelativeSpine DotLinkSixNativeThreshold
open RelativeKappaWallRecurrence RnKappaRecursion RnCarlsonRow2Recurrence RnChainVeblenCube
open RnCarlson2016Part1Sec2 (AddIndec)
open Alexander313.Carlson (coreBound)

noncomputable def firstTop (ρ : O) (d : ℕ) : O :=
  sInf {z : O | RelativeChainTop ρ d z}

theorem firstTop_spec {ρ : O} (p : 0<ρ) (d : ℕ) :
    IsLeast {z : O | RelativeChainTop ρ d z} (firstTop ρ d) :=
  ⟨csInf_mem (relative_chain_every_length p d),fun _ h=>csInf_le' h⟩

noncomputable def firstRoot (ρ : O) (d : ℕ) : O :=
  relRoot ρ (firstTop ρ d)

noncomputable def firstIndex (ρ : O) (p : AddIndec ρ) (d : ℕ) : O :=
  Classical.choose (least_relative_chain_exceptional_index p (firstTop_spec p.pos d))

theorem firstIndex_spec (ρ : O) (p : AddIndec ρ) (d : ℕ) :
    HasRelKappa ρ (firstIndex ρ p d) ∧ relKappa ρ (firstIndex ρ p d)=firstRoot ρ d ∧
      ρ*(ω:O)^(firstIndex ρ p d)=firstIndex ρ p d :=
  Classical.choose_spec (least_relative_chain_exceptional_index p (firstTop_spec p.pos d))

theorem first_roots_walls_interlace {ρ : O} (p : 0<ρ) (d : ℕ) :
    firstTop ρ d<firstRoot ρ (d+1) ∧ firstRoot ρ (d+1)≤firstTop ρ (d+1) :=
  least_relative_chain_walls_interlace p (firstTop_spec p d) (firstTop_spec p (d+1))

theorem firstIndex_strictMono (ρ : O) (p : AddIndec ρ) : StrictMono (firstIndex ρ p) := by
  apply strictMono_nat_of_lt_succ
  intro d
  have r := (relRoot_le (DotAnswerCoreWall.rel1_refl ρ (firstTop ρ d))).trans_lt
    (first_roots_walls_interlace p.pos d).1
  have D := firstIndex_spec ρ p d
  have E := firstIndex_spec ρ p (d+1)
  have L : relKappa ρ (firstIndex ρ p d)<relKappa ρ (firstIndex ρ p (d+1)) := by
    rw [D.2.1,E.2.1]; exact r
  exact isKappaIndex_strictMono (relKappa_spec D.1) (relKappa_spec E.1) L

theorem firstTop_spine (ρ : O) (p : AddIndec ρ) (d : ℕ) :
    RelativeFirstSpine ρ d (firstTop ρ d) :=
  least_relative_chain_has_spine p (firstTop_spec p.pos d)

/-- The chart-calibrated native family uses the actual canonical
relative index, now a total function at each positive indecomposable base. -/
theorem native_mu_eq_first_relative_index {R : Rows} (hR : presents (·≤2) false R) (d : ℕ) :
    let β := nativeChainIndex (d+1)
    let p := RelativeBelowEpsilonCaps.addIndec_of_eps (terminal_data_for_native_chain hR d).1
    muVal R β=firstIndex β p d := by
  intro β p
  obtain ⟨K,C,_⟩ := native_chain_mu_eq_relative_index hR d
  have top : lowerChart R β (nuVal R β (muVal R β)) (lhVal β)=firstTop β d :=
    (native_terminal_chain_exact_relative_minimum hR d).unique (firstTop_spec p.pos d)
  have D := firstIndex_spec β p d
  have roots : relKappa β (muVal R β)=relKappa β (firstIndex β p d) :=
    C.trans ((congrArg (relRoot β) top).trans D.2.1.symm)
  have K1 := (isKappaIndex_iff_relativeIndex.1 (relKappa_spec K)).2
  have K2 := (isKappaIndex_iff_relativeIndex.1 (relKappa_spec D.1)).2
  exact Ordinal.lift_inj.1 (K1.symm.trans ((congrArg (relativeIndex β) roots).trans K2))

/-- The base-one canonical relative tops agree with the native
isominimal chain values, not just with arbitrary representatives. -/
theorem firstTop_one_eq_native {R : Rows} (hR : presents (·≤2) false R) (d : ℕ) :
    firstTop 1 d=chainValue (d+2) := by
  have C : chainValue (d+2)<coreBound :=
    RnKappaIndex.canonical_lt_coreBound (chainCanon (N:=d+2) (by omega))
  obtain ⟨g,G,last⟩ := nativeChain_at_canonical_top hR d
  have gb (i) : g i<coreBound :=
    ((G.1.monotone (nativeChain_le_last i)).trans_eq last).trans_lt C
  have row₁ : (1:ℕ)≤2 := by decide
  have row₂ : (2:ℕ)≤2 := le_rfl
  have U : RelativeChainTop 1 d (chainValue (d+2)) :=
    ⟨g,G.1,fun i j ij=>(DotWilkenHeightPure.native_pure hR row₁ row₂ (gb i) (gb j)).2.2
      (G.2 i j ij),last⟩
  have F := firstTop_spec (ρ:=1) zero_lt_one d
  have L := F.2 U
  obtain ⟨f,S,E,fl⟩ := F.1
  have fb (i) : f i<coreBound :=
    ((S.monotone (nativeChain_le_last i)).trans_eq fl).trans_lt (L.trans_lt C)
  have witness : StrictTwoChain R f :=
    ⟨S,fun i j ij=>(DotWilkenHeightPure.native_pure hR row₁ row₂ (fb i) (fb j)).2.1 (E i j ij)⟩
  exact L.antisymm ((chainValue_le_of_nativeChain hR witness).trans_eq fl)

theorem firstRoot_one_eq_native {R : Rows} (hR : presents (·≤2) false R) (d : ℕ) :
    firstRoot 1 d=kappaVal R (nativeChainIndex d) := by
  let t := firstTop 1 d
  have H : lhVal (nativeChainIndex d)=t := (lhVal_valueIndex _).trans (firstTop_one_eq_native hR d).symm
  have tc : t<coreBound := (firstTop_one_eq_native hR d).trans_lt
    (RnKappaIndex.canonical_lt_coreBound (chainCanon (N:=d+2) (by omega)))
  have L := RnKappaIndex.laws hR
  have rn := RnKappaIndex.root_le L t
  have rr := relRoot_le (DotAnswerCoreWall.rel1_refl 1 t)
  rw [kappaVal_eq_root_lhVal R (nativeChainIndex_lt_A d),H]
  have nTo := DotWilkenHeightPure.native_pure hR (by decide) le_rfl (rn.trans_lt tc) tc
  have rTo := DotWilkenHeightPure.native_pure hR (by decide) le_rfl (rr.trans_lt tc) tc
  exact (relRoot_le (nTo.1.2 (RnKappaIndex.root_mem L t))).antisymm
    (RnKappaIndex.root_le_of (rTo.1.1 (relRoot_reaches 1 t)))

theorem firstIndex_one_eq_native {R : Rows} (hR : presents (·≤2) false R) (d : ℕ)
    (p : AddIndec (1:O)) : firstIndex 1 p d=nativeChainIndex d := by
  let k := kappaVal R (nativeChainIndex d)
  have kc := kappaVal_lt_coreBound hR (nativeChainIndex_lt_A d)
  have minEq (x : O) (hx : x≤k) :
      RnKappaIndex.Min1 (rel1 1) x ↔ RnKappaIndex.Min1 (R 1) x := by
    constructor <;> intro M y yx r
    · exact M y yx ((DotWilkenHeightPure.native_pure hR (by decide) le_rfl
        (lt_trans yx (lt_of_le_of_lt hx kc)) (hx.trans_lt kc)).1.2 r)
    · exact M y yx ((DotWilkenHeightPure.native_pure hR (by decide) le_rfl
        (lt_trans yx (lt_of_le_of_lt hx kc)) (hx.trans_lt kc)).1.1 r)
  have nat := (kappaVal_spec hR (nativeChainIndex_lt_A d)).2.2
  obtain ⟨N,⟨e⟩⟩ := nat
  let m : {x : O // RnKappaIndex.Min1 (rel1 1) x ∧ x<k} ≃o
          {x : O // RnKappaIndex.Min1 (R 1) x ∧ x<k} :=
    { toEquiv :=
        { toFun := fun x=>⟨x.val,(minEq _ x.2.2.le).1 x.2.1,x.2.2⟩
          invFun := fun x=>⟨x.val,(minEq _ x.2.2.le).2 x.2.1,x.2.2⟩
          left_inv := fun _=>rfl
          right_inv := fun _=>rfl }
      map_rel_iff' := Iff.rfl }
  have nat' : RnKappaIndex.IsKappaIndex (rel1 1) k (nativeChainIndex d) :=
    ⟨(minEq _ le_rfl).2 N,⟨m.trans e⟩⟩
  obtain ⟨K,C,_⟩ := firstIndex_spec 1 p d
  have f : RnKappaIndex.IsKappaIndex (rel1 1) k (firstIndex 1 p d) := by
    change RnKappaIndex.IsKappaIndex (rel1 1) (kappaVal R (nativeChainIndex d)) (firstIndex 1 p d)
    exact (C.trans (firstRoot_one_eq_native hR d)) ▸ relKappa_spec K
  exact Ordinal.lift_inj.1 ((isKappaIndex_iff_relativeIndex.1 f).2.symm.trans
    (isKappaIndex_iff_relativeIndex.1 nat').2)

/-- A native first-chain index is the first epsilon at which the
native component's μ reaches the now-total canonical relative index. -/
theorem native_firstChain_threshold {R : Rows} (hR : presents (·≤2) false R)
    {β : O} (ba : β<DotAnswerCoreWall.A) (ep : (ω:O)^β=β) (d : ℕ) :
    let p := RelativeBelowEpsilonCaps.addIndec_of_eps ep
    β<nativeChainIndex (d+1) → muVal R β<firstIndex β p d := by
  intro p before
  obtain ⟨ξ,K,C,_,_,H⟩ := terminal_host_iff_mu_ge_exceptional_index hR ba ep (firstTop_spec p.pos d)
  obtain ⟨K',C',_⟩ := firstIndex_spec β p d
  have eq : ξ=firstIndex β p d := by
    have z := congrArg (relativeIndex β) (C.trans C'.symm)
    rw [(isKappaIndex_iff_relativeIndex.1 (relKappa_spec K)).2,
      (isKappaIndex_iff_relativeIndex.1 (relKappa_spec K')).2] at z
    exact Ordinal.lift_inj.1 z
  by_contra! g
  have T := H.2 (eq.symm ▸ g)
  exact before.not_ge ((native_chain_first_terminal_host hR d).2 ⟨ba,ep,T⟩)

#print axioms firstTop_spec
#print axioms firstIndex_strictMono
#print axioms firstTop_spine
#print axioms native_mu_eq_first_relative_index
#print axioms firstTop_one_eq_native
#print axioms firstRoot_one_eq_native
#print axioms firstIndex_one_eq_native
#print axioms native_firstChain_threshold
end LogicUnity.CrossRepo.DotLinkSixCanonicalChains
