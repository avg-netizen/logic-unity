import LogicUnity.CrossRepo.Wilken2021W148LambdaWindowCommute
namespace LogicUnity.CrossRepo.Wilken2021W149LambdaCriticalFlags
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W43CanonicalLambda
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation (O)
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa (segmentLambda)
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W97MaximalEpsilonBlock
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (log_notzero)
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W147AlphaPlusWindowClosure
open LogicUnity.CrossRepo.Wilken2021W148LambdaWindowCommute
noncomputable section

private theorem interior_segment {C : Block} {x : O} (lo : C.floor < x) (hi : x < infOp C.floor) :
    segmentLambda x=lambdaOp (baseΩ C.floor) (baseΩ x) x := by
  have ulo : upsilon (C.limit+(C.width:O)) < x := (le_max_left _ _).trans_lt lo
  have uhi : x < upsilon (C.limit+(C.width:O)+1) := hi.trans_eq (upsilon_add_one _).symm
  have n : ¬∃ i, x=upsilon i := by
    rintro ⟨i,eq⟩
    rw [eq] at ulo uhi
    exact (upsilon_strictMono.lt_iff_lt.1 ulo).not_ge
      (Order.lt_add_one_iff.1 (upsilon_strictMono.lt_iff_lt.1 uhi))
  rw [LogicUnity.CrossRepo.Wilken2021W50CriticalKappa.segmentLambda,
    if_neg (fun ⟨i,e⟩ => n ⟨i+1,e⟩)]
  simp [LogicUnity.CrossRepo.Wilken2021W31GreedyResolution.floorBase,Block.floor,upsilonSeg_unique C.valid ulo.le uhi]

theorem relative_flags {t x : O} (te : IsEps t) (xe : IsEps x)
    (tx : t < x) (xi : x < infOp t) :
    let y := lambdaOp (baseΩ t) (baseΩ x) x
    y ≠ 0 ∧ y < infOp t ∧
    chiExt (baseΩ t) (tEnd y) = chiExt (baseΩ t) x ∧
    (chiExt (baseΩ t) x = 1 → chiExt (baseΩ x) (tEnd y) = 0) := by
  let Ω := baseΩ t
  let A := baseΩ x
  let L := baseLadder (.inr te)
  let M := baseLadder (.inr xe)
  let y := lambdaOp Ω A x
  have T := evalTheta (.inr te) (epsP₁₉ xe) tx.le xi
  have D := epsilon_delta_ne_zero (.inr te) xe tx T
  have F := infOp_eq_of_mem_Ico (.inr te) (.inr xe) tx.le xi
  have yi : y < infOp t := (lambda_in_segment (.inr te) xe tx xi).trans_eq F
  have tp : ω ^ Ω 0 = Ω 0 := by change ω ^ baseΩ t 0 = baseΩ t 0; rwa [baseΩ_zero]
  have xp : Ω 0 < x := by change baseΩ t 0 < x; rwa [baseΩ_zero]
  have z0 : y ≠ 0 := fun z => (lambdaOp_eq_zero_iff L M (baseΩ_zero x) tp T xp).1 z
    ⟨x,xe.symm,isSuccLimit_of_isPrincipal_add (one_lt_of_eps xe) (principal_of_eps xe)⟩
  have zi := (tEnd_le z0).trans_lt yi
  have ch : chi Ω y=chi Ω x := lemma_3_5a_lambda L tp M (baseΩ_zero x) T xp
  refine ⟨z0,yi,(chiExt_of_ne zi.ne).trans
    ((chi_tEnd L z0).symm.trans (ch.trans (chiExt_of_ne xi.ne).symm)),?_⟩
  intro f
  have hχ : chi Ω x=1 := (chiExt_of_ne xi.ne).symm.trans f
  have za : tEnd y < infOp x := zi.trans_eq F.symm
  rw [chiExt_of_ne za.ne,← chi_tEnd M z0]
  by_cases z : zetaDeg Ω x=0
  · apply chi_eq_zero_iff.mpr
    intro hit
    have C := chi_eq_one_iff.mpr hit
    have eq : y=iotaT Ω A (argD Ω x) := by unfold y; rw [lambdaOp_of_eps D,z,add_zero]
    have D0 : argD Ω (A 0) ≠ 0 := by change argD (baseΩ t) (baseΩ x 0) ≠ 0; rwa [baseΩ_zero]
    have TT : IsTheta0 Ω (A 0) := by simpa only [A,baseΩ_zero] using T
    have ar : TRestr Ω (A 0) (argD Ω x) := by
      simpa only [A,baseΩ_zero] using argD_mem_TRestr L T
    have zχ := lemma_3_5b L M TT D0 ar (eq ▸ C)
    have u : Ω 0 < x := by change baseΩ t 0 < x; rwa [baseΩ_zero]
    have r := chi_of_isTheta0 L T u
    rw [if_pos z,zχ] at r
    exact zero_ne_one (r.symm.trans hχ)
  · unfold y
    rw [lambdaOp_of_eps D, chi_add M _ z]
    apply chi_of_lt
    rw [baseΩ_zero]
    exact (zetaDeg_le_argE _).trans_lt (argE_lt_self L T)

theorem segment_flags {C : Block} {a x : O} (ae : IsEps a) (xe : IsEps x)
    (fa : C.floor ≤ a) (ax : a < x) (xi : x < infOp C.floor)
    (window : C.floor < a → x < alphaPlus (baseΩ C.floor) a) :
    let y := segmentLambda x
    y ≠ 0 ∧ y < infOp a ∧
    chiExt (baseΩ a) (tEnd y) = chiExt (baseΩ a) x ∧
    (chiExt (baseΩ a) x = 1 → chiExt (baseΩ x) (tEnd y) = 0) := by
  rw [interior_segment (fa.trans_lt ax) xi]
  have ai := ax.trans xi
  have f := infOp_eq_of_mem_Ico C.floorE (.inr ae) fa ai
  by_cases eq : C.floor = a
  · rw [eq]
    exact relative_flags ae xe ax (xi.trans_eq f.symm)
  · rw [lambda_window C.floorE ae xe (fa.lt_of_ne eq) ai ax (window (fa.lt_of_ne eq))]
    exact relative_flags ae xe ax (xi.trans_eq f.symm)

#print axioms relative_flags
#print axioms segment_flags
end
end LogicUnity.CrossRepo.Wilken2021W149LambdaCriticalFlags
