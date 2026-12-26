-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3EpsilonRoofMarkConverse; 34 of 54 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofMarkIndex

/-! # DotWalls3EpsilonRoofMarkConverse

2 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof:
`markDepth_multiples`, `mark_self_iff_fixed`.
-/

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion

open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw

open scoped Ordinal

variable {M:O→Prop} {f:O→O}

theorem markDepth_multiples (norm:Order.IsNormal f) (range:∀ a,M (f a)) (d:O) {β:O} (bp:0 < β):
    MarkDepth M d (f (ω^d*β)) := by
  induction d using WellFoundedLT.induction generalizing β with
  | ind d ih =>
    rw [MarkDepth]
    refine ⟨range _,fun e ed b bi=>?_⟩
    have dp:0 < d:=zero_le.trans_lt ed
    obtain ⟨g,eg⟩:=exists_add_of_le ed.le
    have gp:0 < g:=by simpa [eg] using ed
    have eq:ω^d*β=ω^e*(ω^g*β):=by rw [eg,opow_add,mul_assoc]
    have gl:Order.IsSuccLimit (ω^g*β):=Ordinal.isSuccLimit_mul_left
      (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 gp.ne') bp
    have dl:Order.IsSuccLimit (ω^d*β):=Ordinal.isSuccLimit_mul_left
      (Ordinal.isSuccLimit_opow_left Ordinal.isSuccLimit_omega0 dp.ne') bp
    letI:Nonempty (Set.Iio (ω^d*β)):=⟨⟨0,dl.bot_lt⟩⟩
    rw [←dl.iSup_Iio,norm.map_iSup Ordinal.bddAbove_of_small] at bi
    obtain ⟨a,ba⟩:=Ordinal.lt_iSup_iff.mp bi
    have l:a.1 < ω^e*(ω^g*β):=a.2.trans_eq eq
    let t:=a.1/(ω^e)
    have op:0 < (ω:O)^e:=opow_pos _ omega0_pos
    have tl:t < ω^g*β:=(Ordinal.lt_mul_iff_div_lt op.ne').1 l
    have tp:0 < t+1:=zero_le.trans_lt (lt_add_one _)
    have tlt:t+1 < ω^g*β:=gl.add_one_lt tl
    have up:a.1 < ω^e*(t+1):=(Ordinal.lt_mul_iff_div_lt op.ne').2 (lt_add_one _)
    have low:ω^e*(t+1) < ω^d*β:=
      ((Ordinal.isNormal_mul_right op).strictMono tlt).trans_eq eq.symm
    exact ⟨f (ω^e*(t+1)),ba.trans (norm.strictMono up),norm.strictMono low,ih e ed tp⟩

theorem mark_self_iff_fixed (norm:Order.IsNormal f) (range:∀ i,M i↔∃ a,f a=i)
    {i:O} (eps:ω^i=i):MarkDepth M i i↔f i=i:=by
  constructor
  · exact mark_self_fixed norm range eps
  · intro hi
    have D:=markDepth_multiples norm (fun a=>(range (f a)).2 ⟨a,rfl⟩) i (β:=1) zero_lt_one
    rwa [mul_one,eps,hi] at D

end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
