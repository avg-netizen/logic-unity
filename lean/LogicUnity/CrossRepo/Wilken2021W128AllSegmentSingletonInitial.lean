import LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination

namespace LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W31GreedyResolution (floorBase floorBase_le)
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W53EvaluationReferences
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W79ReferenceExtension
open LogicUnity.CrossRepo.Wilken2021W81ReferenceAdmissibility
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W85ReferenceStackRealization
open LogicUnity.CrossRepo.Wilken2021W105ArbitraryWidthUnitStack
open LogicUnity.CrossRepo.Wilken2021W112FirstCoreCompressedTermination (Terminates)
open LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor
open LogicUnity.CrossRepo.Wilken2021W122NoNamedDestination
open LogicUnity.CrossRepo.Wilken2021W123CompleteKappaDestination
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W127AllSegmentCompressedTermination
noncomputable section

theorem unit_le_initial_singleton (p : Grid) (u : O) (G : Good (p++[[u]])) :
    (unit (p++[[u]]) (p.length+1)).value ≤ tEnd u := by
  have pos : 0 < tEnd u := (tEnd_spec (G.pos [u] (by simp) u (by simp))).2.bot_lt
  cases Q : query (tEnd u) (historyAt 0 p) with
  | some a => exact named_unit_le p u Q
  | none =>
    have U := (actual_fresh_unit u Q).1
    rw [show (p++[[u]] : Grid).length=p.length+1 by simp] at U
    rw [U]
    by_cases np : p=[]
    · subst p
      change (fallback [[u]] 1).value ≤ tEnd u
      let z := tEnd u
      let l := (initialSegment [[u]]).1
      have S : signature [[u]]=scan l 1 none [z] := rfl
      by_cases L : z < upsilon l
      · have M : signature [[u]]=[(1,upsilonSeg z)] := by rw [S]; simp [scan,L]
        rw [fallback,M]
        simp
        rw [← max_root]
        exact floorBase_le pos
      · have M : signature [[u]]=[] := by rw [S]; simp [scan,L]
        rw [fallback,M]
        simp
        rw [← max_root]
        exact max_le (le_of_not_gt L) (one_le_iff_pos.2 pos)
    · obtain ⟨S,_,T⟩ := List.isChain_append.1 (chain_links.2 G.links)
      have tail : ∀ a, p.getLast?=some [a] → tEnd u ≤ tEnd a := by
        intro a h
        exact T [a] (by simp [h]) [u] (by simp) a rfl
      have H := fresh_minimum p _ (fun r h => G.rows r (List.mem_append_left _ h)) (chain_links.1 S) Q tail
      have F := exact_fallback p np u H
      have len : (p++[[u]] : Grid).length=p.length+1 := by simp
      rw [← len]
      by_cases low : tEnd u < upsilon (initialSegment p).1
      · exact ((if_pos low ▸ F).1).trans_le (floorBase_le pos)
      · have h : fallback (p++[[u]]) (p++[[u]] : Grid).length=⟨(1,0),max (upsilon (initialSegment p).1) 1⟩ :=
          (if_neg low ▸ F).1
        rw [h]
        exact max_le (le_of_not_gt low) (one_le_iff_pos.2 pos)

theorem stack_cap_le_inf {C : Block} {r : Stack C} (L : r.Legal) : r.cap ≤ infOp r.base := by
  by_cases U : r=.unit
  · rw [U]; rfl
  · exact (r.cap_lt L U).le

theorem all_segment_singleton_start (c : IndexChain) (κ : KappaNuUpsilon c)
    (md : MuDefinedOnRows c.rows) (p : Grid) (u : O) (shape : c.rows=p++[[u]])
    (ct : tEnd u < ω₁) (nz : c.rows ≠ [[0]]) :
    Terminates c.rows := by
  have G : Good (p++[[u]]) := shape ▸ good_regular c κ nz
  let i := p.length+1
  have il : 1 ≤ i := by simp [i]
  have ih : i ≤ c.rows.length := by simp [i,shape]
  have U : (unit c.rows i).value ≤ tEnd u := shape.symm ▸ unit_le_initial_singleton p u G
  have E : endpoint c.rows i 1=tEnd u := by simp [endpoint,nth,entryAt,shape,i]
  obtain ⟨⟨l,L,A⟩,cap⟩ := (refs_admissibility c κ md i il ih).1
  obtain ⟨C,r,R,T,B,F⟩ := realize_anchor L A (U.trans_lt ct)
  have Cap : tEnd u ≤ r.cap := by rw [F]; exact E ▸ cap
  have Below : r.base ≤ tEnd u := B ▸ U
  rcases (Cap.trans (stack_cap_le_inf R)).lt_or_eq with h | h
  · let s : State C := ⟨r,tEnd u,R,Cap,h⟩
    have bu : (unit (p++[[u]]) (p.length+1)).value=s.stack.base := shape ▸ B.symm
    let fr : Frame := .singleton C p u s rfl (G.pos [u] (by simp) u (by simp)) G bu Below (shape ▸ T)
    rw [shape]
    exact frame_termination fr
  · have root : tEnd u∈range upsilon := ⟨_,(upsilon_add_one (C.limit+(C.width:O))).trans
      (r.shared_inf R).symm |>.trans h.symm⟩
    exact ⟨0,c.rows,rfl,shape.symm ▸ singleton_root_stop p u root (shape ▸ U)⟩
end
end LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
open LogicUnity.CrossRepo.Wilken2021W128AllSegmentSingletonInitial
#print axioms unit_le_initial_singleton
#print axioms all_segment_singleton_start
