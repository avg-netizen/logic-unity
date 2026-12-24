
import LogicUnity.CrossRepo.DotIClosureSignedSpliceTerminalEscape

namespace LogicUnity.CrossRepo.DotIClosureSignedSplice
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open Filter
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
local notation "S" => stageOneI reg
variable {b c q : Ω} {xs : List Ω} {l : ℕ} {U : Ultrafilter (Ω→Ω)}
variable {F : Finset Ω} {f g : Ω→Ω}

/-- No continuity ansatz: actual external roofs of a signed limit
are cofinal in S, so true reset terminal rows really recur there. -/
theorem terminal_reset_recurs (u : BlockSplit reg b c U)
    (v : SignedLimit b S U) (proper : ∀ z∈xs,z<c)
    (qS : S≤q) (T : ∀ᶠ f in U.toFilter,
      Fact ((xs++[q]).map (spliceAt c id f)) l) :
    Recurs S xs l := by
  classical
  have cq := u.internal.le.trans qS
  have U' : ∀ᶠ f in U.toFilter,Fact (xs++[f q]) l :=
    T.mono fun f Q=>by
      have eq : (xs++[q]).map (spliceAt c id f)=xs++[f q] := by
        rw [List.map_append,List.map_singleton]
        congr 1
        · exact (List.map_congr_left (g:=id) (fun z hz=>if_pos (proper _ hz))).trans (List.map_id _)
        · simp [spliceAt,not_lt.mpr cq]
      exact eq ▸ Q
  intro F low
  have A : ∀ᶠ f in U.toFilter,∀ z∈F,z<f q := by
    apply (eventually_all_finset F).mpr
    intro z hz
    exact v.external reg (low _ hz) qS
  have B : ∀ᶠ f in U.toFilter,f q<S := (v {q}).mono fun _ k=>k.2 q (Finset.mem_singleton_self _)
  obtain ⟨f,Q,L,M⟩:=(U'.and (B.and A)).exists
  exact ⟨f q,L,M,Q⟩

/-- A gain on a nonsuitable terminal-only splice cannot occur at
the actual stage roof S, or at any external roof reached from S. -/
theorem terminal_gain_no_reached_roof (u : BlockSplit reg b c U)
    (v : SignedLimit b S U) (proper : ∀ z∈xs,z<c)
    (qS : S≤q) (R : Reach S q)
    (N : ¬Fact (xs++[q]) l) (ns : ¬Suitable (xs++[q]) l) :
    ¬(∀ᶠ f in U.toFilter,Changed c (xs++[q]) l id f) := by
  intro C
  have T : ∀ᶠ f in U.toFilter,Fact ((xs++[q]).map (spliceAt c id f)) l :=
    C.mono fun _ h=>Classical.byContradiction
      (fun Q=>h ⟨fun w=>(N w).elim,fun w=>(Q w).elim⟩)
  have E := terminal_reset_recurs reg u v proper qS T
  exact N (lift_fact R (E.nonsuitable (by simpa [Suitable] using ns)))

/-- At any actual pair of full signed columns with a sole external
roof, a negative diagonal and positive mixed row force nonreach
from the smaller external roof to the larger. -/
theorem terminal_pair_neg_nonreach (qS : S≤q) (proper : ∀ z∈xs,z<c)
    (cq : c≤q) (supp : ∀ z∈xs++[q],z∈F)
    (C : Copy b F f) (E : ExternalDesc reg F f g)
    (N : ¬Fact (xs++[q]) l) (V : Changed c (xs++[q]) l f g) :
    ¬Reach (g q) (f q) := by
  intro R
  have M : Fact ((xs++[q]).map (spliceAt c f g)) l :=
    Classical.byContradiction (fun Q=>V ⟨fun h=>(N h).elim,fun h=>(Q h).elim⟩)
  have eq : (xs++[q]).map (spliceAt c f g)=xs.map f++[g q] := by
    rw [List.map_append,List.map_singleton]
    congr 1
    · exact List.map_congr_left fun z hz=>if_pos (proper _ hz)
    · simp [spliceAt,not_lt.mpr cq]
  have T := lift_fact R (eq ▸ M)
  exact N ((C.2.2 _ _ supp).mpr (by simpa only [List.map_append,List.map_singleton] using T))

/-- For the other sign, a reached smaller roof is possible only
if the actual low head itself reaches that roof. Otherwise native
Safe forces equality of the terminal signs. -/
theorem terminal_pair_pos_reach (qS : S≤q) (proper : ∀ z∈xs,z<c)
    (cq : c≤q) (supp : ∀ z∈xs++[q],z∈F)
    (C : Copy b F f) (M : OrderedSplice c F f g)
    (E : ExternalDesc reg F f g) (T : Fact (xs++[q]) l)
    (V : Changed c (xs++[q]) l f g)
    {h : Ω} (hd : xs.head?=some h) (R : Reach (g q) (f q)) :
    Reach (f h) (g q) := by
  by_contra N
  have lo (z) (hz : z∈xs.map f) : z<g q := by
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz
    exact M _ (supp _ (List.mem_append_left _ hx)) (proper _ hx)
      _ (supp _ (by simp)) cq
  have hd' : (xs.map f).head?=some (f h) := by simp [List.head?_map,hd]
  have safe : Safe (f h) (g q) := safe_of_stop (lo _ (List.mem_of_head? hd')).le N
  have T' : Fact (xs.map f++[f q]) l := by
    simpa only [List.map_append,List.map_singleton] using (C.2.2 _ _ supp).mp T
  have L := (R.interval R.1 le_rfl safe hd' lo).mp T'
  have eq : (xs++[q]).map (spliceAt c f g)=xs.map f++[g q] := by
    rw [List.map_append,List.map_singleton]
    congr 1
    · exact List.map_congr_left fun z hz=>if_pos (proper _ hz)
    · simp [spliceAt,not_lt.mpr cq]
  exact V ⟨fun _=>eq.symm ▸ L,fun _=>T⟩

#print axioms terminal_reset_recurs
#print axioms terminal_gain_no_reached_roof
#print axioms terminal_pair_neg_nonreach
#print axioms terminal_pair_pos_reach
end LogicUnity.CrossRepo.DotIClosureSignedSplice
