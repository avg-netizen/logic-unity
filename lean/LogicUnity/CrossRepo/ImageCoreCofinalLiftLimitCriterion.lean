import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitTerminal

/-!
# Exact signed coverage by testing only high component starts

Once the high signs are right, every remaining test is a negative
recurring row with all proper parameters low. It suffices to avoid
that row at the first label of each component. These are actual cuts.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

open Filter
variable {U : Ultrafilter (Ω → Ω)}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "R" => reachRoot reg

def TerminalFault (U : Ultrafilter (Ω → Ω)) (p : Ω) :=
  D ≤ p ∧ Initial reg U p ∧
    ∃ xs l, (∀ z ∈ xs, z < D) ∧ RecurringFailure D xs l ∧ LimitFact U (xs ++ [p]) l

theorem Coherent.mixed (h : Coherent D U) (e : ExactHigh D U) (t : ExtraSign U zs l) :
    ∃ p, TerminalFault reg U p := by
  have sh := h.shape t.2
  have n : l+2 ≤ zs.length :=
    le_of_not_gt fun b => t.1 ((fact_iff_shape_of_len_lt b).mpr sh)
  have m : ¬ ∀ x ∈ zs, D ≤ x := fun v => t.1 (e _ _ v t.2)
  push Not at m
  have low := (h.initial reg).limit_cut reg h t.2 n m
  have ne := List.ne_nil_of_length_pos (show 0 < zs.length by omega)
  have a : ∃ xs y, zs = xs ++ [y] := ⟨_,_,(List.dropLast_append_getLast ne).symm⟩
  obtain ⟨xs,y,rfl⟩ := a
  rw [List.dropLast_concat] at low
  have u : D ≤ y := by
    by_contra! j
    exact t.1 ((h.fixed (fun _ i => (List.mem_append.mp i).elim (low _)
      (fun k => (List.mem_singleton.mp k).trans_lt j))).mp t.2)
  obtain ⟨p,dp,_,s,v⟩ := h.base reg u
  have z := (s.terminal reg h v (l:=l) (fun _ i => (low _ i).trans_le dp)).mp t.2
  exact ⟨p,dp,s,xs,l,low,⟨(h.returns reg dp low z).recurs,fun k =>
    t.1 (((separates_D reg).terminal low le_rfl trivial u trivial).mp k)⟩,z⟩

theorem limit_criterion : CoreI D ↔
    ∃ U, Coherent D U ∧ ExactHigh D U ∧ ∀ p, ¬TerminalFault reg U p := by
  rw [coherent_signed_iff]
  constructor
  · rintro ⟨U,h,k⟩
    refine ⟨U,h,fun _ _ _ => k _ _,?_⟩
    rintro p ⟨dp,_,xs,l,low,v,t⟩
    exact v.2 (((separates_D reg).terminal low dp trivial le_rfl trivial).mp (k _ _ t))
  rintro ⟨U,h,k,n⟩
  refine ⟨U,h,?_⟩
  intro zs l v
  by_contra a
  obtain ⟨p,t⟩ := h.mixed reg k (zs:=zs) (l:=l) ⟨a,v⟩
  exact n p t

theorem TerminalFault.cut (h : Coherent D U) (t : TerminalFault reg U p) : Cut p :=
  t.2.1.cut reg h

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.mixed
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.limit_criterion
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.TerminalFault.cut
