import LogicUnity.CrossRepo.ImageCoreCofinalLiftVariableRows

/-!
# Geometric constraints on varying rows

A recurring false row must be a completion. Its head reaches
strictly beyond the entire finite successor string at its pivot.
For both signs every proper label lies in a reach interval above
all finite first-limit iterates from the jump root.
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


open ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
local notation "R" => reachRoot reg

theorem RecurringFailure.suitable (s : RecurringFailure d xs l) :
    Suitable (xs ++ [d]) l := of_not_not fun v => s.2 (s.1.nonsuitable v)

theorem RecurringFailure.long (s : RecurringFailure d xs l) : l < xs.length := by
  have t := s.suitable.2
  have e : xs.length = 2*l := by simpa using s.suitable.1
  omega

theorem RecurringFailure.escapes (s : RecurringFailure D xs l) (hd : xs.head? = some a) :
    EscapeAt D a :=
  (escape_iff (leastPosCoreI_posCoreI reg) (s.1.below _ (List.mem_of_head? hd))).mpr
    (fun k => s.2 (k _ _ hd s.1))

theorem RecurringFailure.beyond (s : RecurringFailure D xs l)
    (hd : xs.head? = some a) (i : xs[l]? = some b) :
    Beyond reg a b D :=
  ⟨s.1.below _ (List.mem_of_head? hd),recurring_pivot s.1 hd i,
    reachMax_lt_D reg (s.1.below _ (List.mem_of_head? hd))⟩

theorem RecurringFailure.strict (s : RecurringFailure D xs l)
    (hd : xs.head? = some a) (i : xs[l]? = some b) :
    crest reg b < E a := by
  by_contra! v
  have t := s.beyond reg hd i
  have safe : Safe a (crest reg b) :=
    fun e h k _ j => (safe_reachMax t.1 e h k _ j).trans_le v
  obtain ⟨y,_,u⟩ := s.1.first
  have sz : Suitable (xs ++ [y]) l := ⟨by simpa using s.suitable.1,s.suitable.2⟩
  exact s.2 ((finite_pivot_iff u sz hd safe i (t.gap.trans t.2.2.le)).mpr t.2.1)

theorem Varies.long (s : Varies D xs l) : l < xs.length :=
  s.elim (fun v => v.nontrivial reg) RecurringFailure.long

theorem Varies.terminal (s : Varies D xs l) (hd : xs.head? = some a) :
    TerminalHead reg J a := by
  rcases s with v|v
  · obtain ⟨e,t⟩ := v.terminal reg hd
    exact ⟨(lt_crest reg _).le.trans ((cov_step reg _).1.le.trans e),t⟩
  exact escape_terminal reg (v.escapes reg hd)

theorem Varies.interval (s : Varies D xs l) (hd : xs.head? = some a)
    (i : x ∈ xs) : a ≤ x ∧ x < E a := by
  obtain ⟨y,h⟩ : ∃ y, Fact (xs ++ [y]) l := by
    rcases s with v|v
    · exact ⟨_,v.1⟩
    obtain ⟨y,_,u⟩ := v.1.first
    exact ⟨y,u⟩
  have t := s.terminal reg hd
  obtain ⟨_,b,u⟩ := t
  have ad := (triple_shape u).1.trans (triple_shape u).2
  refine ⟨?_,proper_strict h (s.long reg) hd ad _ i⟩
  cases xs with
  | nil => simp at i
  | cons z ys =>
    simp only [List.head?_cons,Option.some.injEq] at hd
    subst z
    rcases List.mem_cons.mp i with rfl|i
    · exact le_rfl
    exact ((List.pairwise_cons.mp
      (List.pairwise_append.mp (fact_shape h).1).1).1 _ i).le

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RecurringFailure.escapes
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RecurringFailure.strict
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Varies.terminal
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Varies.interval

