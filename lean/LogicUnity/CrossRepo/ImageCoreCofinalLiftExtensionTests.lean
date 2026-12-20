import LogicUnity.CrossRepo.ImageCoreCofinalLiftReflectionParts

/-!
# A positive extension test for each negative interior row

One designated test is missing at the source. It becomes true
at any positive placement adding the row, as soon as the support
of the test has been included. The test asks only for a finite
positive placement strictly below the roof or a singleton reply
using two longer rows.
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


inductive ExtensionTest (Ω : Type u) where
| shift (ys : List Ω) (n : ℕ) (G : Finset Ω)
| reply (a : Ω)

namespace ExtensionTest

def support [LinearOrder α] : ExtensionTest α → Finset α
| .shift _ _ G => G
| .reply a => {a}

def valid (d c : Ω) (xs : List Ω) (l : ℕ) : ExtensionTest Ω → Prop
| .shift ys n G => Part xs l ys n ∧ Challenge d c G
| .reply a => Suitable (xs ++ [c]) l ∧ d < a ∧ a < c ∧ ReqAt (xs ++ [c]) l [a]

def holds (d c : Ω) (xs : List Ω) (l : ℕ) (f : Ω → Ω) : ExtensionTest Ω → Prop
| .shift ys n G => ShiftsAt d c ys n G f
| .reply a => RepliesAt c xs l a f

variable {T : ExtensionTest Ω}

omit [WellFoundedLT Ω] in
theorem below (v : T.valid d c xs l) (i : x ∈ T.support) : d ≤ x ∧ x < c := by
  cases T with
  | shift => exact v.2.2 _ i
  | reply a =>
    rw [show x = a from Finset.mem_singleton.mp i]
    exact ⟨v.2.1.le,v.2.2.1⟩

theorem forced (v : T.valid d c xs l) (lim : ∀ z ∈ xs, d < z ∧ z < c)
    (sub : ∀ x ∈ xs ++ [c], x ∈ H) (j : T.support ⊆ H) (k : PosCopy d H f)
    (t : Fact ((xs ++ [c]).map f) l) : T.holds d c xs l f := by
  cases T with
  | shift ys n G =>
    obtain ⟨p,u⟩ := v
    apply shifts_in_image u (sub _ (List.mem_append_right _ (List.mem_singleton_self _))) j _
      k (part_in_image t p)
    exact fun _ i => ⟨sub _ (List.mem_append_left _ (p.sub _ i)),lim _ (p.sub _ i)⟩
  | reply a =>
    exact reply_in_image v.1 v.2.2.2 sub (j (Finset.mem_singleton_self a)) k t

theorem missing (s : Cut d) (reach : OpenReach d c) (dc : d < c)
    (lim : ∀ z ∈ xs, d < z ∧ z < c) (sh : ShapedFacts.Shape (xs ++ [c]) l)
    (no : ¬Fact (xs ++ [c]) l) :
    ∃ T : ExtensionTest Ω, T.valid d c xs l ∧ ¬ T.holds d c xs l id := by
  by_cases v : Basic (BelowR Fact c) c (xs ++ [c]) l
  · obtain ⟨h,a,i,j,t,n⟩ := missing_reply v lim no
    exact ⟨.reply a,⟨h,i,j,t⟩,n⟩
  rw [basic_parts sh] at v
  push Not at v
  obtain ⟨ys,n,p,r⟩ := v
  obtain ⟨G,u,k⟩ := failed_shift s reach dc (fun _ i => lim _ (p.sub _ i)) r
  exact ⟨.shift ys n G,⟨p,u⟩,k⟩

end ExtensionTest

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExtensionTest.below
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExtensionTest.forced
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ExtensionTest.missing

