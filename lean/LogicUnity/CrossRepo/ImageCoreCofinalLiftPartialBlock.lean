import LogicUnity.CrossRepo.ImageCoreCofinalLiftAnchoredRoot

/-!
# A crossing can occur only in a final partial stride

At a first pin ancestor with an exact endpoint all pins from
earlier heads stop strictly below the ancestor. In a true joint
row every proper multiple of the stride is therefore below it.
Any remaining crossing has a proper source above the cut aligned
to a target strictly below it.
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


variable {reg : Reg Ω}

namespace AtEnd

variable (s : AtEnd reg x q)
include s

theorem multiple (h : Fact (xs ++ [z]) l) (hd : xs.head? = some a)
    (ax : a < x) (u : n*l < xs.length) : xs[n*l] < x := by
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
  by_cases e : n = 0
  · simpa [e,hd] using ax
  have k := multiple_triple h (c:=z) List.getLast?_concat (n:=n)
    (by omega) (by simp;omega)
  rw [List.getElem_append_left (by omega),List.getElem_append_left u,hd] at k
  exact s.bound reg _ ax ⟨_,k⟩

theorem below_complete (h : Fact (xs ++ [z]) l) (hd : xs.head? = some a)
    (ax : a < x) (i : m < xs.length) (u : m ≤ n*l) (t : n*l < xs.length) :
    xs[m] < x :=
  (low_of_at (List.pairwise_append.mp (fact_shape h).1).1 t u le_rfl).trans_lt
    (s.multiple h hd ax t)

theorem targets (h : Fact (xs ++ [z]) l) (hd : xs.head? = some a)
    (ax : a < x) (i : m+l < xs.length) : xs[m]'(by omega) < x := by
  obtain ⟨k,j,t⟩ := previous_multiple (m:=m+1) (by omega) (fact_shape h).2.1
  have u : (k+1)*l = k*l+l := Nat.succ_mul _ _
  exact s.below_complete h hd ax _ (n:=k+1) (by omega) (by omega)

theorem unit_stride (h : Fact (xs ++ [z]) 1) (hd : xs.head? = some a)
    (ax : a < x) : ∀ y ∈ xs, y < x := by
  intro y i
  obtain ⟨j,v,rfl⟩ := List.mem_iff_getElem.mp i
  exact s.below_complete h hd ax v (n:=j) (by omega) (by omega)

theorem final_block (h : Fact (xs ++ [z]) l) (hd : xs.head? = some a)
    (ax : a < x) (i : m < xs.length) (u : x ≤ xs[m]) :
    2 ≤ l ∧ ∃ n, n*l < m ∧ m < n*l+l ∧ xs.length ≤ n*l+l := by
  have t := (fact_shape h).2.1
  have mpos : 0 < m := by
    by_contra! w
    exact u.not_gt (s.below_complete h hd ax i (n:=0) (by omega) (by omega))
  obtain ⟨k,j,e⟩ := previous_multiple mpos t
  have less : m < k*l+l := e.lt_of_ne (fun w =>
    u.not_gt (s.below_complete h hd ax i (n:=k+1) (by rw [Nat.succ_mul];omega)
      (by rw [Nat.succ_mul];omega)))
  have stop : xs.length ≤ k*l+l := le_of_not_gt (fun w =>
    u.not_gt (s.below_complete h hd ax i (n:=k+1) (by rw [Nat.succ_mul];omega)
      (by rw [Nat.succ_mul];omega)))
  exact ⟨by omega,k,j,less,stop⟩

end AtEnd

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.AtEnd.multiple
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.AtEnd.targets
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.AtEnd.unit_stride
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.AtEnd.final_block
