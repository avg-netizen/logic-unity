import LogicUnity.CrossRepo.ImageCoreCrossingClip

/-!
# Full terminal descent along an interval consisting entirely of cuts
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T

namespace TailStart

variable (B : TailStart reg p d) (C : Cut d)
include B C

theorem transfer (pv : p ≤ v) (vy : v < y) (yd : y ≤ d)
    (ih : ∀ x, p ≤ x → x < v → DescendsTo (botI reg) p d x) :
    Transfers (botI reg) p y v := by
  intro xs l ne lo r F lim
  obtain ⟨A,u,P0⟩ := B.protect reg C F
  have small : ∀ t ∈ F ∪ A, t < y := by
    intro a i
    exact (Finset.mem_union.mp i).elim (fun j => (lim _ j).trans vy)
      (fun j => ((u _ j).trans pv).trans_lt vy)
  obtain ⟨f,h,m,w,j,k⟩ := bounded_refl
    (fun _ i => ((lo _ i).2.trans_le pv).trans vy) r small
  have V : PosCopy (botI reg) (F ∪ A) f :=
    ⟨m,fun x _ b => (b.not_ge (botI_le reg x)).elim,fun _ _ s t => k _ _ t s⟩
  have sub : F ⊆ F ∪ A := Finset.subset_union_left
  have U := P0 f _ Finset.subset_union_right sub V (fun _ i => (h _ i).trans_le yd)
  obtain ⟨M,H⟩ := B.trim reg C pv (vy.le.trans yd) (posCopy_mono_subset V sub)
    lim (fun _ i => (h _ (sub i)).le.trans yd) U ih
  refine ⟨_,M.1,?_,?_,fun ys n old o => ⟨M.2.2 _ _ o old.1,?_⟩⟩
  · intro a i t
    have s := List.head_mem ne
    exact (trimOutput.low ((t _ s).trans (lo _ s).2)).trans (w _ (sub i) t)
  · intro n a b i t e
    exact (trimOutput.low (lo _ (List.mem_of_getElem? t)).2).trans (j _ _ _ i t (sub e))
  intro a i
  obtain ⟨_,q,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? i)
  exact H _ (o _ q)

theorem down (pv : p ≤ v) : DescendsTo (botI reg) p d v := by
  induction v using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h v ih =>
    intro y vy yd xs l lim h
    rcases vy.eq_or_lt with rfl|e
    · exact h
    exact (B.transfer reg C pv e yd (fun t a b => ih t b a)).down (B.cut reg C) pv lim h

end TailStart

include reg in
/-- There is no restriction on the old prefix except that it fits below
the new roof. This includes completion and its pointer clause. -/
theorem descend_cuts (C : ∀ t, v ≤ t → t ≤ d → Cut t) (vy : v ≤ y) (yd : y ≤ d)
    (lo : ∀ a ∈ xs, a < v) (h : Fact (xs ++ [y]) l) : Fact (xs ++ [v]) l := by
  obtain ⟨p,B⟩ := tail_start reg d
  have U : Cut d := C _ (vy.trans yd) le_rfl
  have m := B.bound reg (q := v) (fun _ k e => C _ k e.le)
  rcases lt_or_ge l xs.length with n|n
  · have i := B.proper reg U h n (fun _ j => (lo _ j).trans_le (vy.trans yd))
    exact B.down reg U m _ vy yd _ _ (fun _ j => ⟨botI_le reg _,i _ j⟩) h
  exact (fact_iff_shape_of_len_lt (by simp;omega)).mpr (shape_smaller (fact_shape h) lo)

#print axioms TailStart.transfer
#print axioms TailStart.down
#print axioms descend_cuts

end LogicUnity.CrossRepo.ImageCoreCofinalLift
