import LogicUnity.CrossRepo.ImageCoreCofinalLiftRootDescent

/-!
# Preventing movement of the end of a component

Once the root cannot move down, a finite witness also prevents
the final reached point from moving down. A putative decrease
would preserve all low terminal rows after restoring the lower
parameters, contradicting maximality of reach.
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
variable {reg : Reg Ω}
local notation "E" => reachMax reg
local notation "D" => leastPosCoreI reg

theorem Wall.end_floor (u : Wall reg r A) (rd : r < D) (s : Cut r)
    (v : PosCopy b H f) (sub : A ⊆ H) (i : r ∈ H) (j : E r ∈ H)
    (up : r ≤ f r) : E r ≤ f (E r) := by
  by_contra! t
  let L := A.filter (· < r)
  let R := A.filter (r ≤ ·)
  have eq : L ∪ R = A := by ext a; simp [L,R,← and_or_left,lt_or_ge a r]
  have sr : R ⊆ H := fun _ k => sub (Finset.mem_filter.mp k).1
  have lo (a) (k : a ∈ L) : a < r := (Finset.mem_filter.mp k).2
  have hi (a) (k : a ∈ R) : r ≤ a := (Finset.mem_filter.mp k).2
  have m (a) (k : a ∈ R) : a ≤ E r := u.1 _ (Finset.mem_filter.mp k).1
  have after (a) (k : a ∈ R) : r ≤ f a := up.trans ((hi _ k).lt_or_eq.elim
    (fun l => (v.1 _ i _ (sr k) l).le) (fun e => (congrArg f e).le))
  have before (a) (k : a ∈ R) : f a < E r :=
    (m _ k).lt_or_eq.elim (fun l => (v.1 _ (sr k) _ j l).trans t) (fun e => (congrArg f e).trans_lt t)
  have k := posCopy_mono_subset v sr
  have h : PosCopy r R f := ⟨k.1,fun _ i l => (l.not_ge (hi _ i)).elim,k.2.2⟩
  have w := reach_reachMax reg rd
  have paste := s.paste lo hi (fun _ i _ j => (lo _ i).trans_le (after _ j)) h
    (fun _ i _ _ q => by
      rw [s.low_type lo w (after _ i) (before _ i).le,← s.low_type lo w (hi _ i) (m _ i)]
      exact q)
  rw [eq] at paste
  apply u.2 _ paste
  intro a l
  split
  · next z => exact z.trans_le w.1
  · next z => exact before a (Finset.mem_filter.mpr ⟨l,le_of_not_gt z⟩)

theorem RootFloor.end_floor (s : RootFloor b z r) (rd : r < D) (c : Cut r) :
    Floor b z (E r) := by
  obtain ⟨G,h,i,k⟩ := s
  obtain ⟨A,w⟩ := exists_wall rd
  let H := insert (E r) (G ∪ A)
  have sg : G ⊆ H := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have sa : A ⊆ H := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have j : E r ∈ H := Finset.mem_insert_self _ _
  refine ⟨H,?_,j,fun _ v t => w.end_floor rd c v sa (sg i) j
    (k _ (posCopy_mono_subset v sg) (fun _ l => t _ (sg l)))⟩
  intro a q
  rcases Finset.mem_insert.mp q with l|l
  · exact l.le
  rcases Finset.mem_union.mp l with l|l
  · exact (h _ l).elim (fun t => t.trans (le_reachMax reg rd)) (reach_le_reachMax reg rd)
  exact w.1 _ l

theorem RootFloor.past (s : RootFloor b z r) (rd : r < D) (c : Stopped r) :
    Floor b z (reachBound reg r) :=
  (s.end_floor rd (cut_of_stopped c)).step (reachMax_covBy_reachBound reg rd)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Wall.end_floor
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RootFloor.end_floor
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RootFloor.past

