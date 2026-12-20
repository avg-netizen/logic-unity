import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitCriterion

/-!
# A local positive collapse from a separated interval above D

Take the least high head of a triple ending at p. A signed
separation through any q greater than p turns that triple into
a reflection of every finite set below q. Fixing the labels
before the chosen head, it lands strictly below p.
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

structure FirstAt (p x y : Ω) : Prop where
  start : leastPosCoreI reg ≤ x
  terminal : Fact [x,y,p] 1
  least : ∀ a, leastPosCoreI reg ≤ a → ∀ b, Fact [a,b,p] 1 → x ≤ a

theorem Cut.first_terminal (s : Cut p) (dp : D < p) : ∃ x y, FirstAt reg p x y := by
  let A := {x | D ≤ x ∧ ∃ y, Fact [x,y,p] 1}
  have ne : A.Nonempty := by
    by_contra t
    have v := triple_at_next ((least_blocks reg).stopped reg) dp (cov_step reg p)
      ⟨dp.le,Local.of_covers (leastPosCoreI_posCoreI reg)⟩
      (fun _ i _ h => t ⟨_,i,_,h⟩)
    exact lt_irrefl p (s v (by simp) ⟨D,by simp,dp⟩ p (by simp))
  have t := wellFounded_lt.min_mem A ne
  obtain ⟨y,j⟩ := t.2
  exact ⟨_,y,t.1,j,fun _ i _ k => wellFounded_lt.min_le (s:=A) ⟨i,_,k⟩⟩

theorem FirstAt.across (v : FirstAt reg p x y)
    (s : Separates p (Set.Iic q)) (pq : p ≤ q) : Fact [x,y,q] 1 := by
  obtain ⟨a,b⟩ := triple_shape v.terminal
  exact (s.terminal (xs:=[x,y]) (by simp [a.trans b,b]) le_rfl pq pq le_rfl).mp v.terminal

theorem FirstAt.high (v : FirstAt reg p x y)
    (s : Separates p (Set.Iic q)) (pq : p < q) : D < x := by
  refine v.start.lt_of_ne ?_
  intro e
  have k := sparse_of_stopped ((least_blocks reg).stopped reg)
  rw [e] at k
  exact (k.triple_covBy (v.across reg s pq.le)).2 (triple_shape v.terminal).2 pq

theorem FirstAt.collapse (v : FirstAt reg p x y)
    (s : Separates p (Set.Iic q)) (pq : p ≤ q) : Local x p q := by
  rcases pq.eq_or_lt with rfl|j
  · exact Local.of_le le_rfl
  have dx := v.high reg s j
  obtain ⟨xy,yp⟩ := triple_shape v.terminal
  intro F lim
  let G := insert D (insert x (insert y (insert p F)))
  have i : D ∈ G := by simp [G]
  have a : x ∈ G := by simp [G]
  have b : y ∈ G := by simp [G]
  have c : p ∈ G := by simp [G]
  have sub : F ⊆ G := fun _ m => by simp [G,m]
  have u (z) (m : z ∈ G) : z < q := by
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|rfl|m
    exacts [dx.trans (xy.trans (yp.trans j)),xy.trans (yp.trans j),yp.trans j,j,lim _ m]
  obtain ⟨f,k,e,w⟩ := (triple_iff xy (yp.trans j)).mp (v.across reg s pq) G b u
  have left := (k.2.1 _ i dx).symm.trans_lt (k.1 _ i _ a dx)
  have lt := (k.1 _ a _ b xy).trans_eq e
  have bound (z) (m : z ∈ G) (h : p ≤ z) : f z < p := by
    by_contra! no
    have t := (s.terminal (xs:=[x,y]) (by simp [xy.trans yp,yp]) le_rfl pq h
      (u _ m).le).mp v.terminal
    have r := k.2.2 [x,y,z] 1 (by simp [a,b,m]) t
    simp only [List.map_cons,List.map_nil,e] at r
    have xp := xy.trans yp
    have l := (s.terminal (xs:=[f x,x]) (by simp [lt.trans xp,xp]) no
      (w _ m).le le_rfl pq).mp r
    exact lt.not_ge (v.least _ left.le _ l)
  refine ⟨f,posCopy_mono_subset k sub,?_⟩
  intro z m
  rcases lt_or_ge z p with t|t
  exacts [(k.1 _ (sub m) _ c t).trans (bound _ c le_rfl),bound _ (sub m) t]

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.first_terminal
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstAt.high
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FirstAt.collapse

