import LogicUnity.CrossRepo.ImageCoreCofinalLiftBeforeCut

/-!
# What a signed gap implies for every diagram before the next cut

Either every such positive diagram occurs strictly more than
two steps below the gap or a fixed positive diagram separates
the terminal profiles of D from all its late accommodating cuts.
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


variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

def LateClosed (G : Finset Ω) (z : Ω) :=
  ClosedRoom G (leastPosCoreI reg) ∧
    ∀ q, Pin (leastPosCoreI reg) q → FitsClosed G (leastPosCoreI reg) q → z ≤ run reg q 2

def ShortPositive (d z : Ω) (G : Finset Ω) :=
  ∃ q, d ≤ q ∧ run reg q 2 < z ∧ FitsClosed G d q

theorem Gap.closed_profiles (u : Gap D O (Set.Ioo b D) z) (p : LateClosed reg G z)
    (bx : b < x) (xd : x < D) (s : Cut x) (r : ClosedRoom G x) :
    DifferentProfiles D x := by
  apply different_of_not_same
  rintro ⟨t,k⟩
  obtain ⟨q,a⟩ := p.1.first
  obtain ⟨H,i,v⟩ := u
  obtain ⟨f,c,h⟩ := through_first_closed_pivot reg s t k a r xd
    (fun _ j => ⟨(i _ j).1,(i _ j).2.trans (p.2 _ a.pin a.fits)⟩)
  exact v _ c (fun _ l => ⟨bx.trans_le (h _ l).1,(h _ l).2⟩)

theorem Gap.closed_supply (u : Gap D O (Set.Ioo b D) z) (p : LateClosed reg G z)
    (ba : b ≤ a) (ad : a < D) (low : ∀ t ∈ F, t ≤ a) :
    ∃ x q, Inside F a D x ∧ AtEnd reg x q ∧ FirstClosedPivot x G q ∧
      NextCut x (stepUp reg q) ∧ DifferentProfiles D x := by
  obtain ⟨_,x,l,xd,v⟩ := first_closed_room reg p.1 low ad
  obtain ⟨q,k,m⟩ := v.first_pivot reg
  have s : Cut x := v.cut reg
  have h := u.closed_profiles reg p (ba.trans_lt (l.trans_le v.above)) xd s v.room
  exact ⟨x,q,⟨l.trans_le v.above,xd,v.test⟩,k,m,at_end_next k s xd,h⟩

theorem Gap.closed_alt (u : Gap D O (Set.Ioo b D) z) :
    (∀ G : Finset Ω, ClosedRoom G D → ShortPositive reg D z G) ∨
    (∃ G, LateClosed reg G z ∧ ∀ x, b < x → x < D → Cut x → ClosedRoom G x →
      DifferentProfiles D x) := by
  by_cases t : ∃ G, LateClosed reg G z
  · obtain ⟨G,k⟩ := t
    exact .inr ⟨G,k,fun _ => u.closed_profiles reg k⟩
  refine .inl ?_
  rintro G ⟨p,v,h⟩
  by_contra w
  exact t ⟨G,⟨p,v,h⟩,fun q i j => le_of_not_gt (fun l => w ⟨q,i.lt.le,l,j⟩)⟩

theorem Gap.before_cut_alt (u : Gap D O (Set.Ioo b D) z) :
    (∀ p, D ≤ p → BeforeCut D p → ∀ G : Finset Ω, (∀ t ∈ G, D ≤ t ∧ t ≤ p) →
      ShortPositive reg D z G) ∨
    (∃ G, LateClosed reg G z ∧ ∀ x, b < x → x < D → Cut x → ClosedRoom G x →
      DifferentProfiles D x) := by
  refine (u.closed_alt reg).imp_left ?_
  intro v p dp k G lim
  have h := (cov_step reg D).1
  have a : Active D := ⟨_,h,h.le,Local.of_covers (leastPosCoreI_posCoreI reg)⟩
  exact v _ (k.closed reg (cut_of_stopped ((least_blocks reg).stopped reg)) a lim dp)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Gap.closed_profiles
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Gap.closed_supply
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Gap.closed_alt
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Gap.before_cut_alt

