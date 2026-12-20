import LogicUnity.CrossRepo.ImageCoreCofinalLiftRoomWindows

/-!
# A signed gap forces terminal disagreement at all late cuts

Any diagram whose first accommodating pivot reaches the gap
within two steps separates the terminal profiles. This holds
for every late cut admitting the diagram. Such cuts exist
cofinally and can meet arbitrary low tests.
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

def LatePivot (G : Finset Ω) (z : Ω) :=
  PinRoom G (leastPosCoreI reg) ∧
    ∀ q, Pin (leastPosCoreI reg) q → Fits G (leastPosCoreI reg) q → z ≤ run reg q 2

theorem Gap.profiles (u : Gap D O (Set.Ioo b D) z) (p : LatePivot reg G z)
    (bx : b < x) (xd : x < D) (s : Cut x) (r : PinRoom G x) :
    ¬(TraceLe D x ∧ TraceLe x D) := by
  rintro ⟨t,k⟩
  obtain ⟨q,a⟩ := p.1.first
  obtain ⟨H,i,v⟩ := u
  obtain ⟨f,c,h⟩ := through_first_pivot reg s t k a r xd
    (fun _ j => ⟨(i _ j).1,(i _ j).2.trans (p.2 _ a.pin a.fits)⟩)
  exact v _ c (fun _ l => ⟨bx.trans_le (h _ l).1,(h _ l).2⟩)

theorem Gap.contacts (u : Gap D O (Set.Ioo b D) z) (p : LatePivot reg G z)
    (k : ¬Contact D) (bx : b < x) (xd : x < D) (s : Cut x) (r : PinRoom G x) :
    Contact x := by
  by_contra v
  exact u.profiles reg p bx xd s r ⟨traceLe_of_no_contact k,traceLe_of_no_contact v⟩

def DifferentProfiles (d x : Ω) :=
  ∃ H A : Finset Ω, A ⊆ H ∧ Through H A ∧ ¬(Echo d H A ↔ Echo x H A)

theorem different_of_not_same (t : ¬ (TraceLe d x ∧ TraceLe x d)) :
    DifferentProfiles d x := by
  by_contra h
  have a (H A : Finset Ω) (s : A ⊆ H) (m : Through H A) : Echo d H A ↔ Echo x H A :=
    of_not_not fun j => h ⟨H,A,s,m,j⟩
  exact t ⟨fun _ _ s m => (a _ _ s m).mp,fun _ _ s m => (a _ _ s m).mpr⟩

theorem Gap.room_cuts (u : Gap D O (Set.Ioo b D) z) (p : LatePivot reg G z)
    (ba : b ≤ a) (ad : a < D) (low : ∀ t ∈ F, t ≤ a) :
    ∃ x q, Inside F a D x ∧ Cut x ∧ FirstPivot x G q ∧
      ExactEnd reg (reachRoot reg x) q ∧ DifferentProfiles D x := by
  obtain ⟨_,x,l,xd,v⟩ := first_room reg p.1 low ad
  obtain ⟨q,m,e⟩ := v.pivot reg
  have s : Cut x := v.cut reg
  have h := u.profiles reg p (ba.trans_lt (l.trans_le v.above)) xd s v.room
  exact ⟨x,q,⟨l.trans_le v.above,xd,v.test⟩,s,m,e,different_of_not_same h⟩

theorem Gap.all_early_or_different (u : Gap D O (Set.Ioo b D) z) :
    (∀ G : Finset Ω, PinRoom G D → ∃ q, FirstPivot D G q ∧ run reg q 2 < z) ∨
    (∃ G, LatePivot reg G z ∧ ∀ x, b < x → x < D → Cut x → PinRoom G x →
      DifferentProfiles D x) := by
  by_cases t : ∃ G, LatePivot reg G z
  · obtain ⟨G,k⟩ := t
    exact .inr ⟨G,k,fun _ i j s h => different_of_not_same (u.profiles reg k i j s h)⟩
  refine .inl ?_
  intro G k
  obtain ⟨q,a⟩ := k.first
  exact ⟨q,a,lt_of_not_ge fun m => t ⟨G,k,fun _ i j =>
    m.trans (run_mono reg (a.least _ i j) 2)⟩⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Gap.profiles
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Gap.contacts
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Gap.room_cuts
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Gap.all_early_or_different
