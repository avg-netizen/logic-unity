import LogicUnity.CrossRepo.ImageCoreCofinalLiftPinGuard

/-!
# Every extra pin separates bounded terminal profiles

The support bound is chosen in the source. It is independent
of the positive placement and of the target root, which may
lie anywhere below or at the image of the source root.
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


def BoundedTrace (n : ℕ) (x d : Ω) :=
  ∀ H A : Finset Ω, H.card ≤ n → A ⊆ H → Through H A → Echo x H A → Echo d H A

def BoundedEcho (n : ℕ) (x d : Ω) :=
  ∀ H A : Finset Ω, H.card ≤ n → A ⊆ H → Echo x H A → Echo d H A

theorem echo_of_positive (v : PosCopy d G f) (low : x ≤ f d) (id : d ∈ G)
    (s : H ⊆ G) (iy : y ∈ H) (high : ∀ t ∈ H, d ≤ t ∧ t ≤ y)
    (k : Pin x (f y)) : Echo x H (H.erase y) := by
  have sub : H.erase y ⊆ G := (Finset.erase_subset _ _).trans s
  refine AtPin.echo (f:=f) ⟨k,?_,
    fun _ i _ j => v.1 _ (sub i) _ (sub j),
    fun _ _ h => v.2.2 _ _ (fun _ i => sub (h _ i)),?_⟩
  · intro t i
    obtain ⟨n,j⟩ := Finset.mem_erase.mp i
    refine ⟨low.trans ?_,v.1 _ (s j) _ (s iy) ((high _ j).2.lt_of_ne n)⟩
    rcases (high _ j).1.lt_or_eq with l|l
    exacts [(v.1 _ id _ (s j) l).le,(congrArg f l).le]
  intro xs n u t i j w
  have m : t = y := of_not_not (fun a => j (Finset.mem_erase.mpr ⟨a,i⟩))
  have z := v.2.2 (xs ++ [t]) n
    (fun _ r => (List.mem_append.mp r).elim (fun a => sub (u _ a))
      (fun a => (List.mem_singleton.mp a).symm ▸ s i)) w
  rwa [List.map_append,List.map_singleton,m] at z

theorem PinGuard.extra (s : PinGuard d G H) (k : PosCopy d H f)
    (low : x ≤ f d) (i : y ∈ G) (dy : d < y) (h : Pin x (f y)) (u : ¬ Pin d y) :
    ∃ A ⊆ H, ToPivot d y A ∧ (Reach d y → Through A (A.erase y)) ∧
      Echo x A (A.erase y) ∧ ¬ Echo d A (A.erase y) := by
  obtain ⟨A,j,t,v,n⟩ := s.missing _ i dy u
  exact ⟨A,j,t,v,echo_of_positive k low s.start j t.1 t.2 h,n⟩

theorem PinGuard.reflect (s : PinGuard d G H) (k : PosCopy d H f)
    (low : x ≤ f d) (i : y ∈ G) (dy : d < y) (h : Pin x (f y))
    (u : BoundedEcho H.card x d) : Pin d y := by
  by_contra no
  obtain ⟨A,j,_,_,v,t⟩ := s.extra k low i dy h no
  exact t (u _ _ (Finset.card_le_card j) (Finset.erase_subset ..) v)

theorem PinGuard.reflect_reached (s : PinGuard d G H) (k : PosCopy d H f)
    (low : x ≤ f d) (i : y ∈ G) (dy : d < y) (r : Reach d y) (h : Pin x (f y))
    (u : BoundedTrace H.card x d) : Pin d y := by
  by_contra no
  obtain ⟨A,j,_,q,v,t⟩ := s.extra k low i dy h no
  exact t (u _ _ (Finset.card_le_card j) (Finset.erase_subset ..) (q r) v)

theorem PinGuard.same (s : PinGuard d G H) (k : RootImage d x H f)
    (u : BoundedTrace H.card x d) (reach : ∀ y ∈ G, Reach d y) :
    ∀ y ∈ G, d < y → (Pin d y ↔ Pin x (f y)) :=
  fun _ i dy => ⟨k.rooted _ (s.sub i),
    fun h => s.reflect_reached k.positive k.below i dy (reach _ i) h u⟩

theorem BoundedTrace.of_no_contact (h : ¬ Contact x) : BoundedTrace n x d :=
  fun _ _ _ _ u t => (h (t.contact u)).elim

theorem BoundedTrace.of_trace (h : TraceLe x d) : BoundedTrace n x d := fun _ _ _ => h _ _

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.PinGuard.extra
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.PinGuard.reflect
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.PinGuard.reflect_reached
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.PinGuard.same

