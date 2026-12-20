import LogicUnity.CrossRepo.ImageCoreCofinalLiftRootRows

/-!
# Two mechanisms for extra signs at a cut

After a finite enlargement, either the image has a nontrivial
width at an old pin, or it passes one of the bounded terminal
tests that the source fails. The latter remains true at every
pin ancestor of the image.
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


def Wider (reg : Reg Ω) (d : Ω) (G : Finset Ω) (f : Ω → Ω) :=
  ∃ y ∈ G, Pin d y ∧ Width reg 1 (f d) (f y)

def NewTest (d x : Ω) (G H : Finset Ω) :=
  ∃ y ∈ G, d < y ∧ ¬ Pin d y ∧ ∃ A ⊆ H, ToPivot d y A ∧
    (Reach d y → Through A (A.erase y)) ∧ Echo x A (A.erase y) ∧ ¬ Echo d A (A.erase y)

theorem ExtraTriple.wide_or_new (reg : Reg Ω) (v : ExtraTriple d G f)
    (s : PinGuard d G H) (k : PosCopy d H f) (m : KeepsGaps G f)
    (p : x = f d ∨ Pin x (f d)) :
    Wider reg d G f ∨ NewTest d x G H := by
  obtain ⟨y,i,z,j,h,n⟩ := v
  obtain ⟨dy,yz⟩ := triple_shape h
  have lt : d < y := by
    rcases (s.high _ (s.sub i)).eq_or_lt with t|t
    · exact (dy.ne (congrArg f t)).elim
    exact t
  by_cases q : Pin d y
  · have no : ¬ f y ⋖ f z := fun u => n (q.at_succ (m _ i _ j u))
    have c := cov_step reg (f y)
    have gt := (le_of_not_gt fun l => c.2 yz l).lt_of_ne (fun l => no (l ▸ c))
    exact .inl ⟨y,i,q,f z,gt,h⟩
  have u : Pin (f d) (f y) := ⟨_,h⟩
  have low := p.elim Eq.le (fun r => r.lt.le)
  have a : Pin x (f y) := p.elim (fun t => t.symm ▸ u) (fun t => t.trans u)
  exact .inr ⟨y,i,lt,q,s.extra k low i lt a q⟩

theorem RootExtra.alternative (reg : Reg Ω) (v : RootExtra d G f)
    (u : Sparse d) (s : PinGuard d G H) (k : PosCopy d H f) (m : KeepsGaps G f)
    (p : x = f d ∨ Pin x (f d)) :
    Wider reg d G f ∨ NewTest d x G H :=
  (v.triple u (posCopy_mono_subset k s.sub)).wide_or_new reg s k m p

theorem NewTest.failure (t : NewTest d x G H) (k : ∀ y ∈ G, Reach d y) :
    ¬ BoundedTrace H.card x d := by
  rintro c
  obtain ⟨y,i,_,_,A,j,_,u,e,n⟩ := t
  exact n (c A _ (Finset.card_le_card j) (Finset.erase_subset ..) (u (k _ i)) e)

theorem NewTest.positive (t : NewTest d x G H) (k : ∀ y ∈ G, Reach d y) :
    Contact x := by
  obtain ⟨y,i,_,_,_,_,_,u,e,_⟩ := t
  exact e.contact (u (k _ i))

theorem no_root_extra {reg : Reg Ω} (u : Sparse d) (s : PinGuard d G H)
    (k : PosCopy d H f) (m : KeepsGaps G f) (p : x = f d ∨ Pin x (f d))
    (a : Cap reg 0 (f d)) (b : BoundedTrace H.card x d) (v : ∀ y ∈ G, Reach d y) :
    ¬ RootExtra d G f := by
  intro t
  rcases t.alternative reg u s k m p with ⟨_,_,_,w⟩|w
  · exact a _ w
  exact w.failure v b

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RootExtra.alternative
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.NewTest.failure
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.no_root_extra

