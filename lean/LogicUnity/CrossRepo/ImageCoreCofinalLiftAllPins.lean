import LogicUnity.CrossRepo.ImageCoreCofinalLiftContactTable

/-!
# A terminal test for pins even outside the reached segment

Allowing tests without a crossing triple removes the reach
hypothesis entirely. The tests on the strict prefix recognize
reach by themselves.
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


def AllTests (d p : Ω) :=
  ∀ H : Finset Ω, ToPivot d p H → Echo d H (H.erase p)

def PrefixTests (d p : Ω) :=
  ∀ A : Finset Ω, (∀ x ∈ A, d ≤ x ∧ x < p) → ∀ F : Finset Ω, (∀ x ∈ F, x < d) →
    ∃ f, PosCopy d A f ∧ (∀ x ∈ A, f x < d) ∧
      (∀ x ∈ A, ∀ y ∈ F, y < f x) ∧ ∀ x ∈ A, Tests F d (f x)

theorem AllTests.pre (t : AllTests d p) (dp : d ≤ p) : PrefixTests d p := by
  intro A hi F low
  have u : ToPivot d p (insert p A) := by
    refine ⟨Finset.mem_insert_self ..,?_⟩
    intro x i
    rcases Finset.mem_insert.mp i with e|e
    · rw [e];exact ⟨dp,le_rfl⟩
    exact ⟨(hi _ e).1,(hi _ e).2.le⟩
  have v := t _ u
  rw [Finset.erase_insert (fun i => (hi _ i).2.false)] at v
  obtain ⟨f,w⟩ := v F low
  exact ⟨f,⟨w.strict,fun _ i h => (h.not_ge (hi _ i).1).elim,w.positive⟩,
    w.low,w.high,w.test⟩

theorem PrefixTests.reach (v : PrefixTests d p) (s : Cut d) (dp : d ≤ p) : Reach d p := by
  suffices ∀ y, d ≤ y → y ≤ p → Reach d y from this _ dp le_rfl
  intro y
  induction y using WellFoundedLT.induction with
  | ind y ih =>
    intro dy yp
    refine ⟨dy,?_⟩
    intro H lim
    let F := H.filter (· < d)
    let G := H.filter (d ≤ ·)
    have low (x) (i : x ∈ F) := (Finset.mem_filter.mp i).2
    have high (x) (i : x ∈ G) : d ≤ x ∧ x < y :=
      ⟨(Finset.mem_filter.mp i).2,lim _ (Finset.mem_filter.mp i).1⟩
    have eq : F ∪ G = H := by
      ext x
      simp only [F,G,Finset.mem_union,Finset.mem_filter]
      exact ⟨fun a => a.elim And.left And.left,fun i =>
        (lt_or_ge x d).imp (And.intro i) (And.intro i)⟩
    obtain ⟨f,k,b,t,u⟩ := v G (fun _ i =>
      ⟨(high _ i).1,(high _ i).2.trans_le yp⟩) F low
    have w (x) (i : x ∈ G) : Tests F x (f x) := by
      have j := high _ i
      unfold Tests
      rw [s.low_type low (ih _ j.2 j.1 (j.2.le.trans yp)) j.1 le_rfl]
      exact u _ i
    have h := s.paste low (fun _ i => (high _ i).1) (fun _ i _ j => t _ j _ i) k w
    rw [eq] at h
    refine ⟨_,h,?_⟩
    intro x i
    split
    · assumption
    exact b _ (Finset.mem_filter.mpr ⟨i,le_of_not_gt (by assumption)⟩)

theorem Cut.all_iff_pin (reg : Reg Ω) (s : Cut d) (dp : d < p) :
    AllTests d p ↔ Pin d p := by
  refine ⟨fun h => ?_,fun k _ u => k.echo u.2⟩
  exact (Cut.pin_iff reg s dp ((h.pre dp.le).reach s dp.le)).mpr (fun _ u _ => h _ u)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.PrefixTests.reach
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Cut.all_iff_pin

