import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitTables

/-!
# Compactness for internal signed copying

A single coherent decision preserving every high sign is
equivalent to the absence of any finite high loss. A specified
finite loss forces a fixed additional sign in each limit.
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

def ExactHigh (d : Ω) (U : Ultrafilter (Ω → Ω)) :=
  ∀ xs l, (∀ x ∈ xs, d ≤ x) → LimitFact U xs l → Fact xs l

def ExtraSign (U : Ultrafilter (Ω → Ω)) (xs : List Ω) (l : ℕ) :=
  ¬Fact xs l ∧ LimitFact U xs l

theorem Coherent.loss (h : Coherent d U) (t : HighLoss d F G) :
    ∃ xs l, (∀ x ∈ xs, x ∈ G) ∧ ExtraSign U xs l := by
  obtain ⟨f,⟨k,m⟩,r⟩ := ((h (F ∪ G)).and (h.realize G)).exists
  obtain ⟨xs,l,s,_,_,a,b⟩ := t.2.2 f k m
  exact ⟨xs,l,s,a,(r xs l s).mp b⟩

theorem Coherent.internal (h : Coherent d U) (e : ExactHigh d U)
    (F G : Finset Ω) : ¬ HighLoss d F G := by
  intro t
  obtain ⟨xs,l,s,n,a⟩ := h.loss t
  exact n (e _ _ (fun _ i => t.2.1 _ (s _ i)) a)

theorem coherent_high_iff :
    (∀ F G, ¬ HighLoss d F G) ↔ ∃ U, Coherent d U ∧ ExactHigh d U := by
  refine ⟨fun n => ?_,fun ⟨_,h,e⟩ => h.internal e⟩
  let P (F : Finset Ω) (f : Ω → Ω) :=
    (PosCopy d F f ∧ ∀ y ∈ F, f y < d) ∧ Copy d (F.filter (d ≤ ·)) f
  have down {F G : Finset Ω} {f} (s : F ⊆ G) (k : P G f) : P F f :=
    ⟨⟨posCopy_mono_subset k.1.1 s,fun _ i => k.1.2 _ (s i)⟩,
      copy_mono_subset k.2 (fun _ i => Finset.mem_filter.mpr
        ⟨s (Finset.mem_filter.mp i).1,(Finset.mem_filter.mp i).2⟩)⟩
  have ex (F : Finset Ω) : ∃ f, P F f := by
    by_contra! no
    let L := F.filter (· < d)
    let H := F.filter (d ≤ ·)
    have eq : L ∪ H = F := by
      ext x
      simp only [L,H,Finset.mem_union,Finset.mem_filter]
      exact ⟨fun i => i.elim And.left And.left,fun i =>
        (lt_or_ge x d).imp (And.intro i) (And.intro i)⟩
    refine n L H ⟨fun _ i => (Finset.mem_filter.mp i).2,
      fun _ i => (Finset.mem_filter.mp i).2,?_⟩
    rw [eq]
    intro f k j
    by_contra v
    exact no f ⟨⟨k,j⟩,(no_add_iff (posCopy_mono_subset k (Finset.filter_subset _ _))).mp v⟩
  obtain ⟨U,h⟩ := simultaneous P down ex
  refine ⟨U,fun F => (h F).mono (fun _ k => k.1),?_⟩
  intro xs l hi t
  obtain ⟨f,k,j⟩ := ((h xs.toFinset).and t).exists
  exact (k.2.2.2 _ _ (fun _ i =>
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr i,hi _ i⟩)).mpr j

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Coherent.loss
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.coherent_high_iff
