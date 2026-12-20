import LogicUnity.CrossRepo.ImageCoreCofinalLiftExtraPin

/-!
# Extra signed rows at a sparse source head reduce to triples

No sparsity of the image is required. Even if a long joint row
appears there, its first pivot and roof already witness a new
triple on the original finite support.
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


def RootExtra (d : Ω) (G : Finset Ω) (f : Ω → Ω) :=
  ∃ zs l, (∀ z ∈ zs, z ∈ G) ∧ zs.head? = some d ∧ Fact (zs.map f) l ∧ ¬ Fact zs l

def ExtraTriple (d : Ω) (G : Finset Ω) (f : Ω → Ω) :=
  ∃ y ∈ G, ∃ z ∈ G, Fact [f d,f y,f z] 1 ∧ ¬ Fact [d,y,z] 1

theorem RootExtra.triple (v : RootExtra d G f) (s : Sparse d) (k : PosCopy d G f) :
    ExtraTriple d G f := by
  obtain ⟨zs,l,i,hd,h,t⟩ := v
  have sh := (shape_map_iff_of_strictMonoOn k.1 i).mpr (fact_shape h)
  have n : l+2 ≤ zs.length := le_of_not_gt (fun u => t ((fact_iff_shape_of_len_lt u).mpr sh))
  have ne : zs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have last := List.getLast?_eq_some_getLast ne
  have end' : (zs.map f).getLast? = some (f (zs.getLast ne)) := by rw [List.getLast?_map,last];rfl
  have p := pivot_triple h (by simpa using n) end'
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
  rw [List.getElem_map,List.getElem_map,hd] at p
  refine ⟨_,i _ (List.getElem_mem _),_,i _ (List.getLast_mem ne),p,?_⟩
  intro w
  have eq : zs.length = l+2 := by
    by_contra! e
    have pw := List.pairwise_iff_getElem.mp sh.1
    have b := pw l (l+1) (by omega) (by omega) (by omega)
    have a := pw (l+1) (zs.length-1) (by omega) (by omega) (by omega)
    rw [←List.getLast_eq_getElem ne] at a
    exact (s.triple_covBy w).2 b a
  exact t ((one_pin_iff sh eq last).mpr (by rwa [hd]))

theorem root_extra_iff (s : Sparse d) (id : d ∈ G) (k : PosCopy d G f) :
    RootExtra d G f ↔ ExtraTriple d G f := by
  refine ⟨fun h => h.triple s k,?_⟩
  rintro ⟨y,i,z,j,u,v⟩
  exact ⟨[d,y,z],1,by simp [id,i,j],rfl,u,v⟩

def PreservesPins (d : Ω) (G : Finset Ω) (f : Ω → Ω) :=
  ∀ y ∈ G, d < y → (Pin d y ↔ Pin (f d) (f y))

def KeepsGaps (G : Finset Ω) (f : Ω → Ω) :=
  ∀ y ∈ G, ∀ z ∈ G, f y ⋖ f z → y ⋖ z

theorem keeps_gaps (reg : Reg Ω) (u : G ⊆ H) (v : G.image (stepUp reg) ⊆ H)
    (k : PosCopy d H f) : KeepsGaps G f := by
  intro y i z j h
  have yz : y < z := by
    by_contra! no
    exact h.1.not_ge (no.lt_or_eq.elim (fun l => (k.1 _ (u j) _ (u i) l).le)
      (fun l => (congrArg f l).le))
  have c := cov_step reg y
  have w := v (Finset.mem_image_of_mem _ i)
  have m : stepUp reg y ≤ z := le_of_not_gt fun t => c.2 yz t
  exact m.eq_or_lt.elim (fun l => l ▸ c)
    (fun l => (h.2 (k.1 _ (u i) _ w c.1) (k.1 _ w _ (u j) l)).elim)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.RootExtra.triple
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.root_extra_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.keeps_gaps
