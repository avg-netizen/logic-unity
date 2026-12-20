import LogicUnity.CrossRepo.ImageCoreCofinalLiftFourTests

/-!
# Lowering a final aligned entry

If the last proper label y is reached from x, with all other
proper labels strictly below x, its shift can already be tested
at x. The ambient roof can simultaneously drop to the successor
of x. In fact every image in the test lands strictly below x.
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


theorem tight_shift (h : Fact (xs ++ [y] ++ [z]) l) (n : l ≤ xs.length)
    (hd : xs.head? = some a) (low : ∀ u ∈ xs, u < x) (r : Reach x y)
    (lim : ∀ u ∈ F, u ≤ x) :
    ∃ f, PosCopy a F f ∧ Moves (xs ++ [x]) l F f ∧ ∀ u ∈ F, f u < x := by
  have pos := (fact_shape h).2.1
  have yz := before_last h _ (List.mem_append_right _ (List.mem_singleton_self _))
  let A := insert x F
  have ix : x ∈ A := Finset.mem_insert_self _ _
  have sub : F ⊆ A := Finset.subset_insert _ _
  obtain ⟨f,k,e,b⟩ := raise_top (F:=A) r (fun _ i => (Finset.mem_insert.mp i).elim
    (fun h => h.le) (lim _))
  have jj (u) (i : u ∈ A) := Finset.mem_image_of_mem f i
  have bound (u) (j : u ∈ A.image f) : u < z := by
    obtain ⟨p,i,rfl⟩ := Finset.mem_image.mp j
    exact (b _ i).trans_lt yz
  have head : (xs ++ [y]).head? = some a := by
    rw [List.head?_eq_getElem?,List.getElem?_append_left (by omega),←List.head?_eq_getElem?,hd]
  obtain ⟨g,v,t,_⟩ := stride_test h head 1 bound
  rw [Nat.one_mul] at t
  have cf := posCopy_comp (low _ (List.mem_of_head? hd)).le k jj v
  have y' : y ∈ A.image f := e ▸ jj _ ix
  have p : g y = xs[xs.length-l]'(by omega) :=
    t (xs.length-l) _ _ (by rw [List.getElem?_append_left (by omega),List.getElem?_eq_getElem _])
      (by rw [Nat.sub_add_cancel n,List.getElem?_append_right le_rfl,Nat.sub_self];rfl) y'
  have q : (g ∘ f) x < x := by
    rw [Function.comp_apply,e,p]
    exact low _ (List.getElem_mem _)
  refine ⟨g ∘ f,posCopy_mono_subset cf sub,?_,?_⟩
  · intro i s u j m w
    have len := (List.getElem?_eq_some_iff.mp m).1
    rw [List.length_append,List.length_singleton] at len
    have old : (xs ++ [y])[i]? = some s := by
      rw [List.getElem?_append_left (by omega)] at j ⊢
      exact j
    rcases (show i+l ≤ xs.length by omega).lt_or_eq with lt|eq
    · rw [List.getElem?_append_left lt] at m
      rw [Function.comp_apply,k.2.1 _ (sub w) (low _ (List.mem_of_getElem? m))]
      exact t _ _ _ old (by rw [List.getElem?_append_left lt,m]) (by
        have := jj _ (sub w)
        rwa [k.2.1 _ (sub w) (low _ (List.mem_of_getElem? m))] at this)
    rw [List.getElem?_append_right eq.ge,eq,Nat.sub_self,List.getElem?_cons_zero] at m
    rw [← Option.some.inj m,Function.comp_apply,e]
    exact t _ _ _ old (by rw [eq,List.getElem?_append_right le_rfl,Nat.sub_self];rfl) y'
  intro u i
  rcases (lim _ i).lt_or_eq with l|rfl
  · exact (cf.1 _ (sub i) _ ix l).trans q
  exact q

theorem tight_refl (reg : Reg Ω) (h : Fact (xs ++ [y] ++ [z]) l) (n : l ≤ xs.length)
    (hd : xs.head? = some a) (low : ∀ u ∈ xs, u < x) (r : Reach x y) :
    Refl (BelowR Fact (stepUp reg x)) (xs ++ [x]) (stepUp reg x) l := by
  intro F b
  obtain ⟨f,k,t,w⟩ := tight_shift h n hd low r (F:=F)
    (fun _ i => le_of_not_gt (fun h => (cov_step reg x).2 h (b _ i)))
  refine ⟨f,k.1,fun _ i u => k.2.1 _ i (u _ (List.mem_append_left _ (List.mem_of_head? hd))),
    t,?_⟩
  intro zs m a u
  refine ⟨k.2.2 _ _ u a.1,?_⟩
  intro y i
  obtain ⟨v,j,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? i)
  exact (w _ (u _ j)).trans (cov_step reg _).1

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.tight_shift
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.tight_refl

