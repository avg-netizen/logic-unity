import LogicUnity.CrossRepo.ImageCoreCofinalLiftEarlyMixtures

/-!
# All destinations from the last finite successor string

For a distant roof the same strictly earlier parameter can
be used for alignments whose sources pass q by any finite
number of steps. This holds simultaneously for the pointer.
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


omit [WellFoundedLT Ω] in
theorem tight_targets (u : ∃ x ∈ xs, x < a) (m : ∀ y, ¬ y ⋖ a)
    (v : ∀ i x y, xs[i]? = some x → xs[i+l]? = some y → x < a) :
    ∃ p < a, Targets p xs l := by
  let T := xs.toFinset.filter (· < a)
  obtain ⟨x,i,j⟩ := u
  have ne : T.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr i,j⟩⟩
  have k := (Finset.mem_filter.mp (T.max'_mem ne)).2
  have gap : ∃ p, T.max' ne < p ∧ p < a := by
    by_contra! t
    exact m _ ⟨k,fun _ r h => h.not_ge (t _ r)⟩
  obtain ⟨p,s,t⟩ := gap
  have before (y) (j : y ∈ xs) (w : y < a) :=
    (T.le_max' _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr j,w⟩)).trans_lt s
  exact ⟨p,t,⟨_,i,(before _ i j).le⟩,
    fun _ _ _ i j => before _ (List.mem_of_getElem? i) (v _ _ _ i j)⟩

variable (reg : Reg Ω)

theorem crest_below (v : q < crest reg a) : crest reg q ≤ crest reg a :=
  crest_le (run_below reg v (crest_limit reg _))

theorem crest_targets (v : Fact (xs ++ [z]) l) (long : l < xs.length)
    (qz : crest reg q ≤ z) (lim : ∀ y ∈ xs, y < crest reg q) :
    ∃ p < q, Targets p xs l := by
  obtain ⟨a,t,w,m⟩ := base_after reg q
  have n : l+2 ≤ (xs ++ [z]).length := by simp;omega
  have h := pivot_triple v n (c:=z) List.getLast?_concat
  rw [List.getElem_append_left (by omega),List.getElem_append_left long] at h
  have iq := lim _ (List.getElem_mem long)
  have u : xs[0]'(by omega) < a := lt_of_not_ge fun e =>
    iq.not_ge (((crest_below reg w).trans (crest_mono reg e)).trans
      (Wide.some reg h ((crest_below reg iq).trans qz)).le)
  have hd : (xs ++ [z]).head? = some (xs[0]'(by omega)) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by simp),
      List.getElem_append_left (by omega)]
  have small (x) (i : x ∈ (xs ++ [z]).dropLast) : x < crest reg a :=
    (lim _ (by simpa using i)).trans_le (crest_below reg w)
  obtain ⟨p,k,r⟩ := tight_targets (xs:=xs) (l:=l) ⟨_,List.getElem_mem _,u⟩ m
    (fun i _ y j e => target_bound v hd u m small (m:=i) (z:=y)
      (by simpa using j) (by simpa using e))
  exact ⟨_,k.trans_le t,r⟩

theorem crest_basic (v : Fact (xs ++ [z]) l) (long : l < xs.length)
    (qz : crest reg q ≤ z) (lim : ∀ y ∈ xs, y < crest reg q) :
    ∃ p < q, Targets p xs l ∧ (l = 3 → xs.length = 5 → Targets p (xs.drop 3) 1) := by
  obtain ⟨p,j,k⟩ := crest_targets reg v long qz lim
  by_cases e : l = 3 ∧ xs.length = 5
  · obtain ⟨a,n⟩ := e
    obtain ⟨t,r⟩ := (fact_unfold (c:=z) (by simp) v).1.2.2 a (by simp [n])
    rw [List.drop_append_of_le_length (by omega)] at t r
    have m : Fact (xs.drop 3 ++ [z]) 1 :=
      fact_of_basic (c:=z) (by simp) ⟨t,r,by omega⟩ (by simp [Suitable])
    obtain ⟨s,u,w⟩ := crest_targets reg m (by simp [n]) qz
      (fun _ o => lim _ (List.mem_of_mem_drop o))
    exact ⟨max p s,max_lt j u,k.mono (le_max_left ..),fun _ _ => w.mono (le_max_right ..)⟩
  exact ⟨p,j,k,fun h g => (e ⟨h,g⟩).elim⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.tight_targets
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.crest_targets
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.crest_basic

