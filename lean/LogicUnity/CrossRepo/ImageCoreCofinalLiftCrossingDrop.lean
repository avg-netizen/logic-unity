import LogicUnity.CrossRepo.ImageCoreCofinalLiftClosedWindow

/-!
# Every proper crossing lowers a whole positive initial segment

The same bound strictly below x works for all finite supports,
including the label x itself. The initial segment before the
head is fixed pointwise.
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


def Drops (a x t : Ω) :=
  ∀ F : Finset Ω, (∀ u ∈ F, u ≤ x) → ∃ f, PosCopy a F f ∧ ∀ u ∈ F, f u ≤ t

theorem Pin.drops (v : Pin a y) (xy : x ≤ y) : Drops a x a := by
  intro F k
  obtain ⟨f,u,_,b⟩ := v.test (F:=F) (fun _ i => (k _ i).trans xy)
  exact ⟨f,u,b⟩

theorem aligned_drop (h : Fact (xs ++ [z]) l) (hd : xs.head? = some a)
    (j : m < xs.length) (_t : xs[m] < x) (i : m+l < xs.length)
    (y : x ≤ xs[m+l]) : Drops a x xs[m] := by
  intro F k
  let A := insert xs[m+l] F
  have top : xs[m+l] ∈ A := Finset.mem_insert_self _ _
  have sub : F ⊆ A := Finset.subset_insert ..
  have yz := before_last h _ (List.getElem_mem i)
  have b (u) (s : u ∈ A) : u < z :=
    (Finset.mem_insert.mp s).elim (fun e => e.trans_lt yz)
      (fun b => ((k _ b).trans y).trans_lt yz)
  obtain ⟨f,u,g,_⟩ := stride_test h hd 1 b
  rw [Nat.one_mul] at g
  have p := g m _ _ (List.getElem?_eq_getElem j) (List.getElem?_eq_getElem i) top
  refine ⟨f,posCopy_mono_subset u sub,?_⟩
  intro q r
  exact ((k _ r).trans y).lt_or_eq.elim
    (fun b => (u.1 _ (sub r) _ top b).le.trans p.le)
    (fun b => (congrArg f b).le.trans p.le)

theorem crossing_drop (h : Fact zs l) (n : l+2 ≤ zs.length)
    (e : ∃ z ∈ zs, z < x) (i : y ∈ zs.dropLast) (b : x ≤ y) :
    ∃ a ∈ zs, a < x ∧ Reach a x ∧ zs.head? = some a ∧ ∃ t < x, Drops a x t := by
  obtain ⟨j,m,k,v⟩ := proper_gap h n e i b
  have ne : zs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have last : Fact (zs.dropLast ++ [zs.getLast ne]) l := by rwa [List.dropLast_append_getLast]
  have len : l < zs.dropLast.length := by rw [List.length_dropLast]; omega
  have pw := (List.pairwise_append.mp (fact_shape last).1).1
  have ax := (low_of_at pw (show j < zs.dropLast.length by omega) (Nat.zero_le _) le_rfl).trans_lt k
  rw [List.getElem_dropLast] at ax
  have hd : zs.dropLast.head? = some (zs[0]'(by omega)) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),List.getElem_dropLast]
  refine ⟨_,List.getElem_mem _,ax,(reach_member h n i).trim ax.le b,
    by rw [List.head?_eq_getElem?,List.getElem?_eq_getElem _],?_⟩
  rcases lt_or_ge l (j+1) with u|u
  · have pos := (fact_shape h).2.1
    have lt : j+1-l ≤ j := by omega
    have low := (low_of_at pw (show j < zs.dropLast.length by omega) lt le_rfl).trans_lt k
    exact ⟨_,low,aligned_drop last hd _ low (by omega) (by simp only [Nat.sub_add_cancel u.le];exact v)⟩
  have p : Pin zs[0] zs[l] := ⟨_,pivot_triple h n (List.getLast?_eq_some_getLast ne)⟩
  have t := low_of_at pw len u le_rfl
  rw [List.getElem_dropLast,List.getElem_dropLast] at t
  rw [List.getElem_dropLast] at v
  exact ⟨_,ax,p.drops (v.trans t)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.crossing_drop
