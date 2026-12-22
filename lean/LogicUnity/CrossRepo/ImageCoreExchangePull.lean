import LogicUnity.CrossRepo.ImageCoreExchangeGame

/-!
# Right-coordinate comparison transfers full completion

The two sides keep their original request gap. A response in the
later row gives a legal extension below the cut. The reply in the
comparison game supplies a matching response in the earlier row.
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
variable {U V W : List Ω} {s t o : Ω}


theorem SwapRight.fact (v : SwapRight p q d U V W) :
    Fact (U ++ V ++ [d]) U.length := by
  let P (xs : List Ω) (l : ℕ) :=
    ∃ A B C, xs = A ++ B ∧ l = A.length ∧ SwapRight p q d A B C
  have t : OneStep d P := by
    rintro _ _ ⟨A,B,C,rfl,rfl,h⟩ _ x r
    obtain ⟨z,w,g,k⟩ := h.next r
    have m := h.many
    have eq := h.source
    have j : (A ++ [x]).length = A.length + 1 := by simp
    have i := k.basic
    rw [←List.append_assoc _ B [z],j] at i
    have even : Fact (extendPair (A ++ B) A.length x z) (A.length+1) := by
      rw [extendPair_eq]
      apply stripBasicEven i _ (by omega)
      simp only [List.length_append,List.length_singleton]
      omega
    refine ⟨z,(answer_one_iff (by simp only [List.length_append];omega)).mpr
      ⟨?_,g.2.trans_le h.below,even⟩,A ++ [x],B ++ [z],C ++ [w],?_,j.symm,k⟩
    · intro y a
      have l := before_last (xs:=A ++ [x] ++ B) (d:=z) (l:=A.length+1)
        (by rw [←extendPair_eq];exact even)
      rcases List.mem_append.mp a with a|a
      · exact l _ (List.mem_append_left _ (List.mem_append_left _ a))
      · exact g.1 _ a
    · rw [extendPair_eq,List.append_assoc _ B [z]]
  have hv : ∀ xs l, P xs l → Basic (BelowR Fact d) d (xs ++ [d]) l := by
    rintro _ _ ⟨A,B,C,rfl,rfl,s⟩
    exact s.basic
  exact single_coinduct t hv ⟨U,V,W,rfl,rfl,v⟩

/-- A separation with two right lists having a common nonempty prefix. -/
theorem blocked_pair (c : Cut q) (k : q ≤ d) (pq : p < q) (j : U.head? = some p)
    (n : 3 ≤ U.length) (l : V.length+1 = U.length)
    (early : Fact (U ++ (V ++ [a]) ++ [t]) U.length)
    (late : Fact (U ++ (V ++ [b]) ++ [d]) U.length)
    (fail : ¬Fact (U ++ (V ++ [a]) ++ [d]) U.length) :
    Blocked p q d (V ++ [a]) (V ++ [b]) := by
  by_contra h
  apply fail
  apply SwapRight.fact (W:=V ++ [b]) (p:=p) (q:=q)
  have ip := List.mem_of_head? j
  have low := c early (by simp)
    ⟨p,List.mem_append_left _ (List.mem_append_left _ ip),pq⟩
  rw [List.dropLast_concat] at low
  refine ⟨c,k,pq,j,n,by simpa using l,by simpa using l,
    (List.pairwise_append.mp (fact_shape early).1).1,
    fun _ i => low _ (List.mem_append_right _ i),?_,late,h⟩
  intro w i
  rcases List.mem_append.mp i with iv|ib
  · exact ⟨w,List.mem_append_left _ iv,le_rfl⟩
  obtain ⟨z,iz⟩ := List.exists_mem_of_ne_nil V (List.ne_nil_of_length_pos (by omega))
  have pair := (List.pairwise_append.mp
    (List.pairwise_append.mp (fact_shape late).1).1).2.1
  exact ⟨z,List.mem_append_left _ iz,((List.pairwise_append.mp pair).2.2 z iz w ib).le⟩

variable {Y B : ℕ → Ω} {i j : ℕ}

theorem ReplyMatrix.blocked {k : ℕ} {reg : Reg Ω} (m : ReplyMatrix reg d p xs l x q b Y B)
    (u : i < k) (v : k ≤ j) :
    Blocked p q (Y k) (xs.drop l ++ [B i]) (xs.drop l ++ [B j]) := by
  let U := xs.take l ++ [x]
  have w := m.test.wide
  have s := m.test.size
  have z : U.length = l+1 := by simp [U,s];omega
  have j₀ : U.head? = some p := by
    unfold U
    rw [List.head?_eq_getElem?,List.getElem?_append_left (by simp [s];omega),
      List.getElem?_take_of_lt (by omega),←List.head?_eq_getElem?]
    exact m.test.head
  have h (a y : Ω) : Fact (U ++ (xs.drop l ++ [a]) ++ [y]) U.length ↔
      Fact (extendPair xs l x a ++ [y]) (l+1) := by
    rw [z,←List.append_assoc _ (xs.drop l) [a]]
    rfl
  exact blocked_pair m.test.cut (m.levels k).1.le m.test.above j₀ (by omega)
    (by rw [List.length_drop];omega)
    ((h _ _).mpr (m.correct i).2) ((h _ _).mpr ((m.signs j k).mpr v))
    (fun t => u.not_ge ((m.signs i k).mp ((h _ _).mp t)))


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.SwapRight.fact
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.blocked_pair
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ReplyMatrix.blocked
