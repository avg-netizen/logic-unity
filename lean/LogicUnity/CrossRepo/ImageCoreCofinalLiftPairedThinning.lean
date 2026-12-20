import LogicUnity.CrossRepo.ImageCoreCofinalLiftPairedBasic

/-!
# Thinning arbitrary suitable rows

Delete paired coordinates while retaining the head and both
ends of the request gap. At least three pairs must remain.
One-point coinduction transfers the entire completion clause,
with every future request answered by the same point.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A B U V : List Ω}


structure Retains (U V A B : List Ω) : Prop where
  sub : RowSub U V A B
  source : B.length = A.length
  target : V.length = U.length
  count : 3 ≤ U.length
  left : ∀ x, (∀ y ∈ U, y < x) → ∀ y ∈ A, y < x
  right : ∀ x, (∀ y ∈ V, x < y) → ∀ y ∈ B, x < y

omit [WellFoundedLT Ω] in
theorem Retains.extend (v : Retains U V A B) (a b : Ω) :
    Retains (U ++ [a]) (V ++ [b]) (A ++ [a]) (B ++ [b]) := by
  refine ⟨v.sub.extend v.target v.source a b,by simp [v.source],by simp [v.target],
    by simpa using v.count.trans (Nat.le_succ _),?_,?_⟩
  · intro x h y i
    exact (List.mem_append.mp i).elim
      (v.left _ (fun _ j => h _ (List.mem_append_left _ j)) _)
      (fun e => h _ (List.mem_append_right _ e))
  intro x h y i
  exact (List.mem_append.mp i).elim
    (v.right _ (fun _ j => h _ (List.mem_append_left _ j)) _)
    (fun e => h _ (List.mem_append_right _ e))

omit [WellFoundedLT Ω] in
theorem Retains.ask (v : Retains U V A B)
    (u : ReqAt (U ++ V ++ [d]) U.length [a]) : ReqAt (A ++ B ++ [d]) A.length [a] := by
  refine ⟨u.1,u.2.1,?_⟩
  intro x i
  have h := u.2.2 _ i
  rw [List.append_assoc,List.take_left,List.drop_left] at h ⊢
  refine ⟨v.left _ h.1,?_⟩
  intro y j
  exact (List.mem_append.mp j).elim
    (v.right _ (fun _ k => h.2 _ (List.mem_append_left _ k)) _)
    (fun e => h.2 _ (List.mem_append_right _ e))

theorem Retains.thin (v : Retains U V A B)
    (h : Fact (A ++ B ++ [d]) A.length) : Fact (U ++ V ++ [d]) U.length := by
  let P (xs : List Ω) (l : ℕ) :=
    ∃ U V A B : List Ω, xs = U ++ V ∧ l = U.length ∧ Retains U V A B ∧
      Fact (A ++ B ++ [d]) A.length
  have step : OneStep d P := by
    rintro _ _ ⟨U,V,A,B,rfl,rfl,t,k⟩ _ a e
    have s : Suitable (A ++ B ++ [d]) A.length := by
      have m := t.count.trans t.sub.left.length_le
      exact ⟨by simp [t.source,two_mul,Nat.add_assoc],by omega⟩
    obtain ⟨b,u,w⟩ := fact_steps d _ _ k s _ (t.ask e)
    refine ⟨b,t.sub.answer t.source t.target t.count u,U ++ [a],V ++ [b],
      A ++ [a],B ++ [b],?_,by simp,t.extend _ _,?_⟩
    · rw [extendPair_eq,List.append_assoc _ V]
    rw [extendPair_eq] at w
    rw [← List.append_assoc _ B,List.length_append,List.length_singleton]
    exact w
  have basic : ∀ xs l, P xs l → Basic (BelowR Fact d) d (xs ++ [d]) l := by
    rintro _ _ ⟨U,V,A,B,rfl,rfl,t,k⟩
    exact t.sub.basic t.target.le (by have := t.target; omega) k
  exact single_coinduct step basic ⟨U,V,A,B,rfl,rfl,v,h⟩

theorem Retains.often (v : Retains U V A B) (h : Recurs d (A ++ B) A.length) :
    Recurs d (U ++ V) U.length := by
  intro F t
  obtain ⟨y,e,r,k⟩ := h _ t
  exact ⟨y,e,r,v.thin k⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Retains.ask
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Retains.thin
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Retains.often
