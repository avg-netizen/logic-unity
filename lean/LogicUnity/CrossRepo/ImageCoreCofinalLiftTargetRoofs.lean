import LogicUnity.CrossRepo.ImageCoreCofinalLiftTargets

/-!
# Lowering all completion rows with a bounded pivot

The first pivot stays unchanged as completion requests insert
new alignment pairs. A bound on this pivot thus controls every
later destination, without requiring any bound at all on the
later source labels apart from safety at the new roof.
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


omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem expand_first (n : l < xs.length) :
    (expand xs us ys l)[l+us.length]? = some xs[l] := by
  have e : (xs.take l ++ us).length = l+us.length := by
    simp [Nat.min_eq_left n.le]
  have lt : l+us.length < (xs.take l ++ us ++ xs.drop l).length := by
    rw [List.length_append,e,List.length_drop]
    omega
  unfold expand
  rw [List.getElem?_append_left lt,List.getElem?_append_right e.le,e,Nat.sub_self,
    List.getElem?_drop,Nat.add_zero,List.getElem?_eq_getElem n]

theorem lower_suitable (k : Fact (xs ++ [z]) l) (sz : Suitable (xs ++ [z]) l)
    (hd : xs.head? = some a) (safe : Safe a p) (pivot : ∃ i : l < xs.length, xs[l] ≤ q)
    (pz : p ≤ z) (u : Local q p z) : Fact (xs ++ [p]) l := by
  let A : Set (List Ω × ℕ) := {w | ∃ v : List Ω,
    w.1 = v ++ [p] ∧ v.head? = some a ∧ Fact (v ++ [z]) w.2 ∧
    Suitable (v ++ [z]) w.2 ∧ ∃ i : w.2 < v.length, v[w.2] ≤ q}
  suffices r : A ≤ Φ (BelowR Fact p) p A from
    coinduct p A r (xs ++ [p],l) ⟨xs,rfl,hd,k,sz,pivot⟩
  rintro ⟨_,m⟩ ⟨v,rfl,e,h,s,i,t⟩
  have len : v.length = 2*m := by simpa using s.1
  have big := s.2
  obtain ⟨r,c⟩ := fact_unfold (c:=z) (by simp) h
  have j := targets_pivot (List.pairwise_append.mp (fact_shape h).1).1 len.le i t
  refine ⟨by simp,j.basic (by intro;omega) (safe e h s) pz u r,?_⟩
  intro _ us w
  obtain ⟨ys,y,f⟩ := c s _ (req_change len (by omega) (before_last h) w)
  rw [final_eq len] at f
  have d := expand_head (us:=us) (ys:=ys) (l:=m) (by omega) e
  have o : Suitable (expand v us ys m ++ [z]) (m+us.length) :=
    ⟨by simp [expand_len len y.1],big.trans (Nat.le_add_right ..)⟩
  refine ⟨ys,answer_smaller len y (safe d f o),_,final_eq len,d,f,o,?_⟩
  obtain ⟨n,v'⟩ := List.getElem?_eq_some_iff.mp (expand_first (us:=us) (ys:=ys) i)
  exact ⟨n,v'.trans_le t⟩

theorem lower_targets (k : Fact (xs ++ [z]) l) (hd : xs.head? = some a)
    (safe : Safe a p) (pivot : ∃ i : l < xs.length, xs[l] ≤ q)
    (ptr : l = 3 → xs.length = 5 → Targets q (xs.drop 3) 1)
    (len : xs.length ≤ 2*l) (lim : ∀ t ∈ xs, t < p)
    (pz : p ≤ z) (u : Local q p z) : Fact (xs ++ [p]) l := by
  by_cases t : Suitable (xs ++ [z]) l
  · exact lower_suitable k t hd safe pivot pz u
  obtain ⟨i,e⟩ := pivot
  have h := targets_pivot (List.pairwise_append.mp (fact_shape k).1).1 len i e
  have j := h.basic ptr lim pz u (fact_unfold (c:=z) (by simp) k).1
  exact fact_of_basic (c:=p) (by simp) j
    (fun o => t ⟨by simpa using o.1,o.2⟩)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.expand_first
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.lower_suitable
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.lower_targets

