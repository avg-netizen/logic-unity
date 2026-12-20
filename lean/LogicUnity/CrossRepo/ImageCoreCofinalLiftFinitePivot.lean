import LogicUnity.CrossRepo.ImageCoreCofinalLiftFiniteAlign

/-!
# A triple criterion for completion at distant roofs

If all proper labels in every completion with this head lie
less than a full successor string beyond the pivot, replacing
the terminal preserves a given completed truth exactly when it
preserves the triple on the head and the first pivot.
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


variable {reg : Reg Ω}

theorem pivot_at (h : Fact (xs ++ [c]) l) (hd : xs.head? = some a)
    (v : xs[l]? = some b) : Fact [a,b,c] 1 := by
  obtain ⟨i,t⟩ := List.getElem?_eq_some_iff.mp v
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
  have j := pivot_triple h (by simp; omega) (c:=c) List.getLast?_concat
  rw [List.getElem_append_left (by omega),List.getElem_append_left i,hd,t] at j
  exact j

theorem crest_refl (k : Fact (xs ++ [z]) l) (hd : xs.head? = some a)
    (v : xs[l]? = some b) (low : ∀ x ∈ xs, x < crest reg b)
    (late : crest reg b ≤ y) (h : Fact [a,b,y] 1) :
    Refl (BelowR Fact y) xs y l := by
  obtain ⟨n,j⟩ := crest_bound (F:=xs.toFinset) (fun _ i => low _ (List.mem_toFinset.mp i))
  have u : a ∈ (xs ++ [z]).dropLast := by
    rw [List.dropLast_concat]
    exact List.mem_of_head? hd
  obtain ⟨i,t⟩ := List.getElem?_eq_some_iff.mp v
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at hd
  have m := bounded_aligned (reg:=reg) (n:=n) k (c:=z) List.getLast?_concat
    (by simp;omega)
  rw [List.getElem_append_left i,List.getElem_append_left (by omega),hd,t] at m
  have e := (m (by
    rw [List.dropLast_concat]
    exact fun _ i => j _ (List.mem_toFinset.mpr i))).reflect u h
    ((run_lt_crest reg b n).trans_le late)
  rwa [List.dropLast_concat] at e

theorem finite_pivot_iff (k : Fact (xs ++ [z]) l) (sz : Suitable (xs ++ [z]) l)
    (hd : xs.head? = some a) (safe : Safe a (crest reg b)) (v : xs[l]? = some b)
    (late : crest reg b ≤ y) :
    Fact (xs ++ [y]) l ↔ Fact [a,b,y] 1 := by
  refine ⟨fun h => pivot_at h hd v,?_⟩
  intro triple
  let A : Set (List Ω × ℕ) := {w | ∃ u : List Ω,
    w.1 = u ++ [y] ∧ u.head? = some a ∧ Fact (u ++ [z]) w.2 ∧
    Suitable (u ++ [z]) w.2 ∧ u[w.2]? = some b}
  suffices r : A ≤ Φ (BelowR Fact y) y A from
    coinduct y A r (xs ++ [y],l) ⟨xs,rfl,hd,k,sz,v⟩
  rintro ⟨_,m⟩ ⟨u,rfl,e,h,s,t⟩
  have len : u.length = 2*m := by simpa using s.1
  have big := s.2
  have q := safe e h s
  have bound (x) (i : x ∈ u) := (q _ i).trans_le late
  obtain ⟨_,c⟩ := fact_unfold (c:=z) (by simp) h
  refine ⟨by simp,⟨shape_smaller (fact_shape h) bound,?_,?_⟩,?_⟩
  · rw [List.dropLast_concat]
    exact crest_refl h e t q late triple
  · intro j f
    simp only [List.length_append,List.length_singleton] at f
    omega
  intro _ us w
  obtain ⟨ys,v',f⟩ := c s _ (req_change len (by omega) (before_last h) w)
  rw [final_eq len] at f
  have d := expand_head (us:=us) (ys:=ys) (l:=m) (by omega) e
  have o : Suitable (expand u us ys m ++ [z]) (m+us.length) :=
    ⟨by simp [expand_len len v'.1],big.trans (Nat.le_add_right ..)⟩
  have lim (x) (i : x ∈ expand u us ys m) := (safe d f o _ i).trans_le late
  refine ⟨ys,answer_smaller len v' lim,_,final_eq len,d,f,o,?_⟩
  obtain ⟨j,n⟩ := List.getElem?_eq_some_iff.mp t
  rw [expand_first j,n]

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.pivot_at
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.crest_refl
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.finite_pivot_iff
