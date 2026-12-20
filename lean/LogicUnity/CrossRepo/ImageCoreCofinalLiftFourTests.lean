import LogicUnity.CrossRepo.ImageCoreCofinalLiftTinyRows

/-!
# Four exact tests for a cut

The criterion applies to arbitrary x. It needs only the triple,
a closed stride-two row, and the rows of stride four of length
seven and eight. None of the four tests has any legal request.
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


theorem ShortCut.last (s : ShortCut x) (h : Fact (xs ++ [z]) l)
    (long : l < xs.length) (hd : xs.head? = some a) (ax : a < x) :
    xs[xs.length - 1]'(by omega) < x := by
  let j := xs.length - 1
  let m := j % l
  let n := j / l
  have j₀ : j+1 = xs.length := by unfold j;omega
  have j₁ : j = m+n*l := by rw [Nat.mul_comm];exact (Nat.mod_add_div j l).symm
  have pos := (fact_shape h).2.1
  have m₀ : m < l := Nat.mod_lt j pos
  have n₀ : 1 ≤ n := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have n₁ : l ≤ n*l := by simpa using Nat.mul_le_mul_right l n₀
  change xs[j] < x
  simp only [j₁]
  by_cases t : m = 0
  · simp only [t,Nat.zero_add]
    exact s.multiple h hd ax _
  by_cases t' : m+3 ≤ n*l
  · exact s.spare_two h hd ax (by omega) t' _
  by_cases t'' : 2 ≤ m
  · exact s.spare_one h hd ax t'' (by omega) _
  have e : m = 1 := by omega
  have k : n = 1 := by
    by_contra! bad
    have := Nat.mul_le_mul (show 2 ≤ n by omega) (show 2 ≤ l by omega)
    omega
  simp only [e,k,Nat.one_mul]
  rw [k,Nat.one_mul] at j₁
  exact s.tiny h hd ax (by omega) (by omega) (by omega)

theorem ShortCut.cut (s : ShortCut x) : Cut x := by
  intro zs l h long u y hy
  obtain ⟨v,i,w⟩ := u
  obtain ⟨j,r,rfl⟩ := List.mem_iff_getElem.mp i
  have ax : zs[0]'(by omega) < x :=
    (low_of_at (fact_shape h).1 r (Nat.zero_le j) le_rfl).trans_lt w
  have k : l < zs.dropLast.length := by simp;omega
  have hd : zs.dropLast.head? = some (zs[0]'(by omega)) := by
    rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),List.getElem_dropLast]
  have ne : zs ≠ [] := List.ne_nil_of_length_pos (by omega)
  have h' : Fact (zs.dropLast ++ [zs.getLast ne]) l := by rwa [List.dropLast_append_getLast]
  have last := s.last h' k hd ax
  obtain ⟨i,v,rfl⟩ := List.mem_iff_getElem.mp hy
  exact (low_of_at (List.pairwise_append.mp (fact_shape h').1).1
    (show zs.dropLast.length-1 < _ by omega) (show i ≤ _ by omega) le_rfl).trans_lt last

theorem Cut.bounded (s : Cut x) : BoundedCut x := by
  rintro xs z l h v _ _ ⟨a,i,t⟩
  simpa using s h (by simp;omega) ⟨a,List.mem_append_left _ i,t⟩

theorem BoundedCut.short (s : BoundedCut x) : ShortCut x where
  triple := fun {a b z} ax h => s (xs:=[a,b]) (z:=z) (l:=1) h
    (by simp) (by decide) (by simp) ⟨a,by simp,ax⟩ b (by simp)
  empty := fun {a t b y z} ax _ h => s (xs:=[a,t,b,y]) (z:=z) (l:=2) h
    (by simp) (by decide) (by simp) ⟨a,by simp,ax⟩ y (by simp)
  two := fun {a t v w b y z} ax h => s (xs:=[a,t,v,w,b,y]) (z:=z) (l:=4) h
    (by simp) (by decide) (by simp) ⟨a,by simp,ax⟩ y (by simp)
  three := fun {a v t w b c y z} ax h => s (xs:=[a,v,t,w,b,c,y]) (z:=z) (l:=4) h
    (by simp) (by decide) (by simp) ⟨a,by simp,ax⟩ y (by simp)

theorem cut_iff_short : Cut x ↔ ShortCut x :=
  ⟨fun k => BoundedCut.short k.bounded,ShortCut.cut⟩

theorem cut_iff_bounded : Cut x ↔ BoundedCut x :=
  ⟨Cut.bounded,fun k => k.short.cut⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ShortCut.last
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cut_iff_short
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.cut_iff_bounded
