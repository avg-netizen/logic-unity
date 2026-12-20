import LogicUnity.CrossRepo.ImageCoreCofinalLiftEndpoints

/-!
# Bounds on whole completion replies

The last old target and any inserted target are two prescribed
images in the final row. Every finite positive diagram between the
two corresponding arguments therefore fits between these targets.
In particular, a finite distance from the last old target gives a
uniform finite bound on the corresponding reply, at every roof.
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

variable {i j : ℕ}

/-- Positive transport through two prescribed images, with no
requirement that the first one be the head of the whole row. -/
def Paired (a b x y : Ω) : Prop :=
  ∀ F : Finset Ω, (∀ z ∈ F, b ≤ z ∧ z ≤ y) →
    ∃ f, (∀ u ∈ F, ∀ v ∈ F, u < v → f u < f v) ∧ f b = a ∧ f y = x ∧
      ∀ zs l, (∀ z ∈ zs, z ∈ F) → Fact zs l → Fact (zs.map f) l

theorem paired (h : Fact (zs ++ [c]) l)
    (t : zs[i]? = some a) (u : zs[i+l]? = some b)
    (v : zs[j]? = some x) (w : zs[j+l]? = some y) :
    Paired a b x y := by
  intro F high
  have pre := before_last h
  have lim (z) (k : z ∈ insert b (insert y F)) : z < c := by
    have yc := pre _ (List.mem_of_getElem? w)
    rcases Finset.mem_insert.mp k with rfl|m
    · exact pre _ (List.mem_of_getElem? u)
    exact (Finset.mem_insert.mp m).elim (fun e => e.trans_lt yc)
      (fun e => (high _ e).2.trans_lt yc)
  have r := (fact_unfold (c:=c) (by simp) h).1.2.1
  rw [List.dropLast_concat] at r
  obtain ⟨f,_,p,_,pin,k⟩ := bounded_refl pre r lim
  have sub : F ⊆ insert b (insert y F) := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  exact ⟨f,fun _ s _ t => p _ (sub s) _ (sub t),pin _ _ _ t u (by simp),
    pin _ _ _ v w (by simp),fun _ _ t q => k _ _ q (fun _ i => sub (t _ i))⟩

theorem Paired.bound (r : Paired a b x y) (reg : Reg Ω) (e : x ≤ run reg a n) :
    y ≤ run reg b n := by
  by_contra! l
  let F := insert y ((Finset.range (n+1)).image (run reg b))
  have m (i) (u : i ≤ n) : run reg b i ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
  have s (z) (i : z ∈ F) : b ≤ z ∧ z ≤ y := by
    rcases Finset.mem_insert.mp i with rfl|j
    · exact ⟨(run_ge reg _ _).trans l.le,le_rfl⟩
    obtain ⟨v,o,rfl⟩ := Finset.mem_image.mp j
    exact ⟨run_ge reg _ _,((run_strict reg b).monotone
      (Nat.le_of_lt_succ (Finset.mem_range.mp o))).trans l.le⟩
  obtain ⟨f,t,h,u,_⟩ := r _ s
  have w : run reg a n ≤ f (run reg b n) :=
    run_le_of_map reg (fun _ i => t _ (m _ i.le) _ (m _ (by omega)) (run_cov _ _ _).1) h.ge
  exact e.not_gt (w.trans_lt ((t _ (m _ le_rfl) _ (Finset.mem_insert_self _ _) l).trans_eq u))

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem expand_pair (len : xs.length = 2*l) (eq : ys.length = us.length)
    (i : j < l) (k : n < ys.length) :
    (expand xs us ys l)[j]? = some (xs[j]'(by omega)) ∧
    (expand xs us ys l)[j+(l+us.length)]? = some (xs[l+j]'(by omega)) ∧
    (expand xs us ys l)[l+n]? = some (us[n]'(by omega)) ∧
    (expand xs us ys l)[l+n+(l+us.length)]? = some (ys[n]'k) := by
  have A : (xs.take l).length = l := by simp [len];omega
  have B : (xs.drop l).length = l := by simp [len];omega
  have C : (xs.take l ++ us).length = l + us.length := by simp [A]
  have E : (xs.take l ++ us ++ xs.drop l).length = l + us.length + l := by simp [A,B,Nat.add_assoc]
  have Z : (expand xs us ys l).length = 2*(l+us.length) := expand_len len eq
  refine ⟨?_,?_,?_,?_⟩ <;> rw [List.getElem?_eq_getElem (by omega)] <;> unfold expand
  · rw [List.getElem_append_left (by omega),List.getElem_append_left (by omega),
      List.getElem_append_left (by omega),List.getElem_take]
  · rw [List.getElem_append_left (by omega),List.getElem_append_right (by omega),
      List.getElem_drop]
    apply congrArg some
    apply getElem_congr rfl
    omega
  · rw [List.getElem_append_left (by omega),List.getElem_append_left (by omega),
      List.getElem_append_right (by omega)]
    apply congrArg some
    apply getElem_congr rfl
    omega
  rw [List.getElem_append_right (by omega)]
  apply congrArg some
  apply getElem_congr rfl
  omega

theorem paired_reply (len : xs.length = 2*l) (r : Reply c xs l us ys)
    (i : j < l) (k : n < ys.length) :
    Paired (xs[j]'(by omega)) (xs[l+j]'(by omega)) (us[n]'(by have := r.1.1;omega)) (ys[n]'k) := by
  obtain ⟨a,b,x,y⟩ := expand_pair len r.1.1 i k
  exact paired r.2 a b x y

theorem reply_finite (reg : Reg Ω) (len : xs.length = 2*l) (i : j < l)
    (lim : ∀ x ∈ us, x ≤ run reg (xs[j]'(by omega)) m) :
    ∃ F : Finset Ω, ∀ c ys, Reply c xs l us ys → ∀ y ∈ ys, y ∈ F := by
  let b := xs[l+j]'(by omega)
  refine ⟨(Finset.range (m+1)).image (run reg b),?_⟩
  intro c ys r y iy
  obtain ⟨n,k,rfl⟩ := List.mem_iff_getElem.mp iy
  have z := (paired_reply len r i k).bound reg (lim _ (List.getElem_mem _))
  have u : b < ys[n] := (r.1.2.2.1 _ (List.getElem_mem _)).1 b (by
    rw [List.dropLast_concat]; exact List.getElem_mem _)
  obtain ⟨t,h,e⟩ := run_index u z
  exact Finset.mem_image.mpr ⟨t+1,Finset.mem_range.mpr (by omega),e⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.paired_reply
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.reply_finite
