import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitRise


namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d z p q r x y : Ω} {xs zs : List Ω} {l n m : ℕ}
variable {F G L R H : Finset Ω} {f g h : Ω → Ω}

/-!
# No prescribed target can lie in the last finite band

Consider a row starting below a limit a with all proper entries below
a+ω and its roof at or above a+ω. The first multiple of its stride
in the upper band sees every finite roof there. Mark this multiple
with a bounded predecessor below the original head. Reflection forces
the image of every later band point to lie finitely far above a low
point and hence strictly below a.
-/

variable {reg : Reg Ω}

theorem marker_pair (h : Fact [x,y,z] 1)
    (u : y < p) (e : p < crest reg y) (l : p < z) :
    ∃ r < x, Fact [r,y,p] 1 ∧ ∃ n, Cap reg n r := by
  obtain ⟨_,w⟩ := before_crest e
  obtain ⟨i,_,k⟩ := run_index u w
  have t : Width reg (i+1) x y := ⟨_,k.trans_lt l,h⟩
  obtain ⟨r,j,_,a,c⟩ := t.marker (F:=∅) (by simp)
  have q := (a.trans (t.mono (Nat.le_succ _))).row
  rw [k] at q
  exact ⟨r,j,q,i,c⟩

theorem joint_pins (h : Fact zs l) (last : zs.getLast? = some c)
    (u : m+l+2 ≤ zs.length) (e : n+l+2 ≤ zs.length)
    (v : r < zs[0]'(by omega))
    (k : Fact [r,zs[m+l]'(by omega),zs[n+l]'(by omega)] 1) :
    Fact [r,zs[m]'(by omega),zs[n]'(by omega)] 1 := by
  have ne : zs ≠ [] := by intro t; simp [t] at u
  have sub : ∀ y ∈ zs.dropLast, y < c := by
    rw [List.getLast?_eq_some_getLast ne] at last
    rw [← Option.some.inj last]
    exact before_last (xs:=zs.dropLast) (l:=l) (by rw [List.dropLast_append_getLast ne]; exact h)
  have idx (i : ℕ) (q : i+1 < zs.length) :
      zs.dropLast[i]? = some (zs[i]'(by omega)) := by
    rw [List.getElem?_dropLast,if_pos (by omega),List.getElem?_eq_getElem (by omega)]
  let F : Finset Ω := {r,zs[m+l]'(by omega),zs[n+l]'(by omega)}
  have ir : r ∈ F := by simp [F]
  have im : zs[m+l]'(by omega) ∈ F := by simp [F]
  have ix : zs[n+l]'(by omega) ∈ F := by simp [F]
  have low (x) (i : x ∈ F) : x < c := by
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with j|j|j
    exacts [j.trans_lt (v.trans (sub _ (List.mem_of_getElem? (idx 0 (by omega))))),
      j.trans_lt (sub _ (List.mem_of_getElem? (idx _ (by omega)))),
      j.trans_lt (sub _ (List.mem_of_getElem? (idx _ (by omega))))]
  obtain ⟨f,_,_,d,g,w⟩ := bounded_refl sub (fact_unfold last h).1.2.1 low
  have fix : f r = r := by
    apply d _ ir
    intro y hy
    obtain ⟨i,t,rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_dropLast hy)
    exact v.trans_le (low_of_at (fact_shape h).1 t (Nat.zero_le _) le_rfl)
  have e₁ := g m _ _ (idx _ (by omega)) (idx _ (by omega)) im
  have e₂ := g n _ _ (idx _ (by omega)) (idx _ (by omega)) ix
  have t := w _ _ k (by simp [ir,im,ix])
  simpa only [List.map_cons,List.map_nil,fix,e₁,e₂] using t

theorem previous_multiple (j : 0 < m) (v : 0 < l) :
    ∃ k, k*l < m ∧ m ≤ k*l+l := by
  have h := Nat.mod_add_div (m-1) l
  have e := Nat.mod_lt (m-1) v
  rw [Nat.mul_comm l] at h
  exact ⟨(m-1)/l,by omega,by omega⟩

theorem low_targets (h : Fact zs l) (v : 0 < zs.length)
    (head : zs[0]'v < a) (lim : ∀ y, ¬ y ⋖ a)
    (small : ∀ x ∈ zs.dropLast, x < crest reg a)
    (m : ℕ) (n : m+l+2 ≤ zs.length) : zs[m]'(by omega) < a := by
  have ne : zs ≠ [] := by intro t; simp [t] at v
  have last := List.getLast?_eq_some_getLast ne
  have low := before_last (xs:=zs.dropLast) (l:=l) (d:=zs.getLast ne)
    (by rwa [List.dropLast_append_getLast ne])
  have lt := List.pairwise_iff_getElem.mp (fact_shape h).1
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.eq_zero_or_pos m with rfl|p
    · exact head
    obtain ⟨k,j,d⟩ := previous_multiple p (fact_shape h).2.1
    have prev := ih (k*l) j (by omega)
    have t := multiple_triple h last (n:=k+1) (by omega) (by rw [Nat.succ_mul];omega)
    simp only [Nat.succ_mul] at t
    by_contra! e
    have ay : a ≤ zs[k*l+l]'(by omega) := by
      rcases d.lt_or_eq with r|r
      · exact e.trans (lt _ _ _ _ r).le
      simpa only [r] using e
    have i : zs[m+l]'(by omega) ∈ zs.dropLast := by
      have q := List.getElem_mem (l:=zs.dropLast) (n:=m+l) (by simp; omega)
      simpa using q
    obtain ⟨r,w,u,_,cap⟩ := marker_pair t (lt _ (m+l) _ (by omega) (by omega))
      ((small _ i).trans_le (crest_mono reg ay)) (low _ i)
    have q := joint_pins h last (m:=k*l) (n:=m) (by omega) n w u
    exact ((cap.bound q).trans_lt (run_below reg prev lim _)).not_ge e

/-- A row whose pivot and all later proper entries lie in the
finite band never maps two high points to one another. -/
theorem target_bound (h : Fact zs l) (head : zs.head? = Option.some x)
    (u : x < a) (lim : ∀ y, ¬ y ⋖ a)
    (small : ∀ x ∈ zs.dropLast, x < crest reg a)
    (ix : zs.dropLast[m]? = Option.some y) (iy : zs.dropLast[m+l]? = Option.some z) :
    y < a := by
  rw [List.getElem?_eq_some_iff] at ix iy
  obtain ⟨_,rfl⟩ := ix
  have n : m+l+2 ≤ zs.length := by have := iy.1; simp at this; omega
  rw [List.getElem_dropLast]
  apply low_targets h (by omega) _ lim small _ n
  rw [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega),Option.some.injEq] at head
  exact head.trans_lt u

theorem Wide.low_head (w : Wide reg a b) (h : Fact zs l)
    (small : ∀ x ∈ zs.dropLast, x < crest reg a) (u : l+2 ≤ zs.length) :
    zs[0]'(by omega) < a := by
  have ne : zs ≠ [] := by intro e; simp [e] at u
  have t := pivot_triple h u (List.getLast?_eq_some_getLast ne)
  have i : zs[l]'(by omega) ∈ zs.dropLast := by
    have q := List.getElem_mem (l:=zs.dropLast) (n:=l) (by simp; omega)
    simpa using q
  obtain ⟨n,v⟩ := before_crest (small _ i)
  have xy := (triple_shape t).1
  by_contra! e
  rcases e.eq_or_lt with eql|l
  · have pin : Pin a (zs[l]'(by omega)) := by rw [eql]; exact ⟨_,t⟩
    exact (w n).no_short_pin v pin
  obtain ⟨r,q⟩ := run_limit reg l (xy.le.trans v)
  exact no_triple_succ q _ _ t

theorem Wide.reduce_refl (w : Wide reg a b) (h : Fact (xs ++ [c]) l)
    (small : ∀ x ∈ xs, x < crest reg a)
    (u : crest reg a ≤ c) (v : c ≤ crest reg b) :
    Refl (BelowR Fact (crest reg a)) xs (crest reg a) l := by
  intro F low
  by_cases short : xs.length ≤ l
  · refine ⟨id,fun _ _ _ _ v => v,fun _ _ _ => rfl,?_,fun _ _ u _ => by simpa using u⟩
    intro i x y _ e
    rw [List.getElem?_eq_none (by omega : xs.length ≤ i+l)] at e
    contradiction
  have lim : l+2 ≤ (xs ++ [c]).length := by simp;omega
  have lo (x) (i : x ∈ (xs ++ [c]).dropLast) : x < crest reg a := small _ (by simpa using i)
  have first := w.low_head h lo lim
  have n : 0 < (xs ++ [c]).length := by omega
  let d := (xs ++ [c])[0]'n
  have dm : d ∈ xs := by
    have i := List.getElem_mem (l:=xs) (n:=0) (by omega)
    simpa only [d,List.getElem_append_left (show 0 < xs.length by omega)] using i
  have s := (fact_unfold (c:=c) (by simp) h).1.2.1
  rw [List.dropLast_concat] at s
  obtain ⟨f,t,m,e,p,k⟩ := bounded_refl (before_last h) s (F:=F) (fun _ i => (low _ i).trans_le u)
  have sub (x) (i : x ∈ F) := Finset.mem_image_of_mem f i
  have l' (x) (i : x ∈ F.image f) : x < crest reg b := by
    obtain ⟨y,j,rfl⟩ := Finset.mem_image.mp i
    exact (t _ j).trans_le v
  obtain ⟨g,j,up⟩ := w.reach.2 _ l'
  refine ⟨g ∘ f,fun _ i _ i' z => j.1 _ (sub _ i) _ (sub _ i') (m _ i _ i' z),?_,?_,?_⟩
  · intro x i l
    have q := e _ i l
    exact (j.2.1 _ (sub _ i) (q.trans_lt ((l _ dm).trans first))).trans q
  · intro i x y ix iy iyF
    have q := p _ _ _ ix iy iyF
    have xa := low_targets h n first w.pin.no_prev lo i
      (by have := (List.getElem?_eq_some_iff.mp iy).1;simp;omega)
    have eq : (xs ++ [c])[i]'(by have := (List.getElem?_eq_some_iff.mp ix).1;simp;omega) = x := by
      obtain ⟨r,m⟩ := List.getElem?_eq_some_iff.mp ix
      rw [List.getElem_append_left r,m]
    exact (j.2.1 _ (sub _ iyF) ((q.trans eq.symm).trans_lt xa)).trans q
  intro ys m' ky onF
  have onG (x) (i : x ∈ ys.map f) : x ∈ F.image f := by
    obtain ⟨y,r,rfl⟩ := List.mem_map.mp i
    exact sub _ (onF _ r)
  refine ⟨by simpa only [List.map_map] using j.2.2 _ _ onG (k _ _ ky.1 onF),?_⟩
  intro z sz
  obtain ⟨x,r,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? sz)
  exact (up _ (sub _ (onF _ r))).trans (lt_crest reg _)

theorem Wide.reduce_basic (w : Wide reg a b) (h : Fact (xs ++ [c]) l)
    (small : ∀ x ∈ xs, x < crest reg a)
    (u : crest reg a ≤ c) (v : c ≤ crest reg b) :
    Basic (BelowR Fact (crest reg a)) (crest reg a) (xs ++ [crest reg a]) l := by
  refine ⟨shape_smaller (fact_shape h) small,?_,?_⟩
  · rw [List.dropLast_concat]
    exact w.reduce_refl h small u v
  intro e n
  have len : xs.length = 5 := by simp at n;omega
  obtain ⟨t,p⟩ := (fact_unfold (c:=c) (by simp) h).1.2.2 e (by simp [len])
  rw [List.drop_append_of_le_length (by omega)] at t p ⊢
  have y : Fact (xs.drop 3 ++ [c]) 1 :=
    fact_of_basic (c:=c) (by simp) ⟨t,p,by omega⟩ (by simp [Suitable])
  have l (x) (i : x ∈ xs.drop 3) := small x (List.mem_of_mem_drop i)
  rw [List.dropLast_concat]
  exact ⟨shape_smaller t l,w.reduce_refl y l u v⟩

theorem Wide.reduce (w : Wide reg a b) (h : Fact (xs ++ [c]) l)
    (small : ∀ x ∈ xs, x < crest reg a)
    (u : crest reg a ≤ c) (v : c ≤ crest reg b) (ns : ¬Suitable (xs ++ [c]) l) :
    Fact (xs ++ [crest reg a]) l :=
  fact_of_basic (by simp) (w.reduce_basic h small u v)
    (fun t => ns ⟨by simpa using t.1,t.2⟩)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.low_targets
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Wide.low_head
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Wide.reduce_basic
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Wide.reduce
