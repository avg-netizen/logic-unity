import LogicUnity.CrossRepo.ImageCoreCofinalLiftIntervals

/-!
# Jointly prescribed rows on the shifted intervals

Every roof in the second interval strictly above its first point
works for the same triple. Corresponding increasing lists on the
two intervals give simultaneous pins. The even row at stride three
is governed exactly by the extra pointer test.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {I : Type v} [LinearOrder I] [OrderBot I]
variable {a b c d x y : Ω} {F : Finset Ω} {i j : I} {f g : I → Ω}
variable {A B : List I} {n l : ℕ}

theorem Shift.triple (k : Shift f g) (v : ⊥ < i) : Fact [f ⊥,g ⊥,g i] 1 := by
  refine (triple_iff (k.lt _) (k.right.strict v)).mpr ?_
  intro F m t
  obtain ⟨h,u,w,z⟩ := k.pull _ _ t
  exact ⟨h,posCopy_of_copy u,z _ m,fun _ i => (w _ i).trans
    ((k.lt _).trans_le (k.right.strict.monotone bot_le))⟩

theorem Shift.all_roofs (k : Shift f g) (u : g ⊥ < x) (v : x ≤ g i) :
    Fact [f ⊥,g ⊥,x] 1 := by
  rcases v.lt_or_eq with m|m
  · obtain ⟨j,rfl⟩ := k.right.init _ _ u.le m
    exact k.triple (k.right.strict.lt_iff_lt.mp u)
  rw [m]; exact k.triple (k.right.strict.lt_iff_lt.mp (u.trans_eq m))

theorem Shift.same (k : Shift f g) (u : ∀ x ∈ A, x < i) (l : ℕ) :
    Fact (A.map g) l ↔ Fact (A.map f) l := by
  let F := (A.map g).toFinset
  have below (x) (j : x ∈ F) : x < g i := by
    obtain ⟨y,t,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp j)
    exact k.right.strict (u _ t)
  obtain ⟨h,w,_,e⟩ := k.pull i F below
  have t := w.2.2 (A.map g) l (fun _ j => List.mem_toFinset.mpr j)
  have eq : (A.map g).map h = A.map f := by
    rw [List.map_map]
    exact List.map_congr_left (fun _ j => e _ (List.mem_toFinset.mpr (List.mem_map_of_mem j)))
  rwa [eq] at t

theorem Shift.refl (k : Shift f g) (u : ⊥ ∈ A)
    (part : ∀ (n : ℕ) (j : I), B[n]? = some j → A[n]? = some j) (i : I) :
    Refl (BelowR Fact (g i)) (A.map f ++ B.map g) (g i) A.length := by
  intro F t
  obtain ⟨h,w,e,m⟩ := k.pull _ _ t
  refine ⟨h,w.1,fun _ j l => w.2.1 _ j (l _ (List.mem_append_left _
    (List.mem_map_of_mem u))),?_,?_⟩
  · intro n a b ha hb ib
    rw [List.getElem?_append_right (by simp),List.length_map,Nat.add_sub_cancel,
      List.getElem?_map] at hb
    obtain ⟨j,t,rfl⟩ := Option.map_eq_some_iff.mp hb
    have p := part n j t
    have l := (List.getElem?_eq_some_iff.mp p).1
    rw [List.getElem?_append_left (by simpa),List.getElem?_map,p] at ha
    have eq : f j = a := Option.some.inj ha
    exact (m _ ib).trans eq
  intro zs l v onF
  refine ⟨(w.2.2 _ _ onF).mp v.1,?_⟩
  intro d last
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? last)
  exact (e _ (onF _ j)).trans ((k.lt _).trans_le (k.right.strict.monotone bot_le))

theorem Shift.pairwise (k : Shift f g) (v : A.Pairwise (· < ·)) (w : B.Pairwise (· < ·)) :
    (A.map f ++ B.map g).Pairwise (· < ·) := by
  rw [List.pairwise_append,List.pairwise_map,List.pairwise_map]
  refine ⟨v.imp (fun u => k.left.strict u),w.imp (fun u => k.right.strict u),?_⟩
  intro x i y j
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp i
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp j
  exact (k.lt _).trans_le (k.right.strict.monotone bot_le)

/-- All non-suitable pairs of blocks, including the pointer exception. -/
theorem Shift.row_iff (k : Shift f g) (u : ⊥ ∈ A)
    (v : A.Pairwise (· < ·)) (w : B.Pairwise (· < ·))
    (ne : B ≠ []) (len : B.length ≤ A.length)
    (part : ∀ (n : ℕ) (j : I), B.dropLast[n]? = some j → A[n]? = some j) :
    Fact (A.map f ++ B.map g) A.length ↔
      (A.length = 3 → B.length = 3 → Fact (B.map g) 1) := by
  let i := B.getLast ne
  have ne' : B.map g ≠ [] := by simpa
  have top : (A.map f ++ B.map g).getLast? = some (g i) := by
    rw [List.getLast?_append_of_ne_nil _ ne',List.getLast?_map,List.getLast?_eq_some_getLast ne]
    rfl
  have bt : (B.map g).getLast? = some (g i) := by
    rw [List.getLast?_map,List.getLast?_eq_some_getLast ne]; rfl
  have low : 0 < B.length := List.length_pos_iff.mpr ne
  have drop (e : A.length = 3) : (A.map f ++ B.map g).drop 3 = B.map g := by
    rw [← show (A.map f).length = 3 by simpa,List.drop_left]
  constructor
  · intro h e j
    have r := (fact_unfold top h).1.2.2 e (by simp [e,j])
    rw [drop e] at r
    exact fact_of_basic bt ⟨r.1,r.2,by omega⟩ (fun s => by have := s.2; omega)
  intro h
  apply fact_of_basic top
  · refine ⟨⟨k.pairwise v w,by omega,by simp; omega⟩,?_,?_⟩
    · rw [List.dropLast_append_of_ne_nil ne',← List.map_dropLast]
      exact k.refl u part _
    intro e j
    simp only [List.length_append,List.length_map] at j
    have r := (fact_unfold bt (h e (by omega))).1
    rw [drop e]
    exact ⟨r.1,r.2.1⟩
  rintro ⟨e,_⟩
  simp only [List.length_append,List.length_map] at e
  omega

theorem Shift.even_iff (k : Shift f g) (u : ⊥ ∈ A) (v : A.Pairwise (· < ·)) :
    Fact (A.map f ++ A.map g) A.length ↔ (A.length = 3 → Fact (A.map g) 1) := by
  have part (n : ℕ) (j : I) (h : A.dropLast[n]? = some j) : A[n]? = some j := by
    rw [List.getElem?_dropLast] at h
    split at h
    · exact h
    cases h
  rw [k.row_iff u v v (List.ne_nil_of_mem u) le_rfl part]
  exact ⟨fun h e => h e e,fun h e _ => h e⟩

theorem Shift.even (k : Shift f g) (u : ⊥ ∈ A) (v : A.Pairwise (· < ·))
    (l : A.length ≠ 3) : Fact (A.map f ++ A.map g) A.length :=
  (k.even_iff u v).mpr fun t => (l t).elim

omit [WellFoundedLT Ω] in
theorem Interval.adjacent (k : Interval f) (v : i ⋖ j) : f i ⋖ f j := by
  refine ⟨k.strict v.1,?_⟩
  intro x u w
  obtain ⟨r,rfl⟩ := k.init j x ((k.strict.monotone bot_le).trans u.le) w
  exact v.2 (k.strict.lt_iff_lt.mp u) (k.strict.lt_iff_lt.mp w)

theorem Shift.pointer_failure (k : Shift f g) (w : ⊥ ⋖ i) (v : i < j) :
    ¬Fact [f ⊥,f i,f j,g ⊥,g i,g j] 3 := by
  intro t
  have h := (k.even_iff (A:=[⊥,i,j]) (by simp) (by simp [w.1,v,w.1.trans v])).mp t rfl
  exact (show Pin (f ⊥) (g ⊥) from ⟨_,k.triple w.1⟩).no_adjacent_after
    ⟨_,h⟩ (k.right.adjacent w)

theorem Shift.nat {f g : ℕ → Ω} (k : Shift f g) (reg : Reg Ω) (n : ℕ) :
    f n = run reg (f 0) n ∧ g n = run reg (g 0) n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have cov : n ⋖ n+1 := ⟨by omega,by intro x a b; omega⟩
    have t (a b c : Ω) (e : a ⋖ b) (j : a ⋖ c) : b = c := by
      rcases lt_trichotomy b c with l|l|l
      exacts [(j.2 e.1 l).elim,l,(e.2 j.1 l).elim]
    exact ⟨t _ _ _ (k.left.adjacent cov) (by rw [ih.1]; exact run_cov reg _ _),
      t _ _ _ (k.right.adjacent cov) (by rw [ih.2]; exact run_cov reg _ _)⟩

theorem all_finite_roofs (reg : Reg Ω) (v : (Set.Iio a).Countable) :
    ∃ x y, a < x ∧ x < y ∧ (Set.Iio y).Countable ∧
      ∀ n : ℕ, Fact [x,y,run reg y (n+1)] 1 := by
  obtain ⟨f,g,t,k⟩ := shift_above reg ℕ v
  refine ⟨f 0,g 0,t,k.lt _,k.right.small _,?_⟩
  intro n
  rw [← (k.nat reg (n+1)).2]
  exact k.triple (show (0 : ℕ) < n+1 by omega)

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Shift.all_roofs
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Shift.row_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Shift.even_iff
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Shift.pointer_failure
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.all_finite_roofs
