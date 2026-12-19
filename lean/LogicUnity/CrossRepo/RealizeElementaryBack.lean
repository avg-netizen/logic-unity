import LogicUnity.CrossRepo.RealizeElementary

/-!
# Every elementary map has signed finite pullbacks

The parameters of the existential test include preimages of all old points.
Sorting the target set bounds both the possible increasing lists and their
strides. The same witnesses therefore reflect as well as preserve every fact.
-/

namespace LogicUnity.CrossRepo.FactLogic

open SubtleOmega CompletionLos ImageCore
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
  [LinearOrder X] [WellFoundedLT X] [LinearOrder Y] [WellFoundedLT Y]
  [LinearOrder Z] [WellFoundedLT Z]


namespace Elementary

variable {f : X → Y}

structure Copy (f : X → Y) (F : Finset Y) (r : Y → X) : Prop where
  lt : ∀ p ∈ F, ∀ q ∈ F, r p < r q ↔ p < q
  pin : ∀ x, f x ∈ F → r (f x) = x
  signed : ∀ ys m, (∀ y ∈ ys, y ∈ F) → (Fact (ys.map r) m ↔ Fact ys m)

/-- Arbitrary extra finite tests on the new tuple and the old parameters
may be imposed at the same time. -/
theorem back_test [Nonempty X] (a : Elementary f) (d : X) (F : Finset Y) (more : List Fm) :
    let L := F.sort (· ≤ ·)
    let w := fun i => L.getD i (f d)
    let v := Function.invFun f ∘ w
    ∃ r, Copy f F r ∧ ∀ φ ∈ more,
      Sat φ (pushN L.length (r ∘ w) v) ↔ Sat φ (pushN L.length w (f ∘ v)) := by
  classical
  intro L w v
  let n := L.length
  let ix (p : Y) := L.idxOf p
  have mem (p : Y) : p ∈ L ↔ p ∈ F := Finset.mem_sort _
  have pw : L.Pairwise (· < ·) := (F.sortedLT_sort).pairwise
  have bound (p : Y) (hp : p ∈ F) : ix p < n :=
    List.idxOf_lt_length_of_mem ((mem p).mpr hp)
  have w_ix (p : Y) (hp : p ∈ F) : w (ix p) = p :=
    (List.getD_eq_getElem _ _ (bound p hp)).trans (List.getElem_idxOf (bound p hp))
  have ix_w (i : ℕ) (hi : i < n) : ix (w i) = i := by
    change L.idxOf (L.getD i (f d)) = _
    rw [List.getD_eq_getElem _ _ hi]
    exact idx_getElem pw i hi
  let pairs := L.flatMap fun p => L.map fun q => Fm.lt (ix p) (ix q)
  let pins := L.map fun p => Fm.eq (ix p) (n+ix p)
  let tests := L.sublists.flatMap fun ys =>
    (List.range (n+1)).map fun m => Fm.fact (ys.map ix) m
  obtain ⟨z,b⟩ := a.block n w v (pairs ++ pins ++ tests ++ more)
  let r := z ∘ ix
  have getY (p : Y) (hp : p ∈ F) : pushN n w (f ∘ v) (ix p) = p :=
    (if_pos (bound p hp)).trans (w_ix p hp)
  have getX (p : Y) (hp : p ∈ F) : pushN n z v (ix p) = r p := if_pos (bound p hp)
  have lt (p : Y) (hp : p ∈ F) (q : Y) (hq : q ∈ F) : r p < r q ↔ p < q := by
    have h : Fm.lt (ix p) (ix q) ∈ pairs :=
      List.mem_flatMap.mpr ⟨p,(mem p).mpr hp,List.mem_map.mpr ⟨q,(mem q).mpr hq,rfl⟩⟩
    have e := b _ (by simp only [List.mem_append]; exact .inl (.inl (.inl h)) :
      Fm.lt (ix p) (ix q) ∈ pairs ++ pins ++ tests ++ more)
    rwa [Sat,Sat,getX p hp,getX q hq,getY p hp,getY q hq] at e
  have test (ys : List Y) (m : ℕ) (sub : ∀ y ∈ ys, y ∈ F)
      (inc : ys.Pairwise (· < ·)) (l : m ≤ ys.length) : Fact (ys.map r) m ↔ Fact ys m := by
    have sl : List.Sublist ys L := List.sublist_of_subperm_of_pairwise
      (List.subperm_of_subset (inc.imp ne_of_lt) fun p hp => (mem p).mpr (sub p hp)) inc pw
    have h : Fm.fact (ys.map ix) m ∈ tests :=
      List.mem_flatMap.mpr ⟨ys,List.mem_sublists.mpr sl,List.mem_map.mpr
        ⟨m,List.mem_range.mpr (Nat.lt_succ_of_le (l.trans sl.length_le)),rfl⟩⟩
    have e := b _ (by simp only [List.mem_append]; exact .inl (.inr h) :
      Fm.fact (ys.map ix) m ∈ pairs ++ pins ++ tests ++ more)
    have ex : (ys.map ix).map (pushN n z v) = ys.map r := by
      rw [List.map_map]
      exact List.map_congr_left fun y hy => getX y (sub y hy)
    have ey : (ys.map ix).map (pushN n w (f ∘ v)) = ys := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id) fun y hy => getY y (sub y hy)).trans (List.map_id _)
    rwa [Sat,Sat,ex,ey] at e
  refine ⟨r,⟨lt,?_,?_⟩,?_⟩
  · intro x hx
    have h : Fm.eq (ix (f x)) (n+ix (f x)) ∈ pins :=
      List.mem_map.mpr ⟨f x,(mem _).mpr hx,rfl⟩
    have e := b _ (by simp only [List.mem_append]; exact .inl (.inl (.inr h)) :
      Fm.eq (ix (f x)) (n+ix (f x)) ∈ pairs ++ pins ++ tests ++ more)
    have ev : v (ix (f x)) = x := by
      change Function.invFun f (w _) = x
      rw [w_ix _ hx,Function.leftInverse_invFun a.mono.injective x]
    rw [Sat,Sat,getX _ hx,getY _ hx] at e
    simpa [pushN,ev] using e
  · intro ys m sub
    constructor
    · intro h
      obtain ⟨inc,_,w⟩ := fact_shape h
      rw [List.pairwise_map] at inc
      rw [List.length_map] at w
      exact (test ys m sub (inc.imp_of_mem fun {p q} hp hq =>
        (lt p (sub _ hp) q (sub _ hq)).mp) (by omega)).mp h
    · intro h
      obtain ⟨inc,_,w⟩ := fact_shape h
      exact (test ys m sub inc (by omega)).mpr h
  · intro φ h
    have e : pushN n (r ∘ w) v = pushN n z v :=
      pushN_congr (fun i hi => congrArg z (ix_w i hi)) _
    rw [e]
    exact b _ (List.mem_append_right _ h)


theorem back (a : Elementary f) (d : X) (F : Finset Y) : ∃ r, Copy f F r := by
  haveI : Nonempty X := ⟨d⟩
  obtain ⟨r,h,_⟩ := a.back_test d F []
  exact ⟨r,h⟩

theorem back_below (a : Elementary f) (c : X) (F : Finset Y)
    (b : ∀ y ∈ F, y < f c) : ∃ r, Copy f F r ∧ ∀ y ∈ F, r y < c := by
  obtain ⟨r,h⟩ := a.back c (insert (f c) F)
  have sub : F ⊆ insert (f c) F := Finset.subset_insert _ _
  refine ⟨r,⟨fun p hp q hq => h.lt p (sub hp) q (sub hq),fun x hx => h.pin x (sub hx),
    fun ys m z => h.signed ys m fun y hy => sub (z y hy)⟩,fun y hy => ?_⟩
  have m := Finset.mem_insert_self (f c) F
  exact ((h.lt y (sub hy) _ m).mpr (b y hy)).trans_eq (h.pin c m)

theorem mover {j : X → X} (a : Elementary j) {κ : X}
    (h : ∀ x < κ, j x = x) (m : κ < j κ) : ImageMover.MoverI j κ where
  mono := a.mono
  fix := h
  moves := m
  back c F low := by
    obtain ⟨r,d,b⟩ := a.back_below c F low
    exact ⟨r,fun x hx y hy => (d.lt x hx y hy).mpr,d.pin,b,
      fun ys m g sub => (d.signed ys m sub).mpr g⟩

theorem iterate {j : X → X} (a : Elementary j) (n : ℕ) : Elementary j^[n] := by
  induction n with
  | zero => exact fun _ _ => Iff.rfl
  | succ n ih => exact ih.comp a

/-- The existence of a sufficiently high image fixing each lower point
separately is enough for core membership. -/
theorem core_of_maps (κ : X) (h : ∀ F : Finset X, ∃ j : X → X, Elementary j ∧
    (∀ x ∈ F, x < κ → j x = x) ∧ ∀ y ∈ F, y < j κ) : CoreI κ := by
  intro F
  obtain ⟨j,e,k,b⟩ := h F
  obtain ⟨r,q,l⟩ := e.back_below κ F b
  refine ⟨r,⟨fun x hx y hy => (q.lt x hx y hy).mpr,?_,fun ys m s => (q.signed ys m s).symm⟩,l⟩
  intro x hx xk
  have m := q.pin x (by rwa [k x hx xk])
  rwa [k x hx xk] at m

theorem core_of_cofinal {j : X → X} (a : Elementary j) {κ : X}
    (h : ∀ x < κ, j x = x) (b : ∀ x, ∃ n : ℕ, x < j^[n] κ) : CoreI κ := by
  refine core_of_maps κ fun F => ?_
  rcases F.eq_empty_or_nonempty with rfl|ne
  · exact ⟨_,a,by simp⟩
  obtain ⟨n,l⟩ := b (F.max' ne)
  exact ⟨_,a.iterate n,fun x _ xk => Function.iterate_fixed (h x xk) _,
    fun y hy => lt_of_le_of_lt (F.le_max' y hy) l⟩

end Elementary


end LogicUnity.CrossRepo.FactLogic

#print axioms LogicUnity.CrossRepo.FactLogic.Elementary.back_test
#print axioms LogicUnity.CrossRepo.FactLogic.Elementary.back_below
#print axioms LogicUnity.CrossRepo.FactLogic.Elementary.mover
#print axioms LogicUnity.CrossRepo.FactLogic.Elementary.core_of_maps
#print axioms LogicUnity.CrossRepo.FactLogic.Elementary.core_of_cofinal
