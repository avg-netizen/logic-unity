import LogicUnity.CrossRepo.RoadCrossRootUniqTwice
import LogicUnity.CrossRepo.RoadCrossRootFastCone
import LogicUnity.CrossRepo.RoadCrossRootLeafSame
/-!
# CROSS-ROOT: one call into the recursive class, the count

A call with one result copies rows and then completes rows. The proof for flat ends (`call_bound` in `UniqCalls`) uses flatness to see that nothing is
completed: all copied rows have an even number of entries. Here completions are allowed and counted, by the numbers of entries of the rows alone.

* `Grows a b`: what completions do to these numbers. A row stays; or a row of `n ≥ 5` entries becomes two rows of `n+1` and `n+2`; or more rows, the second of
  8 or more entries. **`M_grows`**: every call under rule 5 is a copy followed by such a change.
* `Tri`: a list with numbers at most 6, except for a 7 after 5, 6. **`Grows.count_from`**: under `Tri` two rows out of three were there before the completions.
* **`call_tri`**: a call into a linked tape with `Tri` ends in at most `3p-7` rows, `p` the number of rows at the start. **`call_two`**: at most `2p-3` rows if the
  end has no row of more than 6 entries.

That the tapes of the class have the property `Tri` is in `RoadCrossRootThirdCallRows`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open RawStableFrontier RawCallOrder RawLiteralReach
open BOPath.Above.Product PointerCover.Stack
open scoped Ordinal

/-! ## Lists of numbers of entries -/

/-- The numbers of entries of the rows. -/
def lens (U : Pat) : List ℕ := U.map fun r => r.1.length

theorem lens_append (U V : Pat) : lens (U++V) = lens U++lens V := List.map_append ..
theorem lens_length (U : Pat) : (lens U).length = U.length := List.length_map ..

/-- `x`, `y` are the two numbers before the list: a number above 6 is 7, and stands after 5, 6. -/
def Tri : ℕ → ℕ → List ℕ → Prop
  | _,_,[] => True
  | x,y,z::b => (z ≤ 6 ∨ z = 7 ∧ y = 6 ∧ x = 5) ∧ Tri y z b

theorem Tri.left {x y : ℕ} : ∀ {b : List ℕ}, Tri 0 y b → Tri x y b
  | [],_ => trivial
  | z::b,h => ⟨.inl (by rcases h.1 with k|⟨_,_,k⟩ <;> omega),h.2⟩

theorem Tri.fresh {x y : ℕ} : ∀ {b : List ℕ}, Tri 0 0 b → Tri x y b
  | [],_ => trivial
  | z::b,h => ⟨.inl (by rcases h.1 with k|⟨_,k,_⟩ <;> omega),h.2.left⟩

theorem Tri.append {b : List ℕ} (k : Tri 0 0 b) : ∀ {a : List ℕ} {x y : ℕ}, Tri x y a → Tri x y (a++b)
  | [],_,_,_ => k.fresh
  | _::_,_,_,h => ⟨h.1,Tri.append k h.2⟩

theorem Tri.small : ∀ {b : List ℕ} {x y : ℕ}, (∀ z ∈ b, z ≤ 6) → Tri x y b
  | [],_,_,_ => trivial
  | _::_,_,_,h => ⟨.inl (h _ (by simp)),Tri.small fun z m => h z (by simp [m])⟩

/-- What completions do to the numbers of entries: a row stays, or it is replaced by two rows, or by more than two. -/
inductive Grows : List ℕ → List ℕ → Prop
  | nil : Grows [] []
  | keep (n : ℕ) {a b : List ℕ} : Grows a b → Grows (n::a) (n::b)
  | two (n : ℕ) {a b : List ℕ} : 5 ≤ n → n%2 = 1 → Grows a b → Grows (n::a) ((n+1)::(n+2)::b)
  | more (n z : ℕ) (c : List ℕ) {a b : List ℕ} : 5 ≤ n → 8 ≤ z → Grows a b → Grows (n::a) ((n+1)::z::(c++b))

theorem Grows.refl : ∀ a, Grows a a
  | [] => .nil
  | n::a => .keep n (.refl a)

theorem Grows.count {a b : List ℕ} (g : Grows a b) : ∀ {x y : ℕ}, Tri x y b → 2*b.length ≤ 3*a.length+(if y = 5 then 1 else 0) := by
  induction g with
  | nil => intro x y _; simp
  | keep n g ih =>
    intro x y t
    have := ih t.2
    simp only [List.length_cons]
    split at this <;> split <;> omega
  | two n l o g ih =>
    intro x y t
    obtain ⟨t1,t2,t3⟩ := t
    have := ih t3
    rw [if_neg (by omega)] at this
    have y5 : y = 5 := by rcases t1 with k|⟨k,_,_⟩ <;> rcases t2 with j|⟨_,_,j⟩ <;> omega
    rw [if_pos y5]
    simp only [List.length_cons]; omega
  | more n z c l hz g ih =>
    intro x y t
    obtain ⟨_,t2,_⟩ := t
    exfalso; omega

theorem Grows.count_from (k : ℕ) : ∀ {a b : List ℕ} {x y : ℕ}, Grows a b → Tri x y b → k ≤ b.length →
    (∀ i ≤ k, b[i]? ≠ some 7) → 2*b.length+k ≤ 3*a.length+1 := by
  induction k with
  | zero =>
    intro a b x y g t _ _
    have := g.count t
    split at this <;> omega
  | succ k ih =>
    intro a b x y g t l h
    cases g with
    | nil => simp at l
    | keep n g =>
      have := ih g t.2 (by simpa using l) fun i hi => by simpa using h (i+1) (by omega)
      simp only [List.length_cons]; omega
    | two n l o g =>
      obtain ⟨t1,t2,_⟩ := t
      have := h 1 (by omega)
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,ne_eq,Option.some.injEq] at this
      exfalso; omega
    | more n z c l hz g =>
      obtain ⟨_,t2,_⟩ := t
      exfalso; omega

/-! ## Completions -/

variable {P Q P₀ : Pat}

theorem fullcomp_grows {A R : Pat} {r : Row × ℕ} (s : suitable r.1 = true) (hl : r.2 < r.1.length) :
    ∃ R', fullcomp (A++r::R) (A.length+1) = A++R' ∧ ∀ a, Grows a (lens R) → Grows (r.1.length::a) (lens R') := by
  obtain ⟨s',l⟩ := r
  have s5 : 5 ≤ s'.length ∧ s'.length%2 = 1 := by
    simp only [suitable,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at s; omega
  have gz : (A++(s',l)::R)[A.length+1-1]? = some (s',l) := by simp
  unfold fullcomp
  rw [gz]
  dsimp only
  generalize ((chainXs (A++(s',l)::R) (s'.getD (l-1) 0) (s'.getD l 0) (s'.getD l 0)).drop 1).dropLast = T
  unfold comp
  dsimp only
  generalize T.insertionSort (·≤·) = T
  rw [gz]
  dsimp only at hl ⊢
  have tk : (A++(s',l)::R).take (A.length+1-1) = A := by simp
  have dr : (A++(s',l)::R).drop (A.length+1) = R := by
    rw [show A++(s',l)::R = (A++[(s',l)])++R by simp]; exact List.drop_left' (by simp)
  have lr : ∀ f : ℕ → ℕ, lens (R.map fun r => (r.1.map f,r.2)) = lens R := fun f => by simp [lens]
  rw [tk,dr]
  rcases T with _|⟨x,_|⟨y,T⟩⟩
  · exact ⟨(s',l)::R,by simp,fun a g => .keep _ g⟩
  · refine ⟨_,by rw [if_neg (by simp),List.append_assoc,List.append_assoc],fun a g => ?_⟩
    have e : ∀ X : Pat, lens X = lens R → Grows (s'.length::a) ((s'.length+1)::(s'.length+2)::lens X) := fun X e => .two _ s5.1 s5.2 (e ▸ g)
    have := e _ (lr fun z => if A.length+1 < z then z+[x].length else z)
    convert this using 1
    simp [lens]
    omega
  · refine ⟨_,by rw [if_neg (by simp),List.append_assoc,List.append_assoc],fun a g => ?_⟩
    rw [lens_append,lens_append,lr,List.length_cons,List.range_succ_eq_map,List.length_cons,List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,lens,List.cons_append,List.append_assoc]
    have key : ∀ (u z : ℕ) (c : List ℕ), u = s'.length+1 → 8 ≤ z → Grows (s'.length::a) (u::z::(c++lens R)) := by
      rintro _ z c rfl h; exact .more _ _ _ s5.1 h g
    change Grows _ (_::_::(_++(_::lens R)))
    rw [List.append_cons]
    exact key _ _ _ (by simp; omega) (by simp; omega)

theorem fold_grows (v : Valid P₀) : ∀ (N : ℕ) (R : Pat), N ≤ P₀.length → Grows (lens (P₀.drop N)) (lens R) →
    Grows (lens P₀) (lens (((List.range N).reverse.filter fun k => suitable (P₀.getD k ([],0)).1).foldl
      (fun acc k => fullcomp acc (k+1)) (P₀.take N++R)))
  | 0,R,_,g => by simpa using g
  | N+1,R,l,g => by
    have hN : N < P₀.length := by omega
    have tk : P₀.take (N+1) = P₀.take N++[P₀[N]] := by rw [List.take_add_one,List.getElem?_eq_getElem hN]; rfl
    have dr : P₀.drop N = P₀[N]::P₀.drop (N+1) := List.drop_eq_getElem_cons hN
    have gd : P₀.getD N ([],0) = P₀[N] := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hN]
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,List.filter_cons,gd,tk,List.append_assoc,
      List.singleton_append]
    split
    next s =>
      rw [List.foldl_cons]
      have w := v.rows N hN
      have hl : P₀[N].2 < P₀[N].1.length := by
        have a := w.step
        have b := w.nontrivial
        unfold StepAllowed at a
        omega
      obtain ⟨R',e,k⟩ := fullcomp_grows (A:=P₀.take N) (R:=R) s hl
      rw [List.length_take_of_le (by omega)] at e
      rw [e]
      refine fold_grows v N R' (by omega) ?_
      rw [dr]
      exact k _ g
    next s =>
      refine fold_grows v N (P₀[N]::R) (by omega) ?_
      rw [dr]
      exact .keep _ g

theorem M_grows (v : Valid P) (m : M P = some Q) : ∃ P₀, copied P = some P₀ ∧ Grows (lens P₀) (lens Q) := by
  obtain ⟨P₀,c,rfl⟩ := Option.map_eq_some_iff.mp m
  refine ⟨P₀,c,?_⟩
  have := fold_grows (copied_valid v c) P₀.length [] le_rfl (by simpa [lens] using Grows.nil)
  simpa using this

theorem Grows.low {a b : List ℕ} (g : Grows a b) {n : ℕ} (l : n < 5) : a.count n ≤ b.count n := by
  induction g with
  | nil => exact le_rfl
  | keep k g ih => simp only [List.count_cons]; omega
  | two k h _ g ih =>
    simp only [List.count_cons]
    rw [show (k == n) = false by simp; omega]; simp; omega
  | more k z c h _ g ih =>
    simp only [List.count_cons,List.count_append]
    rw [show (k == n) = false by simp; omega]; simp; omega

/-- One call that ends in a linked tape: the numbers of entries grow by completions only, and the copy does not begin in the first row. -/
theorem call_parts {U : Pat} (lk : Linked U) (v : Valid P) (h : Calc.Unary P (stem++U)) :
    (stem++U).length+1 = P.length ∨ ∃ P₀ : Pat, P₀.length+3 ≤ 2*P.length ∧ Grows (lens P₀) (lens (stem++U)) := by
  have b := v.base_len
  obtain ⟨C,r,e,_⟩ := snoc_of_get (D:=P) (by omega)
  subst e
  have vQ : Valid (stem++U) := raw_call_valid v (Joint.unary_step h)
  rcases unary_cases h with hP|⟨m,_⟩
  · left; rw [hP]; simp
  right
  obtain ⟨P₀,c,g⟩ := M_grows v m
  obtain ⟨I,rfl,lI,pos,gI⟩ := copied_rows v c
  have cu := cuts (end_row v)
  have four : ∀ n ∈ lens U, 4 ≤ n := by
    intro n m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
    cases lk q hq with
    | upper k => have := k.2; obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hq
                 have w := vQ.rows (stem.length+j) (by simp; omega)
                 have a := w.step
                 have b := w.nontrivial
                 simp only [List.getElem_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left] at a b
                 unfold StepAllowed at a; omega
    | link k _ => simp [k]
  have two : 2 ≤ cutLo r := by
    by_contra lt
    have one : cutLo r = 1 := by omega
    have c2 : 2 ≤ C.length := by
      by_contra q
      have : (C++[r]).length = 2 := by have := v.base_len; simp at this ⊢; omega
      unfold copied at c; rw [if_pos this] at c; cases c
    have bC : base <+: C := List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) (by simpa [base] using c2)
    have c0 : C[0]? = some ([0,1,2],1) := pre_get bC (by decide)
    obtain ⟨x,hx,gx⟩ := gI 0 I[0] (List.getElem?_eq_getElem (by omega))
    rw [one,Nat.sub_self,Nat.add_zero,c0] at hx
    obtain rfl := Option.some.inj hx
    have l3 := (remap_rel (s:=[0,1,2]) (l:=1) gx).2.length_eq
    have m1 : 3 ∈ lens C := List.mem_map.mpr ⟨_,List.mem_of_getElem? c0,rfl⟩
    have m2 : 3 ∈ lens I := List.mem_map.mpr ⟨_,List.getElem_mem (by omega),l3.symm⟩
    have low := g.low (n:=3) (by omega)
    rw [lens_append,lens_append,List.count_append,List.count_append] at low
    have z : (lens U).count 3 = 0 := List.count_eq_zero.mpr fun m => absurd (four 3 m) (by omega)
    have o : (lens stem).count 3 = 1 := by decide
    have := List.count_pos_iff.mpr m1
    have := List.count_pos_iff.mpr m2
    omega
  refine ⟨_,?_,g⟩
  simp only [List.length_append,List.length_singleton]
  omega

/-- A linked tape whose rows have at most 6 entries, except for rows of 7 after rows of 5 and 6: **one call at most triples it.** -/
theorem call_tri {U : Pat} (t : Tri 0 0 (lens (stem++U))) (lk : Linked U) (l6 : 6 ≤ (stem++U).length) (v : Valid P)
    (h : Calc.Unary P (stem++U)) : (stem++U).length+7 ≤ 3*P.length := by
  have vQ : Valid (stem++U) := raw_call_valid v (Joint.unary_step h)
  have seven : ∀ i ≤ 6, (lens (stem++U))[i]? ≠ some 7 := by
    intro i hi e
    rw [lens,List.getElem?_map] at e
    obtain ⟨q,hq,l7⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨hi',hq'⟩ := List.getElem?_eq_some_iff.mp hq
    have w := vQ.rows i hi'
    rw [hq'] at w
    by_cases i3 : i < 3
    · rw [List.getElem?_append_left i3] at hq
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> (cases hq; cases l7)
    · rw [List.getElem?_append_right (show 3 ≤ i by omega)] at hq
      cases lk q (List.mem_of_getElem? hq) with
      | link k _ => simp [k] at l7
      | upper k =>
        have h3 := k.1
        have inc := w.increasing
        have nx := w.next
        obtain ⟨t,l⟩ := q
        dsimp only at l7 h3 inc nx
        match t,l7 with
        | [a,b,c,d,e,f,g],_ =>
          have := h3 a (by simp)
          simp [RawOrderedCopy.Increasing,List.pairwise_cons] at inc
          simp [fromEnd] at nx
          omega
  rcases call_parts lk v h with e|⟨P₀,l,g⟩
  · omega
  have := Grows.count_from 6 g t (by rwa [lens_length]) seven
  rw [lens_length,lens_length] at this
  omega

theorem Grows.same {a b : List ℕ} (g : Grows a b) (h : ∀ z ∈ b, z ≤ 6) : b.length = a.length := by
  induction g with
  | nil => rfl
  | keep n g ih => simp [ih fun z m => h z (by simp [m])]
  | two n l _ g ih => have := h (n+2) (by simp); omega
  | more n z c l hz g ih => have := h z (by simp); omega

theorem call_two {U : Pat} (lk : Linked U) (l4 : 4 ≤ (stem++U).length) (v : Valid P) (h : Calc.Unary P (stem++U))
    (n : ∀ r ∈ stem++U, r.1.length ≤ 6) : (stem++U).length+3 ≤ 2*P.length := by
  rcases call_parts lk v h with e|⟨P₀,l,g⟩
  · omega
  have := g.same fun z m => by obtain ⟨r,a,rfl⟩ := List.mem_map.mp m; exact n r a
  rw [lens_length,lens_length] at this
  omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Third
