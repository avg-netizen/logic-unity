import LogicUnity.CrossRepo.RoadCrossRootMainMeasLabMin

/-!
# Closed finite sets of points

The structure: the points of the iterates of (order, addition), with 0, 1, the sum a + b and the product x·m by a mark m = ω^(ω^j). Two closures of a
set S of points, stated without patterns and without names. Both ask for the constants 0 and 1.

* `Cl`: with each point p ≠ 0 the set contains its last indecomposable summand b and the least a with a + b = p; with each indecomposable p = x·m it
  contains the mark m and the least such x. This is closure under the parts of the normal form: `cl_iff` and `mem_hl` describe the parts by names: all partial sums
  and components, and the partial products and marks of each component.
* `Ca`: every point of S that is a sum or a product of smaller points at all is a sum or a product of smaller points of S. This is Carlson's definition of a
  closed substructure (Structural Properties of R₂ Part I, arXiv 1603.02100, section 1), for this structure.

* `cl_ca`: the first closure implies the second.
* `hull`, `hull_cl`, `hull_least`: **every finite set lies in a least finite set closed in the first sense**, given by names.
* `ca_no_least`: for the second closure there is no least one: ω + 2 lies in two closed sets whose intersection is not closed.
* `cl_read`, `ca_read`: whether S is closed can be read from the facts between the points of S.
-/

namespace LogicUnity.CrossRepo.MainMeasClos
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren norm norm_dec norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### The definitions -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- The points 0 and 1. -/
noncomputable abbrev o0 : (plus r h).Iter I := pt r h []
noncomputable abbrev o1 : (plus r h).Iter I := pt r h [(none, [])]

/-- b is the last indecomposable summand of p, and a is the least point with a + b = p. -/
def Last (p a b : (plus r h).Iter I) : Prop := Ind r h b ∧ iadd r h a b = p ∧ ∀ a', iadd r h a' b = p → a ≤ a'

/-- p is indecomposable, p = x·m for a mark m, and x is least. -/
def Fac (p x m : (plus r h).Iter I) : Prop := Ind r h p ∧ Tim r h x m p ∧ ∀ x', Tim r h x' m p → x ≤ x'

/-- **Closed under the parts of the normal form.** -/
structure Cl (S : Set ((plus r h).Iter I)) : Prop where
  zero : o0 r h ∈ S
  one : o1 r h ∈ S
  sum : ∀ p ∈ S, ∀ a b, Last r h p a b → a ∈ S ∧ b ∈ S
  mul : ∀ p ∈ S, ∀ x m, Fac r h p x m → x ∈ S ∧ m ∈ S

/-- p is a sum or a product of points of S below p. -/
def Val (S : Set ((plus r h).Iter I)) (p : (plus r h).Iter I) : Prop :=
  (∃ a ∈ S, ∃ b ∈ S, a < p ∧ b < p ∧ iadd r h a b = p) ∨ ∃ x ∈ S, ∃ m ∈ S, x < p ∧ m < p ∧ Tim r h x m p

/-- **Closed in the sense of Carlson**: a point of S that is a value at smaller points is a value at smaller points of S. -/
structure Ca (S : Set ((plus r h).Iter I)) : Prop where
  zero : o0 r h ∈ S
  one : o1 r h ∈ S
  val : ∀ p ∈ S, Val r h Set.univ p → Val r h S p

/-! ### Normal names -/

theorem normal_name (p : (plus r h).Iter I) : ∃ L, nrm L = L ∧ pt r h L = p := by
  obtain ⟨L, rfl⟩ := all_named r h p
  exact ⟨nrm L, nrm_idem L, (pt_eq_iff r h _ _).mpr (nrm_idem L)⟩

end

section
variable {I : Type v} [LinearOrder I]

/-- A term added to a normal name cuts off a tail. -/
theorem nrm_snoc {t : Nm I} (ht : nf t = t) : ∀ A : Tm I, nrm A = A → ∃ A0 A1, A = A0 ++ A1 ∧ nrm (A ++ [t]) = A0 ++ [t]
  | [], _ => ⟨[], [], rfl, by change put nlt (nf t) [] = _; rw [ht]; rfl⟩
  | s :: A, n => by
    obtain ⟨n1, n2⟩ := (nrm_iff _).mp n
    have hs := n1 s List.mem_cons_self
    obtain ⟨A0, A1, e, e'⟩ := nrm_snoc ht A ((nrm_iff _).mpr ⟨fun t ht => n1 t (List.mem_cons_of_mem _ ht), (List.pairwise_cons.mp n2).2⟩)
    have e2 : nrm (s :: A ++ [t]) = put nlt s (A0 ++ [t]) := by
      change put nlt (nf s) (nrm (A ++ [t])) = _
      rw [hs, e']
    cases A0 with
    | nil =>
      by_cases l : nlt s t = true
      · exact ⟨[], s :: A, rfl, by rw [e2]; simp [put, l]⟩
      · exact ⟨[s], A, rfl, by rw [e2]; simp [put, l]⟩
    | cons b A0 =>
      have l : nlt s b = false := (List.pairwise_cons.mp n2).1 b (by rw [e]; simp)
      exact ⟨s :: b :: A0, A1, by rw [e]; rfl, by rw [e2]; simp [put, l]⟩

/-- The same for exponents. -/
theorem norm_snoc (j : ℕ) : ∀ l : List ℕ, norm l = l → ∃ l0 l1, l = l0 ++ l1 ∧ norm (l ++ [j]) = l0 ++ [j]
  | [], _ => ⟨[], [], rfl, norm_of_dec (List.pairwise_singleton _ _)⟩
  | k :: l, n => by
    have d : MainMeasCalc.Dec (k :: l) := by rw [← n]; exact norm_dec _
    obtain ⟨d1, d2⟩ := List.pairwise_cons.mp d
    obtain ⟨l0, l1, e, e'⟩ := norm_snoc j l (norm_of_dec d2)
    have e2 : norm (k :: l ++ [j]) = MainMeasCalc.put k (l0 ++ [j]) := by
      change MainMeasCalc.put k (norm (l ++ [j])) = _
      rw [e']
    cases l0 with
    | nil =>
      by_cases c : k < j
      · exact ⟨[], k :: l, rfl, by rw [e2]; simp [MainMeasCalc.put, c]⟩
      · exact ⟨[k], l, rfl, by rw [e2]; simp [MainMeasCalc.put, c]⟩
    | cons b l0 =>
      have c : b ≤ k := d1 b (by rw [e]; simp)
      exact ⟨k :: b :: l0, l1, by rw [e]; rfl, by rw [e2]; simp [MainMeasCalc.put, not_lt.mpr c]⟩

theorem nrm_pre {A B : Tm I} (n : nrm (A ++ B) = A ++ B) : nrm A = A := by
  obtain ⟨n1, n2⟩ := (nrm_iff _).mp n
  exact (nrm_iff _).mpr ⟨fun t ht => n1 t (List.mem_append_left _ ht), (List.pairwise_append.mp n2).1⟩

theorem nf_mem {L : Tm I} (n : nrm L = L) {t : Nm I} (ht : t ∈ L) : nf t = t := ((nrm_iff _).mp n).1 t ht

theorem nf_pre {o : Option I} {l l' : List ℕ} (n : nf ((o, l ++ l') : Nm I) = (o, l ++ l')) : nf ((o, l) : Nm I) = (o, l) := by
  have e : norm (l ++ l') = l ++ l' := congrArg Prod.snd n
  have d : MainMeasCalc.Dec (l ++ l') := by rw [← e]; exact norm_dec _
  exact Prod.ext rfl (norm_of_dec (List.pairwise_append.mp d).1)

theorem nrm_one {t : Nm I} (n : nf t = t) : nrm [t] = [t] :=
  (nrm_iff _).mpr ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact n, List.pairwise_singleton _ _⟩

/-- **The parts of a name**: 1, the beginnings, the beginnings of the terms, the marks. -/
def hl (L : Tm I) : List (Tm I) :=
  [(none, [])] :: (begs (nrm L) ++ (nrm L).flatMap fun t => (begs t.2).map (fun l => [(t.1, l)]) ++ t.2.map fun j => [(none, [j])])

theorem mem_hl {L K : Tm I} : K ∈ hl L ↔ K = [(none, [])] ∨ (∃ K', nrm L = K ++ K') ∨ ∃ t ∈ nrm L,
    (∃ l l', t.2 = l ++ l' ∧ K = [(t.1, l)]) ∨ ∃ j ∈ t.2, K = [(none, [j])] := by
  simp only [hl, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map, mem_begs]
  refine or_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun t => and_congr_right fun _ => or_congr ?_ ?_))
  · constructor
    · rintro ⟨l, ⟨l', e⟩, rfl⟩; exact ⟨l, l', e, rfl⟩
    · rintro ⟨l, l', e, rfl⟩; exact ⟨l, ⟨l', e⟩, rfl⟩
  · exact exists_congr fun j => and_congr_right fun _ => eq_comm

/-- The parts are normal names. -/
theorem hl_nrm {L K : Tm I} (hK : K ∈ hl L) : nrm K = K := by
  rcases mem_hl.mp hK with rfl | ⟨K', e⟩ | ⟨t, ht, ⟨l, l', e, rfl⟩ | ⟨j, hj, rfl⟩⟩
  · rfl
  · exact nrm_pre (B := K') (by rw [← e]; exact nrm_idem L)
  · exact nrm_beg ht e
  · exact nrm_one (Prod.ext rfl (norm_of_dec (List.pairwise_singleton _ _)))

/-- Parts of parts are parts. -/
theorem hl_hl {L K M : Tm I} (hK : K ∈ hl L) (hM : M ∈ hl K) : M ∈ hl L := by
  have n := hl_nrm hK
  have nil : ([] : Tm I) ∈ hl L := mem_hl.mpr (.inr (.inl ⟨nrm L, rfl⟩))
  have one : ([(none, [])] : Tm I) ∈ hl L := mem_hl.mpr (.inl rfl)
  -- the parts of a term
  have term {o : Option I} {l : List ℕ} (H1 : ∀ l0 l1, l = l0 ++ l1 → ([(o, l0)] : Tm I) ∈ hl L) (H2 : ∀ j ∈ l, ([(none, [j])] : Tm I) ∈ hl L)
      (e : K = [(o, l)]) : M ∈ hl L := by
    rcases mem_hl.mp hM with rfl | ⟨K', e'⟩ | ⟨t, ht, H⟩
    · exact one
    · rw [n, e] at e'
      cases M with
      | nil => exact nil
      | cons a M =>
        obtain ⟨rfl, e2⟩ := List.cons.inj e'
        obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp e2.symm
        exact H1 l [] (List.append_nil _).symm
    · rw [n, e] at ht
      obtain rfl := List.mem_singleton.mp ht
      rcases H with ⟨l0, l1, e, rfl⟩ | ⟨j, hj, rfl⟩
      exacts [H1 l0 l1 e, H2 j hj]
  rcases mem_hl.mp hK with rfl | ⟨K', e⟩ | ⟨t, ht, ⟨l, l', e, e'⟩ | ⟨j, hj, e'⟩⟩
  · refine term (o := none) (l := []) (fun l0 l1 e => ?_) (fun j hj => absurd hj List.not_mem_nil) rfl
    rw [(List.append_eq_nil_iff.mp e.symm).1]; exact one
  · rcases mem_hl.mp hM with rfl | ⟨K2, e2⟩ | ⟨t, ht, H⟩
    · exact one
    · exact mem_hl.mpr (.inr (.inl ⟨K2 ++ K', by rw [e, ← n, e2, List.append_assoc]⟩))
    · exact mem_hl.mpr (.inr (.inr ⟨t, by rw [e]; exact List.mem_append_left _ (n ▸ ht), H⟩))
  · refine term (fun l0 l1 e1 => ?_) (fun j hj => ?_) e'
    · exact mem_hl.mpr (.inr (.inr ⟨t, ht, .inl ⟨l0, l1 ++ l', by rw [e, e1, List.append_assoc], rfl⟩⟩))
    · exact mem_hl.mpr (.inr (.inr ⟨t, ht, .inr ⟨j, by rw [e]; exact List.mem_append_left _ hj, rfl⟩⟩))
  · refine term (fun l0 l1 e1 => ?_) (fun i hi => ?_) e'
    · cases l0 with
      | nil => exact one
      | cons a l0 =>
        obtain ⟨rfl, e2⟩ := List.cons.inj e1
        obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp e2.symm
        exact mem_hl.mpr (.inr (.inr ⟨t, ht, .inr ⟨j, hj, rfl⟩⟩))
    · rw [List.mem_singleton.mp hi]
      exact mem_hl.mpr (.inr (.inr ⟨t, ht, .inr ⟨j, hj, rfl⟩⟩))

end

/-! ### The parts of a point -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

theorem pre_le (A B : Tm I) : pt r h A ≤ pt r h (A ++ B) := by
  have := add_mono r h (le_refl (pt r h A)) (zero_le r h (pt r h B))
  rwa [iadd_pt, iadd_pt, List.append_nil] at this

theorem mem_le {A : Tm I} {t : Nm I} (ht : t ∈ A) : pt r h [t] ≤ pt r h A := by
  have := le_isum r h (p := fun t => pt r h [t]) ht
  rwa [isum_pt] at this

theorem pow_le (o : Option I) (l : List ℕ) : ∀ l', pt r h [(o, l)] ≤ pt r h [(o, l ++ l')] := by
  intro l'
  induction l' using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton l' j ih =>
    refine ih.trans ?_
    rw [← List.append_assoc, ← imul_pt]
    exact (lt_mul r h j (pt_pos r h _ _).ne').le

/-- The least a with a + b = p for the last term b. -/
theorem last_pt {A : Tm I} {t : Nm I} (n : nrm (A ++ [t]) = A ++ [t]) : Last r h (pt r h (A ++ [t])) (pt r h A) (pt r h [t]) := by
  refine ⟨ind_pt r h t, iadd_pt r h A [t], fun a' e => ?_⟩
  obtain ⟨A', n', rfl⟩ := normal_name r h a'
  have nt := nf_mem n (List.mem_append_right _ (List.mem_singleton_self t))
  obtain ⟨B0, B1, e1, e2⟩ := nrm_snoc nt A' n'
  rw [iadd_pt, pt_eq_iff, e2, n] at e
  rw [e1, (List.append_inj' e rfl).1]
  exact pre_le r h _ _

/-- Every such representation begins with it. -/
theorem sum_parts {L A : Tm I} (n : nrm L = L) (n' : nrm A = A) {b : (plus r h).Iter I} (ib : Ind r h b) (e : iadd r h (pt r h A) b = pt r h L) :
    ∃ A0 A1 t, A = A0 ++ A1 ∧ L = A0 ++ [t] ∧ b = pt r h [t] := by
  obtain ⟨t, rfl⟩ := (ind_iff r h b).mp ib
  have e0 : pt r h [t] = pt r h [nf t] := (pt_eq_iff r h _ _).mpr (by change put nlt (nf t) [] = put nlt (nf (nf t)) []; rw [nf_idem])
  rw [e0] at e ⊢
  obtain ⟨A0, A1, e1, e2⟩ := nrm_snoc (nf_idem t) A n'
  rw [iadd_pt, pt_eq_iff, e2, n] at e
  exact ⟨A0, A1, nf t, e1, e.symm, rfl⟩

theorem last_unique {A : Tm I} {t : Nm I} (n : nrm (A ++ [t]) = A ++ [t]) {a b : (plus r h).Iter I} (H : Last r h (pt r h (A ++ [t])) a b) :
    a = pt r h A ∧ b = pt r h [t] := by
  obtain ⟨A', n', rfl⟩ := normal_name r h a
  obtain ⟨A0, A1, t', e1, e2, rfl⟩ := sum_parts r h n n' H.1 H.2.1
  obtain ⟨rfl, e3⟩ := List.append_inj' e2 rfl
  obtain rfl := (List.cons.inj e3).1
  exact ⟨le_antisymm (H.2.2 _ (iadd_pt r h _ _)) (by rw [e1]; exact pre_le r h _ _), rfl⟩

/-- The products that give a point of one term. -/
theorem mul_parts {t : Nm I} (nt : nf t = t) {X : Tm I} (n : nrm X = X) {m : (plus r h).Iter I} (e : Tim r h (pt r h X) m (pt r h [t])) :
    ∃ t1 X1 l0 l1 j, X = t1 :: X1 ∧ t1.2 = l0 ++ l1 ∧ t = (t1.1, l0 ++ [j]) ∧ m = pow r h j := by
  obtain ⟨j, rfl, e⟩ := e
  cases X with
  | nil => rw [mul_zero'] at e; exact absurd e (pt_pos r h t []).ne
  | cons t1 X1 =>
    have d := ((nrm_iff _).mp n)
    rw [imul_head r h j t1.1 t1.2 X1 d.2, pt_eq_iff] at e
    obtain ⟨l0, l1, e1, e2⟩ := norm_snoc j t1.2 (congrArg Prod.snd (d.1 t1 List.mem_cons_self))
    have e3 : ([nf (t1.1, t1.2 ++ [j])] : Tm I) = [nf t] := e
    rw [nt] at e3
    exact ⟨t1, X1, l0, l1, j, rfl, e1, by rw [← (List.cons.inj e3).1]; exact Prod.ext rfl e2, rfl⟩

theorem fac_pt {o : Option I} {l : List ℕ} {j : ℕ} (n : nf ((o, l ++ [j]) : Nm I) = (o, l ++ [j])) :
    Fac r h (pt r h [(o, l ++ [j])]) (pt r h [(o, l)]) (pow r h j) := by
  refine ⟨ind_pt r h _, ⟨j, rfl, imul_pt r h j o l⟩, fun x' e => ?_⟩
  obtain ⟨X, nX, rfl⟩ := normal_name r h x'
  obtain ⟨t1, X1, l0, l1, i, rfl, e1, e2, -⟩ := mul_parts r h n nX e
  obtain ⟨rfl, e3⟩ := Prod.mk.inj e2
  obtain ⟨rfl, -⟩ := List.append_inj' e3 rfl
  refine (pow_le r h t1.1 l l1).trans ?_
  rw [← e1]; exact mem_le r h List.mem_cons_self

theorem fac_unique {o : Option I} {l : List ℕ} {j : ℕ} (n : nf ((o, l ++ [j]) : Nm I) = (o, l ++ [j])) {x m : (plus r h).Iter I}
    (H : Fac r h (pt r h [(o, l ++ [j])]) x m) : x = pt r h [(o, l)] ∧ m = pow r h j := by
  obtain ⟨X, nX, rfl⟩ := normal_name r h x
  obtain ⟨t1, X1, l0, l1, i, rfl, e1, e2, rfl⟩ := mul_parts r h n nX H.2.1
  obtain ⟨rfl, e3⟩ := Prod.mk.inj e2
  obtain ⟨rfl, e4⟩ := List.append_inj' e3 rfl
  obtain rfl := (List.cons.inj e4).1
  refine ⟨le_antisymm (H.2.2 _ ⟨j, rfl, imul_pt r h j _ _⟩) ?_, rfl⟩
  refine (pow_le r h t1.1 l l1).trans ?_
  rw [← e1]; exact mem_le r h List.mem_cons_self

/-- A seed or 1 has no factors. -/
theorem fac_base {o : Option I} {x m : (plus r h).Iter I} (e : Tim r h x m (pt r h [(o, [])])) : False := by
  obtain ⟨X, nX, rfl⟩ := normal_name r h x
  obtain ⟨t1, X1, l0, l1, j, -, -, e2, -⟩ := mul_parts r h rfl nX e
  simp at e2

/-- Every point is 0 or has a last summand. -/
theorem split_last (p : (plus r h).Iter I) : p = o0 r h ∨ ∃ A t, nrm (A ++ [t]) = A ++ [t] ∧ p = pt r h (A ++ [t]) := by
  obtain ⟨L, n, rfl⟩ := normal_name r h p
  rcases List.eq_nil_or_concat L with rfl | ⟨A, t, e⟩
  · exact .inl rfl
  · rw [List.concat_eq_append] at e
    subst e
    exact .inr ⟨A, t, n, rfl⟩

/-- An indecomposable point is 1, a seed or a product. -/
theorem split_ind {p : (plus r h).Iter I} (i : Ind r h p) : (∃ o, p = pt r h [(o, [])]) ∨
    ∃ (o : Option I) (l : List ℕ) (j : ℕ), nf ((o, l ++ [j]) : Nm I) = (o, l ++ [j]) ∧ p = pt r h [(o, l ++ [j])] := by
  obtain ⟨⟨o, l⟩, rfl⟩ := (ind_iff r h p).mp i
  have e0 : pt r h [(o, l)] = pt r h [nf (o, l)] := (pt_eq_iff r h _ _).mpr (by change put nlt (nf _) [] = put nlt (nf (nf _)) []; rw [nf_idem])
  have n := nf_idem (o, l)
  rw [e0]
  obtain ⟨l', hl'⟩ : ∃ l', nf (o, l) = (o, l') := ⟨_, rfl⟩
  rw [hl'] at n ⊢
  rcases List.eq_nil_or_concat l' with rfl | ⟨k, j, e⟩
  · exact .inl ⟨o, rfl⟩
  · rw [List.concat_eq_append] at e
    subst e
    exact .inr ⟨o, k, j, n, rfl⟩

/-! ### Closure in terms of names, and read from the facts -/

/-- **What can be read from the facts between the points of S.** -/
structure Rd (S : Set ((plus r h).Iter I)) : Prop where
  zero : o0 r h ∈ S
  one : o1 r h ∈ S
  sum : ∀ p ∈ S, p = o0 r h ∨ ∃ a ∈ S, ∃ b ∈ S, Ind r h b ∧ iadd r h a b = p
  mul : ∀ p ∈ S, Ind r h p → Closed r h p ∨ ∃ x ∈ S, ∃ m ∈ S, Tim r h x m p

theorem Cl.rd {S : Set ((plus r h).Iter I)} (H : Cl r h S) : Rd r h S := by
  refine ⟨H.zero, H.one, fun p hp => ?_, fun p hp i => ?_⟩
  · rcases split_last r h p with e | ⟨A, t, n, rfl⟩
    · exact .inl e
    · have l := last_pt r h n
      obtain ⟨ha, hb⟩ := H.sum _ hp _ _ l
      exact .inr ⟨_, ha, _, hb, l.1, l.2.1⟩
  · rcases split_ind r h i with ⟨o, rfl⟩ | ⟨o, l, j, n, rfl⟩
    · exact .inl (closed_base r h o)
    · have f := fac_pt r h n
      obtain ⟨hx, hm⟩ := H.mul _ hp _ _ f
      exact .inr ⟨_, hx, _, hm, f.2.1⟩

theorem add_lt {a b : (plus r h).Iter I} (hb : b ≠ o0 r h) : a < iadd r h a b := by
  obtain ⟨A, nA, rfl⟩ := normal_name r h a
  obtain ⟨B, nB, rfl⟩ := normal_name r h b
  rw [iadd_pt]
  refine lt_of_le_of_ne (pre_le r h A B) fun e => ?_
  obtain ⟨s, g, e⟩ := sample_eq r h _ _ (supp (A ++ B)) e
  have o : ∀ t ∈ B, Over (supp (A ++ B)) t := fun t ht => over_supp _ (List.mem_append_right _ ht)
  rw [ev_append] at e
  have z : ev s B = 0 := by
    have : ev s A + 0 = ev s A + ev s B := by rw [add_zero]; exact e
    exact ((add_right_inj _).mp this).symm
  cases B with
  | nil => exact hb rfl
  | cons t B =>
    rw [ev_sm h g o] at z
    have z : ω ^ ex s t + sm (ex s) B = 0 := z
    exact absurd (le_self_add.trans z.le) (not_le.mpr (pw_pos _))

theorem add_ge (a b : (plus r h).Iter I) : b ≤ iadd r h a b := by
  obtain ⟨B, rfl⟩ := all_named r h b
  have := add_mono r h (zero_le r h a) (le_refl (pt r h B))
  rwa [iadd_pt, List.nil_append] at this

variable [WellFoundedLT I]

/-- **From the facts to all parts.** -/
theorem Rd.parts {S : Set ((plus r h).Iter I)} (H : Rd r h S) : ∀ p ∈ S, ∀ L, nrm L = L → pt r h L = p → ∀ K ∈ hl L, pt r h K ∈ S := by
  have wf := iter_wf r h I
  intro p
  induction p using WellFoundedLT.induction with
  | _ p ih =>
  intro hp L n e K hK
  have one (o : Option I) (l : List ℕ) (nt : nf ((o, l) : Nm I) = (o, l)) (hp : pt r h [(o, l)] ∈ S) (ih : ∀ y < pt r h [(o, l)], y ∈ S →
      ∀ L, nrm L = L → pt r h L = y → ∀ K ∈ hl L, pt r h K ∈ S) : (∀ l0 l1, l = l0 ++ l1 → pt r h [(o, l0)] ∈ S) ∧ ∀ j ∈ l, pt r h [((none, [j]) : Nm I)] ∈ S := by
    rcases List.eq_nil_or_concat l with rfl | ⟨k, j, e⟩
    · exact ⟨fun l0 l1 e => by rw [(List.append_eq_nil_iff.mp e.symm).1]; exact hp, fun j hj => absurd hj List.not_mem_nil⟩
    rw [List.concat_eq_append] at e
    subst e
    rcases H.mul _ hp (ind_pt r h _) with c | ⟨x, hx, m, hm, t⟩
    · exfalso
      rcases closed_cases r h c with e | ⟨o', e⟩
      · exact (pt_pos r h _ _).ne' e
      · rw [pt_eq_iff, nrm_one nt] at e
        have e : ([(o, k ++ [j])] : Tm I) = [(o', [])] := e
        simp at e
    · obtain ⟨X, nX, rfl⟩ := normal_name r h x
      obtain ⟨t1, X1, l0, l1, i, rfl, e1, e2, rfl⟩ := mul_parts r h nt nX t
      obtain ⟨rfl, e3⟩ := Prod.mk.inj e2
      obtain ⟨rfl, e4⟩ := List.append_inj' e3 rfl
      obtain rfl := (List.cons.inj e4).1
      have lt : pt r h (t1 :: X1) < pt r h [(t1.1, k ++ [j])] := by
        obtain ⟨i, -, e⟩ := t
        rw [← e]; exact lt_mul r h i (pt_pos r h _ _).ne'
      have G := ih _ lt hx _ nX rfl
      have mt : t1 ∈ nrm (t1 :: X1) := by rw [nX]; exact List.mem_cons_self
      constructor
      · intro a b e
        rcases List.eq_nil_or_concat b with rfl | ⟨b, c, eb⟩
        · rw [List.append_nil] at e; rw [← e]; exact hp
        · rw [List.concat_eq_append] at eb
          subst eb
          rw [← List.append_assoc] at e
          obtain ⟨e, -⟩ := List.append_inj' e rfl
          exact G _ (mem_hl.mpr (.inr (.inr ⟨t1, mt, .inl ⟨a, b ++ l1, by rw [e1, e, List.append_assoc], rfl⟩⟩)))
      · intro i hi
        rcases List.mem_append.mp hi with hi | hi
        · exact G _ (mem_hl.mpr (.inr (.inr ⟨t1, mt, .inr ⟨i, by rw [e1]; exact List.mem_append_left _ hi, rfl⟩⟩)))
        · rw [List.mem_singleton.mp hi]; exact hm
  rcases H.sum p hp with e0 | ⟨a, ha, b, hb, ib, es⟩
  · rw [e0, pt_eq_iff, n] at e
    have e : L = [] := e
    subst e
    rcases mem_hl.mp hK with rfl | ⟨K', e'⟩ | ⟨t, ht, -⟩
    · exact H.one
    · rw [(List.append_eq_nil_iff.mp e'.symm).1]; exact H.zero
    · exact absurd ht List.not_mem_nil
  obtain ⟨A, nA, rfl⟩ := normal_name r h a
  obtain ⟨A0, A1, t, e1, rfl, rfl⟩ := sum_parts r h n nA ib (es.trans e.symm)
  have la : pt r h A < p := by rw [← es]; exact add_lt r h ib.1.ne'
  have nt := nf_mem n (List.mem_append_right _ (List.mem_singleton_self t))
  have Ga := ih _ la ha A nA rfl
  have Gb : (∀ l0 l1, t.2 = l0 ++ l1 → pt r h [(t.1, l0)] ∈ S) ∧ ∀ j ∈ t.2, pt r h [((none, [j]) : Nm I)] ∈ S := by
    refine one t.1 t.2 nt hb fun y hy => ih y (hy.trans_le ?_)
    rw [← es]; exact add_ge r h _ _
  rcases mem_hl.mp hK with rfl | ⟨K', e'⟩ | ⟨s, hs, Q⟩
  · exact H.one
  · rw [n] at e'
    rcases List.eq_nil_or_concat K' with rfl | ⟨K', c, ec⟩
    · rw [List.append_nil] at e'; rw [← e', e]; exact hp
    · rw [List.concat_eq_append] at ec
      subst ec
      rw [← List.append_assoc] at e'
      obtain ⟨e', -⟩ := List.append_inj' e' rfl
      exact Ga _ (mem_hl.mpr (.inr (.inl ⟨K' ++ A1, by rw [nA, e1, e', List.append_assoc]⟩)))
  · rw [n] at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact Ga _ (mem_hl.mpr (.inr (.inr ⟨s, by rw [nA, e1]; exact List.mem_append_left _ hs, Q⟩)))
    · obtain rfl := List.mem_singleton.mp hs
      rcases Q with ⟨l0, l1, e, rfl⟩ | ⟨j, hj, rfl⟩
      exacts [Gb.1 l0 l1 e, Gb.2 j hj]

omit [WellFoundedLT I] in
/-- From all parts to the closure. -/
theorem cl_of_parts {S : Set ((plus r h).Iter I)} (z : o0 r h ∈ S) (o : o1 r h ∈ S) (H : ∀ L, nrm L = L → pt r h L ∈ S → ∀ K ∈ hl L, pt r h K ∈ S) :
    Cl r h S := by
  refine ⟨z, o, fun p hp a b l => ?_, fun p hp x m f => ?_⟩
  · rcases split_last r h p with rfl | ⟨A, t, n, rfl⟩
    · have := add_lt r h (a := a) l.1.1.ne'
      rw [l.2.1] at this
      exact absurd this (not_lt.mpr (zero_le r h a))
    · obtain ⟨rfl, rfl⟩ := last_unique r h n l
      have G := H _ n hp
      exact ⟨G _ (mem_hl.mpr (.inr (.inl ⟨[t], n⟩))), G _ (mem_hl.mpr (.inr (.inr ⟨t, by rw [n]; simp, .inl ⟨t.2, [], (List.append_nil _).symm, rfl⟩⟩)))⟩
  · rcases split_ind r h f.1 with ⟨o, rfl⟩ | ⟨o, l, j, n, rfl⟩
    · exact (fac_base r h f.2.1).elim
    · obtain ⟨rfl, rfl⟩ := fac_unique r h n f
      have G := H _ (nrm_one n) hp
      have m : (o, l ++ [j]) ∈ nrm [((o, l ++ [j]) : Nm I)] := by rw [nrm_one n]; exact List.mem_singleton_self _
      exact ⟨G _ (mem_hl.mpr (.inr (.inr ⟨_, m, .inl ⟨l, [j], rfl, rfl⟩⟩))), G _ (mem_hl.mpr (.inr (.inr ⟨_, m, .inr ⟨j, by simp, rfl⟩⟩)))⟩

/-- **The first closure can be read from the facts.** -/
theorem cl_read (S : Set ((plus r h).Iter I)) : Cl r h S ↔ Rd r h S :=
  ⟨fun H => H.rd r h, fun H => cl_of_parts r h H.zero H.one fun L n hL => H.parts r h _ hL L n rfl⟩

/-- **The first closure in terms of names**: S contains 0, 1 and all parts of its points. -/
theorem cl_iff (S : Set ((plus r h).Iter I)) : Cl r h S ↔ o0 r h ∈ S ∧ o1 r h ∈ S ∧ ∀ L, nrm L = L → pt r h L ∈ S → ∀ K ∈ hl L, pt r h K ∈ S :=
  ⟨fun H => ⟨H.zero, H.one, fun L n hL => (H.rd r h).parts r h _ hL L n rfl⟩, fun H => cl_of_parts r h H.1 H.2.1 H.2.2⟩

/-! ### The least closed set -/

/-- The parts of a list of names. -/
def hull {I : Type v} [LinearOrder I] (v : List (Tm I)) : List (Tm I) := [] :: [(none, [])] :: v.flatMap hl

/-- The points of a list of names. -/
def ptS (v : List (Tm I)) : Set ((plus r h).Iter I) := {p | ∃ K ∈ v, pt r h K = p}

theorem hull_cl (v : List (Tm I)) : Cl r h (ptS r h (hull v)) := by
  refine cl_of_parts r h ⟨[], List.mem_cons_self, rfl⟩ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩ fun L n hL K hK => ?_
  obtain ⟨M, hM, e⟩ := hL
  have nM : nrm M = M := by
    rcases List.mem_cons.mp hM with rfl | hM
    · rfl
    rcases List.mem_cons.mp hM with rfl | hM
    · rfl
    obtain ⟨N, -, hN⟩ := List.mem_flatMap.mp hM
    exact hl_nrm hN
  rw [pt_eq_iff, nM, n] at e
  subst e
  refine ⟨K, ?_, rfl⟩
  have base {M : Tm I} (hM : M = [] ∨ M = [(none, [])]) (hK : K ∈ hl M) : K ∈ hull v := by
    have : K = [] ∨ K = [(none, [])] := by
      rcases hM with rfl | rfl
      · rcases mem_hl.mp hK with rfl | ⟨K', e⟩ | ⟨t, ht, -⟩
        · exact .inr rfl
        · exact .inl (List.append_eq_nil_iff.mp e.symm).1
        · exact absurd ht List.not_mem_nil
      · rcases mem_hl.mp hK with rfl | ⟨K', e⟩ | ⟨t, ht, H⟩
        · exact .inr rfl
        · have e : ([(none, [])] : Tm I) = K ++ K' := e
          cases K with
          | nil => exact .inl rfl
          | cons a K =>
            obtain ⟨rfl, e2⟩ := List.cons.inj e
            rw [(List.append_eq_nil_iff.mp e2.symm).1]; exact .inr rfl
        · have ht : t ∈ ([(none, [])] : Tm I) := ht
          obtain rfl := List.mem_singleton.mp ht
          rcases H with ⟨l0, l1, e, rfl⟩ | ⟨j, hj, rfl⟩
          · rw [(List.append_eq_nil_iff.mp e.symm).1]; exact .inr rfl
          · exact absurd hj List.not_mem_nil
    rcases this with rfl | rfl <;> simp [hull]
  rcases List.mem_cons.mp hM with e | hM
  · exact base (.inl e) hK
  rcases List.mem_cons.mp hM with e | hM
  · exact base (.inr e) hK
  obtain ⟨N, hN, hM⟩ := List.mem_flatMap.mp hM
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨N, hN, hl_hl hM hK⟩))

theorem sub_hull (v : List (Tm I)) : ptS r h v ⊆ ptS r h (hull v) := by
  rintro _ ⟨L, hL, rfl⟩
  exact ⟨nrm L, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨L, hL, mem_hl.mpr (.inr (.inl ⟨[], (List.append_nil _).symm⟩))⟩)),
    (pt_eq_iff r h _ _).mpr (nrm_idem L)⟩

/-- **The hull is the least closed set with these points.** -/
theorem hull_least (v : List (Tm I)) {S : Set ((plus r h).Iter I)} (H : Cl r h S) (sub : ptS r h v ⊆ S) : ptS r h (hull v) ⊆ S := by
  rintro _ ⟨K, hK, rfl⟩
  rcases List.mem_cons.mp hK with rfl | hK
  · exact H.zero
  rcases List.mem_cons.mp hK with rfl | hK
  · exact H.one
  obtain ⟨L, hL, hK⟩ := List.mem_flatMap.mp hK
  refine ((cl_iff r h S).mp H).2.2 (nrm L) (nrm_idem L) ?_ K ?_
  · rw [(pt_eq_iff r h (nrm L) L).mpr (nrm_idem L)]; exact sub ⟨L, hL, rfl⟩
  · unfold hl at hK ⊢; rwa [nrm_idem]

omit [WellFoundedLT I] in
theorem ptS_finite (v : List (Tm I)) : (ptS r h v).Finite :=
  ((List.finite_toSet v).image (pt r h)).subset fun _ ⟨K, hK, e⟩ => ⟨K, hK, e⟩

/-- **Every finite set of points lies in a least closed set, and this set is finite.** -/
theorem exists_hull (S : Set ((plus r h).Iter I)) (hS : S.Finite) : ∃ v : List (Tm I), ptS r h v = S ∧ (ptS r h (hull v)).Finite ∧ Cl r h (ptS r h (hull v)) ∧
    S ⊆ ptS r h (hull v) ∧ ∀ S', Cl r h S' → S ⊆ S' → ptS r h (hull v) ⊆ S' := by
  choose nm hnm using fun p : (plus r h).Iter I => all_named r h p
  let v := hS.toFinset.toList.map nm
  have e : ptS r h v = S := by
    ext p; constructor
    · rintro ⟨K, hK, rfl⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hK
      rw [hnm]; simpa using hq
    · intro hp
      exact ⟨nm p, List.mem_map.mpr ⟨p, by simpa using hp, rfl⟩, hnm p⟩
  exact ⟨v, e, ptS_finite r h _, hull_cl r h v, e ▸ sub_hull r h v, fun S' H sub => hull_least r h v H (e ▸ sub)⟩

end

/-! ### Carlson's closure -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

theorem one_le {p : (plus r h).Iter I} (hp : p ≠ o0 r h) : o1 r h ≤ p := by
  rcases split_last r h p with e | ⟨A, t, -, rfl⟩
  · exact absurd e hp
  · refine le_trans ?_ (mem_le r h (List.mem_append_right A (List.mem_singleton_self t)))
    obtain ⟨s, g⟩ := fine_nonempty r h (supp [t])
    refine not_lt.mp fun l => ?_
    rw [one_lt r h g (over_supp [t] List.mem_cons_self) (fun i e => absurd e (by simp))] at l
    have e : ex s ((none, []) : Nm I) = 0 := rfl
    rw [e] at l
    exact not_lt_zero l

/-- The points that are no value at smaller points: 0, 1, the seeds and the marks. -/
def Bs (p : (plus r h).Iter I) : Prop := p = o0 r h ∨ Ind r h p ∧ (Closed r h p ∨ Mark r h p)

theorem Val.mono {S S' : Set ((plus r h).Iter I)} (sub : S ⊆ S') {p : (plus r h).Iter I} : Val r h S p → Val r h S' p
  | .inl ⟨a, ha, b, hb, H⟩ => .inl ⟨a, sub ha, b, sub hb, H⟩
  | .inr ⟨a, ha, b, hb, H⟩ => .inr ⟨a, sub ha, b, sub hb, H⟩

theorem Bs.not_val {p : (plus r h).Iter I} (B : Bs r h p) (S : Set ((plus r h).Iter I)) : ¬ Val r h S p := by
  intro V
  rcases B with rfl | ⟨i, B⟩
  · rcases V with ⟨a, -, b, -, l, -⟩ | ⟨a, -, b, -, l, -⟩ <;> exact absurd l (not_lt.mpr (zero_le r h a))
  rcases V with ⟨a, -, b, -, l, l', e⟩ | ⟨x, -, m, -, l, l', e⟩
  · exact absurd (i.2 a l b l') (by rw [e]; exact lt_irrefl _)
  rcases B with c | ⟨j, rfl⟩
  · rcases closed_cases r h c with rfl | ⟨o, rfl⟩
    · exact lt_irrefl _ i.1
    · exact fac_base r h e
  · obtain ⟨X, nX, rfl⟩ := normal_name r h x
    obtain ⟨t1, X1, l0, l1, k, -, -, e2, rfl⟩ := mul_parts r h (t := (none, [j])) (Prod.ext rfl (norm_of_dec (List.pairwise_singleton _ _))) nX e
    have e3 : ([] : List ℕ) ++ [j] = l0 ++ [k] := (Prod.mk.inj e2).2
    obtain rfl := (List.cons.inj (List.append_inj' e3 rfl).2).1
    exact lt_irrefl _ l'

/-- In a set closed in the first sense every other point is a value at smaller points of the set. -/
theorem Cl.val {S : Set ((plus r h).Iter I)} (H : Cl r h S) {p : (plus r h).Iter I} (hp : p ∈ S) (B : ¬ Bs r h p) : Val r h S p := by
  rcases split_last r h p with e | ⟨A, t, n, rfl⟩
  · exact absurd (.inl e) B
  rcases List.eq_nil_or_concat A with rfl | ⟨A', c, eA⟩
  · have i : Ind r h (pt r h ([] ++ [t])) := ind_pt r h t
    rcases split_ind r h i with ⟨o, e⟩ | ⟨o, l, j, nt, e⟩
    · exact absurd (.inr ⟨i, .inl (by rw [e]; exact closed_base r h o)⟩) B
    · rw [e] at hp i B ⊢
      obtain ⟨hx, hm⟩ := H.mul _ hp _ _ (fac_pt r h nt)
      have x0 : pt r h [(o, l)] ≠ pt r h [] := (pt_pos r h _ _).ne'
      refine .inr ⟨_, hx, _, hm, ?_, ?_, j, rfl, imul_pt r h j o l⟩
      · rw [← imul_pt]; exact lt_mul r h j x0
      · refine lt_of_le_of_ne ?_ fun e => B (.inr ⟨i, .inr ⟨j, e.symm⟩⟩)
        rw [← imul_pt, ← mul_one']; exact mul_mono r h j (one_le r h x0)
  · have l := last_pt r h n
    obtain ⟨ha, hb⟩ := H.sum _ hp _ _ l
    refine .inl ⟨_, ha, _, hb, ?_, ?_, l.2.1⟩
    · rw [← iadd_pt]; exact add_lt r h (pt_pos r h _ _).ne'
    · refine lt_of_le_of_ne (mem_le r h (List.mem_append_right _ (List.mem_singleton_self t))) fun e => ?_
      rw [pt_eq_iff, n, nrm_one (nf_mem n (List.mem_append_right _ (List.mem_singleton_self t))), eA] at e
      have := congrArg List.length e
      simp at this

/-- **Which points are values at smaller points.** -/
theorem val_iff (p : (plus r h).Iter I) : Val r h Set.univ p ↔ ¬ Bs r h p :=
  ⟨fun V B => B.not_val r h _ V, fun B => Cl.val r h (S := Set.univ) ⟨mem_univ _, mem_univ _, fun _ _ _ _ _ => ⟨mem_univ _, mem_univ _⟩, fun _ _ _ _ _ => ⟨mem_univ _, mem_univ _⟩⟩ (mem_univ _) B⟩

/-- **The first closure implies Carlson's.** -/
theorem cl_ca {S : Set ((plus r h).Iter I)} (H : Cl r h S) : Ca r h S :=
  ⟨H.zero, H.one, fun _ hp V => H.val r h hp ((val_iff r h _).mp V)⟩

/-- **Carlson's closure can be read from the facts.** -/
theorem ca_read (S : Set ((plus r h).Iter I)) : Ca r h S ↔ o0 r h ∈ S ∧ o1 r h ∈ S ∧ ∀ p ∈ S, Bs r h p ∨ Val r h S p := by
  constructor
  · intro H
    exact ⟨H.zero, H.one, fun p hp => (em (Bs r h p)).imp id fun B => H.val p hp ((val_iff r h p).mpr B)⟩
  · rintro ⟨z, o, H⟩
    exact ⟨z, o, fun p hp V => (H p hp).resolve_left ((val_iff r h p).mp V)⟩

/-! The example ω + 2. -/

/-- The names of 2, ω, ω + 1, ω + 2. -/
def e2 : Tm I := [(none, []), (none, [])]
def ew : Tm I := [(none, [0])]
def ew1 : Tm I := [(none, [0]), (none, [])]
def ew2 : Tm I := [(none, [0]), (none, []), (none, [])]

theorem val_sum {S : Set ((plus r h).Iter I)} {A B : Tm I} (ha : pt r h A ∈ S) (hb : pt r h B ∈ S) (nB : pt r h B ≠ o0 r h) (ne : pt r h B ≠ pt r h (A ++ B)) :
    Val r h S (pt r h (A ++ B)) :=
  .inl ⟨_, ha, _, hb, by rw [← iadd_pt]; exact add_lt r h nB, lt_of_le_of_ne (by rw [← iadd_pt]; exact add_ge r h _ _) ne, iadd_pt r h A B⟩

theorem ca_ex1 : Ca r h (ptS r h [[], [(none, [])], ew, ew1, ew2] : Set ((plus r h).Iter I)) := by
  have m {K : Tm I} (hK : K ∈ ([[], [(none, [])], ew, ew1, ew2] : List (Tm I))) : pt r h K ∈ ptS r h [[], [(none, [])], ew, ew1, ew2] := ⟨K, hK, rfl⟩
  refine (ca_read r h _).mpr ⟨m (by simp), m (by simp), ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl
  · exact .inl (.inl rfl)
  · exact .inl (.inr ⟨ind_pt r h _, .inl (closed_base r h none)⟩)
  · exact .inl (.inr ⟨ind_pt r h _, .inr ⟨0, rfl⟩⟩)
  · exact .inr (val_sum r h (A := ew) (B := [(none, [])]) (m (by simp)) (m (by simp)) (pt_pos r h _ _).ne' fun e => by
      have := congrArg List.length ((pt_eq_iff r h _ _).mp e); exact absurd this (of_decide_eq_false rfl))
  · exact .inr (val_sum r h (A := ew1) (B := [(none, [])]) (m (by simp)) (m (by simp)) (pt_pos r h _ _).ne' fun e => by
      have := congrArg List.length ((pt_eq_iff r h _ _).mp e); exact absurd this (of_decide_eq_false rfl))

theorem ca_ex2 : Ca r h (ptS r h [[], [(none, [])], e2, ew, ew2] : Set ((plus r h).Iter I)) := by
  have m {K : Tm I} (hK : K ∈ ([[], [(none, [])], e2, ew, ew2] : List (Tm I))) : pt r h K ∈ ptS r h [[], [(none, [])], e2, ew, ew2] := ⟨K, hK, rfl⟩
  refine (ca_read r h _).mpr ⟨m (by simp), m (by simp), ?_⟩
  rintro _ ⟨K, hK, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
  rcases hK with rfl | rfl | rfl | rfl | rfl
  · exact .inl (.inl rfl)
  · exact .inl (.inr ⟨ind_pt r h _, .inl (closed_base r h none)⟩)
  · exact .inr (val_sum r h (A := [(none, [])]) (B := [(none, [])]) (m (by simp)) (m (by simp)) (pt_pos r h _ _).ne' fun e => by
      have := congrArg List.length ((pt_eq_iff r h _ _).mp e); exact absurd this (of_decide_eq_false rfl))
  · exact .inl (.inr ⟨ind_pt r h _, .inr ⟨0, rfl⟩⟩)
  · exact .inr (val_sum r h (A := ew) (B := e2) (m (by simp)) (m (by simp)) (pt_pos r h _ _).ne' fun e => by
      have := congrArg List.length ((pt_eq_iff r h _ _).mp e); exact absurd this (of_decide_eq_false rfl))

/-- **There is no least set closed in Carlson's sense that contains ω + 2.** -/
theorem ca_no_least : ¬ ∃ S : Set ((plus r h).Iter I), Ca r h S ∧ pt r h ew2 ∈ S ∧ ∀ S', Ca r h S' → pt r h ew2 ∈ S' → S ⊆ S' := by
  rintro ⟨S, H, hS, least⟩
  have s1 := least _ (ca_ex1 r h) ⟨ew2, by simp, rfl⟩
  have s2 := least _ (ca_ex2 r h) ⟨ew2, by simp, rfl⟩
  have ne {K L : Tm I} (H : (nrm K).map Prod.snd ≠ (nrm L).map Prod.snd) : pt r h K ≠ pt r h L := fun e => H (congrArg _ ((pt_eq_iff r h K L).mp e))
  have few {a} (ha : a ∈ S) (l : a < pt r h ew2) : a = pt r h [] ∨ a = pt r h [(none, [])] ∨ a = pt r h ew := by
    obtain ⟨K, hK, rfl⟩ := s1 ha
    obtain ⟨K', hK', e⟩ := s2 ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hK
    rcases hK with rfl | rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hK'
      rcases hK' with rfl | rfl | rfl | rfl | rfl <;> exact absurd e (ne (of_decide_eq_false rfl))
    · exact absurd l (lt_irrefl _)
  have ni : ¬ Ind r h (pt r h ew2 : (plus r h).Iter I) := fun i => by
    obtain ⟨t, e⟩ := (ind_iff r h _).mp i
    have := congrArg List.length ((pt_eq_iff r h _ _).mp e)
    exact absurd this (by change ¬ 3 = 1; decide)
  have V : Val r h Set.univ (pt r h ew2 : (plus r h).Iter I) := (val_iff r h _).mpr fun B => B.elim (ne (of_decide_eq_false rfl)) fun B => ni B.1
  rcases H.val _ hS V with ⟨a, ha, b, hb, la, lb, e⟩ | ⟨x, -, m, -, l, -, j, -, e⟩
  · rcases few ha la with rfl | rfl | rfl <;> rcases few hb lb with rfl | rfl | rfl <;> rw [iadd_pt] at e <;> exact absurd e (ne (of_decide_eq_false rfl))
  · refine ni (e ▸ mul_ind r h j fun e0 => ?_)
    rw [e0, mul_zero'] at e
    exact absurd e (ne (of_decide_eq_false rfl))

end

end LogicUnity.CrossRepo.MainMeasClos

#print axioms LogicUnity.CrossRepo.MainMeasClos.cl_read
#print axioms LogicUnity.CrossRepo.MainMeasClos.exists_hull
#print axioms LogicUnity.CrossRepo.MainMeasClos.ca_read
#print axioms LogicUnity.CrossRepo.MainMeasClos.ca_no_least
