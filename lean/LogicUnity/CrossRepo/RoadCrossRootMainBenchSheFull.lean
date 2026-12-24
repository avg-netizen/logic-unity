import LogicUnity.CrossRepo.RoadCrossRootMainBenchSheDef

/-!
# All first-order formulas: what one point can store

* `Comp c x`: "c is a component of x", by an existential formula of the language: there are u, w, v with u + c = w, w + v = x and c + v ≠ v. `comp_iff`: it says that c
  occurs in the normal form of x.
* `code`: every finite set of components is the set of the components of one point.
* `code_pairs`: so every finite set of pairs (k,l) of numbers with l ≤ k is stored in one point, already along the empty order: (k,l) is in the set if and only if the
  product of the marks number k and l is a component. `code_seeds`: the same for finite sets of pairs (seed, number).
* `lastF`: "there is a last seed". `init_not_full`: an initial part of the indices without a last element, inside an order with a last element, gives a shift that is
  elementary for existential formulas and not for all formulas.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set FirstOrder
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren norm norm_dec norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasClax LogicUnity.CrossRepo.MainMeasShe

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

section
variable {I : Type v} [LinearOrder I]

theorem put_or (a : Nm I) : ∀ L : Tm I, put nlt a L = L ∨ put nlt a L = a :: L
  | [] => .inr rfl
  | b :: L => by
    by_cases c : nlt a b = true
    · exact .inl (if_pos c)
    · exact .inr (if_neg c)

/-- The normal form of a sum ends with the second part. -/
theorem suffix_nrm (U V : Tm I) : ∃ W, nrm (U ++ V) = W ++ nrm V := by
  induction U with
  | nil => exact ⟨[], rfl⟩
  | cons a U ih =>
    obtain ⟨W, e⟩ := ih
    have : nrm ((a :: U) ++ V) = put nlt (nf a) (nrm (U ++ V)) := rfl
    rw [this, e]
    rcases put_or (nf a) (W ++ nrm V) with e' | e' <;> rw [e']
    · exact ⟨W, rfl⟩
    · exact ⟨nf a :: W, rfl⟩

variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- **"c is a component of x"**, in the language. -/
def Comp (c x : (plus r h).Iter I) : Prop := ∃ a w b, iadd r h a c = w ∧ iadd r h w b = x ∧ iadd r h c b ≠ b

/-- **It says that c occurs in the normal form of x.** -/
theorem comp_iff {t : Nm I} (nt : nf t = t) {L : Tm I} (n : nrm L = L) : Comp r h (pt r h [t]) (pt r h L) ↔ t ∈ L := by
  constructor
  · rintro ⟨a, w, b, rfl, e, ne⟩
    obtain ⟨U, -, rfl⟩ := normal_name r h a
    obtain ⟨V, nV, rfl⟩ := normal_name r h b
    rw [iadd_pt, iadd_pt, pt_eq_iff, n, List.append_assoc] at e
    obtain ⟨W, e'⟩ := suffix_nrm U ([t] ++ V)
    have e2 : nrm ([t] ++ V) = put nlt t V := by
      change put nlt (nf t) (nrm V) = _; rw [nt, nV]
    rcases put_or t V with e3 | e3
    · exact absurd (by rw [iadd_pt, pt_eq_iff, e2, e3, nV]) ne
    · rw [← e, e', e2, e3]; exact List.mem_append_right _ List.mem_cons_self
  · intro ht
    obtain ⟨A, B, rfl⟩ := List.append_of_mem ht
    refine ⟨pt r h A, _, pt r h B, rfl, ?_, ?_⟩
    · rw [iadd_pt, iadd_pt, List.append_assoc]; rfl
    · rw [iadd_pt, Ne, pt_eq_iff]
      have n' : nrm (t :: B) = t :: B := by
        obtain ⟨h1, h2⟩ := (nrm_iff _).mp n
        exact (nrm_iff _).mpr ⟨fun x hx => h1 x (List.mem_append_right _ hx), (List.pairwise_append.mp h2).2.1⟩
      have n'' : nrm B = B := by
        obtain ⟨h1, h2⟩ := (nrm_iff _).mp n'
        exact (nrm_iff _).mpr ⟨fun x hx => h1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp h2).2⟩
      change nrm (t :: B) ≠ _
      rw [n', n'']
      intro e
      have := congrArg List.length e
      simp at this

/-- **Every finite set of components is the set of components of a point.** -/
theorem code (S : Finset (Nm I)) (hS : ∀ t ∈ S, nf t = t) : ∃ x : (plus r h).Iter I, ∀ t, nf t = t → (Comp r h (pt r h [t]) x ↔ t ∈ S) := by
  classical
  let R (a b : Nm I) : Prop := pt r h [b] ≤ pt r h [a]
  have : Std.Total R := ⟨fun a b => le_total _ _⟩
  have : IsTrans (Nm I) R := ⟨fun a b c h1 h2 => le_trans h2 h1⟩
  let L := S.toList.insertionSort R
  have mL (t) : t ∈ L ↔ t ∈ S := by simp [L]
  have n : nrm L = L := by
    refine (nrm_iff L).mpr ⟨fun t ht => hS t ((mL t).mp ht), ?_⟩
    refine (List.pairwise_insertionSort R S.toList).imp_of_mem fun {a b} ha hb l => ?_
    refine Bool.eq_false_iff.mpr fun c => absurd l (not_le.mpr ?_)
    have na := hS a ((mL a).mp ha)
    have nb := hS b ((mL b).mp hb)
    rw [← cmp_iff r h]
    have ea : nrm [a] = [a] := (nrm_iff _).mpr ⟨by simpa using na, List.pairwise_singleton _ _⟩
    have eb : nrm [b] = [b] := (nrm_iff _).mpr ⟨by simpa using nb, List.pairwise_singleton _ _⟩
    rw [MainMeasSum.cmp, ea, eb]
    simp [ltG, step, c]
  exact ⟨pt r h L, fun t nt => (comp_iff r h nt n).trans (mL t)⟩

/-- **Finite sets of pairs of numbers are stored in single points**, along every order, also the empty one: for a finite set P of pairs (k,l) with l ≤ k, the product of
the marks number k and l is a component if and only if (k,l) is in P. -/
theorem code_pairs (P : Finset (ℕ × ℕ)) (hP : ∀ q ∈ P, q.2 ≤ q.1) : ∃ x : (plus r h).Iter I, ∀ k l, Comp r h (imul r h l (pow r h k)) x ↔ (k, l) ∈ P := by
  classical
  have nn {k l : ℕ} (e : l ≤ k) : nf ((none, [k, l]) : Nm I) = (none, [k, l]) := Prod.ext rfl (norm_of_dec (by simpa [MainMeasCalc.Dec] using e))
  obtain ⟨x, hx⟩ := code r h (P.image fun q => ((none, [q.1, q.2]) : Nm I)) fun t ht => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact nn (hP q hq)
  refine ⟨x, fun k l => ?_⟩
  have e0 : imul r h l (pow r h k) = pt r h [((none, [k, l]) : Nm I)] := imul_pt r h l none [k]
  by_cases e : l ≤ k
  · rw [e0, hx _ (nn e)]; simp
  · -- the first factor is absorbed
    have e1 : imul r h l (pow r h k) = pt r h [((none, [l]) : Nm I)] := by
      rw [show (pow r h k : (plus r h).Iter I) = imul r h k (pt r h [((none, []) : Nm I)]) from (mul_one' r h k).symm,
        mul_absorb r h (ind_pt r h _) (not_le.mp e), mul_one' r h l]; rfl
    rw [e1, hx _ (Prod.ext rfl (norm_of_dec (List.pairwise_singleton _ _)))]
    exact iff_of_false (by simp) fun m => e (hP _ m)

/-- The same for finite sets of pairs (seed, number). -/
theorem code_seeds (P : Finset (I × ℕ)) : ∃ x : (plus r h).Iter I, ∀ i k, Comp r h (imul r h k (pt r h [(some i, [])])) x ↔ (i, k) ∈ P := by
  classical
  have nn (i : I) (k : ℕ) : nf ((some i, [k]) : Nm I) = (some i, [k]) := Prod.ext rfl (norm_of_dec (List.pairwise_singleton _ _))
  obtain ⟨x, hx⟩ := code r h (P.image fun q => ((some q.1, [q.2]) : Nm I)) fun t ht => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact nn _ _
  refine ⟨x, fun i k => ?_⟩
  rw [imul_pt, List.nil_append, hx _ (nn i k)]
  simp

end

/-! ### Not all formulas -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I J : Type v} [LinearOrder I] [LinearOrder J]

/-- "There is a seed after 1 and no later one." -/
def lastF : fl.Sentence :=
  let z : fl.Term (Empty ⊕ Fin 1) := .var (.inr 0)
  let z1 : fl.Term (Empty ⊕ Fin 2) := .var (.inr 0)
  let y : fl.Term (Empty ⊕ Fin 2) := .var (.inr 1)
  (Language.Relations.boundedFormula₁ (L := fl) Rl.closed z ⊓ (Language.Relations.boundedFormula₁ (L := fl) Rl.ind z ⊓
    ((Language.Relations.boundedFormula₁ (L := fl) Rl.one z).not ⊓
      (Language.Relations.boundedFormula₁ (L := fl) Rl.closed y ⟹ (Language.Relations.boundedFormula₂ (L := fl) Rl.lt z1 y).not).all))).ex

theorem lastF_iff : Nw r h I ⊨ lastF ↔ ∃ i : I, ∀ j, j ≤ i := by
  have e : Nw r h I ⊨ lastF ↔ ∃ z : (plus r h).Iter I, Closed r h z ∧ Ind r h z ∧ z ≠ o1 r h ∧ ∀ y, Closed r h y → ¬ z < y := by
    unfold lastF Language.Sentence.Realize Language.Formula.Realize
    rw [Language.BoundedFormula.realize_ex]
    refine exists_congr fun z => ?_
    simp only [Language.BoundedFormula.realize_inf, Language.BoundedFormula.realize_not, Language.BoundedFormula.realize_all, Language.BoundedFormula.realize_imp,
      Language.BoundedFormula.realize_rel₁, Language.BoundedFormula.realize_rel₂, Language.Term.realize_var, Sum.elim_inr]
    rfl
  rw [e]
  constructor
  · rintro ⟨z, c, i, ne, H⟩
    rcases seed_of r h c i with e | ⟨x, rfl⟩
    · exact absurd e ne
    · exact ⟨x, fun j => not_lt.mp fun l => H _ (closed_base r h _) ((seed_lt r h).mpr l)⟩
  · rintro ⟨i, H⟩
    refine ⟨pt r h [(some i, [])], closed_base r h _, ind_pt r h _, (one_seed r h i).ne', fun y c => not_lt.mpr ?_⟩
    rcases closed_cases r h c with e | ⟨_ | x, e⟩
    · rw [e]; exact zero_le r h _
    · rw [e]; exact (one_seed r h i).le
    · rw [e]; exact not_lt.mp fun l => absurd ((seed_lt r h).mp l) (not_lt.mpr (H x))

/-- **Elementary for existential formulas is less than elementary**: I is an initial part of J without a last element, and J has a last element. -/
theorem init_not_full [Nonempty I] {σ : I → J} (hσ : StrictMono σ) (ini : ∀ a y, y < σ a → ∃ x, σ x = y) (nl : ∀ a : I, ∃ b, a < b) (top : ∃ j : J, ∀ i, i ≤ j) :
    ExEl r h r h σ ∧ ¬ (Nw r h J ⊨ lastF ↔ Nw r h I ⊨ lastF) := by
  obtain ⟨j, hj⟩ := top
  have ne : ¬ Function.Surjective σ := fun s => by
    obtain ⟨x, e⟩ := s j
    obtain ⟨b, l⟩ := nl x
    exact absurd (hσ l) (not_lt.mpr (e ▸ hj _))
  refine ⟨(she_initial r h hσ ini ne).mpr ⟨inferInstance, nl⟩, fun H => ?_⟩
  obtain ⟨i, hi⟩ := (lastF_iff r h).mp (H.mp ((lastF_iff r h).mpr ⟨j, hj⟩))
  obtain ⟨b, l⟩ := nl i
  exact absurd l (not_lt.mpr (hi b))

end

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.comp_iff
#print axioms LogicUnity.CrossRepo.MainBench.code_pairs
#print axioms LogicUnity.CrossRepo.MainBench.code_seeds
#print axioms LogicUnity.CrossRepo.MainBench.init_not_full
