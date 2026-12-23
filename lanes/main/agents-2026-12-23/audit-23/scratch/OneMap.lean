import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumFin

/-! audit-23: `each_needed`: no single map `imul k` can be left out of `recover_plus`. This is more than `finite_not_enough`, which keeps the
maps `imul j` for j < N only. The exponent ω^k is doubled: ω^δ goes to ω^δ', δ' = δ with the coefficient of ω^k doubled. -/
namespace LogicUnity.CrossRepo.MainMeasSum
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm norm_dec norm_cons ltL ltL_cons ltL_nil_right ltL_nil_cons Nm nf nlt ren)
set_option autoImplicit false
universe u v
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- k is written twice. -/
def dup (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | j :: l => if j = k then k :: k :: dup k l else j :: dup k l

theorem dup_append (k : ℕ) : ∀ l l' : List ℕ, dup k (l ++ l') = dup k l ++ dup k l'
  | [], _ => rfl
  | j :: l, l' => by rw [List.cons_append, dup, dup, dup_append k l l']; split <;> rfl

theorem norm_dup (k : ℕ) : ∀ l : List ℕ, norm (dup k l) = dup k (norm l)
  | [] => rfl
  | j :: l => by
    have hd (L : List ℕ) : (dup k L).head? = L.head? := by
      cases L with
      | nil => rfl
      | cons b L => rw [dup]; split <;> simp_all
    have pt (a : ℕ) (L : List ℕ) : MainMeasCalc.put a L = if a < L.head?.getD 0 then L else a :: L := rfl
    rw [norm_cons, dup]
    split
    · next e =>
      subst e
      rw [norm_cons, norm_cons, norm_dup j l, pt, pt, pt, hd]
      by_cases c : j < (norm l).head?.getD 0
      · simp [c, hd]
      · simp [c, dup]
    · next e =>
      rw [norm_cons, norm_dup k l, pt, pt, hd]
      by_cases c : j < (norm l).head?.getD 0
      · simp [c]
      · simp [c, dup, e]

theorem ltL_dup (k : ℕ) : ∀ l l' : List ℕ, ltL (dup k l) (dup k l') = ltL l l'
  | l, [] => by rw [dup, ltL_nil_right, ltL_nil_right]
  | [], b :: l' => by rw [dup, dup, ltL_nil_cons]; split <;> rw [ltL_nil_cons]
  | a :: l, b :: l' => by
    rw [Bool.eq_iff_iff, dup, dup]
    split <;> split <;> simp only [ltL_cons, ltL_dup k l l'] <;> (try subst_vars) <;> (try simp_all) <;> (try omega)

/-- The map of the terms. -/
def dbl (k : ℕ) (t : Nm I) : Nm I := (t.1, dup k t.2)

theorem dbl_nlt (k : ℕ) (a b : Nm I) : nlt (dbl k a) (dbl k b) = nlt a b := by
  obtain ⟨_ | i, l⟩ := a <;> obtain ⟨_ | j, l'⟩ := b <;> simp [dbl, nlt, norm_dup, ltL_dup]

/-- **No single map `imul k` can be left out**, even with the order and all seeds fixed. -/
theorem each_needed (I : Type v) [LinearOrder I] (k : ℕ) : ∃ g : (plus r h).Iter I → (plus r h).Iter I,
    StrictMono g ∧ (∀ p q, g (iadd r h p q) = iadd r h (g p) (g q)) ∧
    (∀ j, j ≠ k → ∀ p, g (imul r h j p) = imul r h j (g p)) ∧ g (pt r h [(none, [])]) = pt r h [(none, [])] ∧
    (∀ i, g ((plus r h).seed i) = (plus r h).seed i) ∧ (∀ p, Closed r h p → Closed r h (g p)) ∧
    ∀ (σ : I → I) (hσ : StrictMono σ), g ≠ (plus r h).ext hσ := by
  have T := tmap_pt r h (dbl_nlt (I := I) k)
  refine ⟨tmap r h (dbl k), tmap_strict r h (dbl_nlt k), tmap_add r h (dbl_nlt k), fun j hj => ?_, T _,
    fun i => ?_, fun p c => ?_, ?_⟩
  · refine tmap_mul_at r h (dbl_nlt k) j fun o l => ?_
    simp [dbl, dup_append, dup, hj]
  · rw [← pt_seed, T]; rfl
  · rcases closed_cases r h c with rfl | ⟨o, rfl⟩
    · rw [T]; exact c
    · rw [T]; exact c
  · intro σ hσ e
    have e := congrFun e (pt r h [(none, [k])])
    rw [T, ext_name] at e
    have e := (pt_eq_iff r h _ _).mp e
    have e : [((none, norm (dup k [k])) : Nm I)] = [(none, norm [k])] := e
    rw [norm_dup] at e
    simp [MainMeasCalc.norm, MainMeasCalc.put, dup] at e
end LogicUnity.CrossRepo.MainMeasSum
#print axioms LogicUnity.CrossRepo.MainMeasSum.each_needed
