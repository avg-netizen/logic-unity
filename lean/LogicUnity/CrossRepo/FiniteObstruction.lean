import Proofs.N61.IV6LimitClosure

/-! A finite additive diagram forcing a prescribed minimum IV-6 level. -/
namespace LogicUnity.CrossRepo
open Ordinal OriginalProblems.Patterns Proofs.N61
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {R : Rows}

-- Keep every step of the descending level certificate below the same ceiling.
private theorem certificate_below_level (hR : presents (· ≤ 1) true R)
    (k : ℕ) {a B : O} (ha : a ∈ level R k) (hB : B ∈ level R k) (ab : a < B) :
    ∃ u : ℕ → O, u 0 = a ∧ EpsilonCertificate R k B u := by
  induction k generalizing a with
  | zero =>
    have principal : IsPrincipal (· + ·) B :=
      (level_epsilon 0 hB) ▸ isPrincipal_add_omega0_opow _
    exact zero_certificate hR (level_epsilon 0 ha) (principal ab ab)
  | succ k ih =>
    obtain ⟨_, d, least, reach⟩ := ha
    obtain ⟨x, xb, ax, hx⟩ := level_succ_cofinal hR hB a ab
    have db : d < B := (least.2 ⟨hx, ax⟩).trans_lt xb
    obtain ⟨u, hu, cert⟩ := ih least.1.1 hB.1 db
    exact ⟨prependPoint a u, rfl, certificate_prepend ab
      (hu.symm ▸ least.1.2) (hu.symm ▸ reach) cert⟩

/-- For any floor p, the first point of level k above p is the least
possible first coordinate of a signed diagram of length k+2. The whole
witness lies below the first point of level k+1 above p. -/
theorem finite_level_obstruction (hR : presents (· ≤ 1) true R) (p : O) (k : ℕ) :
    ∃ w : Fin (k+2) → O, w 0 = nextEpsLevel hR p k ∧
      (∀ j, w j < nextEpsLevel hR p (k+1)) ∧
      ∀ (q : O) (f : Fin (k+2) → O), AgreeMatrices R 1 true (k+2+1)
        (push (k+2) w (fun _ => p)) (push (k+2) f (fun _ => q)) →
        nextEpsLevel hR q k ≤ f 0 := by
  have least := nextEpsLevel_isLeast hR p k
  have upper := (nextEpsLevel_isLeast hR p (k+1)).1.1
  obtain ⟨u, hu, cert⟩ := certificate_below_level hR k least.1.1 upper.1
    (nextEpsLevel_strictMono hR p (Nat.lt_succ_self k))
  let w : Fin (k+2) → O := fun i => u i
  refine ⟨w, hu, fun j => cert.1 j j.isLt, ?_⟩
  intro q f agree
  have scope : (epsilonMatrix k).inScope (k+2+1) := by
    simpa only [Matrix.inScope, List.sum_cons, List.sum_nil, add_zero] using epsilonMatrix_scope k
  have transfer := agree (epsilonMatrix k) scope
  rw [epsilonMatrix_eval (A := (· ≤ 1)) le_rfl, epsilonMatrix_eval (A := (· ≤ 1)) le_rfl] at transfer
  obtain ⟨pf, dbl, hit, edges⟩ := transfer.mp
    ⟨(show p < nextEpsLevel hR p k from least.1.2).trans_eq hu.symm, cert.2.2.1, cert.2.2.2, cert.2.1⟩
  let v := push (k+2) f (fun _ => q)
  have val (i : ℕ) (hi : i < k+2) : v i = f ⟨i, hi⟩ := dif_pos hi
  have copy : EpsilonCertificate R k (Order.succ (Finset.univ.sup f)) v := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [val i hi]
      exact (Finset.le_sup (f := f) (Finset.mem_univ _)).trans_lt (Order.lt_succ _)
    · intro i hi
      rw [val i (by omega), val (i+1) (by omega)]
      exact edges i hi
    · rw [val k (by omega), val (k+1) (by omega)]
      exact dbl
    · rw [val k (by omega), val (k+1) (by omega)]
      exact hit
  have start : v 0 = f 0 := val 0 (by omega)
  have pos : 0 < v 0 := zero_le.trans_lt (pf.trans_eq start.symm)
  exact (nextEpsLevel_isLeast hR q k).2 ⟨start ▸ certificate_in_level hR k pos copy, pf⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.finite_level_obstruction
