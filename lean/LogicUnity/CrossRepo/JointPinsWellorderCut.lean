import LogicUnity.CrossRepo.RealizeSteelInitial

/-!
# The part of a higher block still needed after a lower one

If the Laver–Steel test holds at level l, any infinite right chain at a
higher level k must lose all activity at l infinitely often. The only
order left to check at k is the order on positions active there and
trivial at l. The critical levels need not be well ordered.
-/

namespace LogicUnity.CrossRepo.RealizeDirect.Series

variable (C : Series) {k l : C.Levels}

def ResidualWF (l k : C.Levels) :=
  WellFounded (fun x y : {x : C.Space // ¬ C.Live l x ∧ C.Live k x} =>
    C.place k x.val < C.place k y.val)

theorem residual_of_steel (l : C.Levels) (h : WellFounded (C.Steel k)) :
    C.ResidualWF l k := by
  exact Subrelation.wf (fun {_ _} a => (C.inside k _ _).mp a)
    (InvImage.wf Subtype.val ((C.right_iff_steel k).mpr h).transGen)

theorem right_restrict {x y : C.Space} (b : l ≤ k) (h : C.Right k y x)
    (v : C.Live l x) : C.Right l y x := by
  obtain ⟨_,z,t⟩ := h
  exact ⟨v,z,earlier_cut b t⟩

theorem inactive_often (b : l ≤ k) (h : WellFounded (C.Steel l))
    (w : ℕ → C.Space) (step : ∀ n, C.Right k (w (n+1)) (w n)) (N : ℕ) :
    ∃ n > N, ¬ C.Live l (w n) := by
  by_contra! never
  let f (i : ℕ) := w (N+1+i)
  have falls (i : ℕ) : C.Right l (f (i+1)) (f i) :=
    C.right_restrict b (step _) (never _ (by omega))
  exact (not_acc_iff_exists_descending_chain.mpr ⟨f,rfl,falls⟩)
    (((C.right_iff_steel l).mpr h).apply (f 0))

theorem steel_of_residual (b : l ≤ k) (h : WellFounded (C.Steel l))
    (r : C.ResidualWF l k) : WellFounded (C.Steel k) := by
  apply (C.right_iff_steel k).mp
  refine ⟨fun x => ?_⟩
  by_contra no
  obtain ⟨w,_,s⟩ := not_acc_iff_exists_descending_chain.mp no
  obtain ⟨φ,m,a⟩ := Nat.exists_strictMono_subsequence (C.inactive_often b h w s)
  have d : StrictAnti (fun n => C.place k (w n)) :=
    strictAnti_nat_of_succ_lt (fun i => C.right_less (s i))
  let f (i : ℕ) : {x : C.Space // ¬ C.Live l x ∧ C.Live k x} :=
    ⟨w (φ i),a i,(s _).1⟩
  exact (not_acc_iff_exists_descending_chain.mpr
    ⟨f,rfl,fun i => d (m (Nat.lt_succ_self i))⟩) (r.apply (f 0))

theorem steel_cut_iff (b : l ≤ k) :
    WellFounded (C.Steel k) ↔ WellFounded (C.Steel l) ∧ C.ResidualWF l k :=
  ⟨fun h => ⟨C.downward b h,C.residual_of_steel l h⟩,fun h => C.steel_of_residual b h.1 h.2⟩

theorem all_steel_iff (h : WellFounded (C.Steel l)) :
    (∀ k, WellFounded (C.Steel k)) ↔ ∀ k, l < k → C.ResidualWF l k := by
  refine ⟨fun t k _ => C.residual_of_steel l (t k),fun r k => ?_⟩
  rcases lt_or_ge l k with b|b
  · exact C.steel_of_residual b.le h (r k b)
  · exact C.downward b h

theorem Diagonal.slots_iff_residual {C : Series} (D : C.Diagonal) :
    WellFoundedLT C.Slots ↔ ∀ k, D.firstInfinite < k → C.ResidualWF D.firstInfinite k :=
  C.steel_iff.symm.trans (C.all_steel_iff D.first_wf)

end LogicUnity.CrossRepo.RealizeDirect.Series

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.inactive_often
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.steel_cut_iff
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.all_steel_iff
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.Diagonal.slots_iff_residual
