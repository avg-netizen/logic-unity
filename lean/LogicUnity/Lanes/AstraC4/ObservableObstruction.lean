import LogicUnity.Lanes.AstraC4.ObservableQuotient
import LogicUnity.Lanes.AstraC4.ObservableCutData
import LogicUnity.Lanes.AstraC4.ObservableBalance

/-! Exact-leading strictness requires at least four observable dimensions. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

variable {d : ℕ}

private theorem digitWord_snoc {w : List Sym} {s : Sym} (hw : DigitWord w) (hs : IsDigit s) :
    DigitWord (w ++ [s]) := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hw a h
  · simpa only [List.mem_singleton.mp h] using hs

theorem observableRow_eq_eval (I : MatrixInterp (d+1)) {w : List Sym} (hw : DigitWord w)
    (v : LeadingState d) : observableRow I w v =
      ∑ j : Fin (d+1), I.eval (.lmark :: w) 0 j.castSucc * v j := by
  have hrow : leading I .lmark 0 ᵥ* (w.map (leading I)).prod =
      fun j => I.eval (.lmark :: w) 0 j.castSucc := by
    have he := leading_eval I (.lmark :: w)
    funext j
    simpa only [List.map_cons,List.prod_cons,Matrix.submatrix_apply,Fin.castSucc_zero,
      Matrix.mul_apply,Matrix.vecMul,dotProduct] using congrFun (congrFun he 0) j |>.symm
  unfold observableRow
  rw [LinearMap.comp_apply,Matrix.mulVecLin_apply,observableProduct_eq I hw]
  change leading I .lmark 0 ⬝ᵥ ((w.map (leading I)).prod *ᵥ v) = _
  rw [dotProduct_mulVec,hrow]
  rfl

theorem observableRow_positive_of_nonneg (I : MatrixInterp (d+1)) (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    {seed : LeadingState d} (hn : ∀ j, 0 ≤ seed j) (hp : 0 < seed 0)
    {w : List Sym} (hw : DigitWord w) : 0 < observableRow I w seed := by
  rw [observableRow_eq_eval I hw]
  have h0 : 0 < I.eval (.lmark :: w) 0 (Fin.castSucc (0 : Fin (d+1))) * seed 0 :=
    mul_pos (zero_lt_one.trans_le (I.eval_first h00 _)) hp
  exact h0.trans_le (Finset.single_le_sum (fun j _ => mul_nonneg (I.eval_nonneg _ _ _) (hn j))
    (Finset.mem_univ 0))

private theorem observable_marked_gap (I : MatrixInterp (d+1)) {p : List Sym} (hp : DigitWord p)
    (u v : List Sym) : observableRow I p (markedColumn I u - markedColumn I v) =
      I.eval (([.lmark] ++ p) ++ (u ++ [.rmark])) 0 (Fin.last (d+1)) -
        I.eval (([.lmark] ++ p) ++ (v ++ [.rmark])) 0 (Fin.last (d+1)) := by
  unfold observableRow
  rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, observableProduct_eq I hp]
  unfold markedColumn
  rw [← marked_gap_eq (d := d) I p (u ++ [Sym.rmark]) (v ++ [Sym.rmark])]

/-- The existing cuts have rank three even after restricting and quotienting. -/
theorem observable_digit_rank (I : MatrixInterp (d+1)) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    {seed : LeadingState d} (hseed : ∀ w, DigitWord w → 0 < observableRow I w seed)
    {s : Sym} (hd : IsDigit s) :
    3 ≤ Module.finrank ℝ (LinearMap.range (observableAction I seed s)) := by
  obtain ⟨cut⟩ := observable_cut_data I hw h00 hs s hd
  choose p hp hprefix using cut.prefix_shape
  choose x hx hxs using cut.x_shape
  choose y hy hys using cut.y_shape
  let e := observableClass I seed ⟨seed, seed_mem_observableReach I seed⟩
  let z (j : Fin 3) := observableClass I seed
    ⟨markedColumn I (x j) - markedColumn I (y j), suffix_diff_mem_observableReach I seed (hx j) (hy j)⟩
  apply rank_from_factored_three_cuts (observableAction I seed s)
    (fun i => observableFunctional I seed (p i)) e z
  · intro i
    change 0 < observableFunctional I seed (p i) (observableAction I seed s (observableClass I seed _))
    rw [observableAction_class,observableFunctional_class,← observableRow_snoc]
    exact hseed _ (digitWord_snoc (hp i) hd)
  · intro i j
    have hgap : observableFunctional I seed (p i) (observableAction I seed s (z j)) =
        I.eval ((cut.p i ++ [s]) ++ cut.x j) 0 (Fin.last (d+1)) -
          I.eval ((cut.p i ++ [s]) ++ cut.y j) 0 (Fin.last (d+1)) := by
      unfold z
      rw [observableAction_class,observableFunctional_class,← observableRow_snoc]
      rw [hprefix i, hxs j, hys j, List.append_assoc [Sym.lmark] (p i) [s]]
      exact observable_marked_gap I (digitWord_snoc (hp i) hd) (x j) (y j)
    simpa only [← hgap] using cut.sep i j

private theorem observableRadixCoords (I : MatrixInterp (d+1)) (seed : LeadingState d)
    (C : Module.End ℝ (ObservableSpace I seed) ≃ₐ[ℝ] Mat3)
    (rel : RadixRelations (leading I .f) (leading I .t) (leading I .d0) (leading I .d1) (leading I .d2)) :
    let G := fun s => C (observableAction I seed s)
    RadixRelations (G .f) (G .t) (G .d0) (G .d1) (G .d2) := by
  have transport {a b c e : Sym} (ha : IsDigit a) (hb : IsDigit b) (hc : IsDigit c) (he : IsDigit e)
      (eq : leading I a * leading I b = leading I c * leading I e) :
      C (observableAction I seed a) * C (observableAction I seed b) =
        C (observableAction I seed c) * C (observableAction I seed e) := by
    rw [← map_mul,← map_mul]
    apply congrArg C (observableAction_product_eq I seed _)
    simpa only [observableDigit_eq I ha,observableDigit_eq I hb,observableDigit_eq I hc,
      observableDigit_eq I he] using eq
  exact ⟨transport trivial trivial trivial trivial rel.f0,
    transport trivial trivial trivial trivial rel.f1, transport trivial trivial trivial trivial rel.f2,
    transport trivial trivial trivial trivial rel.t0, transport trivial trivial trivial trivial rel.t1,
    transport trivial trivial trivial trivial rel.t2⟩

/-- A positive seed suffices to normalize the cuts. This form permits either
the distinguished coordinate or a positive marked suffix difference as seed. -/
theorem observable_dimension_of_positive_seed (I : MatrixInterp (d+1)) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (rel : RadixRelations (leading I .f) (leading I .t) (leading I .d0) (leading I .d1) (leading I .d2))
    {seed : LeadingState d} (hseed : ∀ w, DigitWord w → 0 < observableRow I w seed) :
    4 ≤ Module.finrank ℝ (ObservableSpace I seed) := by
  have ranks (s : Sym) (hd : IsDigit s) := observable_digit_rank I hw h00 hs hseed hd
  have lower : 3 ≤ Module.finrank ℝ (ObservableSpace I seed) :=
    (ranks .f trivial).trans (Submodule.finrank_le _)
  by_contra! upper
  have dim : Module.finrank ℝ (ObservableSpace I seed) = 3 := by omega
  let b := Module.finBasisOfFinrankEq ℝ (ObservableSpace I seed) dim
  let C := LinearMap.toMatrixAlgEquiv b
  let G (s : Sym) : Mat3 := C (observableAction I seed s)
  have gdet (s : Sym) (hd : IsDigit s) : (G s).det ≠ 0 := by
    let a := observableAction I seed s
    have surj : Function.Surjective a := LinearMap.range_eq_top.mp
      (Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (dim ▸ ranks s hd)))
    have au : IsUnit a := (Module.End.isUnit_iff _).mpr
      ⟨LinearMap.injective_iff_surjective.mpr surj,surj⟩
    exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (au.map C.toMonoidHom))
  let delta : observableReach I seed := ⟨markedColumn I [.t,.t] - markedColumn I [],
    suffix_diff_mem_observableReach I seed (by simp [DigitWord,IsDigit]) (by simp [DigitWord])⟩
  let ell : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (observableFunctional I seed []).comp b.equivFun.symm.toLinearMap
  let z := observableClass I seed delta
  have coords (w : List Sym) : ((w.map G).prod) *ᵥ b.equivFun z =
      b.equivFun (observableWordAction I seed w z) := by
    have h : C (observableWordAction I seed w) = (w.map G).prod := by
      simp only [observableWordAction,map_list_prod,List.map_map]
      rfl
    rw [← h]
    change ((LinearMap.toMatrix b b) (observableWordAction I seed w)) *ᵥ b.equivFun z = _
    simpa only [Module.Basis.equivFun_apply] using
      LinearMap.toMatrix_mulVec_repr b b (observableWordAction I seed w) z
  apply (no_strict_of_observable_prefixes I hw h00 G (observableRadixCoords I seed C rel)
    (gdet .f trivial) (gdet .d1 trivial) ell (b.equivFun z) ?_) r hs
  intro w hmember
  have hp : DigitWord w := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmember
    rcases hmember with rfl | rfl | rfl | rfl <;> simp [DigitWord,prefix40,prefix41,prefix44,prefix62,IsDigit]
  change I.eval (([.lmark] ++ w) ++ [.t,.t,.rmark]) 0 (Fin.last (d+1)) -
    I.eval (([.lmark] ++ w) ++ [.rmark]) 0 (Fin.last (d+1)) = _
  rw [marked_gap_eq,coords]
  change _ = observableFunctional I seed [] (b.equivFun.symm (b.equivFun (observableWordAction I seed w z)))
  rw [LinearEquiv.symm_apply_apply]
  unfold z
  rw [observableWordAction_class,observableFunctional_class]
  simp [observableRow,observableProduct_eq I hp,delta,markedColumn]

def firstCoordinateSeed (d : ℕ) : LeadingState d := Pi.single 0 1

/-- The C-R23 observable quotient bound, in every positive ambient dimension. -/
theorem strict_exact_observable_dimension (I : MatrixInterp (d+1)) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (rel : RadixRelations (leading I .f) (leading I .t) (leading I .d0) (leading I .d1) (leading I .d2)) :
    4 ≤ Module.finrank ℝ (ObservableSpace I (firstCoordinateSeed d)) := by
  apply observable_dimension_of_positive_seed I hw h00 hs rel
  intro w hp
  exact observableRow_positive_of_nonneg I h00 (fun j => by
    by_cases hj : j = 0 <;> simp [firstCoordinateSeed,hj])
    (by simp [firstCoordinateSeed]) hp

/-- Exact-leading strictness in dimension four forces full augmented reach and observability. -/
theorem strict_exact_full_observability (I : MatrixInterp 4) (hw : I.WeaklyOrients)
    (h00 : ∀ a, 1 ≤ I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (rel : RadixRelations (leading I .f) (leading I .t) (leading I .d0) (leading I .d1) (leading I .d2)) :
    observableReach I (firstCoordinateSeed 3) = ⊤ ∧ observableInvisible I (firstCoordinateSeed 3) = ⊥ := by
  have q := strict_exact_observable_dimension I hw h00 hs rel
  have dim := (observableInvisible I (firstCoordinateSeed 3)).finrank_quotient_add_finrank
  change Module.finrank ℝ (ObservableSpace I (firstCoordinateSeed 3)) +
    Module.finrank ℝ (observableInvisible I (firstCoordinateSeed 3)) =
      Module.finrank ℝ (observableReach I (firstCoordinateSeed 3)) at dim
  have upper := Submodule.finrank_le (observableReach I (firstCoordinateSeed 3))
  rw [Module.finrank_fin_fun] at upper
  refine ⟨Submodule.eq_top_of_finrank_eq ?_, Submodule.finrank_eq_zero.mp (by omega)⟩
  rw [Module.finrank_fin_fun]
  omega

end
end LogicUnity.Lanes.AstraC4
