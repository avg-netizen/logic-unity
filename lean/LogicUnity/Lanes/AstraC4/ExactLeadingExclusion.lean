import LogicUnity.Lanes.AstraC4.TernaryFlags
import LogicUnity.Lanes.AstraC4.TernaryPaddedObstruction

/-! The common ternary images supply the two marked moment obstructions. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix
noncomputable section

local notation "im" M:arg => LinearMap.range (Matrix.mulVecLin M)
local notation "ker" M:arg => LinearMap.ker (Matrix.mulVecLin M)
local notation:75 M:76 " ▷ " S:76 => Submodule.map (Matrix.mulVecLin M) S

private theorem inv_of_map_eq {M : Block} {S : Submodule ℝ V4} (eq : M ▷ S = S) :
    invOn M S := by
  apply inv_of_onto (fun _ hv => eq.le (Submodule.mem_map_of_mem hv))
  intro v hv
  exact Submodule.mem_map.mp (eq.ge hv)

private theorem regular_pad_formula (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (rel : ExactLeading I) (S : Submodule ℝ V4) (k h D : ℕ)
    (dim : Module.finrank ℝ S ≤ D+1)
    (fS : (leading I .f) ▷ S = S) (tS : (leading I .t) ▷ S = S)
    (aS : (leading I .d0) ▷ S ≤ S) (bS : (leading I .d1) ▷ S ≤ S)
    (cS : (leading I .d2) ▷ S ≤ S) (disj : Disjoint S (ker (leading I .d0)))
    (inside : ∀ c : List (Fin 3), c.length = h → im (linearWord I (.f :: c.map tritSym)) ≤ S) :
    D ≤ 1 → PadModelWhere I (k+1) h D PadPoint.endsInFalse := by
  intro hD
  have hf := inv_of_map_eq fS
  have ht := inv_of_map_eq tS
  have ha : injectsOn (leading I .d0) S := fun v hv hz =>
    Submodule.disjoint_def.mp disj v hv hz
  have trace_eq : (componentDigit I .f).trace = (leading I .f).trace := by
    simp [componentDigit, componentPart, Matrix.trace, Matrix.diag, returns_refl]
  have wit := regular_witness rel S hf.1 ht.1
    (fun _ hv => aS (Submodule.mem_map_of_mem hv))
    (fun _ hv => bS (Submodule.mem_map_of_mem hv))
    (fun _ hv => cS (Submodule.mem_map_of_mem hv)) hf.2 ht.2 ha
    (trace_eq ▸ (compressed_f_trace_pos I h00).ne')
  obtain ⟨coeff, eval⟩ := padded_prefix_polynomial I k D S hf.1 ht.1 wit dim
  apply pad_model_of_fixed_false_polynomial I hD
  refine ⟨coeff, fun p c s hp hc => eval p _ _ hp ?_⟩
  exact inside c hc (LinearMap.mem_range_self _ _)

private theorem linearWord_one_trit_pad (I : MatrixInterp 4) (c : Fin 3) :
    linearWord I [.f, tritSym c] = leading I .f * leading I (tritSym c) := by
  change (I.eval [.f, tritSym c]).submatrix Fin.castSucc Fin.castSucc = _
  rw [leading_eval]
  simp

private theorem linearWord_two_trit_pad (I : MatrixInterp 4) (c d : Fin 3) :
    linearWord I [.f, tritSym c, tritSym d] = leading I .f *
      (leading I (tritSym c) * leading I (tritSym d)) := by
  change (I.eval [.f, tritSym c, tritSym d]).submatrix Fin.castSucc Fin.castSucc = _
  rw [leading_eval]
  simp

/-- Exact leading radix equations exclude strict orientation by a real
four-dimensional matrix interpretation with the usual first-entry bounds. -/
theorem strict_exact_leading_dim4_impossible (I : MatrixInterp 4)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (hw : I.WeaklyOrients) (rel : ExactLeading I) :
    ∀ r, ¬ I.StrictlyOrients r := by
  intro r hs
  let G := leading I
  let A := G .d0
  let U := im (G .f)
  obtain ⟨L,W,dl,dw,_,wU,kA,_,_,aU,_,_,_,_,fW,tW,hn, _⟩ :=
    strict_exact_common_ternary_geometry I h00 hw hs rel
  let Z := A ▷ W
  have flags : TernaryFlags G U (ker (G .f)) W Z := by
    have flags := strict_exact_ternary_flags I h00 hw hs rel
    change TernaryFlags G U (ker (G .f)) (A ▷ U) (A ▷ (A ▷ U)) at flags
    rwa [aU] at flags
  have zW : Z ≤ W := (Submodule.map_mono wU).trans aU.le
  by_cases hLW : L ≤ W
  · let a := A.mulVecLin.domRestrict W
    have ar : a.range = Z := LinearMap.range_domRestrict ..
    have ak : a.ker.map W.subtype = L := by
      rw [show a.ker = (ker A).comap W.subtype from LinearMap.ker_domRestrict ..,
        Submodule.map_comap_subtype, kA, inf_eq_right.mpr hLW]
    have kd : Module.finrank ℝ a.ker = 1 := calc
      _ = Module.finrank ℝ (a.ker.map W.subtype) := (W.equivSubtypeMap a.ker).finrank_eq
      _ = 1 := by rw [ak, dl]
    have dz : Module.finrank ℝ Z = 1 := by
      have rank_nullity := a.finrank_range_add_finrank_ker
      rw [ar, kd, dw] at rank_nullity
      omega
    have disj : Disjoint Z (ker A) := by
      rw [kA, disjoint_iff]
      by_contra h
      have rank_pos := Submodule.one_le_finrank_iff.mpr h
      have same : Z ⊓ L = Z := Submodule.eq_of_le_of_finrank_le inf_le_left (dz ▸ rank_pos)
      apply hn
      change Z ≤ L
      exact same ▸ inf_le_right
    have mapsZ (c : Fin 3) : (G (tritSym c)) ▷ Z ≤ Z :=
      (Submodule.map_mono zW).trans (flags.tritImageW c).le
    apply no_strict_of_binary_two_trit_moments I hw h00 _ r hs
    refine regular_pad_formula I h00 rel Z 1 2 0 dz.le
      (flags.binaryImageZ false) (flags.binaryImageZ true) (mapsZ 0) (mapsZ 1) (mapsZ 2) disj ?_ (by decide)
    intro c hc
    obtain ⟨a,b,rfl⟩ : ∃ a b, c = [a,b] := by simpa using List.length_eq_two.mp hc
    rw [List.map_cons, List.map_cons, List.map_nil, linearWord_two_trit_pad]
    exact flags.binaryTritTrit false a b
  · have disj : Disjoint W (ker A) := by
      rw [kA, disjoint_iff]
      by_contra h
      have rank_pos := Submodule.one_le_finrank_iff.mpr h
      have same : W ⊓ L = L := Submodule.eq_of_le_of_finrank_le inf_le_right (dl ▸ rank_pos)
      exact hLW (same ▸ inf_le_left)
    apply no_strict_of_binary_trit_moments I hw h00 _ r hs
    refine regular_pad_formula I h00 rel W 3 1 1 dw.le fW tW
      zW ((flags.tritImageW 1).le.trans zW) ((flags.tritImageW 2).le.trans zW) disj ?_ (by decide)
    intro c hc
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp hc
    rw [List.map_cons, List.map_nil, linearWord_one_trit_pad]
    exact flags.binaryTrit false a

/-- Strongly connected original leading digit support implies exact leading
radix equations, so it also excludes strictness in dimension four. -/
theorem strict_connected_leading_dim4_impossible (I : MatrixInterp 4)
    (h00 : ∀ s, 1 ≤ I.mat s 0 0) (hw : I.WeaklyOrients)
    (connected : ∀ i j : Fin 4, returnsTo I i j) : ∀ r, ¬ I.StrictlyOrients r := by
  apply strict_exact_leading_dim4_impossible I h00 hw
  have eq (s : Sym) : componentDigit I s = leading I s := by
    ext i j
    simp [componentDigit, componentPart, connected]
  simpa only [ExactLeading, eq] using radix_components I hw

/-- The remaining dimension-four problem is the part of the previous rank
residual where the original leading equations are inexact. -/
theorem dim4_no_strict_iff_nonexact_residual : NoStrict 4 ↔
    ∀ I : MatrixInterp 4, (∀ s, 1 ≤ I.mat s 0 0) → I.WeaklyOrients →
      remainingFamily I → ¬ ExactLeading I → ∀ r, ¬ I.StrictlyOrients r := by
  constructor
  · intro h I h00 hw _ _
    exact h I h00 hw
  · intro h I h00 hw r hs
    have hn : ¬ ExactLeading I := fun rel => strict_exact_leading_dim4_impossible I h00 hw rel r hs
    exact h I h00 hw (strict_dim4_residual I h00 hw hs) hn r hs

end
end LogicUnity.Lanes.AstraC4
