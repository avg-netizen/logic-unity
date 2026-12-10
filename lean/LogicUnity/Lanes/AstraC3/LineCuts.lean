import Mathlib.LinearAlgebra.Basis.VectorSpace
import LogicUnity.Lanes.AstraC3.PaddedModel
import LogicUnity.Lanes.AstraC3.RankRanges

namespace LogicUnity.Lanes.AstraC3
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 Matrix
noncomputable section

private theorem line_coordinates (W : Submodule ℝ V4) (dim : Module.finrank ℝ W ≤ 2)
    (R : Fin 5 → V4) (mem : ∀ i, R i ∈ W) (one : ∀ i, R i 0 = 1) :
    ∃ t : Fin 5 → ℝ, ∀ z : V4, ∃ a b : ℝ, ∀ i, R i ⬝ᵥ z = t i * a + b := by
  let f : W →ₗ[ℝ] ℝ := (LinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) 0).comp W.subtype
  let w : Fin 5 → W := fun i => ⟨R i,mem i⟩
  have fw (i : Fin 5) : f (w i) = 1 := one i
  haveI : Nontrivial f.range := by
    refine ⟨⟨⟨f (w 0),w 0,rfl⟩,0,?_⟩⟩
    intro e
    have h : f (w 0) = 0 := congrArg Subtype.val e
    linarith [fw 0]
  have hp := Module.finrank_pos (R:=ℝ) (M:=f.range)
  have sum := f.finrank_range_add_finrank_ker
  letI : Module.Free ℝ (↥f.ker) := Module.Free.of_divisionRing ℝ (↥f.ker)
  obtain ⟨u,hu⟩ := (finrank_le_one_iff (K:=ℝ) (V:=f.ker)).mp (by omega)
  have d (i) : w i - w 0 ∈ LinearMap.ker f := by
    change f (w i - w 0) = 0
    rw [map_sub,fw,fw,sub_self]
  choose t ht using fun i : Fin 5 => hu ⟨w i-w 0,d i⟩
  refine ⟨t,fun z => ⟨((u:W):V4) ⬝ᵥ z,R 0 ⬝ᵥ z,?_⟩⟩
  intro i
  have e : t i • ((u:W):V4) = R i - R 0 := congrArg (fun x : f.ker => ((x:W):V4)) (ht i)
  have ev := congrArg (fun x : V4 => x ⬝ᵥ z) e
  simp only [smul_dotProduct,smul_eq_mul,sub_dotProduct] at ev
  linarith

def normalGap (I : MatrixInterp 4) (p u v : List Sym) :=
  (I.eval (p++u) 0 4-I.eval (p++v) 0 4) / I.eval p 0 0

private def outside (a b c : ℝ) := (a<c ∧ b<c) ∨ (c<a ∧ c<b)

private theorem sameSide {x y z a b : ℝ} (p : z*a+b < x*a+b) (q : z*a+b < y*a+b) : outside x y z := by
  have p' : z*a < x*a := by linarith
  have q' : z*a < y*a := by linarith
  by_cases h : 0 ≤ a
  · exact Or.inr ⟨lt_of_mul_lt_mul_right p' h,lt_of_mul_lt_mul_right q' h⟩
  · have ha := (not_le.mp h).le
    exact Or.inl ⟨by by_contra! n;exact p'.not_ge (mul_le_mul_of_nonpos_right n ha),
      by by_contra! n;exact q'.not_ge (mul_le_mul_of_nonpos_right n ha)⟩

/-- Five strict non-betweenness comparisons rule out rank two for a common right factor. -/
theorem rank_from_line_cuts (I : MatrixInterp 4) (h00 : ∀ s, 1 ≤ I.mat s 0 0)
    (pref : Fin 5 → List Sym) (factor : List Sym)
    (cut : ∀ i j l : Fin 5,
      (i,j,l) ∈ ([(1,3,0),(2,3,0),(2,4,0),(0,4,1),(0,1,4)] : List (Fin 5 × Fin 5 × Fin 5)) →
      ∃ u v : List Sym,
        normalGap I (pref l ++ factor) u v < normalGap I (pref i ++ factor) u v ∧
        normalGap I (pref l ++ factor) u v < normalGap I (pref j ++ factor) u v) :
    3 ≤ (linearWord I factor).rank := by
  by_contra! small
  let S := linearWord I factor
  let W := blockImage Sᵀ
  let p := fun i => pref i ++ factor
  let norm := fun i : Fin 5 => (I.eval (p i) 0 0)⁻¹
  let R := fun i : Fin 5 => norm i • (linearWord I (p i) 0)
  have mem (i : Fin 5) : R i ∈ W := by
    apply W.smul_mem
    refine ⟨linearWord I (pref i) 0,?_⟩
    change Sᵀ *ᵥ (linearWord I (pref i) 0) = linearWord I (pref i ++ factor) 0
    rw [linearWord_append,Matrix.mulVec_transpose];rfl
  have pos (i : Fin 5) : 0 < I.eval (p i) 0 0 := zero_lt_one.trans_le (I.eval_first h00 _)
  have one (i : Fin 5) : R i 0 = 1 := by
    change (I.eval (p i) 0 0)⁻¹ * I.eval (p i) 0 0 = 1
    exact inv_mul_cancel₀ (pos i).ne'
  have bound : Module.finrank ℝ W ≤ 2 := by
    change Sᵀ.rank ≤ 2;rw [Matrix.rank_transpose];exact Nat.le_of_lt_succ small
  obtain ⟨t,ht⟩ := line_coordinates W bound R mem one
  have gap (i : Fin 5) (u v : List Sym) : normalGap I (p i) u v = R i ⬝ᵥ (wordColumn I u-wordColumn I v) := by
    have col (w : List Sym) := congrFun (wordColumn_append I (p i) w) 0
    change (wordColumn I (p i++u) 0-wordColumn I (p i++v) 0) / _ = _
    rw [col u,col v]
    simp only [Pi.add_apply,add_sub_add_right_eq_sub,R,smul_dotProduct,smul_eq_mul,dotProduct_sub,
      div_eq_inv_mul,norm,Matrix.mulVec,mul_sub]
  have out (i j l : Fin 5) (h : (i,j,l) ∈ ([(1,3,0),(2,3,0),(2,4,0),(0,4,1),(0,1,4)] : List (Fin 5 × Fin 5 × Fin 5))) : outside (t i) (t j) (t l) := by
    obtain ⟨u,v,lo,hi⟩ := cut i j l h
    change normalGap I (p l) u v < normalGap I (p i) u v at lo
    change normalGap I (p l) u v < normalGap I (p j) u v at hi
    rw [gap,gap] at lo hi
    obtain ⟨a,b,e⟩ := ht (wordColumn I u-wordColumn I v)
    rw [e,e] at lo hi
    exact sameSide lo hi
  have a := out 1 3 0 (by decide)
  have b := out 2 3 0 (by decide)
  have c := out 2 4 0 (by decide)
  have d := out 0 4 1 (by decide)
  have e := out 0 1 4 (by decide)
  rcases a with ⟨a1,a2⟩|⟨a1,a2⟩ <;> rcases b with ⟨b1,b2⟩|⟨b1,b2⟩ <;> rcases c with ⟨c1,c2⟩|⟨c1,c2⟩ <;>
    rcases d with ⟨d1,d2⟩|⟨d1,d2⟩ <;> rcases e with ⟨e1,e2⟩|⟨e1,e2⟩ <;> linarith

end
end LogicUnity.Lanes.AstraC3

#print axioms LogicUnity.Lanes.AstraC3.rank_from_line_cuts
