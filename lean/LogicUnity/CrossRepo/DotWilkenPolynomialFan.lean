import LogicUnity.CrossRepo.DotWilkenQuinaryVertexRead

namespace LogicUnity.CrossRepo.DotWilkenPolynomialFan
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open AnswerCoreFirstChainThreshold
open DotWilkenBridgeNativeCellFold (bar_bounds)
open DotWilkenLimitInnerFan (InnerFan inner_fan_rows inner_fan_support)
open DotWilkenCompositeCoefficientSupport
open DotWilkenPolynomialSpan
open WilkenLocation (CarryChain chain_support chain_grid)
noncomputable section
set_option maxHeartbeats 8500000

def AnchoredGridFan (R : Rows) (n : ℕ) (x q : O) : Prop :=
  ∃ s p,x ≤ s ∧ CarryChain R x 0 s ∧ s < p ∧ InnerFan R x p n q ∧ R 1 p q ∧ R 1 x q

theorem anchored_fan_support {R : Rows} {n : ℕ} {x q : O} (P : AnchoredGridFan R n x q) :
    ∃ D : Finset O,x∈D ∧ q∈D ∧ (∀ y∈D,x ≤ y ∧ y ≤ q) ∧
      ∀ f : O→O,IsCovering R D f→AnchoredGridFan R n (f x) (f q) := by
  obtain ⟨s,p,XS,C,SP,F,Rp,Rx⟩ := P
  obtain ⟨U,X,S,B,M⟩ := chain_support C
  obtain ⟨V,XX,PP,Q,D,T⟩ := inner_fan_support (XS.trans SP.le) F
  have PQ := (inner_fan_rows F).1
  let W := U∪V
  have i {y} (Y : y∈U) : y∈W := Finset.mem_union_left _ Y
  have k {y} (Y : y∈V) : y∈W := Finset.mem_union_right _ Y
  refine ⟨W,i X,k Q,?_,?_⟩
  · intro y Y
    rcases Finset.mem_union.1 Y with Y|Y
    · exact ⟨(B _ Y).1,(B _ Y).2.trans (SP.le.trans PQ)⟩
    · exact D _ Y
  · intro f H
    exact ⟨f s,f p,cover_mono_le H (i X) (i S) XS,
      M f (cover_restrict H (fun _ Y=>i Y)),H.1 _ (i S) _ (k PP) SP,
      T f (cover_restrict H (fun _ Y=>k Y)),H.2.1 _ (k PP) _ (k Q) Rp,H.2.1 _ (i X) _ (k Q) Rx⟩

theorem reflect_anchored_fan {R : Rows} (hR : presents (· ≤ 2) false R)
    {a q L : O} {n : ℕ} (H : R 1 a L) (T : q < L) (P : ∃ x,0 < x ∧ AnchoredGridFan R n x q) :
    ∃ t < a,∃ x,0 < x ∧ AnchoredGridFan R n x t := by
  obtain ⟨x,X,F⟩ := P
  obtain ⟨D,DX,DQ,B,M⟩ := anchored_fan_support F
  let Y := insert (0:O) D
  have I {u : O} (U : u∈D) : u∈Y := Finset.mem_insert_of_mem U
  have M0 : (0:O)∈Y := Finset.mem_insert_self _ _
  have Below (u) (U : u∈Y) : u < L := by
    rcases Finset.mem_insert.1 U with rfl|U
    · exact zero_le.trans_lt T
    · exact (B _ U).2.trans_lt T
  obtain ⟨f,C,FA,FL⟩ := covering_lt_of_rowOne hR H Below
  have f0 := (FL 0 M0).antisymm zero_le
  have fx : 0 < f x := by simpa only [f0] using C.1 _ M0 _ (I DX) X
  exact ⟨f q,FA _ (I DQ),f x,fx,M f (cover_restrict C (fun _ J=>I J))⟩

theorem native_fan_realize_at_grid {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ i : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (Q : ξ ≤ muVal R a)
    (m : ℕ) (B : nuVal R a ξ+a*(i+m)∈blockJBar R a ξ) :
    InnerFan R (nuVal R a ξ) (nuVal R a ξ+a*i) m (nuVal R a ξ+a*(i+m)) := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  have D : a∣v := K ▸ (nuVal_mem_nuSet hR a1 AA ai Q).2.1
  have Row {j : O} (B : v+a*j∈blockJBar R a ξ) : R 2 v (v+a*j) :=
    (rowTwo_nuVal_iff_mem_bar_dvd hR a1 AA ai Q).2 ⟨B,by rw [K]; exact dvd_add D (dvd_mul_right _ _)⟩
  induction m with
  | zero =>
    simp only [Nat.cast_zero,add_zero] at B ⊢
    exact ⟨rfl,Row B⟩
  | succ m IH =>
    have W : v+a*(i+m) < v+a*(i+↑(m+1)) := by
      rw [Nat.cast_succ,←add_assoc]
      exact (add_lt_add_iff_left _).2 ((isNormal_mul_right a1.pos).strictMono (lt_add_one _))
    exact ⟨_,W,IH (bar_bounds B le_self_add W.le),Row B⟩

#print axioms anchored_fan_support
#print axioms native_fan_realize_at_grid
end
end LogicUnity.CrossRepo.DotWilkenPolynomialFan
