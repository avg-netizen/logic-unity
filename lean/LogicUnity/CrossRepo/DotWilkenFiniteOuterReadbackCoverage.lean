import LogicUnity.CrossRepo.DotWilkenFiniteOuterReadbackNative
import LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
import LogicUnity.CrossRepo.WilkenIntervalCoordinates

/-! Every epsilon point outside the weak family has a proper binary or finite ternary coordinate. -/
namespace LogicUnity.CrossRepo.DotWilkenFiniteOuterReadbackCoverage
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open RnTernaryVeblen AnswerCoreFirstChainThreshold
open FiniteArityVeblen (Sec)
open LogicUnity.Lanes.AstraA6 (mem_range_finiteVeblen_leading leadingCoordinates finiteVeblen)
open DotWilkenBridgeNativeSecondTower (G)
open DotWilkenBinaryPhaseComplete (binary binary_eq exact_binary_shape)
open DotWilkenNonweakPhaseGrid
open DotWilkenBinaryPhaseGrid
open DotWilkenFiniteOuterReadbackNative
open DotWilkenHeight RnCarlsonRow2Recurrence RnKappaRecursion
noncomputable section
set_option maxHeartbeats 2750000

theorem range_G_iff_all_finite {a : O} :
    a∈Set.range G ↔ ∀ n : ℕ,a∈Set.range (sec (n+1)) := by
  rw [G,Sec,mem_range_finiteVeblen_leading 0 F_normal F_pos omega0_ne_zero]
  have C (n : ℕ) :
      finiteVeblen (0+1) F (Fin.cons (n:O) (leadingCoordinates 0 a)) 0=tveb n a 0 := by
    simp [tveb,sec,Sec,leadingCoordinates,finiteVeblen]
  constructor
  · intro H n
    rw [sec_succ_eq n,mem_range_deriv (f:=fun x=>tveb n x 0) (isNormal_veblenWith_zero (sec_normal n) (sec_pos n))]
    exact (C n).symm.trans (H (n:O) (natCast_lt_omega0 n))
  · intro H b B
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.1 B
    have K := H n
    rw [sec_succ_eq n,mem_range_deriv (f:=fun x=>tveb n x 0) (isNormal_veblenWith_zero (sec_normal n) (sec_pos n))] at K
    exact (C n).trans K

theorem finite_ternary_coordinates {a : O}
    (A0 : a∈Set.range Ordinal.gamma) (G0 : a∉Set.range G) :
    ∃ n : ℕ,∃ δ<a,∃ i<a,tveb (n+1) δ i=a := by
  have U : ∃ n : ℕ,a∉Set.range (sec (n+1)) := by
    by_contra! X
    exact G0 (range_G_iff_all_finite.2 X)
  let n := Nat.find U
  have N : a∉Set.range (sec (n+1)) := Nat.find_spec U
  have P : 0<n := by
    apply pos_iff_ne_zero.2
    intro Z
    rw [Z,zero_add,sec_one_eq_gamma] at N
    exact N A0
  obtain ⟨k,K⟩ := Nat.exists_eq_succ_of_ne_zero P.ne'
  have J : k<n := by rw [K]; exact Nat.lt_succ_self _
  have V : a∈Set.range (sec (k+1)) := by
    by_contra H
    exact Nat.find_min U J H
  have W : tveb (k+1) a 0≠a := by
    intro H
    apply N
    rw [K,Nat.succ_eq_add_one,sec_succ_eq (k+1),
      mem_range_deriv (f:=fun x=>tveb (k+1) x 0) (isNormal_veblenWith_zero (sec_normal (k+1)) (sec_pos (k+1)))]
    exact H
  obtain ⟨δ,D,i,I,Y⟩ := WilkenInterval.last_level (sec_normal (k+1)) (sec_pos (k+1)) V W
  exact ⟨k,δ,D,i,I,Y⟩

theorem binary_coordinates' {a : O} (E : IsEps a) (M : a∉Set.range Ordinal.gamma) :
    ∃ δ<a,∃ i<a,binary δ i=a := by
  obtain ⟨γ,G,P,i,I,Y⟩ := WilkenInterval.binary_coordinates E M
  let δ := γ-1
  have J : 1+δ=γ := Ordinal.add_sub_cancel_of_le (one_le_iff_pos.2 P)
  have D : δ<a := (Ordinal.sub_le_self _ _).trans_lt G
  exact ⟨δ,D,i,I,by rw [binary_eq,J]; exact Y⟩

theorem all_nonweak_native_shapes {R : Rows} (hR : presents (·≤2) false R)
    {a : O} (H : a≤nativeChainIndex 1) (E : IsEps a) (G0 : a∉Set.range G) :
    (∃ δ<a,∃ i<a,binary δ i=a ∧ muVal R a=binMode 0 a δ ∧
      lhVal a=binCrest 0 R a δ+lhVal (logend δ)+lhVal (logend i)) ∨
    (∃ n : ℕ,∃ δ<a,∃ i<a,tveb (n+1) δ i=a ∧ muVal R a=lowMode n a δ ∧
      lhVal a=lowCrest n R a δ+lhVal (logend δ)+lhVal (logend i)) := by
  by_cases G1 : a∈Set.range Ordinal.gamma
  · obtain ⟨n,δ,D,i,I,rfl⟩ := finite_ternary_coordinates G1 G0
    exact Or.inr ⟨n,δ,D,i,I,rfl,finite_proper_exact hR n D I H⟩
  · obtain ⟨δ,D,i,I,rfl⟩ := binary_coordinates' E G1
    exact Or.inl ⟨δ,D,i,I,rfl,exact_binary_shape hR 0 D I H⟩

#print axioms range_G_iff_all_finite
#print axioms all_nonweak_native_shapes
end
end LogicUnity.CrossRepo.DotWilkenFiniteOuterReadbackCoverage

