import LogicUnity.CrossRepo.DotWitnessReverseEmbeddingTest
import LogicUnity.CrossRepo.DotWitnessReverseShiftWindow

namespace LogicUnity.CrossRepo.DotWitnessReverseAlignedWindow

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction
open Proofs.III25 RealizeTapePointwise
open DotWitnessReverseEmbeddingTest (period_after_image)

structure Window (a n : ℕ) where
  g : LTerm
  action : ∀ w i, i ≤ n →
    actN (a+n) (.dot g w) (a+i) = a+actN n w i
  signature : ∀ w, sigN (a+n) (.dot g w) = a+sigN n w
  onto : ∀ z, a ≤ sigN (a+n) z →
    ∃ w, evalL (a+n) (.dot g w) = evalL (a+n) z

/-- A finite exact translation is onto its entire high-critical
fiber. Period, divisibility, and finite cardinality suffice: the row
has 2^n distinct entries and exactly 2^n high-critical residues exist. -/
theorem make {a n : ℕ} (AP : 0 < a) (NP : 0 < n) (S : Slide a n) :
    Nonempty (Window a n) := by
  obtain ⟨g,A⟩ := S (a+n+1) (by omega)
  let N := a+n
  have B (i : ℕ) (L : i ≤ n) : actN N g i = a+i := by
    rw [actN_project (show N ≤ a+n+1 by dsimp [N];omega),A i L,min_eq_right (by dsimp [N];omega)]
  have Cap (i : ℕ) : actN N g i = a+min n i := by
    rcases le_or_gt i n with L|L
    · rw [B i L,min_eq_right L]
    · have V := actN_mono N g L.le
      rw [B n le_rfl] at V
      rw [min_eq_left L.le]
      exact (sigN_le _ _).antisymm V
  have Period : FirstHit (2^N) (evalL N g) (2^n) := by
    have J : N-1+1=N := by dsimp [N];omega
    have Q : actN (N-1+1) g (n-1)=N-1 := by
      rw [J,B _ (by omega)]
      dsimp [N]
      omega
    have T := period_after_image Q
    rwa [J,show n-1+1=n by omega] at T
  have Pos := (evalL_range N g).1
  have NotTop : evalL N g < 2^N := by
    apply lt_of_le_of_ne (evalL_range N g).2
    intro F
    have T := (sigN_zero g (show N ≤ N from le_rfl)).mp F
    have E : sigN N g=N := (sigN_le _ _).antisymm T
    have U := actN_fix (a:=g) (show 0 < sigN N g by rw [E];dsimp [N];omega)
    rw [B 0 (Nat.zero_le _)] at U
    omega
  have Pow : (2:ℕ)^N = 2^a * 2^n := pow_add ..
  let I := Finset.Icc 1 (2^n)
  let f := value (2^N) (evalL N g)
  let q := fun i => f i / 2^a
  have Mult (i : ℕ) (Ip : 0 < i) (IL : i ≤ 2^n) : 2^a ∣ f i := by
    have IN := IL.trans Period.2.1
    let w := shiftWord (i-1)
    have T : evalL N w=i := numeral_at Ip IN
    have U : a ≤ sigN N (.dot g w) := by
      rw [sigN_app]
      have E0 : actN N g 0=a := by simpa using B 0 (Nat.zero_le n)
      rw [←E0]
      exact actN_mono N g (Nat.zero_le _)
    have M := (sigN_at_table (.dot g w) (show a ≤ N by dsimp [N];omega)).mp U
    change 2^a ∣ value (2^N) (evalL N g) (evalL N w) at M
    rwa [T] at M
  have normalized (i : ℕ) (Ip : 0 < i) (IL : i ≤ 2^n) : f i=2^a*q i := by
    exact (Nat.mul_div_cancel' (Mult i Ip IL)).symm
  have Range : ∀ i∈I, q i∈I := by
    intro i S
    obtain ⟨Lo,Hi⟩ := Finset.mem_Icc.mp S
    have V := value_range Pos NotTop.le (show 0 < i by omega) (Hi.trans Period.2.1)
    change 0 < f i ∧ _ at V
    have VP : 0 < f i := V.1
    have VN : f i ≤ 2^N := V.2.1
    rw [normalized i (by omega) Hi] at VP VN
    rw [Pow] at VN
    apply Finset.mem_Icc.mpr
    exact ⟨Nat.pos_of_mul_pos_left VP,Nat.le_of_mul_le_mul_left VN (Nat.two_pow_pos _)⟩
  have Inject : Set.InjOn q (I : Set ℕ) := by
    intro i Ii j Ij E
    obtain ⟨I0,IN⟩ := Finset.mem_Icc.mp (show i∈I from Ii)
    obtain ⟨J0,JN⟩ := Finset.mem_Icc.mp (show j∈I from Ij)
    have F : f i=f j := by rw [normalized i (by omega) IN,normalized j (by omega) JN,E]
    rcases lt_trichotomy i j with L|L|L
    · have T := trace_growth Pos NotTop Period (show 0 < i by omega) L.le JN
      change f i+(j-i) ≤ f j at T
      omega
    · exact L
    · have T := trace_growth Pos NotTop Period (show 0 < j by omega) L.le IN
      change f j+(i-j) ≤ f i at T
      omega
  have All : I.image q=I := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr Range) ?_
    rw [Finset.card_image_of_injOn Inject]
  refine ⟨⟨g,?_,?_,?_⟩⟩
  · intro w i L
    have E := actN_app N g w i
    rwa [B i L,Cap,←actN_project (show n ≤ N by dsimp [N];omega)] at E
  · intro w
    rw [sigN_app,Cap,←sigN_project (show n ≤ N by dsimp [N];omega)]
  · intro z Z
    obtain ⟨d,D⟩ := (sigN_at_table z (show a ≤ N by dsimp [N];omega)).mp Z
    have V := evalL_range N z
    have V1 := V.1
    have V2 := V.2
    rw [D] at V1 V2
    rw [Pow] at V2
    have PosD : 0 < d := Nat.pos_of_mul_pos_left V1
    have BD := Nat.le_of_mul_le_mul_left V2 (Nat.two_pow_pos _)
    have Da : d ∈ I.image q := by rw [All]; exact Finset.mem_Icc.mpr ⟨PosD,BD⟩
    obtain ⟨i,Ii,E⟩ := Finset.mem_image.mp Da
    obtain ⟨PI,BI⟩ := Finset.mem_Icc.mp Ii
    refine ⟨shiftWord (i-1),?_⟩
    have W : evalL N (shiftWord (i-1))=i := numeral_at PI (BI.trans Period.2.1)
    change value (2^N) (evalL N g) (evalL N (shiftWord (i-1))) = evalL N z
    rw [W,D]
    exact (normalized i PI BI).trans (congrArg (2^a*·) E)

#print axioms make

end LogicUnity.CrossRepo.DotWitnessReverseAlignedWindow

