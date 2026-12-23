import LogicUnity.CrossRepo.DotWitnessReverseRoofCaps
import LogicUnity.CrossRepo.AppMovingHighKey
import Proofs.III25.LiteralEmbeddings

namespace LogicUnity.CrossRepo.DotWitnessReverseEmbeddingTest

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppFiniteCriticalAction
open Proofs.III25
open AppMovingObserver (row_block_mul)
open AppMovingHighKey (exists_period)
open DotWitnessReverseRoofCaps (row_start_iff rowRoot)
open RealizeTapePointwise (generator_small Triple)
open RealizeFiniteOrbits (witness_at)
open RoadWitnessRigid (middle_replies row_five)
open DotWitnessReverseMiddleDuel (At Orbit)
open DotWitnessReverseOneRoof (one_roof_exclusion_fails)
open RealizeTapeRecognition RealizeQiCompletion RealizeCompletion

def Anchored (N k a : ℕ) : Prop :=
  ∃ f, LiteralHom (2^k) (2^N) f ∧ FaithfulOn (2^k) f ∧ f 1 = a+1

/-- An anchored literal subtable is exactly a full period of its row.
The alternative certificate has 2^k labels regardless of the target cap. -/
theorem period_iff_anchored {N k a : ℕ} (A : 0<a) (B : a<2^N) :
    FirstHit (2^N) a (2^k) ↔ Anchored N k a := by
  constructor
  · intro P
    let f := value (2^N) a
    have Maps (b : ℕ) (V : 0<b) (W : b≤2^k) : 0<f b ∧ f b≤2^N :=
      let R := value_range A B.le V (W.trans P.2.1)
      ⟨R.1,R.2.1⟩
    refine ⟨f,⟨Maps,fun _ _ V W X Y => row_block_mul P A B.le V W X Y⟩,?_,
      (value_source _).first A B⟩
    intro b c BP BN CP CN H
    rcases lt_trichotomy b c with L|L|L
    · have T := trace_growth A B P BP L.le CN
      change f b+(c-b)≤f c at T
      omega
    · exact L
    · have T := trace_growth A B P CP L.le BN
      change f c+(b-c)≤f b at T
      omega
  · rintro ⟨f,F,Inj,Z⟩
    have K : (2:ℕ)^k ≤ 2^N := by
      classical
      have h : (Finset.Icc 1 (2^k)).card ≤ (Finset.Icc 1 (2^N)).card := by
        apply Finset.card_le_card_of_injOn f
        · intro i H
          have I := Finset.mem_Icc.mp H
          have J := F.maps i I.1 I.2
          exact Finset.mem_Icc.mpr J
        · intro i I j J E
          have X := Finset.mem_Icc.mp I
          have Y := Finset.mem_Icc.mp J
          exact Inj i j X.1 X.2 Y.1 Y.2 E
      simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h
    have E (i : ℕ) (I : 0 < i) (J : i ≤ 2^k) : f i = value (2^N) a i := by
      induction i with
      | zero => omega
      | succ i IH =>
        rcases Nat.eq_zero_or_pos i with rfl|IP
        · exact Z.trans ((value_source _).first A B).symm
        have T := F.mul i 1 IP (by omega) (by decide) (Nat.one_le_two_pow)
        rw [(value_source _).first IP (by omega),IH IP (by omega),Z] at T
        exact T.trans ((value_source _).next A B IP (by omega)).symm
    have Top := (E (2^k) (Nat.two_pow_pos _) le_rfl).symm.trans (F.top (Nat.two_pow_pos _))
    refine ⟨Nat.two_pow_pos _,K,Top,?_⟩
    intro i I J
    apply lt_of_le_of_ne ((value_range A B.le I (J.le.trans K)).2.1)
    intro A'
    have S := (E i I J.le).trans A'
    have C := F.top (Nat.two_pow_pos _)
    exact J.ne (Inj _ _ I J.le (Nat.two_pow_pos _) le_rfl (S.trans C.symm))

/-- The first cap above an attained image has exactly twice the
previous threshold period. -/
theorem period_after_image {j k : ℕ} {w : LTerm}
    (E : actN (j+1) w k = j) :
    FirstHit (2^(j+1)) (evalL (j+1) w) (2^(k+1)) := by
  obtain ⟨p,P⟩ := exists_period j w
  obtain ⟨q,Q⟩ := exists_period (j+1) w
  have A : actN j w k = j := by rw [actN_project (Nat.le_succ j),E,min_self]
  have T := (sigN_zero (.dot w (dyadic k)) (show j≤j from le_rfl)).mpr A.ge
  have Dp := (action_zero P k).mp T
  have Nq : ¬ q∣2^k := by
    intro X
    have H := (action_zero Q k).mpr X
    have R := (sigN_zero (.dot w (dyadic k)) (show j+1≤j+1 from le_rfl)).mp H
    change j+1 ≤ actN (j+1) w k at R
    omega
  obtain ⟨AP,AL⟩ := evalL_range (j+1) w
  have Mq := (topColumn_iff_periods_dvd _).mp (dyadic_top (j+1)) _ _ AP AL Q
  obtain ⟨l,_,Ql⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp Mq
  have PL := Nat.le_of_dvd (Nat.two_pow_pos _) Dp
  have QL : q≤2^(k+1) := by
    rw [pow_succ,Nat.mul_comm]
    exact (period_next P Q).trans (Nat.mul_le_mul_left _ PL)
  have LB : k<l := by
    by_contra! H
    exact Nq (Ql ▸ pow_dvd_pow 2 H)
  have QB : q=2^(k+1) := le_antisymm QL (Ql.symm ▸ Nat.pow_le_pow_right (by decide) LB)
  exact QB ▸ Q

/-- At the first cap seeing a feasible old roof the selected row
is a faithful 32-label subtable, anchored at its own generator image. -/
theorem roof_32 {p : ℕ} {w : LTerm} (H : 256<p)
    (R : evalL 257 w = rowRoot) (P : actN (p+1) w 4 = p) :
    Anchored (p+1) 5 (evalL (p+1) w) := by
  have C := ((row_start_iff (w:=w) (show 256<p+1 by omega)).mpr R).1
  obtain ⟨A,B⟩ := evalL_range (p+1) w
  have NT : evalL (p+1) w ≠ 2^(p+1) := by
    intro T
    have D := (sigN_zero w (show p+1≤p+1 from le_rfl)).mp T
    omega
  exact (period_iff_anchored A (lt_of_le_of_ne B NT)).mp (period_after_image P)

/-- The first half of a doubling row is numerically unchanged from
the previous table, not merely equal modulo the previous table size.
This is why the early reply can be compared at the old cap. -/
theorem doubling_prefix {j k a : ℕ} (A : 0<a) (AN : a<2^(j+1))
    (Big : FirstHit (2^(j+1)) a (2^(k+1)))
    (Small : FirstHit (2^j) (PositiveResidue (2^j) a) (2^k)) :
    a < 2^j ∧ (∀ i : ℕ, 0 < i → i ≤ 2^k →
      value (2^(j+1)) a i = value (2^j) (PositiveResidue (2^j) a) i) := by
  have B := AN.le
  have Lim : 2^k<2^(k+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
  have V := dyadic_projection j (pow_dvd_pow 2 (Nat.le_succ j))
    a (2^k) A B (Nat.two_pow_pos _) (Lim.le.trans Big.2.1)
  rw [positiveResidue_identity (Nat.two_pow_pos _) Small.2.1,Small.2.2.1] at V
  have W : value (2^(j+1)) a (2^k) = 2^j := by
    have P := (value_range A B (Nat.two_pow_pos _) (Lim.le.trans Big.2.1)).1
    have L := Big.2.2.2 (2^k) (Nat.two_pow_pos _) Lim
    have Div := (positiveResidue_top_iff (Nat.two_pow_pos j) P).mp V
    obtain ⟨m,M⟩ := Div
    rw [M,pow_succ] at L
    rw [M] at P
    have U : m<2 := (Nat.mul_lt_mul_left (Nat.two_pow_pos j)).mp L
    have T : m≠0 := by intro Z; simp [Z] at P
    rw [M,show m=1 by omega,Nat.mul_one]
  have LT := (value_range A B (Nat.two_pow_pos _) (Lim.le.trans Big.2.1)).2.2 AN
  rw [W] at LT
  refine ⟨LT,fun i I J => ?_⟩
  have Q : value (2^(j+1)) a i ≤ 2^j := by
    have F := trace_growth A AN Big I J Lim.le
    rw [W] at F
    omega
  have D := dyadic_projection j (pow_dvd_pow 2 (Nat.le_succ j))
    a i A B I (J.trans (Lim.le.trans Big.2.1))
  rw [positiveResidue_identity (value_range A B I (J.trans (Lim.le.trans Big.2.1))).1 Q,
    positiveResidue_identity I (J.trans Small.2.1)] at D
  exact D

/-- It suffices to keep the first 8-column threshold closed for every
early reply in the preceding table; no inspection of their distant
upper lifts is needed for this negative direction. -/
theorem excludes_from_previous_column {R p : ℕ} (P : 256<p)
    (H : ∀ w, evalL 257 w = rowRoot → actN p w 2 ≤ R → actN p w 3 = p) :
    ∀ r≤R, ¬ Orbit r p := by
  intro r L O
  let N := r+p+265
  have B : ∀ i ∈ [4,256,r,p], i < N := by
    intro i I
    simp at I
    rcases I with rfl|rfl|rfl|rfl <;> dsimp [N] <;> omega
  have NP : p<N := B p (by simp)
  have NR : r<N := B r (by simp)
  have PV : 256<N := B 256 (by simp)
  obtain ⟨g,C,A⟩ := (witness_at B 1).mp O
  have G0 : actN N g 4 = 256 := A 0 (by change 1<4; decide)
  have G1 : actN N g 256 = r := A 1 (by change 2<4; decide)
  have G2 : actN N g r = p := A 2 (by change 3<4; decide)
  obtain ⟨_,j0,j1,j2,_⟩ := generator_small (show 9≤N by dsimp [N]; omega)
  obtain ⟨w,W,Wr⟩ := (middle_replies (show 1≤N by dsimp [N]; omega) j0 j1 j2).mpr
    ⟨g,C.2,G0,G1,G2⟩
  obtain ⟨S,F0,F1,F4⟩ := row_five.mp W
  have Y := (row_start_iff PV).mp ⟨S,F0,F1⟩
  have F3 := actN_strict_active (a:=w) (show 3<4 by decide)
    ((actN_mono N w (show 3≤4 by decide)).trans_lt (F4.symm ▸ NP))
  have W3 : actN N w 3 < p := F3.trans_eq F4
  have Pr : actN p w 2 ≤ R := by
    rw [actN_project NP.le,Wr]
    exact (min_le_right ..).trans L
  have C3 := H w Y Pr
  rw [actN_project NP.le,min_eq_right W3.le] at C3
  omega

theorem reverse_counterexample_previous_column (H : Leveled) {R p : ℕ}
    (U : Admitted middle (At p)) (RP : 256<R) (T : Triple 4 256 R) (PP : 256<p)
    (Column : ∀ w, evalL 257 w = rowRoot → actN p w 2 ≤ R → actN p w 3 = p) :
    ¬ Descends H middle 3 :=
  one_roof_exclusion_fails H U RP T (excludes_from_previous_column PP Column)

#print axioms excludes_from_previous_column
#print axioms reverse_counterexample_previous_column
#print axioms doubling_prefix
#print axioms period_iff_anchored
#print axioms period_after_image
#print axioms roof_32

end LogicUnity.CrossRepo.DotWitnessReverseEmbeddingTest
