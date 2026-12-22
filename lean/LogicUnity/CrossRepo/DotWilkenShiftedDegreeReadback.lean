import LogicUnity.CrossRepo.DotWilkenShiftedDegreeRealize

namespace LogicUnity.CrossRepo.DotWilkenShiftedDegreeReadback
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenFiniteDegreeGrid DotWilkenPolynomialSpan
open DotWilkenShiftedDegreeMark DotWilkenShiftedDegreeCell DotWilkenShiftedDegreeRaw DotWilkenShiftedDegreeWord
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord
open DotWilkenCompositeCoefficientWord
open DotWilkenBridgeOrdinaryFiniteRoom (aligned_room_next_index)
open DotWilkenLimitInnerFan (InnerFan inner_fan_rows)
open DotWilkenAckermannEndpointExact (ackQ)
noncomputable section
set_option maxHeartbeats 10500000

theorem shift_read_last_grid {R : Rows} (hR : presents (· ≤ 2) false R)
    {a g c upper ξ q : O} {N d : ℕ} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (DP : 0 < d) (DN : d ≤ N) (G0 : PrefixGrid a g N) (UB : 0 < upper) (U : upper < a)
    (Ceil : shiftedExp a g d upper ≤ degreeFactor a (N+1))
    (Cut : ackQ a ≤ muVal R a) (Small : muVal R a < (ω:O)^shiftedExp a g d upper)
    (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a)
    {w : List Tag} (N0 : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    (Exps : ∀ u∈w,u.1 < a) {s start t : O}
    (Eq : start+wordValue w=c) (Prefix : ∀ u∈w,(ω:O)^u.1∣start)
    (Start : nuVal R a ξ+a*shiftedExp a g d start ≤ s)
    (Pat : ShiftRead R d (nuVal R a ξ) w s t q) :
    shiftCellLast R a ξ g d c ≤ t ∧ R 2 (nuVal R a ξ) t ∧ t ≤ q ∧ c < upper := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  let v := nuVal R a ξ
  induction w generalizing s start with
  | nil => exact (N0 rfl).elim
  | cons u w IH =>
    obtain ⟨p,j,e,SP,RP,F,JE,EQ,RE,⟨f,Seed,FS⟩,Next⟩ := Pat
    have UW : u∈u::w := List.mem_cons_self
    obtain ⟨β,SB,BC,Div,BP⟩ := shifted_signed_step_reads hR AH E DP DN G0 UB U Ceil Cut Small Q
      (EQ.trans W) (Exps u UW) Start SP RP F JE RE Seed FS (Rank u UW)
    have L := aligned_room_next_index (opow_pos u.1 omega0_pos) (Prefix u UW) Div SB
    let c' := start+(ω:O)^u.1
    have M {b r : O} (J : b ≤ r) : shiftedExp a g d b ≤ shiftedExp a g d r :=
      (add_le_add_iff_left _).2 (mul_le_mul_right J _)
    have New : v+a*shiftedExp a g d c' ≤ e :=
      (((add_le_add_iff_left _).2 (mul_le_mul_right (M L) a)).trans_eq BP.symm).trans
        ((inner_fan_rows F).1.trans JE)
    rcases Next with ⟨WN,EqT⟩ | ⟨WN,H⟩
    · rw [EqT]
      have X : c'=c := by simpa only [WN,wordValue,add_zero] using Eq
      have B : c ≤ β := X.symm.trans_le L
      have F0 : InnerFan R v (v+a*shiftedExp a g d β) d j := BP ▸ F
      obtain ⟨k,K,JJ⟩ := native_fan_index_lower hR AH E Q F0
      have D0 : shiftedExp a g d c+d ≤ k := (add_le_add_left (M B) _).trans JJ
      exact ⟨((add_le_add_iff_left _).2 (mul_le_mul_right D0 _)).trans_eq K.symm,
        (inner_fan_rows F).2,JE.trans EQ,B.trans_lt BC⟩
    · have D' := List.pairwise_cons.1 Desc
      apply IH WN D'.2 (fun u U=>Rank u (List.mem_cons_of_mem _ U))
        (fun u U=>Exps u (List.mem_cons_of_mem _ U))
        (show c'+wordValue w=c by simpa only [c',wordValue,add_assoc] using Eq) _
        New H
      intro u' J
      exact dvd_add (Prefix u' (List.mem_cons_of_mem _ J))
        (opow_dvd_opow ω (D'.1 u' J))


theorem shifted_word_threshold {R : Rows} (hR : presents (· ≤ 2) false R)
    {a g c ξ q s j : O} {N d : ℕ} (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (DP : 0 < d) (DN : d ≤ N) (G0 : PrefixGrid a g N) (CP : 0 < c) (CA : c < a)
    (Ceil : shiftedExp a g d (c+1) ≤ degreeFactor a (N+1))
    (Cut : ackQ a ≤ muVal R a) (Q : ξ ≤ muVal R a) (W : q ≤ lhVal a)
    {w : List Tag} (N0 : w≠[]) (Desc : descendingWord w) (Rank : rankWord R w)
    (Exps : ∀ u∈w,u.1 < a) (Eq : wordValue w=c)
    (Start : nuVal R a ξ+a*g ≤ s) (Pat : ShiftRead R d (nuVal R a ξ) w s j q) :
    (ω:O)^shiftedExp a g d c ≤ muVal R a ∧
      (muVal R a < (ω:O)^shiftedExp a g d (c+1)→shiftCellLast R a ξ g d c ≤ j) := by
  have Start0 : nuVal R a ξ+a*shiftedExp a g d 0 ≤ s := by
    simpa only [shiftedExp,mul_zero,add_zero] using Start
  have Eq0 : (0:O)+wordValue w=c := by rwa [zero_add]
  have L : shiftedExp a g d c ≤ shiftedExp a g d (c+1) :=
    (add_le_add_iff_left _).2 (mul_le_mul_right (lt_add_one _).le _)
  constructor
  · by_contra! S
    exact (lt_irrefl c) (shift_read_last_grid hR AH E DP DN G0 CP CA (L.trans Ceil) Cut S Q W N0
      Desc Rank Exps Eq0 (fun _ _=>dvd_zero _) Start0 Pat).2.2.2
  · intro S
    have C := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt CA
    exact (shift_read_last_grid hR AH E DP DN G0 ((lt_add_one c).bot_lt) C Ceil Cut S Q W N0
      Desc Rank Exps Eq0 (fun _ _=>dvd_zero _) Start0 Pat).1

#print axioms shifted_word_threshold
#print axioms shift_read_last_grid
end
end LogicUnity.CrossRepo.DotWilkenShiftedDegreeReadback
