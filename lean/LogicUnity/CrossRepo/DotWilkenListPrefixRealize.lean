import LogicUnity.CrossRepo.DotWilkenListPrefixReadback

namespace LogicUnity.CrossRepo.DotWilkenListPrefixRealize
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenFiniteDegreeGrid DotWilkenDegreeExhaustDigits
open DotWilkenShiftedDegreeRaw DotWilkenShiftedDegreeCell DotWilkenShiftedDegreeWord DotWilkenShiftedDegreeRealize
open DotWilkenListPrefixBudget DotWilkenListPrefixChain DotWilkenListPrefixReadback
open DotWilkenListPrefixFirst DotWilkenListPrefixFirstMark
open DotWilkenBridgeNativeCellFold (bar_bounds)
open DotWilkenBridgeMixedCapCNF DotWilkenBridgeMixedCapWord DotWilkenCompositeCoefficientWord
noncomputable section
set_option maxHeartbeats 11500000

def lastCoeff : List Place→O
  | []=>0
  | [v]=>v.coeff
  | _::v::l=>lastCoeff (v::l)

def listAnchor (R : Rows) (a ξ p : O) (l : List Place) : O :=
  nuVal R a ξ+a*(prefixValue a p l+lastDegree l)

def listTop (R : Rows) (a ξ p : O) (l : List Place) : O :=
  listAnchor R a ξ p l+lhVal (logend (lastCoeff l))

theorem listTop_ge_prefix {R : Rows} (a ξ p : O) (l : List Place) :
    nuVal R a ξ+a*prefixValue a p l ≤ listTop R a ξ p l :=
  ((add_le_add_iff_left _).2 (mul_le_mul_right le_self_add _)).trans le_self_add

theorem last_cell_before_step {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ p c : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (CA : c < a)
    (m : ℕ) {d : ℕ} (DP : 0 < d) :
    nuVal R a ξ+a*(p+m)+lhVal (logend c) < nuVal R a ξ+a*shiftedExp a p d 1 := by
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have L := (lhVal_lt_kappaVal_of_lt hR ((logend_le_self _).trans_lt CA) AA).trans_eq K
  have ap := (one_lt_of_eps E).pos
  have M : (m:O)+1 < degreeFactor a d :=
    (((natCast_lt_omega0 (m+1)).trans_le (omega0_le_of_opow_self E)).trans_eq' (Nat.cast_succ m).symm).trans_le
      (degree_factor_above E DP)
  calc
    _ < nuVal R a ξ+a*(p+m)+a := (add_lt_add_iff_left _).2 L
    _ = nuVal R a ξ+a*(p+((m:O)+1)) := by rw [add_assoc,←mul_add_one,add_assoc]
    _ < _ := (add_lt_add_iff_left _).2 ((isNormal_mul_right ap).strictMono (by
      rw [shiftedExp,mul_one]
      exact (add_lt_add_iff_left _).2 M))

theorem previous_cell_bounds_next {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ p : O} {v u : Place} {l : List Place} {N : ℕ}
    (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (OK : DigitsOK a N (v::u::l)) :
    shiftCellTop R a ξ p v.degree v.coeff ≤ listTop R a ξ p (v::u::l) := by
  obtain ⟨D,_,CP,CA⟩ := OK.2 v (by simp)
  obtain ⟨U0,_,UP,UA⟩ := OK.2 u (by simp)
  let p' := shiftedExp a p v.degree v.coeff
  have B := last_cell_before_step hR (ξ:=ξ) (p:=p') AH E CA v.degree U0
  have X : shiftedExp a p' u.degree 1 ≤ prefixValue a p (v::u::l) := by
    rw [prefix_cons,prefix_cons]
    exact ((add_le_add_iff_left _).2 (mul_le_mul_right (one_le_iff_pos.2 UP) _)).trans (prefix_le_value _ _ _)
  exact B.le.trans (((add_le_add_iff_left _).2 (mul_le_mul_right X a)).trans (listTop_ge_prefix _ _ _ _))

theorem tail_words_realize {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ q : O} {N : ℕ} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (Q : ξ ≤ muVal R a)
    (QB : q∈blockJBar R a ξ)
    {v : Place} {l : List Place} (OK : DigitsOK a N (v::l)) (Tags : TagsOK R (v::l))
    {p s : O} (P : PrefixGrid a p N) (U : listTop R a ξ p (v::l) ≤ q)
    (S : s < shiftCellStart R a ξ p v.degree 1) :
    TailWords R (nuVal R a ξ) (v::l) s (listAnchor R a ξ p (v::l)) q := by
  induction l generalizing p v s with
  | nil =>
    obtain ⟨DP,DN,CP,CA⟩ := OK.2 v (by simp)
    obtain ⟨NW,WC,D,Rk,Seeds⟩ := Tags v (by simp)
    cases K : v.tags with
    | nil => exact (NW K).elim
    | cons u w =>
      rw [K] at WC Seeds
      have M : shiftCellStart R a ξ p v.degree 1 ≤ shiftCellStart R a ξ p v.degree (0+(ω:O)^u.1) :=
        (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2
          (mul_le_mul_right (one_le_iff_pos.2 ((opow_pos _ omega0_pos).trans_le le_add_self)) _)) _)
      have B : shiftCellTop R a ξ p v.degree v.coeff∈blockJBar R a ξ :=
        bar_bounds QB (le_self_add.trans le_self_add) U
      have H := shift_word_realize hR AH E DP P CA Q B (by rwa [zero_add]) (S.trans_le M) Seeds
      exact ⟨_,K.symm ▸ shift_read_extend H U,rfl,le_self_add.trans U⟩
  | cons u l IH =>
    obtain ⟨DP,DN,CP,CA⟩ := OK.2 v (by simp)
    obtain ⟨UP,UN,UC,UA⟩ := OK.2 u (by simp)
    obtain ⟨NW,WC,D,Rk,Seeds⟩ := Tags v (by simp)
    let p' := shiftedExp a p v.degree v.coeff
    have H' := shifted_prefix E DP DN P CA
    have L := (previous_cell_bounds_next hR AH E (ξ:=ξ) (p:=p) OK).trans U
    have B : shiftCellTop R a ξ p v.degree v.coeff∈blockJBar R a ξ :=
      bar_bounds QB (le_self_add.trans le_self_add) L
    have S' : shiftCellLast R a ξ p v.degree v.coeff < shiftCellStart R a ξ p' u.degree 1 :=
      le_self_add.trans_lt (last_cell_before_step hR AH E CA v.degree UP)
    have U' : listTop R a ξ p' (u::l) ≤ q := U
    have Rest := IH (digit_tail OK) (tail_tags Tags) H' U' S'
    cases K : v.tags with
    | nil => exact (NW K).elim
    | cons b w =>
      rw [K] at WC Seeds
      have M : shiftCellStart R a ξ p v.degree 1 ≤ shiftCellStart R a ξ p v.degree (0+(ω:O)^b.1) :=
        (add_le_add_iff_left _).2 (mul_le_mul_right ((add_le_add_iff_left _).2
          (mul_le_mul_right (one_le_iff_pos.2 ((opow_pos _ omega0_pos).trans_le le_add_self)) _)) _)
      have H := shift_word_realize hR AH E DP P CA Q B (by rwa [zero_add]) (S.trans_le M) Seeds
      exact ⟨_,K.symm ▸ shift_read_extend H L,Rest⟩

theorem full_words_realize {R : Rows} (hR : presents (· ≤ 2) false R)
    {a ξ q : O} {N : ℕ} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) (Q : ξ ≤ muVal R a)
    (QB : q∈blockJBar R a ξ)
    {v : Place} {l : List Place} (DT : 2 ≤ v.degree) (OK : DigitsOK a N (v::l)) (Tags : TagsOK R (v::l))
    (U : listTop R a ξ 0 (v::l) ≤ q) :
    FullWords R (v::l) (nuVal R a ξ) (listAnchor R a ξ 0 (v::l)) q := by
  obtain ⟨DP,DN,CP,CA⟩ := OK.2 v (by simp)
  obtain ⟨NW,WC,D,Rk,Seeds⟩ := Tags v (by simp)
  cases l with
  | nil =>
    cases K : v.tags with
    | nil => exact (NW K).elim
    | cons b w =>
      rw [K] at WC Seeds
      have H := initial_prefix_actual hR DT AH E CA Q QB U WC Seeds
      exact ⟨_,K.symm ▸ H,rfl,le_self_add.trans U⟩
  | cons u l =>
    have L := (previous_cell_bounds_next hR AH E (ξ:=ξ) (p:=0) OK).trans U
    obtain ⟨UP,UN,UC,UA⟩ := OK.2 u (by simp)
    let p' := shiftedExp a 0 v.degree v.coeff
    have P' := initial_prefix_grid E DT DN CP CA
    have S' : shiftCellLast R a ξ 0 v.degree v.coeff < shiftCellStart R a ξ p' u.degree 1 :=
      le_self_add.trans_lt (last_cell_before_step hR AH E CA v.degree UP)
    have Rest := tail_words_realize hR AH E Q QB (digit_tail OK) (tail_tags Tags) P'
      (show listTop R a ξ p' (u::l) ≤ q from U) S'
    cases K : v.tags with
    | nil => exact (NW K).elim
    | cons b w =>
      rw [K] at WC Seeds
      have H := initial_prefix_actual hR DT AH E CA Q QB L WC Seeds
      exact ⟨_,K.symm ▸ H,Rest⟩

#print axioms full_words_realize
end
end LogicUnity.CrossRepo.DotWilkenListPrefixRealize
