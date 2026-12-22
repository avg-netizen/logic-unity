import LogicUnity.CrossRepo.DotWilkenListPrefixRealize
import LogicUnity.CrossRepo.DotWilkenLeadingInnerMode
import LogicUnity.CrossRepo.DotWilkenDegreeExhaustCaps

namespace LogicUnity.CrossRepo.DotWilkenListTerminalMode
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold HeightStopsTerminalCaps
open DotWilkenFiniteDegreeGrid DotWilkenPolynomialGrid DotWilkenDegreeExhaustDigits
open DotWilkenShiftedDegreeRaw DotWilkenListPrefixBudget DotWilkenListPrefixRealize
open DotWilkenMixedLeadingWidth DotWilkenLeadingInnerMode DotWilkenDegreeExhaustCaps
open DotWilkenBridgeEpsilonHullOrdinalOps DotWilkenBridgePowerCapBaseChange
open DotWilkenAckermannEndpointRaw (ackExp)
open DotWilkenQuinaryVertexRead (factor_two)
open DotWilkenBridgeRelativeWallAdd RelativeKappaWallRecurrence RelativeBelowEpsilon RelativeBelowEpsilonCaps
noncomputable section
set_option maxHeartbeats 8000000

theorem list_last_digit {a : O} {N : ℕ} {l : List Place} (NE : l ≠ []) (D : DigitsOK a N l) :
    0 < lastDegree l ∧ lastDegree l ≤ N ∧ 0 < lastCoeff l ∧ lastCoeff l < a := by
  induction l with
  | nil => exact (NE rfl).elim
  | cons v l IH =>
    cases l with
    | nil => exact D.2 v List.mem_cons_self
    | cons u l => exact IH (List.cons_ne_nil _ _) (digit_tail D)

theorem list_prefix_data {a p : O} (E : IsEps a) {N : ℕ} {l : List Place}
    (NE : l ≠ []) (D : DigitsOK a N l) (P : PrefixGrid a p N) :
    PrefixGrid a (prefixValue a p l) N ∧
      GridWall a (prefixValue a p l) (a*lastDegree l+logend (lastCoeff l)) := by
  induction l generalizing p with
  | nil => exact (NE rfl).elim
  | cons v l IH =>
    obtain ⟨DP,DN,CP,CA⟩ := D.2 v List.mem_cons_self
    have P' := shifted_prefix E DP DN P CA
    cases l with
    | nil => exact ⟨P',shifted_grid_wall E DP P CP CA⟩
    | cons u l => exact IH (List.cons_ne_nil _ _) (digit_tail D) P'

theorem full_list_prefix {a : O} (E : IsEps a) {N : ℕ} {v : Place} {l : List Place}
    (H : 2 ≤ v.degree) (D : DigitsOK a N (v::l)) :
    PrefixGrid a (prefixValue a 0 (v::l)) N ∧
      GridWall a (prefixValue a 0 (v::l)) (a*lastDegree (v::l)+logend (lastCoeff (v::l))) := by
  obtain ⟨DP,DN,CP,CA⟩ := D.2 v List.mem_cons_self
  have P := DotWilkenListPrefixFirstMark.initial_prefix_grid E H DN CP CA
  cases l with
  | nil => exact ⟨P,DotWilkenListPrefixFirstMark.initial_grid_wall E DP CP CA⟩
  | cons u l => exact list_prefix_data E (l:=u::l) (List.cons_ne_nil _ _) (digit_tail D) P

theorem bump_exact (a p : O) {l : List Place} (NE : l ≠ []) :
    prefixValue a p (bumpLast l)=prefixValue a p l+degreeFactor a (lastDegree l) := by
  induction l generalizing p with
  | nil => exact (NE rfl).elim
  | cons v l IH =>
    cases l with
    | nil => simp only [bumpLast,prefix_cons,prefix_nil,lastDegree,Place.bump,shiftedExp,mul_add_one,add_assoc]
    | cons u l => exact IH _ (List.cons_ne_nil _ _)

def tailLength (l : List Place) : ℕ := lastDegree l-1
def tailLog (l : List Place) : O := logend (lastCoeff l)
def tailAdm (l : List Place) (δ : O) : O := if tailLog l=0 then 1+δ else δ
def listModeExp (a : O) (l : List Place) (δ : O) : O := prefixValue a 0 l+tailAdm l δ
def listMode (a : O) (l : List Place) (δ : O) : O := (ω:O)^listModeExp a l δ
def listGridExp (a : O) (l : List Place) (δ : O) : O := prefixValue a 0 l+(lastDegree l:O)+δ
def listGrid (a : O) (l : List Place) (δ : O) : O := a*listGridExp a l δ
def listRes (l : List Place) (δ : O) : O := widthResid (tailLog l) (tailAdm l δ)
def listCrest (R : Rows) (a : O) (l : List Place) (δ : O) : O :=
  nuVal R a (listMode a l δ)+listGrid a l δ

theorem tail_adm_lt {a : O} (E : IsEps a) {l : List Place} {δ : O} (H : δ < a) :
    tailAdm l δ < a := by
  unfold tailAdm
  split
  · exact (principal_of_eps E) (one_lt_of_eps E) H
  · exact H

theorem tail_grid_formula (a : O) {l : List Place} (P : 0 < lastDegree l) (δ : O) :
    widthIndex (prefixValue a 0 l) (tailLength l) (tailLog l) (tailAdm l δ)=listGridExp a l δ := by
  have N : (tailLength l+1:ℕ)=lastDegree l := by unfold tailLength; omega
  have C : (tailLength l:O)+1=(lastDegree l:O) := by exact_mod_cast N
  rw [widthIndex_formula,tailAdm,listGridExp]
  rcases eq_zero_or_pos (tailLog l) with Z|B
  · rw [Z,if_pos rfl,if_neg (lt_irrefl _),add_zero,←add_assoc,add_assoc (prefixValue a 0 l),C]
  · rw [if_neg B.ne',if_pos B,C]

theorem list_mode_before_bump {a : O} (E : IsEps a) {N : ℕ} {l : List Place}
    (NE : l ≠ []) (OK : DigitsOK a N l) {δ : O} (D : δ < a) :
    listMode a l δ < (ω:O)^prefixValue a 0 (bumpLast l) := by
  apply (isNormal_opow one_lt_omega0).strictMono
  rw [listModeExp,bump_exact _ _ NE]
  apply (add_lt_add_iff_left _).2
  exact (tail_adm_lt E D).trans_le (degree_factor_above E (list_last_digit NE OK).1)

theorem list_wall_data {a : O} (E : IsEps a) {N : ℕ} {v : Place} {l : List Place}
    (D : 2 ≤ v.degree) (OK : DigitsOK a N (v::l)) :
    let w := v::l
    let p := prefixValue a 0 w
    ackExp a ≤ p ∧ p < nextEps a ∧ IsSuccLimit p ∧ tailLog w < a ∧
      relativeWallIndex a (a*p)=a*(p+↑(tailLength w+1))+tailLog w := by
  obtain ⟨P,G⟩ := full_list_prefix E D OK
  obtain ⟨DP,DN,CP,CA⟩ := list_last_digit (List.cons_ne_nil _ _) OK
  have N : (tailLength (v::l)+1:ℕ)=lastDegree (v::l) := by unfold tailLength; omega
  refine ⟨P.floor,P.bounded,polynomial_base_is_limit E P.floor 0 P.aligned,
    (logend_le_self _).trans_lt CA,?_⟩
  rw [N,G.2.1,tailLog,←add_assoc,←mul_add]

theorem list_width {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (AA : a < A) (E : IsEps a) {N : ℕ} {v : Place} {l : List Place}
    (H : 2 ≤ v.degree) (OK : DigitsOK a N (v::l)) {δ : O} (D : δ < a)
    (Q : listMode a (v::l) δ < muVal R a) :
    powerCap R a (listModeExp a (v::l) δ)=a*(listGridExp a (v::l) δ+1) := by
  obtain ⟨G,P,L,B,W⟩ := list_wall_data E H OK
  rw [←tail_grid_formula _ (list_last_digit (List.cons_ne_nil _ _) OK).1]
  exact finite_cell_nonterminal hR AA E G P L _ B W _ (tail_adm_lt E D) Q

theorem list_bounds {R : Rows} (hR : presents (· ≤ 2) false R)
    {a : O} (AA : a < A) (E : IsEps a) {N : ℕ} {v : Place} {l : List Place}
    (H : 2 ≤ v.degree) (OK : DigitsOK a N (v::l)) {δ : O} (D : δ < a)
    (Q : muVal R a=listMode a (v::l) δ) :
    listGrid a (v::l) δ+listRes (v::l) δ ≤ terminalCap R a (listModeExp a (v::l) δ) ∧
      terminalCap R a (listModeExp a (v::l) δ) < a*(listGridExp a (v::l) δ+1) := by
  obtain ⟨G,P,L,B,W⟩ := list_wall_data E H OK
  rw [listGrid,←tail_grid_formula _ (list_last_digit (List.cons_ne_nil _ _) OK).1]
  exact finite_cell_terminal_bounds hR AA E G P L _ B W (tail_adm_lt E D) Q

#print axioms full_list_prefix
#print axioms list_mode_before_bump
#print axioms list_width
#print axioms list_bounds
end
end LogicUnity.CrossRepo.DotWilkenListTerminalMode

