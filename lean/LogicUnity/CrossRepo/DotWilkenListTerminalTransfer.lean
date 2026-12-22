import LogicUnity.CrossRepo.DotWilkenListTerminalRoom
import LogicUnity.CrossRepo.DotWilkenQuaternaryCubeTransfer
import LogicUnity.CrossRepo.DotWilkenBridgeRootedCover

/-!
# Uniform finite-arity terminal transfer and forward admission step

Proves uniformly for every nonempty strictly decreasing polynomial list `w = v :: l`
(`2 ≤ v.degree`, `DigitsOK a N w`, `δ < a`):
1. `linked_mul_nat`, `linked_opow_mul_const`, `linked_prefixValue`: arbitrary finite
   polynomial sums `prefixValue a 0 w` are epsilon-hull linked across any two epsilon bases
   `b < a` above all coefficients of `w`.
2. `list_linked_cut`, `list_room_diagram_copy`: uniform terminal transfer for arbitrary
   finite decreasing signed coefficient lists via `linked_room_diagram_copy`.
3. `list_room_successor_of_cofinal`: uniform forward admission step turning cofinal
   earlier hosts with room `r` into room `r + 1` at `a`.
-/

namespace LogicUnity.CrossRepo.DotWilkenListTerminalTransfer
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open AnswerCoreFirstChainThreshold HeightStopsTerminalCaps
open DotWilkenFiniteDegreeGrid DotWilkenDegreeExhaustDigits DotWilkenDegreeExhaustCaps
open DotWilkenListPrefixBudget DotWilkenListPrefixRealize
open DotWilkenListTerminalMode DotWilkenListTerminalRoom
open DotWilkenQuaternaryCubeTransfer (LinkedCut linked_room_diagram_copy)
open DotWilkenBridgeEpsilonHull hiding O
open DotWilkenBridgeEpsilonHullArithmetic DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenBridgeEpsilonHullCoverage
noncomputable section
set_option maxHeartbeats 10000000

def listCoeffMax : List Place → O
  | [] => 0
  | u :: l => max u.coeff (listCoeffMax l)

theorem listCoeffMax_lt {a : O} (AP : 0 < a) {l : List Place} (B : ∀ u ∈ l, u.coeff < a) :
    listCoeffMax l < a := by
  induction l with
  | nil => exact AP
  | cons u l IH =>
    exact max_lt (B u List.mem_cons_self) (IH fun v V => B v (List.mem_cons_of_mem _ V))

theorem coeff_le_listCoeffMax {l : List Place} {u : Place} (U : u ∈ l) :
    u.coeff ≤ listCoeffMax l := by
  induction l with
  | nil => exact (List.not_mem_nil U).elim
  | cons v l IH =>
    rcases List.mem_cons.1 U with rfl | U
    · exact le_max_left _ _
    · exact (IH U).trans (le_max_right _ _)

theorem linked_mul_nat {a b k x x' : O} (S : Setup a b k) (X : Linked a b k x x') (n : ℕ) :
    Linked a b k (x * n) (x' * n) := by
  induction n with
  | zero =>
    simpa only [Nat.cast_zero, mul_zero] using (linked_const (a := a) (b := b) S.k0)
  | succ n IH =>
    rw [Nat.cast_succ, mul_add_one, mul_add_one]
    exact linked_add S IH X

theorem linked_opow_mul_const {a b k x x' c : O} (S : Setup a b k)
    (X : Linked a b k x x') (C : c < k) :
    Linked a b k ((ω : O) ^ x * c) ((ω : O) ^ x' * c) := by
  induction c using Ordinal.lt_wf.induction with
  | h c IH =>
    rcases eq_or_ne c 0 with rfl | hc
    · simpa only [mul_zero] using (linked_const (a := a) (b := b) S.k0)
    · let e := Ordinal.log ω c
      let p := (ω : O) ^ e
      have hp_pos : 0 < p := opow_pos e omega0_pos
      have hp_le : p ≤ c := Ordinal.opow_log_le_self ω hc
      have he_lt : e < k := ((Ordinal.right_le_opow e one_lt_omega0).trans hp_le).trans_lt C
      have hlt_succ : c < p * ω := by
        simpa only [p, opow_succ] using Ordinal.lt_opow_succ_log_self one_lt_omega0 c
      have hq_lt : c / p < ω := (Ordinal.lt_mul_iff_div_lt hp_pos.ne').1 hlt_succ
      obtain ⟨n, hn⟩ := lt_omega0.1 hq_lt
      have hr_lt : c % p < c := (Ordinal.mod_lt c hp_pos.ne').trans_le hp_le
      have hdecomp : p * (n : O) + c % p = c := by
        rw [← hn]
        exact Ordinal.div_add_mod c p
      have hterm : Linked a b k ((ω : O) ^ (x + e) * (n : O)) ((ω : O) ^ (x' + e) * (n : O)) :=
        linked_mul_nat S (linked_opow S (linked_add S X (linked_const he_lt))) n
      have hrem : Linked a b k ((ω : O) ^ x * (c % p)) ((ω : O) ^ x' * (c % p)) :=
        IH (c % p) hr_lt (hr_lt.trans C)
      have hA : (ω : O) ^ x * c = (ω : O) ^ (x + e) * (n : O) + (ω : O) ^ x * (c % p) := by
        calc
          (ω : O) ^ x * c = (ω : O) ^ x * (p * (n : O) + c % p) :=
            congrArg ((ω : O) ^ x * ·) hdecomp.symm
          _ = (ω : O) ^ x * (p * (n : O)) + (ω : O) ^ x * (c % p) := mul_add _ _ _
          _ = (ω : O) ^ (x + e) * (n : O) + (ω : O) ^ x * (c % p) := by
            rw [← mul_assoc, ← opow_add]
      have hB : (ω : O) ^ x' * c = (ω : O) ^ (x' + e) * (n : O) + (ω : O) ^ x' * (c % p) := by
        calc
          (ω : O) ^ x' * c = (ω : O) ^ x' * (p * (n : O) + c % p) :=
            congrArg ((ω : O) ^ x' * ·) hdecomp.symm
          _ = (ω : O) ^ x' * (p * (n : O)) + (ω : O) ^ x' * (c % p) := mul_add _ _ _
          _ = (ω : O) ^ (x' + e) * (n : O) + (ω : O) ^ x' * (c % p) := by
            rw [← mul_assoc, ← opow_add]
      rw [hA, hB]
      exact linked_add S hterm hrem

theorem linked_prefixValue_from {a b p p' : O} (S : Setup a b b) {l : List Place}
    (HP : Linked a b b p p') (B : ∀ u ∈ l, u.coeff < b) :
    Linked a b b (prefixValue a p l) (prefixValue b p' l) := by
  induction l generalizing p p' with
  | nil => exact HP
  | cons u l IH =>
    have hcoeff : u.coeff < b := B u List.mem_cons_self
    have hmul : Linked a b b (degreeFactor a u.degree * u.coeff)
        (degreeFactor b u.degree * u.coeff) :=
      linked_opow_mul_const S (linked_mul_nat S linked_mark u.degree) hcoeff
    exact IH (linked_add S HP hmul) (fun v V => B v (List.mem_cons_of_mem _ V))

theorem linked_prefixValue {a b : O} (S : Setup a b b) {l : List Place}
    (B : ∀ u ∈ l, u.coeff < b) :
    Linked a b b (prefixValue a 0 l) (prefixValue b 0 l) :=
  linked_prefixValue_from S (linked_const S.k0) B

theorem list_grid_tail_lt {a δ : O} (E : IsEps a) (w : List Place) (D : δ < a) :
    (lastDegree w : O) + δ < a :=
  principal_of_eps E ((natCast_lt_omega0 _).trans_le (omega0_le_of_opow_self E)) D

theorem list_linked_cut {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a δ r : O} (H : ListHost N w R δ a) (W : ListRoom w R a δ r) :
    LinkedCut R a (listMode a w δ) (listOffset w a δ r) := by
  obtain ⟨v, l, rfl, DT, OK, D, AH, E, Q⟩ := H
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  exact ⟨Q, ListRoom_in_bar hR AH E K DT OK D Q W le_rfl⟩

theorem list_room_diagram_copy {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a δ r0 : O}
    (H : ListHost N w R δ a) (W : ListRoom w R a δ r0)
    (S : ∀ z < a, ∃ b, z < b ∧ b < a ∧ ListHost N w R δ b ∧ ListRoom w R b δ r0)
    (Y : Finset O) (B : ∀ y ∈ Y, a ≤ y ∧ y ≤ listCrest R a w δ + r0) :
    ∃ b < a, ∃ f : O → O, IsIsoOn R Y f ∧ ∀ y ∈ Y, kappaVal R b ≤ f y ∧ f y ≤ lhVal b := by
  have H0 := H
  obtain ⟨v, l, rfl, DT, OK, D, AH, E, Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have hN := nextEps_isEps a
  have hL := lt_nextEps a
  have hcm : listCoeffMax (v :: l) < a :=
    listCoeffMax_lt (one_lt_of_eps E).pos fun u U => (OK.2 u U).2.2.2
  have Weight : max (listCoeffMax (v :: l)) (max δ r0) < a := max_lt hcm (max_lt D W.1)
  have hF : prefixValue a 0 (v :: l) < nextEps a :=
    (list_prefix_lt_degree E OK).trans (degree_factor_lt_next E (N + 1))
  have hP : listMode a (v :: l) δ < nextEps a :=
    ((isNormal_opow one_lt_omega0).strictMono
      (principal_of_eps hN hF ((tail_adm_lt E D).trans hL))).trans_eq hN
  have hX : listOffset (v :: l) a δ r0 < nextEps a := by
    apply principal_of_eps hN _ (W.1.trans hL)
    apply (epsMult₁₉ hN).1 hL
    change prefixValue a 0 (v :: l) + (lastDegree (v :: l) : O) + δ < nextEps a
    rw [add_assoc]
    exact principal_of_eps hN hF ((list_grid_tail_lt E (v :: l) D).trans hL)
  refine linked_room_diagram_copy hR AA E K
    (fun b => listMode b (v :: l) δ) (fun b => listOffset (v :: l) b δ r0)
    (list_linked_cut hR H0 W) hP hX Weight ?_ ?_ Y
    (by intro y hy; simpa only [listOffset, listCrest, add_assoc] using B y hy)
  · intro b BA WB BE
    let SetUp : Setup a b b := ⟨E, BE, BE, BA.le, le_rfl⟩
    have hCB : ∀ u ∈ v :: l, u.coeff < b := fun u U =>
      ((coeff_le_listCoeffMax U).trans (le_max_left _ _)).trans_lt WB
    have hDB : δ < b := ((le_max_left δ r0).trans (le_max_right _ _)).trans_lt WB
    have hRB : r0 < b := ((le_max_right δ r0).trans (le_max_right _ _)).trans_lt WB
    have hGX : Linked a b b (prefixValue a 0 (v :: l)) (prefixValue b 0 (v :: l)) :=
      linked_prefixValue SetUp hCB
    refine ⟨linked_opow SetUp (linked_add SetUp hGX (linked_const (tail_adm_lt BE hDB))), ?_⟩
    change Linked a b b (a * (prefixValue a 0 (v :: l) + (lastDegree (v :: l) : O) + δ) + r0)
      (b * (prefixValue b 0 (v :: l) + (lastDegree (v :: l) : O) + δ) + r0)
    simp only [add_assoc]
    exact linked_add SetUp
      (linked_mul_mark SetUp (linked_add SetUp hGX
        (linked_const (list_grid_tail_lt BE (v :: l) hDB))))
      (linked_const hRB)
  · intro z hZ
    obtain ⟨b, Zb, BA, HB, WB⟩ := S z hZ
    have HB0 := HB
    obtain ⟨_, _, _, _, _, _, BH, BE, _⟩ := HB
    exact ⟨b, Zb, BA, BE,
      HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR BH BE,
      list_linked_cut hR HB0 WB⟩

theorem list_room_successor_of_cofinal {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a δ r : O}
    (H : ListHost N w R δ a) (S : ListRoom w R a δ r)
    (D : ∀ z < a, ∃ b, z < b ∧ b < a ∧ ListHost N w R δ b ∧ ListRoom w R b δ r) :
    ListRoom w R a δ (r + 1) := by
  have H0 := H
  obtain ⟨v, l, rfl, DT, OK, DA, AH, E, Q⟩ := H
  obtain ⟨a1, ai⟩ := admissible_epsilon E
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have lim := NativeMuFirstLevel.eps_limit E a1.pos
  refine ⟨lim.add_one_lt S.1, ?_⟩
  let top := listCrest R a (v :: l) δ + r
  have C : top + 1 < Alexander313.Carlson.coreBound :=
    HeightCoreThetaDichotomy.coreBound_isSuccLimit.add_one_lt (S.2.trans_lt (lhVal_lt_coreBound AA))
  have base := (nuVal_mem_nuSet hR a1 AA ai Q).1.1
  rw [K] at base
  have L : a ≤ top + 1 := base.trans ((le_self_add.trans le_self_add).trans le_self_add)
  have F := DotWilkenBridgeRootedCover.cover_cut_from_unanchored hR AA E K L C
    (fun Y Yb => by
      have B (x : O) (X : x ∈ Y) : a ≤ x ∧ x ≤ listCrest R a (v :: l) δ + r :=
        ⟨(Yb x X).1, Order.lt_add_one_iff.1 (Yb x X).2⟩
      obtain ⟨b, Ba, f, FI, FO⟩ := list_room_diagram_copy hR H0 S D Y B
      have lt := (lhVal_lt_kappaVal_of_lt hR Ba AA).trans_eq K
      exact ⟨f, ⟨FI.1, fun x hx y hy J => (FI.2.1 x hx y hy).1 J,
        fun x hx y hy J => (FI.2.2 x hx y hy).1 J⟩, fun x X => (FO x X).2.trans_lt lt⟩)
  have t : R 1 (kappaVal R a) (top + 1) := by rwa [K]
  rw [← add_assoc]
  exact (kappaVal_spec hR AA).2.1.2 t

#print axioms linked_opow_mul_const
#print axioms linked_prefixValue
#print axioms list_linked_cut
#print axioms list_room_diagram_copy
#print axioms list_room_successor_of_cofinal
end
end LogicUnity.CrossRepo.DotWilkenListTerminalTransfer
