import LogicUnity.CrossRepo.RoadWilkenSvoNative
import LogicUnity.CrossRepo.DotWilkenQuartExactComparison

/-!
# The repaired wall at a finite-arity Veblen value, and the list version of the residual test

`local_list`: the local value over a list of places is the list itself, the lowest degree and
the total of the last coefficient, by induction from `local_degree_all`.
`list_repaired_wall`: the wall of the repaired tracking pair at `V F (k :: rest ++ [δ]) i`.
`list_agreement_iff_residuals`: full agreement there is one equation between two sums of two
walls at smaller ordinals (the list version of `quart_agreement_iff_residuals`).
-/

namespace LogicUnity.CrossRepo.RoadWilkenSvoRepaired
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenFiniteDegreeGrid DotWilkenDegreeExhaustDigits
open DotWilkenListPrefixBudget DotWilkenListPrefixRealize
open DotWilkenListTerminalMode DotWilkenListTerminalRoom DotWilkenListOrderLocation
open DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenShiftedDegreeRaw (shiftedExp)
open DotWilkenQuartExactLocal (degreeUnit local_degree_all degree_unit_principal)
open DotWilkenMixedLeadingWidth (widthResid)
open DotWilkenBridgeFiniteBranchWallsArithmetic (finite_logend_add_one)
open DotWilkenBridgeEpsilonGridIdentity (eps_first_sector_bho_inf)
open WilkenBridgeFiniteArityVeblenMu (polyAt lastNonzero)
open WilkenInterval (finite_parameters)
open WilkenLocation (LocalValue Agreement ExactWall grid_of_cap wall_of_local finite_logend modeExp)
open WilkenBridgeBelowBHOPriorElimination (trackingPair_empty_total_lt_eps_of_le_BHO)
open Wilken2021W98RecursiveEmptyScopeKappa
open Wilken2021W22Witness hiding A
open RnTernaryVeblen (F F_normal F_pos)
open FiniteArityVeblen (V base_fixes)
open RoadWilkenSvoNative
open private local_small_grid_tail one_add_eq_modeExp from LogicUnity.CrossRepo.WilkenBridgeHigherPlaneWalls
open private empty_tracking_zero_total from LogicUnity.CrossRepo.DotWilkenBridgeOrdinaryWallLogEnd
noncomputable section
set_option maxHeartbeats 9000000

theorem prefix_head {a : O} (v : Place) (l : List Place) :
    a * prefixValue a 0 (v :: l) = degreeUnit a v.degree * v.coeff + a * prefixValue a 0 l := by
  rw [prefix_cons, shiftedExp, zero_add, ← add_zero (degreeFactor a v.degree * v.coeff),
    prefix_shift, mul_add, degreeUnit, mul_assoc]

theorem unit_mono {a : O} (E : IsEps a) {m n : ℕ} (H : m ≤ n) :
    degreeUnit a m ≤ degreeUnit a n := mul_le_mul_right (degree_factor_mono E H) a

/-- The local value over a nonempty strictly decreasing list of places. -/
theorem local_list {a x t : O} (E : IsEps a) (AH : a ≤ towerID 1) {N : ℕ} {w : List Place}
    (NE : w ≠ []) (OK : DigitsOK a N w) (X : x < degreeUnit a 1) (Z : x = 0 → t = 0)
    (T : 0 < x → LocalValue a x t) :
    LocalValue a (a * prefixValue a 0 w + x)
      (a * prefixValue a 0 w + a * (lastDegree w : O) + (trackingPair [] (tailLog w)).total + t) := by
  induction w with
  | nil => exact (NE rfl).elim
  | cons u l IH =>
    obtain ⟨UP, _, CP, CA⟩ := OK.2 u List.mem_cons_self
    cases l with
    | nil =>
      have J := local_degree_all E AH CA CP UP (X.trans_le (unit_mono E UP)) Z T
      rw [prefix_head, prefix_nil, mul_zero, add_zero]
      exact J
    | cons s l =>
      have OK' := digit_tail OK
      obtain ⟨SP, _, DP, DA⟩ := OK'.2 s List.mem_cons_self
      have Deg := (List.pairwise_cons.1 OK.1).1
      have J := IH (List.cons_ne_nil _ _) OK'
      let q := a * prefixValue a 0 (s :: l)
      have ap := (one_lt_of_eps E).pos
      have Lim := NativeMuFirstLevel.eps_limit E ap
      have QS : q = degreeUnit a s.degree * s.coeff + a * prefixValue a 0 l := prefix_head s l
      have US : 0 < degreeUnit a s.degree := mul_pos ap (degree_factor_pos a _)
      have QL : degreeUnit a s.degree ≤ q := by
        rw [QS]
        exact ((mul_one _).symm.trans_le (mul_le_mul_right (one_le_iff_pos.2 DP) _)).trans le_self_add
      have QU : q + x < degreeUnit a u.degree := by
        have P : prefixValue a 0 (s :: l) < degreeFactor a u.degree :=
          prefix_before_degree E fun z hz => ⟨Deg z hz, (OK'.2 z hz).2.2.2⟩
        have Pr : IsPrincipal (· + ·) (degreeUnit a u.degree) := by
          rw [← degree_unit_principal E]
          exact isPrincipal_add_omega0_opow _
        exact Pr ((isNormal_mul_right ap).strictMono P) (X.trans_le (unit_mono E UP))
      have QP : 0 < q + x := US.trans_le (QL.trans le_self_add)
      have K := local_degree_all E AH CA CP UP QU (fun h => (QP.ne' h).elim) (fun _ => J)
      have Abs : a * (u.degree : O) + (trackingPair [] (logend u.coeff)).total + q = q := by
        have B : a * (u.degree : O) + (trackingPair [] (logend u.coeff)).total <
            degreeUnit a s.degree :=
          (small_mul_nat_tail E (trackingPair_empty_total_lt_eps_of_le_BHO E AH _
            ((Wilken2021.logend_le_self _).trans_lt CA)) u.degree).trans_le
            (mul_le_mul_right (degree_factor_above E SP) a)
        have Pr : IsPrincipal (· + ·) (degreeUnit a s.degree) := by
          rw [← degree_unit_principal E]
          exact isPrincipal_add_omega0_opow _
        obtain ⟨y, hy⟩ := exists_add_of_le QL
        rw [hy, ← add_assoc, Pr.add_eq_right B]
      rw [prefix_head, add_assoc]
      have Out : degreeUnit a u.degree * u.coeff + a * (u.degree : O) +
          (trackingPair [] (logend u.coeff)).total +
          (q + a * (lastDegree (s :: l) : O) + (trackingPair [] (tailLog (s :: l))).total + t) =
          degreeUnit a u.degree * u.coeff + q + a * (lastDegree (u :: s :: l) : O) +
            (trackingPair [] (tailLog (u :: s :: l))).total + t := by
        calc
          _ = degreeUnit a u.degree * u.coeff + (a * (u.degree : O) +
              (trackingPair [] (logend u.coeff)).total + q) + a * (lastDegree (s :: l) : O) +
              (trackingPair [] (tailLog (s :: l))).total + t := by simp only [add_assoc]
          _ = _ := by rw [Abs]; rfl
      rw [Out] at K
      exact K

theorem listRes_formula (w : List Place) (δ : O) :
    listRes w δ = if δ = 0 then tailLog w else logend δ := by
  rcases eq_zero_or_pos δ with rfl | D
  · rw [listRes_zero, if_pos rfl]
  · rw [if_neg D.ne']
    rcases lt_or_ge δ ω with B | B
    · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 B
      by_cases Z : tailLog w = 0
      · rw [listRes, tailAdm, if_pos Z, one_add_eq_modeExp, modeExp, if_pos (natCast_lt_omega0 n),
          widthResid, if_neg (show (n : O) + 1 ≠ 0 from (lt_add_one (n : O)).bot_lt.ne'),
          finite_logend_add_one, finite_logend]
      · rw [listRes, tailAdm, if_neg Z, widthResid, if_neg D.ne']
    · rw [DotWilkenListTerminalPacket.listRes_infinite B]

theorem list_local {a δ r : O} (E : IsEps a) (H : a ≤ towerID 1) {N : ℕ} {w : List Place}
    (NE : w ≠ []) (OK : DigitsOK a N w) (D : δ < a) (R : r < a) :
    LocalValue a (a * (prefixValue a 0 w + δ) + r)
      (listGrid a w δ + (trackingPair [] (listRes w δ)).total + (trackingPair [] r).total) := by
  have ap := one_lt_of_eps E
  have Lim := NativeMuFirstLevel.eps_limit E ap.pos
  have Z0 : (trackingPair [] (logend (0 : O))).total = 0 := by
    rw [show logend (0 : O) = 0 by simp [logend], empty_tracking_zero_total]
  have X : a * δ + r < degreeUnit a 1 := by
    rw [DotWilkenQuartExactRepairedLocal.unit_one_eq E]
    have U : a * δ + r < a * (δ + 1) := by rw [mul_add_one]; exact (add_lt_add_iff_left _).2 R
    exact U.trans ((isNormal_mul_right ap.pos).strictMono (Lim.add_one_lt D))
  have Z : a * δ + r = 0 →
      a * δ + (trackingPair [] (logend δ)).total + (trackingPair [] r).total = 0 := by
    intro J
    have B := add_eq_zero_iff.1 J
    have D0 := (mul_eq_zero.1 B.1).resolve_left ap.pos.ne'
    rw [D0, B.2, mul_zero, Z0, empty_tracking_zero_total, add_zero, zero_add]
  have J := local_list E H NE OK X Z (local_small_grid_tail E H D R)
  rw [← add_assoc, ← mul_add] at J
  have G : a * prefixValue a 0 w + a * (lastDegree w : O) + a * δ = listGrid a w δ := by
    simp only [listGrid, listGridExp, mul_add]
  rw [listRes_formula]
  rcases eq_zero_or_pos δ with rfl | DP
  · rw [if_pos rfl]
    rw [mul_zero, add_zero] at G
    rw [mul_zero, Z0, zero_add, zero_add, G] at J
    exact J
  · rw [if_neg DP.ne']
    have L := trackingPair_empty_total_lt_eps_of_le_BHO E H (tailLog w)
      ((Wilken2021.logend_le_self _).trans_lt (list_last_digit NE OK).2.2.2)
    have Abs : (trackingPair [] (tailLog w)).total + a * δ = a * δ := by
      obtain ⟨z, W⟩ := exists_add_of_le (one_le_iff_pos.2 DP)
      rw [W, mul_add, mul_one, ← add_assoc, (principal_of_eps E).add_eq_right L]
    have Eq : a * prefixValue a 0 w + a * (lastDegree w : O) + (trackingPair [] (tailLog w)).total +
        (a * δ + (trackingPair [] (logend δ)).total + (trackingPair [] r).total) =
        listGrid a w δ + (trackingPair [] (logend δ)).total + (trackingPair [] r).total := by
      calc
        _ = a * prefixValue a 0 w + a * (lastDegree w : O) +
            ((trackingPair [] (tailLog w)).total + a * δ) + (trackingPair [] (logend δ)).total +
            (trackingPair [] r).total := by simp only [add_assoc]
        _ = _ := by rw [Abs, G]
    rwa [Eq] at J

theorem csPlaces_ne_nil {k : O} (KP : 0 < k) (rest : List O) : csPlaces (k :: rest) ≠ [] := by
  simp [csPlaces, KP.ne']

theorem polyAt_snoc (b : O) (cs : List O) (δ : O) :
    polyAt b (cs ++ [δ]) 0 = b * (polyAt b cs 0 + δ) := by
  induction cs with
  | nil => simp [polyAt]
  | cons c cs ih =>
    have h : ((cs ++ [δ]).length : O) + 1 = 1 + ((cs.length : O) + 1) := by
      rw [List.length_append, List.length_singleton]
      exact_mod_cast (by omega : cs.length + 1 + 1 = 1 + (cs.length + 1))
    rw [List.cons_append, WilkenBridgeFiniteArityVeblenMu.polyAt_cons,
      WilkenBridgeFiniteArityVeblenMu.polyAt_cons, ih, h, opow_add, opow_one, add_assoc,
      mul_add b (b ^ ((cs.length : O) + 1) * c), mul_assoc]

/-- The first parameter and the wall on the repaired side. -/
theorem list_repaired_wall {k δ i a : O} {rest : List O} (KP : 0 < k)
    (Ea : V F ((k :: rest) ++ [δ]) i = a) (H : a < towerID 1)
    (HC : ∀ x ∈ k :: rest, x < a) (D : δ < a) (I : i < a) :
    muBase 1 a = listMode a (csPlaces (k :: rest)) δ ∧
    (trackingPair [] a).total = fixedOps.nu [a] (muBase 1 a) + listGrid a (csPlaces (k :: rest)) δ +
      (trackingPair [] (listRes (csPlaces (k :: rest)) δ)).total +
        (trackingPair [] (logend i)).total := by
  subst Ea
  let cs := k :: rest
  let a := V F (cs ++ [δ]) i
  have E : IsEps a := base_fixes F_normal F_pos KP (rest ++ [δ]) i
  have AH : a < oneInf stdΩ := by simpa only [infOp, baseΩ_one] using eps_first_sector_bho_inf H.le
  have NE := csPlaces_ne_nil KP rest
  have OK : DigitsOK a cs.length (csPlaces cs) := csPlaces_digitsOK cs HC
  obtain ⟨⟨d, DL, M⟩, L⟩ := finite_parameters KP rest δ i AH HC D I
  have M' : muBase 1 a = listMode a (csPlaces cs) δ := by
    change muBase 1 a = (ω : O) ^ (polyAt a cs (limPart δ) +
      ((if δ < ω ∧ ¬IsSuccLimit d then (1 : ℕ) else 0) : O) + δ % ω) at M
    have Z : ((if δ < ω ∧ ¬IsSuccLimit d then (1 : ℕ) else 0) : O) =
        (if δ < ω ∧ ¬IsSuccLimit d then (1 : O) else 0) := by
      split <;> simp [*]
    rw [Z, list_exp_formula E DL] at M
    exact M
  have L' : lambdaOp stdΩ (baseΩ a) a = a * (prefixValue a 0 (csPlaces cs) + δ) + logend i := by
    change lambdaOp stdΩ (baseΩ a) a = polyAt a (cs ++ [δ]) 0 + logend i at L
    rw [L, prefixValue_csPlaces E]
    congr 1
    exact polyAt_snoc a cs δ
  have P : 1 < muBase 1 a := by
    rw [M', listMode, listModeExp]
    have h0 : 0 < prefixValue a 0 (csPlaces cs) := by
      have h : csPlaces cs = ⟨rest.length + 1, k, []⟩ :: csPlaces rest := by
        simp [cs, csPlaces, KP.ne']
      rw [h, prefix_cons, shiftedExp, zero_add]
      exact (mul_pos (degree_factor_pos a _) KP).trans_le (prefix_le_value a _ _)
    exact one_lt_opow.2 ⟨one_lt_omega0, (h0.trans_le le_self_add).ne'⟩
  refine ⟨M', ?_⟩
  change (trackingPair [] a).total = _
  rw [add_assoc, add_assoc]
  apply wall_of_local E H P
  intro s S X
  simpa only [add_assoc] using
    list_local E H.le NE OK D ((logend_le_self _).trans_lt I) s S (X.trans L')
/-- **The list version of the residual test**, for every finite number of coordinates. -/
theorem list_agreement_iff_residuals {R : Rows} (hR : presents (· ≤ 2) false R)
    {k δ i a : O} {rest : List O} (KP : 0 < k) (Hlen : 1 ≤ rest.length)
    (Ea : V F ((k :: rest) ++ [δ]) i = a) (B : a < nativeChainIndex 1)
    (HC : ∀ x ∈ k :: rest, x < a) (D : δ < a) (I : i < a) :
    Agreement R a ↔
      lhVal (listRes (csPlaces (k :: rest)) δ) + lhVal (logend i) =
        (trackingPair [] (listRes (csPlaces (k :: rest)) δ)).total +
          (trackingPair [] (logend i)).total := by
  obtain ⟨Q, U⟩ := list_native_exact hR KP Hlen Ea B.le HC D I
  obtain ⟨M, T⟩ := list_repaired_wall KP Ea (B.trans_eq HeightChainUpper.host) HC D I
  have E : IsEps a := Ea ▸ base_fixes F_normal F_pos KP (rest ++ [δ]) i
  have G := grid_of_cap hR B E (Q.trans M.symm)
  have W := G.2.2 (listMode a (csPlaces (k :: rest)) δ) Q.ge
  constructor
  · intro H
    have Y := H.2.2.2
    rw [U, T, listCrest, W, M, add_assoc _ (lhVal _), add_assoc _ (trackingPair [] _).total] at Y
    exact add_left_cancel Y
  · intro Y
    refine ⟨G.1, G.2.1, G.2.2, ?_⟩
    rw [U, T, listCrest, W, M, add_assoc _ (lhVal _), add_assoc _ (trackingPair [] _).total, Y]

theorem list_agreement_of_earlier {R : Rows} (hR : presents (· ≤ 2) false R)
    {k δ i a : O} {rest : List O} (KP : 0 < k) (Hlen : 1 ≤ rest.length)
    (Ea : V F ((k :: rest) ++ [δ]) i = a) (B : a < nativeChainIndex 1)
    (HC : ∀ x ∈ k :: rest, x < a) (D : δ < a) (I : i < a)
    (Earlier : ∀ b < a, ExactWall b) : Agreement R a :=
  (list_agreement_iff_residuals hR KP Hlen Ea B HC D I).2
    (congrArg₂ (· + ·)
      (Earlier _ (listRes_lt (Ea ▸ base_fixes F_normal F_pos KP (rest ++ [δ]) i)
        (csPlaces_ne_nil KP rest) (csPlaces_digitsOK _ HC) D))
      (Earlier _ ((logend_le_self _).trans_lt I)))

end
end LogicUnity.CrossRepo.RoadWilkenSvoRepaired
