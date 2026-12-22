import LogicUnity.CrossRepo.DotWilkenListOrderForward
import LogicUnity.CrossRepo.DotWilkenLeadOrderLocation
import LogicUnity.CrossRepo.WilkenBridgeFiniteArityNativeLower

/-!
# Uniform exact native Veblen phase location for all finite arities below SVO

Extends `DotWilkenLeadOrderLocation` (`quart_native_phase_iff`, arity 4) uniformly to
**every** finite arity `N ≥ 2` below `SVO`:
1. `csPlaces`: translates any finite coordinate list `cs : List O` into its strictly
   decreasing list of nonzero `Place` terms, with `prefixValue_csPlaces`,
   `csPlaces_digitsOK`, `lastNonzero_eq_lastCoeff`, and `list_exp_formula`.
2. `list_admitted`: forward admission from `WilkenBridgeFiniteArityNativeLower.native_finite_arity_veblen_lower`
   for every `a = V F (cs ++ [δ]) i ≤ nativeChainIndex 1`.
3. `VAt`, `V_append`, `V_append_singleton`, `V_succ_deriv`, `V_limit_mem_range`:
   uniform finite-arity Veblen derivative and limit-range identities.
4. `finite_arity_outer_readback`: uniform inductive readback
   `(ω : O) ^ polyAt a cs 0 ≤ muVal R a → a ∈ Set.range (V F (cs ++ [0]))`
   for every `cs : List O` with `2 ≤ cs.length` and `0 < cs.head`.
5. `finite_arity_native_phase_iff`: exact two-way native admission
   `ListHost cs.length (csPlaces cs) R δ a ↔ a ∈ Set.range (V F (cs ++ [δ]))`
   for every `cs` (`2 ≤ cs.length`, `0 < cs.head`), every `δ < a`, and every
   `a ≤ nativeChainIndex 1`.
6. `svoStep_native_iff`: exact native range characterization for every finite-arity
   tower `V F (1 :: List.replicate n 0)` (`n ≥ 2`).
-/

namespace LogicUnity.CrossRepo.DotWilkenListOrderLocation
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenFiniteDegreeGrid DotWilkenDegreeExhaustDigits
open DotWilkenListPrefixBudget DotWilkenListPrefixRealize
open DotWilkenListTerminalMode DotWilkenListTerminalRoom DotWilkenListOrderForward
open DotWilkenLeadOrderLocation DotWilkenLeadOrderArithmetic
open DotWilkenCubeOuterArithmetic (qLogend_zero_iff)
open DotWilkenPostLimitVertexForward (veblen_mode_next)
open DotWilkenBridgeEpsilonHullOrdinalOps
open FiniteArityVeblen (Sec V sec_props sec_zero V_normal V_pos V_zeros base_fixes)
open RnTernaryVeblen (F F_normal F_pos)
open WilkenBridgeFiniteArityVeblenMu
  (polyAt polyAt_nil polyAt_cons polyAt_add lastNonzero lastNonzero_mem)
open WilkenBridgeFiniteArityNativeLower (native_finite_arity_veblen_lower)
open LogicUnity.Lanes.AstraA6
  (mem_range_finiteVeblen_leading leadingCoordinates finiteVeblen finiteVeblen_block)
open DotWilkenShiftedDegreeRaw (shiftedExp)
open private limPart_eq_zero_of_lt_omega from LogicUnity.CrossRepo.WilkenBridgeFiniteArityVeblenMu
noncomputable section
set_option maxHeartbeats 12000000

/-! ## Part 1: Coordinate lists to `Place` lists and `polyAt` bridge -/

/-- Strictly decreasing list of nonzero `(degree, coeff)` places corresponding to `cs`. -/
def csPlaces : List O → List Place
  | [] => []
  | c :: rest =>
    if c = 0 then csPlaces rest
    else ⟨rest.length + 1, c, []⟩ :: csPlaces rest

theorem csPlaces_degree_le (cs : List O) :
    ∀ u ∈ csPlaces cs, 0 < u.degree ∧ u.degree ≤ cs.length := by
  induction cs with
  | nil => intro u hu; exact (List.not_mem_nil hu).elim
  | cons c rest ih =>
    intro u hu
    simp only [csPlaces] at hu
    split at hu
    · obtain ⟨h1, h2⟩ := ih u hu
      exact ⟨h1, h2.trans (Nat.le_succ _)⟩
    · rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨Nat.succ_pos _, le_rfl⟩
      · obtain ⟨h1, h2⟩ := ih u hu'
        exact ⟨h1, h2.trans (Nat.le_succ _)⟩

theorem csPlaces_mem_coeff (cs : List O) :
    ∀ u ∈ csPlaces cs, 0 < u.coeff ∧ u.coeff ∈ cs := by
  induction cs with
  | nil => intro u hu; exact (List.not_mem_nil hu).elim
  | cons c rest ih =>
    intro u hu
    simp only [csPlaces] at hu
    split at hu
    · obtain ⟨h1, h2⟩ := ih u hu
      exact ⟨h1, List.mem_cons_of_mem _ h2⟩
    · next hc =>
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨pos_iff_ne_zero.mpr hc, List.mem_cons_self⟩
      · obtain ⟨h1, h2⟩ := ih u hu'
        exact ⟨h1, List.mem_cons_of_mem _ h2⟩

theorem mem_csPlaces_of_mem_ne_zero {cs : List O} {x : O} (hx : x ∈ cs) (hx0 : x ≠ 0) :
    ∃ u ∈ csPlaces cs, u.coeff = x := by
  induction cs with
  | nil => exact (List.not_mem_nil hx).elim
  | cons z zs ihz =>
    simp only [csPlaces]
    rcases List.mem_cons.mp hx with rfl | hxs
    · rw [if_neg hx0]
      exact ⟨⟨zs.length + 1, x, []⟩, List.mem_cons_self, rfl⟩
    · split
      · exact ihz hxs
      · obtain ⟨u, hu, rfl⟩ := ihz hxs
        exact ⟨u, List.mem_cons_of_mem _ hu, rfl⟩

theorem csPlaces_digitsOK {a : O} (cs : List O) (H : ∀ x ∈ cs, x < a) :
    DigitsOK a cs.length (csPlaces cs) := by
  induction cs with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => (List.not_mem_nil h).elim⟩
  | cons c rest ih =>
    have hrest := ih (fun x hx => H x (List.mem_cons_of_mem _ hx))
    simp only [csPlaces]
    split
    · refine ⟨hrest.1, fun u hu => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hrest.2 u hu
      exact ⟨h1, h2.trans (Nat.le_succ _), h3, h4⟩
    · next hc =>
      refine ⟨List.pairwise_cons.mpr ⟨fun u hu => Nat.lt_succ_of_le (csPlaces_degree_le rest u hu).2, hrest.1⟩, ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨Nat.succ_pos _, le_rfl, pos_iff_ne_zero.mpr hc, H c List.mem_cons_self⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hrest.2 u hu'
        exact ⟨h1, h2.trans (Nat.le_succ _), h3, h4⟩

theorem prefixValue_csPlaces {a : O} (E : IsEps a) (cs : List O) :
    prefixValue a 0 (csPlaces cs) = polyAt a cs 0 := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [csPlaces, polyAt_cons]
    split
    · next hc => rw [hc, mul_zero, zero_add, ih]
    · rw [prefix_cons, shiftedExp, zero_add,
        ← add_zero (degreeFactor a (rest.length + 1) * c), prefix_shift, ih]
      congr 2
      rw [degreeFactor, opow_mul, E, Nat.cast_succ]

theorem lastNonzero_eq_lastCoeff {cs : List O} {c : O} (H : lastNonzero cs = some c) :
    csPlaces cs ≠ [] ∧ lastCoeff (csPlaces cs) = c := by
  induction cs with
  | nil => simp [lastNonzero] at H
  | cons x rest ih =>
    simp only [lastNonzero] at H
    cases hr : lastNonzero rest with
    | some y =>
      rw [hr] at H
      cases H
      obtain ⟨hne, hlast⟩ := ih hr
      simp only [csPlaces]
      split
      · exact ⟨hne, hlast⟩
      · cases hp : csPlaces rest with
        | nil => exact (hne hp).elim
        | cons u l =>
          refine ⟨List.cons_ne_nil _ _, ?_⟩
          simpa only [lastCoeff, hp] using hlast
    | none =>
      rw [hr] at H
      dsimp only at H
      have hnil : csPlaces rest = [] := by
        clear H ih x
        induction rest with
        | nil => rfl
        | cons z rs ihs =>
          simp only [lastNonzero] at hr
          cases hrs : lastNonzero rs with
          | some w => rw [hrs] at hr; simp at hr
          | none =>
            rw [hrs] at hr
            dsimp only at hr
            by_cases hz : z = 0
            · simp only [csPlaces, if_pos hz]; exact ihs hrs
            · rw [if_neg hz] at hr; simp at hr
      by_cases hx : x = 0
      · rw [if_pos hx] at H; simp at H
      · rw [if_neg hx] at H
        cases H
        simp only [csPlaces, if_neg hx, hnil]
        exact ⟨List.cons_ne_nil _ _, rfl⟩

theorem list_exp_formula {a δ c : O} (E : IsEps a) {cs : List O} (H : lastNonzero cs = some c) :
    polyAt a cs (limPart δ) + (if δ < ω ∧ ¬ IsSuccLimit c then (1 : O) else 0) + δ % ω =
      listModeExp a (csPlaces cs) δ := by
  have hc : 0 < c := (lastNonzero_mem H).1
  have hlc : tailLog (csPlaces cs) = logend c := by
    rw [tailLog, (lastNonzero_eq_lastCoeff H).2]
  have hpoly : polyAt a cs (limPart δ) = prefixValue a 0 (csPlaces cs) + limPart δ := by
    rw [← zero_add (limPart δ), polyAt_add, zero_add, prefixValue_csPlaces E]
  rw [hpoly, listModeExp, tailAdm, hlc]
  by_cases Z : logend c = 0
  · rw [if_pos Z]
    rcases lt_or_ge δ ω with D | D
    · rw [if_pos ⟨D, (qLogend_zero_iff hc).1 Z⟩, limPart_eq_zero_of_lt_omega D, add_zero,
        Ordinal.mod_eq_of_lt D, add_assoc]
    · have h1δ : (1 : O) + δ = δ := by
        calc (1 : O) + δ = 1 + (ω + (δ - ω)) := by rw [Ordinal.add_sub_cancel_of_le D]
          _ = (1 + ω) + (δ - ω) := by rw [add_assoc]
          _ = ω + (δ - ω) := by rw [isPrincipal_add_omega0.add_eq_right one_lt_omega0]
          _ = δ := Ordinal.add_sub_cancel_of_le D
      rw [if_neg (fun h => D.not_gt h.1), add_zero, add_assoc, limPart_add_mod, h1δ]
  · rw [if_neg Z, if_neg (fun h => Z ((qLogend_zero_iff hc).2 h.2)),
      add_zero, add_assoc, limPart_add_mod]

theorem polyAt_zeros (b : O) (m : ℕ) : polyAt b (List.replicate m 0) 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, polyAt_cons, mul_zero, zero_add, ih]

theorem polyAt_append (b : O) (pre tail : List O) (y : O) :
    polyAt b (pre ++ tail) y = polyAt b (pre ++ List.replicate tail.length 0) 0 + polyAt b tail y := by
  induction pre with
  | nil => simp [polyAt_zeros]
  | cons x pre ih =>
    simp only [List.cons_append, polyAt_cons, List.length_append, List.length_replicate, ih, add_assoc]

theorem polyAt_succ_entry (b : O) (pre : List O) (d : O) (m : ℕ) :
    polyAt b (pre ++ (d + 1) :: List.replicate m 0) 0 =
      polyAt b (pre ++ d :: List.replicate m 0) 0 + b ^ ((m : O) + 1) := by
  conv_lhs => rw [polyAt_append]
  conv_rhs => rw [polyAt_append]
  simp only [List.length_cons, List.length_replicate, polyAt_cons, polyAt_zeros, add_zero,
    mul_add_one, add_assoc]

theorem polyAt_lt_succ_entry {a : O} (E : IsEps a) (pre : List O) (d ξ : O) (m : ℕ) (X : ξ < a) :
    polyAt a (pre ++ d :: ξ :: List.replicate m 0) 0 <
      polyAt a (pre ++ (d + 1) :: List.replicate (m + 1) 0) 0 := by
  rw [polyAt_succ_entry]
  have h1 : polyAt a (pre ++ d :: ξ :: List.replicate m 0) 0 =
      polyAt a (pre ++ d :: List.replicate (m + 1) 0) 0 + a ^ ((m : O) + 1) * ξ := by
    conv_lhs => rw [polyAt_append]
    conv_rhs => rw [polyAt_append]
    simp only [List.length_cons, List.length_replicate, polyAt_cons, polyAt_zeros, add_zero,
      Nat.cast_succ, add_assoc]
  rw [h1]
  have hap : 0 < a := (one_lt_of_eps E).pos
  have hpow : 0 < a ^ ((m : O) + 1) := opow_pos _ hap
  have hlt : a ^ ((m : O) + 1) * ξ < a ^ (((m + 1 : ℕ) : O) + 1) := by
    calc
      a ^ ((m : O) + 1) * ξ < a ^ ((m : O) + 1) * a := (isNormal_mul_right hpow).strictMono X
      _ = a ^ (((m : O) + 1) + 1) := (opow_add_one _ _).symm
      _ = a ^ (((m + 1 : ℕ) : O) + 1) := by rw [Nat.cast_succ]
  exact (add_lt_add_iff_left _).2 hlt

theorem polyAt_mono_entry (b : O) (pre : List O) {d c : O} (H : d ≤ c) (m : ℕ) :
    polyAt b (pre ++ d :: List.replicate m 0) 0 ≤
      polyAt b (pre ++ c :: List.replicate m 0) 0 := by
  conv_lhs => rw [polyAt_append]
  conv_rhs => rw [polyAt_append]
  simp only [List.length_cons, List.length_replicate, polyAt_cons, polyAt_zeros, add_zero]
  exact (add_le_add_iff_left _).2 (mul_le_mul_right H _)

/-! ## Part 2: Uniform finite-arity Veblen `VAt` identities -/

/-- Base function obtained after consuming prefix `pre` with `m` remaining coordinates. -/
def VAt (g : O → O) : List O → ℕ → O → O
  | [], _ => g
  | c :: rest, m => VAt (Sec (rest.length + m) g c) rest m

theorem VAt_props {g : O → O} (hn : IsNormal g) (hp : 0 < g 0) (pre : List O) (m : ℕ) :
    IsNormal (VAt g pre m) ∧ 0 < VAt g pre m 0 := by
  induction pre generalizing g with
  | nil => exact ⟨hn, hp⟩
  | cons c rest ih =>
    have hs := sec_props (rest.length + m) hn hp c
    exact ih hs.1 hs.2.1

theorem V_append {g : O → O} (pre tail : List O) :
    V g (pre ++ tail) = V (VAt g pre tail.length) tail := by
  induction pre generalizing g with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.cons_append, V, List.length_append, VAt]
    exact ih

theorem V_append_zeros {g : O → O} (hn : IsNormal g) (hp : 0 < g 0) (pre : List O) (m : ℕ) :
    V g (pre ++ List.replicate m 0) = VAt g pre m := by
  rw [V_append, List.length_replicate]
  have hp' := VAt_props hn hp pre m
  exact V_zeros hp'.1 hp'.2 m

theorem V_append_singleton {g : O → O} (hn : IsNormal g) (hp : 0 < g 0) (cs : List O) (δ : O) :
    V g (cs ++ [δ]) = veblenWith (V g (cs ++ [0])) δ := by
  rw [V_append, V_append]
  simp only [List.length_singleton]
  have hp' := VAt_props hn hp cs 1
  change Sec 0 (VAt g cs 1) δ = veblenWith (Sec 0 (VAt g cs 1) 0) δ
  rw [sec_zero 0 hp'.1 hp'.2]
  rfl

theorem V_append_single_zeros {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    (pre : List O) (c : O) (m : ℕ) :
    V g (pre ++ c :: List.replicate m 0) = Sec m (VAt g pre (m + 1)) c := by
  rw [V_append, show (c :: List.replicate m 0).length = m + 1 from by simp]
  change V (Sec (List.replicate m 0).length (VAt g pre (m + 1)) c) (List.replicate m 0) = _
  rw [List.length_replicate]
  have hp' := VAt_props hn hp pre (m + 1)
  have hs := sec_props m hp'.1 hp'.2 c
  exact V_zeros hs.1 hs.2.1 m

theorem V_append_pair_zeros {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    (pre : List O) (c ξ : O) (m : ℕ) :
    V g (pre ++ c :: ξ :: List.replicate m 0) =
      Sec m (Sec (m + 1) (VAt g pre (m + 2)) c) ξ := by
  rw [V_append, show (c :: ξ :: List.replicate m 0).length = m + 2 from by simp]
  change V (Sec (List.replicate m 0).length
    (Sec (ξ :: List.replicate m 0).length (VAt g pre (m + 2)) c) ξ) (List.replicate m 0) = _
  simp only [List.length_cons, List.length_replicate]
  have hp' := VAt_props hn hp pre (m + 2)
  have hs1 := sec_props (m + 1) hp'.1 hp'.2 c
  have hs2 := sec_props m hs1.1 hs1.2.1 ξ
  exact V_zeros hs2.1 hs2.2.1 m

theorem V_succ_deriv {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    (pre : List O) (c : O) (m : ℕ) :
    V g (pre ++ (c + 1) :: List.replicate (m + 1) 0) =
      deriv (fun ξ => V g (pre ++ c :: ξ :: List.replicate m 0) 0) := by
  rw [V_append_single_zeros hn hp pre (c + 1) (m + 1)]
  have hp' := VAt_props hn hp pre (m + 2)
  rw [RnSmallVeblenOrdinal.sec_succ_eq m hp'.1 hp'.2 c]
  congr 1
  funext ξ
  rw [V_append_pair_zeros hn hp pre c ξ m]

theorem V_limit_mem_range {g : O → O} (hn : IsNormal g) (hp : 0 < g 0)
    (pre : List O) {c : O} (hc : IsSuccLimit c) (m : ℕ) (a : O) :
    a ∈ Set.range (V g (pre ++ c :: List.replicate (m + 1) 0)) ↔
      ∀ d < c, a ∈ Set.range (V g (pre ++ (d + 1) :: List.replicate (m + 1) 0)) := by
  have hp' := VAt_props hn hp pre (m + 2)
  rw [V_append_single_zeros hn hp pre c (m + 1), Sec,
    mem_range_finiteVeblen_leading m hp'.1 hp'.2 hc.pos.ne']
  constructor
  · intro h d hd
    rw [V_succ_deriv hn hp pre d m]
    have hdiag : IsNormal (fun ξ => V g (pre ++ d :: ξ :: List.replicate m 0) 0) := by
      have hn' := RnSmallVeblenOrdinal.sec_diag_normal m
        (sec_props (m + 1) hp'.1 hp'.2 d).1 (sec_props (m + 1) hp'.1 hp'.2 d).2.1
      simpa only [V_append_pair_zeros hn hp pre d _ m] using hn'
    rw [mem_range_deriv hdiag, V_append_pair_zeros hn hp pre d a m]
    simpa only [Sec, finiteVeblen_block m (VAt g pre (m + 2)) d (leadingCoordinates m a)] using h d hd
  · intro h d hd
    have h1 := h d hd
    rw [V_succ_deriv hn hp pre d m] at h1
    have hdiag : IsNormal (fun ξ => V g (pre ++ d :: ξ :: List.replicate m 0) 0) := by
      have hn' := RnSmallVeblenOrdinal.sec_diag_normal m
        (sec_props (m + 1) hp'.1 hp'.2 d).1 (sec_props (m + 1) hp'.1 hp'.2 d).2.1
      simpa only [V_append_pair_zeros hn hp pre d _ m] using hn'
    rw [mem_range_deriv hdiag, V_append_pair_zeros hn hp pre d a m] at h1
    simpa only [Sec, finiteVeblen_block m (VAt g pre (m + 2)) d (leadingCoordinates m a)] using h1

/-! ## Part 3: Forward admission from `native_finite_arity_veblen_lower` -/

theorem list_admitted {R : Rows} (hR : presents (· ≤ 2) false R)
    {k : O} {rest : List O} {δ i : O} (KP : 0 < k) (Hlen : 1 ≤ rest.length)
    (H : V F ((k :: rest) ++ [δ]) i ≤ nativeChainIndex 1)
    (HC : ∀ x ∈ k :: rest, x < V F ((k :: rest) ++ [δ]) i)
    (HD : δ < V F ((k :: rest) ++ [δ]) i) :
    ListHost (k :: rest).length (csPlaces (k :: rest)) R δ (V F ((k :: rest) ++ [δ]) i) := by
  let cs := k :: rest
  let a := V F (cs ++ [δ]) i
  have E : IsEps a := base_fixes F_normal F_pos KP (rest ++ [δ]) i
  obtain ⟨c, hc, _, _⟩ := WilkenBridgeFiniteArityVeblenMu.lastNonzero_eq_some_of_head_pos KP rest
  have hlow := native_finite_arity_veblen_lower hR cs δ i hc HC HD H
  change (ω : O) ^ (polyAt a cs (limPart δ) +
    (if δ < ω ∧ ¬ IsSuccLimit c then (1 : O) else 0) + δ % ω) ≤ muVal R a at hlow
  rw [list_exp_formula E hc] at hlow
  refine ⟨⟨rest.length + 1, k, []⟩, csPlaces rest, by simp [csPlaces, KP.ne'],
    Nat.succ_le_succ Hlen, ?_, HD, H, E, ?_⟩
  · simpa [cs, csPlaces, KP.ne'] using csPlaces_digitsOK cs HC
  · simpa [a, cs, csPlaces, KP.ne', listMode] using hlow

/-! ## Part 4: Uniform inductive outer readback & exact two-way finite-arity location -/

/-- Base case `length = 2` (`cs = [k, c]` with `0 < k`) directly from `DotWilkenLeadOrderLocation`. -/
theorem outer_readback_len_two {R : Rows} (hR : presents (· ≤ 2) false R)
    {k c a : O} (KP : 0 < k) (AH : a ≤ nativeChainIndex 1) (E : IsEps a)
    (HK : k < a) (HC : c < a) (Q : (ω : O) ^ polyAt a [k, c] 0 ≤ muVal R a) :
    a ∈ Set.range (V F [k, c, 0]) := by
  have hV : V F [k, c, 0] = quartOuter k c := by
    change V F ([k, c] ++ List.replicate 1 0) = _
    rw [V_append_zeros F_normal F_pos]
    change VAt F [k, c] 1 = Sec 1 (Sec 2 F k) c
    simp only [VAt, List.length_singleton, List.length_nil, zero_add]
  have hpoly : polyAt a [k, c] 0 = DotWilkenMixedLeadingGeometry.mixExp a k c := by
    simpa only [add_zero] using quart_poly a k c 0
  rw [hV]
  rw [hpoly] at Q
  rcases lt_or_ge k 2 with hlt | hge
  · have hk1 : k = 1 := by
      have hle : (1 : O) ≤ k := one_le_iff_pos.mpr KP
      have hlt' : k < 1 + 1 := by simpa only [one_add_one_eq_two] using hlt
      exact le_antisymm (Order.lt_add_one_iff.mp hlt') hle
    subst hk1
    exact one_outer_readback hR AH E HC Q
  · exact quart_outer_readback hR k (quart_head_readback hR k) c a ⟨hge, HK, HC, AH, E, Q⟩

/-- **Uniform tail-filling step:** given readback at `pre ++ replicate m 0` (whenever `pre` has
positive head and `pre.length + m ≥ 2`), discharges every `tail` of length `m`. -/
theorem outer_readback_fill {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ m : ℕ, ∀ pre : List O,
      (∀ x, pre = x :: pre.tail → 0 < x) → pre ≠ [] → 2 ≤ pre.length + m →
      (∀ a ≤ nativeChainIndex 1, IsEps a → (∀ x ∈ pre, x < a) →
        (ω : O) ^ polyAt a (pre ++ List.replicate m 0) 0 ≤ muVal R a →
        a ∈ Set.range (V F (pre ++ List.replicate (m + 1) 0))) →
      ∀ tail : List O, tail.length = m →
        ∀ a ≤ nativeChainIndex 1, IsEps a → (∀ x ∈ pre ++ tail, x < a) →
          (ω : O) ^ polyAt a (pre ++ tail) 0 ≤ muVal R a →
          a ∈ Set.range (V F (pre ++ tail ++ [0])) := by
  intro m
  induction m with
  | zero =>
    intro pre _ _ _ hbase tail hlen a ah heps hlt hmu
    cases tail with
    | nil =>
      simpa only [List.append_nil, List.replicate_zero, zero_add, List.replicate_one] using
        hbase a ah heps (by simpa only [List.append_nil] using hlt)
          (by simpa only [List.append_nil, List.replicate_zero] using hmu)
    | cons _ _ => simp at hlen
  | succ m ihm =>
    intro pre hpos hne hlen2 hbase tail hlen
    cases tail with
    | nil => simp at hlen
    | cons c rest =>
      have hrest_len : rest.length = m := by simpa using hlen
      have hstep : ∀ d : O, ∀ a ≤ nativeChainIndex 1, IsEps a →
          (∀ x ∈ pre ++ [d], x < a) →
          (ω : O) ^ polyAt a (pre ++ d :: List.replicate m 0) 0 ≤ muVal R a →
          a ∈ Set.range (V F (pre ++ d :: List.replicate (m + 1) 0)) := by
        intro d
        induction d using Ordinal.lt_wf.induction with
        | h d ihd =>
          intro a ah heps hlt hmu
          have hpre_lt : ∀ x ∈ pre, x < a := fun x hx => hlt x (List.mem_append_left _ hx)
          have hd_lt : d < a := hlt d (List.mem_append_right _ List.mem_cons_self)
          rcases Ordinal.zero_or_succ_or_isSuccLimit d with rfl | ⟨d₀, rfl⟩ | hlim
          · simpa only [List.replicate_succ] using hbase a ah heps hpre_lt hmu
          · rw [Order.succ_eq_add_one] at hd_lt hmu ⊢
            have hd₀_lt : d₀ < a := (lt_add_one d₀).trans hd_lt
            have hpre_d₀_lt : ∀ x ∈ pre ++ [d₀], x < a := by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hpre_lt x hx
              · rw [List.mem_singleton.mp hx]; exact hd₀_lt
            have hbase_d₀ : ∀ b ≤ nativeChainIndex 1, IsEps b → (∀ x ∈ pre ++ [d₀], x < b) →
                (ω : O) ^ polyAt b ((pre ++ [d₀]) ++ List.replicate m 0) 0 ≤ muVal R b →
                b ∈ Set.range (V F ((pre ++ [d₀]) ++ List.replicate (m + 1) 0)) := by
              intro b bh beps bpre bmu
              simpa only [List.append_assoc, List.singleton_append] using
                ihd d₀ (lt_add_one d₀) b bh beps bpre
                  (by simpa only [List.append_assoc, List.singleton_append] using bmu)
            cases m with
            | zero =>
              -- Rightmost coordinate: use `list_arithmetic_forward_of_terms`!
              let cs₀ := pre ++ [d₀]
              have hcs₀_len : 2 ≤ cs₀.length := by simpa [cs₀] using hlen2
              cases pre with
              | nil => exact (hne rfl).elim
              | cons k pre' =>
                have hk : 0 < k := hpos k rfl
                have hcs₀_ne : 1 ≤ (pre' ++ [d₀]).length := by
                  simp only [List.length_append, List.length_singleton]; omega
                have hcs₀_lt_A : ∀ u ∈ csPlaces cs₀, 0 < u.coeff ∧ u.coeff < A := by
                  intro u hu
                  obtain ⟨hu0, hum⟩ := csPlaces_mem_coeff cs₀ u hu
                  exact ⟨hu0, (hpre_d₀_lt u.coeff hum).trans (ah.trans_lt (nativeChainIndex_lt_A 1))⟩
                have hnorm : IsNormal (V F (cs₀ ++ [0])) :=
                  V_normal F_normal F_pos (cs₀ ++ [0])
                have hposV : 0 < V F (cs₀ ++ [0]) 0 :=
                  V_pos F_normal F_pos (cs₀ ++ [0]) 0
                have hfwd : ∀ δ < a, a ∈ Set.range (veblenWith (V F (cs₀ ++ [0])) δ) := by
                  intro δ hδ
                  apply list_arithmetic_forward_of_terms (N := cs₀.length) hR hcs₀_lt_A
                    (nativeChainIndex_lt_A 1) hnorm (by
                      intro b bh hb
                      obtain ⟨v₀, l₀, heq, _, hok, bh', beps', hbmu⟩ :=
                        (list_base_iff hR).mp hb
                      have hbt : ∀ x ∈ cs₀, x < b := by
                        intro x hx
                        rcases eq_or_ne x 0 with rfl | hx0
                        · exact (one_lt_of_eps beps').pos
                        · obtain ⟨u, hu, rfl⟩ := mem_csPlaces_of_mem_ne_zero hx hx0
                          rw [← heq] at hok
                          exact (hok.2 u hu).2.2.2
                      apply hbase_d₀ b bh' beps' hbt
                      rw [← heq, prefixValue_csPlaces beps'] at hbmu
                      simpa only [List.append_nil, List.replicate_zero] using hbmu)
                    δ a ah
                  have hlt_exp : listModeExp a (csPlaces cs₀) δ < polyAt a (k :: pre' ++ [d₀ + 1]) 0 := by
                    rw [listModeExp, prefixValue_csPlaces heps]
                    have hsucc := polyAt_succ_entry a (k :: pre') d₀ 0
                    simp only [List.replicate_zero, Nat.cast_zero, zero_add, opow_one] at hsucc
                    rw [hsucc]
                    exact (add_lt_add_iff_left _).2 (tail_adm_lt heps hδ)
                  have hmu_lt : listMode a (csPlaces cs₀) δ ≤ muVal R a :=
                    ((isNormal_opow one_lt_omega0).strictMono hlt_exp).le.trans hmu
                  refine ⟨⟨(pre' ++ [d₀]).length + 1, k, []⟩, csPlaces (pre' ++ [d₀]),
                    by simp [cs₀, csPlaces, hk.ne'], Nat.succ_le_succ hcs₀_ne, ?_, hδ, ah, heps, ?_⟩
                  · simpa [cs₀, csPlaces, hk.ne'] using csPlaces_digitsOK cs₀ hpre_d₀_lt
                  · simpa [cs₀, csPlaces, hk.ne'] using hmu_lt
                have hfix : a ∈ Set.range (veblenWith (V F (cs₀ ++ [0])) a) := by
                  apply (mem_range_veblenWith hnorm (one_lt_of_eps heps).pos.ne').2
                  intro δ hδ
                  have hδ1 := (NativeMuFirstLevel.eps_limit heps (one_lt_of_eps heps).pos).add_one_lt hδ
                  exact (veblen_mode_next hnorm δ a).1 (hfwd (δ + 1) hδ1)
                obtain ⟨i, hi⟩ := hfix
                have hN0 := isNormal_veblenWith_zero hnorm hposV
                have hP : veblenWith (V F (cs₀ ++ [0])) a 0 = a :=
                  (((isNormal_veblenWith hnorm a).monotone zero_le).trans_eq hi).antisymm
                    (hN0.strictMono.id_le a)
                rw [show (k :: pre') ++ (d₀ + 1) :: List.replicate 1 0 =
                    (k :: pre') ++ (d₀ + 1) :: List.replicate (0 + 1) 0 from rfl,
                  V_succ_deriv F_normal F_pos (k :: pre') d₀ 0]
                have hfun : (fun ξ => V F ((k :: pre') ++ d₀ :: ξ :: List.replicate 0 0) 0) =
                    (fun ξ => veblenWith (V F (cs₀ ++ [0])) ξ 0) := by
                  funext ξ
                  have heq : (k :: pre') ++ d₀ :: ξ :: List.replicate 0 0 = cs₀ ++ [ξ] := by
                    simp [cs₀]
                  rw [heq, V_append_singleton F_normal F_pos]
                rw [hfun, mem_range_deriv hN0]
                exact hP
            | succ m' =>
              -- Interior coordinate: use `ihm` on `pre ++ [d₀]`!
              have hpre'_ne : pre ++ [d₀] ≠ [] := by simp
              have hpre'_pos : ∀ x, pre ++ [d₀] = x :: (pre ++ [d₀]).tail → 0 < x := by
                cases pre with
                | nil => exact (hne rfl).elim
                | cons k pre' =>
                  intro x hx
                  injection hx with hkx _
                  subst hkx
                  exact hpos k rfl
              have hpre'_len : 2 ≤ (pre ++ [d₀]).length + (m' + 1) := by
                simp only [List.length_append, List.length_singleton]; omega
              have hF : ∀ ξ < a, V F (pre ++ d₀ :: ξ :: List.replicate (m' + 1) 0) 0 ≤ a := by
                intro ξ hξ
                have hξ_lt : ∀ x ∈ (pre ++ [d₀]) ++ (ξ :: List.replicate m' 0), x < a := by
                  intro x hx
                  rcases List.mem_append.mp hx with hx | hx
                  · exact hpre_d₀_lt x hx
                  · rcases List.mem_cons.mp hx with rfl | hx
                    · exact hξ
                    · rw [List.eq_of_mem_replicate hx]; exact (one_lt_of_eps heps).pos
                have hmu' : (ω : O) ^ polyAt a ((pre ++ [d₀]) ++ ξ :: List.replicate m' 0) 0 ≤ muVal R a := by
                  have hltp := polyAt_lt_succ_entry heps pre d₀ ξ m' hξ
                  have heq : (pre ++ [d₀]) ++ ξ :: List.replicate m' 0 =
                      pre ++ d₀ :: ξ :: List.replicate m' 0 := by simp
                  rw [heq]
                  exact ((isNormal_opow one_lt_omega0).strictMono hltp).le.trans hmu
                have hmem := ihm (pre ++ [d₀]) hpre'_pos hpre'_ne hpre'_len hbase_d₀
                  (ξ :: List.replicate m' 0) (by simp) a ah heps hξ_lt hmu'
                obtain ⟨i, hi⟩ := hmem
                have hlist : (pre ++ [d₀]) ++ (ξ :: List.replicate m' 0) ++ [0] =
                    pre ++ d₀ :: ξ :: List.replicate (m' + 1) 0 := by
                  simp [List.replicate_succ']
                rw [hlist] at hi
                have hle0 := ((V_normal F_normal F_pos _).monotone zero_le).trans_eq hi
                exact hle0
              rw [V_succ_deriv F_normal F_pos pre d₀ (m' + 1)]
              have hp' := VAt_props F_normal F_pos pre (m' + 3)
              have hdiag : IsNormal (fun ξ => V F (pre ++ d₀ :: ξ :: List.replicate (m' + 1) 0) 0) := by
                have hn' := RnSmallVeblenOrdinal.sec_diag_normal (m' + 1)
                  (sec_props (m' + 2) hp'.1 hp'.2 d₀).1 (sec_props (m' + 2) hp'.1 hp'.2 d₀).2.1
                simpa only [V_append_pair_zeros F_normal F_pos pre d₀ _ (m' + 1)] using hn'
              rw [mem_range_deriv hdiag]
              have hsup : V F (pre ++ d₀ :: a :: List.replicate (m' + 1) 0) 0 ≤ a := by
                rw [hdiag.apply_of_isSuccLimit (NativeMuFirstLevel.eps_limit heps (one_lt_of_eps heps).pos)]
                exact Ordinal.iSup_le fun ξ => hF ξ.1 ξ.2
              exact hsup.antisymm (hdiag.strictMono.id_le a)
          · -- Limit coordinate `d`:
            rw [V_limit_mem_range F_normal F_pos pre hlim m a]
            intro d₀ hd₀
            have hd1 := hlim.add_one_lt hd₀
            have hlt1 : ∀ x ∈ pre ++ [d₀ + 1], x < a := by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hpre_lt x hx
              · rw [List.mem_singleton.mp hx]; exact hd1.trans hd_lt
            have hmu1 : (ω : O) ^ polyAt a (pre ++ (d₀ + 1) :: List.replicate m 0) 0 ≤ muVal R a :=
              ((isNormal_opow one_lt_omega0).monotone (polyAt_mono_entry a pre hd1.le m)).trans hmu
            exact ihd (d₀ + 1) hd1 a ah heps hlt1 hmu1
      -- Now finish `c :: rest` by applying `ihm` to `pre ++ [c]` and `rest`!
      intro a ah heps hlt hmu
      have hpre'_ne : pre ++ [c] ≠ [] := by simp
      have hpre'_pos : ∀ x, pre ++ [c] = x :: (pre ++ [c]).tail → 0 < x := by
        cases pre with
        | nil => exact (hne rfl).elim
        | cons k pre' =>
          intro x hx
          injection hx with hkx _
          subst hkx
          exact hpos k rfl
      have hpre'_len : 2 ≤ (pre ++ [c]).length + m := by
        simp only [List.length_append, List.length_singleton]; omega
      have hbase' : ∀ b ≤ nativeChainIndex 1, IsEps b → (∀ x ∈ pre ++ [c], x < b) →
          (ω : O) ^ polyAt b ((pre ++ [c]) ++ List.replicate m 0) 0 ≤ muVal R b →
          b ∈ Set.range (V F ((pre ++ [c]) ++ List.replicate (m + 1) 0)) := by
        intro b bh beps bpre bmu
        simpa only [List.append_assoc, List.singleton_append] using
          hstep c b bh beps bpre (by simpa only [List.append_assoc, List.singleton_append] using bmu)
      have hres := ihm (pre ++ [c]) hpre'_pos hpre'_ne hpre'_len hbase' rest hrest_len a ah heps
        (by simpa only [List.append_assoc, List.singleton_append] using hlt)
        (by simpa only [List.append_assoc, List.singleton_append] using hmu)
      simpa only [List.append_assoc, List.singleton_append] using hres

/-- **Uniform all-finite-arity outer readback:** for EVERY coordinate list `cs` of length `N ≥ 2`
with positive head `0 < cs.head`, `(ω : O) ^ polyAt a cs 0 ≤ muVal R a` implies
`a ∈ Set.range (V F (cs ++ [0]))`. -/
theorem finite_arity_outer_readback {R : Rows} (hR : presents (· ≤ 2) false R) :
    ∀ n : ℕ, 2 ≤ n → ∀ cs : List O, cs.length = n →
      (∀ k, cs = k :: cs.tail → 0 < k) →
      ∀ a ≤ nativeChainIndex 1, IsEps a → (∀ x ∈ cs, x < a) →
        (ω : O) ^ polyAt a cs 0 ≤ muVal R a →
        a ∈ Set.range (V F (cs ++ [0])) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ihn =>
    intro hn2
    cases n with
    | zero => omega
    | succ m =>
      -- Here length is `m + 2` (`m = 0` is length 2, `m ≥ 1` is length ≥ 3).
      cases m with
      | zero =>
        intro cs hlen hhead a ah heps hlt hmu
        cases cs with
        | nil => simp at hlen
        | cons k rest =>
          cases rest with
          | nil => simp at hlen
          | cons c rest' =>
            cases rest' with
            | nil =>
              exact outer_readback_len_two hR (hhead k rfl) ah heps
                (hlt k List.mem_cons_self)
                (hlt c (List.mem_cons_of_mem _ List.mem_cons_self)) hmu
            | cons _ _ => simp at hlen
      | succ m' =>
        -- Length is `m' + 3 ≥ 3`. First prove for `k :: replicate (m' + 2) 0` by induction on `k`!
        have hhead_tower : ∀ k : O, 0 < k →
            ∀ a ≤ nativeChainIndex 1, IsEps a → k < a →
              (ω : O) ^ polyAt a (k :: List.replicate (m' + 2) 0) 0 ≤ muVal R a →
              a ∈ Set.range (V F (k :: List.replicate (m' + 3) 0)) := by
          intro k
          induction k using Ordinal.lt_wf.induction with
          | h k ihk =>
            intro hk a ah heps hka hmu
            rcases Ordinal.zero_or_succ_or_isSuccLimit k with rfl | ⟨d, rfl⟩ | hlim
            · exact (lt_irrefl _ hk).elim
            · rw [Order.succ_eq_add_one] at hka hmu ⊢
              rcases eq_zero_or_pos d with rfl | hdpos
              · -- `k = 1`: `[1, 0, ..., 0]` drops one arity via `ihn`!
                rw [zero_add] at hmu ⊢
                have hF : ∀ ξ < a, V F (0 :: ξ :: List.replicate (m' + 2) 0) 0 ≤ a := by
                  intro ξ hξ
                  rcases eq_zero_or_pos ξ with rfl | hξpos
                  · have h0 : V F (0 :: 0 :: List.replicate (m' + 2) 0) = F := by
                      simpa only [List.replicate_succ] using V_zeros F_normal F_pos (m' + 4)
                    rw [h0]
                    simpa [F] using (one_lt_of_eps heps).le
                  · have hdrop : V F (0 :: ξ :: List.replicate (m' + 2) 0) =
                        V F (ξ :: List.replicate (m' + 2) 0) := by
                      rw [V, sec_zero _ F_normal F_pos]
                    rw [hdrop]
                    have hlt_short : ∀ x ∈ ξ :: List.replicate (m' + 1) 0, x < a := by
                      intro x hx
                      rcases List.mem_cons.mp hx with rfl | hx
                      · exact hξ
                      · rw [List.eq_of_mem_replicate hx]; exact (one_lt_of_eps heps).pos
                    have hmu_short : (ω : O) ^ polyAt a (ξ :: List.replicate (m' + 1) 0) 0 ≤ muVal R a := by
                      have hltp := polyAt_lt_succ_entry heps [] 0 ξ (m' + 1) hξ
                      simp only [List.nil_append, zero_add, polyAt_cons, mul_zero] at hltp
                      exact ((isNormal_opow one_lt_omega0).strictMono hltp).le.trans hmu
                    have hmem := ihn (by omega) (ξ :: List.replicate (m' + 1) 0) (by simp)
                      (fun x hx => by injection hx with hxe _; exact hxe ▸ hξpos)
                      a ah heps hlt_short hmu_short
                    have hlist : (ξ :: List.replicate (m' + 1) 0) ++ [0] =
                        ξ :: List.replicate (m' + 2) 0 := by simp [List.replicate_succ']
                    rw [hlist] at hmem
                    obtain ⟨i, hi⟩ := hmem
                    exact ((V_normal F_normal F_pos _).monotone zero_le).trans_eq hi
                have hderiv := V_succ_deriv F_normal F_pos [] 0 (m' + 2)
                simp only [List.nil_append, zero_add] at hderiv
                rw [hderiv]
                have hp' := VAt_props F_normal F_pos [] (m' + 4)
                have hdiag : IsNormal (fun ξ => V F (0 :: ξ :: List.replicate (m' + 2) 0) 0) := by
                  have hn' := RnSmallVeblenOrdinal.sec_diag_normal (m' + 2)
                    (sec_props (m' + 3) hp'.1 hp'.2 0).1 (sec_props (m' + 3) hp'.1 hp'.2 0).2.1
                  have hEq : (fun ξ => V F (0 :: ξ :: List.replicate (m' + 2) 0) 0) =
                      (fun ξ => Sec (m' + 2) (Sec (m' + 3) (VAt F [] (m' + 4)) 0) ξ 0) := by
                    funext ξ
                    simpa only [List.nil_append] using
                      congrArg (· 0) (V_append_pair_zeros F_normal F_pos [] 0 ξ (m' + 2))
                  rw [hEq]; exact hn'
                rw [mem_range_deriv hdiag]
                have hsup : V F (0 :: a :: List.replicate (m' + 2) 0) 0 ≤ a := by
                  rw [hdiag.apply_of_isSuccLimit (NativeMuFirstLevel.eps_limit heps (one_lt_of_eps heps).pos)]
                  exact Ordinal.iSup_le fun ξ => hF ξ.1 ξ.2
                exact hsup.antisymm (hdiag.strictMono.id_le a)
              · -- `d > 0`: use `outer_readback_fill` on `pre := [d]`!
                have hbase_d : ∀ b ≤ nativeChainIndex 1, IsEps b → (∀ x ∈ [d], x < b) →
                    (ω : O) ^ polyAt b ([d] ++ List.replicate (m' + 2) 0) 0 ≤ muVal R b →
                    b ∈ Set.range (V F ([d] ++ List.replicate (m' + 3) 0)) := by
                  intro b bh beps bpre bmu
                  exact ihk d (lt_add_one d) hdpos b bh beps (bpre d List.mem_cons_self) bmu
                have hF : ∀ ξ < a, V F (d :: ξ :: List.replicate (m' + 2) 0) 0 ≤ a := by
                  intro ξ hξ
                  have hd_lt : d < a := (lt_add_one d).trans hka
                  have hlt_x : ∀ x ∈ [d] ++ (ξ :: List.replicate (m' + 1) 0), x < a := by
                    intro x hx
                    rcases List.mem_append.mp hx with hx | hx
                    · rw [List.mem_singleton.mp hx]; exact hd_lt
                    · rcases List.mem_cons.mp hx with rfl | hx
                      · exact hξ
                      · rw [List.eq_of_mem_replicate hx]; exact (one_lt_of_eps heps).pos
                  have hmu_x : (ω : O) ^ polyAt a ([d] ++ ξ :: List.replicate (m' + 1) 0) 0 ≤ muVal R a := by
                    have hltp := polyAt_lt_succ_entry heps [] d ξ (m' + 1) hξ
                    exact ((isNormal_opow one_lt_omega0).strictMono hltp).le.trans hmu
                  have hmem := outer_readback_fill hR (m' + 2) [d]
                    (fun x hx => by injection hx with hxe _; exact hxe ▸ hdpos)
                    (List.cons_ne_nil _ _) (by simp; omega) hbase_d
                    (ξ :: List.replicate (m' + 1) 0) (by simp) a ah heps hlt_x hmu_x
                  have hlist : [d] ++ (ξ :: List.replicate (m' + 1) 0) ++ [0] =
                      d :: ξ :: List.replicate (m' + 2) 0 := by simp [List.replicate_succ']
                  rw [hlist] at hmem
                  obtain ⟨i, hi⟩ := hmem
                  exact ((V_normal F_normal F_pos _).monotone zero_le).trans_eq hi
                have hderiv := V_succ_deriv F_normal F_pos [] d (m' + 2)
                simp only [List.nil_append] at hderiv
                rw [hderiv]
                have hp' := VAt_props F_normal F_pos [] (m' + 4)
                have hdiag : IsNormal (fun ξ => V F (d :: ξ :: List.replicate (m' + 2) 0) 0) := by
                  have hn' := RnSmallVeblenOrdinal.sec_diag_normal (m' + 2)
                    (sec_props (m' + 3) hp'.1 hp'.2 d).1 (sec_props (m' + 3) hp'.1 hp'.2 d).2.1
                  have hEq : (fun ξ => V F (d :: ξ :: List.replicate (m' + 2) 0) 0) =
                      (fun ξ => Sec (m' + 2) (Sec (m' + 3) (VAt F [] (m' + 4)) d) ξ 0) := by
                    funext ξ
                    simpa only [List.nil_append] using
                      congrArg (· 0) (V_append_pair_zeros F_normal F_pos [] d ξ (m' + 2))
                  rw [hEq]; exact hn'
                rw [mem_range_deriv hdiag]
                have hsup : V F (d :: a :: List.replicate (m' + 2) 0) 0 ≤ a := by
                  rw [hdiag.apply_of_isSuccLimit (NativeMuFirstLevel.eps_limit heps (one_lt_of_eps heps).pos)]
                  exact Ordinal.iSup_le fun ξ => hF ξ.1 ξ.2
                exact hsup.antisymm (hdiag.strictMono.id_le a)
            · -- Limit `k`:
              have hlim_eq := V_limit_mem_range F_normal F_pos [] hlim (m' + 2) a
              simp only [List.nil_append] at hlim_eq
              rw [hlim_eq]
              intro d hd
              have hd1 := hlim.add_one_lt hd
              have hmu1 : (ω : O) ^ polyAt a ((d + 1) :: List.replicate (m' + 2) 0) 0 ≤ muVal R a :=
                ((isNormal_opow one_lt_omega0).monotone (polyAt_mono_entry a [] hd1.le (m' + 2))).trans hmu
              exact ihk (d + 1) hd1 (lt_add_one d).bot_lt a ah heps (hd1.trans hka) hmu1
        -- Now fill the remaining `m' + 2` coordinates with `outer_readback_fill`!
        intro cs hlen hhead a ah heps hlt hmu
        cases cs with
        | nil => simp at hlen
        | cons k tail =>
          have hk : 0 < k := hhead k rfl
          have htail_len : tail.length = m' + 2 := by simpa using hlen
          have hbase_k : ∀ b ≤ nativeChainIndex 1, IsEps b → (∀ x ∈ [k], x < b) →
              (ω : O) ^ polyAt b ([k] ++ List.replicate (m' + 2) 0) 0 ≤ muVal R b →
              b ∈ Set.range (V F ([k] ++ List.replicate (m' + 3) 0)) := by
            intro b bh beps bpre bmu
            exact hhead_tower k hk b bh beps (bpre k List.mem_cons_self) bmu
          simpa only [List.singleton_append] using
            outer_readback_fill hR (m' + 2) [k]
              (fun x hx => by injection hx with hxe _; exact hxe ▸ hk)
              (List.cons_ne_nil _ _) (by simp; omega) hbase_k tail htail_len a ah heps
              (by simpa only [List.singleton_append] using hlt)
              (by simpa only [List.singleton_append] using hmu)

/-- **Uniform exact native Veblen phase location for ALL finite arities `N ≥ 2`:**
For every finite coordinate list `cs = k :: rest` with `0 < k` and `1 ≤ rest.length`,
every `δ < a`, and every `a ≤ nativeChainIndex 1` above all coordinates of `cs`:
`ListHost cs.length (csPlaces cs) R δ a ↔ a ∈ Set.range (V F (cs ++ [δ]))`. -/
theorem finite_arity_native_phase_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {k a δ : O} {rest : List O} (KP : 0 < k) (Hlen : 1 ≤ rest.length)
    (AH : a ≤ nativeChainIndex 1) (HC : ∀ x ∈ k :: rest, x < a) (HD : δ < a) :
    ListHost (k :: rest).length (csPlaces (k :: rest)) R δ a ↔
      a ∈ Set.range (V F ((k :: rest) ++ [δ])) := by
  let cs := k :: rest
  constructor
  · intro J
    rw [V_append_singleton F_normal F_pos]
    have hcs_lt_A : ∀ u ∈ csPlaces cs, 0 < u.coeff ∧ u.coeff < A := by
      intro u hu
      obtain ⟨hu0, hum⟩ := csPlaces_mem_coeff cs u hu
      exact ⟨hu0, (HC u.coeff hum).trans (AH.trans_lt (nativeChainIndex_lt_A 1))⟩
    apply list_arithmetic_forward_of_terms (N := cs.length) hR hcs_lt_A
      (nativeChainIndex_lt_A 1) (V_normal F_normal F_pos (cs ++ [0])) ?_ δ a AH J
    intro b bh hb
    have hbo := (list_base_iff hR).mp hb
    obtain ⟨v₀, l₀, heq, _, hok, bh', beps', hmu'⟩ := hbo
    have hbt : ∀ x ∈ cs, x < b := by
      intro x hx
      rcases eq_or_ne x 0 with rfl | hx0
      · exact (one_lt_of_eps beps').pos
      · obtain ⟨u, hu, rfl⟩ := mem_csPlaces_of_mem_ne_zero hx hx0
        rw [← heq] at hok
        exact (hok.2 u hu).2.2.2
    rw [← heq, prefixValue_csPlaces beps'] at hmu'
    exact finite_arity_outer_readback hR cs.length (Nat.succ_le_succ Hlen) cs rfl
      (fun x hx => by injection hx with hxe _; exact hxe ▸ KP) b bh' beps' hbt hmu'
  · rintro ⟨i, rfl⟩
    exact list_admitted hR KP Hlen AH HC HD

/-- **Corollary — Exact native location of EVERY finite-arity tower `V F (1 :: replicate n 0)` (`n ≥ 2`):**
For every `n ≥ 2` and every epsilon `a ≤ nativeChainIndex 1`,
`a ∈ Set.range (V F (1 :: List.replicate n 0)) ↔ (ω : O) ^ (a ^ (n : O)) ≤ muVal R a`. -/
theorem svoStep_native_iff {R : Rows} (hR : presents (· ≤ 2) false R)
    {n : ℕ} (hn : 2 ≤ n) {a : O} (AH : a ≤ nativeChainIndex 1) (E : IsEps a) :
    a ∈ Set.range (V F (1 :: List.replicate n 0)) ↔ (ω : O) ^ (a ^ (n : O)) ≤ muVal R a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let rest := List.replicate (m + 1) (0 : O)
  have hlist : (1 :: rest) ++ [0] = 1 :: List.replicate (2 + m) 0 := by
    simp [rest, List.replicate_succ', Nat.add_comm]
  have hpoly : polyAt a (1 :: rest) 0 = a ^ ((2 + m : ℕ) : O) := by
    simp only [polyAt_cons, polyAt_zeros, mul_one, add_zero, rest, List.length_replicate]
    congr 1
    exact_mod_cast (by omega : m + 1 + 1 = 2 + m)
  constructor
  · intro h
    rw [← hlist] at h
    have hhc : ∀ x ∈ (1 : O) :: rest, x < a := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact one_lt_of_eps E
      · rw [List.eq_of_mem_replicate hx]; exact (one_lt_of_eps E).pos
    have hhost := (finite_arity_native_phase_iff hR zero_lt_one (by simp [rest])
      AH hhc (one_lt_of_eps E).pos).mpr h
    obtain ⟨v₀, l₀, heq, _, _, _, _, hmu⟩ := (list_base_iff hR).mp hhost
    rw [← heq, prefixValue_csPlaces E, hpoly] at hmu
    exact hmu
  · intro hmu
    rw [← hlist]
    have hhc : ∀ x ∈ (1 : O) :: rest, x < a := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact one_lt_of_eps E
      · rw [List.eq_of_mem_replicate hx]; exact (one_lt_of_eps E).pos
    rw [← hpoly] at hmu
    exact finite_arity_outer_readback hR (1 :: rest).length (by simp [rest]) (1 :: rest) rfl
      (fun x hx => by injection hx with hxe _; exact hxe ▸ zero_lt_one) a AH E hhc hmu

#print axioms list_admitted
#print axioms finite_arity_outer_readback
#print axioms finite_arity_native_phase_iff
#print axioms svoStep_native_iff
end
end LogicUnity.CrossRepo.DotWilkenListOrderLocation
