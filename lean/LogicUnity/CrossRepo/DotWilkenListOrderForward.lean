import LogicUnity.CrossRepo.DotWilkenListTerminalPacket
import LogicUnity.CrossRepo.DotWilkenPostLimitVertexForward

/-!
# Uniform finite-arity arithmetic forward step for arbitrary decreasing polynomial lists

Generalizes `DotWilkenLeadOrderForward` (`arithmetic_position_bound`,
`leading_arithmetic_forward`) uniformly to every nonempty strictly decreasing
polynomial list `w = v :: l` (`2 ≤ v.degree`, `DigitsOK a N w`, `δ < a`),
including tag-invariance (`terms_eq_listHost_iff`) and a tag-free wrapper
`list_arithmetic_forward_of_terms` using `exists_tags_for_terms`.
-/

namespace LogicUnity.CrossRepo.DotWilkenListOrderForward
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenListPrefixBudget DotWilkenListPrefixChain DotWilkenListPrefixRealize
open DotWilkenListTerminalMode DotWilkenListTerminalRoom DotWilkenListTerminalPacket
open DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenPostLimitVertexForward (veblen_mode_next)
open RnDepthTwo (opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt)
noncomputable section
set_option maxHeartbeats 10000000

/-! ## Part 1: Term-invariance of `ListHost` and `ListRoom` (independence from `.tags`) -/

theorem terms_eq_prefixValue {w₁ w₂ : List Place} (H : w₁.map Place.term = w₂.map Place.term)
    (a p : O) : prefixValue a p w₁ = prefixValue a p w₂ := by
  simp only [prefixValue, terms, H]

theorem terms_eq_lastDegree {w₁ w₂ : List Place} (H : w₁.map Place.term = w₂.map Place.term) :
    lastDegree w₁ = lastDegree w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at H
  | cons u l₁ ih =>
    cases w₂ with
    | nil => simp at H
    | cons v l₂ =>
      simp only [List.map_cons, List.cons.injEq] at H
      cases l₁ with
      | nil =>
        cases l₂ with
        | nil => exact congrArg Prod.fst H.1
        | cons _ _ => simp at H
      | cons u' l₁' =>
        cases l₂ with
        | nil => simp at H
        | cons v' l₂' =>
          simp only [lastDegree]
          exact ih H.2

theorem terms_eq_lastCoeff {w₁ w₂ : List Place} (H : w₁.map Place.term = w₂.map Place.term) :
    lastCoeff w₁ = lastCoeff w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at H
  | cons u l₁ ih =>
    cases w₂ with
    | nil => simp at H
    | cons v l₂ =>
      simp only [List.map_cons, List.cons.injEq] at H
      cases l₁ with
      | nil =>
        cases l₂ with
        | nil => exact congrArg Prod.snd H.1
        | cons _ _ => simp at H
      | cons u' l₁' =>
        cases l₂ with
        | nil => simp at H
        | cons v' l₂' =>
          simp only [lastCoeff]
          exact ih H.2

theorem terms_eq_listMode {w₁ w₂ : List Place} (H : w₁.map Place.term = w₂.map Place.term)
    (a δ : O) : listMode a w₁ δ = listMode a w₂ δ := by
  simp only [listMode, listModeExp, tailAdm, tailLog,
    terms_eq_prefixValue H, terms_eq_lastCoeff H]
  rfl

theorem terms_eq_digitsOK {w₁ w₂ : List Place} (H : w₁.map Place.term = w₂.map Place.term)
    {a : O} {N : ℕ} : DigitsOK a N w₁ ↔ DigitsOK a N w₂ := by
  have hp : ∀ l : List Place,
      l.Pairwise (fun u v => v.degree < u.degree) ↔
        (l.map Place.term).Pairwise (fun u v => v.1 < u.1) := fun l =>
    (List.pairwise_map (R := fun u v => v.1 < u.1) (f := Place.term)).symm
  have hm : ∀ l : List Place,
      (∀ u ∈ l, 0 < u.degree ∧ u.degree ≤ N ∧ 0 < u.coeff ∧ u.coeff < a) ↔
        (∀ t ∈ l.map Place.term, 0 < t.1 ∧ t.1 ≤ N ∧ 0 < t.2 ∧ t.2 < a) := by
    intro l
    constructor
    · intro h t ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
      exact h u hu
    · intro h u hu
      exact h (Place.term u) (List.mem_map_of_mem hu)
  simp only [DigitsOK, hp, hm, H]

theorem terms_eq_listHost {w₁ w₂ : List Place} (H : w₁.map Place.term = w₂.map Place.term)
    {N : ℕ} {R : Rows} {δ a : O} : ListHost N w₁ R δ a ↔ ListHost N w₂ R δ a := by
  have fwd : ∀ {x y : List Place}, x.map Place.term = y.map Place.term →
      ListHost N x R δ a → ListHost N y R δ a := by
    rintro x y hxy ⟨v, l, rfl, hdeg, hok, hδ, hah, heps, hmu⟩
    cases y with
    | nil => simp at hxy
    | cons v' l' =>
      have hdeg' : v'.degree = v.degree := by
        simp only [List.map_cons, List.cons.injEq] at hxy
        exact (congrArg Prod.fst hxy.1).symm
      refine ⟨v', l', rfl, hdeg'.symm ▸ hdeg, (terms_eq_digitsOK hxy).mp hok, hδ, hah, heps, ?_⟩
      rwa [← terms_eq_listMode hxy]
  exact ⟨fwd H, fwd H.symm⟩

/-! ## Part 2: Uniform position bound and arithmetic forward step -/

theorem list_arithmetic_position_bound {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {B δ : O} (T : ListMarker N w R δ)
    {f : O → O} (Fn : IsNormal f)
    (Arith : ∀ a ≤ B, ListHost N w R δ a → a ∈ Set.range f) :
    ∀ η : O, ∀ {a i : O}, a ≤ B → ListHost N w R δ a → f i = a → η < a →
      ListRoom w R a δ (kappaVal R (listRes w δ + η)) →
      η = 0 ∨ (0 < i ∧ (ω : O) ^ η ∣ i) := by
  intro η
  induction η using Ordinal.lt_wf.induction with
  | h η IH =>
    intro a i AB H Ei L W
    have HH := H
    obtain ⟨v, l, rfl, DT, OK, D, AH, E, Q⟩ := H
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    have E' := principal_of_eps E
    have L0 := listRes_lt E (List.cons_ne_nil _ _) OK D
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl | ⟨r, rfl⟩ | Lim
    · exact Or.inl rfl
    · have RL := (Order.lt_succ r).trans L
      have A0 := E' L0 RL
      rw [Order.succ_eq_add_one, ← add_assoc] at W
      rw [Order.succ_eq_add_one]
      have G := (list_wall_index_successor_iff_cofinal hR T HH A0
        (le_self_add : listRes (v :: l) δ ≤ _)).1 W
      have P : 0 < i := by
        obtain ⟨b, _, Ba, Hb, _⟩ := G 0 (one_lt_of_eps E).pos
        obtain ⟨j, J⟩ := Arith b (Ba.le.trans AB) Hb
        exact zero_le.trans_lt (Fn.strictMono.lt_iff_lt.1 (J.trans_lt (Ba.trans_eq Ei.symm)))
      refine Or.inr ⟨P, opow_succ_dvd_of_cofinal ?_⟩
      intro j J
      have JB : f j < a := (Fn.strictMono J).trans_eq Ei
      obtain ⟨b, Zb, Ba, Hb, Rb⟩ := G (max (f j) r) (max_lt JB RL)
      obtain ⟨k, K⟩ := Arith b (Ba.le.trans AB) Hb
      have Rb' := (le_max_right (f j) r).trans_lt Zb
      have R0 := IH r (Order.lt_succ r) (Ba.le.trans AB) Hb K Rb' Rb
      refine ⟨k, Fn.strictMono.lt_iff_lt.1 ((le_max_left (f j) r).trans_lt (Zb.trans_eq K.symm)),
        Fn.strictMono.lt_iff_lt.1 (K.trans_lt (Ba.trans_eq Ei.symm)), ?_⟩
      rcases R0 with rfl | ⟨_, V⟩
      · rw [opow_zero]; exact one_dvd _
      · exact V
    · have X : listRes (v :: l) δ + η < a := E' L0 L
      have A0 (r : O) (RL : r < η) : r = 0 ∨ (0 < i ∧ (ω : O) ^ r ∣ i) := by
        have J := (kappaVal_strictMono hR ((add_lt_add_iff_left _).2 RL) (X.trans AA)).le
        exact IH r RL AB HH Ei (RL.trans L) (list_room_mono W J)
      have P : 0 < i := by
        rcases A0 1 (by simpa only [zero_add] using Lim.add_one_lt Lim.pos) with Z | ⟨P, _⟩
        · exact (one_ne_zero Z).elim
        · exact P
      refine Or.inr ⟨P, opow_dvd_of_forall_lt fun r R0 => ?_⟩
      rcases A0 (r + 1) (Lim.add_one_lt R0) with Z | ⟨_, D0⟩
      · exact ((lt_add_one r).trans_eq Z).not_ge zero_le |>.elim
      · exact D0

theorem list_arithmetic_forward {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} (Tags : TagsOK R w)
    {B : O} (BA : B < A) {f : O → O} (F : IsNormal f)
    (Base : ∀ a ≤ B, ListHost N w R 0 a → a ∈ Set.range f) :
    ∀ δ a : O, a ≤ B → ListHost N w R δ a → a ∈ Set.range (veblenWith f δ) := by
  intro δ
  induction δ using Ordinal.lt_wf.induction with
  | h δ IH =>
    intro a AB H
    have HH := H
    obtain ⟨v, l, rfl, DT, OK, D, AH, E, Q⟩ := H
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl | ⟨γ, rfl⟩ | L
    · rw [veblenWith_zero]
      exact Base a AB HH
    · have J := Order.lt_succ γ
      obtain ⟨M⟩ := all_list_markers (N := N) hR Tags ((J.trans D).trans_le AB |>.trans BA)
      have S := (list_mode_next_iff hR AH E).1 (by simpa only [← Order.succ_eq_add_one] using Q)
      have H0 : ListHost N (v :: l) R γ a := ⟨v, l, rfl, DT, OK, J.trans D, AH, E, S.le⟩
      obtain ⟨i, I⟩ := IH γ J a AB H0
      have Fn := isNormal_veblenWith F γ
      have IA : i ≤ a := (Fn.strictMono.id_le i).trans_eq I
      have Eq : i = a := IA.antisymm (le_of_not_gt fun hlt => by
        have L1 := (NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos).add_one_lt hlt
        have C : listRes (v :: l) γ + (i + 1) < a := (principal_of_eps E)
          (listRes_lt E (List.cons_ne_nil _ _) OK (J.trans D)) L1
        have R0 : kappaVal R (listRes (v :: l) γ + (i + 1)) < a :=
          (kappaVal_strictMono hR C (AH.trans_lt (nativeChainIndex_lt_A 1))).trans_eq
            (HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E)
        have V := list_arithmetic_position_bound hR M Fn (fun b Bb Hb => IH γ J b Bb Hb)
          (i + 1) AB H0 I L1 ((list_all_room_iff hR H0).1 S _ R0)
        obtain ⟨Ip, Div⟩ := V.resolve_left (lt_add_one i).bot_lt.ne'
        exact (lt_add_one i).not_ge
          ((Ordinal.right_le_opow (i + 1) one_lt_omega0).trans (Ordinal.le_of_dvd Ip.ne' Div)))
      rw [Order.succ_eq_add_one]
      exact (veblen_mode_next F γ a).2 (Eq ▸ I)
    · apply (mem_range_veblenWith F L.pos.ne').2
      intro γ J
      have K := L.add_one_lt J
      exact (veblen_mode_next F γ a).1 (IH (γ + 1) K a AB
        ⟨v, l, rfl, DT, OK, K.trans D, AH, E, (listMode_strict a (v :: l) K).le.trans Q⟩)

/-- Tag-free packaging of `list_arithmetic_forward`: works for any `w : List Place`
(e.g. with empty `.tags`) whose coefficients lie in `(0, A)`. -/
theorem list_arithmetic_forward_of_terms {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} (HW : ∀ u ∈ w, 0 < u.coeff ∧ u.coeff < A)
    {B : O} (BA : B < A) {f : O → O} (F : IsNormal f)
    (Base : ∀ a ≤ B, ListHost N w R 0 a → a ∈ Set.range f) :
    ∀ δ a : O, a ≤ B → ListHost N w R δ a → a ∈ Set.range (veblenWith f δ) := by
  obtain ⟨w', hmap, htags⟩ := exists_tags_for_terms hR (w.map Place.term) (by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact HW u hu)
  intro δ a AB H
  exact list_arithmetic_forward hR htags BA F
    (fun b Bb Hb => Base b Bb ((terms_eq_listHost hmap).mp Hb))
    δ a AB ((terms_eq_listHost hmap).mpr H)

#print axioms terms_eq_listHost
#print axioms list_arithmetic_position_bound
#print axioms list_arithmetic_forward
#print axioms list_arithmetic_forward_of_terms
end
end LogicUnity.CrossRepo.DotWilkenListOrderForward
