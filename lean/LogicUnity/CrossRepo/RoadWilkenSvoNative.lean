import LogicUnity.CrossRepo.DotWilkenListOrderLocation
import LogicUnity.CrossRepo.DotWilkenQuartExactProper

/-!
# The first native parameter and the wall at a finite-arity Veblen value with small index

For `a = V F (k :: rest ++ [δ]) i` with `0 < k`, `1 ≤ rest.length`, all coordinates and the
index `i` below `a`, and `a ≤ nativeChainIndex 1`: `muVal R a` is `listMode a w δ`, and the wall
is `listCrest R a w δ + lhVal (listRes w δ) + lhVal (logend i)`, for the list `w` of the
nonzero places of `k :: rest`. This is the list version of `DotWilkenQuartExactNative` and
`DotWilkenQuartExactProper`.
-/

namespace LogicUnity.CrossRepo.RoadWilkenSvoNative
open Ordinal Order OriginalProblems.Patterns Wilken2021
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRow2Recurrence
open AnswerCoreFirstChainThreshold
open DotWilkenListPrefixBudget DotWilkenListPrefixChain DotWilkenListPrefixRealize
open DotWilkenListTerminalMode DotWilkenListTerminalRoom DotWilkenListTerminalPacket
open DotWilkenListOrderForward DotWilkenListOrderLocation
open DotWilkenBridgeEpsilonHullOrdinalOps
open DotWilkenBridgeMixedRoomWall (positive_last_exponent_divisibility)
open private multiples_cofinal from LogicUnity.CrossRepo.DotWilkenBridgeNativeSecondTower
open RnTernaryVeblen (F F_normal F_pos)
open FiniteArityVeblen (V V_props V_normal coord_le base_fixes)
noncomputable section
set_option maxHeartbeats 6000000

theorem list_position_lower {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {B δ : O} (T : ListMarker N w R δ)
    {f : O → O} (Fn : IsNormal f)
    (Arith : ∀ i, δ < f i → f i ≤ B → ListHost N w R δ (f i)) :
    ∀ η i : O, δ < f i → f i ≤ B → η < f i →
    (η = 0 ∨ (0 < i ∧ (ω : O) ^ η ∣ i)) →
    ListRoom w R (f i) δ (kappaVal R (listRes w δ + η)) := by
  intro η
  induction η using Ordinal.lt_wf.induction with
  | h η IH =>
    intro i D B0 H W
    let a := f i
    have HH : ListHost N w R δ a := Arith i D B0
    obtain ⟨v, l, hw, DT, OK, _, AH, E, Q⟩ := Arith i D B0
    have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
    have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
    have DA : listRes w δ < a := by
      rw [hw]; exact listRes_lt E (List.cons_ne_nil _ _) OK D
    rcases Ordinal.zero_or_succ_or_isSuccLimit η with rfl | ⟨γ, rfl⟩ | Lim
    · simpa only [add_zero] using
        list_room_mono (list_baseline hR HH) (kappaVal_le_lhVal hR (DA.trans AA))
    · have L : γ < a := (Order.lt_succ γ).trans H
      have L' := (principal_of_eps E) DA L
      obtain ⟨Ip, Div⟩ := W.resolve_left (Order.lt_succ γ).bot_lt.ne'
      rw [Order.succ_eq_add_one, opow_add_one] at Div
      obtain ⟨Il, C⟩ := multiples_cofinal (opow_pos γ omega0_pos) Ip Div
      rw [Order.succ_eq_add_one, ← add_assoc]
      apply (list_wall_index_successor_iff_cofinal hR T HH L' le_self_add).2
      intro z Z
      have B : max z (max δ γ) < a := max_lt Z (max_lt D L)
      obtain ⟨j, J, Bj⟩ := (Fn.lt_iff_exists_lt Il).1 B
      obtain ⟨k, kJ, kI⟩ := C j J
      let p := (ω : O) ^ γ * k
      have X : max z (max δ γ) < f p := Bj.trans (Fn.strictMono kJ)
      have P := (Fn.strictMono kI : f p < a)
      have DP := (le_max_left δ γ).trans_lt ((le_max_right z _).trans_lt X)
      have GP := (le_max_right δ γ).trans_lt ((le_max_right z _).trans_lt X)
      exact ⟨f p, (le_max_left z _).trans_lt X, P, Arith p DP (P.le.trans B0),
        IH γ (Order.lt_succ γ) p DP (P.le.trans B0) GP
          (.inr ⟨zero_le.trans_lt kJ, dvd_mul_right _ _⟩)⟩
    · have X := (principal_of_eps E) DA H
      obtain ⟨P0, Div⟩ := W.resolve_left Lim.pos.ne'
      refine ⟨(kappaVal_strictMono hR X AA).trans_eq K, ?_⟩
      have XL := isSuccLimit_add (listRes w δ) Lim
      haveI : Nonempty (Set.Iio (listRes w δ + η)) := ⟨⟨0, XL.pos⟩⟩
      rw [kappaVal_limit hR XL (X.trans AA),
          (isNormal_add_right (listCrest R a w δ)).map_iSup Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le
      intro v
      have U : v.1 < ⨆ u : Set.Iio η, listRes w δ + u.1 :=
        v.2.trans_eq ((isNormal_add_right (listRes w δ)).apply_of_isSuccLimit Lim)
      obtain ⟨u, V⟩ := Ordinal.lt_iSup_iff.1 U
      have WR := IH u.1 u.2 i D B0 (u.2.trans H)
        (.inr ⟨P0, (opow_dvd_opow ω u.2.le).trans Div⟩)
      exact (((add_le_add_iff_left _).2 (kappaVal_strictMono hR V
        (((add_lt_add_iff_left _).2 u.2).trans (X.trans AA))).le)).trans WR.2

theorem exact_list_phase_at_proper_index {R : Rows} (hR : presents (· ≤ 2) false R)
    {N : ℕ} {w : List Place} {a δ i : O} (T : ListMarker N w R δ)
    {f : O → O} (Fn : IsNormal f) (Ei : f i = a) (I : i < a) (H : ListHost N w R δ a)
    (Forward : ∀ b < a, ListHost N w R δ b → b ∈ Set.range f)
    (Backward : ∀ i, δ < f i → f i ≤ a → ListHost N w R δ (f i)) :
    muVal R a = listMode a w δ ∧
      lhVal a = listCrest R a w δ + lhVal (listRes w δ) + lhVal (logend i) := by
  have HH := H
  obtain ⟨v, l, hw, DT, OK, D, AH, E, Q⟩ := H
  have AA := AH.trans_lt (nativeChainIndex_lt_A 1)
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR AH E
  have Lim := NativeMuFirstLevel.eps_limit E (one_lt_of_eps E).pos
  have Arith (b : O) (BA : b ≤ a) (U : ListHost N w R δ b) : b ∈ Set.range f := by
    rcases BA.lt_or_eq with L | rfl
    · exact Forward b L U
    · exact ⟨i, Ei⟩
  have Read {η : O} (Y : η < a)
      (W : ListRoom w R a δ (kappaVal R (listRes w δ + η))) :
      η = 0 ∨ (0 < i ∧ (ω : O) ^ η ∣ i) :=
    list_arithmetic_position_bound hR T Fn Arith η le_rfl HH Ei Y W
  have DP : listRes w δ < a := by
    rw [hw]; exact listRes_lt E (List.cons_ne_nil _ _) OK D
  rw [← hw] at Q
  have X1 := Lim.add_one_lt I
  have A1 := (principal_of_eps E) DP X1
  have M : muVal R a = listMode a w δ := Q.antisymm' (le_of_not_gt fun O => by
    have Z := (kappaVal_strictMono hR A1 AA).trans_eq K
    obtain ⟨P, D⟩ := (Read X1 ((list_all_room_iff hR HH).1 O _ Z)).resolve_left
      (lt_add_one i).bot_lt.ne'
    exact (lt_add_one i).not_ge
      ((Ordinal.right_le_opow (i + 1) one_lt_omega0).trans (Ordinal.le_of_dvd P.ne' D)))
  let d := logend i
  let x := listRes w δ + d
  have DA : d < a := (Wilken2021.logend_le_self i).trans_lt I
  have XA : x < a := (principal_of_eps E) DP DA
  have D1 := Lim.add_one_lt DA
  have Y1 := (principal_of_eps E) DP D1
  have Lower : ListRoom w R a δ (kappaVal R x) := by
    rw [← Ei]
    apply list_position_lower hR T Fn Backward d i (D.trans_eq Ei.symm) Ei.le (DA.trans_eq Ei.symm)
    rcases eq_zero_or_pos i with Z | P
    · exact Or.inl (by rw [show d = logend i from rfl, Z]; simp [logend])
    · exact Or.inr ⟨P, (positive_last_exponent_divisibility P).2 le_rfl⟩
  have Lo := (list_room_at_kappa_iff_wall hR HH XA).1 Lower
  have Hi : lhVal a ≤ listCrest R a w δ + lhVal x := by
    by_contra! U
    have Z : kappaVal R (listRes w δ + (d + 1)) = lhVal x + 1 := by
      rw [← add_assoc, kappaVal_succ hR (by rw [add_assoc]; exact Y1.trans AA)]
    have Ra : ListRoom w R a δ (kappaVal R (listRes w δ + (d + 1))) := by
      refine ⟨(kappaVal_strictMono hR Y1 AA).trans_eq K, ?_⟩
      rw [Z, ← add_assoc]
      exact add_one_le_of_lt U
    obtain ⟨P, Dv⟩ := (Read D1 Ra).resolve_left (lt_add_one d).bot_lt.ne'
    exact (lt_add_one d).not_ge ((positive_last_exponent_divisibility P).1 Dv)
  have W0 := Hi.antisymm Lo.2
  change lhVal a = listCrest R a w δ + lhVal (listRes w δ + d) at W0
  rw [lhVal_add (DP.trans AA) (DA.trans AA), ← add_assoc] at W0
  exact ⟨M, W0⟩

theorem terms_eq_listRes {w₁ w₂ : List Place} (H : w₁.map Place.term = w₂.map Place.term)
    (δ : O) : listRes w₁ δ = listRes w₂ δ := by
  simp only [listRes, tailAdm, tailLog, terms_eq_lastCoeff H]
  rfl

theorem terms_eq_listCrest {w₁ w₂ : List Place} (H : w₁.map Place.term = w₂.map Place.term)
    (R : Rows) (a δ : O) : listCrest R a w₁ δ = listCrest R a w₂ δ := by
  simp only [listCrest, listGrid, listGridExp, terms_eq_listMode H, terms_eq_prefixValue H,
    terms_eq_lastDegree H]

/-- The first native parameter and the wall at a finite-arity value with small index. -/
theorem list_native_exact {R : Rows} (hR : presents (· ≤ 2) false R)
    {k δ i a : O} {rest : List O} (KP : 0 < k) (Hlen : 1 ≤ rest.length)
    (Ea : V F ((k :: rest) ++ [δ]) i = a) (B : a ≤ nativeChainIndex 1)
    (HC : ∀ x ∈ k :: rest, x < a) (D : δ < a) (I : i < a) :
    muVal R a = listMode a (csPlaces (k :: rest)) δ ∧
      lhVal a = listCrest R a (csPlaces (k :: rest)) δ +
        lhVal (listRes (csPlaces (k :: rest)) δ) + lhVal (logend i) := by
  let cs := k :: rest
  let f := V F (cs ++ [δ])
  have Fn : IsNormal f := V_normal F_normal F_pos _
  have AA := B.trans_lt (nativeChainIndex_lt_A 1)
  have small {b : O} {N : ℕ} (J : ListHost N (csPlaces cs) R δ b) : ∀ x ∈ cs, x < b := by
    obtain ⟨v, l, heq, _, hok, _, _, beps, _⟩ := J
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · exact (one_lt_of_eps beps).pos
    · obtain ⟨u, hu, rfl⟩ := mem_csPlaces_of_mem_ne_zero hx hx0
      rw [← heq] at hok
      exact (hok.2 u hu).2.2.2
  obtain ⟨w, hmap, tags⟩ := exists_tags_for_terms hR ((csPlaces cs).map Place.term) (by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    obtain ⟨h0, hm⟩ := csPlaces_mem_coeff cs u hu
    exact ⟨h0, (HC _ hm).trans AA⟩)
  have host {b : O} : ListHost cs.length w R δ b ↔ ListHost cs.length (csPlaces cs) R δ b :=
    terms_eq_listHost hmap
  have H : ListHost cs.length (csPlaces cs) R δ a :=
    (finite_arity_native_phase_iff hR KP Hlen B HC D).2 ⟨i, Ea⟩
  obtain ⟨T⟩ : Nonempty (ListMarker cs.length w R δ) := by
    obtain ⟨v, l, hw, _⟩ := host.2 H
    subst hw
    exact all_list_markers hR tags (D.trans AA)
  have Help {g : O → O} (G : IsNormal g) {j : O} (J : g j = a) (Ja : j < a)
      (L : logend j = logend i) (Above : ∀ x, ∀ c ∈ cs, c < g x) (GRange : ∀ x, g x ∈ Set.range f)
      (Forward : ∀ b < a, ListHost cs.length (csPlaces cs) R δ b → b ∈ Set.range g) :
      muVal R a = listMode a (csPlaces cs) δ ∧
        lhVal a = listCrest R a (csPlaces cs) δ + lhVal (listRes (csPlaces cs) δ) +
          lhVal (logend i) := by
    have X := exact_list_phase_at_proper_index hR T G J Ja (host.2 H)
      (fun b hb hh => Forward b hb (host.1 hh))
      (fun x Dx Hx => host.2 ((finite_arity_native_phase_iff hR KP Hlen (Hx.trans B)
        (Above x) Dx).2 (GRange x)))
    rwa [L, terms_eq_listMode hmap, terms_eq_listRes hmap, terms_eq_listCrest hmap] at X
  have hcs {x : O} : ∀ c ∈ cs, c ≤ f x := fun c hc =>
    coord_le F_normal F_pos x (List.mem_append_left _ hc)
  by_cases C1 : ∀ c ∈ cs, c < f 0
  · exact Help Fn Ea I rfl (fun j c hc => (C1 c hc).trans_le (Fn.monotone zero_le))
      (fun x => ⟨x, rfl⟩)
      (fun b L J => (finite_arity_native_phase_iff hR KP Hlen (L.le.trans B) (small J)
        (by obtain ⟨_, _, _, _, _, h, _⟩ := J; exact h)).1 J)
  · push Not at C1
    obtain ⟨c0, hc0, le0⟩ := C1
    have Eq0 : c0 = f 0 := (hcs c0 hc0).antisymm le0
    have Ip : 0 < i := pos_iff_ne_zero.2 fun J =>
      (HC c0 hc0).ne (Eq0.trans ((congrArg f J.symm).trans Ea))
    obtain ⟨j, J⟩ := exists_add_of_le (one_le_iff_pos.2 Ip)
    apply Help (g := fun x : O => f (1 + x)) (Fn.comp (isNormal_add_right 1))
      ((congrArg f J.symm).trans Ea) (le_add_self.trans_lt (J.symm.trans_lt I))
      (by rw [J, DotWilkenFinitePlanesWall.logend_one_add])
    · intro x c hc
      exact (hcs (x := 0) c hc).trans_lt (Fn.strictMono (zero_lt_one.trans_le le_self_add))
    · exact fun x => ⟨1 + x, rfl⟩
    · intro b L Q
      obtain ⟨s, S⟩ := (finite_arity_native_phase_iff hR KP Hlen (L.le.trans B) (small Q)
        (by obtain ⟨_, _, _, _, _, h, _⟩ := Q; exact h)).1 Q
      have P : 0 < s := Fn.strictMono.lt_iff_lt.1
        (Eq0.symm.trans_lt ((small Q c0 hc0).trans_eq S.symm))
      obtain ⟨x, X⟩ := exists_add_of_le (one_le_iff_pos.2 P)
      exact ⟨x, (congrArg f X.symm).trans S⟩

end
end LogicUnity.CrossRepo.RoadWilkenSvoNative
