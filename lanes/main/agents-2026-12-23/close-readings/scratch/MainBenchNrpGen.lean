import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpExt
import LogicUnity.CrossRepo.RoadCrossRootMainBenchCttNamed

/-!
# The level `rep S`: restriction to arbitrary finite observations, and what S adds

Found in the second reading of `NrpExt`.

* `gen_parts`: **restriction**, with a weaker hypothesis than `closed_parts`: a tuple has the property because of some pattern around it. `gen_of_inv`: this covers all properties in `closed_parts`;
  `gen_of_restr`: and "these points are the places s of a copy of P", which `closed_parts` does not cover (`restr_not_inv`).
* `mul_news`, `add_news`, `add_no_news`, `add_own`: names and conditions of `rep S` against the level `still` without S.
* `spk_rep`: a map S for which some pattern has no least copy, while the other clauses of `closed_rep` hold.
* `value_inside`, `many_patterns`, `rep_types_zero`, `types_miss`: small facts on the definitions.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb pw_limit sm_lt)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc plc_succ cast_strict right_nl lnorm)
open LogicUnity.CrossRepo.MainBench (Level)
open LogicUnity.CrossRepo.MainBenchCtt

set_option autoImplicit false
universe u

/-! ### Definitions -/

/-- "x is a value of S": over all ordinals or over the points of the world is the same. -/
theorem value_inside {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S) {α : Ordinal.{u}} (x : Iio α) : (∃ z, S z = x) ↔ ∃ z : Iio α, S z = x :=
  ⟨fun ⟨z, e⟩ => ⟨⟨z, lt_of_le_of_lt (hS.le_apply.trans_eq e) x.2⟩, e⟩, fun ⟨z, e⟩ => ⟨z, e⟩⟩

/-- A copy belongs to many patterns: the list of pairs may repeat. -/
theorem many_patterns (S : Ordinal.{u} → Ordinal.{u}) (P : (rep S).Pat) (ne : P.1.2 ≠ []) : ∃ Q : (rep S).Pat, Q ≠ P ∧ ∃ e : (rep S).size Q = (rep S).size P, ∀ (α : Ordinal.{u}) (c : Fin ((rep S).size P) → Iio α),
    (rep S).Copy P α c ↔ (rep S).Copy Q α (c ∘ Fin.cast e) := by
  obtain ⟨⟨D, G⟩, g⟩ := P
  have r (i j : Fin D.1) : gr (G ++ G) i j ↔ gr G i j := by simp [gr]
  refine ⟨⟨(D, G ++ G), g.1, fun p hp => g.2 p (by simpa using hp)⟩, fun h => ?_, rfl, fun α c => ?_⟩
  · have h : G ++ G = G := congrArg (fun P : (rep S).Pat => P.1.2) h
    have := congrArg List.length h
    simp only [List.length_append] at this
    exact ne (List.length_eq_zero_iff.mp (by change G.length = 0; omega))
  · change CopyE S (D, G) c ↔ CopyE S (D, G ++ G) c
    simp only [CopyE, CopyN, r]

/-- `Types` fails also for a tuple that starts with 0. -/
theorem rep_types_zero (S : Ordinal.{u} → Ordinal.{u}) : ¬ ∃ (P : (rep S).Pat) (e : (rep S).size P = 2), (rep S).Copy P (ω : Ordinal.{u}) (pair (α := (ω : Ordinal.{u})) le_rfl 2 ∘ Fin.cast e) := by
  rintro ⟨P, e, hp⟩
  have := hull_large (α := (ω : Ordinal.{u})) le_rfl 2 P.2.1 hp.1.1.1 fun z ⟨i, hi⟩ => ⟨Fin.cast e.symm i, hi⟩
  exact absurd (this.trans_eq e) (lt_irrefl _)

/-! ### New names, and conditions of its own -/

noncomputable def repPart (S : Ordinal.{u} → Ordinal.{u}) : MainBenchCtt.Part still.{u} (rep S) := ⟨id, fun _ => OrderIso.refl _⟩

/-- A point y with S y = y in a copy, and in the least copy. -/
theorem loop_least {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S) {α : Ordinal.{u}} (L : (rep S).Least α) {x y : Iio α} (e : S x = y) :
    ∃ x' y' : Iio α, S x' = y' ∧ y' ∈ Named (rep S) α ∧ ((x : Ordinal.{u}) = 0 → (x' : Ordinal.{u}) = 0) ∧ ((x : Ordinal.{u}) ≠ 0 → (x' : Ordinal.{u}) ≠ 0) ∧ (x = y → x' = y') := by
  obtain ⟨P, (c : Fin P.1.1.1 → Iio α), s, hc, es, -⟩ := hull_copyE hS (m := 2) (by omega) ![x, y]
  have hc : CopyE S P.1 c := hc
  obtain ⟨(d : Fin P.1.1.1 → Iio α), hd⟩ := L P ⟨c, hc⟩
  have hd' : CopyE S P.1 d := hd.1
  have ex : x = c (s 0) := congrFun es 0
  have ey : y = c (s 1) := congrFun es 1
  subst ex ey
  refine ⟨d (s 0), d (s 1), hd'.1.2 _ _ ((copyE_iff hS hc _ _).mp e), ⟨P, d, hd, s 1, rfl⟩, fun h => (copy_zero hd'.1 _).mpr ((copy_zero hc.1 _).mp h),
    fun h h' => h ((copy_zero hc.1 _).mpr ((copy_zero hd'.1 _).mp h')), fun h => congrArg d (hc.1.1.1.1.injective h)⟩

theorem mul_fix_big {y : Ordinal.{u}} (h : ω * y = y) (n : y ≠ 0) : ω ^ (ω : Ordinal.{u}) ≤ y := by
  have key : ∀ k : ℕ, ω ^ (k : Ordinal.{u}) ≤ y := by
    intro k
    induction k with
    | zero => simpa using Order.one_le_iff_ne_zero.mpr n
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : Ordinal.{u}) = 1 + k by exact_mod_cast Nat.add_comm k 1, opow_add, opow_one, ← h]
      exact mul_le_mul_right ih _
  refine not_lt.mp fun l => ?_
  obtain ⟨c, hc, lc⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mp l
  obtain ⟨k, rfl⟩ := lt_omega0.mp hc
  exact absurd (key k) (not_le.mpr lc)

/-- **ω·ξ: new names, and information of its own, along every α > ω^ω.** -/
theorem mul_news {α : Ordinal.{u}} (hα : ω ^ (ω : Ordinal.{u}) < α) : News (repPart.{u} fun x => ω * x) α ∧ Own (repPart.{u} fun x => ω * x) α := by
  have e : ω * ω ^ (ω : Ordinal.{u}) = ω ^ (ω : Ordinal.{u}) := by
    calc ω * ω ^ (ω : Ordinal.{u}) = ω ^ (1 : Ordinal.{u}) * ω ^ (ω : Ordinal.{u}) := by rw [opow_one]
      _ = _ := by rw [← opow_add, one_add_omega0]
  obtain ⟨x', y', h1, h2, -, h3, h4⟩ := loop_least mulS (mul_agrees α) (x := ⟨_, hα⟩) (y := ⟨_, hα⟩) e
  have N : News (repPart.{u} fun x => ω * x) α := by
    refine ⟨y', h2, fun k => absurd (still_named k) (not_lt.mpr ?_)⟩
    have e' := h4 rfl
    subst e'
    exact mul_fix_big h1 (h3 (pw_pos _).ne')
  exact ⟨N, N.own (nmv_least strictMono_id _)⟩

/-- **β + ξ with β ≥ ω^ω: β gets a name along every α > β.** -/
theorem add_news {β α : Ordinal.{u}} (hβ : ω ^ (ω : Ordinal.{u}) ≤ β) (hα : β < α) : News (repPart.{u} fun x => β + x) α ∧ Own (repPart.{u} fun x => β + x) α := by
  obtain ⟨x', y', h1, h2, h3, -, -⟩ := loop_least (addS β) (add_agrees β α) (x := ⟨0, zero_le.trans_lt hα⟩) (y := ⟨β, hα⟩) (add_zero β)
  have N : News (repPart.{u} fun x => β + x) α := by
    refine ⟨y', h2, fun k => absurd (still_named k) (not_lt.mpr ?_)⟩
    have h1 : β + (x' : Ordinal.{u}) = y' := h1
    rw [h3 rfl, add_zero] at h1
    exact hβ.trans_eq h1
  exact ⟨N, N.own (nmv_least strictMono_id _)⟩

/-- All points below ω^ω have a name without the map. -/
theorem still_names {α : Ordinal.{u}} (x : Iio α) (h : (x : Ordinal.{u}) < ω ^ (ω : Ordinal.{u})) : x ∈ Named still.{u} α := by
  obtain ⟨D, c, hc, i, rfl⟩ := (mrp_named α x).mpr h
  have hid : mv.{u} [] id = id := mv_id (by simp [sm]) fun _ => rfl
  refine ⟨⟨(D.1, []), D.2, fun p hp => absurd hp List.not_mem_nil⟩, c, ⟨⟨⟨hc.1, fun i hi => ?_⟩, fun i j g => absurd g List.not_mem_nil⟩, fun d hd => hc.2 d hd.1.1⟩, i, rfl⟩
  have := least_val hc i
  refine this.trans ?_
  rw [hi]; rfl

/-- **β + ξ with β < ω^ω: no new names, in no world.** -/
theorem add_no_news {β : Ordinal.{u}} (hβ : β < ω ^ (ω : Ordinal.{u})) (α : Ordinal.{u}) : ¬ News (repPart.{u} fun x => β + x) α := by
  rintro ⟨x, ⟨P, (c : Fin P.1.1.1 → Iio α), hc, i, rfl⟩, n⟩
  refine n (still_names (c i) ?_)
  obtain ⟨B, dB, rfl⟩ := exists_nf β
  have hB (e : Ordinal.{u}) (he : e ∈ B) : ∃ m : ℕ, (m : Ordinal.{u}) = e := by
    have l : e < ω := by
      refine (opow_lt_opow_iff_right one_lt_omega0).mp (lt_of_le_of_lt ?_ hβ)
      obtain ⟨s, t, rfl⟩ := List.append_of_mem he
      rw [smA_app]
      exact le_trans (le_self_add (a := ω ^ (id e))) (le_add_self)
    obtain ⟨m, hm⟩ := lt_omega0.mp l
    exact ⟨m, hm.symm⟩
  obtain ⟨b, rfl⟩ : B ∈ Set.range (List.map (Nat.cast : ℕ → Ordinal.{u})) := by rw [Set.range_list_map]; exact hB
  let bc : List (ℕ × ℕ) := b.map fun m => (0, m)
  have q0 : qn.{u} 0 = 0 := by simp [qn]
  have ebc : bc.map (ph qn.{u}) = b.map (Nat.cast : ℕ → Ordinal.{u}) := by
    rw [List.map_map]; exact List.map_congr_left fun m _ => by simp [ph, qn]
  have eS : sm (ph qn.{u}) bc = sm id (b.map (Nat.cast : ℕ → Ordinal.{u})) := by rw [← ebc, sm_map (ph qn.{u}) id bc]; rfl
  have hc0 := hc.1
  change CopyE (fun x => sm id (b.map (Nat.cast : ℕ → Ordinal.{u})) + x) P.1 c at hc0
  rw [← mvo_id, ← eS] at hc0
  obtain ⟨V, hV, -⟩ := (copyE_val P.2 c).mp hc0
  obtain ⟨sV, lV⟩ := grd_least bc qn_strict q0 (by rw [ebc]; exact dB) ⟨V, hV⟩
  -- the exponents of the least copy are numbers
  have low : ∀ p ∈ lowb bc P.1, p.2.1 = 0 := by
    have z (t : ℕ) : (bc.getD t (0, 0)).1 = 0 := by
      by_cases ht : t < bc.length
      · rw [List.getD_eq_getElem _ _ ht]; simp [bc]
      · rw [List.getD_eq_default _ _ (not_lt.mp ht)]
    intro q hq
    obtain ⟨p, -, hq⟩ := List.mem_flatMap.mp hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨t, -, rfl⟩ := List.mem_map.mp hq; exact z t
    · split_ifs at hq
      · obtain rfl := List.mem_singleton.mp hq; exact z _
      · exact absurd hq List.not_mem_nil
  have mx0 (a : ℕ) (c : ℕ × ℕ) (h : c.1 = 0) : ∀ l : List (ℕ × (ℕ × ℕ)), (∀ p ∈ l, p.2.1 = 0) → (mx a c l).1 = 0 := by
    intro l
    induction l with
    | nil => intro _; exact h
    | cons p l ih =>
      intro H
      change (if p.1 = a ∧ lx (mx a c l) p.2 = true then p.2 else mx a c l).1 = 0
      split_ifs
      · exact H p (by simp)
      · exact ih fun p' hp' => H p' (by simp [hp'])
  have g0 (a : ℕ) : (grd (lowb bc) P.1 a).1 = 0 := by
    induction a with
    | zero => exact mx0 0 (0, 0) rfl _ low
    | succ a ih => exact mx0 (a+1) ((grd (lowb bc) P.1 a).1, (grd (lowb bc) P.1 a).2+1) ih _ low
  have := hc.2
  obtain ⟨d, hd, ed⟩ := (leastE_of (S := mvo (sm (ph qn.{u}) bc) id) (P := P) sV fun W hW i _ => lV W hW i).1 α ⟨c, hc0⟩
  have cd : (c i : Ordinal.{u}) ≤ d i := by
    refine hc.2 d ?_ i
    have := hd.1
    change CopyE _ P.1 d at this
    rw [mvo_id, eS] at this
    exact this
  refine cd.trans_lt ?_
  rw [ed]
  refine sm_lt (right_nl sV.1) fun a _ => ?_
  rw [ph, g0, q0, mul_zero, zero_add]; exact natCast_lt_omega0 _

/-- **β + ξ with 0 < β < ω^ω: information of its own along ω^ω.** -/
theorem add_own {β : Ordinal.{u}} (h0 : β ≠ 0) (hβ : β < ω ^ (ω : Ordinal.{u})) : Own (repPart.{u} fun x => β + x) (ω ^ (ω : Ordinal.{u}) : Ordinal.{u}) := by
  obtain ⟨P, (c : Fin P.1.1.1 → Iio (ω ^ (ω : Ordinal.{u}))), s, hc, es, -⟩ := hull_copyE (addS β) (m := 2) (by omega) ![⟨0, pw_pos _⟩, ⟨β, hβ⟩]
  have hc : CopyE (fun x : Ordinal.{u} => β + x) P.1 c := hc
  have ex : (⟨0, pw_pos _⟩ : Iio (ω ^ (ω : Ordinal.{u}))) = c (s 0) := congrFun es 0
  have ey : (⟨β, hβ⟩ : Iio (ω ^ (ω : Ordinal.{u}))) = c (s 1) := congrFun es 1
  refine ⟨P, c, hc, ?_⟩
  rintro ⟨Q, (e : Fin Q.1.1.1 → Iio (ω ^ (ω : Ordinal.{u}))), t, he, ec, H⟩
  let K : Ordinal.{u} → Ordinal.{u} := fun x => 1 + x
  have hK : StrictMono K := fun _ _ l => (add_lt_add_iff_left 1).mpr l
  have low (x : Iio (ω ^ (ω : Ordinal.{u}))) : lift K x < ω ^ (ω : Ordinal.{u}) := by
    refine (lift_strict hK x.2).trans_eq ?_
    rw [lift_pw hK]; change ω ^ (1 + ω : Ordinal.{u}) = _; rw [one_add_omega0]
  let g : Iio (ω ^ (ω : Ordinal.{u})) → Iio (ω ^ (ω : Ordinal.{u})) := fun x => ⟨lift K x, low x⟩
  have G := lift_emb (H := id) strictMono_id hK (fun _ => rfl) (fun e _ => ⟨e, rfl⟩) low
  have hid : mv.{u} [] id = id := mv_id (by simp [sm]) fun _ => rfl
  have he' : CopyN (mv.{u} [] id) Q.1 (g ∘ e) := by
    have he : CopyN (mv.{u} [] id) Q.1 e := he
    refine ⟨⟨scales_copy G.1 Q.2.1 he.1.1, fun i hi => G.2.1 _ (he.1.2 i hi)⟩, fun i j r => ?_⟩
    have q := he.2 i j r
    rw [hid] at q ⊢
    change lift K (e i) = lift K (e j)
    exact congrArg (lift K) q
  have hd : CopyE (fun x : Ordinal.{u} => β + x) P.1 ((g ∘ e) ∘ t) := H (g ∘ e) he'
  have ce (i) : c i = e (t i) := congrFun ec i
  have p := hd.1.2 (s 0) (s 1) ((copyE_iff (addS β) hc _ _).mp (by rw [← ex, ← ey]; exact add_zero β))
  have q : β + lift K (e (t (s 0))) = lift K (e (t (s 1))) := p
  rw [← ce, ← ce, ← ex, ← ey] at q
  change β + lift K 0 = lift K β at q
  rw [lift_zero hK, add_zero] at q
  -- 1 + ε for the leading exponent
  have a1 : ω ^ log ω β ≤ β := opow_log_le_self ω h0
  have a2 : β < ω ^ Order.succ (log ω β) := lt_opow_succ_log_self one_lt_omega0 β
  have a3 : ω ^ (1 + log ω β) ≤ β := ((lift_pw hK _).symm.trans_le ((lift_strict hK).monotone a1)).trans_eq q.symm
  have a4 := (opow_lt_opow_iff_right one_lt_omega0).mp (a3.trans_lt a2)
  have fin : log ω β < ω := (opow_lt_opow_iff_right one_lt_omega0).mp (a1.trans_lt hβ)
  obtain ⟨m, hm⟩ := lt_omega0.mp fin
  rw [hm, Order.succ_eq_add_one] at a4
  have : 1 + m < m + 1 := by exact_mod_cast a4
  omega

/-! ### A map for which only `Passes` fails -/

/-- Like `spike`, with ω^x + 2 in place of ω^x + 1. -/
noncomputable def spk (x : Ordinal.{u}) : Ordinal.{u} := ω ^ x + if x = ω ^ (2 : Ordinal.{u}) + ω ^ (1 : Ordinal.{u}) ∨ x = ω ^ (3 : Ordinal.{u}) + ω ^ (0 : Ordinal.{u}) then 0 else 2

theorem spk_strict : StrictMono spk.{u} := by
  intro x y l
  have y0 : y ≠ 0 := (lt_of_le_of_lt zero_le l).ne'
  have a : (ω : Ordinal.{u}) ^ x < ω ^ y := (opow_lt_opow_iff_right one_lt_omega0).mpr l
  have b : (ω : Ordinal.{u}) ^ x + 2 < ω ^ y := by
    have := (pw_limit y0).succ_lt ((pw_limit y0).succ_lt a)
    rwa [Order.succ_eq_add_one, Order.succ_eq_add_one, add_assoc, one_add_one_eq_two] at this
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ b) le_self_add
  exact (add_le_add_iff_left _).mpr (by split_ifs <;> simp)

/-- A value is ω^x for a special x, or ends in 2. -/
theorem spk_val {x v : Ordinal.{u}} (e : spk x = v) : (x = ω ^ (2 : Ordinal.{u}) + ω ^ (1 : Ordinal.{u}) ∨ x = ω ^ (3 : Ordinal.{u}) + ω ^ (0 : Ordinal.{u})) ∧ v = ω ^ x ∨ v = ω ^ x + 2 := by
  rw [spk] at e
  split_ifs at e with h
  · exact Or.inl ⟨h, by rw [← e, add_zero]⟩
  · exact Or.inr e.symm

/-- x + 2 is no sum of at most two powers, the second one smaller. -/
theorem not_two {x a : Ordinal.{u}} : ω ^ x + 2 ≠ ω ^ a := by
  intro h
  rcases eq_or_ne a 0 with rfl | n
  · rw [opow_zero] at h
    have : (1 : Ordinal.{u}) + 1 ≤ 1 := by
      refine le_trans ?_ h.le
      exact add_le_add (Order.one_le_iff_pos.mpr (pw_pos x)) one_le_two
    exact absurd this (not_le.mpr (lt_add_of_pos_right _ one_pos))
  · have := pw_limit n
    rw [← h, ← one_add_one_eq_two, ← add_assoc, ← Order.succ_eq_add_one] at this
    exact Order.not_isSuccLimit_succ _ this

theorem not_two' {x a c : Ordinal.{u}} : ω ^ x + 2 ≠ ω ^ c + ω ^ a := by
  intro h
  rcases eq_or_ne a 0 with rfl | n
  · rw [opow_zero, ← one_add_one_eq_two, ← add_assoc, ← Order.succ_eq_add_one, ← Order.succ_eq_add_one] at h
    have h := Order.succ_injective h
    rcases eq_or_ne c 0 with rfl | n
    · rw [opow_zero] at h
      exact absurd h (ne_of_gt (lt_of_le_of_lt (Order.one_le_iff_pos.mpr (pw_pos x)) (Order.lt_succ _)))
    · have := pw_limit n
      rw [← h] at this; exact Order.not_isSuccLimit_succ _ this
  · have := (isSuccLimit_add _ (pw_limit n) : Order.IsSuccLimit (ω ^ c + ω ^ a : Ordinal.{u}))
    rw [← h, ← one_add_one_eq_two, ← add_assoc, ← Order.succ_eq_add_one] at this
    exact Order.not_isSuccLimit_succ _ this

/-- **For this map a pattern of `rep` occurs that has no least copy.** -/
theorem spk_not_least : ∃ (α : Ordinal.{u}), ¬ (rep spk.{u}).Least α := by
  obtain ⟨D, G, s, R⟩ := exists_dat [0, 1, 0, 2] (by
    intro t ht
    have ht : t < 4 := ht
    interval_cases t
    · exact Or.inl rfl
    · exact Or.inr ⟨0, by simp, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨1, by simp, rfl⟩)
  have s : D.1 = 5 := s
  have GP : GoodN (D, [(3, 4)]) := ⟨G, fun p hp => by obtain rfl := List.mem_singleton.mp hp; dsimp only; omega⟩
  have R' : rankOf D = [0, 1, 0, 2] := (rankOf_spec G).unique R
  let α : Ordinal.{u} := ω ^ (ω ^ (4 : Ordinal.{u}))
  refine ⟨α, fun H => ?_⟩
  -- the two copies
  have mk (a c : Ordinal.{u}) (l : a < c) (k : c < 4) (h : ω ^ c + ω ^ a = ω ^ (2 : Ordinal.{u}) + ω ^ (1 : Ordinal.{u}) ∨ ω ^ c + ω ^ a = ω ^ (3 : Ordinal.{u}) + ω ^ (0 : Ordinal.{u})) :
      ∃ x : Fin D.1 → Iio α, CopyE spk (D, [(3, 4)]) x ∧ (x ⟨1, by omega⟩ : Ordinal.{u}) = ω ^ a ∧ (x ⟨2, by omega⟩ : Ordinal.{u}) = ω ^ c := by
    have p4 : (ω : Ordinal.{u}) ^ c + ω ^ a < ω ^ (4 : Ordinal.{u}) :=
      isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr k) ((opow_lt_opow_iff_right one_lt_omega0).mpr (l.trans k))
    have lc : c < ω ^ c + ω ^ a := (le_pw c).trans_lt (lt_add_of_pos_right _ (pw_pos a))
    obtain ⟨V, hV, E⟩ := exists_strict 3 (fun i => if i = 0 then a else if i = 1 then c else ω ^ c + ω ^ a) (by
      intro i hi j hj q
      interval_cases i <;> interval_cases j <;> try omega
      · simpa using l
      · simpa using l.trans lc
      · simpa using lc)
    have e0 : V 0 = a := by simpa using E 0 (by omega)
    have e1 : V 1 = c := by simpa using E 1 (by omega)
    have e2 : V 2 = ω ^ c + ω ^ a := by simpa using E 2 (by omega)
    obtain ⟨v1, v2, v3, v4⟩ := four hV
    have sm (i : ℕ) : plc V [0, 1, 0, 2] i < α := by
      refine sm_lt (right_nl hV) fun t ht => ?_
      have : t < 3 := by have := List.mem_of_mem_take ht; simp at this; omega
      refine lt_of_le_of_lt (hV.monotone (show t ≤ 2 by omega)) ?_
      rw [e2]; exact p4
    -- a special x is larger than the exponents below 4
    have big {x : Ordinal.{u}} (hx : x = ω ^ (2 : Ordinal.{u}) + ω ^ (1 : Ordinal.{u}) ∨ x = ω ^ (3 : Ordinal.{u}) + ω ^ (0 : Ordinal.{u})) : 4 ≤ x := by
      have w (e : Ordinal.{u}) (he : e ≠ 0) (r : Ordinal.{u}) : 4 ≤ ω ^ e + r := by
        refine le_trans (natCast_lt_omega0 4).le (le_trans ?_ le_self_add)
        calc ω = ω ^ (1 : Ordinal.{u}) := (opow_one _).symm
          _ ≤ _ := opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.mpr he)
      rcases hx with rfl | rfl
      · exact w _ two_ne_zero _
      · exact w _ three_ne_zero _
    refine ⟨fun i => ⟨_, sm i.val⟩, (copyE_val GP _).mpr ⟨V, ⟨hV, fun p hp => ?_, fun j hj => ?_⟩, fun i => by rw [R']⟩, by change plc V _ 1 = _; rw [v1, e0], by change plc V _ 2 = _; rw [v2, e1]⟩
    · obtain rfl := List.mem_singleton.mp hp
      dsimp only
      rw [R', v3, v4, e0, e1, e2, spk, if_pos h, add_zero]
    · rintro ⟨z, e⟩
      have hj : j < 5 := by change j < D.1 at hj; omega
      dsimp only at e
      rw [R'] at e
      interval_cases j
      · exfalso
        have : spk z = 0 := e.trans (by simp [plc, MainMeasSum.sm])
        exact absurd this ((pw_pos z).trans_le le_self_add).ne'
      · exfalso
        rcases spk_val e with ⟨hz, e⟩ | e
        · rw [v1] at e
          have := (opow_right_inj one_lt_omega0).mp e
          rw [e0] at this
          exact absurd (big hz) (not_le.mpr (this ▸ l.trans k))
        · rw [v1] at e; exact not_two e.symm
      · exfalso
        rcases spk_val e with ⟨hz, e⟩ | e
        · rw [v2] at e
          have := (opow_right_inj one_lt_omega0).mp e
          rw [e1] at this
          exact absurd (big hz) (not_le.mpr (this ▸ k))
        · rw [v2] at e; exact not_two e.symm
      · exfalso
        rcases spk_val e with ⟨hz, e⟩ | e
        · rw [v3] at e
          have a1 : ω ^ V 1 + ω ^ V 0 < ω ^ (4 : Ordinal.{u}) := by rw [e0, e1]; exact p4
          rw [e] at a1
          exact absurd (big hz) (not_le.mpr ((opow_lt_opow_iff_right one_lt_omega0).mp a1))
        · rw [v3] at e; exact not_two' e.symm
      · exact ⟨3, by simp⟩
  obtain ⟨x, hx, x1, x2⟩ := mk 1 2 one_lt_two (by exact_mod_cast (show 2 < 4 by omega)) (Or.inl rfl)
  obtain ⟨y, hy, y1, y2⟩ := mk 0 3 (by exact_mod_cast (show 0 < 3 by omega)) (by exact_mod_cast (show 3 < 4 by omega)) (Or.inr rfl)
  obtain ⟨(c : Fin D.1 → Iio α), hc⟩ := H ⟨_, GP⟩ ⟨x, hx⟩
  obtain ⟨V, hV, eq, E⟩ := (copyN_iff GP R c).mp hc.1.1
  obtain ⟨v1, v2, v3, v4⟩ := four hV
  have l1 : V 0 ≤ 0 := by
    have : (c ⟨1, by omega⟩ : Ordinal.{u}) ≤ y ⟨1, by omega⟩ := hc.2 y hy _
    rw [E, y1, v1] at this; exact (opow_le_opow_iff_right one_lt_omega0).mp this
  have l2 : V 1 ≤ 2 := by
    have : (c ⟨2, by omega⟩ : Ordinal.{u}) ≤ x ⟨2, by omega⟩ := hc.2 x hx _
    rw [E, x2, v2] at this; exact (opow_le_opow_iff_right one_lt_omega0).mp this
  have e := eq (3, 4) (List.mem_singleton.mpr rfl)
  dsimp only at e
  rw [v3, v4] at e
  have z0 : V 0 = 0 := le_antisymm l1 zero_le
  have up : (ω : Ordinal.{u}) ^ V 1 + ω ^ V 0 < ω ^ (2 : Ordinal.{u}) + ω ^ (1 : Ordinal.{u}) := by
    rw [z0]
    refine lt_of_le_of_lt (add_le_add_left (opow_le_opow_right omega0_pos l2) _) ((add_lt_add_iff_left _).mpr ?_)
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr one_pos
  have big : (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) + ω ^ (1 : Ordinal.{u}) < ω ^ (3 : Ordinal.{u}) + ω ^ (0 : Ordinal.{u}) := by
    refine lt_of_lt_of_le (isPrincipal_add_omega0_opow (3 : Ordinal.{u}) ?_ ?_) le_self_add <;> refine (opow_lt_opow_iff_right one_lt_omega0).mpr ?_
    · exact_mod_cast (show 2 < 3 by omega)
    · exact_mod_cast (show 1 < 3 by omega)
  rcases spk_val e with ⟨q | q, -⟩ | q
  · exact absurd q up.ne
  · exact absurd q (up.trans big).ne
  · exact not_two q.symm

/-- **All clauses of `closed_rep` except the first hold for this map, the first fails**, and not all worlds agree. -/
theorem spk_rep : ¬ (rep spk.{u}).Passes ∧ (¬ ∀ α β, (rep spk.{u}).Agree α β) ∧
    (∀ (α : Ordinal.{u}) (A : Set (Iio α)), (A.Finite ∧ (A = ∅ ∨ ClS spk A)) ↔ ∃ (P : (rep spk.{u}).Pat) (c : Fin ((rep spk.{u}).size P) → Iio α), (rep spk.{u}).Copy P α c ∧ Set.range c = A) ∧
    (∀ (α β : Ordinal.{u}) (A : Set (Iio α)) (B : Set (Iio β)), A.Finite → ClS spk A → ClS spk B →
      ((∃ (P : (rep spk.{u}).Pat) (c : Fin ((rep spk.{u}).size P) → Iio α) (d : Fin ((rep spk.{u}).size P) → Iio β), (rep spk.{u}).Copy P α c ∧ (rep spk.{u}).Copy P β d ∧ Set.range c = A ∧ Set.range d = B) ↔ IsoS spk A B)) ∧
    (∀ α β : Ordinal.{u}, (rep spk.{u}).Recover α β) ∧
    (∀ (α : Ordinal.{u}) (F : Set (Iio α)), F.Finite → ∃ A : Set (Iio α), A.Finite ∧ ClS spk A ∧ F ⊆ A ∧ (∀ B, ClS spk B → F ⊆ B → A ⊆ B) ∧ ∀ a ∈ A, (a : Ordinal.{u}) = 0 ∨ ∃ x ∈ F, a ≤ x) ∧
    (rep spk.{u}).Lies ∧ (rep spk.{u}).Few := by
  obtain ⟨α, h⟩ := spk_not_least.{u}
  have hS := spk_strict.{u}
  exact ⟨fun H => h (H.2.1 α), fun H => h (rep_agree_iff.mp H α), fun α A => rep_closed hS A, fun α β A B hA cA cB => rep_iso hS hA (Or.inr cA) (Or.inr cB), rep_recover hS,
    fun α F hF => exists_hullE hS hF, rep_lies hS, rep_few⟩

/-! ### The restriction theorem -/

/-- **The restriction of a pattern to some of its places does not meet the hypothesis of `closed_parts`.** Here S = ω·ξ, one place. -/
theorem restr_not_inv : ∃ (P : (rep fun x : Ordinal.{u} => ω * x).Pat) (t : Fin 1 → Fin ((rep fun x : Ordinal.{u} => ω * x).size P)),
    ¬ ∀ (Q : (rep fun x : Ordinal.{u} => ω * x).Pat) (α β : Ordinal.{u}) (c : Fin ((rep fun x : Ordinal.{u} => ω * x).size Q) → Iio α) (d : Fin ((rep fun x : Ordinal.{u} => ω * x).size Q) → Iio β)
      (s : Fin 1 → Fin ((rep fun x : Ordinal.{u} => ω * x).size Q)), (rep fun x : Ordinal.{u} => ω * x).Copy Q α c → (rep fun x : Ordinal.{u} => ω * x).Copy Q β d →
        (∃ e, (rep fun x : Ordinal.{u} => ω * x).Copy P α e ∧ c ∘ s = e ∘ t) → ∃ e, (rep fun x : Ordinal.{u} => ω * x).Copy P β e ∧ d ∘ s = e ∘ t := by
  obtain ⟨α, β, g, x, hg, ex, eg⟩ := mul_moves.{u}
  have l : ω ^ (ω : Ordinal.{u}) < ω ^ (ω + 1 : Ordinal.{u}) := (opow_lt_opow_iff_right one_lt_omega0).mpr (lt_add_of_pos_right _ one_pos)
  have fix (e : Ordinal.{u}) (he : ω ≤ e) : ω * ω ^ e = ω ^ e := by
    calc ω * ω ^ e = ω ^ (1 : Ordinal.{u}) * ω ^ e := by rw [opow_one]
      _ = _ := by rw [← opow_add, one_add_of_omega0_le he]
  -- a pattern with ω^ω and ω^(ω+1)
  obtain ⟨P, (e : Fin P.1.1.1 → Iio β), t, he, et, -⟩ := hull_copyE mulS (m := 2) (by omega) ![⟨ω ^ (ω : Ordinal.{u}), by rw [← eg] at l; exact l.trans (g x).2⟩, g x]
  have he : CopyE (fun x : Ordinal.{u} => ω * x) P.1 e := he
  have e0 : (e (t 0) : Ordinal.{u}) = ω ^ (ω : Ordinal.{u}) := (congrArg (fun z : Iio β => (z : Ordinal.{u})) (congrFun et 0)).symm
  have e1 : g x = e (t 1) := congrFun et 1
  -- the pattern of ω^ω alone
  obtain ⟨Q, (c : Fin Q.1.1.1 → Iio α), s, hc, es, -⟩ := hull_copyE mulS (m := 1) (by omega) fun _ => x
  have s0 : x = c (s 0) := congrFun es 0
  refine ⟨P, fun _ => t 1, fun H => ?_⟩
  obtain ⟨(f : Fin P.1.1.1 → Iio α), hf, ef⟩ := H Q β α (g ∘ c) c (fun _ => s 0) ((rep_recover mulS α β g).mpr hg Q c hc) hc ⟨e, he, funext fun _ => by change g (c (s 0)) = e (t 1); rw [← s0, e1]⟩
  have hf : CopyE (fun x : Ordinal.{u} => ω * x) P.1 f := hf
  have f1 : f (t 1) = x := (congrFun ef 0).symm.trans s0.symm
  have lt : t 0 < t 1 := he.1.1.1.1.lt_iff_lt.mp (Subtype.coe_lt_coe.mp (by rw [e0, ← e1, eg]; exact l))
  have f0 : (f (t 0) : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := by rw [← ex, ← f1]; exact hf.1.1.1.1 lt
  have loop := hf.1.2 (t 0) (t 0) ((copyE_iff mulS he _ _).mp (by rw [e0]; exact fix ω le_rfl))
  refine absurd (mul_fix_big loop fun z => ?_) (not_le.mpr f0)
  have := (copy_zero he.1 _).mpr ((copy_zero hf.1 _).mp z)
  rw [e0] at this
  exact (pw_pos _).ne' this

/-- **A restriction theorem with a weaker hypothesis.** Φ holds for a tuple only because some pattern around it says so: this covers restrictions of patterns to any places, and all properties in
`closed_parts`. Then there is one finite list for all worlds such that these parts of all copies have Φ, each minimal tuple is such a part of a least copy, and below each tuple with Φ there is one. -/
theorem gen_parts {S : Ordinal.{u} → Ordinal.{u}} (L : ∀ α : Ordinal.{u}, (rep S).Least α) {m : ℕ} (Φ : ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop)
    (gen : ∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), Φ α ρ → ∃ (P : (rep S).Pat) (c : Fin ((rep S).size P) → Iio α) (s : Fin m → Fin ((rep S).size P)), (rep S).Copy P α c ∧ ρ = c ∘ s ∧
      ∀ (β : Ordinal.{u}) (d : Fin ((rep S).size P) → Iio β), (rep S).Copy P β d → Φ β (d ∘ s)) :
    ∃ T : Set (Σ P : (rep S).Pat, Fin m → Fin ((rep S).size P)), T.Finite ∧
      (∀ q ∈ T, ∀ (α : Ordinal.{u}) (c : Fin ((rep S).size q.1) → Iio α), (rep S).Copy q.1 α c → Φ α (c ∘ q.2)) ∧
      (∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), Minimal (Φ α) ρ → ∃ q ∈ T, ∃ c : Fin ((rep S).size q.1) → Iio α, (rep S).LeastCopy q.1 α c ∧ ρ = c ∘ q.2) ∧
      ∀ (α : Ordinal.{u}) (ρ : Fin m → Iio α), Φ α ρ → ∃ q ∈ T, ∃ c : Fin ((rep S).size q.1) → Iio α, (rep S).LeastCopy q.1 α c ∧ ∀ i, c (q.2 i) ≤ ρ i := by
  classical
  -- Φ goes up to longer worlds
  have up {α β : Ordinal.{u}} (l : α ≤ β) {ρ : Fin m → Iio α} (h : Φ α ρ) : Φ β fun i => ⟨ρ i, lt_of_lt_of_le (ρ i).2 l⟩ := by
    obtain ⟨P, c, s, hc, rfl, H⟩ := gen α ρ h
    exact H β _ (copyE_up (x := c) (y := fun i => (⟨c i, lt_of_lt_of_le (iio_lt (α := α) (c i)) l⟩ : Iio β)) P.2.1 (fun _ => rfl) hc)
  -- tuples of ordinals that are minimal at their first world
  let A : Set ((Fin m → Ordinal.{u}) × Ordinal.{u}) := {q | ∃ h : ∀ i, q.1 i < q.2, Minimal (Φ q.2) (fun i => ⟨q.1 i, h i⟩) ∧ ∀ β < q.2, ∀ h' : ∀ i, q.1 i < β, ¬ Φ β fun i => ⟨q.1 i, h' i⟩}
  have anti : IsAntichain (· ≤ ·) A := by
    rintro ⟨μ, a⟩ ⟨h, h1, h2⟩ ⟨ν, b⟩ ⟨k, k1, k2⟩ ne ⟨l1, l2⟩
    refine ne ?_
    dsimp only at h h1 h2 k k1 k2 l1 l2
    have p := up l2 h1.prop
    have q := k1.le_of_le p (fun i => l1 i)
    have e : μ = ν := le_antisymm l1 fun i => q i
    subst e
    rcases l2.eq_or_lt with rfl | l
    · rfl
    · exact absurd h1.prop (k2 a l h)
  have fA : A.Finite := WellQuasiOrderedLE.finite_of_isAntichain anti
  have pick (q : A) : ∃ r : Σ P : (rep S).Pat, Fin m → Fin ((rep S).size P), (∃ c : Fin ((rep S).size r.1) → Iio q.1.2, (rep S).Copy r.1 q.1.2 c ∧ ∀ i, (c (r.2 i) : Ordinal.{u}) = q.1.1 i) ∧
      ∀ (β : Ordinal.{u}) (d : Fin ((rep S).size r.1) → Iio β), (rep S).Copy r.1 β d → Φ β (d ∘ r.2) := by
    obtain ⟨h, h1, -⟩ := q.2
    obtain ⟨P, c, s, hc, e, H⟩ := gen _ _ h1.prop
    exact ⟨⟨P, s⟩, ⟨c, hc, fun i => (congrArg (fun z : Iio q.1.2 => (z : Ordinal.{u})) (congrFun e i)).symm⟩, H⟩
  choose r hr1 hr2 using pick
  have := fA.to_subtype
  have second (α : Ordinal.{u}) (ρ : Fin m → Iio α) (h : Minimal (Φ α) ρ) : ∃ q ∈ Set.range r, ∃ c : Fin ((rep S).size q.1) → Iio α, (rep S).LeastCopy q.1 α c ∧ ρ = c ∘ q.2 := by
    -- the first world of ρ
    obtain ⟨a, ⟨ha, pa⟩, mn⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{u})) {a | ∃ h : ∀ i, (ρ i : Ordinal.{u}) < a, Φ a fun i => ⟨ρ i, h i⟩} ⟨α, fun i => (ρ i).2, h.prop⟩
    have la : a ≤ α := not_lt.mp (mn α ⟨fun i => (ρ i).2, h.prop⟩)
    let q : A := ⟨(fun i => (ρ i : Ordinal.{u}), a), ha, ⟨pa, fun σ hσ l i => (h.le_of_le (up la hσ) (fun i => l i)) i⟩, fun β l h' p => mn β ⟨h', p⟩ l⟩
    obtain ⟨c, hc, ec⟩ := hr1 q
    have hc' : (rep S).Copy (r q).1 α fun i => (⟨c i, lt_of_lt_of_le (iio_lt (α := a) (c i)) la⟩ : Iio α) := copyE_up (x := c) (r q).1.2.1 (fun _ => rfl) hc
    obtain ⟨d, hd⟩ := L α _ ⟨_, hc'⟩
    have low : d ∘ (r q).2 ≤ ρ := fun i => (hd.2 _ hc' _).trans (Subtype.coe_le_coe.mp (ec i).le)
    exact ⟨_, ⟨q, rfl⟩, d, hd, le_antisymm (h.le_of_le (hr2 q α d hd.1) low) low⟩
  refine ⟨Set.range r, Set.finite_range r, ?_, second, fun α ρ h => ?_⟩
  · rintro _ ⟨q, rfl⟩ α d hd; exact hr2 q α d hd
  · obtain ⟨μ, l, hμ⟩ := exists_minimal_le_of_wellFoundedLT (Φ α) ρ h
    obtain ⟨q, hq, c, hc, rfl⟩ := second α μ hμ
    exact ⟨q, hq, c, hc, fun i => l i⟩

/-- The hypothesis of `closed_parts` implies the one of `gen_parts`. -/
theorem gen_of_inv {S : Ordinal.{u} → Ordinal.{u}} (hS : StrictMono S) {m : ℕ} (hm : 0 < m) (Φ : ∀ α : Ordinal.{u}, (Fin m → Iio α) → Prop)
    (inv : ∀ (P : (rep S).Pat) (α β : Ordinal.{u}) (c : Fin ((rep S).size P) → Iio α) (d : Fin ((rep S).size P) → Iio β) (s : Fin m → Fin ((rep S).size P)),
      (rep S).Copy P α c → (rep S).Copy P β d → Φ α (c ∘ s) → Φ β (d ∘ s)) (α : Ordinal.{u}) (ρ : Fin m → Iio α) (h : Φ α ρ) :
    ∃ (P : (rep S).Pat) (c : Fin ((rep S).size P) → Iio α) (s : Fin m → Fin ((rep S).size P)), (rep S).Copy P α c ∧ ρ = c ∘ s ∧
      ∀ (β : Ordinal.{u}) (d : Fin ((rep S).size P) → Iio β), (rep S).Copy P β d → Φ β (d ∘ s) := by
  obtain ⟨P, c, s, hc, rfl, -⟩ := hull_copyE hS hm ρ
  exact ⟨P, c, s, hc, rfl, fun β d hd => inv P α β c d s hc hd h⟩

/-- So do the restrictions of a pattern to any places. -/
theorem gen_of_restr {S : Ordinal.{u} → Ordinal.{u}} {m : ℕ} (P : (rep S).Pat) (s : Fin m → Fin ((rep S).size P)) (α : Ordinal.{u}) (ρ : Fin m → Iio α) (h : ∃ c, (rep S).Copy P α c ∧ ρ = c ∘ s) :
    ∃ (Q : (rep S).Pat) (c : Fin ((rep S).size Q) → Iio α) (t : Fin m → Fin ((rep S).size Q)), (rep S).Copy Q α c ∧ ρ = c ∘ t ∧
      ∀ (β : Ordinal.{u}) (d : Fin ((rep S).size Q) → Iio β), (rep S).Copy Q β d → ∃ c, (rep S).Copy P β c ∧ d ∘ t = c ∘ s := by
  obtain ⟨c, hc, e⟩ := h
  exact ⟨P, c, s, hc, e, fun β d hd => ⟨d, hd, rfl⟩⟩

/-! ### The closure does not see what the embeddings see -/

/-- **S = ω² + ξ, the world ω³ + 1**: 0, 1, ω³ and 0, ω, ω³ are copies of one pattern, but every embedding of this world fixes 1 and ω. So "x = 1" is kept and reflected, and no closed set
0, x, ω³ shows it. -/
theorem types_miss : ∃ (P : (rep fun x : Ordinal.{u} => ω ^ (2 : Ordinal.{u}) + x).Pat) (c d : Fin ((rep fun x : Ordinal.{u} => ω ^ (2 : Ordinal.{u}) + x).size P) → Iio (ω ^ (3 : Ordinal.{u}) + 1))
    (i : Fin ((rep fun x : Ordinal.{u} => ω ^ (2 : Ordinal.{u}) + x).size P)), (rep fun x : Ordinal.{u} => ω ^ (2 : Ordinal.{u}) + x).Copy P (ω ^ (3 : Ordinal.{u}) + 1 : Ordinal.{u}) c ∧
      (rep fun x : Ordinal.{u} => ω ^ (2 : Ordinal.{u}) + x).Copy P (ω ^ (3 : Ordinal.{u}) + 1 : Ordinal.{u}) d ∧ (c i : Ordinal.{u}) = 1 ∧ (d i : Ordinal.{u}) = ω ∧
      ∀ (β : Ordinal.{u}) (g : Iio (ω ^ (3 : Ordinal.{u}) + 1) → Iio β), (rep fun x : Ordinal.{u} => ω ^ (2 : Ordinal.{u}) + x).Emb (ω ^ (3 : Ordinal.{u}) + 1 : Ordinal.{u}) β g →
        (g (c i) : Ordinal.{u}) = 1 ∧ (g (d i) : Ordinal.{u}) = ω := by
  have c12 : (1 : Ordinal.{u}) < 2 := one_lt_two
  have c23 : (2 : Ordinal.{u}) < 3 := by exact_mod_cast (show 2 < 3 by omega)
  have c03 : (0 : Ordinal.{u}) < 3 := zero_lt_two.trans c23
  have p {a b : Ordinal.{u}} (l : a < b) : (ω : Ordinal.{u}) ^ a < ω ^ b := (opow_lt_opow_iff_right one_lt_omega0).mpr l
  have top : ω ^ (3 : Ordinal.{u}) < ω ^ (3 : Ordinal.{u}) + 1 := lt_add_of_pos_right _ one_pos
  obtain ⟨D, G, s, R⟩ := exists_chain 2
  have GP : GoodN (D, [(2, 2)]) := ⟨G, fun p hp => by obtain rfl := List.mem_singleton.mp hp; dsimp only; omega⟩
  have R' : rankOf D = [0, 1] := (rankOf_spec G).unique R
  have mk (a : Ordinal.{u}) (l : a < 2) : ∃ x : Fin D.1 → Iio (ω ^ (3 : Ordinal.{u}) + 1), CopyE (fun x => ω ^ (2 : Ordinal.{u}) + x) (D, [(2, 2)]) x ∧ (x ⟨1, by omega⟩ : Ordinal.{u}) = ω ^ a := by
    obtain ⟨V, hV, E⟩ := exists_strict 2 (fun i => if i = 0 then a else 3) (by
      intro i hi j hj q
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      simpa using l.trans c23)
    have e0 : V 0 = a := by simpa using E 0 (by omega)
    have e1 : V 1 = 3 := by simpa using E 1 (by omega)
    have v0 : plc V [0, 1] 0 = 0 := by simp [plc, sm]
    have v1 : plc V [0, 1] 1 = ω ^ a := by simp [plc, sm, e0]
    have v2 : plc V [0, 1] 2 = ω ^ (3 : Ordinal.{u}) := by
      rw [plc_succ V _ (by simp), v1]
      simp only [List.getD_cons_succ, List.getD_cons_zero, e1]
      exact pw_absorb (p (l.trans c23)) le_rfl
    have sm (i : ℕ) (hi : i < 3) : plc V [0, 1] i < ω ^ (3 : Ordinal.{u}) + 1 := by
      interval_cases i
      · rw [v0]; exact (pw_pos _).trans top
      · rw [v1]; exact (p (l.trans c23)).trans top
      · rw [v2]; exact top
    refine ⟨fun i => ⟨_, sm i.val (by omega)⟩, (copyE_val GP _).mpr ⟨V, ⟨hV, fun q hq => ?_, fun j hj => ?_⟩, fun i => by rw [R']⟩, v1⟩
    · obtain rfl := List.mem_singleton.mp hq
      dsimp only
      rw [R', v2]; exact pw_absorb (p c23) le_rfl
    · rintro ⟨z, e⟩
      have hj : j < 3 := by change j < D.1 at hj; omega
      dsimp only at e
      rw [R'] at e
      interval_cases j
      · exact absurd (e.trans v0) ((pw_pos _).trans_le le_self_add).ne'
      · exact absurd (le_self_add.trans_eq (e.trans v1)) (not_le.mpr (p l))
      · exact ⟨2, by simp⟩
  obtain ⟨c, hc, c1⟩ := mk 0 zero_lt_two
  obtain ⟨d, hd, d1⟩ := mk 1 c12
  rw [opow_zero] at c1
  rw [opow_one] at d1
  refine ⟨⟨_, GP⟩, c, d, ⟨1, by change 1 < D.1; omega⟩, hc, hd, c1, d1, fun β g hg => ?_⟩
  obtain ⟨⟨h, h1, h2⟩, g0, g1, -⟩ := hg
  have lt (a : Ordinal.{u}) (l : a ≤ 2) : (0 : Ordinal.{u}) + ω ^ a < ω ^ (3 : Ordinal.{u}) + 1 := by rw [zero_add]; exact (p (l.trans_lt c23)).trans top
  have z : (0 : Ordinal.{u}) < ω ^ (3 : Ordinal.{u}) + 1 := (pw_pos _).trans top
  have val (a : Ordinal.{u}) (l : a ≤ 2) : (g ⟨0 + ω ^ a, lt a l⟩ : Ordinal.{u}) = ω ^ h a := by
    rw [h2 ⟨0, z⟩ a (lt a l), g0 ⟨0, z⟩ rfl, zero_add]
  have mem (a : Ordinal.{u}) (l : a ≤ 2) : a ∈ {ε : Ordinal.{u} | ω ^ ε < ω ^ (3 : Ordinal.{u}) + 1} := (p (l.trans_lt c23)).trans top
  -- the exponent 2 is fixed
  have k2 : h 2 = 2 := by
    have := g1 ⟨0, z⟩ ⟨0 + ω ^ (2 : Ordinal.{u}), lt 2 le_rfl⟩ (by simp)
    rw [val 2 le_rfl, g0 ⟨0, z⟩ rfl] at this
    replace this : ω ^ (2 : Ordinal.{u}) + 0 = ω ^ h 2 := this
    rw [add_zero] at this
    exact ((opow_right_inj one_lt_omega0).mp this).symm
  have a1 : h 1 < 2 := by rw [← k2]; exact h1 (mem 1 c12.le) (mem 2 le_rfl) c12
  have a0 : h 0 < h 1 := h1 (mem 0 zero_le) (mem 1 c12.le) one_pos
  have b1 : h 1 ≤ 1 := by rw [← one_add_one_eq_two, ← Order.succ_eq_add_one] at a1; exact Order.lt_succ_iff.mp a1
  have k0 : h 0 = 0 := Order.lt_one_iff.mp (a0.trans_le b1)
  have k1 : h 1 = 1 := le_antisymm b1 (Order.one_le_iff_pos.mpr (zero_le.trans_lt a0))
  constructor
  · have e : c ⟨1, by omega⟩ = ⟨0 + ω ^ (0 : Ordinal.{u}), lt 0 zero_le⟩ := Subtype.ext (by rw [c1]; simp)
    change (g (c ⟨1, _⟩) : Ordinal.{u}) = 1
    rw [e, val 0 zero_le, k0, opow_zero]
  · have e : d ⟨1, by omega⟩ = ⟨0 + ω ^ (1 : Ordinal.{u}), lt 1 c12.le⟩ := Subtype.ext (by rw [d1]; simp)
    change (g (d ⟨1, _⟩) : Ordinal.{u}) = ω
    rw [e, val 1 c12.le, k1, opow_one]

end LogicUnity.CrossRepo.MainBenchMrp
