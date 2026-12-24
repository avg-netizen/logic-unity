import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpExt
import LogicUnity.CrossRepo.RoadCrossRootMainBenchCttNamed

/-! Second reading of `named-rep`. Scratch, not part of the library. -/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb pw_limit sm_lt)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc plc_succ cast_strict right_nl lnorm)
open LogicUnity.CrossRepo.MainBench (Level)
open LogicUnity.CrossRepo.MainBenchCtt

set_option autoImplicit false
universe u

/-! ### 2. Definitions -/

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

/-! ### 4. Own and News -/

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

end LogicUnity.CrossRepo.MainBenchMrp
