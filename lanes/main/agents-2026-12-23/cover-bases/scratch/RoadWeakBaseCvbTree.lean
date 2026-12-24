import LogicUnity.CrossRepo.RoadWeakBaseBatBnd
import LogicUnity.CrossRepo.RoadWeakBaseRcoCov

/-!
# WEAK BASE, covering over any base step, part 1: the rows determine the tree, and equal rows do not depend on the step, in every model of RCA₀

S, S′ are base steps as in `RoadWeakBaseBatRow` (`Base`, with the conditions stated there). `ts p`: the tree of the source p, the raises in front of a seed left out (`RoadWeakBaseRcoTree`); no step occurs in it.

* `rows_mov`: two moves with the same rows over S: the operands have the same rows, the words have the same length, and letter by letter they name kids with the same rows, or the same earlier event (`Lr`).
* **`tree_rows`**: legal sources with the same rows over S, at a level k, have the same tree.
* `wr_congr`: the converse for the blocks. **`rows_change`**: legal sources with the same rows over S at the level k have the same rows over S′ at the level k.
No order and no rank occurs.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Cvb
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0 Urd Bat Rco

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {L K K' o d d' p q k l m n w w' xs P Q : 𝔐.N} {S S' : Base 𝔐}

theorem rai_ne (c : p = rai (tl p)) : p ≠ 0 := fun k => by rw [k] at c; exact cons_ne _ _ c.symm
theorem mov_ne (h : Mo p) : p ≠ 0 := fun k => by have c := h.2; rw [k] at c; exact cons_ne _ _ c.symm

/-! ### Tapes of a seed, and the level of a move -/

theorem mo_long (hm : Mo m) (k : 𝔐.N) : Bat.RR S k m ≠ fac := fun h => by
  have := congrArg leng h
  rw [Bat.mo_rows hm, Skl.leng_app, Skl.leng_app, leng_fac] at this
  exact ((Bat.mo_fr1 hm _).2.2.trans_lt (lt_add_of_pos_right _ ((Skl.zero_lt_leng (Bat.Lb_ne0 _ _ _ _)).trans_le le_self_add))).ne this.symm
/-- The rows F belong to the seed, with raises. -/
theorem ts_fac (h : Leg p) (e : Bat.RR S k p = fac) : ts p = atom (1 + 1) := by
  refine strong2 (R := fun p k => Leg p → Bat.RR S k p = fac → ts p = atom (1 + 1)) (by unfold atom; rdd [sig_leg.ap1, (Bat.fn_RR S).app2, fn_ts.app1]) (fun p ih k h e => ?_) p k h e
  rcases leg_iff.mp h with rfl | ⟨c, l⟩ | c
  · exact ts_seed
  · rw [c, Bat.RR_rai] at e
    rw [c, ts_rai, if_pos (ih _ (tl_lt (rai_ne c)) _ l e)]
  · exact absurd e (mo_long ⟨h, c.1⟩ k)
theorem fac_ts (h : Leg p) (e : ts p = atom (1 + 1)) (S : Base 𝔐) (k : 𝔐.N) : Bat.RR S k p = fac := by
  refine strong2 (R := fun p k => Leg p → ts p = atom (1 + 1) → Bat.RR S k p = fac) (by unfold atom; rdd [sig_leg.ap1, (Bat.fn_RR S).app2, fn_ts.app1]) (fun p ih k h e => ?_) p k h e
  rcases leg_iff.mp h with rfl | ⟨c, l⟩ | c
  · exact Bat.RR_seed
  · rw [c, ts_rai] at e
    rw [c, Bat.RR_rai]
    refine ih _ (tl_lt (rai_ne c)) _ l ?_
    by_contra n
    rw [if_neg n] at e; exact node_ne_atom _ _ _ _ _ e
  · rw [c.1, ts_mov] at e; exact absurd e (node_ne_atom _ _ _ _ _)
/-- A source with the rows of a move of level l is read at a level ≤ l. -/
theorem low (h : Leg p) (hm : Mo m) (e : Bat.RR S k p = Bat.RR S l m) : k ≤ l := by
  refine strong2 (R := fun p k => Leg p → Bat.RR S k p = Bat.RR S l m → k ≤ l) (by rdd [sig_leg.ap1, (Bat.fn_RR S).app2]) (fun p ih k h e => ?_) p k h e
  rcases leg_iff.mp h with rfl | ⟨c, g⟩ | c
  · rw [Bat.RR_seed] at e; exact absurd e.symm (mo_long hm l)
  · rw [c, Bat.RR_rai] at e
    exact (lt_succ_self k).le.trans (ih _ (tl_lt (rai_ne c)) _ g e)
  · have hp : Mo p := ⟨h, c.1⟩
    exact (Bat.move_eq (Bat.nb_all S _) hp hm le_rfl (by rw [e]) (.inl rfl) (.inl rfl) (congrArg (app · 0) e) (Bat.base_eq hp hm e)).1.le

/-! ### Two moves with the same rows -/

/-- The operands have the same rows, and the words agree letter by letter. -/
theorem rows_mov (hu : Mo p) (hv : Mo q) (h : Bat.RR S k p = Bat.RR S k q) : Bat.RR S k (mp1 p) = Bat.RR S k (mp1 q) ∧ Bat.RR S k (mp2 p) = Bat.RR S k (mp2 q) ∧ leng (mpw p) = leng (mpw q) ∧
    ∀ r, r < leng (mpw p) → Lr (leng (mpk p)) (leng (mpk q)) (Bat.Rl S k (mpk p)) (Bat.Rl S k (mpk q)) (nth (mpw p) r) (nth (mpw q) r) := by
  obtain ⟨-, b, d, A1, -, A3⟩ := Bat.move_eq (Bat.nb_all S _) hu hv le_rfl (by rw [h]) (.inl rfl) (.inl rfl) (congrArg (app · 0) h) (Bat.base_eq hu hv h)
  obtain ⟨-, -, -, -, -, B3⟩ := Bat.move_eq (Bat.nb_all S _) hv hu le_rfl (by rw [h]) (.inl rfl) (.inl rfl) (congrArg (app · 0) h.symm) (Bat.base_eq hu hv h).symm
  have L0 {k P Q j : 𝔐.N} : ¬ leng (Bat.Lb S k P Q j) ≤ leng (0 : 𝔐.N) := by rw [leng_nil]; exact (Skl.zero_lt_leng (Bat.Lb_ne0 _ _ _ _)).not_ge
  have lw : leng (mpw p) = leng (mpw q) := le_antisymm (not_lt.mp fun r => L0 (A3 r).1) (not_lt.mp fun r => L0 (B3 r).1)
  exact ⟨b, d, lw, fun r hr => A1 r hr (lw ▸ hr)⟩
/-- Letters that agree in this sense give the same rows. -/
theorem wr_congr (L o : 𝔐.N) (hK : ∀ r, r < leng w → Lr d d' K K' (nth w r) (nth w' r)) (e : leng w = leng w') (xs : 𝔐.N) : wr (dat L o d K) xs w = wr (dat L o d' K') xs w' := by
  refine strong3 (R := fun w w' xs => (∀ r, r < leng w → Lr d d' K K' (nth w r) (nth w' r)) → leng w = leng w' → wr (dat L o d K) xs w = wr (dat L o d' K') xs w')
    (by unfold Lr; rdd [fn_leng.app1, fn_nth.app2, fn_mns.app2, fn_wr.app3]) (fun w ih w' xs hK e => ?_) w w' xs hK e
  by_cases w0 : w = 0
  · subst w0; rw [leng_nil] at e; rw [leng_eq_zero.mp e.symm, wr_nil, wr_nil]
  have w0' : w' ≠ 0 := fun k => by rw [k, leng_nil] at e; exact w0 (leng_eq_zero.mp e)
  have a : pce (dat L o d K) xs (hd w) = pce (dat L o d' K') xs (hd w') := by
    have := hK 0 (Skl.zero_lt_leng w0)
    rw [Skl.nth_hd w0, Skl.nth_hd w0'] at this
    rcases this with ⟨c, c', g⟩ | ⟨c, c', g⟩
    · rw [pce_kid c, pce_kid c', g]
    · rw [pce_link c, pce_link c', g]
  rw [wr_ne0 w0, wr_ne0 w0', a]
  congr 1
  refine ih _ (tl_lt w0) _ _ (fun r hr => ?_) ?_
  · have := hK (r + 1) ((Skl.succ_lt_leng w0).mpr hr)
    rwa [Skl.nth_tl w0, Skl.nth_tl w0'] at this
  · rw [Skl.leng_ne w0, Skl.leng_ne w0'] at e; exact add_right_cancel e

/-! ### The theorems -/

/-- Both theorems, in one induction. -/
theorem rows_both (S S' : Base 𝔐) (hp : Leg p) (hq : Leg q) (h : Bat.RR S k p = Bat.RR S k q) : ts p = ts q ∧ Bat.RR S' k p = Bat.RR S' k q := by
  refine strong3 (R := fun p q k => Leg p → Leg q → Bat.RR S k p = Bat.RR S k q → ts p = ts q ∧ Bat.RR S' k p = Bat.RR S' k q) (by rdd [sig_leg.ap1, (Bat.fn_RR S).app2, (Bat.fn_RR S').app2, fn_ts.app1]) (fun p ih q k hp hq h => ?_) p q k hp hq h
  by_cases f : Bat.RR S k p = fac
  · have a := ts_fac hp f
    have b := ts_fac hq (h.symm.trans f)
    exact ⟨a.trans b.symm, (fac_ts hp a S' k).trans (fac_ts hq b S' k).symm⟩
  rcases leg_iff.mp hp with rfl | ⟨c, g⟩ | c <;> rcases leg_iff.mp hq with rfl | ⟨c', g'⟩ | c'
  · exact ⟨rfl, rfl⟩
  · exact absurd Bat.RR_seed f
  · exact absurd Bat.RR_seed f
  · exact absurd (h.trans Bat.RR_seed) f
  · rw [c, c', Bat.RR_rai, Bat.RR_rai] at h
    obtain ⟨a, b⟩ := ih _ (tl_lt (rai_ne c)) _ _ g g' h
    rw [c, c', ts_rai, ts_rai, a, Bat.RR_rai, Bat.RR_rai]; exact ⟨rfl, b⟩
  · rw [c, Bat.RR_rai] at h
    exact absurd (low g ⟨hq, c'.1⟩ h) (lt_succ_self k).not_ge
  · exact absurd (h.trans Bat.RR_seed) f
  · rw [c', Bat.RR_rai] at h
    exact absurd (low g' ⟨hp, c.1⟩ h.symm) (lt_succ_self k).not_ge
  have hu : Mo p := ⟨hp, c.1⟩
  have hv : Mo q := ⟨hq, c'.1⟩
  obtain ⟨b, d, lw, A1⟩ := rows_mov hu hv h
  obtain ⟨l1, l2, l3, -⟩ := mp_lt (mov_ne hu)
  obtain ⟨v1, u1⟩ := ih _ l1 _ k hu.leg.1 hv.leg.1 b
  obtain ⟨v2, u2⟩ := ih _ l2 _ k hu.leg.2.1 hv.leg.2.1 d
  have kid : ∀ r, r < leng (mpw p) → (nth (mpw p) r < leng (mpk p) ∧ nth (mpw q) r < leng (mpk q) ∧ ts (nth (mpk p) (nth (mpw p) r)) = ts (nth (mpk q) (nth (mpw q) r)) ∧
      Bat.RR S' k (nth (mpk p) (nth (mpw p) r)) = Bat.RR S' k (nth (mpk q) (nth (mpw q) r))) ∨ (leng (mpk p) ≤ nth (mpw p) r ∧ leng (mpk q) ≤ nth (mpw q) r ∧ mns (nth (mpw p) r) (leng (mpk p)) = mns (nth (mpw q) r) (leng (mpk q))) := fun r hr => by
    have s := A1 r hr
    unfold Lr at s
    refine s.imp_left fun ⟨c, c', g⟩ => ⟨c, c', ?_⟩
    rw [Bat.nth_Rl _ _ _ c, Bat.nth_Rl _ _ _ c'] at g
    exact ih _ ((nth_le _ _).trans_lt l3) _ _ (hu.leg.2.2.1 _ c) (hv.leg.2.2.1 _ c') g
  have v3 : sA (tsl (mpk p)) (rd (leng (mpk p)) (mpw p)) = sA (tsl (mpk q)) (rd (leng (mpk q)) (mpw q)) := by
    rw [← (tsl_nth (mpk p) 0).1, ← (tsl_nth (mpk q) 0).1]
    refine sA_eq lw (by rw [(tsl_nth _ 0).1]; exact hu.leg.2.2.2) fun r hr => ?_
    rw [(tsl_nth _ 0).1, (tsl_nth _ 0).1]
    unfold Lr
    exact (kid r hr).imp_left fun ⟨c, c', g, _⟩ => ⟨c, c', by rw [(tsl_nth _ _).2 c, (tsl_nth _ _).2 c']; exact g⟩
  refine ⟨by rw [hu.2, hv.2, ts_mov, ts_mov, v1, v2, v3], ?_⟩
  rw [hu.2, hv.2, Bat.RR_blk, Bat.RR_blk, u1, u2]
  congr 2
  rw [Bat.blk, Bat.blk]
  refine wr_congr _ _ (fun r hr => ?_) lw 0
  unfold Lr
  exact (kid r hr).imp_left fun ⟨c, c', _, g⟩ => ⟨c, c', by rw [Bat.nth_Rl _ _ _ c, Bat.nth_Rl _ _ _ c']; exact g⟩
/-- **The tree of a reading is a function of the rows, over every base step**: legal sources with the same rows over S have the same tree. -/
theorem tree_rows (hp : Leg p) (hq : Leg q) (h : Bat.RR S k p = Bat.RR S k q) : ts p = ts q := (rows_both S S hp hq h).1
/-- **Whether two legal sources have the same rows does not depend on the step.** -/
theorem rows_change (S S' : Base 𝔐) (hp : Leg p) (hq : Leg q) : Bat.RR S k p = Bat.RR S k q ↔ Bat.RR S' k p = Bat.RR S' k q := ⟨fun h => (rows_both S S' hp hq h).2, fun h => (rows_both S' S hp hq h).2⟩
end
#print axioms tree_rows
#print axioms rows_change
end LogicUnity.CrossRepo.WeakBase.Cvb
