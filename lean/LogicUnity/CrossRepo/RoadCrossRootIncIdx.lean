import LogicUnity.CrossRepo.RoadCrossRootIncReader

/-!
# CROSS-ROOT: the index of an ordinal relative to a section — semantic lemmas

For `G = level a F b` and `S = sectionAfter F a b` (the points of `G` above `a`):

* `diag_pos_lt`, `point_ge_pos`: a fixed point of the diagonal at a position lies strictly
  above the position; every point of `level a F b` is at or above `a`.
* `offset_split`, `rank_via_section`: `G (offset G z + δ) = S (offset S z + δ)` for every `z`
  and every infinite `δ` — also for `z` below the position.
* `diag_index`: the index of a fixed point of the diagonal (three cases by the coefficient).
* `point_le_head`, `le_sum_iff`, `spoint_same`, `spoint_lower`: the points of `S` below a
  head of a lower function are those below its coefficient or its leading digit.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec
  diag_eq_self_iff diag_normal)
open Mixed.Normal
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {F : O → O} {a b a' b' z s m δ c : O}

/-! ## Points of a level are at or above its position -/

/-- A fixed point of the diagonal at position `q` lies strictly above `q`. -/
theorem diag_pos_lt (hn : IsNormal F) (he : EpsilonRange F) :
    ∀ q g : O, 1 < g → Diag q F g = g → q < g := by
  intro q
  induction q using WellFoundedLT.induction with
  | _ q ih =>
    intro g g1 h
    have g0 : 0 < g := zero_lt_one.trans g1
    have lower : ∀ q' < q, Diag q' F g = g := by
      intro q' hq
      have fx := sec_fix q hn (he.pos 0) g0 (⟨0,h⟩ : g ∈ Set.range (level q F g))
      rw [sec_zero_coef] at fx
      exact fx.2 q' hq
    have le : q ≤ g := le_of_not_gt fun lt => lt_irrefl g (ih g lt g g1 (lower g lt))
    refine lt_of_le_of_ne le ?_
    rintro rfl
    have y_lt : Diag q F 1 < q := by
      have x := (diag_normal q hn (he.pos 0)).strictMono g1
      rwa [h] at x
    have fy := sec_fix q hn (he.pos 0) zero_lt_one
      (⟨0,rfl⟩ : Diag q F 1 ∈ Set.range (level q F 1))
    rw [sec_zero_coef] at fy
    have y1 : 1 < Diag q F 1 := by
      have e : (ω:O)^(Diag q F 1) = Diag q F 1 := by
        have x := he (Diag q F 1)
        rwa [fy.1] at x
      exact one_lt_omega0.trans_le (epsilon_ge e)
    exact lt_irrefl _ (ih (Diag q F 1) y_lt (Diag q F 1) y1 (fy.2 _ y_lt))

/-- **Every point of `level a F b` with `b` positive is at or above the position `a`.** -/
theorem point_ge_pos (hn : IsNormal F) (he : EpsilonRange F) (hb : 0 < b)
    (hs : s ∈ Set.range (level a F b)) : a ≤ s := by
  refine le_of_not_gt fun lt => ?_
  have fx := sec_fix a hn (he.pos 0) hb hs
  rw [sec_zero_coef] at fx
  have e : (ω:O)^s = s := by
    have x := he s
    rwa [fx.1] at x
  exact lt_irrefl s (diag_pos_lt hn he s s (one_lt_omega0.trans_le (epsilon_ge e)) (fx.2 s lt))

/-! ## From the index in the level to the index in the section -/

theorem offset_zero {S : O → O} (nS : IsNormal S) (h : z < S 0) : offset S z = 0 :=
  le_antisymm ((offset_spec nS z).2 h) zero_le

theorem offset_fixed {S : O → O} (nS : IsNormal S) (fz : S z = z) : offset S z = z + 1 := by
  have x := offset_point nS z
  rwa [fz] at x

theorem offset_congr {S : O → O} (h : ∀ c, S c ≤ z ↔ S c ≤ m) : offset S z = offset S m := by
  unfold offset
  congr 1
  ext c
  exact not_iff_not.mp (by simpa using h c)

theorem section_gt (hn : IsNormal F) (he : EpsilonRange F) (a b c : O) :
    a < sectionAfter F a b c :=
  ((section_tail hn he a b _).mp ⟨c,rfl⟩).1

theorem offset_split (hn : IsNormal F) (he : EpsilonRange F) (az : a ≤ z) :
    offset (level a F b) z = offset (level a F b) a + offset (sectionAfter F a b) z := by
  have nG := level_normal hn he a b
  have nS := section_normal hn he a b
  have sG := next_spec nG z
  have sS := next_spec nS z
  have eq : nextOf (level a F b) z = nextOf (sectionAfter F a b) z := by
    refine le_antisymm (sG.2 ⟨sS.1.1,((section_tail hn he a b _).mp sS.1.2).2⟩) (sS.2 ⟨sG.1.1,?_⟩)
    exact (section_tail hn he a b _).mpr ⟨az.trans_lt sG.1.1,sG.1.2⟩
  rw [← offset_next nG z,← offset_next nS z] at eq
  exact nG.strictMono.injective eq

/-- **The rank in terms of the section.** For every `z` and every infinite increment, the
value of the level at the index of `z` plus the increment is the value of the section at its
own index of `z` plus the increment. -/
theorem rank_via_section (hn : IsNormal F) (he : EpsilonRange F) (hb : 0 < b) (z : O)
    (hδ : ω ≤ δ) :
    level a F b (offset (level a F b) z + δ) =
      sectionAfter F a b (offset (sectionAfter F a b) z + δ) := by
  have nG := level_normal hn he a b
  have nS := section_normal hn he a b
  rcases le_or_gt a z with az|za
  · rw [offset_split hn he az,add_assoc]
    rfl
  · have o : offset (sectionAfter F a b) z = 0 :=
      offset_zero nS (za.trans (section_gt hn he a b 0))
    have up : a < level a F b (offset (level a F b) z + ((1:ℕ):O)) := by
      have p : a ≤ level a F b (offset (level a F b) z) := point_ge_pos hn he hb ⟨_,rfl⟩
      exact p.trans_lt (nG.strictMono (by simp))
    rw [o,zero_add,← offset_shift nG 1 za.le up hδ]
    rfl

/-! ## The index of a fixed point of the diagonal -/

theorem diag_index (hn : IsNormal F) (he : EpsilonRange F) (az : a < z)
    (hd : Diag a F z = z) :
    (b < z → offset (sectionAfter F a b) z = z + 1) ∧
    (b = z → offset (sectionAfter F a b) z = 1) ∧
    (z < b → offset (sectionAfter F a b) z = 0) := by
  have nS := section_normal hn he a b
  refine ⟨fun l => ?_,fun e => ?_,fun l => ?_⟩
  · exact offset_fixed nS (((sectionAfter_cmp_of_diag hn he (b:=b) (c:=z) az hd).2.2 l).2.1 rfl)
  · have s0 := ((sectionAfter_cmp_of_diag hn he (b:=b) (c:=0) az hd).2.1 e).1 rfl
    have x := offset_point nS 0
    rwa [s0,zero_add] at x
  · exact offset_zero nS ((sectionAfter_cmp_of_diag hn he (b:=b) (c:=0) az hd).1 l)

/-! ## Points of the section below a head of a lower function -/

/-- A fixed point of `level a' F b'` above `a'` is below the value at the index `x` exactly
when it is below the amount `x`. -/
theorem point_le_head (hn : IsNormal F) (he : EpsilonRange F) (fs : level a' F b' s = s)
    (as : a' < s) (es : (ω:O)^s = s) (x : O) :
    s ≤ sectionAfter F a' b' x ↔ s ≤ x := by
  have nH := level_normal hn he a' b'
  constructor
  · intro h
    change s ≤ level a' F b' (offset (level a' F b') a' + x) at h
    rw [← fs] at h
    have le := nH.strictMono.le_iff_le.mp h
    refine le_of_not_gt fun lt => ?_
    have o : offset (level a' F b') a' ≤ a' + 1 :=
      (offset_spec nH a').2 ((lt_add_one a').trans_le nH.strictMono.le_apply)
    have pr := isPrincipal_add_omega0_opow s
    rw [es] at pr
    have one : (1:O) < s := one_lt_omega0.trans_le (epsilon_ge es)
    exact absurd le (not_le.mpr (pr (o.trans_lt (pr as one)) lt))
  · intro h
    exact (h.trans le_add_self).trans nH.strictMono.le_apply

/-- An epsilon number at or above the seed is below a sorted sum exactly when it is below
the expression of the leading digit. -/
theorem le_sum_iff {T : ℕ → Pat} (g : Jumps T F) {w₁ : Expr} {f : NONote} {t : Cnf}
    (ss : cnfSorted F ((some w₁,f)::t)) (es : (ω:O)^s = s) (cs : coreBound ≤ s) :
    s ≤ cnfVal F ((some w₁,f)::t) ↔ s ≤ w₁.val F := by
  constructor
  · intro h
    have lt := cnfVal_lt_opow_succ F (α:=optExp F (some w₁) f) ss le_rfl
    have h2 := h.trans_lt lt
    rw [← es] at h2
    have h3 := (opow_lt_opow_iff_right one_lt_omega0).mp h2
    have h4 : s ≤ w₁.val F + f.repr := Order.lt_add_one_iff.mp h3
    refine le_of_not_gt fun gt => ?_
    have pr := isPrincipal_add_omega0_opow s
    rw [es] at pr
    exact absurd h4 (not_le.mpr (pr gt ((nonote_repr_lt_coreBound f).trans_le cs)))
  · intro h
    rw [cnfVal_cons]
    have e1 : w₁.val F ≤ (ω:O)^(optExp F (some w₁) f) := by
      change w₁.val F ≤ (ω:O)^(w₁.val F + f.repr)
      conv_lhs => rw [← Expr.val_eps g w₁]
      exact opow_le_opow_right omega0_pos le_self_add
    exact (h.trans e1).trans le_self_add

theorem spoint_same (hn : IsNormal F) (he : EpsilonRange F) (hb : b' < b)
    (hs : s ∈ Set.range (level a F b)) : level a F b' s = s :=
  (sec_fix a hn (he.pos 0) hb hs).1

theorem spoint_lower (hn : IsNormal F) (he : EpsilonRange F) (ha : a' < a) (hb : 0 < b)
    (hs : s ∈ Set.range (level a F b)) (bs : b' < s) : level a' F b' s = s := by
  have fx := sec_fix a hn (he.pos 0) hb hs
  rw [sec_zero_coef] at fx
  have d := fx.2 a' ha
  have mem := (diag_eq_self_iff a' hn (he.pos 0) (zero_le.trans_lt bs)).mp d
  exact (sec_fix a' hn (he.pos 0) bs mem).1

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.diag_pos_lt
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.point_ge_pos
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.rank_via_section
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.diag_index
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.point_le_head
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.le_sum_iff
