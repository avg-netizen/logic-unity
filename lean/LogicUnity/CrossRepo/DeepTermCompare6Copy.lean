import LogicUnity.CrossRepo.DeepTermCompare6Tapes

/-! # Copy heads with nodes under them: the next point of `φ(1@P)`

A copy head over the empty body with nodes of value `a > 0` under it, as the only marker of a
forest, gives the operator `y ↦ supE (ω^a) (action 0) y`: the least ordinal above `y` fixed by
every depth below `ω^a` (`copyUnit_val`), i.e. the next point of the range of `φ(1@ω^a)` above
`y` (`depths_iff_fixAll`).

* `nextFix P y`: an executable function on transfinite codes, the code of the least point of
  `φ(1@P)` above `y` (`nextFix_spec`). It reads the head of `y`: a node `ω^e·n+r` defers to
  `e`; an atom whose head position is below `P` defers to the largest of its argument and
  coefficients (`absorb`); an atom that is a point is `φ(1@P)(ι)` with `ι` its argument (for
  `[(P,1)]`) or itself (a fixed point), and the answer is `φ(1@P)(ι+1)`.
* `nfU` extends `nfT` by the copy unit `unit i (mark nil (copy nil k))` with `k ≠ 0`
  (`nfU_spec`, `cmpU_spec`, `cmpU_rank`, `inT_inU`).
* `om_move_inU`: the move of the pair `om i` (four M calls) stays in the fragment.
* **Obstacle, exactly** (`nested_not_inU`, `nested_is_call`): the fragment is not closed under
  limits. The copy unit with nodes of value 2 under the head is in it, and its leaf limit
  (`Lim.copyLeaf`) repeats the head block: `copy (copy nil k₁) k₁`, a copy body whose inner
  body is itself a copy head with a node under it (stem `lit (ω·2)`). A comparator for those
  needs copy forests of transfinite depth (the transfinite analogue of `DeepTermCompare4.CS`
  and of `VeblenLink`'s calibration of `it (B (d+1))`). -/
namespace LogicUnity.CrossRepo.DeepTermCompare6

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.DepthHierarchy (D)
open LogicUnity.CrossRepo.DepthLimits (supE supE_least_common)
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSem (Sec FixAll)
open LogicUnity.CrossRepo.TransfiniteVeblenCode (Code F F_normal F_pos good_atom good_zero good_node
  eval_atom eval_zero eval_node power power_spec plus plus_spec one_spec one_ne_zero' less
  less_spec eq_spec eps_atom pre_of_good view)

local notation "oneC" => LogicUnity.CrossRepo.TransfiniteVeblenCode.one
local notation "tev" => LogicUnity.CrossRepo.TransfiniteVeblenCode.eval

/-! ## 1. Codes of `φ(1@P)(x)` -/

def secAt (P x : TC) : TC := .atom [(P, oneC)] x

theorem secAt_eval (P x : TC) : tev (secAt P x) = Sec (tev P) F 1 (tev x) := by
  rw [secAt, eval_atom, List.map_cons, List.map_nil,
    TransfiniteVeblenCodeSem.V_cons, TransfiniteVeblenCodeSem.V_nil]
  simp only [LogicUnity.CrossRepo.TransfiniteVeblenCode.ev, one_spec.2]

theorem secAt_good {P x : TC} (hP : P.Good) (hx : x.Good)
    (hlt : tev x < Sec (tev P) F 1 (tev x)) : (secAt P x).Good := by
  have ev := secAt_eval P x
  have fz : F (Sec (tev P) F 1 (tev x)) = Sec (tev P) F 1 (tev x) :=
    TransfiniteVeblenCodeSem.base_fix_of_sec (tev P) F_normal F_pos zero_lt_one ⟨tev x, rfl⟩
  have big : (ω : O) < Sec (tev P) F 1 (tev x) := Proofs.Dec8.omega_lt_of_epsilon fz
  refine good_atom.2 ⟨fun e he => ?_, hx, List.cons_ne_nil _ _, fun e he => ?_, ?_,
    fun e he => ?_, ?_⟩
  · rw [List.mem_singleton.1 he]; exact ⟨hP, one_spec.1⟩
  · rw [List.mem_singleton.1 he]; exact one_ne_zero'
  · simp [TransfiniteVeblenCodeSem.Dec]
  · rw [List.mem_singleton.1 he]
    change tev oneC < tev (secAt P x)
    rw [one_spec.2, ev]
    exact one_lt_omega0.trans big
  · change tev x < tev (secAt P x)
    rw [ev]; exact hlt

/-- The point after the `ι`-th point. -/
theorem next_of_index {P ι y : O} (hy : Sec P F 1 ι = y) :
    IsLeast {z : O | y < z ∧ FixAll P F z} (Sec P F 1 (ι+1)) := by
  have sn := TransfiniteVeblenCodeSem.sec_normal P F_normal F_pos 1
  subst hy
  refine ⟨⟨sn.strictMono (lt_add_one ι), fixAll_iff_range.2 ⟨_, rfl⟩⟩, ?_⟩
  rintro z ⟨lt, hz⟩
  obtain ⟨w, rfl⟩ := fixAll_iff_range.1 hz
  exact sn.monotone (Order.add_one_le_of_lt (sn.strictMono.lt_iff_lt.1 lt))

/-- `φ(1@P)(ι+1)`. -/
def succCode (P ι : TC) : TC := secAt P (plus ι oneC)

theorem succCode_spec {P ι : TC} (hP : P.Good) (hι : ι.Good) {y : O}
    (hy : Sec (tev P) F 1 (tev ι) = y) :
    (succCode P ι).Good ∧ IsLeast {z : O | y < z ∧ FixAll (tev P) F z} (tev (succCode P ι)) := by
  obtain ⟨g1, e1⟩ := plus_spec ι oneC hι one_spec.1
  rw [one_spec.2] at e1
  have sn := TransfiniteVeblenCodeSem.sec_normal (tev P) F_normal F_pos 1
  have le : tev (plus ι oneC) ≤ Sec (tev P) F 1 (tev (plus ι oneC)) := sn.strictMono.le_apply
  have hlt : tev (plus ι oneC) < Sec (tev P) F 1 (tev (plus ι oneC)) := by
    rcases le.lt_or_eq with h | h
    · exact h
    · exfalso
      have fz : F (Sec (tev P) F 1 (tev (plus ι oneC))) = Sec (tev P) F 1 (tev (plus ι oneC)) :=
        TransfiniteVeblenCodeSem.base_fix_of_sec (tev P) F_normal F_pos zero_lt_one ⟨_, rfl⟩
      rw [← h, e1] at fz
      exact LogicUnity.Lanes.AstraA5.not_limit_succ _
        (Proofs.N61.epsilon_is_limit (show (ω : O) ^ (tev ι + 1) = tev ι + 1 from fz))
  refine ⟨secAt_good hP g1 hlt, ?_⟩
  rw [succCode, secAt_eval, e1]
  exact next_of_index hy

/-! ## 2. The largest component of an atom -/

def cmaxT (a b : TC) : TC := if less a b then b else a

def compMax : List (TC × TC) → TC → TC
  | [], x => x
  | e :: K, x => cmaxT e.2 (compMax K x)

theorem compMax_cases : ∀ (K : List (TC × TC)) (x : TC),
    compMax K x = x ∨ ∃ e ∈ K, compMax K x = e.2
  | [], _ => Or.inl rfl
  | e :: K, x => by
    simp only [compMax, cmaxT]
    split
    · rcases compMax_cases K x with h | ⟨d, hd, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, h⟩
    · exact Or.inr ⟨e, List.mem_cons_self, rfl⟩

theorem sizeOf_compMax (K : List (TC × TC)) (x : TC) :
    sizeOf (compMax K x) < sizeOf (Code.atom K x) := by
  rcases compMax_cases K x with h | ⟨e, he, h⟩
  · rw [h]; simp only [Code.atom.sizeOf_spec]; omega
  · rw [h]
    have := LogicUnity.CrossRepo.TransfiniteVeblenCode.sz_mem_snd he
    simp only [Code.atom.sizeOf_spec]; omega

theorem compMax_spec : ∀ (K : List (TC × TC)) (x : TC), (∀ e ∈ K, e.2.Good) → x.Good →
    (compMax K x).Good ∧ tev x ≤ tev (compMax K x) ∧ ∀ e ∈ K, tev e.2 ≤ tev (compMax K x)
  | [], x, _, hx => ⟨hx, le_rfl, fun e he => absurd he List.not_mem_nil⟩
  | e :: K, x, hK, hx => by
    obtain ⟨g, lx, lK⟩ := compMax_spec K x (fun d hd => hK d (List.mem_cons_of_mem _ hd)) hx
    have ge := hK e List.mem_cons_self
    simp only [compMax, cmaxT]
    split
    next lt =>
      have lt' := (less_spec ge g).1 lt
      refine ⟨g, lx, fun d hd => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact lt'.le
      · exact lK d hd
    next nlt =>
      have le : tev (compMax K x) ≤ tev e.2 := not_lt.1 (fun h => nlt ((less_spec ge g).2 h))
      refine ⟨ge, lx.trans le, fun d hd => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact le_rfl
      · exact (lK d hd).trans le

/-! ## 3. The next point -/

/-- The code of the least point of `φ(1@P)` above `y`. -/
def nextFix (P : TC) : TC → TC
  | .zero => secAt P .zero
  | .node e _ _ => nextFix P e
  | .atom [] _ => secAt P .zero
  | .atom ((p, c) :: L') x =>
    if p = P then
      (if c = oneC ∧ L' = [] then succCode P x else succCode P (.atom ((p, c) :: L') x))
    else if less P p then succCode P (.atom ((p, c) :: L') x)
    else nextFix P (compMax ((p, c) :: L') x)
termination_by y => sizeOf y
decreasing_by
  all_goals first
    | exact sizeOf_compMax _ _
    | (simp_wf; omega)

theorem nextFix_spec_lt {P : TC} (hP : P.Good) : ∀ (N : ℕ) (y : TC), sizeOf y < N → y.Good →
    (nextFix P y).Good ∧
      IsLeast {z : O | tev y < z ∧ FixAll (tev P) F z} (tev (nextFix P y)) := by
  have sn := TransfiniteVeblenCodeSem.sec_normal (tev P) F_normal F_pos 1
  intro N
  induction N with
  | zero => intro y h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro y hs hy
    cases y with
    | zero =>
      rw [nextFix]
      have ev : tev (secAt P .zero) = Sec (tev P) F 1 0 := by rw [secAt_eval, eval_zero]
      refine ⟨secAt_good hP good_zero ?_, ?_⟩
      · rw [eval_zero]; exact TransfiniteVeblenCodeSem.sec_pos _ F_normal F_pos 1
      rw [ev, eval_zero]
      refine ⟨⟨TransfiniteVeblenCodeSem.sec_pos _ F_normal F_pos 1, fixAll_iff_range.2 ⟨0, rfl⟩⟩, ?_⟩
      rintro z ⟨-, hz⟩
      obtain ⟨w, rfl⟩ := fixAll_iff_range.1 hz
      exact sn.monotone zero_le
    | node e n r =>
      rw [nextFix]
      have V := view hy (by simp)
      simp only [Code.node.sizeOf_spec] at hs
      obtain ⟨g, ⟨lt, fx⟩, least⟩ := ih e (by omega) (good_node.1 hy).1
      refine ⟨g, ⟨?_, fx⟩, ?_⟩
      · have ew : (ω : O) ^ tev (nextFix P e) = tev (nextFix P e) := fx.1
        rw [← ew]
        exact V.lt_pow lt
      · rintro z ⟨yz, hz⟩
        exact least ⟨((right_le_opow _ one_lt_omega0).trans V.pow_le).trans_lt yz, hz⟩
    | atom K x =>
      obtain ⟨hK, hx, hne, hc0, hdec, hcl, hxl⟩ := good_atom.1 hy
      cases K with
      | nil => exact (hne rfl).elim
      | cons d L' =>
        obtain ⟨p, c⟩ := d
        have two : (2 : O) ≤ tev (Code.atom ((p, c) :: L') x) :=
          TransfiniteVeblenCodeBridge.two_le_of_eps (eps_atom (pre_of_good hy))
        have ev : tev (Code.atom ((p, c) :: L') x) =
            TransfiniteVeblenCodeSem.V (Sec (tev p) F (tev c))
              (L'.map LogicUnity.CrossRepo.TransfiniteVeblenCode.ev) (tev x) := by
          rw [eval_atom, List.map_cons, TransfiniteVeblenCodeSem.V_cons]; rfl
        have gc : c.Good := (hK (p, c) List.mem_cons_self).2
        have gp : p.Good := (hK (p, c) List.mem_cons_self).1
        have cpos : 0 < tev c :=
          LogicUnity.CrossRepo.TransfiniteVeblenCode.eval_pos_of_pre (pre_of_good gc)
            (hc0 (p, c) List.mem_cons_self)
        have memc : tev (Code.atom ((p, c) :: L') x) ∈ Set.range (Sec (tev p) F (tev c)) := by
          rw [eval_atom, List.map_cons]
          exact TransfiniteVeblenCodeSem.mem_range_head F_normal F_pos _ _ _ _
        -- a point that is a fixed point of `φ(1@P)`
        have fixed : ∀ (hfix : Sec (tev P) F 1 (tev (Code.atom ((p, c) :: L') x)) =
            tev (Code.atom ((p, c) :: L') x)),
            (succCode P (Code.atom ((p, c) :: L') x)).Good ∧
            IsLeast {z : O | tev (Code.atom ((p, c) :: L') x) < z ∧ FixAll (tev P) F z}
              (tev (succCode P (Code.atom ((p, c) :: L') x))) :=
          fun hfix => succCode_spec hP hy hfix
        rw [nextFix]
        split_ifs with h1 h2 h3
        · -- `[(P,1)]`: the argument is the index
          obtain ⟨rfl, rfl⟩ := h2
          subst h1
          refine succCode_spec hP hx ?_
          rw [eval_atom]
          simp [TransfiniteVeblenCodeSem.V_cons, TransfiniteVeblenCodeSem.V_nil,
            LogicUnity.CrossRepo.TransfiniteVeblenCode.ev, one_spec.2]
        · -- head position `P`, more than `[(P,1)]`: a fixed point
          subst h1
          apply fixed
          by_cases hc : c = oneC
          · have hL : L' ≠ [] := fun e => h2 ⟨hc, e⟩
            subst hc
            obtain ⟨⟨p1, c1⟩, L'', rfl⟩ := List.exists_cons_of_ne_nil hL
            have c1pos : 0 < tev c1 :=
              LogicUnity.CrossRepo.TransfiniteVeblenCode.eval_pos_of_pre
                (pre_of_good (hK (p1, c1) (by simp)).2) (hc0 (p1, c1) (by simp))
            have e1 : tev (Code.atom ((p, oneC) :: (p1, c1) :: L'') x) =
                TransfiniteVeblenCodeSem.V (Sec (tev p1) (Sec (tev p) F 1) (tev c1))
                  (L''.map LogicUnity.CrossRepo.TransfiniteVeblenCode.ev) (tev x) := by
              rw [ev, one_spec.2, List.map_cons, TransfiniteVeblenCodeSem.V_cons]; rfl
            have mem : tev (Code.atom ((p, oneC) :: (p1, c1) :: L'') x) ∈
                Set.range (Sec (tev p1) (Sec (tev p) F 1) (tev c1)) := by
              rw [ev, one_spec.2, List.map_cons]
              exact TransfiniteVeblenCodeSem.mem_range_head sn
                (TransfiniteVeblenCodeSem.sec_pos _ F_normal F_pos 1) _ _ _ _
            exact TransfiniteVeblenCodeSem.base_fix_of_sec (tev p1) sn
              (TransfiniteVeblenCodeSem.sec_pos _ F_normal F_pos 1) c1pos mem
          · have ne1 : tev c ≠ 1 := fun e => hc ((eq_spec gc one_spec.1).1 (e.trans one_spec.2.symm))
            have one_lt : (1 : O) < tev c := lt_of_le_of_ne (Order.one_le_iff_pos.2 cpos) ne1.symm
            exact (TransfiniteVeblenCodeSem.sec_fix (tev p) F_normal F_pos one_lt memc).1
        · -- head position above `P`: a fixed point
          apply fixed
          have lt : tev P < tev p := (less_spec hP gp).1 h3
          have fa := TransfiniteVeblenCodeSem.sec_fix (tev p) F_normal F_pos cpos memc
          rw [TransfiniteVeblenCodeSem.sec_zero_coef] at fa
          exact TransfiniteVeblenCodeBridge.first_fix (tev P) F_normal F_pos two (fa.2 _ lt)
        · -- head position below `P`: not a point, defer to the largest component
          have plt : tev p < tev P := by
            rcases lt_trichotomy (tev p) (tev P) with h | h | h
            · exact h
            · exact absurd ((eq_spec gp hP).1 h) h1
            · exact absurd ((less_spec hP gp).2 h) h3
          have szlt : sizeOf (compMax ((p, c) :: L') x) < N := by
            have := sizeOf_compMax ((p, c) :: L') x
            omega
          obtain ⟨cs, lx, lK⟩ := compMax_spec ((p, c) :: L') x (fun e he => (hK e he).2) hx
          obtain ⟨g, ⟨mlt, fx⟩, least⟩ := ih _ szlt cs
          refine ⟨g, ⟨?_, fx⟩, ?_⟩
          · set w := tev (nextFix P (compMax ((p, c) :: L') x))
            have dec' := hdec
            have pos : ∀ e ∈ ((p, c) :: L').map LogicUnity.CrossRepo.TransfiniteVeblenCode.ev,
                e.1 < tev P := by
              intro e he
              rw [List.map_cons] at he dec'
              rcases List.mem_cons.1 he with rfl | he
              · exact plt
              · exact ((List.pairwise_cons.1 dec').1 e he).trans plt
            have coef : ∀ e ∈ ((p, c) :: L').map LogicUnity.CrossRepo.TransfiniteVeblenCode.ev,
                e.2 < w := by
              intro e he
              obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
              exact (lK d hd).trans_lt mlt
            have ab := TransfiniteVeblenCodeSem.absorb _ F_normal F_pos hdec pos coef fx
            rw [eval_atom, ← ab]
            exact (TransfiniteVeblenCodeSem.V_normal F_normal F_pos _).strictMono
              (lx.trans_lt mlt)
          · rintro z ⟨yz, hz⟩
            refine least ⟨?_, hz⟩
            rcases compMax_cases ((p, c) :: L') x with h | ⟨d, hd, h⟩
            · rw [h]; exact hxl.trans yz
            · rw [h]; exact (hcl d hd).trans yz

/-- **The next point of `φ(1@P)` above `y`, computed.** -/
theorem nextFix_spec {P y : TC} (hP : P.Good) (hy : y.Good) :
    (nextFix P y).Good ∧ IsLeast {z : O | tev y < z ∧ FixAll (tev P) F z} (tev (nextFix P y)) :=
  nextFix_spec_lt hP _ y (Nat.lt_succ_self _) hy

/-! ## 4. The copy unit -/

/-- **A copy head with nodes of positive value `a` under it, as the only marker.** -/
theorem copyUnit_least (i : Items) (k : Term .kids) (hk : k.eval.val ≠ 0) :
    IsLeast {z : O | i.eval.val < z ∧ FixAll (ω ^ k.eval.val) F z}
      (Term.unit i (.mark .nil (.copy .nil k))).eval.val := by
  have lim : IsSuccLimit ((ω : O) ^ k.eval.val) := isSuccLimit_opow_left isSuccLimit_omega0 hk
  have e : (Term.unit i (.mark .nil (.copy .nil k))).eval.val =
      supE (ω ^ k.eval.val) (action 0) i.eval.val := by
    change LogicUnity.Lanes.AstraA2.Operators.it
      (LogicUnity.CrossRepo.DeepStem.deepStem (k.eval.val) LogicUnity.TrackA.Delta 0)
      (ω^(0:O)) (action 0) (i.eval.val) = _
    rw [opow_zero, LogicUnity.Lanes.AstraA3.iter_one,
      LogicUnity.CrossRepo.DeepCalibration.deepStem_limit_depth (calibrates 0) lim]
  have s : {z : O | i.eval.val < z ∧ FixAll (ω ^ k.eval.val) F z} =
      {z : O | i.eval.val < z ∧ ∀ j < ω ^ k.eval.val, D j (scale 0) z = z} := by
    ext z; simp only [Set.mem_setOf_eq, depths_iff_fixAll lim z]
  rw [e, s]
  exact supE_least_common (calibrates 0) lim _

/-! ## 5. The fragment with copy units -/

def nfU : Term z → Option TC
  | .nil => some .zero
  | .node i k =>
    match nfU i, nfU k with
    | some a, some b => some (plus a (power b))
    | _, _ => none
  | .om i => (nfU i).map fun a => secCode (power (power a))
  | .omega => some svoC
  | .unit i (.mark .nil (.copy .nil k)) =>
    if InF6 (Term.unit i (.mark .nil (.copy .nil k))) then
      some (nf6 (Term.unit i (.mark .nil (.copy .nil k))))
    else
      match nfU i, nfU k with
      | some a, some b => if b = .zero then none else some (nextFix (power b) a)
      | _, _ => none
  | .unit i l => if InF6 (Term.unit i l) then some (nf6 (Term.unit i l)) else none
  | .mark l b => if InF6 (Term.mark l b) then some (nf6 (Term.mark l b)) else none
  | .copy b k => if InF6 (Term.copy b k) then some (nf6 (Term.copy b k)) else none
  | .kf => none


/-- **Value theorem** for the fragment with copy units. -/
theorem nfU_spec {z} (t : Term z) : ∀ {c : TC}, nfU t = some c → c.Good ∧ tev c = t.eval.val := by
  fun_induction nfU t
  all_goals intro c h
  case case1 =>
    simp only [Option.some.injEq] at h; subst h; exact ⟨good_zero, eval_zero⟩
  case case2 _ i k a b hk hi ihi ihk =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ga, va⟩ := ihi hi
    obtain ⟨gb, vb⟩ := ihk hk
    obtain ⟨pg, pv⟩ := power_spec gb
    obtain ⟨g, e⟩ := plus_spec a (power b) ga pg
    refine ⟨g, ?_⟩
    change _ = i.eval.val + ω ^ k.eval.val
    rw [e, pv, va, vb]
  case case4 i ihi =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, ea, rfl⟩ := h
    obtain ⟨ga, va⟩ := ihi ea
    obtain ⟨g1, e1⟩ := power_spec ga
    obtain ⟨g2, e2⟩ := power_spec g1
    obtain ⟨g, e⟩ := secCode_spec g2
    refine ⟨g, ?_⟩
    have lt : i.eval.val < LogicUnity.CrossRepo.longMinimum 1 :=
      va ▸ TransfiniteVeblenCodeBridge.eval_lt_L1 a ga
    rw [e, e2, e1, va, om_val i lt]
  case case5 => simp only [Option.some.injEq] at h; subst h; exact svoC_spec
  case case6 ok => simp only [Option.some.injEq] at h; subst h; exact nf6_spec ok
  case case8 i k _ a b hk hi hb ihi ihk =>
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ga, va⟩ := ihi hi
    obtain ⟨gb, vb⟩ := ihk hk
    obtain ⟨pg, pv⟩ := power_spec gb
    obtain ⟨g, least⟩ := nextFix_spec pg ga
    have k0 : k.eval.val ≠ 0 := by
      rw [← vb]
      exact fun e => hb ((LogicUnity.CrossRepo.TransfiniteVeblenCode.eval_eq_zero_iff
        (pre_of_good gb)).1 e)
    refine ⟨g, least.unique ?_⟩
    rw [pv, va, vb]
    exact copyUnit_least i k k0
  case case10 ok => simp only [Option.some.injEq] at h; subst h; exact nf6_spec ok
  case case12 ok => simp only [Option.some.injEq] at h; subst h; exact nf6_spec ok
  case case14 ok => simp only [Option.some.injEq] at h; subst h; exact nf6_spec ok
  all_goals simp at h

def InU (t : Term z) : Bool := (nfU t).isSome

def nfUc (t : Term z) : TC := (nfU t).getD .zero

theorem nfUc_spec {t : Term z} (h : InU t = true) : (nfUc t).Good ∧ tev (nfUc t) = t.eval.val := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  rw [nfUc, hc, Option.getD_some]
  exact nfU_spec t hc

def cmpU (t u : Term z) : Ordering :=
  LogicUnity.CrossRepo.TransfiniteVeblenCode.cmp (nfUc t) (nfUc u)

/-- **Correctness of the comparison.** -/
theorem cmpU_spec {t u : Term z} (ht : InU t = true) (hu : InU u = true) :
    cmpU t u = compare t.eval.val u.eval.val := by
  unfold cmpU
  rw [LogicUnity.CrossRepo.TransfiniteVeblenCode.cmp_spec (nfUc_spec ht).1 (nfUc_spec hu).1,
    (nfUc_spec ht).2, (nfUc_spec hu).2]

/-- `cmpU` decides how the exact ranks of the literal patterns of fragment roots compare. -/
theorem cmpU_rank {t u : Roots} (ht : InU t = true) (hu : InU u = true) {α β : O}
    (ha : HasRankRaw t.rows α) (hb : HasRankRaw u.rows β) : cmpU t u = compare α β := by
  rw [(Term.rank_iff t α).1 ha, (Term.rank_iff u β).1 hb]
  exact cmpU_spec ht hu

theorem node_inU {i : Term z} {k : Term z.under} (hi : InU i = true) (hk : InU k = true) :
    InU (Term.node i k) = true := by
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1 hk
  simp [InU, nfU, ea, eb]

theorem om_inU {i : Items} (hi : InU i = true) : InU (Term.om i) = true := by
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 hi
  simp [InU, nfU, ea]

/-- A copy unit with nodes of positive value under the head is in the fragment. -/
theorem copy_inU {i : Items} {k : Term .kids} (hi : InU i = true) (hk : InU k = true)
    (k0 : k.eval.val ≠ 0) : InU (Term.unit i (.mark .nil (.copy .nil k))) = true := by
  obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨b, eb⟩ := Option.isSome_iff_exists.1 hk
  have b0 : b ≠ .zero := by
    rintro rfl
    exact k0 ((nfU_spec k eb).2.symm.trans eval_zero)
  unfold InU
  rw [nfU]
  split
  · rfl
  · simp [ea, eb, b0]

/-- The fragment extends `InT` (hence `InF6`). -/
theorem inT_inU {z} (t : Term z) : InT t = true → InU t = true := by
  intro h
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  induction t generalizing c with
  | nil => rfl
  | node i k hi hk =>
    simp only [nfT] at hc
    cases ei : nfT i with
    | none => simp [ei] at hc
    | some a =>
      cases ek : nfT k with
      | none => simp [ei, ek] at hc
      | some b =>
        exact node_inU (hi (by simp [InT, ei]) a ei) (hk (by simp [InT, ek]) b ek)
  | om i hi =>
    simp only [nfT, Option.map_eq_some_iff] at hc
    obtain ⟨a, ea, -⟩ := hc
    exact om_inU (hi (by simp [InT, ea]) a ea)
  | omega => rfl
  | unit i l _ _ =>
    simp only [nfT] at hc
    split at hc
    next ok =>
      unfold InU nfU
      split <;> simp_all
    next => simp at hc
  | mark l b _ _ =>
    simp only [nfT] at hc
    split at hc
    next ok => simp [InU, nfU, ok]
    next => simp at hc
  | copy b k _ _ =>
    simp only [nfT] at hc
    split at hc
    next ok => simp [InU, nfU, ok]
    next => simp at hc
  | kf => simp [nfT] at hc

/-- **The move of the pair stays in the fragment.** -/
theorem om_move_inU {i : Items} (hi : InU i = true) :
    InU (Term.unit i (.mark .nil (.copy .nil (.node .nil i)))) = true := by
  refine copy_inU hi (node_inU rfl hi) ?_
  change (0 : O) + ω ^ i.eval.val ≠ 0
  rw [zero_add]
  exact (opow_pos _ omega0_pos).ne'

/-! ## 6. The exact obstacle -/

/-- One node of value `1` under a copy head. -/
def k1 : Term .kids := .node .nil .nil

/-- A copy unit with nodes of value `2` under the head. -/
def t2 : Items := .unit .nil (.mark .nil (.copy .nil (.node k1 .nil)))

theorem t2_inU : InU t2 = true := by
  refine copy_inU rfl (node_inU (node_inU rfl rfl) rfl) ?_
  change ((0 : O) + ω ^ (0 : O)) + ω ^ (0 : O) ≠ 0
  simp

/-- Its leaf limit repeats the head block. -/
theorem t2_lim : Term.Lim (DeepTermCompare.root t2)
    (fun m => DeepTermCompare.root
      (.unit .nil (.mark .nil (Term.rep (fun x => .copy x k1) (2^m) .nil)))) :=
  .node (.node (.unit (.mark (.copyLeaf .nil k1))))

/-- **The fragment calls outside itself**: the second approximant is a copy body over a copy
body with a node under its head. -/
theorem nested_is_call : DeepTermCompare.TermCall (DeepTermCompare.root t2)
    (DeepTermCompare.root (.unit .nil (.mark .nil (.copy (.copy .nil k1) k1)))) :=
  DeepTermCompare.lim_call t2_lim 0

theorem nested_not_inU :
    InU (DeepTermCompare.root (.unit .nil (.mark .nil (.copy (.copy .nil k1) k1)) : Items)) = false := by
  decide

end LogicUnity.CrossRepo.DeepTermCompare6

#print axioms LogicUnity.CrossRepo.DeepTermCompare6.nextFix_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.copyUnit_least
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.nfU_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.cmpU_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.cmpU_rank
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.inT_inU
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.om_move_inU
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.t2_inU
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.nested_is_call
#print axioms LogicUnity.CrossRepo.DeepTermCompare6.nested_not_inU
