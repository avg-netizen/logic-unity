import LogicUnity.CrossRepo.DeepTermCompare7Stem

/-! # The next point of `Sec P (ω^·) c` above a code, for every coefficient `c ≠ 0`

`DeepTermCompare6.nextFix` computes the next point of `φ(1@P)`; the copy chains with counts
need every coefficient (`it_lit_limit`: coefficient `ω^v`; `lit_succ_val`: coefficient
`ω^ω^s` one position lower).

* `mk1 P c ι`: the normal form of `Sec P F c ι`, executable (`mk1_spec`): the single-entry
  atom when it is a normal form (`valid`), else the coefficient (when `c = Sec P F c 0`) or the
  argument (a fixed point).
* `nextPt P c y`: executable, `nextPt_spec`: the least value of `Sec P F c` above `y`. It reads
  the head of `y` as `nextFix` does; the new case is a head position above `P` with
  `y ≤ c`. -/
namespace LogicUnity.CrossRepo.DeepTermCompare7

open Ordinal Order
open LogicUnity.CrossRepo.DeepTermCompare6 (TC compMax compMax_spec compMax_cases sizeOf_compMax)
open LogicUnity.CrossRepo.TransfiniteVeblenCodeSem (Sec FixAll sec_zero_coef sec_normal sec_pos
  mem_range_sec sec_fix diag_eq_self_iff)
open LogicUnity.CrossRepo.TransfiniteVeblenCode (Code F F_normal F_pos good_atom good_zero
  good_node eval_atom eval_zero eval_node power power_spec plus plus_spec one one_spec
  one_ne_zero' less less_spec eq_spec eps_atom pre_of_good view valid valid_iff
  eval_pos_of_pre eval_eq_zero_iff)

local notation "tev" => LogicUnity.CrossRepo.TransfiniteVeblenCode.eval

/-! ## 1. Single-entry atoms -/

theorem atom1_eval (P c x : TC) : tev (.atom [(P, c)] x) = Sec (tev P) F (tev c) (tev x) := by
  rw [eval_atom, List.map_cons, List.map_nil, TransfiniteVeblenCodeSem.V_cons,
    TransfiniteVeblenCodeSem.V_nil]
  rfl

theorem atom1_good {P c x : TC} (hP : P.Good) (hc : c.Good) (c0 : c ≠ .zero) (hx : x.Good)
    (hc' : tev c < Sec (tev P) F (tev c) (tev x)) (hx' : tev x < Sec (tev P) F (tev c) (tev x)) :
    (Code.atom [(P, c)] x).Good := by
  rw [good_atom, atom1_eval]
  refine ⟨fun e he => ?_, hx, List.cons_ne_nil _ _, fun e he => ?_, ?_, fun e he => ?_, hx'⟩
  · rw [List.mem_singleton.1 he]; exact ⟨hP, hc⟩
  · rw [List.mem_singleton.1 he]; exact c0
  · simp [TransfiniteVeblenCodeSem.Dec]
  · rw [List.mem_singleton.1 he]; exact hc'

/-- The normal form of `Sec P F c ι`. -/
def mk1 (P c ι : TC) : TC :=
  if valid (.atom [(P, c)] ι) then .atom [(P, c)] ι else if ι = .zero then c else ι

theorem coef_le_sec (P : O) {c : O} (x : O) : c ≤ Sec P F c x := by
  have := TransfiniteVeblenCodeSem.coef_le F_normal F_pos (K := [(P, c)]) x
    (e := (P, c)) (List.mem_singleton_self _)
  simpa [TransfiniteVeblenCodeSem.V_cons, TransfiniteVeblenCodeSem.V_nil] using this

/-- **`mk1` computes the normal form of `Sec P F c ι`.** -/
theorem mk1_spec {P c ι : TC} (hP : P.Good) (hc : c.Good) (c0 : c ≠ .zero) (hι : ι.Good) :
    (mk1 P c ι).Good ∧ tev (mk1 P c ι) = Sec (tev P) F (tev c) (tev ι) := by
  have sn := sec_normal (tev P) F_normal F_pos (tev c)
  unfold mk1
  split_ifs with hv h0
  · exact ⟨(valid_iff _).1 hv, atom1_eval P c ι⟩
  · subst h0
    refine ⟨hc, ?_⟩
    rw [eval_zero]
    by_contra ne
    have lt : tev c < Sec (tev P) F (tev c) 0 := lt_of_le_of_ne (coef_le_sec _ 0) ne
    have g := atom1_good hP hc c0 good_zero (by rwa [eval_zero])
      (by rw [eval_zero]; exact sec_pos _ F_normal F_pos _)
    exact hv ((valid_iff _).2 g)
  · refine ⟨hι, ?_⟩
    have ι0 : 0 < tev ι := eval_pos_of_pre (pre_of_good hι) h0
    by_contra ne
    have lt : tev ι < Sec (tev P) F (tev c) (tev ι) :=
      lt_of_le_of_ne sn.strictMono.le_apply ne
    have lc : tev c < Sec (tev P) F (tev c) (tev ι) :=
      (coef_le_sec _ 0).trans_lt (sn.strictMono ι0)
    exact hv ((valid_iff _).2 (atom1_good hP hc c0 hι lc lt))

/-! ## 2. The next value -/

/-- The value after the `ι`-th value of a normal function. -/
theorem next_after {H : O → O} (hn : IsNormal H) (ι : O) :
    IsLeast {z : O | H ι < z ∧ z ∈ Set.range H} (H (ι+1)) := by
  refine ⟨⟨hn.strictMono (lt_add_one ι), ⟨_, rfl⟩⟩, ?_⟩
  rintro z ⟨lt, ⟨w, rfl⟩⟩
  exact hn.monotone (Order.add_one_le_of_lt (hn.strictMono.lt_iff_lt.1 lt))

/-- The code of `Sec P F c (y+1)`. -/
def stepC (P c y : TC) : TC := mk1 P c (plus y one)

theorem stepC_spec {P c y : TC} (hP : P.Good) (hc : c.Good) (c0 : c ≠ .zero) (hy : y.Good)
    (fix : Sec (tev P) F (tev c) (tev y) = tev y) :
    (stepC P c y).Good ∧
      IsLeast {z : O | tev y < z ∧ z ∈ Set.range (Sec (tev P) F (tev c))} (tev (stepC P c y)) := by
  obtain ⟨g1, e1⟩ := plus_spec y one hy one_spec.1
  obtain ⟨g, e⟩ := mk1_spec hP hc c0 g1
  rw [stepC]
  refine ⟨g, ?_⟩
  rw [e, e1, one_spec.2]
  have H := next_after (sec_normal (tev P) F_normal F_pos (tev c)) (tev y)
  rwa [fix] at H

/-- The code of the least value of `Sec P F c` above `y`. -/
def nextPt (P c : TC) : TC → TC
  | .zero => mk1 P c .zero
  | .node e _ _ => nextPt P c e
  | .atom [] _ => mk1 P c .zero
  | .atom ((p, c') :: L') x =>
    if p = P then
      (if c' = c ∧ L' = [] then mk1 P c (plus x one)
       else if less c' c then nextPt P c (compMax ((p, c') :: L') x)
       else stepC P c (.atom ((p, c') :: L') x))
    else if less P p then
      (if less c (.atom ((p, c') :: L') x) then stepC P c (.atom ((p, c') :: L') x)
       else if less (.atom ((p, c') :: L') x) (mk1 P c .zero) then mk1 P c .zero
       else mk1 P c one)
    else nextPt P c (compMax ((p, c') :: L') x)
termination_by y => sizeOf y
decreasing_by
  all_goals first
    | exact sizeOf_compMax _ _
    | (simp_wf; omega)

theorem nextPt_spec_lt {P c : TC} (hP : P.Good) (hc : c.Good) (c0 : c ≠ .zero) :
    ∀ (N : ℕ) (y : TC), sizeOf y < N → y.Good →
    (nextPt P c y).Good ∧
      IsLeast {z : O | tev y < z ∧ z ∈ Set.range (Sec (tev P) F (tev c))} (tev (nextPt P c y)) := by
  set H := Sec (tev P) F (tev c) with hH
  have sn : IsNormal H := sec_normal (tev P) F_normal F_pos (tev c)
  have cpos : 0 < tev c := eval_pos_of_pre (pre_of_good hc) c0
  -- every value is a common fixed point of `ω^·` and of the diagonals below `P`
  have pts : ∀ {w : O}, w ∈ Set.range H → FixAll (tev P) F w := by
    intro w hw
    have := TransfiniteVeblenCodeSem.range_sec_mono (tev P) F_normal F_pos
      (Order.one_le_iff_pos.2 cpos) hw
    exact (fixAll_iff_range F_normal F_pos).2 this
  -- the first value
  have first : ∀ {y : O}, y < H 0 →
      IsLeast {z : O | y < z ∧ z ∈ Set.range H} (H 0) := by
    intro y hy
    refine ⟨⟨hy, ⟨0, rfl⟩⟩, ?_⟩
    rintro z ⟨-, ⟨w, rfl⟩⟩
    exact sn.monotone zero_le
  have m0 : (mk1 P c .zero).Good ∧ tev (mk1 P c .zero) = H 0 := by
    have := mk1_spec hP hc c0 good_zero
    rw [eval_zero] at this
    exact this
  intro N
  induction N with
  | zero => intro y h; exact absurd h (Nat.not_lt_zero _)
  | succ N ih =>
    intro y hs hy
    cases y with
    | zero =>
      rw [nextPt]
      refine ⟨m0.1, ?_⟩
      rw [m0.2, eval_zero]
      exact first (sec_pos _ F_normal F_pos _)
    | node e n r =>
      rw [nextPt]
      have V := view hy (by simp)
      simp only [Code.node.sizeOf_spec] at hs
      obtain ⟨g, ⟨lt, fx⟩, least⟩ := ih e (by omega) (good_node.1 hy).1
      refine ⟨g, ⟨?_, fx⟩, ?_⟩
      · have ew : (ω : O) ^ tev (nextPt P c e) = tev (nextPt P c e) := (pts fx).1
        rw [← ew]
        exact V.lt_pow lt
      · rintro z ⟨yz, hz⟩
        exact least ⟨((right_le_opow _ one_lt_omega0).trans V.pow_le).trans_lt yz, hz⟩
    | atom K x =>
      obtain ⟨hK, hx, hne, hc0, hdec, hcl, hxl⟩ := good_atom.1 hy
      cases K with
      | nil => exact (hne rfl).elim
      | cons d L' =>
        obtain ⟨p, c'⟩ := d
        set y := Code.atom ((p, c') :: L') x with hyy
        have ev : tev y = TransfiniteVeblenCodeSem.V (Sec (tev p) F (tev c'))
            (L'.map LogicUnity.CrossRepo.TransfiniteVeblenCode.ev) (tev x) := by
          rw [hyy, eval_atom, List.map_cons, TransfiniteVeblenCodeSem.V_cons]; rfl
        have gc' : c'.Good := (hK (p, c') List.mem_cons_self).2
        have gp : p.Good := (hK (p, c') List.mem_cons_self).1
        have c'pos : 0 < tev c' :=
          eval_pos_of_pre (pre_of_good gc') (hc0 (p, c') List.mem_cons_self)
        have memc : tev y ∈ Set.range (Sec (tev p) F (tev c')) := by
          rw [hyy, eval_atom, List.map_cons]
          exact TransfiniteVeblenCodeSem.mem_range_head F_normal F_pos _ _ _ _
        have ypos : 0 < tev y := by
          rw [ev]
          exact TransfiniteVeblenCodeSem.V_pos (sec_normal _ F_normal F_pos _)
            (sec_pos _ F_normal F_pos _) _ _
        -- deferring to the largest component
        have defer : ∀ (g0 : O → O), IsNormal g0 → 0 < g0 0 → ∀ (L : List (TC × TC)),
            TransfiniteVeblenCodeSem.Dec (L.map LogicUnity.CrossRepo.TransfiniteVeblenCode.ev) →
            (∀ e ∈ L.map LogicUnity.CrossRepo.TransfiniteVeblenCode.ev, e.1 < tev P) →
            tev y = TransfiniteVeblenCodeSem.V g0
              (L.map LogicUnity.CrossRepo.TransfiniteVeblenCode.ev) (tev x) →
            (∀ e ∈ L, ∃ d ∈ (p, c') :: L', d = e) →
            (∀ {w : O}, w ∈ Set.range H → FixAll (tev P) g0 w) →
            sizeOf (compMax ((p, c') :: L') x) < N →
            (nextPt P c (compMax ((p, c') :: L') x)).Good ∧
              IsLeast {z : O | tev y < z ∧ z ∈ Set.range H}
                (tev (nextPt P c (compMax ((p, c') :: L') x))) := by
          intro g0 gn gp0 L dL posL eY sub fixg szlt
          obtain ⟨cs, lx, lK⟩ := compMax_spec ((p, c') :: L') x (fun e he => (hK e he).2) hx
          obtain ⟨g, ⟨mlt, fx⟩, least⟩ := ih _ szlt cs
          refine ⟨g, ⟨?_, fx⟩, ?_⟩
          · set w := tev (nextPt P c (compMax ((p, c') :: L') x))
            have coef : ∀ e ∈ L.map LogicUnity.CrossRepo.TransfiniteVeblenCode.ev, e.2 < w := by
              intro e he
              obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
              obtain ⟨d', hd', rfl⟩ := sub d hd
              exact (lK d' hd').trans_lt mlt
            have ab := TransfiniteVeblenCodeSem.absorb _ gn gp0 dL posL coef (fixg fx)
            rw [eY, ← ab]
            exact (TransfiniteVeblenCodeSem.V_normal gn gp0 _).strictMono (lx.trans_lt mlt)
          · rintro z ⟨yz, hz⟩
            refine least ⟨?_, hz⟩
            rcases compMax_cases ((p, c') :: L') x with h | ⟨d, hd, h⟩
            · rw [h]; exact hxl.trans yz
            · rw [h]; exact (hcl d hd).trans yz
        have szlt : sizeOf (compMax ((p, c') :: L') x) < N := by
          have := sizeOf_compMax ((p, c') :: L') x
          rw [← hyy] at this
          omega
        have decL : TransfiniteVeblenCodeSem.Dec (L'.map LogicUnity.CrossRepo.TransfiniteVeblenCode.ev) := by
          have d' := hdec
          rw [List.map_cons] at d'
          exact (List.pairwise_cons.1 d').2
        have posL' : ∀ e ∈ L'.map LogicUnity.CrossRepo.TransfiniteVeblenCode.ev, e.1 < tev p := by
          have d' := hdec
          rw [List.map_cons] at d'
          exact fun e he => (List.pairwise_cons.1 d').1 e he
        rw [nextPt]
        split_ifs with h1 h2 h3 h4 h5 h6
        · -- `y = Sec P F c x`
          obtain ⟨rfl, rfl⟩ := h2
          subst h1
          obtain ⟨g1, e1⟩ := plus_spec x one hx one_spec.1
          obtain ⟨g, e⟩ := mk1_spec hP hc c0 g1
          refine ⟨g, ?_⟩
          rw [e, e1, one_spec.2]
          have Y : tev y = H (tev x) := by rw [hyy, atom1_eval]
          rw [Y]
          exact next_after sn _
        · -- head coefficient below `c`: defer
          subst h1
          have lt : tev c' < tev c := (less_spec gc' hc).1 h3
          exact defer (Sec (tev p) F (tev c')) (sec_normal _ F_normal F_pos _)
            (sec_pos _ F_normal F_pos _) L' decL posL' ev
            (fun e he => ⟨e, List.mem_cons_of_mem _ he, rfl⟩)
            (fun hw => sec_fix _ F_normal F_pos lt hw) szlt
        · -- a fixed point of `Sec P F c`
          subst h1
          refine stepC_spec hP hc c0 hy ?_
          by_cases hcc : c' = c
          · subst hcc
            have hL : L' ≠ [] := fun e => h2 ⟨rfl, e⟩
            obtain ⟨⟨p1, c1⟩, L'', rfl⟩ := List.exists_cons_of_ne_nil hL
            have c1pos : 0 < tev c1 := eval_pos_of_pre (pre_of_good (hK (p1, c1) (by simp)).2)
              (hc0 (p1, c1) (by simp))
            have mem : tev y ∈ Set.range (Sec (tev p1) H (tev c1)) := by
              rw [ev, List.map_cons]
              exact TransfiniteVeblenCodeSem.mem_range_head sn (sec_pos _ F_normal F_pos _) _ _ _ _
            exact TransfiniteVeblenCodeSem.base_fix_of_sec (tev p1) sn
              (sec_pos _ F_normal F_pos _) c1pos mem
          · have ge : tev c ≤ tev c' := not_lt.1 fun h => h3 ((less_spec gc' hc).2 h)
            have ne' : tev c ≠ tev c' := fun e => hcc ((eq_spec gc' hc).1 e.symm)
            exact (sec_fix _ F_normal F_pos (lt_of_le_of_ne ge ne') memc).1
        · -- head position above `P`, `c < y`: a fixed point
          have lt : tev P < tev p := (less_spec hP gp).1 h4
          have cy : tev c < tev y := (less_spec hc hy).1 h5
          refine stepC_spec hP hc c0 hy ?_
          have fa := sec_fix (tev p) F_normal F_pos c'pos memc
          rw [sec_zero_coef] at fa
          have dz := fa.2 _ lt
          have mem := (diag_eq_self_iff _ F_normal F_pos ypos).1 dz
          exact (sec_fix _ F_normal F_pos cy mem).1
        · -- head position above `P`, `y ≤ c < Sec P F c 0`
          refine ⟨m0.1, ?_⟩
          rw [m0.2]
          exact first ((less_spec hy m0.1).1 h6 |>.trans_eq m0.2)
        · -- head position above `P`, `y = Sec P F c 0`
          have yc : tev y ≤ tev c := not_lt.1 fun h => h5 ((less_spec hc hy).2 h)
          have ge : H 0 ≤ tev y := by
            rw [← m0.2]; exact not_lt.1 fun h => h6 ((less_spec hy m0.1).2 h)
          have eq : H 0 = tev y := le_antisymm ge (yc.trans (coef_le_sec _ 0))
          obtain ⟨g, e⟩ := mk1_spec hP hc c0 one_spec.1
          refine ⟨g, ?_⟩
          rw [e, one_spec.2, ← eq, ← zero_add (1 : O)]
          exact next_after sn 0
        · -- head position below `P`: defer
          have plt : tev p < tev P := by
            rcases lt_trichotomy (tev p) (tev P) with h | h | h
            · exact h
            · exact absurd ((eq_spec gp hP).1 h) h1
            · exact absurd ((less_spec hP gp).2 h) h4
          have posK : ∀ e ∈ ((p, c') :: L').map LogicUnity.CrossRepo.TransfiniteVeblenCode.ev,
              e.1 < tev P := by
            intro e he
            rw [List.map_cons] at he
            rcases List.mem_cons.1 he with rfl | he
            · exact plt
            · exact (posL' e he).trans plt
          refine defer F F_normal F_pos ((p, c') :: L') hdec posK ?_
            (fun e he => ⟨e, he, rfl⟩) pts szlt
          rw [hyy, eval_atom]

/-- **The least value of `Sec P F c` above `y`, computed.** -/
theorem nextPt_spec {P c y : TC} (hP : P.Good) (hc : c.Good) (c0 : c ≠ .zero) (hy : y.Good) :
    (nextPt P c y).Good ∧
      IsLeast {z : O | tev y < z ∧ z ∈ Set.range (Sec (tev P) F (tev c))} (tev (nextPt P c y)) :=
  nextPt_spec_lt hP hc c0 _ y (Nat.lt_succ_self _) hy

end LogicUnity.CrossRepo.DeepTermCompare7

#print axioms LogicUnity.CrossRepo.DeepTermCompare7.mk1_spec
#print axioms LogicUnity.CrossRepo.DeepTermCompare7.nextPt_spec
