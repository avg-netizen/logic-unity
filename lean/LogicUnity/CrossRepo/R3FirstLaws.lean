import Proofs.N61.HigherIncoming
import Proofs.N61.StrictRows
import Proofs.N61.ThreeBlockReflection
import Proofs.N61.IV6Levels

/-!
# R3FirstLaws

General laws of the `presents` semantics used by Wilken's first R₃
landmarks ("A glimpse of Σ₃-elementarity", 2020):

* `row_succ_respects` — `≤_{i+1}` respects `≤_i` (Lemma 21.7.2, p. 426),
  for every level `i ≥ 1`;
* `rowTwo_closed` — `{β | α ≤₂ β}` is closed at limits (Lemma 21.7.4);
* `third_target_rowOne_cofinal` — a proper `<₃`-target is a limit of its
  `<₁`-predecessors (first step in the proof of Lemma 21.15, p. 431);
* `third_source_rowTwo_cofinal` — **Lemma 21.15**: a proper `<₃`-source is
  the proper supremum of its `<₂`-predecessors;
* `third_source_limit_of_rowTwo_limits` — the next step on p. 432: a proper
  `<₃`-source is a limit of points that are themselves proper suprema of
  their `<₂`-predecessors.

All statements hold for any `allowed` containing rows 1, 2 (and 3 where
used) and either additivity flag. Lemma 21.10 (`<₂`-source is a limit of
`<₁`-predecessors) is `Proofs.N61.strict_higher_incoming_rowOne`.
-/

namespace LogicUnity.CrossRepo.R3FirstLaws

open Classical OriginalProblems.Patterns Ordinal Proofs.N61

variable {R : Rows} {A : ℕ → Prop} {ad : Bool}

/-- **Lemma 21.7.2.** If `a ≤_{i+1} c`, `b ≤_i c` and `a ≤ b ≤ c`, then
`a ≤_{i+1} b`. -/
theorem row_succ_respects (hR : presents A ad R) {i : ℕ} (hi : 0 < i) (hAi : A i)
    (hAs : A (i+1)) {a b c : Ord} (hab : a ≤ b) (hac : R (i+1) a c) (hbc : R i b c) :
    R (i+1) a b := by
  have Hac := (hR.2 (i+1) (by omega) hAs a c).mp hac
  have Hbc := (hR.2 i hi hAi b c).mp hbc
  refine (hR.2 (i+1) (by omega) hAs a b).mpr ⟨hab, fun blocks hlen n p hs v hv => ?_⟩
  rcases blocks with _ | ⟨k, ks⟩
  · exact Iff.rfl
  · have hks : ks.length ≤ i := by simp at hlen; omega
    have hs' : p.inScope (ks.sum + (k + n)) := by
      have : ks.sum + (k + n) = (k :: ks).sum + n := by simp only [List.sum_cons]; omega
      rw [this]; exact hs
    -- the environment after the first block
    have env (w : Fin k → Ord) (bd : Ord) (hw : ∀ j, w j < bd) (hvb : ∀ j < n, v j < bd) :
        ∀ j < k + n, push k w v j < bd := by
      intro j hj
      unfold push
      split
      · exact hw _
      · exact hvb _ (by omega)
    constructor
    · rintro ⟨w, hw, hn⟩
      refine ⟨w, fun j => (hw j).trans_le hab, fun hb => hn ?_⟩
      have e1 := Hac.2 ks (hks.trans (Nat.le_succ i)) (k + n) p hs' (push k w v)
        (env w a hw hv)
      have e2 := Hbc.2 ks hks (k + n) p hs' (push k w v)
        (env w b (fun j => (hw j).trans_le hab) (fun j hj => (hv j hj).trans_le hab))
      exact e1.mpr (e2.mp hb)
    · rintro ⟨w, hw, hn⟩
      have e2 := Hbc.2 ks hks (k + n) p hs' (push k w v)
        (env w b hw (fun j hj => (hv j hj).trans_le hab))
      have hc : sigma R A ad c p (k :: ks) v :=
        ⟨w, fun j => (hw j).trans_le ((hR.2 i hi hAi b c).mp hbc).1,
          fun h' => hn (e2.mpr h')⟩
      exact (Hac.2 (k :: ks) hlen n p hs v hv).mpr hc

/-- Predecessors of a common point along row 2 are row-2 related. -/
theorem rowTwo_preds_related (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    {x y c : Ord} (hxy : x ≤ y) (hx : R 2 x c) (hy : R 2 y c) : R 2 x y :=
  row_succ_respects (i := 1) hR one_pos h1 h2 hxy hx
    (presented_row_down hR h1 h2 (by decide) hy)

/-- **Lemma 21.7.4.** Row 2 is closed at limits: cofinally many row-2
successors of `x` below a limit `a` make `a` a row-2 successor. -/
theorem rowTwo_closed (hR : presents A ad R) (h1 : A 1) (h2 : A 2) {x a : Ord}
    (hxa : x < a) (hlim : Order.IsSuccLimit a)
    (hcof : ∀ y < a, ∃ z, y < z ∧ z < a ∧ R 2 x z) : R 2 x a := by
  have hcofLim : ∀ p < a, ∃ d < a, p < d := fun p hp =>
    hlim.isSuccPrelimit.lt_iff_exists_lt.mp hp
  have h1a : R 1 x a := by
    refine rowOne_right_at_limit hR h1 hxa hcofLim ?_
    intro d hd hda
    obtain ⟨z, hdz, hza, hz⟩ := hcof d hda
    exact rowOne_between hR h1 hd hdz.le (presented_row_down hR h1 h2 (by decide) hz)
  have H1 := (hR.2 1 one_pos h1 x a).mp h1a
  refine (hR.2 2 (by decide) h2 x a).mpr ⟨hxa.le, fun blocks hlen n p hs v hv => ?_⟩
  rcases blocks with _ | ⟨k, _ | ⟨l, _ | ⟨r, rs⟩⟩⟩
  · exact Iff.rfl
  · exact H1.2 [k] (by simp) n p hs v hv
  · have hs' : p.inScope ([l].sum + (k + n)) := by
      have : [l].sum + (k + n) = [k, l].sum + n := by simp; omega
      rw [this]; exact hs
    have env (w : Fin k → Ord) (bd : Ord) (hw : ∀ j, w j < bd) (hvb : ∀ j < n, v j < bd) :
        ∀ j < k + n, push k w v j < bd := by
      intro j hj
      unfold push
      split
      · exact hw _
      · exact hvb _ (by omega)
    constructor
    · rintro ⟨w, hw, hn⟩
      refine ⟨w, fun j => (hw j).trans hxa, fun hb => hn ?_⟩
      exact (H1.2 [l] (by simp) (k + n) p hs' (push k w v) (env w x hw hv)).mpr hb
    · rintro ⟨w, hw, hn⟩
      have ha0 : 0 < a := (zero_le : (0:Ord) ≤ x).trans_lt hxa
      obtain ⟨z, hz, hza, hxz⟩ := hcof _ (finite_sup_lt ha0 w hw)
      have hwz : ∀ j, w j < z := fun j =>
        (Finset.le_sup (f := w) (Finset.mem_univ j)).trans_lt hz
      have hzs : sigma R A ad z p [k, l] v :=
        ⟨w, hwz, fun h' => hn (one_block_up hza.le p [l] (by simp) _ h')⟩
      have Hz := (hR.2 2 (by decide) h2 x z).mp hxz
      exact (Hz.2 [k, l] (by simp) n p hs v hv).mpr hzs
  · simp at hlen

/-- The Π₃ matrix `x < y ∧ (y < z → y ≤₁ z)` (indices z=0, y=1, x=2). -/
def tailMatrix : Matrix :=
  .conj (.neg (.le 1 2)) (.neg (.conj (.neg (.le 0 1)) (.neg (.row 1 1 0))))

theorem tailMatrix_eval (t u w : Fin 1 → Ord) (v : ℕ → Ord) :
    tailMatrix.eval R A ad (push 1 t (push 1 u (push 1 w v))) ↔
      w 0 < u 0 ∧ (u 0 < t 0 → A 1 ∧ R 1 (u 0) (t 0)) := by
  simp [tailMatrix, Matrix.eval, push, not_le]

/-- Negated Σ₃ matrix: `ρ < x ∧ (x < y → y < z ∧ x ≤₂ z)` (z=0, y=1, x=2, ρ=3). -/
def climbMatrix : Matrix :=
  .neg (.conj (.neg (.le 2 3))
    (.neg (.conj (.neg (.le 1 2)) (.neg (.conj (.neg (.le 0 1)) (.row 2 2 0))))))

theorem climbMatrix_eval (t u w : Fin 1 → Ord) (v : ℕ → Ord) :
    ¬ climbMatrix.eval R A ad (push 1 t (push 1 u (push 1 w v))) ↔
      v 0 < w 0 ∧ (w 0 < u 0 → u 0 < t 0 ∧ A 2 ∧ R 2 (w 0) (t 0)) := by
  simp [climbMatrix, Matrix.eval, push, not_le]

/-- Negated Σ₃ matrix: `ρ < x ∧ (y < x → y < z ∧ z < x ∧ z ≤₂ x)`. -/
def limMatrix : Matrix :=
  .neg (.conj (.neg (.le 2 3)) (.neg (.conj (.neg (.le 2 1))
    (.neg (.conj (.neg (.le 0 1)) (.conj (.neg (.le 2 0)) (.row 2 0 2)))))))

theorem limMatrix_eval (t u w : Fin 1 → Ord) (v : ℕ → Ord) :
    ¬ limMatrix.eval R A ad (push 1 t (push 1 u (push 1 w v))) ↔
      v 0 < w 0 ∧ (u 0 < w 0 → u 0 < t 0 ∧ t 0 < w 0 ∧ A 2 ∧ R 2 (t 0) (w 0)) := by
  simp [limMatrix, Matrix.eval, push, not_le]

/-- A proper row-3 pair transfers Σ₃ formulas with three singleton blocks. -/
theorem sigma3_transfer (hR : presents A ad R) (h3 : A 3) {a c : Ord} (h : R 3 a c)
    (p : Matrix) (n : ℕ) (hs : p.inScope (3 + n)) (v : ℕ → Ord) (hv : ∀ i < n, v i < a) :
    sigma R A ad a p [1, 1, 1] v ↔ sigma R A ad c p [1, 1, 1] v :=
  ((hR.2 3 (by decide) h3 a c).mp h).2 [1, 1, 1] (by simp) n p (by simpa using hs) v hv

/-- **Target side.** A proper `<₃`-target is a limit of its
`<₁`-predecessors (Wilken, proof of Lemma 21.15, p. 431). -/
theorem third_target_rowOne_cofinal (hR : presents A ad R) (h1 : A 1) (h2 : A 2) (h3 : A 3)
    {a c : Ord} (hac : a < c) (h : R 3 a c) :
    ∀ p < c, ∃ y, p < y ∧ y < c ∧ R 1 y c := by
  have h2ac : R 2 a c := presented_row_down hR h2 h3 (by decide) h
  have hcLim := strict_higher_row_target_isLimit hR (by decide : 2 ≤ 3) h3 hac h
  have hs : tailMatrix.inScope (3 + 0) := by simp [tailMatrix, Matrix.inScope]
  let v0 : ℕ → Ord := fun _ => 0
  -- the Π₃ statement holds below a
  have hnotA : ¬ sigma R A ad a tailMatrix [1, 1, 1] v0 := by
    intro hS
    obtain ⟨w, hw, hall⟩ := sigma_three.mp hS
    obtain ⟨y, hy, hxy, hya⟩ := strict_higher_incoming_rowOne hR h1 (by decide : 2 ≤ 2) h2
      hac h2ac (w 0) (hw 0)
    obtain ⟨t, ht, hN⟩ := hall (fun _ => y) (fun _ => hy)
    exact hN ((tailMatrix_eval t _ w v0).mpr
      ⟨hxy, fun hyt => ⟨h1, rowOne_between hR h1 hyt.le (ht 0).le hya⟩⟩)
  have hnotC : ¬ sigma R A ad c tailMatrix [1, 1, 1] v0 := fun hC =>
    hnotA ((sigma3_transfer hR h3 h tailMatrix 0 hs v0
      (fun _ hi => absurd hi (Nat.not_lt_zero _))).mpr hC)
  intro p hp
  have hP : ∃ y, y < c ∧ p < y ∧ ∀ t < c, y < t → R 1 y t := by
    by_contra hno
    apply hnotC
    refine sigma_three.mpr ⟨fun _ => p, fun _ => hp, fun u hu => ?_⟩
    by_cases hpu : p < u 0
    · have hu' : ∃ t < c, u 0 < t ∧ ¬ R 1 (u 0) t := by
        by_contra hh
        exact hno ⟨u 0, hu 0, hpu, fun t ht hut => by
          by_contra hr; exact hh ⟨t, ht, hut, hr⟩⟩
      obtain ⟨t, htc, hut, htr⟩ := hu'
      refine ⟨fun _ => t, fun _ => htc, fun hE => ?_⟩
      exact htr (((tailMatrix_eval (fun _ => t) u (fun _ => p) v0).mp hE).2 hut).2
    · refine ⟨fun _ => 0, fun _ => (zero_le : (0:Ord) ≤ p).trans_lt hp, fun hE => ?_⟩
      exact hpu ((tailMatrix_eval (fun _ => 0) u (fun _ => p) v0).mp hE).1
  obtain ⟨y, hyc, hpy, hy⟩ := hP
  refine ⟨y, hpy, hyc, rowOne_right_at_limit hR h1 hyc
    (fun q hq => hcLim.isSuccPrelimit.lt_iff_exists_lt.mp hq) ?_⟩
  intro d hd hdc
  rcases lt_or_eq_of_le hd with hl | rfl
  · exact hy d hdc hl
  · exact row_reflexive hR one_pos h1 _

/-- **Lemma 21.15** (Wilken 2020, p. 431). A proper `<₃`-source is the proper
supremum of its `<₂`-predecessors. -/
theorem third_source_rowTwo_cofinal (hR : presents A ad R) (h1 : A 1) (h2 : A 2) (h3 : A 3)
    {a c : Ord} (hac : a < c) (h : R 3 a c) :
    ∀ ρ < a, ∃ x, ρ < x ∧ x < a ∧ R 2 x a := by
  have h2ac : R 2 a c := presented_row_down hR h2 h3 (by decide) h
  have haLim := strict_row_source_isLimit hR (by decide : 0 < 3) h3 hac h
  have hcof := third_target_rowOne_cofinal hR h1 h2 h3 hac h
  intro ρ hρ
  let v : ℕ → Ord := fun _ => ρ
  have hs : climbMatrix.inScope (3 + 1) := by simp [climbMatrix, Matrix.inScope]
  have hC : sigma R A ad c climbMatrix [1, 1, 1] v := by
    refine sigma_three.mpr ⟨fun _ => a, fun _ => hac, fun u hu => ?_⟩
    by_cases hau : a < u 0
    · obtain ⟨z, huz, hzc, hz⟩ := hcof (u 0) (hu 0)
      refine ⟨fun _ => z, fun _ => hzc, ?_⟩
      exact (climbMatrix_eval (fun _ => z) u (fun _ => a) v).mpr ⟨hρ, fun _ => ⟨huz, h2,
        row_succ_respects (i := 1) hR one_pos h1 h2 (hau.trans huz).le h2ac hz⟩⟩
    · exact ⟨fun _ => a, fun _ => hac, (climbMatrix_eval (fun _ => a) u (fun _ => a) v).mpr
        ⟨hρ, fun h' => absurd h' hau⟩⟩
  have hA := (sigma3_transfer hR h3 h climbMatrix 1 hs v (fun _ _ => hρ)).mpr hC
  obtain ⟨w, hw, hall⟩ := sigma_three.mp hA
  have hstep : ∀ y < a, w 0 < y → ∃ z, y < z ∧ z < a ∧ R 2 (w 0) z := by
    intro y hy hwy
    obtain ⟨t, ht, hE⟩ := hall (fun _ => y) (fun _ => hy)
    obtain ⟨_, hh⟩ := (climbMatrix_eval t (fun _ => y) w v).mp hE
    obtain ⟨hyt, _, hr⟩ := hh hwy
    exact ⟨t 0, hyt, ht 0, hr⟩
  have hρw : ρ < w 0 := by
    obtain ⟨t, _, hE⟩ := hall (fun _ => w 0) (fun _ => hw 0)
    exact ((climbMatrix_eval t (fun _ => w 0) w v).mp hE).1
  refine ⟨w 0, hρw, hw 0, rowTwo_closed hR h1 h2 (hw 0) haLim ?_⟩
  intro y hy
  have hm : max y (w 0) < a := max_lt hy (hw 0)
  have hs' : Order.succ (max y (w 0)) < a := haLim.isSuccPrelimit.succ_lt hm
  obtain ⟨z, hz, hza, hr⟩ := hstep _ hs'
    ((le_max_right _ _).trans_lt (Order.lt_succ _))
  exact ⟨z, ((le_max_left _ _).trans_lt (Order.lt_succ _)).trans hz, hza, hr⟩

/-- **Next step (Wilken 2020, p. 432).** A proper `<₃`-source is a limit of
points that are themselves proper suprema of their `<₂`-predecessors. -/
theorem third_source_limit_of_rowTwo_limits (hR : presents A ad R) (h1 : A 1) (h2 : A 2)
    (h3 : A 3) {a c : Ord} (hac : a < c) (h : R 3 a c) :
    ∀ ρ < a, ∃ y, ρ < y ∧ y < a ∧ ∀ q < y, ∃ x, q < x ∧ x < y ∧ R 2 x y := by
  have hcof := third_source_rowTwo_cofinal hR h1 h2 h3 hac h
  intro ρ hρ
  let v : ℕ → Ord := fun _ => ρ
  have hs : limMatrix.inScope (3 + 1) := by simp [limMatrix, Matrix.inScope]
  have hC : sigma R A ad c limMatrix [1, 1, 1] v := by
    refine sigma_three.mpr ⟨fun _ => a, fun _ => hac, fun u hu => ?_⟩
    by_cases hua : u 0 < a
    · obtain ⟨x, hux, hxa, hx⟩ := hcof (u 0) hua
      exact ⟨fun _ => x, fun _ => hxa.trans hac,
        (limMatrix_eval (fun _ => x) u (fun _ => a) v).mpr ⟨hρ, fun _ => ⟨hux, hxa, h2, hx⟩⟩⟩
    · exact ⟨fun _ => a, fun _ => hac, (limMatrix_eval (fun _ => a) u (fun _ => a) v).mpr
        ⟨hρ, fun h' => absurd h' hua⟩⟩
  have hA := (sigma3_transfer hR h3 h limMatrix 1 hs v (fun _ _ => hρ)).mpr hC
  obtain ⟨w, hw, hall⟩ := sigma_three.mp hA
  have hρw : ρ < w 0 := by
    obtain ⟨t, _, hE⟩ := hall (fun _ => w 0) (fun _ => hw 0)
    exact ((limMatrix_eval t (fun _ => w 0) w v).mp hE).1
  refine ⟨w 0, hρw, hw 0, fun q hq => ?_⟩
  obtain ⟨t, _, hE⟩ := hall (fun _ => q) (fun _ => hq.trans (hw 0))
  obtain ⟨hqt, htw, _, hr⟩ := ((limMatrix_eval t (fun _ => q) w v).mp hE).2 hq
  exact ⟨t 0, hqt, htw, hr⟩

end LogicUnity.CrossRepo.R3FirstLaws

#print axioms LogicUnity.CrossRepo.R3FirstLaws.row_succ_respects
#print axioms LogicUnity.CrossRepo.R3FirstLaws.rowTwo_closed
#print axioms LogicUnity.CrossRepo.R3FirstLaws.third_target_rowOne_cofinal
#print axioms LogicUnity.CrossRepo.R3FirstLaws.third_source_rowTwo_cofinal
#print axioms LogicUnity.CrossRepo.R3FirstLaws.third_source_limit_of_rowTwo_limits
