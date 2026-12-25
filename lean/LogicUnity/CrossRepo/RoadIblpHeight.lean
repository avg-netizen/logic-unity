import LogicUnity.CrossRepo.RoadIblpFive

/-! Qi's rank of a covered tape is at most the height of the covering diagram under iBLP steps (`rank_le_height`), and
smaller if the tape begins with M or a deletion (`rank_lt_height`).  So the rank of the tape D is below the height of
`op D 2`, one step under D (`rawD_rank_lt`), and the rank of S(2,3,4,5) is below the height of that diagram.
Upper bounds only: nothing here says that a tape carries out the steps of a diagram. -/
namespace LogicUnity.CrossRepo.RoadIblpHeight

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan RoadIblpFacts RoadIblpWays
  RoadIblpRungs RoadIblpCover RoadIblpCopy RoadIblpCall RoadIblpLimit RoadIblpRank RoadIblpD RoadIblpRaw RoadIblpOrder
  RoadIblpRuleM RoadIblpRuleE RoadIblpFive
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawCallOrder CheckedRawCallOrder
  OmegaLinedSeeds RawNumericLeaves RawMacroLeaves

/-- the height of a reached diagram under iBLP steps -/
noncomputable def height {D X : Diagram} (F : Facts D) (r : Reach D X) : Ordinal.{0} := (reach_acc F r).rank

theorem height_lt {D X Y : Diagram} (F : Facts D) (r : Reach D X) (s : Reach D Y) (h : Relation.TransGen Child Y X) :
    height F s < height F r := by
  have key : ∀ {Y}, Relation.TransGen Child Y X → ∀ s : Reach D Y, height F s < height F r := by
    intro Y h
    induction h using Relation.TransGen.head_induction_on with
    | single h => exact fun s => Acc.rank_lt_of_rel (reach_acc F r) h
    | head h k ih =>
      rename_i Y Z
      intro s
      have z : Reach D Z := by
        clear ih s
        have : ∀ {Z}, Relation.TransGen Child Z X → Reach D Z := by
          intro Z k
          induction k using Relation.TransGen.head_induction_on with
          | single h => obtain ⟨_, n, rfl⟩ := h; exact .next r n
          | head h _ ih => obtain ⟨_, n, rfl⟩ := h; exact .next ih n
        exact this k
      exact (Acc.rank_lt_of_rel (reach_acc F z) h).trans (ih z)
  exact key h s

/-- one call of a covered tape: the new tape is covered strictly below -/
theorem call_below {D X : Diagram} (F : Facts D) (r : Reach D X) {P Q : Pat} (g : Good' P) {φ : ℕ → ℕ}
    (c : Cov φ (dg P) X) {j : ℕ} (h : rawStep P j = some Q) :
    ∃ φ' X', ∃ s : Reach D X', Good' Q ∧ Cov φ' (dg Q) X' ∧ height F s < height F r := by
  obtain ⟨k, gQ⟩ := raw_call g h
  obtain ⟨φ', X', s, t, c', _⟩ := call_covered F r c (dg_tape g.valid) k
  exact ⟨φ', X', s, gQ, c', height_lt F r s t⟩

/-- the height of a tape under calls; every call counts here, also those that leave Qi's rank unchanged -/
noncomputable def calls {P : Pat} (h : Acc (StepR rawStep) P) : Ordinal.{0} := h.rank

theorem calls_le {P : Pat} (h : Acc (StepR rawStep) P) {o : Ordinal.{0}}
    (k : ∀ Q (s : StepR rawStep Q P), calls (h.inv s) < o) : calls h ≤ o := by
  unfold calls; rw [Acc.rank_eq]
  exact Ordinal.iSup_le fun q => Order.succ_le_of_lt (k q.1 q.2)

/-- Qi's rank is at most the height under calls. -/
theorem rank_le_calls {P : Pat} {α : Ordinal.{0}} (r : HasRankRaw P α) : ∀ h : Acc (StepR rawStep) P, α ≤ calls h := by
  have lt : ∀ {P Q : Pat} (h : Acc (StepR rawStep) P) (s : StepR rawStep Q P), calls (h.inv s) < calls h :=
    fun h s => Acc.rank_lt_of_rel h s
  induction r with
  | zero _ => exact fun _ => zero_le
  | del e _ ih => exact fun h => (ih _).trans (lt h ⟨0, by unfold rawStep; rw [e]; rfl⟩).le
  | succ e _ ih => exact fun h => Order.add_one_le_of_lt ((ih _).trans_lt (lt h ⟨0, by unfold rawStep; rw [e]; rfl⟩))
  | lim f q e eq _ ih =>
    exact fun h => Ordinal.iSup_le fun m => (ih m _).trans (lt h ⟨m, by unfold rawStep; rw [e]; exact eq m⟩).le
  | trans e eq _ ih => exact fun h => (ih _).trans (lt h ⟨0, by unfold rawStep; rw [e]; exact eq⟩).le

/-- **The height of a covered tape under calls is at most the height of the covering diagram.** -/
theorem calls_le_height {D : Diagram} (F : Facts D) {P : Pat} (h : Acc (StepR rawStep) P) :
    ∀ {φ : ℕ → ℕ} {X : Diagram} (r : Reach D X), Good' P → Cov φ (dg P) X → calls h ≤ height F r := by
  induction h with
  | intro P a ih =>
    intro φ X r g c
    refine calls_le _ fun Q s => ?_
    obtain ⟨j, hj⟩ := s
    obtain ⟨_, _, t, gQ, c', l⟩ := call_below F r g c hj
    exact (ih Q ⟨j, hj⟩ t gQ c').trans_lt l

/-- **The rank of a covered tape is at most the height of the covering diagram.** -/
theorem rank_le_height {D : Diagram} (F : Facts D) {P : Pat} {α : Ordinal.{0}} (h : HasRankRaw P α) :
    ∀ {φ : ℕ → ℕ} {X : Diagram} (r : Reach D X), Good' P → Cov φ (dg P) X → α ≤ height F r := by
  induction h with
  | zero _ => exact fun _ _ _ => zero_le
  | del e _ ih =>
    intro φ X r g c
    obtain ⟨_, _, s, gQ, c', l⟩ := call_below F r g c (j := 0) (by unfold rawStep; rw [e]; rfl)
    exact (ih s gQ c').trans l.le
  | succ e _ ih =>
    intro φ X r g c
    obtain ⟨_, _, s, gQ, c', l⟩ := call_below F r g c (j := 0) (by unfold rawStep; rw [e]; rfl)
    exact Order.add_one_le_of_lt ((ih s gQ c').trans_lt l)
  | lim f q e eq _ ih =>
    intro φ X r g c
    refine Ordinal.iSup_le fun m => ?_
    obtain ⟨_, _, s, gQ, c', l⟩ := call_below F r g c (j := m) (by unfold rawStep; rw [e]; exact eq m)
    exact (ih m s gQ c').trans l.le
  | trans e eq _ ih =>
    intro φ X r g c
    obtain ⟨_, _, s, gQ, c', l⟩ := call_below F r g c (j := 0) (by unfold rawStep; rw [e]; exact eq)
    exact (ih s gQ c').trans l.le

/-- **It is smaller if the first call is an M.** -/
theorem rank_lt_height {D X : Diagram} (F : Facts D) {P : Pat} {α : Ordinal.{0}} (h : HasRankRaw P α) {φ : ℕ → ℕ}
    (r : Reach D X) (g : Good' P) (c : Cov φ (dg P) X) (e : Raw.case P = .M) : α < height F r := by
  cases h with
  | trans _ eq k =>
    obtain ⟨_, _, s, gQ, c', l⟩ := call_below F r g c (j := 0) (by unfold rawStep; rw [e]; exact eq)
    exact (rank_le_height F k s gQ c').trans_lt l
  | zero e' => rw [e] at e'; cases e'
  | del e' => rw [e] at e'; cases e'
  | succ e' => rw [e] at e'; cases e'
  | lim _ _ e' => rw [e] at e'; cases e'

/-- M of the tape D -/
def rawMD : Pat := [([0,1,2],1), ([0,1,2,3],1), ([0,1,2,3,4],2), ([2,3,4,5],1), ([2,3,4,5,6],2), ([2,3,4,5,6,7],3),
  ([2,3,4,5,6,7,8],3)]

theorem M_rawD : M rawD = some rawMD := by decide +kernel
theorem case_rawD : Raw.case rawD = .M := by decide +kernel
theorem case_rawMD : Raw.case rawMD = .M := by decide +kernel

theorem rawMD_cov : Cov id (dg rawMD) (op D 2) := by
  refine ⟨strictMono_id, rfl, rfl, by decide +kernel, fun v a b => ?_⟩
  have h : ∀ v < 7, RowB id (dg rawMD) (op D 2) {v + 1} (v + 1) := by decide +kernel
  have b : v ≤ 7 := b
  have := h (v - 1) (by omega)
  rw [show v - 1 + 1 = v by omega] at this
  exact this.ok

/-- **The rank of the tape D is smaller than the height of `op D 2`.** -/
theorem rawD_rank_lt (F : Facts D) {α : Ordinal.{0}} (h : HasRankRaw rawD α) :
    α < height F (.next .here 2) := by
  have g := (raw_call rawD_good (j := 0) (Q := rawMD) (by unfold rawStep; rw [case_rawD]; exact M_rawD)).2
  cases h with
  | trans _ eq k =>
    rw [M_rawD] at eq; cases eq
    exact rank_lt_height F k _ g rawMD_cov case_rawMD
  | zero e => rw [case_rawD] at e; cases e
  | del e => rw [case_rawD] at e; cases e
  | succ e => rw [case_rawD] at e; cases e
  | lim _ _ e => rw [case_rawD] at e; cases e

/-- the same for every tape reached from D by calls -/
theorem below_D_rank_lt (F : Facts D) {P : Pat} (h : Relation.ReflTransGen (StepR rawStep) P rawD) {α : Ordinal.{0}}
    (r : HasRankRaw P α) : α < height F (.next .here 2) := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨Q, h, j, hj⟩
  · subst e; exact rawD_rank_lt F r
  have eQ : Q = rawMD := by
    unfold rawStep at hj; rw [case_rawD] at hj
    by_cases j0 : j = 0
    · simp only [j0, if_true] at hj; rw [M_rawD] at hj; exact (Option.some.inj hj).symm
    · simp [j0] at hj
  subst eQ
  have g := (raw_call rawD_good (j := 0) (Q := rawMD) (by unfold rawStep; rw [case_rawD]; exact M_rawD)).2
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨Q', h', j', hj'⟩
  · subst e; exact rank_lt_height F r _ g rawMD_cov case_rawMD
  · obtain ⟨φ, X, s, g', c, l⟩ := call_below F (.next .here 2) g rawMD_cov hj'
    have key : ∀ {P : Pat}, Relation.ReflTransGen (StepR rawStep) P Q' →
        ∃ φ X, ∃ t : Reach D X, Good' P ∧ Cov φ (dg P) X ∧ height F t ≤ height F s := by
      intro P h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨φ, X, s, g', c, le_rfl⟩
      | head st _ ih =>
        obtain ⟨i, hi⟩ := st
        obtain ⟨_, _, t, g1, c1, l1⟩ := ih
        obtain ⟨φ2, X2, t2, g2, c2, l2⟩ := call_below F t g1 c1 hi
        exact ⟨φ2, X2, t2, g2, c2, l2.le.trans l1⟩
    obtain ⟨_, _, t, g1, c1, l1⟩ := key h'
    exact (rank_le_height F r t g1 c1).trans_lt (l1.trans_lt l)

/-- the height of the tape D under calls -/
theorem rawD_calls_le (F : Facts D) (h : Acc (StepR rawStep) rawD) : calls h ≤ height F (.next .here 2) + 1 := by
  refine calls_le h fun Q s => ?_
  obtain ⟨j, hj⟩ := s
  have eQ : Q = rawMD := by
    unfold rawStep at hj; rw [case_rawD] at hj
    by_cases j0 : j = 0
    · simp only [j0, if_true] at hj; rw [M_rawD] at hj; exact (Option.some.inj hj).symm
    · simp [j0] at hj
  subst eQ
  exact Order.lt_add_one_iff.mpr (calls_le_height F _ _ (raw_call rawD_good hj).2 rawMD_cov)

theorem step_two_lt (F : Facts D) : height F (.next .here 2) < height F .here :=
  height_lt F _ _ (.single ⟨by decide, 2, rfl⟩)

/-- the tape S(2,3,4,5) -/
def rawFour : Pat := rawD.take 4

/-- **The rank of S(2,3,4,5) is smaller than the height of that diagram.** -/
theorem rawFour_rank_lt (F : Facts D) {α : Ordinal.{0}} (h : HasRankRaw rawFour α) :
    α < height F (.next (.next .here 0) 0) := by
  have e : dg rawFour = op (op D 0) 0 := by decide +kernel
  have v : Valid rawFour := valid_iff_syntax.mpr (by decide +kernel)
  have g : Good' rawFour := ⟨v, by
    have : dg rawFour <+: dg rawD := by decide +kernel
    exact settled_prefix (dg_tape rawD_good.valid) this rawD_good.settled⟩
  exact rank_lt_height F h _ g (φ := id) (e ▸ cov_self (dg_tape v)) (by decide +kernel)

end LogicUnity.CrossRepo.RoadIblpHeight
