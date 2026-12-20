import LogicUnity.CrossRepo.JointPinsWellorderCut

/-!
# A first Laver–Steel failure can occur only at a limit

In the critical order of a series, an adjacent pair has just one
nontrivial position at the upper level trivial at the lower. More
generally, a first failure of the test has a descending sequence of
slots whose critical levels strictly increase to the failed level.
-/

namespace LogicUnity.CrossRepo.RealizeDirect.Series

open RealizeLaverLimit RealizeOrderLimit

variable (C : Series) {l k : C.Levels}

theorem half_value {m : ℕ} {x : Point} (h : x.val m = 2^m)
    (v : x.val (m+1) ≠ 2^(m+1)) : x.val (m+1) = 2^m := by
  obtain ⟨a,b⟩ := range x (m+1)
  have t := project x (Nat.le_succ m)
  rw [h] at t
  obtain ⟨i,e⟩ := (Proofs.III25.positiveResidue_top_iff (Nat.two_pow_pos _) a).mp t
  have u : 0 < i := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at e; omega)
  have d : i < 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^m)
    rw [← e,←pow_succ]
    exact lt_of_le_of_ne b v
  rw [e,show i = 1 by omega,mul_one]

theorem residual_unique (b : l < k) (gap : ∀ j, l < j → k ≤ j) {x y : C.Space}
    (a : ¬ C.Live l x ∧ C.Live k x) (d : ¬ C.Live l y ∧ C.Live k y) :
    C.place k x = C.place k y := by
  obtain ⟨i,m,n,x,y,rfl,rfl,rfl,rfl⟩ := C.joint_places l k x y
  have e : n = m+1 := le_antisymm
    ((leg_mono C.steps i).le_iff_le.mp
      (gap _ (leg_mono C.steps i (Nat.lt_succ_self m))))
    ((leg_mono C.steps i).lt_iff_lt.mp b)
  subst n
  simp only [live_put,not_ne_iff] at a d
  rw [place_same,cut_test,half_value a.1 a.2,half_value d.1 d.2]

theorem steel_adjacent (b : l < k) (gap : ∀ j, l < j → k ≤ j) :
    WellFounded (C.Steel k) ↔ WellFounded (C.Steel l) := by
  refine ⟨C.downward b.le,fun h => C.steel_of_residual b.le h ?_⟩
  exact ⟨fun x => .intro _ fun y a => False.elim
    ((C.residual_unique b gap y.prop x.prop).not_lt a)⟩

def FirstFailure (k : C.Levels) :=
  ¬ WellFounded (C.Steel k) ∧ ∀ l, l < k → WellFounded (C.Steel l)

theorem FirstFailure.between {C : Series} {l k : C.Levels} (h : C.FirstFailure k) (b : l < k) :
    ∃ a, l < a ∧ a < k := by
  by_contra! gap
  exact h.1 ((C.steel_adjacent b gap).mpr (h.2 _ b))

/-- A descending sequence in one block, whose levels of last agreement
with the unit increase strictly and cofinally below the block. -/
def Rising (k : C.Levels) :=
  ∃ (w : ℕ → C.Space) (a : ℕ → C.Levels),
    (∀ n, C.place k (w (n+1)) < C.place k (w n)) ∧
    (∀ n l, ¬ C.Live l (w n) ↔ l ≤ a n) ∧
    StrictMono a ∧ (∀ n, a n < k) ∧ (∀ l, l < k → ∃ n, l < a n)

theorem rising_forces_failure (e : C.Rising k) : ¬ WellFounded (C.Steel k) := by
  obtain ⟨w,_,d,_⟩ := e
  intro h
  exact (not_acc_iff_exists_descending_chain.mpr
    ⟨w,rfl,fun n => (C.inside k _ _).mp (d n)⟩)
      (((C.right_iff_steel k).mpr h).transGen.apply (w 0))

theorem list_levels : ∃ f : ℕ → C.Levels, Function.Surjective f := by
  refine ⟨fun n => C.atLevel n.unpair.1 n.unpair.2,fun x => ?_⟩
  obtain ⟨i,m,rfl⟩ := full _ x
  exact ⟨Nat.pair i m,by simp only [Nat.unpair_pair]; rfl⟩

theorem FirstFailure.rising {C : Series} {k : C.Levels} (h : C.FirstFailure k) : C.Rising k := by
  have no : ¬ WellFounded (C.Right k) := mt (C.right_iff_steel k).mp h.1
  obtain ⟨x,v⟩ : ∃ x, ¬ Acc (C.Right k) x := by
    by_contra! a
    exact no ⟨a⟩
  obtain ⟨w,_,s⟩ := not_acc_iff_exists_descending_chain.mp v
  have live (i : ℕ) : C.Live k (w i) := (s i).1
  have exists_val (i : ℕ) : ∃ a, ∀ l, ¬ C.Live l (w i) ↔ l ≤ a := by
    have e : w i ≠ C.unit := by
      intro t
      exact live i (t ▸ C.cut_unit k)
    obtain ⟨a,u,_⟩ := last_level e
    refine ⟨a,fun l => ?_⟩
    simpa only [Live,not_ne_iff,cut_unit] using u l
  choose a val using exists_val
  have b (i : ℕ) : a i < k := not_le.mp (fun g => (val i k).mpr g (live i))
  obtain ⟨f,surj⟩ := C.list_levels
  have forward (n i : ℕ) :
      ∃ j > i, a i < a j ∧ (f n < k → f n < a j) := by
    let t := if f n < k then max (a i) (f n) else a i
    have lo : t < k := by
      dsimp only [t]
      split
      · exact max_lt (b _) (by assumption)
      · exact b _
    obtain ⟨u,p,q⟩ := h.between lo
    obtain ⟨j,r,z⟩ := C.inactive_often q.le (h.2 _ q) w s i
    have g := p.trans_le ((val j u).mp z)
    refine ⟨j,r,lt_of_le_of_lt ?_ g, fun e => lt_of_le_of_lt ?_ g⟩
    · dsimp only [t]
      split
      · exact le_max_left _ _
      · exact le_rfl
    · rw [show t = max (a i) (f n) from if_pos e]
      exact le_max_right _ _
  choose jump rise spec using forward
  let φ (n : ℕ) : ℕ := Nat.rec 0 (fun j i => jump j i) n
  have d : StrictAnti (fun n => C.place k (w n)) :=
    strictAnti_nat_of_succ_lt (fun i => C.right_less (s i))
  refine ⟨fun i => w (φ i),fun i => a (φ i),fun i => d (rise i (φ i)),
    fun i => val (φ i),strictMono_nat_of_lt_succ (fun i => (spec i (φ i)).1),
    fun i => b (φ i),?_⟩
  intro l g
  obtain ⟨i,rfl⟩ := surj l
  exact ⟨i+1,(spec i (φ i)).2 g⟩

theorem steel_iff_no_rise [WellFoundedLT C.Levels] :
    (∀ k, WellFounded (C.Steel k)) ↔ ∀ k, ¬ C.Rising k := by
  refine ⟨fun t k r => C.rising_forces_failure r (t k),fun t k => ?_⟩
  have wf : WellFounded (fun a b : C.Levels => a < b) := wellFounded_lt
  induction k using wf.induction with
  | h k ih =>
    by_contra no
    exact t k (FirstFailure.rising (C := C) (k := k) ⟨no,ih⟩)

theorem slots_iff_no_rise :
    WellFoundedLT C.Slots ↔ WellFoundedLT C.Levels ∧ ∀ k, ¬ C.Rising k := by
  rw [← steel_iff]
  constructor
  · intro t
    letI := C.level_order t
    exact ⟨this,(C.steel_iff_no_rise).mp t⟩
  · rintro ⟨h,t⟩
    exact (C.steel_iff_no_rise).mpr t

end LogicUnity.CrossRepo.RealizeDirect.Series

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.steel_adjacent
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.FirstFailure.rising
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.steel_iff_no_rise
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.slots_iff_no_rise
