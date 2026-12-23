import LogicUnity.CrossRepo.RoadCrossRootMainTrackResCommon

/-! Audit 25: what each half of `Keeps` gives alone, and what each hypothesis of `core_no_laws` contributes. -/

namespace LogicUnity.CrossRepo.MainTrack.Audit25
set_option autoImplicit false
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Alexander313.Carlson Ordinal
universe u
variable {H : Leveled} {F : Family.{u}} {val : F.Name → Ordinal.{0}}

/-- The words preserve R₁. -/
def KeepsWords (F : Family.{u}) (val : F.Name → Ordinal.{0}) : Prop :=
  ∀ c x y, R1 (val x) (val y) → R1 (val (F.act c x)) (val (F.act c y))
/-- The omissions preserve R₁. -/
def KeepsOmissions (F : Family.{u}) (val : F.Name → Ordinal.{0}) : Prop :=
  ∀ i x y, R1 (val x) (val y) → R1 (val (F.skip i x)) (val (F.skip i y))

theorem keeps_iff : Keeps F val ↔ KeepsWords F val ∧ KeepsOmissions F val :=
  ⟨fun K => ⟨K.act,K.skip⟩,fun K => ⟨K.1,K.2⟩⟩

/-- The marks are cofinal in the core. -/
theorem marks_cofinal (V : OverCore F val) (T : Laws H F) {c : Ordinal.{0}} (hc : c < coreBound) :
    ∃ j, c ≤ val (F.mark j) := by
  have S := ((laws_iff_frame F).mp T).1
  obtain ⟨z,rfl⟩ := V.onto c hc
  obtain ⟨v,j,e⟩ := T.reached z
  exact ⟨j,by rw [← (V.same _ _).mp e]; exact V.le_skips S v z⟩

theorem marks_mono (V : OverCore F val) (T : Laws H F) {a b : ℕ} (l : a ≤ b) : val (F.mark a) ≤ val (F.mark b) := by
  rcases l.lt_or_eq with l|rfl
  · exact ((V.below _ _).mp ((T.mark_below _ _).mpr l)).le
  · exact le_rfl

/-- A word fixes the names below its critical point. -/
theorem act_fix (T : Laws H F) (c : Code) {x : F.Name} (h : F.below x (F.mark (index H c))) : F.same (F.act c x) x := by
  obtain ⟨w,m,e⟩ := T.reached x
  refine (T.skips_same w _ _).mp ?_
  have l : m < index H (carry w c) := by
    rw [index_carry,← T.mark_below]
    exact T.below_same e (T.skips_mark w _) ((T.skips_below w _ _).mpr h)
  refine T.equiv.trans (T.skips_act w c x) (T.equiv.trans (T.act_same _ e) (T.equiv.trans (T.mark_act _ _) ?_))
  rw [(point_fixed _ _).mpr l]
  exact T.equiv.symm e

/-- **Words alone**: no relation R₁ passes over a mark. -/
theorem words_walls (V : OverCore F val) (T : Laws H F) (K : KeepsWords F val) (t : ℕ) {a b : Ordinal.{0}}
    (ha : a < val (F.mark t)) (hb : val (F.mark t) ≤ b) (lb : b < coreBound) : ¬ R1 a b := by
  intro r
  obtain ⟨x,rfl⟩ := V.onto a (ha.trans (V.lt _))
  obtain ⟨y,rfl⟩ := V.onto b lb
  let c := numeral t
  have fix : F.same (F.act c x) x := act_fix T c (by rw [index_numeral]; exact (V.below _ _).mpr ha)
  have up (j : ℕ) (hj : t ≤ j) : j < point H c j := by
    refine lt_of_le_of_ne ((point_mono c).id_le j) fun e => ?_
    have := (point_fixed (H := H) c j).mp e.symm
    rw [index_numeral] at this
    omega
  have step : ∀ k : ℕ, ∃ z j, t + k ≤ j ∧ val (F.mark j) ≤ val z ∧ R1 (val x) (val z) := by
    intro k
    induction k with
    | zero => exact ⟨y,t,le_rfl,hb,r⟩
    | succ k ih =>
      obtain ⟨z,j,l,m,q⟩ := ih
      refine ⟨F.act c z,point H c j,by have := up j (by omega); omega,?_,?_⟩
      · rw [← (V.same _ _).mp (T.mark_act c j)]
        refine not_lt.mp fun k => absurd ((V.below _ _).mp ((T.act_below c _ _).mp ((V.below _ _).mpr k))) (not_lt.mpr m)
      · have := K c _ _ q
        rwa [(V.same _ _).mp fix] at this
  obtain ⟨w,l,k,no⟩ := core_wall (V.lt x)
  obtain ⟨j,hj⟩ := marks_cofinal V T k
  obtain ⟨z,i,h1,h2,q⟩ := step j
  exact no (R1_between q l.le (hj.trans ((marks_mono V T (by omega)).trans h2)))

theorem slot_low (i m : ℕ) (h : m < kappa (initial H) (root H) i) : slot H i m = m := by
  rw [slot_eq_point,point_fixed,← crit_build,build,eval_orbit]
  exact h.trans_eq (crit_uWord (initial H) (root H) i).symm

/-- **Omissions alone**: no relation R₁ passes over a mark κ_i, the critical point of the i-th omission. -/
theorem omissions_walls (V : OverCore F val) (T : Laws H F) (K : KeepsOmissions F val) (i : ℕ) {a b : Ordinal.{0}}
    (ha : a < val (F.mark (kappa (initial H) (root H) i))) (hb : val (F.mark (kappa (initial H) (root H) i)) ≤ b)
    (lb : b < coreBound) : ¬ R1 a b := by
  intro r
  obtain ⟨x,rfl⟩ := V.onto a (ha.trans (V.lt _))
  obtain ⟨y,rfl⟩ := V.onto b lb
  obtain ⟨w,m,n,p,q⟩ := T.pair x y
  have kw (w : List ℕ) (y : F.Name) (h : R1 (val x) (val y)) : R1 (val (F.skips w x)) (val (F.skips w y)) := by
    induction w with
    | nil => exact h
    | cons i w ih => exact K i _ _ ih
  have r := kw w y r
  rw [(V.same _ _).mp p,(V.same _ _).mp q] at r
  obtain ⟨i',e⟩ : ∃ i', slots H w (kappa (initial H) (root H) i) = kappa (initial H) (root H) i' := by
    clear p q r
    induction w with
    | nil => exact ⟨i,rfl⟩
    | cons j w ih =>
      obtain ⟨k,e⟩ := ih
      exact ⟨_,(congrArg (slot H j) e).trans (slot_kappa j k)⟩
  have hm : m < kappa (initial H) (root H) i' := by
    rw [← e,← T.mark_below]
    exact T.below_same p (T.skips_mark w _) ((T.skips_below w _ _).mpr ((V.below _ _).mpr ha))
  have hn : kappa (initial H) (root H) i' ≤ n := by
    rw [← e]
    refine not_lt.mp fun l => absurd ((V.below _ _).mp ((T.skips_below w _ _).mp
      (T.below_same (T.equiv.symm q) (T.equiv.symm (T.skips_mark w _)) ((T.mark_below _ _).mpr l)))) (not_lt.mpr hb)
  have fix : slot H i' m = m := slot_low i' m hm
  have step : ∀ k : ℕ, ∃ j, n + k ≤ j ∧ R1 (val (F.mark m)) (val (F.mark j)) := by
    intro k
    induction k with
    | zero => exact ⟨n,le_rfl,r⟩
    | succ k ih =>
      obtain ⟨j,l,s⟩ := ih
      refine ⟨slot H i' j,by have := slot_moves (H := H) i' j (by omega); omega,?_⟩
      have := K i' _ _ s
      rwa [(V.same _ _).mp (T.mark_skip i' m),(V.same _ _).mp (T.mark_skip i' j),fix] at this
  obtain ⟨c,l,k,no⟩ := core_wall (V.lt (F.mark m))
  obtain ⟨j,hj⟩ := marks_cofinal V T k
  obtain ⟨j',h1,s⟩ := step j
  exact no (R1_between s l.le (hj.trans (marks_mono V T (by omega))))

/-- **Without `onto` the other hypotheses can be met**: the marks alone, with the finite ordinals as values. -/
theorem without_onto (H : Leveled) : ∃ val : (points H).Name → Ordinal.{0}, Laws H (points H) ∧ Keeps (points H) val ∧
    (∀ x y, (points H).same x y ↔ val x = val y) ∧ (∀ x y, (points H).below x y ↔ val x < val y) ∧ ∀ x, val x < coreBound := by
  let v : ℕ → Ordinal.{0} := fun n => (n : Ordinal.{0})
  have eq (m n : ℕ) (h : R1 (v m) (v n)) : m = n := by
    have le : m ≤ n := (Nat.cast_le (α := Ordinal.{0})).mp (R1_le h)
    by_contra ne
    have l : (0 : Ordinal.{0}) + m < v n := by rw [zero_add]; exact (Nat.cast_lt (α := Ordinal.{0})).mpr (lt_of_le_of_ne le ne)
    exact free_zero.up m _ l (by rw [zero_add]; exact h)
  refine ⟨v,points_laws H,⟨fun c x y h => ?_,fun i x y h => ?_⟩,fun x y => ?_,fun x y => ?_,fun x => ?_⟩
  · rw [eq x y h]; exact R1_refl _
  · rw [eq x y h]; exact R1_refl _
  · exact (Nat.cast_inj (R := Ordinal.{0})).symm
  · exact (Nat.cast_lt (α := Ordinal.{0})).symm
  · have := add_nat_lt core_pos x
    rwa [zero_add] at this

/-- Uniqueness in `cores_one_map` needs the order only. -/
theorem unique_of_order {β γ : Type*} [LinearOrder β] [LinearOrder γ] [WellFoundedLT β] {f g : β → γ} (hf : StrictMono f)
    (hg : StrictMono g) (i : ∀ x, ∀ a < f x, ∃ y, f y = a) (j : ∀ x, ∀ a < g x, ∃ y, g y = a) : f = g := by
  funext x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    rcases lt_trichotomy (f x) (g x) with k|k|k
    · obtain ⟨y,hy⟩ := j x _ k
      have yx : y < x := hg.lt_iff_lt.mp (hy ▸ k)
      exact (yx.ne (hf.injective ((ih y yx).trans hy))).elim
    · exact k
    · obtain ⟨y,hy⟩ := i x _ k
      have yx : y < x := hf.lt_iff_lt.mp (hy ▸ k)
      exact (yx.ne (hg.injective ((ih y yx).symm.trans hy))).elim

#print axioms words_walls
#print axioms omissions_walls
#print axioms without_onto
#print axioms unique_of_order
#print axioms core_no_laws
#print axioms patterns_ord_fail
#print axioms moved_related
#print axioms moved_keeps
#print axioms any_ends
#print axioms split_iff
#print axioms cores_one_map
#print axioms core_two_maps
end LogicUnity.CrossRepo.MainTrack.Audit25
