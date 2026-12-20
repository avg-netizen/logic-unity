import LogicUnity.CrossRepo.JointPinsSlideOneMarkAndMotionBridge

/-!
# Restarting a row at the successor of a least top

Writing `t` for the least top of any positive demand, include its witness in
each finite test. The copy then sends every point above `t` above `t`.
Suppose all rows with roofs strictly between `t` and `c` fix every interior
pair starting at or below `t`. In a row with roof at most `c`, any fixed
prefix followed by higher points can now be replaced by an arbitrary
increasing prefix through `t`. The proof is by induction on the roof of the
row whose prefix is replaced. No pinning of the individual low points is
needed.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}

def FixedThrough (t c : Ω) : Prop :=
  ∀ m (x y : ℕ → Ω), E m x y → t < y m → y m < c →
    ∀ i < m, x i ≤ t → x i = y i

theorem Level.above (l : Level t) (e : E n x y) {i : ℕ} (v : i ≤ n) (h : t < y i) :
    t < x i := by
  obtain ⟨_,_,w⟩ := l
  exact leastTop_lt_roof_imp w (e.restrict (m:=i) (φ:=id) (fun _ _ b _ => b) rfl v) h

theorem Level.response (l : Level t) (e : E n x y) (h : t < y n)
    {F : Finset Ω} (b : ∀ r ∈ F, r < y n) :
    ∃ f, Response n x y E E F f ∧ ∀ r ∈ F, t < r → t < f r := by
  classical
  obtain ⟨W,i,s,k⟩ := l.test (z:=x 0) (x n)
  obtain ⟨f,v⟩ := e.respond (F ∪ W) (fun r j =>
    (Finset.mem_union.mp j).elim (b r) (fun a => (s r a).trans_lt h))
  have u : F ⊆ F ∪ W := Finset.subset_union_left
  have a : W ⊆ F ∪ W := Finset.subset_union_right
  have lft : t ≤ f t := k _ a _ ⟨v.mono,v.fix,v.bound,v.keep⟩
  exact ⟨f,⟨fun _ j _ r => v.mono _ (u j) _ (u r),
    fun _ j => v.fix _ (u j),fun _ r j => v.pin _ r (u j),fun _ j => v.bound _ (u j),
    fun _ _ _ d w => v.keep _ _ _ d (fun _ r => ⟨u (w _ r).1,u (w _ r).2⟩)⟩,
    fun _ j r => lft.trans_lt (v.mono _ (a i) _ (u j) r)⟩

omit [WellFoundedLT Ω] in
theorem rep_inc (v : ∀ i j, i < j → j ≤ n → x i < x j) (_r : s ≤ n) (h : t < x s)
    (w : ∀ i j, i < j → j < s → z i < z j) (l : ∀ i < s, z i ≤ t) :
    ∀ i j, i < j → j ≤ n → replacePrefix x s z i < replacePrefix x s z j := by
  intro i j ij jn
  by_cases b : j < s
  · simpa [replacePrefix,b,ij.trans b] using w i j ij b
  rw [replacePrefix, replacePrefix, if_neg b]
  split
  next u =>
    have d : x s ≤ x j := (le_of_not_gt b).eq_or_lt.elim
      (fun e => (congrArg x e).le) (fun k => (v _ _ k jn).le)
    exact ((l _ u).trans_lt h).trans_le d
  exact v i j ij jn

theorem rep_shape (e : E n x y) (r : s ≤ n) (h : t < x s)
    (w : ∀ i j, i < j → j < s → z i < z j) (l : ∀ i < s, z i ≤ t) :
    Shape n (replacePrefix x s z) (replacePrefix y s z) := by
  refine ⟨rep_inc e.shape.left r h w l,
    rep_inc e.shape.right r (h.trans_le (e.shape.le _ r)) w l,?_⟩
  intro i hi
  simp only [replacePrefix]
  split
  · exact le_rfl
  exact e.shape.le _ hi

/-- The induction hypothesis is applied to a lower row after copying.
The copied prefix is fixed, but its values need not be below the cut. -/
theorem restart_prefix (l : Level t) (k : FixedThrough t c) (e : E n x y)
    (roof : y n ≤ c) (r : s ≤ n) (h : t < x s) (f : ∀ i < s, x i = y i)
    (w : ∀ i j, i < j → j < s → z i < z j) (v : ∀ i < s, z i ≤ t) :
    E n (replacePrefix x s z) (replacePrefix y s z) := by
  classical
  suffices main : ∀ a : Ω, ∀ n (x y : ℕ → Ω), E n x y → y n = a → a ≤ c →
      ∀ s ≤ n, t < x s → (∀ i < s, x i = y i) →
        ∀ z : ℕ → Ω, (∀ i j, i < j → j < s → z i < z j) → (∀ i < s, z i ≤ t) →
          E n (replacePrefix x s z) (replacePrefix y s z) from
    main (y n) n x y e rfl roof s r h f z w v
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro n x y e ya ac s sn hs fixed z inc small
    subst a
    rcases Nat.eq_zero_or_pos s with rfl|s0
    · exact e.congr (fun _ _ => by simp [replacePrefix]) (fun _ _ => by simp [replacePrefix])
    have big (i) (v : s ≤ i) (j : i ≤ n) : t < x i := by
      rcases v.eq_or_lt with rfl|b
      · exact hs
      exact hs.trans (e.shape.left _ _ b j)
    have xn := big _ sn le_rfl
    refine unfold_E.mpr ⟨rep_shape e sn hs inc small,?_⟩
    intro F low
    rw [replacePrefix,if_neg (not_lt.mpr sn)] at low
    obtain ⟨g,G,A⟩ := Level.response l e (xn.trans_le (e.shape.le _ le_rfl)) low
    let u (r : Ω) := if r ≤ t then r else g r
    have old {r} (b : r ≤ t) : u r = r := if_pos b
    have new {r} (b : t < r) : u r = g r := if_neg b.not_ge
    refine ⟨u,?_,?_,?_,?_,?_⟩
    · intro a i b j ab
      rcases le_or_gt b t with d|d
      · rwa [old d,old (ab.le.trans d)]
      rw [new d]
      rcases le_or_gt a t with r|r
      · rw [old r]; exact r.trans_lt (A _ j d)
      rw [new r]; exact G.mono _ i _ j ab
    · intro a _ b
      rw [replacePrefix,if_pos s0] at b
      exact old (b.le.trans (small _ s0))
    · intro i v j
      simp only [replacePrefix] at j ⊢
      split at j <;> rename_i b
      · simp only [if_pos b]; exact old (small _ b)
      simp only [if_neg b]
      rw [new ((big i (le_of_not_gt b) v).trans_le (e.shape.le _ v))]
      exact G.pin i v j
    · intro a i
      rw [replacePrefix,if_neg (not_lt.mpr sn)]
      rcases le_or_gt a t with b|b
      · rw [old b]; exact b.trans_lt xn
      rw [new b]; exact G.bound _ i
    intro m X Y H inF
    have V := G.keep _ _ _ H inF
    rcases le_or_gt (Y m) t with lt|gt
    · have sm (i) (j : i ≤ m) : Y i ≤ t := by
        rcases j.eq_or_lt with rfl|b
        · exact lt
        exact (H.shape.right _ _ b le_rfl).le.trans lt
      exact H.congr (fun i j => (old ((H.shape.le _ j).trans (sm i j))).symm)
        (fun i j => (old (sm i j)).symm)
    have ex : ∃ i, t < X i := ⟨m,Level.above l H le_rfl gt⟩
    let j := Nat.find ex
    have jm : j ≤ m := Nat.find_min' ex (Level.above l H le_rfl gt)
    have lo (i) (b : i < j) : X i ≤ t := le_of_not_gt (Nat.find_min ex b)
    have hi (i) (b : j ≤ i) (d : i ≤ m) : t < X i := by
      have q : t < X j := Nat.find_spec ex
      rcases b.eq_or_lt with rfl|b
      · exact q
      exact q.trans (H.shape.left _ _ b d)
    have eq (i) (b : i < j) := k m X Y H gt ((low _ (inF m le_rfl).2).trans_le ac)
      i (b.trans_le jm) (lo i b)
    have vm : (g ∘ Y) m < y n := (G.bound _ (inF _ le_rfl).2).trans_le (e.shape.le _ le_rfl)
    have T := ih _ vm m (g ∘ X) (g ∘ Y) V rfl (vm.le.trans ac) j jm
      (A _ (inF j jm).1 (hi j le_rfl jm)) (fun i b => congrArg g (eq i b))
      X (fun _ _ b d => H.shape.left _ _ b (d.le.trans jm)) lo
    refine T.congr ?_ ?_
    · intro i h
      rcases lt_or_ge i j with b|b
      · simpa [replacePrefix,b] using (old (lo _ b)).symm
      simpa [replacePrefix,b.not_gt] using (new (hi _ b h)).symm
    intro i h
    rcases lt_or_ge i j with b|b
    · simp only [replacePrefix,if_pos b, Function.comp_apply, ← eq i b, old (lo _ b)]
    simpa [replacePrefix,b.not_gt] using (new ((hi _ b h).trans_le (H.shape.le _ h))).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.restart_prefix

