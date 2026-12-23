import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwoMove

/-! Audit 31, B: in which way the two points of an R₂-pair move. -/

namespace LogicUnity.CrossRepo.MainTrack.Chain
set_option autoImplicit false
open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Alexander313.Carlson Ordinal

#check @R2_respects_R1
#check @point_eq
#check @index_app
#check @point_fixed

/-- Each number is the index of a word. -/
theorem has_index (H : Leveled) (n : ℕ) : ∃ c, index H c = n := by
  refine ⟨numeral n, ?_⟩
  exact (point_mono (H := H) .gen).injective ((index_app H .gen (numeral n)).symm.trans (point_eq H .gen n).symm)

/-- **towered: both points of an R₂-pair stay, or lie in the block of the same mark.** -/
theorem same_block {n : ℕ} {a b : Ordinal.{0}} (l : a < b) (r : R2 a b) :
    (∀ h : ℕ → ℕ, shove n h a = a ∧ shove n h b = b) ∨
    ∃ k : ℕ, ∃ ρ σ, 0 < ρ ∧ ρ < σ ∧ σ < block n ∧ a = post n k + ρ ∧ b = post n k + σ := by
  have M := post_mono n
  rcases spots (n := n) a with ka|⟨i,ρ,ka,rfl⟩|ka
  · have kb : b < block n := by
      by_contra t
      exact under_free n ka (not_lt.mp t) (R2_R1 r)
    exact Or.inl fun h => ⟨go_low M (by rwa [post_zero]), go_low M (by rwa [post_zero])⟩
  · rcases zero_or ρ with p|rfl
    · have kb : b < post n (i+1) := by
        by_contra t
        exact inside_free n i p ka (not_lt.mp t) (R2_R1 r)
      have e := add_split (le_self_add.trans l.le : post n i ≤ b)
      refine Or.inr ⟨i, ρ, b - post n i, p, ?_, ?_, rfl, e.symm⟩
      · rw [← e] at l; exact (add_lt_add_iff_left _).mp l
      · rw [← e, post_succ] at kb; exact (add_lt_add_iff_left _).mp kb
    · rw [add_zero] at l r
      exact absurd r (post_wall n i _ le_rfl _ l)
  · exact Or.inl fun h => ⟨go_high M ka, go_high M fun k => (ka k).trans l.le⟩

section
variable {H : Leveled} {F : Family.{0}} {val : F.Name → Ordinal.{0}}

/-- **No action can move the two points of an R₂-pair by different marks.** For every family whose names are read as the ordinals below C,
with the weaker laws, `Least`, `Clean`, and arrows of words that keep R₂: if a = m i + ρ lies behind mark i and a < b, a ≤₂ b, then b lies
behind the same mark. -/
theorem one_mark (R : Reads F coreBound val) (T : Frame H F) (le : Least F) (cl : Clean F)
    (keep : ∀ c x y, R2 (val x) (val y) → R2 (val (F.act c x)) (val (F.act c y)))
    {x y : F.Name} {i : ℕ} {ρ : Ordinal.{0}} (hρ : ρ < gap (fun n => val (F.mark n)) i) (ex : val x = val (F.mark i) + ρ)
    (r : R2 (val x) (val y)) : val y < val (F.mark (i+1)) := by
  set m : ℕ → Ordinal.{0} := fun n => val (F.mark n) with hm
  obtain ⟨rail, ha, -⟩ := (classify R).mp ⟨T, le, cl⟩
  have M : StrictMono m := rail.mono
  by_contra far
  rw [not_lt] at far
  have low : val x < m (i+1) := by rw [ex]; exact gap_lt M hρ
  -- the points that are ≤₂-above m k + ρ
  let Up (k : ℕ) (b : Ordinal.{0}) : Prop := ρ < gap m k ∧ R2 (m k + ρ) b
  have act (c : Code) {k : ℕ} {z w : F.Name} (g : ρ < gap m k) (ez : val z = m k + ρ) (q : R2 (val z) (val w)) :
      Up (point H c k) (val (F.act c w)) := by
    have := keep c z w q
    rw [ha c z, ez, go_at M g] at this
    exact ⟨g.trans_le (rail.act c k), this⟩
  -- above each mark there is such a point, for k = i
  have high (N : ℕ) : ∃ w, R2 (val x) (val w) ∧ m N ≤ val w := by
    induction N with
    | zero => exact ⟨y, r, (M.monotone (Nat.zero_le _)).trans far⟩
    | succ N ih =>
      obtain ⟨w, q, l⟩ := ih
      rcases le_or_gt N i with t|t
      · exact ⟨y, r, (M.monotone (by omega)).trans far⟩
      obtain ⟨c, hc⟩ := has_index H N
      have fx : point H c i = i := (point_fixed c i).mpr (by omega)
      have mv : N + 1 ≤ point H c N := Nat.succ_le_of_lt (lt_of_le_of_ne (point_mono c).le_apply
        fun e => absurd ((point_fixed c N).mp e.symm) (by omega))
      have q' := (act c hρ ex q).2
      rw [fx, ← ex] at q'
      refine ⟨F.act c w, q', (M.monotone mv).trans ?_⟩
      rw [ha c w, ← go_mark M (h := point H c)]
      exact (go_mono M ((rail.act c).room M (point_mono c)) (point_mono c)).monotone l
  -- move i up
  obtain ⟨c, hc⟩ := has_index H i
  let f := point H c
  have fm : StrictMono f := point_mono c
  have up (k : ℕ) (l : i ≤ k) : k < f k := lt_of_le_of_ne fm.le_apply
    fun e => absurd ((point_fixed c k).mp e.symm) (by omega)
  let s : ℕ → ℕ := fun n => f^[n] i
  have ss (n) : s (n+1) = f (s n) := Function.iterate_succ_apply' f n i
  have si (n) : i ≤ s n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [ss]; exact ih.trans (up _ ih).le
  have sm : StrictMono s := strictMono_nat_of_lt_succ fun n => by rw [ss]; exact up _ (si n)
  have later (n d : ℕ) {z w : F.Name} (g : ρ < gap m (s n)) (ez : val z = m (s n) + ρ) (q : R2 (val z) (val w)) :
      ρ < gap m (s (n+d)) ∧ ∃ z' w', val z' = m (s (n+d)) + ρ ∧ R2 (val z') (val w') ∧ val w ≤ val w' := by
    induction d with
    | zero => exact ⟨g, z, w, ez, q, le_rfl⟩
    | succ d ih =>
      obtain ⟨g', z', w', ez', q', l⟩ := ih
      have a := act c g' ez' q'
      rw [← add_assoc, ss]
      refine ⟨a.1, F.act c z', F.act c w', by rw [ha c z', ez', go_at M g'], keep c z' w' q', l.trans ?_⟩
      rw [ha c w']
      exact (go_mono M ((rail.act c).room M fm) fm).le_apply
  have all (n N : ℕ) : ρ < gap m (s n) ∧ ∃ z w, val z = m (s n) + ρ ∧ R2 (val z) (val w) ∧ m N ≤ val w := by
    obtain ⟨w, q, l⟩ := high N
    obtain ⟨g, z', w', a, b, l'⟩ := later 0 n (z := x) (w := w) hρ ex q
    rw [zero_add] at g a
    exact ⟨g, z', w', a, b, l.trans l'⟩
  -- an infinite chain in the relation R₂
  refine no_two_omega (fun n => m (s n) + ρ) ⟨?_, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun n => (gap_lt M (all n 0).1).trans_le ?_
    exact (M.monotone (Nat.succ_le_of_lt (sm (Nat.lt_succ_self n)))).trans le_self_add
  · intro n
    obtain ⟨-, z, w, ez, -⟩ := all n 0
    rw [← ez]; exact R.lt z
  · intro p q pq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le pq
    obtain ⟨g, z, w, ez, u, hw⟩ := all p (s (p+d) + 1)
    obtain ⟨g', z', w', ez', u', l⟩ := later p d g ez u
    rw [ez] at u
    rw [ez'] at u'
    have b : m (s (p+d)) + ρ ≤ val w := (gap_lt M g').le.trans hw
    change R2 (m (s p) + ρ) (m (s (p+d)) + ρ)
    have b0 : m (s p) + ρ ≤ m (s (p+d)) + ρ := by
      gcongr
      exact M.monotone (sm.monotone pq)
    exact R2_respects_R1 u b0 (R1_between (R2_R1 u') b l)

/-- So both points move by the same mark, and the distance to the mark is kept, for each arrow of a word. -/
theorem one_mark_moves (R : Reads F coreBound val) (T : Frame H F) (le : Least F) (cl : Clean F)
    (keep : ∀ c x y, R2 (val x) (val y) → R2 (val (F.act c x)) (val (F.act c y)))
    {x y : F.Name} {i : ℕ} {ρ : Ordinal.{0}} (hρ : ρ < gap (fun n => val (F.mark n)) i) (ex : val x = val (F.mark i) + ρ)
    (r : R2 (val x) (val y)) : ∃ σ, val y = val (F.mark i) + σ ∧
      ∀ c, val (F.act c x) = val (F.mark (point H c i)) + ρ ∧ val (F.act c y) = val (F.mark (point H c i)) + σ := by
  have up := one_mark R T le cl keep hρ ex r
  obtain ⟨rail, ha, -⟩ := (classify R).mp ⟨T, le, cl⟩
  have M : StrictMono fun n => val (F.mark n) := rail.mono
  have e := add_split ((le_self_add.trans ex.ge).trans (R2_le r) : val (F.mark i) ≤ val y)
  have hσ : val y - val (F.mark i) < gap (fun n => val (F.mark n)) i := by
    rw [← e, ← gap_next M i] at up
    exact (add_lt_add_iff_left _).mp up
  refine ⟨_, e.symm, fun c => ⟨by rw [ha c x, ex]; exact go_at M hρ, ?_⟩⟩
  rw [ha c y]
  conv_lhs => rw [← e]
  exact go_at M hσ

/-- The hypotheses hold for `towered H n`. -/
example (n : ℕ) (c : Code) (x y : (towered n H).Name) (r : R2 x.iota y.iota) :
    R2 ((towered n H).act c x).iota ((towered n H).act c y).iota := (towered_keeps n H (Or.inl ⟨c, rfl⟩) x y).2.mpr r

end

end LogicUnity.CrossRepo.MainTrack.Chain

#print axioms LogicUnity.CrossRepo.MainTrack.Chain.same_block
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.one_mark
#print axioms LogicUnity.CrossRepo.MainTrack.Chain.one_mark_moves
