import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwoMove

/-!
# How the two points of an R₂-pair can move

* `lower_moves`: **if a strictly increasing map keeps R₂ and moves the lower point x of a pair x ≤₂ y, then y < f(x)**; so the upper point
  moves too, beyond its old place. No other law is used, and the names may be any set of ordinals below C. Otherwise x, f(x), f(f(x)), …
  would be an infinite chain in the relation R₂ below C.
* `go_room`: with the law `Least` alone, without `Clean`, all arrows are given by `go`.
* `one_mark`, `one_mark_moves`: **with least arrows that keep R₂, a point behind mark i and a point ≤₂-above it lie behind the same mark, and
  each word moves both by the same mark.** So no such action moves the two points of an R₂-pair by different marks.
* `towered_pairs`: in `towered H n` the two points of an R₂-pair both stay, or lie in the block of the same mark.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Alexander313.Carlson Ordinal

universe u v

/-- Each number is the index of a word. -/
theorem has_index (H : Leveled) (n : ℕ) : ∃ c, index H c = n :=
  ⟨numeral n,(point_mono (H := H) .gen).injective ((index_app H .gen (numeral n)).symm.trans (point_eq H .gen n).symm)⟩

section
variable {N : Type u} {val : N → Ordinal.{0}} {f : N → N}

/-- A strictly increasing map of a set of ordinals lowers no point. -/
theorem val_up (mono : ∀ x y, val x < val y → val (f x) < val (f y)) (x : N) : val x ≤ val (f x) := by
  have all : ∀ a, ∀ x, val x = a → val x ≤ val (f x) := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      rintro x rfl
      by_contra t
      rw [not_le] at t
      exact absurd (mono _ _ t) (not_lt.mpr (ih _ t _ rfl))
  exact all _ x rfl

/-- **A map that moves the lower point of an R₂-pair moves it beyond the upper point.** -/
theorem lower_moves (lt : ∀ x, val x < coreBound) (mono : ∀ x y, val x < val y → val (f x) < val (f y))
    (keep : ∀ x y, R2 (val x) (val y) → R2 (val (f x)) (val (f y))) {x y : N} (r : R2 (val x) (val y))
    (mv : val x < val (f x)) : val y < val (f x) := by
  by_contra l
  rw [not_lt] at l
  have step : R2 (val x) (val (f x)) := R2_respects_R1 r mv.le (R1_between (R2_R1 (keep x y r)) l (val_up mono y))
  let c : ℕ → N := fun n => f^[n] x
  have cs (n) : c (n+1) = f (c n) := Function.iterate_succ_apply' f n x
  have up (n) : val (c n) < val (c (n+1)) := by
    induction n with
    | zero => exact mv
    | succ n ih => rw [cs n,cs (n+1)]; exact mono _ _ ih
  have two (n) : R2 (val (c n)) (val (c (n+1))) := by
    induction n with
    | zero => exact step
    | succ n ih => rw [cs n,cs (n+1)]; exact keep _ _ ih
  refine Chain.no_two_omega (fun n => val (c n)) ⟨strictMono_nat_of_lt_succ up,fun n => lt _,fun i j ij => ?_⟩
  induction j,ij using Nat.le_induction with
  | base => exact R2_refl _
  | succ j _ ih => exact R2_trans ih (two j)

/-- So an arrow that moves the lower point of a pair moves the upper point too. -/
theorem upper_follows (lt : ∀ x, val x < coreBound) (mono : ∀ x y, val x < val y → val (f x) < val (f y))
    (keep : ∀ x y, R2 (val x) (val y) → R2 (val (f x)) (val (f y))) {x y : N} (r : R2 (val x) (val y))
    (mv : val x < val (f x)) : val y < val (f y) :=
  (lower_moves lt mono keep r mv).trans_le (R2_le (keep x y r))

end

/-! ### Least arrows -/

section
variable {H : Leveled} {F : Family.{u}} {val : F.Name → Ordinal.{v}} {L : Ordinal.{v}}

/-- **Least arrows are given by `go`**, without the law `Clean`; there is room for the blocks in the image. -/
theorem go_room (R : Reads F L val) (T : Frame H F) {f : F.Name → F.Name} (a : F.Arrow f) {h : ℕ → ℕ} (s : StrictMono h)
    (e : Drives F f h) (l : F.LeastOn F.Marked f) :
    (∀ x, val (f x) = go (fun n => val (F.mark n)) h (val x)) ∧ Room (fun n => val (F.mark n)) h := by
  set m : ℕ → Ordinal.{v} := fun n => val (F.mark n) with hm
  have M : StrictMono m := fun a b l => (R.below _ _).mp ((T.mark_below a b).mpr l)
  choose nm hnm using R.onto
  let g : Ordinal.{v} → Ordinal.{v} := fun a => if q : a < L then val (f (nm a q)) else 0
  have gv (x : F.Name) : g (val x) = val (f x) := by
    have q := R.lt x
    change (if q : val x < L then val (f (nm (val x) q)) else 0) = _
    rw [dif_pos q]
    exact (R.same _ _).mp (T.arrow_same a ((R.same _ _).mpr (hnm _ q)))
  have gm : ∀ a < L, ∀ b < L, a < b → g a < g b := by
    intro x hx y hy q
    rw [← hnm x hx,← hnm y hy,gv,gv]
    refine (R.below _ _).mp (T.rises a _ _ ((R.below _ _).mpr ?_))
    rwa [hnm,hnm]
  have ge (n : ℕ) : g (m n) = m (h n) := (gv _).trans ((R.same _ _).mp (e n))
  have low (x : F.Name) : go m h (val x) ≤ val (f x) := by
    rw [← gv]; exact go_least M (fun n => R.lt _) gm ge (R.lt x)
  have room : Room m h := by
    intro n
    by_contra t
    rw [not_le] at t
    have k := (M (s (Nat.lt_succ_self n))).le
    have q : m (h n) + (m (h (n+1)) - m (h n)) = m (h (n+1)) := Ordinal.add_sub_cancel_of_le k
    rw [← q] at t
    have t' := (add_lt_add_iff_left _).mp t
    have b := gap_lt M t'
    obtain ⟨x,hx⟩ := R.onto _ (b.trans (R.lt (F.mark (n+1))))
    have c := low x
    rw [hx,go_at M t',q,← ge (n+1),← gv,hx] at c
    exact absurd (gm _ (b.trans (R.lt _)) _ (R.lt (F.mark (n+1))) b) (not_lt.mpr c)
  refine ⟨fun x => le_antisymm ?_ (low x),room⟩
  let k : F.Name → F.Name := fun x => nm (go m h (val x)) ((low x).trans_lt (R.lt _))
  have kv (x) : val (k x) = go m h (val x) := hnm _ _
  have := l k (fun x y q => (R.below _ _).mpr (by rw [kv,kv]; exact go_mono M room s ((R.below _ _).mp q))) (by
    rintro x ⟨n,q⟩
    refine (R.same _ _).mpr ?_
    rw [kv,(R.same _ _).mp q,(R.same _ _).mp (T.arrow_same a q)]
    exact (go_mark M n).trans ((R.same _ _).mp (e n)).symm) x
  rw [R.below,kv] at this
  exact not_lt.mp this

end

section
variable {H : Leveled} {F : Family.{u}} {val : F.Name → Ordinal.{0}}

/-- **The two points of an R₂-pair lie behind the same mark.** Let the names of F be the ordinals below C, with the weaker laws and `Least`, and let
the arrows of words keep R₂. If x lies behind mark i, before the next one, and x ≤₂ y, then y lies before the next mark, too. -/
theorem one_mark (R : Reads F coreBound val) (T : Frame H F) (le : Least F)
    (keep : ∀ c x y, R2 (val x) (val y) → R2 (val (F.act c x)) (val (F.act c y)))
    {x y : F.Name} {i : ℕ} (hi : val (F.mark i) ≤ val x) (hx : val x < val (F.mark (i+1))) (r : R2 (val x) (val y)) :
    val y < val (F.mark (i+1)) := by
  have M : StrictMono fun n => val (F.mark n) := fun a b l => (R.below _ _).mp ((T.mark_below a b).mpr l)
  have mono (c : Code) (x y : F.Name) (l : val x < val y) : val (F.act c x) < val (F.act c y) :=
    (R.below _ _).mp ((T.act_below c x y).mpr ((R.below _ _).mpr l))
  have mark (c : Code) (n : ℕ) : val (F.act c (F.mark n)) = val (F.mark (point H c n)) := (R.same _ _).mp (T.mark_act c n)
  have go' (c : Code) := (go_room R T (Or.inl ⟨c,rfl⟩) (point_mono c) (T.mark_act c) (le _ (Or.inl ⟨c,rfl⟩))).1
  have e : val (F.mark i) + (val x - val (F.mark i)) = val x := Ordinal.add_sub_cancel_of_le hi
  have hρ : val x - val (F.mark i) < gap (fun n => val (F.mark n)) i := by
    have := hx
    rw [← e,← gap_next M i] at this
    exact (add_lt_add_iff_left _).mp this
  by_contra far
  rw [not_lt] at far
  -- a word that moves mark i, and so x
  obtain ⟨d,hd⟩ := has_index H i
  have di : i < point H d i := lt_of_le_of_ne (point_mono d).le_apply fun e => absurd ((point_fixed d i).mp e.symm) (by omega)
  have mv : val x < val (F.act d x) := by
    refine hx.trans_le ?_
    refine (M.monotone (Nat.succ_le_of_lt di)).trans ?_
    rw [← mark]
    rcases hi.lt_or_eq with l|l
    · exact (mono d _ _ l).le
    · exact ((R.same _ _).mp (T.act_same d ((R.same _ _).mpr l))).le
  -- a word that keeps mark i, and so x, and moves the next marks
  obtain ⟨c,hc⟩ := has_index H (i+1)
  have ci : point H c i = i := (point_fixed c i).mpr (by omega)
  have cu (n : ℕ) (l : i+1 ≤ n) : n < point H c n := lt_of_le_of_ne (point_mono c).le_apply
    fun e => absurd ((point_fixed c n).mp e.symm) (by omega)
  have fx : val (F.act c x) = val x := by
    rw [go' c x]
    conv_lhs => rw [← e]
    exact (go_at M hρ).trans (by rw [ci]; exact e)
  have high (n : ℕ) : ∃ w, R2 (val x) (val w) ∧ val (F.mark n) ≤ val w := by
    induction n with
    | zero => exact ⟨y,r,(M.monotone (Nat.zero_le _)).trans far⟩
    | succ n ih =>
      obtain ⟨w,q,l⟩ := ih
      rcases le_or_gt n i with t|t
      · exact ⟨y,r,(M.monotone (by omega : n+1 ≤ i+1)).trans far⟩
      refine ⟨F.act c w,by rw [← fx]; exact keep c x w q,(M.monotone (Nat.succ_le_of_lt (cu n t))).trans ?_⟩
      rw [← mark]
      rcases l.lt_or_eq with l|l
      · exact (mono c _ _ l).le
      · exact ((R.same _ _).mp (T.act_same c ((R.same _ _).mpr l))).le
  obtain ⟨w,q,l⟩ := high (point H d (i+1))
  refine absurd (lower_moves (f := F.act d) R.lt (mono d) (keep d) q mv) (not_lt.mpr (le_trans ?_ l))
  rw [← mark]
  exact (mono d _ _ hx).le

/-- **Each word moves both points by the same mark**: x = (mark i) + ρ and y = (mark i) + σ go to (mark h(i)) + ρ and (mark h(i)) + σ. -/
theorem one_mark_moves (R : Reads F coreBound val) (T : Frame H F) (le : Least F)
    (keep : ∀ c x y, R2 (val x) (val y) → R2 (val (F.act c x)) (val (F.act c y)))
    {x y : F.Name} {i : ℕ} (hi : val (F.mark i) ≤ val x) (hx : val x < val (F.mark (i+1))) (r : R2 (val x) (val y)) :
    ∃ ρ σ, val x = val (F.mark i) + ρ ∧ val y = val (F.mark i) + σ ∧
      ∀ c, val (F.act c x) = val (F.mark (point H c i)) + ρ ∧ val (F.act c y) = val (F.mark (point H c i)) + σ := by
  have hy := one_mark R T le keep hi hx r
  have M : StrictMono fun n => val (F.mark n) := fun a b l => (R.below _ _).mp ((T.mark_below a b).mpr l)
  have at' {z : F.Name} (h : val (F.mark i) ≤ val z) (l : val z < val (F.mark (i+1))) :
      ∃ ρ, val z = val (F.mark i) + ρ ∧ ∀ c, val (F.act c z) = val (F.mark (point H c i)) + ρ := by
    have e : val (F.mark i) + (val z - val (F.mark i)) = val z := Ordinal.add_sub_cancel_of_le h
    refine ⟨_,e.symm,fun c => ?_⟩
    rw [(go_room R T (Or.inl ⟨c,rfl⟩) (point_mono c) (T.mark_act c) (le _ (Or.inl ⟨c,rfl⟩))).1 z]
    conv_lhs => rw [← e]
    refine go_at M ?_
    rw [← e,← gap_next M i] at l
    exact (add_lt_add_iff_left _).mp l
  obtain ⟨ρ,a,b⟩ := at' hi hx
  obtain ⟨σ,a',b'⟩ := at' (hi.trans (R2_le r)) hy
  exact ⟨ρ,σ,a,a',fun c => ⟨b c,b' c⟩⟩

end

namespace Chain

/-- **The pairs of `towered`**: both points of an R₂-pair stay under all moves, or they lie in the block of the same mark. -/
theorem towered_pairs {n : ℕ} {a b : Ordinal.{0}} (l : a < b) (r : R2 a b) :
    (∀ h : ℕ → ℕ, shove n h a = a ∧ shove n h b = b) ∨
    ∃ k : ℕ, ∃ ρ σ, 0 < ρ ∧ ρ < σ ∧ σ < block n ∧ a = post n k + ρ ∧ b = post n k + σ := by
  have M := post_mono n
  rcases spots (n := n) a with ka|⟨i,ρ,ka,rfl⟩|ka
  · have kb : b < block n := by
      by_contra t
      exact under_free n ka (not_lt.mp t) (R2_R1 r)
    exact Or.inl fun h => ⟨go_low M (by rwa [post_zero]),go_low M (by rwa [post_zero])⟩
  · rcases zero_or ρ with p|rfl
    · have kb : b < post n (i+1) := by
        by_contra t
        exact inside_free n i p ka (not_lt.mp t) (R2_R1 r)
      have e := add_split (le_self_add.trans l.le : post n i ≤ b)
      refine Or.inr ⟨i,ρ,b - post n i,p,?_,?_,rfl,e.symm⟩
      · rw [← e] at l; exact (add_lt_add_iff_left _).mp l
      · rw [← e,post_succ] at kb; exact (add_lt_add_iff_left _).mp kb
    · rw [add_zero] at l r
      exact absurd r (post_wall n i _ le_rfl _ l)
  · exact Or.inl fun h => ⟨go_high M ka,go_high M fun k => (ka k).trans l.le⟩

end Chain

end LogicUnity.CrossRepo.MainTrack
