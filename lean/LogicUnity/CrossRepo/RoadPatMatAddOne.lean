import LogicUnity.CrossRepo.RoadPatMatAddCore
import LogicUnity.CrossRepo.RoadPatMatCovFin
import LogicUnity.CrossRepo.HeightWilkenPatternChain
import LogicUnity.CrossRepo.HeightChainUpperExact
import LogicUnity.CrossRepo.OneRowCore
import LogicUnity.CrossRepo.RoadCompens

/-!
# Order one with addition reaches `1^∞`

`HeightWilkenPattern*` bounds a chain of `≤₂` in pure order from below by Wilken's `ϑ`-levels: each term is played as a
pattern, and smaller terms have plays with a smaller last point. The plays are defined for any family of relations. Here
they are used for the relations `T R 1`, `T R 2` between sums in `R₁⁺`.

* Reflection (`refl_map`) moves only points at or above `c`, below `c`, for `T₁ c d`. For other points it would be false
  (`av_not_monotone`).
* Lifting along `T₂ c d` (`cof_lift`) is a change of the left summand.

Results: `oneInf_le_mu`, and with the older theorems on pure order two
**`lower_one`: `canonicalAnswer 2 ≤ canonicalCoreType 1 true`**, one half of the compensation conjecture for `n = 1`.
The other half for `n = 1` is not proved here (`upper_one_iff`); it is `RoadCompensOne.upper_one`, and both together are
`RoadCompensOne.compensation_one`.
-/

namespace LogicUnity.CrossRepo.RoadPatMatAddOne

open Ordinal Wilken2021 ConeWilkenCompare OriginalProblems.Patterns Proofs.N61
open HeightWilkenPattern
open Proofs.N27 (presents_canon)
open PatMat.Add (T_between T_shift T_last T_lt last last_ne last_split last_principal last_add last_le)

variable {F : Frame} {N i j k n m : ℕ} {t s a : Trace} {R : Rows} {A B : ℕ → Ord} {u v c d e x y : Ord} {D : ℕ → Prop}

/-- The relations between sums. -/
abbrev TT (R : Rows) : Rows := PatMat.Add.T R

/-! ### Moving a play -/

theorem play_move (h : Play (TT R) A i t u y) : ∃ S : Finset Ord, u ∈ S ∧ y ∈ S ∧ (∀ x ∈ S, u ≤ x ∧ x ≤ y) ∧
    ∀ (f : Ord → Ord) (B : ℕ → Ord), (∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) →
      (∀ k, 1 ≤ k → k ≤ 2 → ∀ a ∈ S, ∀ b ∈ S, TT R k a b → TT R k (f a) (f b)) →
      (∀ k < i, ∀ x ∈ S, TT R 2 (A k) x → TT R 2 (B k) (f x)) → Play (TT R) B i t (f u) (f y) := by
  classical
  induction h with
  | @nil A i u y l =>
    refine ⟨{u, y}, by simp, by simp, fun x hx => ?_, fun f B mo _ _ => .nil ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨le_rfl, l⟩
      · rw [Finset.mem_singleton.1 hx]; exact ⟨l, le_rfl⟩
    · rcases l.eq_or_lt with rfl | l
      · exact le_rfl
      · exact (mo _ (by simp) _ (by simp) l).le
  | @cons A i j a r u c e d y ji q p va ed h w ha hr =>
    obtain ⟨U, u1, u2, u3, u4⟩ := ha
    obtain ⟨V, v1, v2, v3, v4⟩ := hr
    have us : ∀ {x}, x ∈ U → x ∈ insert u (U ∪ V) := fun h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h)
    have vs : ∀ {x}, x ∈ V → x ∈ insert u (U ∪ V) := fun h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
    have cd : c ≤ d := va.le.trans ed.le
    refine ⟨insert u (U ∪ V), Finset.mem_insert_self _ _, vs v2, fun x hx => ?_, fun f B mo rel an => ?_⟩
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact ⟨le_rfl, (q.le.trans cd).trans w.le⟩
      rcases Finset.mem_union.1 hx with hx | hx
      · exact ⟨q.le.trans (u3 x hx).1, ((u3 x hx).2.trans ed.le).trans w.le⟩
      · exact ⟨(q.le.trans cd).trans (v3 x hx).1, (v3 x hx).2⟩
    · refine .cons ji (mo _ (Finset.mem_insert_self _ _) _ (us u1) q) (fun k kj => ?_) (u4 f _ ?_ ?_ ?_)
        (mo _ (us u2) _ (vs v1) ed) (rel 1 le_rfl (by omega) _ (us u1) _ (vs v1) h) (v4 f B ?_ ?_ ?_)
      · have := an k (kj.trans_le ji) c (us u1) (p k kj).2
        exact ⟨T_lt this, this⟩
      · exact fun a ha b hb => mo a (us ha) b (us hb)
      · exact fun k h1 h2 a ha b hb => rel k h1 h2 a (us ha) b (us hb)
      · intro k kj x hx tx
        rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl | kj
        · rw [install_same] at tx ⊢
          exact rel 2 (by omega) le_rfl _ (us u1) _ (us hx) tx
        · rw [install_before kj] at tx ⊢
          exact an k (kj.trans_le ji) x (us hx) tx
      · exact fun a ha b hb => mo a (vs ha) b (vs hb)
      · exact fun k h1 h2 a ha b hb => rel k h1 h2 a (vs ha) b (vs hb)
      · exact fun k ki x hx => an k ki x (vs hx)

theorem exists_above (A : ℕ → Ord) : ∀ (i : ℕ) {u c : Ord}, u < c → (∀ k < i, A k < c) →
    ∃ η < c, u ≤ η ∧ ∀ k < i, A k ≤ η
  | 0, u, _, h, _ => ⟨u, h, le_rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | i + 1, u, c, h, H => by
    obtain ⟨η, h1, h2, h3⟩ := exists_above A i h fun k hk => H k (by omega)
    refine ⟨max η (A i), max_lt h1 (H i (by omega)), h2.trans (le_max_left _ _), fun k hk => ?_⟩
    rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | hk
    · exact le_max_right _ _
    · exact (h3 k hk).trans (le_max_left _ _)

/-- **Reflection for finitely many points between `c` and `d`, if `T₁ c d`.** -/
theorem refl_map (hR : presents D true R) (h1 : D 1) (cd : TT R 1 c d) (an : ∀ k < i, TT R 2 (A k) c)
    (S : Finset Ord) (hS : ∀ x ∈ S, c ≤ x ∧ x < d) (uc : u < c) :
    ∃ f : Ord → Ord, (∀ x ∈ S, u < f x ∧ f x < c) ∧ (∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) ∧
      (∀ k, 1 ≤ k → k ≤ 2 → ∀ a ∈ S, ∀ b ∈ S, TT R k a b → TT R k (f a) (f b)) ∧
      ∀ k < i, ∀ x ∈ S, TT R 2 (A k) x → TT R 2 (A k) (f x) := by
  classical
  obtain ⟨η, h2, h3, h4⟩ := exists_above A i uc fun k hk => T_lt (an k hk)
  let E := S.equivFin
  obtain ⟨y', b, M⟩ := PatMat.Add.move_down (N := 2) (A := D) hR h1 (fun k k1 k2 => (show 1 = k by omega) ▸ h1)
    (bot_le.trans_lt uc).ne' cd (fun k : Fin i => last (A k)) (fun q : Fin S.card => ((E.symm q : S) : Ord))
    (fun k => T_last le_rfl (an k k.2)) (fun q => (hS _ (E.symm q).2).1) (fun q => (hS _ (E.symm q).2).2) h2
  let f : Ord → Ord := fun x => if h : x ∈ S then y' (E ⟨x, h⟩) else 0
  have fe : ∀ x (h : x ∈ S), f x = y' (E ⟨x, h⟩) := fun x h => dif_pos h
  have ee : ∀ x (h : x ∈ S), ((E.symm (E ⟨x, h⟩) : S) : Ord) = x := fun x h => by rw [Equiv.symm_apply_apply]
  have b' : ∀ x ∈ S, η < f x ∧ f x < c := fun x h => by rw [fe x h]; exact b _
  refine ⟨f, fun x h => ⟨h3.trans_lt (b' x h).1, (b' x h).2⟩, fun x hx y hy l => ?_, fun k _ k2 x hx y hy l => ?_,
    fun k hk x hx l => ⟨?_, ?_⟩⟩
  · rw [fe x hx, fe y hy]; exact M.mono _ _ (by rw [ee x hx, ee y hy]; exact l)
  · rw [fe x hx, fe y hy]; exact M.rel k k2 _ _ (by rw [ee x hx, ee y hy]; exact l)
  · exact T_between hR h1 (an k hk).1 ((h4 k hk).trans_lt (b' x hx).1) (b' x hx).2.le
  · rw [fe x hx]
    exact M.lt ⟨k, hk⟩ _ (by simp only; rw [ee x hx]; exact T_last le_rfl l)

/-- A play above `c` has a copy below `c`. -/
theorem play_reflect (hR : presents D true R) (h1 : D 1) (p : Play (TT R) A i t v y) (cv : c ≤ v) (yd : y < d)
    (cd : TT R 1 c d) (an : ∀ k < i, TT R 2 (A k) c) (uc : u < c) : ∃ x < c, Play (TT R) A i t u x := by
  obtain ⟨S, s1, s2, s3, H⟩ := play_move p
  obtain ⟨f, f1, f2, f3, f4⟩ := refl_map hR h1 cd an S (fun x hx => ⟨cv.trans (s3 x hx).1, (s3 x hx).2.trans_lt yd⟩) uc
  exact ⟨f y, (f1 y s2).2, (H f A f2 f3 f4).weaken (f1 v s1).1.le⟩

theorem cofinal_of_reach (hR : presents D true R) (h1 : D 1) (p : Links (TT R) A j c) (row : TT R 1 c d)
    (arg : Play (TT R) (install A j c) (j+1) a c e) (l : e < y) (yd : y < d) : Cof (TT R) A j a c := by
  classical
  intro u uc
  obtain ⟨S, s1, s2, s3, H⟩ := play_move arg
  have an : ∀ k < j, TT R 2 (A k) c := fun k hk => (p k hk).2
  have ss : ∀ {x}, x ∈ S → x ∈ insert y S := fun h => Finset.mem_insert_of_mem h
  have ys : y ∈ insert y S := Finset.mem_insert_self _ _
  have cy := arg.le.trans_lt l
  obtain ⟨f, f1, f2, f3, f4⟩ := refl_map hR h1 row an (insert y S) (fun x hx => by
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact ⟨cy.le, yd⟩
    · exact ⟨(s3 x hx).1, ((s3 x hx).2.trans_lt l).trans yd⟩) uc
  refine ⟨f y, (f1 y ys).2, .cons le_rfl (f1 c (ss s1)).1 (fun k hk => ?_) (H f _ ?_ ?_ ?_) (f2 _ (ss s2) _ ys l)
    (f3 1 le_rfl (by omega) _ (ss s1) _ ys (T_between hR h1 row cy yd.le)) (.nil le_rfl)⟩
  · have := f4 k hk c (ss s1) (an k hk); exact ⟨T_lt this, this⟩
  · exact fun a ha b hb => f2 a (ss ha) b (ss hb)
  · exact fun k k1 k2 a ha b hb => f3 k k1 k2 a (ss ha) b (ss hb)
  · intro k kj x hx tx
    rcases (Nat.le_of_lt_succ kj).eq_or_lt with rfl | kj
    · rw [install_same] at tx ⊢; exact f3 2 (by omega) le_rfl _ (ss s1) _ (ss hx) tx
    · rw [install_before kj] at tx ⊢; exact f4 k kj x (ss hx) tx

/-! ### Lifting along `T₂` -/

theorem play_single_lt (h : Play (TT R) A i (single j a) u y) : u < y := by
  cases h with
  | cons _ q _ va e _ w => exact ((q.trans_le va.le).trans e).trans_le w.le

theorem cof_lift (hR : presents D true R) (h1 : D 1) (p : Cof (TT R) A j a c) (cd : TT R 2 c d)
    (an : ∀ k < j, TT R 1 (A k) d) (c0 : c ≠ 0) : Cof (TT R) A j a d := by
  have d0 : d ≠ 0 := (bot_le.trans_lt (T_lt cd)).ne'
  intro u ud
  obtain ⟨δ, hδ⟩ := last_split c0
  obtain ⟨δ', hδ'⟩ := last_split d0
  have sw := T_last le_rfl cd
  have pw := last_principal d0
  obtain ⟨θ, t1, t2, t3⟩ := exists_above A j ud fun k hk => T_lt (an k hk)
  obtain ⟨η, h2, h3⟩ : ∃ η < last d, θ ≤ δ' + η := by
    rcases le_total θ δ' with h | h
    · exact ⟨0, pos_iff_ne_zero.2 (last_ne d0), by simpa using h⟩
    · refine ⟨θ - δ', ?_, (Ordinal.add_sub_cancel_of_le h).ge⟩
      rw [← add_lt_add_iff_left δ', Ordinal.add_sub_cancel_of_le h, hδ']; exact t1
  have δc : δ < c := by conv_rhs => rw [← hδ]
                        exact lt_add_of_pos_right _ (pos_iff_ne_zero.2 (last_ne c0))
  obtain ⟨y1, h4, p1⟩ := p δ δc
  obtain ⟨y, h5, p2⟩ := p (δ + 1) ((Order.add_one_le_of_lt (play_single_lt p1)).trans_lt h4)
  obtain ⟨S, s1, s2, s3, H⟩ := play_move p2
  have dec : ∀ x ∈ S, δ + (x - δ) = x ∧ x - δ ≠ 0 ∧ x - δ < last c := fun x hx => by
    have l : δ < x := (lt_add_one δ).trans_le (s3 x hx).1
    have e := Ordinal.add_sub_cancel_of_le l.le
    refine ⟨e, fun h => ?_, ?_⟩
    · rw [h, add_zero] at e; exact l.ne e
    · rw [← add_lt_add_iff_left δ, e, hδ]; exact (s3 x hx).2.trans_lt h5
  let f : Ord → Ord := fun x => (δ' + η) + (x - δ)
  have mo : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b := fun a ha b hb l => by
    refine (add_lt_add_iff_left _).2 ?_
    rwa [← add_lt_add_iff_left δ, (dec a ha).1, (dec b hb).1]
  have fd : ∀ x ∈ S, f x < d := fun x hx => by
    simp only [f]
    conv_rhs => rw [← hδ']
    rw [add_assoc, add_lt_add_iff_left]
    exact pw h2 ((dec x hx).2.2.trans sw)
  have θf : ∀ x ∈ S, θ < f x := fun x hx => h3.trans_lt (lt_add_of_pos_right _ (pos_iff_ne_zero.2 (dec x hx).2.1))
  refine ⟨f y, fd y s2, (H f A mo (fun k _ _ a ha b hb l => ?_) fun k hk x hx l => ⟨?_, ?_⟩).weaken (t2.trans (θf _ s1).le)⟩
  · rw [← (dec a ha).1, ← (dec b hb).1] at l
    exact (T_shift (dec a ha).2.1).2 ((T_shift (dec a ha).2.1).1 l)
  · exact T_between hR h1 (an k hk) ((t3 k hk).trans_lt (θf x hx)) (fd x hx).le
  · have := T_last le_rfl l
    rw [← (dec x hx).1, last_add (dec x hx).2.1] at this
    simp only [f]; rw [last_add (dec x hx).2.1]; exact this

/-- A source of `T₂` is not 0. -/
theorem T_two_ne (hR : presents D true R) (h1 : D 1) (h : TT R 2 c d) : c ≠ 0 := by
  rintro rfl
  have r := (PatMat.Add.T_one_def.1 h.1).2
  have z : last (0 : Ord) = 0 := by
    have : {s : Ord | s ≠ 0 ∧ ∃ d, d + s = 0} = ∅ := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      exact fun h d e => h (le_antisymm (e ▸ le_add_self) bot_le)
    rw [last, this]; exact Ordinal.sInf_empty
  rw [z, zero_add, Ordinal.sub_zero] at r
  exact (PatMat.Add.principal_of_row hR h1 r (T_lt h)).1 rfl

/-! ### Smaller terms -/

/-- As `HeightWilkenPattern.Shorter`, without the order of the anchors. -/
def Shorter (R : Rows) (F : Frame) (N m : ℕ) : Prop :=
  ∀ {A i t s u y}, width t < m → Good F N t → Good F N s →
    Play (TT R) A i t u y → value F N s < value F N t → Ready (TT R) A i s → ∃ z < y, Play (TT R) A i s u z

theorem cofinal_of_visible (hR : presents D true R) (h1 : D 1) (short : Shorter R F N m)
    (ht : width t < m) (vt : Good F N t) (p : Links (TT R) A i c)
    (arg : Play (TT R) (install A i c) (i+1) t c e) (ed : e < d) (row : TT R 1 c d)
    (vs : Good F N (single i s)) (rdy : Ready (TT R) A i s)
    (g : Visible i a t) (l : headV F N i s ≤ headV F N i a) : Cof (TT R) A i s c := by
  obtain ⟨u, y, cu, ye, tr⟩ := arg.visible g
  have pl : Play (TT R) A i (single i a) u y := tr.congr fun _ ki => install_before ki
  have va := g.good vt
  intro z zc
  rcases l.lt_or_eq with l | l
  · have lt : value F N (single i s) < value F N (single i a) := by rw [value_single, value_single]; exact l
    obtain ⟨w, wy, q⟩ := short (g.smaller.trans_lt ht) va vs pl lt rdy.single
    exact play_reflect hR h1 q cu ((wy.trans_le ye).trans ed) row (fun k hk => (p k hk).2) zc
  · rw [(head_unique vs va l).2]
    exact play_reflect hR h1 pl cu (ye.trans_lt ed) row (fun k hk => (p k hk).2) zc

theorem smaller_letter (hR : presents D true R) (h1 : D 1) (short : Shorter R F N m)
    (ht : width t < m) (vt : Good F N t) (p : Links (TT R) A i c)
    (arg : Play (TT R) (install A i c) (i+1) t c e) (ed : e < d) (row : TT R 1 c d)
    (vs : Good F N (single i s)) (rdy : Ready (TT R) A i s)
    (l : headV F N i s < headV F N i t) : Cof (TT R) A i s c := by
  induction z : width s using Nat.strong_induction_on generalizing s with
  | h b ih =>
    obtain ⟨hi, v, _⟩ := vs.parts
    rcases lt_trichotomy (value F N s) (value F N t) with q | q | q
    · have previous : ∀ a, Visible i a s → Cof (TT R) A i a c := by
        intro a g
        have w := g.smaller
        simp only [single, width] at w
        exact ih (width a) (by omega) (g.good v) (rdy.inner le_rfl g) (visible_lt_of_lt hi v vt q l g) rfl
      obtain ⟨u, ue, h⟩ := short ht vt v arg q (rdy.install previous)
      exact cofinal_of_reach hR h1 p row h ue ed
    · exact (l.ne (congrArg (theta F.Ω N i) q)).elim
    · obtain ⟨a, g, le⟩ := visible_ge_of_gt hi v vt q l
      exact cofinal_of_visible hR h1 short ht vt p arg ed row vs rdy g le

theorem shorter (hR : presents D true R) (h1 : D 1) (F : Frame) (N m : ℕ) : Shorter R F N m := by
  induction m with
  | zero => exact fun {_ _ _ _ _ _} h => (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    intro A i t s u y ht vt vs pl lt rdy
    cases pl with
    | nil h => exact (not_lt_of_ge zero_le lt).elim
    | @cons _ _ k a r _ c e d _ ki uc p arg ed row rest =>
      have cy := (arg.le.trans_lt ed).trans_le rest.le
      have wa : width a < m := by rw [width] at ht; omega
      have wr : width r < m := by rw [width] at ht; omega
      cases s with
      | nil => exact ⟨u, uc.trans cy, .nil le_rfl⟩
      | cons j b z =>
        rcases head_cases vs vt lt with l | ⟨rfl, rfl, l⟩
        · obtain ⟨hk, va, _⟩ := vt.parts
          have need : ∀ j' x, Outer j' x (.cons j b z) → j' ≤ i ∧ Cof (TT R) A j' x c := by
            intro j' x g
            have h := (g.le_head vs).trans_lt l
            have v := g.visible.good vs
            have jk := head_rank_le v.parts.1 hk va h
            refine ⟨jk.trans ki, ?_⟩
            rcases jk.eq_or_lt with q | jk
            · subst j'
              exact smaller_letter hR h1 ih wa va p arg ed row v (rdy.inner ki g.visible) h
            · have old := rdy j' (jk.trans_le ki) x g.visible
              exact cof_lift hR h1 old (p j' jk).2 (fun l hl => (p l (hl.trans jk)).2.1) (T_two_ne hR h1 (p j' jk).2)
          obtain ⟨w, wc, q⟩ := play_of_cofinal need uc
          exact ⟨w, wc.trans cy, q⟩
        · obtain ⟨w, wy, q⟩ := ih wr vt.parts.2.2.2.1 vs.parts.2.2.2.1 rest l rdy.rest
          exact ⟨w, wy, .cons ki uc p arg ed row q⟩

theorem value_le_end (hR : presents D true R) (h1 : D 1) (hN : 0 < N) (vt : Good F N t) (low : value F N t < F.Ω 1)
    (pl : Play (TT R) A 0 t u y) : value F N t ≤ y := by
  induction x : value F N t using WellFoundedLT.induction generalizing t y with
  | ind b ih =>
    apply le_of_forall_lt
    intro a ab
    have l := ab.trans_eq x.symm
    have h := (T_iff_lt_thetaSup F.ladder hN low).mp vt.in_T
    obtain ⟨s, vs, rfl⟩ := below_threshold F hN (l.trans h)
    obtain ⟨z, zy, q⟩ := shorter hR h1 F N (width t + 1) (Nat.lt_succ_self _) vt vs pl l (Ready.zero _ A s)
    exact (ih _ ab vs (l.trans low) q rfl).trans_lt zy

/-! ### Chains -/

theorem succ_lt (cd : TT R 2 c d) (c0 : c ≠ 0) (ed : e < d) : e + 1 < d := by
  have d0 : d ≠ 0 := (bot_le.trans_lt ed).ne'
  obtain ⟨δ, hδ⟩ := last_split d0
  have w1 : 1 < last d := (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 (last_ne c0))).trans_lt (T_last le_rfl cd)
  conv_rhs => rw [← hδ]
  rcases le_total e δ with h | h
  · exact (add_le_add_left h 1).trans_lt ((add_lt_add_iff_left δ).2 w1)
  · rw [← Ordinal.add_sub_cancel_of_le h, add_assoc, add_lt_add_iff_left]
    refine last_principal d0 ?_ w1
    rwa [← add_lt_add_iff_left δ, Ordinal.add_sub_cancel_of_le h, hδ]

theorem chain_letters (hR : presents D true R) (h1 : D 1) (h : ∀ j ≤ N, ∀ k < j, TT R 2 (A k) (A j))
    (h0 : ∀ j ≤ N, A j ≠ 0) (vt : Good F N t) : ∀ j a, Outer j a t → Cof (TT R) A j a (A j) := by
  have li : ∀ j ≤ N, Links (TT R) A j (A j) := fun j hj k hk => ⟨T_lt (h j hj k hk), h j hj k hk⟩
  induction t with
  | nil => intro j a m; cases m
  | cons j a r iha ihr =>
    obtain ⟨hj, ha, b, hr, _⟩ := vt.parts
    intro k s mem
    cases mem with
    | rest q => exact ihr hr _ _ q
    | here =>
      have dj := h (j+1) hj j (Nat.lt_succ_self j)
      have prep : ∀ k s, Outer k s a → k ≤ j+1 ∧ Cof (TT R) A k s (A (j+1)) := by
        intro k s mem
        have rank : k ≤ j+1 := by
          have u := (mem.le F N).trans_lt b
          exact le_of_not_gt fun l => u.not_ge (Omega_succ_le_theta_high F.ladder l (mem.visible.valid ha).1 _)
        refine ⟨rank, ?_⟩
        rcases rank.eq_or_lt with rfl | l
        · exact iha ha _ s mem
        · exact cof_lift hR h1 (iha ha k s mem) (h _ hj k l) (fun q hq => (h _ hj q (hq.trans l)).1) (h0 k (by omega))
      obtain ⟨e, lt, pl⟩ := play_of_cofinal prep (T_lt dj)
      refine cofinal_of_reach hR h1 (li j hj.le) dj.1 (e := e) ?_ (lt_add_one e) (succ_lt dj (h0 j hj.le) lt)
      rw [install_original]; exact pl

/-- **A chain of `N+1` points for `T₂` in `R₁⁺` lies above Wilken's level `N`.** -/
theorem chain_lower (hR : presents D true R) (h1 : D 1) (F : Frame) (hN : 0 < N)
    (h : ∀ j ≤ N, ∀ k < j, TT R 2 (A k) (A j)) (h0 : ∀ j ≤ N, A j ≠ 0) : thetaSup F.Ω N 0 ≤ A 0 := by
  refine le_of_forall_lt fun x hx => ?_
  obtain ⟨t, vt, rfl⟩ := below_threshold F hN hx
  have lo := hx.trans (thetaSup_lt F.ladder hN)
  have p : ∀ j a, Outer j a t → j ≤ 0 ∧ Cof (TT R) A j a (A 0) := by
    intro j a m
    have l : j ≤ 0 := le_of_not_gt fun g => ((m.le F N).trans_lt lo).not_ge
      (Omega_succ_le_theta_high F.ladder g (m.visible.valid vt).1 _)
    obtain rfl : j = 0 := by omega
    exact ⟨le_rfl, chain_letters hR h1 h h0 vt _ a m⟩
  obtain ⟨y, hy, pl⟩ := play_of_cofinal p (pos_iff_ne_zero.2 (h0 0 (by omega)))
  exact (value_le_end hR h1 hN vt lo pl).trans_lt hy

/-! ### The result -/

/-- **No ordinal below `1^∞` is `≤₁` all greater ordinals in `R₁⁺`.** -/
theorem oneInf_le_mu : oneInf stdΩ ≤ epsilonIntersectionMin := by
  have hR := presents_canon (· ≤ 1) true
  refine Ordinal.iSup_le fun n => ?_
  obtain ⟨f, hf⟩ := PatMat.Add.exists_rz (N := 2) hR le_rfl (fun k _ h => by omega) (PatMat.ent (PatMat.chain 2 (n+1))) (n+2)
  obtain ⟨g, hg, hc⟩ := PatMat.Add.core_rz (n := 1) le_rfl le_rfl hf
  have low := chain_lower (A := g) (N := n+1) hR (le_refl 1) ⟨stdΩ, stdLadder, stdΩ_zero⟩ (by omega)
    (fun j hj k hk => hg.2.2 2 (by omega) le_rfl k j (by omega) ((PatMat.anc_chain_iff le_rfl hj).2 hk))
    (fun j hj => hg.1 j (by omega))
  have m := (hc 0 (by omega)).2
  rw [one_row_core hR] at m
  exact low.trans (le_of_lt m)

/-- The core of order one with addition has at least the type of the core of pure order two. -/
theorem O_le_core : DotBuchholzReference.O ≤ canonicalCoreType 1 true := by
  rw [one_row_core_type, ← ConeWilkenUpper.W_eq_O]; exact oneInf_le_mu

/-- **One half of the compensation conjecture for `n = 1`: pure patterns of order two are not longer than patterns of
order one with addition.** -/
theorem lower_one : canonicalAnswer 2 ≤ canonicalCoreType 1 true :=
  (show canonicalAnswer 2 = DotBuchholzReference.O from HeightChainUpper.answer_cut).trans_le O_le_core

theorem lower_half_one : RoadCompens.Lower 1 := lower_one

/-- What is left for `n = 1` is the other half: `1^∞` is `≤₁` all greater ordinals in `R₁⁺`. -/
theorem upper_one_iff : RoadCompens.Upper 1 ↔ epsilonIntersectionMin = DotBuchholzReference.O :=
  ⟨fun h => RoadCompens.one_iff.1 ⟨h, lower_half_one⟩, fun h => (RoadCompens.one_iff.2 h).1⟩

#print axioms oneInf_le_mu
#print axioms lower_one
#print axioms upper_one_iff

end LogicUnity.CrossRepo.RoadPatMatAddOne
