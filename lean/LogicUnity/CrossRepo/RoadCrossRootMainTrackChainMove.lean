import LogicUnity.CrossRepo.RoadCrossRootMainTrackChainTypes

/-!
# Moving the marks of a chain

* `slide h`: for a strictly increasing h, mark n goes to mark h(n), a point between two marks moves with the mark
  below it (mark n + ρ to mark h(n) + ρ), all other ordinals stay.
* `slide_rel`: **`slide h` preserves and reflects R₁ and R₂**, and the marks are related to each other by R₁
  (`marks_chain`). `slide_id`, `slide_comp`: it is an action. `slide_least`: it is the least strictly increasing map that
  sends mark n to mark h(n).
* `chained H`: the words act on the names of patterns in this way. All laws hold except "every name becomes a mark"
  (`chained_frame`). A name between two marks moves with each omission that moves its mark, and it never becomes a mark
  (`inner_unreached`, `inner_moves`); so `Split` fails (`chained_not_split`), and `split_iff` does not cover this family.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Alexander313.Carlson Ordinal

namespace Chain

theorem mark_inj {m n : ℕ} {ρ σ : Ordinal.{0}} (hρ : ρ < first) (hσ : σ < first) (e : mark m + ρ = mark n + σ) :
    m = n ∧ ρ = σ := by
  have le {m n : ℕ} {ρ σ : Ordinal.{0}} (hσ : σ < first) (e : mark m + ρ = mark n + σ) : m ≤ n := by
    by_contra t
    have := mark_mono.monotone (show n + 1 ≤ m by omega)
    exact absurd (e ▸ this.trans le_self_add) (not_le.mpr (block_lt hσ))
  have k : m = n := le_antisymm (le hσ e) (le hρ e.symm)
  subst k
  exact ⟨rfl,add_right_injective _ e⟩

open Classical in
/-- mark n + ρ goes to mark h(n) + ρ, all other ordinals stay. -/
noncomputable def slide (h : ℕ → ℕ) (x : Ordinal.{0}) : Ordinal.{0} :=
  if e : ∃ p : ℕ × Ordinal.{0}, p.2 < first ∧ x = mark p.1 + p.2 then mark (h e.choose.1) + e.choose.2 else x

section
variable {h : ℕ → ℕ}

theorem slide_at (n : ℕ) {ρ : Ordinal.{0}} (l : ρ < first) : slide h (mark n + ρ) = mark (h n) + ρ := by
  have e : ∃ p : ℕ × Ordinal.{0}, p.2 < first ∧ mark n + ρ = mark p.1 + p.2 := ⟨(n,ρ),l,rfl⟩
  have k := mark_inj l e.choose_spec.1 e.choose_spec.2
  rw [slide,dif_pos e,← k.1,← k.2]

theorem slide_mark (n : ℕ) : slide h (mark n) = mark (h n) := by
  have := slide_at (h := h) n first_pos
  rwa [add_zero,add_zero] at this

theorem slide_low {x : Ordinal.{0}} (l : x < first) : slide h x = x :=
  dif_neg fun ⟨p,_,e⟩ => absurd l (not_lt.mpr (e ▸ (first_mark p.1).trans le_self_add))

theorem slide_high {x : Ordinal.{0}} (l : ∀ n, mark n ≤ x) : slide h x = x :=
  dif_neg fun ⟨p,k,e⟩ => absurd (l (p.1+1)) (not_le.mpr (e ▸ block_lt k))

theorem slide_id (x : Ordinal.{0}) : slide id x = x := by
  rcases places x with l|⟨n,ρ,l,rfl⟩|l
  · exact slide_low l
  · exact slide_at n l
  · exact slide_high l

theorem slide_comp (h k : ℕ → ℕ) (x : Ordinal.{0}) : slide h (slide k x) = slide (h ∘ k) x := by
  rcases places x with l|⟨n,ρ,l,rfl⟩|l
  · rw [slide_low l,slide_low l,slide_low l]
  · rw [slide_at n l,slide_at _ l,slide_at n l]; rfl
  · rw [slide_high l,slide_high l,slide_high l]

theorem slide_mono (m : StrictMono h) : StrictMono (slide h) := by
  intro a b l
  rcases places a with ka|⟨i,ρ,ka,rfl⟩|ka <;> rcases places b with kb|⟨j,σ,kb,rfl⟩|kb
  · rwa [slide_low ka,slide_low kb]
  · rw [slide_low ka,slide_at j kb]; exact ka.trans_le ((first_mark _).trans le_self_add)
  · rwa [slide_low ka,slide_high kb]
  · exact absurd (l.trans kb) (not_lt.mpr ((first_mark i).trans le_self_add))
  · rw [slide_at i ka,slide_at j kb]
    have ij : i ≤ j := by
      by_contra t
      exact absurd (((mark_mono.monotone (show j + 1 ≤ i by omega)).trans le_self_add).trans_lt l)
        (not_lt.mpr (block_lt kb).le)
    rcases ij.lt_or_eq with q|rfl
    · exact (block_lt ka).trans_le ((mark_mono.monotone (m q)).trans le_self_add)
    · exact (add_lt_add_iff_left _).mpr ((add_lt_add_iff_left _).mp l)
  · rw [slide_at i ka,slide_high kb]; exact (block_lt ka).trans_le (kb _)
  · exact absurd (l.trans kb) (not_lt.mpr ((first_mark 0).trans (ka 0)))
  · exact absurd (l.trans (block_lt kb)) (not_lt.mpr (ka _))
  · rwa [slide_high ka,slide_high kb]

theorem slide_top (x : Ordinal.{0}) : slide h x ≤ top ↔ x ≤ top := by
  have lt (n : ℕ) : mark n < top := (mark_base n).trans base_top
  rcases places x with l|⟨n,ρ,l,rfl⟩|l
  · rw [slide_low l]
  · rw [slide_at n l]
    exact iff_of_true ((block_lt l).trans (lt _)).le ((block_lt l).trans (lt _)).le
  · rw [slide_high l]

/-- **The move preserves and reflects both relations.** -/
theorem slide_rel (m : StrictMono h) (a b : Ordinal.{0}) :
    (R1 (slide h a) (slide h b) ↔ R1 a b) ∧ (R2 (slide h a) (slide h b) ↔ R2 a b) := by
  have s := slide_mono m
  rcases eq_or_ne a b with rfl|ne
  · exact ⟨iff_of_true (R1_refl _) (R1_refl _),iff_of_true (R2_refl _) (R2_refl _)⟩
  rcases lt_or_gt_of_ne ne with l|l
  swap
  · exact ⟨iff_of_false (fun h => absurd (R1_le h) (not_le.mpr (s l))) (fun h => absurd (R1_le h) (not_le.mpr l)),
      iff_of_false (fun h => absurd (R2_le h) (not_le.mpr (s l))) (fun h => absurd (R2_le h) (not_le.mpr l))⟩
  have sl := s l
  rcases places a with ka|⟨i,ρ,ka,rfl⟩|ka
  · rcases lt_or_ge b first with kb|kb
    · rw [slide_low ka,slide_low kb]; exact ⟨Iff.rfl,Iff.rfl⟩
    · have kb' : first ≤ slide h b := by
        have := s.monotone kb
        rw [← mark_zero,slide_mark] at this
        exact (first_mark _).trans this
      rw [slide_low ka]
      exact ⟨iff_of_false (low_free ka kb') (low_free ka kb),
        iff_of_false (fun r => low_free ka kb' (R2_R1 r)) fun r => low_free ka kb (R2_R1 r)⟩
  · refine ⟨?_,iff_of_false (low_two _ (by rw [slide_at i ka]; exact block_lt ka) sl) (low_two _ (block_lt ka) l)⟩
    rcases zero_or ρ with p|rfl
    · rcases lt_or_ge b (mark (i+1)) with kb|kb
      · have e := add_split (le_self_add.trans l.le : mark i ≤ b)
        have lσ : b - mark i < first := by
          rw [← e,mark_succ] at kb
          exact (add_lt_add_iff_left _).mp kb
        have q : ρ ≤ b - mark i := by
          rw [← e] at l
          exact ((add_lt_add_iff_left _).mp l).le
        rw [← e,slide_at i ka,slide_at i lσ,inner_iff _ p q lσ,inner_iff _ p q lσ]
      · have kb' : mark (h i + 1) ≤ slide h b := by
          have := s.monotone kb
          rw [slide_mark] at this
          exact (mark_mono.monotone (m (Nat.lt_succ_self i))).trans this
        rw [slide_at i ka]
        exact iff_of_false (inner_free _ p ka kb') (inner_free _ p ka kb)
    · rw [add_zero] at l sl ⊢
      rw [slide_mark] at sl ⊢
      rw [mark_one _ sl.le,mark_one _ l.le,slide_top]
  · have kb (n : ℕ) : mark n ≤ b := (ka n).trans l.le
    rw [slide_high ka,slide_high kb]; exact ⟨Iff.rfl,Iff.rfl⟩

theorem slide_lt {x : Ordinal.{0}} (l : x < coreBound) : slide h x < coreBound := by
  rcases places x with k|⟨n,ρ,k,rfl⟩|k
  · rwa [slide_low k]
  · rw [slide_at n k]
    exact (block_lt k).trans (((mark_base _).trans base_top).trans top_core)
  · rwa [slide_high k]

/-- **The least extension.** A strictly increasing map that sends mark n to mark h(n) for all n is nowhere below `slide h`. -/
theorem slide_least {g : Ordinal.{0} → Ordinal.{0}} (m : StrictMono g) (e : ∀ n, g (mark n) = mark (h n))
    (x : Ordinal.{0}) : slide h x ≤ g x := by
  rcases places x with k|⟨n,ρ,k,rfl⟩|k
  · rw [slide_low k]; exact m.le_apply
  · rw [slide_at n k]
    clear k
    induction ρ using WellFoundedLT.induction with
    | ind ρ ih =>
      refine le_of_forall_lt fun c hc => ?_
      rcases lt_or_ge c (mark (h n)) with l|l
      · exact (l.trans_le (e n).symm.le).trans_le (m.monotone le_self_add)
      · rw [← add_split l] at hc ⊢
        have q := (add_lt_add_iff_left _).mp hc
        exact (ih _ q).trans_lt (m ((add_lt_add_iff_left _).mpr q))
  · rw [slide_high k]; exact m.le_apply

end

/-! ### The family -/

variable (H : Leveled)

/-- The words act on the marks as on the critical points, and carry the names between the marks along. -/
noncomputable def chained : Family.{0} where
  Name := PointedPattern
  same p q := p.iota = q.iota
  below p q := p.iota < q.iota
  act c p := (named (slide_lt (h := point H c) p.lt_coreBound)).choose
  skip i p := (named (slide_lt (h := slot H i) p.lt_coreBound)).choose
  mark n := (named (((mark_base n).trans base_top).trans top_core)).choose
  supp p := {i | slide (slot H i) p.iota ≠ slide (slot H (i+1)) p.iota}
  fresh p q r := (¬ q.iota < p.iota ∧ r.iota = p.iota) ∨ (q.iota < p.iota ∧ r.iota = q.iota)

theorem chained_act (c : Code) (p : PointedPattern) : ((chained H).act c p).iota = slide (point H c) p.iota :=
  (named (slide_lt (h := point H c) p.lt_coreBound)).choose_spec

theorem chained_skip (i : ℕ) (p : PointedPattern) : ((chained H).skip i p).iota = slide (slot H i) p.iota :=
  (named (slide_lt (h := slot H i) p.lt_coreBound)).choose_spec

theorem chained_mark (n : ℕ) : ((chained H).mark n).iota = mark n :=
  (named (((mark_base n).trans base_top).trans top_core)).choose_spec

theorem chained_over : OverCore (chained H) PointedPattern.iota :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun p => p.lt_coreBound,fun _ l => named l⟩

/-- All laws hold except "every name becomes a mark". -/
theorem chained_frame : Frame H (chained H) where
  equiv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  act_same c x y e := by
    change ((chained H).act c x).iota = ((chained H).act c y).iota
    rw [chained_act,chained_act,show x.iota = y.iota from e]
  skip_same i x y e := by
    change ((chained H).skip i x).iota = ((chained H).skip i y).iota
    rw [chained_skip,chained_skip,show x.iota = y.iota from e]
  below_same {x y x' y'} e k l := by
    change x'.iota < y'.iota
    rw [← show x.iota = x'.iota from e,← show y.iota = y'.iota from k]
    exact l
  apart {x y} e l := (ne_of_lt (show x.iota < y.iota from l)) e
  linear x y := lt_trichotomy (PointedPattern.iota x) (PointedPattern.iota y)
  below_trans {x y z} l k := lt_trans (show x.iota < y.iota from l) k
  mark_below m n := by
    change ((chained H).mark m).iota < ((chained H).mark n).iota ↔ _
    rw [chained_mark,chained_mark,mark_mono.lt_iff_lt]
  mark_act c n := by
    change ((chained H).act c _).iota = _
    rw [chained_act,chained_mark,chained_mark,slide_mark]
  mark_skip i n := by
    change ((chained H).skip i _).iota = _
    rw [chained_skip,chained_mark,chained_mark,slide_mark]
  act_below c x y := by
    change ((chained H).act c x).iota < ((chained H).act c y).iota ↔ _
    rw [chained_act,chained_act]
    exact (slide_mono (point_mono c)).lt_iff_lt
  skip_below i x y := by
    change ((chained H).skip i x).iota < ((chained H).skip i y).iota ↔ _
    rw [chained_skip,chained_skip]
    exact (slide_mono (slot_mono H i)).lt_iff_lt
  faces {i j} l x := by
    change ((chained H).skip (j+1) ((chained H).skip i x)).iota = ((chained H).skip i ((chained H).skip j x)).iota
    rw [chained_skip,chained_skip,chained_skip,chained_skip,slide_comp,slide_comp]
    congr 1
    exact funext fun n => (points_laws H).faces l n
  reuse i c x := by
    change ((chained H).skip i ((chained H).act c x)).iota = ((chained H).act _ ((chained H).skip i x)).iota
    rw [chained_skip,chained_act,chained_act,chained_skip,slide_comp,slide_comp]
    congr 1
    exact funext fun n => (points_laws H).reuse i c n
  supp_iff x i := by
    change _ ↔ ¬ ((chained H).skip i x).iota = ((chained H).skip (i+1) x).iota
    rw [chained_skip,chained_skip]
    rfl
  fresh_iff _ _ _ := Iff.rfl

/-- **The arrows are embeddings of the core with both relations.** -/
theorem chained_keeps :
    (∀ c x y, (R1 ((chained H).act c x).iota ((chained H).act c y).iota ↔ R1 x.iota y.iota) ∧
      (R2 ((chained H).act c x).iota ((chained H).act c y).iota ↔ R2 x.iota y.iota)) ∧
    ∀ i x y, (R1 ((chained H).skip i x).iota ((chained H).skip i y).iota ↔ R1 x.iota y.iota) ∧
      (R2 ((chained H).skip i x).iota ((chained H).skip i y).iota ↔ R2 x.iota y.iota) := by
  constructor
  · intro c x y
    rw [chained_act,chained_act]
    exact slide_rel (point_mono c) _ _
  · intro i x y
    rw [chained_skip,chained_skip]
    exact slide_rel (slot_mono H i) _ _

/-- The marks are related to one another. -/
theorem chained_marks {m n : ℕ} (l : m ≤ n) : R1 ((chained H).mark m).iota ((chained H).mark n).iota := by
  rw [chained_mark,chained_mark]; exact marks_chain l

variable {H}

theorem chained_skips (w : List ℕ) {x : PointedPattern} {n : ℕ} {ρ : Ordinal.{0}} (l : ρ < first)
    (e : x.iota = mark n + ρ) : ∃ m, ((chained H).skips w x).iota = mark m + ρ := by
  induction w with
  | nil => exact ⟨n,e⟩
  | cons i w ih =>
    obtain ⟨m,k⟩ := ih
    refine ⟨slot H i m,?_⟩
    change ((chained H).skip i ((chained H).skips w x)).iota = _
    rw [chained_skip,k,slide_at m l]

/-- A name between two marks never becomes a mark. -/
theorem inner_unreached {x : PointedPattern} {n : ℕ} {ρ : Ordinal.{0}} (p : 0 < ρ) (l : ρ < first)
    (e : x.iota = mark n + ρ) : ¬ (chained H).Reached x := by
  rintro ⟨w,k,q⟩
  obtain ⟨m,r⟩ := chained_skips (H := H) w l e
  have q' : ((chained H).skips w x).iota = ((chained H).mark k).iota := q
  rw [r,chained_mark,← add_zero (mark k)] at q'
  exact p.ne' (mark_inj l first_pos q').2

/-- An arrow fixes a name of the block of mark n iff it fixes n. -/
theorem inner_moves (i : ℕ) {x : PointedPattern} {n : ℕ} {ρ : Ordinal.{0}} (l : ρ < first)
    (e : x.iota = mark n + ρ) : (chained H).same ((chained H).skip i x) x ↔ slot H i n = n := by
  change ((chained H).skip i x).iota = x.iota ↔ _
  rw [chained_skip,e,slide_at n l]
  exact ⟨fun h => (mark_inj l l h).1,fun h => by rw [h]⟩

theorem one_first : (1 : Ordinal.{0}) < first := by
  simpa using first_starts.full.limit first_pos

/-- Some name is moved by an arrow and never becomes a mark. -/
theorem chained_not_split : ¬ (chained H).Split := by
  intro s
  obtain ⟨x,e⟩ := named (((block_lt (n := 0) one_first).trans (mark_base 1)).trans (base_top.trans top_core))
  rcases s x with r|r
  · exact inner_unreached zero_lt_one one_first e r
  · exact (slot_zero (H := H) 0).ne' ((inner_moves 0 one_first e).mp (r.2 0))

/-- **The words act on names of patterns so that related names move**: all laws except "every name becomes a mark"
hold, the arrows preserve R₁, all marks are related by R₁, and some name neither becomes a mark nor is fixed by all arrows.
That the arrows preserve and reflect both relations is `chained_keeps`; that the names between the marks move is `inner_moves`. -/
theorem chained_action (H : Leveled) : Frame H (chained H) ∧ Keeps (chained H) PointedPattern.iota ∧
    (∀ m n, m ≤ n → R1 ((chained H).mark m).iota ((chained H).mark n).iota) ∧ ¬ (chained H).Split :=
  ⟨chained_frame H,⟨fun c x y => ((chained_keeps H).1 c x y).1.mpr,fun i x y => ((chained_keeps H).2 i x y).1.mpr⟩,
    fun _ _ => chained_marks H,chained_not_split⟩

end Chain

end LogicUnity.CrossRepo.MainTrack
