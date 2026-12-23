import LogicUnity.CrossRepo.RoadCrossRootMainTrackTwo

/-!
# Actions on patterns that move pairs in the relation R₂

* `tip n`: the least ordinal that ends a chain of n+2 points in the relation R₂; `block n`: the least ordinal ≤₁ `tip n`.
* `block_wall`, `block_tip`: `block n` is a wall and `block n + tip n = tip n`. So the marks block n · (k+1) are a chain
  in the relation R₁ below `tip n` and all blocks between them are alike, for both relations.
* `block_chain`: a block contains a chain of n+1 points in the relation R₂. `block_cofinal`: each ordinal below C is below
  some `block n`.
* `shove_rel`: moving the marks and their blocks along preserves and reflects R₁ and R₂.
* `towered H n`: the words act in this way on the names of patterns. `towered_action`: the weaker laws, `Least` and
  `Clean` hold (each name is an ordinal below C), both relations are preserved and reflected, and for n ≥ 1 **some pair in the relation R₂ is moved**.
  `every_moves`: for each bound a below C some n moves a copy of all positive ordinals up to a.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Alexander313.Carlson Ordinal

namespace Chain

variable (n : ℕ)

theorem Long.up {r : Ordinal.{0} → Ordinal.{0} → Prop} {a b : Ordinal.{0}} {k : ℕ} (h : Long r a k) (l : a ≤ b) :
    Long r b k := h.elim fun Y y => ⟨Y,y.1,fun z m => (y.2.1 z m).trans_le l,y.2.2⟩

/-- A copy of a chain is a chain. -/
theorem long_copy {a b : Ordinal.{0}} (r : R1 a b) {Y : Finset Ordinal.{0}} (hY : ∀ y ∈ Y, y < b)
    (k : ∀ x ∈ Y, ∀ y ∈ Y, x ≤ y → R2 x y) : Long R2 a Y.card := by
  classical
  obtain ⟨f,k₁,-,k₃,-,k₅⟩ := R1_copy' r Y hY
  refine ⟨Y.image f,card_image_of_mono Y f k₃,?_,?_⟩
  · intro y m
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp m
    exact k₁ x hx
  · intro x hx y hy l
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hy
    refine k₅ z hz w hw (k z hz w hw ?_)
    by_contra t
    exact absurd (k₃ w hw z hz (not_le.mp t)) (not_lt.mpr l)

/-- t ends a chain of n+2 points in the relation R₂, and no smaller ordinal does. -/
theorem tip_exists : ∃ t < coreBound, ¬ Long R2 t (n+2) ∧ ∃ Y : Finset Ordinal.{0}, Y.card = n+2 ∧ t ∈ Y ∧
    (∀ y ∈ Y, y ≤ t) ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≤ y → R2 x y := by
  let S : Set Ordinal.{0} := {x | Long R2 x (n+2)}
  have ne : S.Nonempty := ⟨_,core_long_two (n+2)⟩
  obtain ⟨Y,c,b,k⟩ : Long R2 (sInf S) (n+2) := csInf_mem ne
  have hn : Y.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨Y.max' hn,(b _ (Y.max'_mem hn)).trans_le (csInf_le' (core_long_two (n+2))),fun h => ?_,
    Y,c,Y.max'_mem hn,fun y m => Y.le_max' y m,k⟩
  exact absurd (csInf_le' (s := S) h) (not_le.mpr (b _ (Y.max'_mem hn)))

noncomputable def tip : Ordinal.{0} := (tip_exists n).choose

theorem tip_core : tip n < coreBound := (tip_exists n).choose_spec.1
theorem tip_least : ¬ Long R2 (tip n) (n+2) := (tip_exists n).choose_spec.2.1
theorem tip_chain : ∃ Y : Finset Ordinal.{0}, Y.card = n+2 ∧ tip n ∈ Y ∧
    (∀ y ∈ Y, y ≤ tip n) ∧ ∀ x ∈ Y, ∀ y ∈ Y, x ≤ y → R2 x y := (tip_exists n).choose_spec.2.2

/-- The least ordinal ≤₁ the tip. -/
noncomputable def block : Ordinal.{0} := sInf {x | R1 x (tip n)}

theorem block_one : R1 (block n) (tip n) := csInf_mem (s := {x | R1 x (tip n)}) ⟨_,R1_refl _⟩

theorem block_least {x : Ordinal.{0}} (h : R1 x (tip n)) : block n ≤ x := csInf_le' (s := {x | R1 x (tip n)}) h

theorem block_lt_tip : block n < tip n := by
  classical
  obtain ⟨Y,c,m,b,k⟩ := tip_chain n
  obtain ⟨y,hy⟩ : (Y.erase (tip n)).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem m]; omega)
  obtain ⟨ne,hy⟩ := Finset.mem_erase.mp hy
  exact (block_least n (R2_R1 (k y hy _ m (b y hy)))).trans_lt (lt_of_le_of_ne (b y hy) ne)

/-- No point below the block is ≤₁ a point from it on. -/
theorem under_free {z w : Ordinal.{0}} (hz : z < block n) (hw : block n ≤ w) : ¬ R1 z w := fun r =>
  absurd (block_least n (R1_trans (R1_between r hz.le hw) (block_one n))) (not_le.mpr hz)

/-- A block contains a chain of n+1 points in the relation R₂. -/
theorem block_chain : Long R2 (block n) (n+1) := by
  classical
  obtain ⟨Y,c,m,b,k⟩ := tip_chain n
  have := long_copy (block_one n) (Y := Y.erase (tip n)) (fun y h =>
    lt_of_le_of_ne (b y (Finset.mem_erase.mp h).2) (Finset.mem_erase.mp h).1) fun x hx y hy =>
      k x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2
  rwa [Finset.card_erase_of_mem m,c] at this

theorem block_pos : 0 < block n := by
  obtain ⟨Y,c,b,-⟩ := block_chain n
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (by rw [c]; exact Nat.succ_pos n)
  exact (bot_le : (0 : Ordinal.{0}) ≤ y).trans_lt (b y hy)

theorem block_wall : Wall (block n) := by
  intro z hz w l r
  rcases hz.lt_or_eq with h|rfl
  · exact under_free n h l.le (R2_R1 r)
  · obtain ⟨c,-,h,q⟩ := linked l r 0 (block_pos n)
    exact under_free n h le_rfl q

/-- **The tip absorbs the block.** -/
theorem block_tip : block n + tip n = tip n := by
  classical
  refine le_antisymm ?_ le_add_self
  obtain ⟨Y,c,m,b,k⟩ := tip_chain n
  have lt := block_lt_tip n
  have above : ∀ y ∈ Y, block n < y := by
    intro y hy
    by_contra t
    exact block_wall n y (not_lt.mp t) _ lt (k y hy _ m (b y hy))
  have sub : tip n ≤ tip n - block n := by
    by_contra t
    rw [not_le] at t
    refine tip_least n ?_
    have mono : ∀ x ∈ Y, ∀ y ∈ Y, x < y → x - block n < y - block n := fun x hx y _ l => sub_lt_sub' (above x hx).le l
    refine ⟨Y.image (· - block n),(card_image_of_mono Y _ mono).trans c,?_,?_⟩
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
      refine lt_of_le_of_lt ?_ t
      rcases (b y hy).lt_or_eq with l|l
      · exact (mono y hy _ m l).le
      · rw [l]
    · intro z hz w hw l
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hw
      have xy : x ≤ y := by
        by_contra t
        exact absurd (mono y hy x hx (not_le.mp t)) (not_lt.mpr l)
      have := (move_iff (block_wall n) (sub_pos' (above x hx)) l).2
      rw [add_split (above x hx).le,add_split (above y hy).le] at this
      exact this.mp (k x hx y hy xy)
  calc block n + tip n ≤ block n + (tip n - block n) := (add_le_add_iff_left _).mpr sub
    _ = tip n := add_split lt.le

/-! ### The marks -/

noncomputable def post (k : ℕ) : Ordinal.{0} := block n * ((k : Ordinal.{0}) + 1)

theorem post_zero : post n 0 = block n := by simp [post]

theorem post_succ (k : ℕ) : post n (k+1) = post n k + block n := by
  rw [post,post,Nat.cast_succ,mul_add_one]

theorem post_mono : StrictMono (post n) := strictMono_nat_of_lt_succ fun k => by
  rw [post_succ]; exact lt_add_of_pos_right _ (block_pos n)

theorem post_gap (k : ℕ) : gap (post n) k = block n :=
  add_right_injective _ ((gap_next (post_mono n) k).trans (post_succ n k))

theorem post_absorb (k : ℕ) : post n k + tip n = tip n := by
  induction k with
  | zero => rw [post_zero,block_tip]
  | succ k ih => rw [post_succ,add_assoc,block_tip,ih]

theorem post_lt (k : ℕ) : post n k < tip n :=
  (post_mono n (Nat.lt_succ_self k)).trans_le (le_self_add.trans (post_absorb n (k+1)).le)

theorem Wall.add {μ ν : Ordinal.{0}} (h : Wall μ) (k : Wall ν) : Wall (μ+ν) := by
  intro z hz w l r
  have lw : μ < w := le_self_add.trans_lt l
  rcases le_or_gt z μ with t|t
  · exact h z t w lw r
  · have e := add_split t.le
    have f := add_split lw.le
    refine k (z-μ) ?_ (w-μ) ?_ ?_
    · rw [← e] at hz; exact (add_le_add_iff_left μ).mp hz
    · rw [← f] at l; exact (add_lt_add_iff_left μ).mp l
    · refine (move_iff h (sub_pos' t) ?_).2.mp (by rwa [e,f])
      have := R2_le r
      rw [← e,← f] at this
      exact (add_le_add_iff_left μ).mp this

theorem post_wall (k : ℕ) : Wall (post n k) := by
  induction k with
  | zero => rw [post_zero]; exact block_wall n
  | succ k ih => rw [post_succ]; exact ih.add (block_wall n)

theorem post_tip (k : ℕ) : R1 (post n k) (tip n) := by
  cases k with
  | zero => rw [post_zero]; exact block_one n
  | succ k =>
    have := (move_iff (post_wall n k) (block_pos n) (block_lt_tip n).le).1.mpr (block_one n)
    rwa [← post_succ,post_absorb] at this

/-- A mark is ≤₁ exactly the points from it on up to the tip. -/
theorem post_one (k : ℕ) {b : Ordinal.{0}} (l : post n k ≤ b) : R1 (post n k) b ↔ b ≤ tip n := by
  refine ⟨fun r => ?_,fun h => R1_between (post_tip n k) l h⟩
  by_contra t
  obtain ⟨Y,c,m,u,q⟩ := tip_chain n
  have := long_copy r (Y := Y) (fun y hy => (u y hy).trans_lt (not_le.mp t)) q
  rw [c] at this
  exact tip_least n (this.up (post_lt n k).le)

/-- A point between two marks is not ≤₁ a point from the next mark on. -/
theorem inside_free (k : ℕ) {ρ b : Ordinal.{0}} (p : 0 < ρ) (l : ρ < block n) (h : post n (k+1) ≤ b) :
    ¬ R1 (post n k + ρ) b := by
  rw [post_succ] at h
  have e : post n k + (b - post n k) = b := add_split (le_self_add.trans h)
  have h' : block n ≤ b - post n k := by rw [← e] at h; exact (add_le_add_iff_left _).mp h
  rw [← e,(move_iff (post_wall n k) p (l.le.trans h')).1]
  exact under_free n l h'

/-! ### The move -/

/-- Mark k goes to mark h(k), with the block behind it. -/
noncomputable abbrev shove (h : ℕ → ℕ) : Ordinal.{0} → Ordinal.{0} := go (post n) h

section
variable {n} {h : ℕ → ℕ}

theorem shove_fit : Fit (post n) h := fun k => ((post_gap n k).trans (post_gap n _).symm).le

theorem shove_mono (s : StrictMono h) : StrictMono (shove n h) := go_mono (post_mono n) (shove_fit.room (post_mono n) s) s

theorem shove_at (k : ℕ) {ρ : Ordinal.{0}} (l : ρ < block n) : shove n h (post n k + ρ) = post n (h k) + ρ :=
  go_at (post_mono n) (by rwa [post_gap])

theorem in_block (k : ℕ) {ρ : Ordinal.{0}} (l : ρ < block n) : post n k + ρ < post n (k+1) := by
  rw [post_succ]; exact (add_lt_add_iff_left _).mpr l

theorem spots (x : Ordinal.{0}) : x < block n ∨ (∃ k : ℕ, ∃ ρ < block n, x = post n k + ρ) ∨ ∀ k, post n k ≤ x := by
  have := cells (post_mono n) x
  simpa only [post_gap,post_zero] using this

theorem shove_top (x : Ordinal.{0}) : shove n h x ≤ tip n ↔ x ≤ tip n := by
  rcases spots (n := n) x with l|⟨k,ρ,l,rfl⟩|l
  · rw [shove,go_low (post_mono n) (by rwa [post_zero])]
  · rw [shove_at k l]
    exact iff_of_true ((in_block _ l).trans (post_lt n _)).le ((in_block _ l).trans (post_lt n _)).le
  · rw [shove,go_high (post_mono n) l]

/-- **The move preserves and reflects both relations.** -/
theorem shove_rel (m : StrictMono h) (a b : Ordinal.{0}) :
    (R1 (shove n h a) (shove n h b) ↔ R1 a b) ∧ (R2 (shove n h a) (shove n h b) ↔ R2 a b) := by
  have s := shove_mono (n := n) m
  have M := post_mono n
  rcases eq_or_ne a b with rfl|ne
  · exact ⟨iff_of_true (R1_refl _) (R1_refl _),iff_of_true (R2_refl _) (R2_refl _)⟩
  rcases lt_or_gt_of_ne ne with l|l
  swap
  · exact ⟨iff_of_false (fun h => absurd (R1_le h) (not_le.mpr (s l))) (fun h => absurd (R1_le h) (not_le.mpr l)),
      iff_of_false (fun h => absurd (R2_le h) (not_le.mpr (s l))) (fun h => absurd (R2_le h) (not_le.mpr l))⟩
  have sl := s l
  have mark (k : ℕ) : shove n h (post n k) = post n (h k) := go_mark M k
  rcases spots (n := n) a with ka|⟨i,ρ,ka,rfl⟩|ka
  · have fa : shove n h a = a := go_low M (by rwa [post_zero])
    rcases lt_or_ge b (block n) with kb|kb
    · rw [fa,show shove n h b = b from go_low M (by rwa [post_zero])]; exact ⟨Iff.rfl,Iff.rfl⟩
    · have kb' : block n ≤ shove n h b := by
        have := s.monotone kb
        rw [← post_zero,mark] at this
        rw [← post_zero]
        exact (M.monotone (Nat.zero_le _)).trans this
      rw [fa]
      exact ⟨iff_of_false (under_free n ka kb') (under_free n ka kb),
        iff_of_false (fun r => under_free n ka kb' (R2_R1 r)) fun r => under_free n ka kb (R2_R1 r)⟩
  · rcases zero_or ρ with p|rfl
    · rcases lt_or_ge b (post n (i+1)) with kb|kb
      · have e := add_split (le_self_add.trans l.le : post n i ≤ b)
        have lσ : b - post n i < block n := by
          rw [← e,post_succ] at kb
          exact (add_lt_add_iff_left _).mp kb
        have q : ρ ≤ b - post n i := by
          rw [← e] at l
          exact ((add_lt_add_iff_left _).mp l).le
        have u := move_iff (post_wall n i) p q
        have v := move_iff (post_wall n (h i)) p q
        rw [← e,shove_at i ka,shove_at i lσ]
        exact ⟨v.1.trans u.1.symm,v.2.trans u.2.symm⟩
      · have kb' : post n (h i + 1) ≤ shove n h b := by
          have := s.monotone kb
          rw [mark] at this
          exact (M.monotone (m (Nat.lt_succ_self i))).trans this
        rw [shove_at i ka]
        have u := inside_free n i p ka kb
        have v := inside_free n (h i) p ka kb'
        exact ⟨iff_of_false v u,iff_of_false (fun r => v (R2_R1 r)) fun r => u (R2_R1 r)⟩
    · rw [add_zero] at l sl ⊢
      rw [mark] at sl ⊢
      exact ⟨by rw [post_one n _ sl.le,post_one n _ l.le,shove_top],
        iff_of_false (post_wall n _ _ le_rfl _ sl) (post_wall n _ _ le_rfl _ l)⟩
  · have kb (k : ℕ) : post n k ≤ b := (ka k).trans l.le
    rw [show shove n h a = a from go_high M ka,show shove n h b = b from go_high M kb]; exact ⟨Iff.rfl,Iff.rfl⟩

theorem shove_lt {x : Ordinal.{0}} (l : x < coreBound) : shove n h x < coreBound := by
  rcases spots (n := n) x with k|⟨i,ρ,k,rfl⟩|k
  · rwa [shove,go_low (post_mono n) (by rwa [post_zero])]
  · rw [shove_at i k]; exact ((in_block _ k).trans (post_lt n _)).trans (tip_core n)
  · rwa [shove,go_high (post_mono n) k]

end

/-- Each ordinal below C is in a block for some n. -/
theorem block_cofinal {a : Ordinal.{0}} (h : a < coreBound) : ∃ n, a < block n := by
  obtain ⟨n,no⟩ := core_least h
  refine ⟨n,?_⟩
  by_contra t
  exact no (((block_chain n).less (Nat.le_succ n)).up (not_lt.mp t))

/-! ### The families -/

variable (H : Leveled)

/-- The words move the marks and the blocks behind them. -/
noncomputable def towered : Family.{0} where
  Name := PointedPattern
  same p q := p.iota = q.iota
  below p q := p.iota < q.iota
  act c p := (named (shove_lt (n := n) (h := point H c) p.lt_coreBound)).choose
  skip i p := (named (shove_lt (n := n) (h := slot H i) p.lt_coreBound)).choose
  mark k := (named ((post_lt n k).trans (tip_core n))).choose
  supp p := {i | shove n (slot H i) p.iota ≠ shove n (slot H (i+1)) p.iota}
  fresh p q r := (¬ q.iota < p.iota ∧ r.iota = p.iota) ∨ (q.iota < p.iota ∧ r.iota = q.iota)

theorem towered_act (c : Code) (p : PointedPattern) : ((towered n H).act c p).iota = shove n (point H c) p.iota :=
  (named (shove_lt (n := n) (h := point H c) p.lt_coreBound)).choose_spec

theorem towered_skip (i : ℕ) (p : PointedPattern) : ((towered n H).skip i p).iota = shove n (slot H i) p.iota :=
  (named (shove_lt (n := n) (h := slot H i) p.lt_coreBound)).choose_spec

theorem towered_mark (k : ℕ) : ((towered n H).mark k).iota = post n k :=
  (named ((post_lt n k).trans (tip_core n))).choose_spec

theorem towered_new : Frame H (towered n H) ∧ Least (towered n H) ∧ Clean (towered n H) := by
  have R : Reads (towered n H) coreBound PointedPattern.iota :=
    ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun p => p.lt_coreBound,fun _ l => named l⟩
  have e : (fun k => PointedPattern.iota ((towered n H).mark k)) = post n := funext (towered_mark n H)
  refine (classify R).mpr ⟨?_,fun c x => ?_,fun i x => ?_,fun x i => ?_,fun _ _ _ => Iff.rfl⟩
  · rw [e]
    exact Rail.of_mono (post_mono n) (fun k => (post_lt n k).trans (tip_core n))
      fun i j _ => ((post_gap n i).trans (post_gap n j).symm).le
  · rw [e,towered_act]
  · rw [e,towered_skip]
  · change _ ↔ ¬ ((towered n H).skip i x).iota = ((towered n H).skip (i+1) x).iota
    rw [towered_skip,towered_skip]
    rfl

/-- The arrows preserve and reflect both relations. -/
theorem towered_keeps {f : PointedPattern → PointedPattern} (h : (towered n H).Arrow f) (x y : PointedPattern) :
    (R1 (f x).iota (f y).iota ↔ R1 x.iota y.iota) ∧ (R2 (f x).iota (f y).iota ↔ R2 x.iota y.iota) := by
  rcases h with ⟨c,rfl⟩|⟨i,rfl⟩
  · rw [towered_act,towered_act]; exact shove_rel (point_mono c) _ _
  · rw [towered_skip,towered_skip]; exact shove_rel (slot_mono H i) _ _

/-- A name in the block of mark k moves with the mark. -/
theorem towered_moves {x : PointedPattern} {k : ℕ} {ρ : Ordinal.{0}} (l : ρ < block n) (e : x.iota = post n k + ρ)
    (i : ℕ) : ((towered n H).skip i x).iota = post n (slot H i k) + ρ := by
  rw [towered_skip,e,shove_at k l]

/-- **An action that moves pairs in the relation R₂.** For n ≥ 1 there are names x < y in the relation R₂ that are both
moved, to names in the relation R₂. -/
theorem towered_action (p : 0 < n) :
    Frame H (towered n H) ∧ Least (towered n H) ∧ Clean (towered n H) ∧
    (∀ f, (towered n H).Arrow f → ∀ x y : PointedPattern, (R1 (f x).iota (f y).iota ↔ R1 x.iota y.iota) ∧
      (R2 (f x).iota (f y).iota ↔ R2 x.iota y.iota)) ∧
    ∃ x y : PointedPattern, x.iota < y.iota ∧ R2 x.iota y.iota ∧
      x.iota < ((towered n H).skip 0 x).iota ∧ y.iota < ((towered n H).skip 0 y).iota ∧
      R2 ((towered n H).skip 0 x).iota ((towered n H).skip 0 y).iota := by
  obtain ⟨T,l,c⟩ := towered_new n H
  refine ⟨T,l,c,fun f h => towered_keeps n H h,?_⟩
  obtain ⟨Y,card,b,k⟩ := block_chain n
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp (show 1 < Y.card by omega)
  wlog lt : u < v generalizing u v
  · exact this v hv u hu uv.symm (lt_of_le_of_ne (not_lt.mp lt) uv.symm)
  have r := k u hu v hv lt.le
  have pu : 0 < u := by
    rcases zero_or u with p|rfl
    · exact p
    · exact (zero_free lt (R2_R1 r)).elim
  have core {ρ : Ordinal.{0}} (h : ρ < block n) : post n 0 + ρ < coreBound :=
    ((in_block 0 h).trans (post_lt n 1)).trans (tip_core n)
  obtain ⟨x,hx⟩ := named (core (b u hu))
  obtain ⟨y,hy⟩ := named (core (b v hv))
  have rxy : R2 x.iota y.iota := by rw [hx,hy]; exact (move_iff (post_wall n 0) pu lt.le).2.mpr r
  have up {z : PointedPattern} {ρ : Ordinal.{0}} (h : ρ < block n) (e : z.iota = post n 0 + ρ) :
      z.iota < ((towered n H).skip 0 z).iota := by
    rw [towered_moves n H h e,e]
    exact (in_block 0 h).trans_le ((post_mono n).monotone (slot_zero (H := H) 0) |>.trans le_self_add)
  refine ⟨x,y,?_,rxy,up (b u hu) hx,up (b v hv) hy,((towered_keeps n H (Or.inr ⟨0,rfl⟩) x y).2).mpr rxy⟩
  rw [hx,hy]; exact (add_lt_add_iff_left _).mpr lt

/-- **Every finite set of positive names has a copy that is moved.** For a bound a below C there are n and a map j that preserves and reflects
order, R₁ and R₂ on the positive ordinals up to a, whose values are moved, all by the same omission. -/
theorem every_moves {a : Ordinal.{0}} (h : a < coreBound) : ∃ n, ∃ j : Ordinal.{0} → Ordinal.{0}, StrictMono j ∧
    (∀ x y, 0 < x → x ≤ y → (R1 (j x) (j y) ↔ R1 x y) ∧ (R2 (j x) (j y) ↔ R2 x y)) ∧
    ∀ x ≤ a, ∃ z : PointedPattern, z.iota = j x ∧ z.iota < ((towered n H).skip 0 z).iota := by
  obtain ⟨n,l⟩ := block_cofinal h
  refine ⟨n,fun x => post n 0 + x,fun x y k => (add_lt_add_iff_left _).mpr k,
    fun x y p k => move_iff (post_wall n 0) p k,fun x hx => ?_⟩
  have lx := hx.trans_lt l
  obtain ⟨z,hz⟩ := named (((in_block 0 lx).trans (post_lt n 1)).trans (tip_core n))
  refine ⟨z,hz,?_⟩
  rw [towered_moves n H lx hz,hz]
  exact (in_block 0 lx).trans_le ((post_mono n).monotone (slot_zero (H := H) 0) |>.trans le_self_add)

/-- No chain of marks in the relation R₂: each action whose arrows and marks are read in C has two marks that are not
related by R₂. -/
theorem marks_not_two {F : Family.{0}} {val : F.Name → Ordinal.{0}} (m : StrictMono fun k => val (F.mark k))
    (c : ∀ x, val x < coreBound) : ∃ i j, i ≤ j ∧ ¬ R2 (val (F.mark i)) (val (F.mark j)) := by
  by_contra t
  push Not at t
  exact no_two_omega _ ⟨m,fun k => c _,t⟩

end Chain

end LogicUnity.CrossRepo.MainTrack
