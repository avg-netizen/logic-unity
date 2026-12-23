import LogicUnity.CrossRepo.RoadCrossRootMainTrackPairBlock

/-!
# An action that moves only the upper points of R₂-pairs

* `foot`: the least ordinal x with an a below C such that the ordinals ≥₂ x are cofinal in a. `rung n`: the first ordinals ≥₂ `foot`, in order.
* `no_cross`: no point above `foot` is ≤₁ a point beyond the next rung, and no rung is ≤₁ a larger point. `gap_grow`: the gaps between the
  rungs do not decrease.
* `rise_rel`: moving the rungs, with the points behind them, preserves and reflects R₁ and R₂.
* `rising H`: the words act in this way on the names of patterns. `rising_action`: **all weaker laws, `Least` and `Clean` hold, both relations are
  preserved and reflected, and one name x, which no arrow moves, is ≤₂ every mark.** So the lower point of an R₂-pair can stay while the upper one
  moves.
* `offset n H τ`: `towered n H` with the marks moved to a place τ inside the blocks. `one_mark_least`: **without `Least` the theorem `one_mark` fails**, also
  if `Clean` holds and the arrows preserve and reflect both relations.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Alexander313.Carlson Ordinal

namespace Chain

/-! ### The rungs -/

/-- The ordinals ≥₂ x are cofinal in some a below C, with x < a. -/
def Feet (x a : Ordinal.{0}) : Prop := a < coreBound ∧ x < a ∧ ∀ ξ < a, ∃ w, ξ < w ∧ w < a ∧ R2 x w

theorem feet_exist : ∃ x a, Feet x a := by
  classical
  obtain ⟨Y,c,b,k⟩ := core_long_two 3
  let e := Y.orderEmbOfFin c
  have m (i) : e i ∈ Y := Finset.orderEmbOfFin_mem _ _ _
  have xa : e 0 < e 1 := e.strictMono (by decide)
  have ab : e 1 < e 2 := e.strictMono (by decide)
  refine ⟨e 0,e 1,b _ (m 1),xa,fun ξ hξ => ?_⟩
  obtain ⟨f,q,q'⟩ := R1_copy (R2_R1 (k _ (m 1) _ (m 2) ab.le)) {e 0,e 1} (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact xa.trans ab
    · rw [Finset.mem_singleton.mp hz]; exact ab) ξ hξ
  have m0 : e 0 ∈ ({e 0,e 1} : Finset Ordinal.{0}) := Finset.mem_insert_self _ _
  have m1 : e 1 ∈ ({e 0,e 1} : Finset Ordinal.{0}) := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  refine ⟨f (e 1),q' _ m1 le_rfl,q.1 _ m1,?_⟩
  have := q.2.2.2.2 _ m0 _ m1 (k _ (m 0) _ (m 1) xa.le)
  rwa [q.2.1 _ m0 xa] at this

/-- The least ordinal with infinitely many ordinals ≥₂ it below some a < C, in the sense of `Feet`. -/
noncomputable def foot : Ordinal.{0} := sInf {x | ∃ a, Feet x a}

theorem foot_feet : ∃ a, Feet foot a := csInf_mem (s := {x | ∃ a, Feet x a}) feet_exist

theorem foot_least {x a : Ordinal.{0}} (h : Feet x a) : foot ≤ x := csInf_le' (s := {x | ∃ a, Feet x a}) ⟨a,h⟩

noncomputable def roof : Ordinal.{0} := foot_feet.choose

theorem roof_feet : Feet foot roof := foot_feet.choose_spec
theorem roof_core : roof < coreBound := roof_feet.1

/-- The next ordinal ≥₂ `foot`. -/
noncomputable def nx (u : Ordinal.{0}) : Ordinal.{0} := sInf {w | u < w ∧ R2 foot w}

section
variable {u : Ordinal.{0}} (hu : u < roof)
include hu

theorem nx_mem : u < nx u ∧ R2 foot (nx u) := by
  obtain ⟨w,a,-,c⟩ := roof_feet.2.2 u hu
  exact csInf_mem (s := {w | u < w ∧ R2 foot w}) ⟨w,a,c⟩

omit hu in
theorem nx_le {w : Ordinal.{0}} (l : u < w) (r : R2 foot w) : nx u ≤ w := csInf_le' (s := {w | u < w ∧ R2 foot w}) ⟨l,r⟩

theorem nx_roof : nx u < roof := by
  obtain ⟨w,a,b,c⟩ := roof_feet.2.2 u hu
  exact (nx_le a c).trans_lt b

/-- The next one is not ≤₁ any larger point. -/
theorem nx_free (fu : foot ≤ u) {w : Ordinal.{0}} (l : nx u < w) : ¬ R1 (nx u) w := by
  classical
  intro r
  obtain ⟨un,rn⟩ := nx_mem hu
  obtain ⟨f,k₁,k₂,k₃,-,k₅⟩ := R1_copy' r {foot,u,nx u} (by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    exacts [(fu.trans_lt un).trans l,un.trans l,l])
  have m0 : foot ∈ ({foot,u,nx u} : Finset Ordinal.{0}) := by simp
  have m1 : u ∈ ({foot,u,nx u} : Finset Ordinal.{0}) := by simp
  have m2 : nx u ∈ ({foot,u,nx u} : Finset Ordinal.{0}) := by simp
  have a := k₃ _ m1 _ m2 un
  rw [k₂ _ m1 un] at a
  have b := k₅ _ m0 _ m2 rn
  rw [k₂ _ m0 (fu.trans_lt un)] at b
  exact absurd (nx_le a b) (not_le.mpr (k₁ _ m2))

/-- A point before the next one is not ≤₁ a point from the next one on. -/
theorem before_next (fu : foot ≤ u) {z w : Ordinal.{0}} (uz : u < z) (zn : z < nx u) (l : nx u ≤ w) : ¬ R1 z w := fun r =>
  absurd (nx_le uz (R2_respects_R1 (nx_mem hu).2 (fu.trans uz.le) (R1_between r zn.le l))) (not_le.mpr zn)

end

/-- The ordinals ≥₂ `foot`, in order. -/
noncomputable def rung : ℕ → Ordinal.{0}
  | 0 => nx foot
  | n+1 => nx (rung n)

theorem rung_roof : ∀ n, rung n < roof
  | 0 => nx_roof roof_feet.2.1
  | n+1 => nx_roof (rung_roof n)

theorem rung_mono : StrictMono rung := strictMono_nat_of_lt_succ fun n => (nx_mem (rung_roof n)).1

theorem foot_rung (n : ℕ) : foot < rung n := (nx_mem roof_feet.2.1).1.trans_le (rung_mono.monotone (Nat.zero_le n))

theorem rung_two : ∀ n, R2 foot (rung n)
  | 0 => (nx_mem roof_feet.2.1).2
  | n+1 => (nx_mem (rung_roof n)).2

theorem rung_next {n : ℕ} {w : Ordinal.{0}} (l : rung n < w) (r : R2 foot w) : rung (n+1) ≤ w := nx_le l r

/-- **No relation goes from a point above `foot` across a rung or up from a rung.** -/
theorem no_cross {z w : Ordinal.{0}} (hz : foot < z) (l : z < w) {k : ℕ} (zk : z ≤ rung k) (kw : rung k ≤ w) : ¬ R1 z w := by
  induction k with
  | zero =>
    rcases zk.lt_or_eq with t|rfl
    · exact before_next roof_feet.2.1 le_rfl hz t kw
    · exact nx_free roof_feet.2.1 le_rfl l
  | succ k ih =>
    rcases le_or_gt z (rung k) with t|t
    · exact ih t ((rung_mono (Nat.lt_succ_self k)).le.trans kw)
    · rcases zk.lt_or_eq with t'|rfl
      · exact before_next (rung_roof k) (foot_rung k).le t t' kw
      · exact nx_free (rung_roof k) (foot_rung k).le l

/-- `foot` is ≤₁ all points up to `roof`. -/
theorem foot_one {w : Ordinal.{0}} (l : foot ≤ w) (h : w < roof) : R1 foot w := by
  obtain ⟨v,a,-,c⟩ := roof_feet.2.2 w h
  exact R1_between (R2_R1 c) l a.le

/-- No point below `foot` is ≤₂ a point from `foot` on. -/
theorem low_no_two {z w : Ordinal.{0}} (hz : z < foot) (l : foot ≤ w) (h : w < roof) : ¬ R2 z w := by
  intro r
  have q := R2_respects_R1 r hz.le (foot_one l h)
  refine absurd (foot_least (x := z) (a := roof) ⟨roof_core,hz.trans roof_feet.2.1,fun ξ hξ => ?_⟩) (not_le.mpr hz)
  obtain ⟨v,a,b,c⟩ := roof_feet.2.2 ξ hξ
  exact ⟨v,a,b,R2_trans q c⟩

/-- A point up to `foot` is ≤₁ all points of [foot, roof) or none. -/
theorem low_one {z w w' : Ordinal.{0}} (hz : z ≤ foot) (l : foot ≤ w) (l' : foot ≤ w') (h' : w' < roof) (r : R1 z w) : R1 z w' :=
  R1_trans (R1_between r hz l) (foot_one l' h')

theorem rung_wall (n : ℕ) : WallTo (rung n) (rung (n+1)) := by
  intro z hz w l h r
  rcases lt_trichotomy z foot with t|rfl|t
  · exact low_no_two t ((foot_rung n).trans l).le (h.trans (rung_roof _)) r
  · exact absurd (rung_next l r) (not_le.mpr h)
  · exact no_cross t (hz.trans_lt l) hz l.le (R2_R1 r)

theorem in_rung {n : ℕ} {ρ : Ordinal.{0}} (h : ρ < gap rung n) : rung n + ρ < rung (n+1) := gap_lt rung_mono h

/-- Inside a block both relations are those of the distances to the rung. -/
theorem rung_move {n : ℕ} {ρ τ : Ordinal.{0}} (p : 0 < ρ) (l : ρ ≤ τ) (h : τ ≤ gap rung n) :
    (R1 (rung n + ρ) (rung n + τ) ↔ R1 ρ τ) ∧ (R2 (rung n + ρ) (rung n + τ) ↔ R2 ρ τ) :=
  move_below (rung_wall n) p l (((add_le_add_iff_left _).mpr h).trans (gap_next rung_mono n).le)

/-! ### The gaps do not decrease -/

open Classical in
/-- z up to μ stays, μ + τ goes to ν + τ. -/
noncomputable def carryTo (μ ν z : Ordinal.{0}) : Ordinal.{0} := if z ≤ μ then z else ν + (z - μ)

theorem carryTo_low {μ ν z : Ordinal.{0}} (l : z ≤ μ) : carryTo μ ν z = z := if_pos l
theorem carryTo_high {μ ν z : Ordinal.{0}} (l : μ < z) : carryTo μ ν z = ν + (z - μ) := if_neg (not_le.mpr l)

theorem gap_grow : Monotone (gap rung) := by
  classical
  intro i j ij
  by_contra t
  rw [not_le] at t
  set μ := rung i with hμ
  set ν := rung j with hν
  set δ := gap rung j with hδ
  have μν : μ ≤ ν := rung_mono.monotone ij
  have eν : ν + δ = rung (j+1) := gap_next rung_mono j
  have bμ : μ + δ < rung (i+1) := in_rung t
  have pδ : 0 < δ := gap_pos rung_mono j
  have fμ : foot < μ := foot_rung i
  have fν : foot < ν := foot_rung j
  have rν : ν + δ < roof := eν ▸ rung_roof _
  have rμ : μ + δ < roof := bμ.trans (rung_roof _)
  have r : R2 foot (ν+δ) := eν ▸ rung_two (j+1)
  have pf : 0 < foot := by
    rcases zero_or foot with p|e
    · exact p
    · exact (zero_free (e ▸ fμ) (e ▸ R2_R1 (rung_two i))).elim
  -- moving up from block i to block j
  have up_le {z} (h : z < μ + δ) : carryTo μ ν z < ν + δ := by
    rcases le_or_gt z μ with l|l
    · rw [carryTo_low l]; exact (l.trans μν).trans_lt (lt_add_of_pos_right _ pδ)
    · rw [carryTo_high l]; exact (add_lt_add_iff_left _).mpr (sub_lt' l.le h)
  have up_ge (z) : z ≤ carryTo μ ν z := by
    rcases le_or_gt z μ with l|l
    · rw [carryTo_low l]
    · rw [carryTo_high l]
      calc z = μ + (z-μ) := (add_split l.le).symm
        _ ≤ ν + (z-μ) := by gcongr
  have up_mono {z w} (l : z < w) : carryTo μ ν z < carryTo μ ν w := by
    rcases le_or_gt w μ with lw|lw
    · rwa [carryTo_low lw,carryTo_low (l.le.trans lw)]
    · rcases le_or_gt z μ with lz|lz
      · rw [carryTo_low lz,carryTo_high lw]
        exact (lz.trans μν).trans_lt (lt_add_of_pos_right _ (sub_pos' lw))
      · rw [carryTo_high lz,carryTo_high lw]; exact (add_lt_add_iff_left _).mpr (sub_lt_sub' lz.le l)
  have inside {ρ τ : Ordinal.{0}} (p : 0 < ρ) (l : ρ ≤ τ) (h : τ ≤ δ) :
      (R1 (μ+ρ) (μ+τ) ↔ R1 (ν+ρ) (ν+τ)) ∧ (R2 (μ+ρ) (μ+τ) ↔ R2 (ν+ρ) (ν+τ)) := by
    have a := rung_move (n := i) p l (h.trans t.le)
    have b := rung_move (n := j) p l h
    exact ⟨a.1.trans b.1.symm,a.2.trans b.2.symm⟩
  have up_one {z w} (h : w ≤ μ + δ) (q : R1 z w) : R1 (carryTo μ ν z) (carryTo μ ν w) := by
    have zw := R1_le q
    rcases le_or_gt w μ with lw|lw
    · rwa [carryTo_low lw,carryTo_low (zw.trans lw)]
    have wr : carryTo μ ν w < roof := by
      rw [carryTo_high lw]
      refine lt_of_le_of_lt ((add_le_add_iff_left _).mpr ?_) rν
      rw [← add_split lw.le] at h; exact (add_le_add_iff_left _).mp h
    rcases le_or_gt z μ with lz|lz
    · rw [carryTo_low lz]
      rcases le_or_gt z foot with f|f
      · exact low_one f (fμ.trans lw).le ((fμ.trans lw).le.trans (up_ge w)) wr q
      · exact (no_cross f (lz.trans_lt lw) lz lw.le q).elim
    · rw [carryTo_high lz,carryTo_high lw]
      have e := add_split lz.le
      have e' := add_split lw.le
      refine (inside (sub_pos' lz) ?_ ?_).1.mp (by rwa [e,e'])
      · rw [← e,← e'] at zw; exact (add_le_add_iff_left _).mp zw
      · rw [← e'] at h; exact (add_le_add_iff_left _).mp h
  have up_two {z w} (h : w < μ + δ) (q : R2 z w) : R2 (carryTo μ ν z) (carryTo μ ν w) := by
    have zw := R2_le q
    rcases le_or_gt w μ with lw|lw
    · rwa [carryTo_low lw,carryTo_low (zw.trans lw)]
    rcases le_or_gt z μ with lz|lz
    · exact (rung_wall i z lz w lw (h.trans bμ) q).elim
    · rw [carryTo_high lz,carryTo_high lw]
      have e := add_split lz.le
      have e' := add_split lw.le
      refine (inside (sub_pos' lz) ?_ ?_).2.mp (by rwa [e,e'])
      · rw [← e,← e'] at zw; exact (add_le_add_iff_left _).mp zw
      · exact (sub_lt' lw.le h).le
  have goal : R2 foot (μ+δ) := by
    refine R2_of_maps (fμ.le.trans le_self_add) pf (fun F hF => ?_) fun X Y S₁ S₂ hX hY hXY s₁ s₂ c => ?_
    · obtain ⟨f,⟨k₁,k₂,k₃,k₄,k₅⟩,k',k''⟩ := R2_copy r (F.image (carryTo μ ν)) (by
        intro z hz
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
        exact up_le (hF y hy)) 0 pf
      have mm {z} (h : z ∈ F) := Finset.mem_image_of_mem (carryTo μ ν) h
      refine ⟨fun z => f (carryTo μ ν z),⟨fun z hz => k₁ _ (mm hz),fun z hz l => ?_,
        fun z hz w hw l => k₃ _ (mm hz) _ (mm hw) (up_mono l),
        fun z hz w hw q => k₄ _ (mm hz) _ (mm hw) (up_one (hF w hw).le q),
        fun z hz w hw q => k₅ _ (mm hz) _ (mm hw) (up_two (hF w hw) q)⟩,fun z hz l q => ?_⟩
      · have e : carryTo μ ν z = z := carryTo_low (l.trans fμ).le
        have := k₂ _ (mm hz)
        rw [e] at this
        change f (carryTo μ ν z) = z
        rw [e]; exact this l
      · refine k'' _ (mm hz) (l.trans (up_ge z)) ?_
        have := up_one le_rfl q
        rwa [carryTo_high (lt_add_of_pos_right _ pδ),Ordinal.add_sub_cancel] at this
    · have D := R2_maps r hX hXY pf c
      intro ξ hξ
      have qξ : ξ - μ < δ := by
        rcases lt_or_ge ξ μ with l|l
        · rwa [Ordinal.sub_eq_zero_iff_le.mpr l.le]
        · exact sub_lt' l hξ
      obtain ⟨g,g₁,g₂,g₃,g₄⟩ := D (ν+(ξ-μ)) ((add_lt_add_iff_left _).mpr qξ)
      have xX {x} (h : x ∈ X) : carryTo ν μ (g x) = x := by
        rw [g₁ x h]; exact carryTo_low ((hX x h).trans fν).le
      have yν {y} (h : y ∈ Y) : ν < g y := le_self_add.trans_lt (g₂ y h).1
      have yY {y} (h : y ∈ Y) : carryTo ν μ (g y) = μ + (g y - ν) := carryTo_high (yν h)
      have yδ {y} (h : y ∈ Y) : g y - ν < δ := sub_lt' (yν h).le (g₂ y h).2
      refine ⟨fun x => carryTo ν μ (g x),fun x => xX,fun y h => ?_,?_,?_⟩
      · change ξ < carryTo ν μ (g y) ∧ carryTo ν μ (g y) < μ + δ
        rw [yY h]
        refine ⟨(Ordinal.le_add_sub ξ μ).trans_lt ((add_lt_add_iff_left _).mpr ?_),(add_lt_add_iff_left _).mpr (yδ h)⟩
        have := sub_lt_sub' (μ := ν) le_self_add (g₂ y h).1
        rwa [Ordinal.add_sub_cancel] at this
      · intro x hx y hy l
        change carryTo ν μ (g x) < carryTo ν μ (g y)
        rcases Finset.mem_union.mp hy with hy'|hy'
        · rcases Finset.mem_union.mp hx with hx'|hx'
          · rwa [xX hx',xX hy']
          · exact absurd (hXY y hy' x hx') (not_lt.mpr l.le)
        · rcases Finset.mem_union.mp hx with hx'|hx'
          · rw [xX hx',yY hy']; exact ((hX x hx').trans fμ).trans_le le_self_add
          · rw [yY hx',yY hy']
            exact (add_lt_add_iff_left _).mpr (sub_lt_sub' (yν hx').le (g₃ x hx y hy l))
      · intro x hx y hy
        have G := g₄ x hx y hy
        change (S₁ x y → R1 (carryTo ν μ (g x)) (carryTo ν μ (g y))) ∧ (S₂ x y → R2 (carryTo ν μ (g x)) (carryTo ν μ (g y)))
        rcases Finset.mem_union.mp hy with hy'|hy'
        · rcases Finset.mem_union.mp hx with hx'|hx'
          · rw [xX hx',xX hy']; exact ⟨s₁ x y,s₂ x y⟩
          · have n := hXY y hy' x hx'
            exact ⟨fun s => absurd (R1_le (s₁ x y s)) (not_le.mpr n),fun s => absurd (R2_le (s₂ x y s)) (not_le.mpr n)⟩
        · have yr : μ + (g y - ν) < roof := ((add_lt_add_iff_left _).mpr (yδ hy')).trans rμ
          rcases Finset.mem_union.mp hx with hx'|hx'
          · rw [xX hx',yY hy']
            rw [g₁ x hx'] at G
            exact ⟨fun s => low_one (hX x hx').le (fν.trans (yν hy')).le (fμ.le.trans le_self_add) yr (G.1 s),
              fun s => (low_no_two (hX x hx') (fν.trans (yν hy')).le ((g₂ y hy').2.trans rν) (G.2 s)).elim⟩
          · rw [yY hx',yY hy']
            have e := add_split (yν hx').le
            have e' := add_split (yν hy').le
            have le (q : g x ≤ g y) : g x - ν ≤ g y - ν := by
              rw [← e,← e'] at q; exact (add_le_add_iff_left _).mp q
            constructor
            · intro s
              have q := G.1 s
              exact (inside (sub_pos' (yν hx')) (le (R1_le q)) (yδ hy').le).1.mpr (by rwa [e,e'])
            · intro s
              have q := G.2 s
              exact (inside (sub_pos' (yν hx')) (le (R2_le q)) (yδ hy').le).2.mpr (by rwa [e,e'])
  exact absurd (rung_next (lt_add_of_pos_right _ pδ) goal) (not_le.mpr bμ)

/-! ### The move -/

/-- Rung k goes to rung h(k), with the points behind it. -/
noncomputable abbrev rise (h : ℕ → ℕ) : Ordinal.{0} → Ordinal.{0} := go rung h

section
variable {h : ℕ → ℕ}

theorem rise_fit (s : StrictMono h) : Fit rung h := fun _ => gap_grow s.le_apply

theorem rise_mono (s : StrictMono h) : StrictMono (rise h) := go_mono rung_mono ((rise_fit s).room rung_mono s) s

theorem rise_foot : rise h foot = foot := go_low rung_mono (foot_rung 0)

/-- **The move preserves and reflects both relations.** -/
theorem rise_rel (m : StrictMono h) (a b : Ordinal.{0}) :
    (R1 (rise h a) (rise h b) ↔ R1 a b) ∧ (R2 (rise h a) (rise h b) ↔ R2 a b) := by
  have s := rise_mono m
  have M := rung_mono
  have none {a b a' b' : Ordinal.{0}} (p : ¬ R1 a' b') (q : ¬ R1 a b) : (R1 a' b' ↔ R1 a b) ∧ (R2 a' b' ↔ R2 a b) :=
    ⟨iff_of_false p q,iff_of_false (fun r => p (R2_R1 r)) fun r => q (R2_R1 r)⟩
  rcases eq_or_ne a b with rfl|ne
  · exact ⟨iff_of_true (R1_refl _) (R1_refl _),iff_of_true (R2_refl _) (R2_refl _)⟩
  rcases lt_or_gt_of_ne ne with l|l
  swap
  · exact none (fun r => absurd (R1_le r) (not_le.mpr (s l))) fun r => absurd (R1_le r) (not_le.mpr l)
  have sl := s l
  rcases cells M a with ka|⟨i,ρ,ka,rfl⟩|ka
  · have fa : rise h a = a := go_low M ka
    rcases cells M b with kb|⟨j,σ,kb,rfl⟩|kb
    · rw [fa,show rise h b = b from go_low M kb]; exact ⟨Iff.rfl,Iff.rfl⟩
    · have kb' : σ < gap rung (h j) := kb.trans_le (rise_fit m j)
      rw [fa] at sl ⊢
      rw [show rise h (rung j + σ) = rung (h j) + σ from go_at M kb] at sl ⊢
      have f (n : ℕ) : foot ≤ rung n + σ := (foot_rung n).le.trans le_self_add
      have q : rung j + σ < roof := (in_rung kb).trans (rung_roof _)
      have q' : rung (h j) + σ < roof := (in_rung kb').trans (rung_roof _)
      rcases lt_trichotomy a foot with t|rfl|t
      · exact ⟨⟨low_one t.le (f _) (f _) q,low_one t.le (f _) (f _) q'⟩,
          iff_of_false (low_no_two t (f _) q') (low_no_two t (f _) q)⟩
      · refine ⟨iff_of_true (foot_one (f _) q') (foot_one (f _) q),?_⟩
        rcases zero_or σ with p|rfl
        · have no {n : ℕ} (k : σ < gap rung n) : ¬ R2 foot (rung n + σ) := fun r =>
            absurd (rung_next (lt_add_of_pos_right _ p) r) (not_le.mpr (in_rung k))
          exact iff_of_false (no kb') (no kb)
        · rw [add_zero,add_zero]; exact iff_of_true (rung_two _) (rung_two _)
      · exact none (no_cross t sl (k := 0) ka.le ((M.monotone (Nat.zero_le _)).trans le_self_add))
          (no_cross t l (k := 0) ka.le ((M.monotone (Nat.zero_le _)).trans le_self_add))
    · rw [fa,show rise h b = b from go_high M kb]; exact ⟨Iff.rfl,Iff.rfl⟩
  · have ka' : ρ < gap rung (h i) := ka.trans_le (rise_fit m i)
    have fa : rise h (rung i + ρ) = rung (h i) + ρ := go_at M ka
    have f (n : ℕ) : foot < rung n + ρ := (foot_rung n).trans_le le_self_add
    rcases cells M b with kb|⟨j,σ,kb,rfl⟩|kb
    · exact absurd (l.trans kb) (not_lt.mpr ((M.monotone (Nat.zero_le i)).trans le_self_add))
    · have fb : rise h (rung j + σ) = rung (h j) + σ := go_at M kb
      have kb' : σ < gap rung (h j) := kb.trans_le (rise_fit m j)
      rw [fa,fb] at sl ⊢
      rcases lt_trichotomy i j with t|rfl|t
      · exact none (no_cross (f _) sl (k := h i + 1) (in_rung ka').le ((M.monotone (Nat.succ_le_of_lt (m t))).trans le_self_add))
          (no_cross (f _) l (k := i + 1) (in_rung ka).le ((M.monotone (Nat.succ_le_of_lt t)).trans le_self_add))
      · rcases zero_or ρ with p|rfl
        · have q : ρ ≤ σ := ((add_lt_add_iff_left _).mp l).le
          have u := rung_move p q kb.le
          have v := rung_move p q kb'.le
          exact ⟨v.1.trans u.1.symm,v.2.trans u.2.symm⟩
        · exact none (no_cross (f _) sl (k := h i) (add_zero _).le le_self_add) (no_cross (f _) l (k := i) (add_zero _).le le_self_add)
      · exact absurd ((in_rung kb).trans_le (M.monotone (Nat.succ_le_of_lt t))) (not_lt.mpr (le_self_add.trans l.le))
    · rw [show rise h b = b from go_high M kb,fa] at sl ⊢
      exact none (no_cross (f _) sl (k := h i + 1) (in_rung ka').le (kb _)) (no_cross (f _) l (k := i + 1) (in_rung ka).le (kb _))
  · rw [show rise h a = a from go_high M ka,show rise h b = b from go_high M fun k => (ka k).trans l.le]; exact ⟨Iff.rfl,Iff.rfl⟩

theorem rise_lt (s : StrictMono h) {x : Ordinal.{0}} (l : x < coreBound) : rise h x < coreBound := by
  rcases cells rung_mono x with k|⟨i,ρ,k,rfl⟩|k
  · rwa [rise,go_low rung_mono k]
  · rw [rise,go_at rung_mono k]; exact ((in_rung (k.trans_le (rise_fit s i))).trans (rung_roof _)).trans roof_core
  · rwa [rise,go_high rung_mono k]

end

/-! ### The family -/

variable (H : Leveled)

/-- The words move the rungs and the points behind them. -/
noncomputable def rising : Family.{0} where
  Name := PointedPattern
  same p q := p.iota = q.iota
  below p q := p.iota < q.iota
  act c p := (named (rise_lt (point_mono (H := H) c) p.lt_coreBound)).choose
  skip i p := (named (rise_lt (slot_mono H i) p.lt_coreBound)).choose
  mark k := (named ((rung_roof k).trans roof_core)).choose
  supp p := {i | rise (slot H i) p.iota ≠ rise (slot H (i+1)) p.iota}
  fresh p q r := (¬ q.iota < p.iota ∧ r.iota = p.iota) ∨ (q.iota < p.iota ∧ r.iota = q.iota)

theorem rising_act (c : Code) (p : PointedPattern) : ((rising H).act c p).iota = rise (point H c) p.iota :=
  (named (rise_lt (point_mono (H := H) c) p.lt_coreBound)).choose_spec

theorem rising_skip (i : ℕ) (p : PointedPattern) : ((rising H).skip i p).iota = rise (slot H i) p.iota :=
  (named (rise_lt (slot_mono H i) p.lt_coreBound)).choose_spec

theorem rising_mark (k : ℕ) : ((rising H).mark k).iota = rung k := (named ((rung_roof k).trans roof_core)).choose_spec

theorem rising_laws : Frame H (rising H) ∧ Least (rising H) ∧ Clean (rising H) := by
  have R : Reads (rising H) coreBound PointedPattern.iota :=
    ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun p => p.lt_coreBound,fun _ l => named l⟩
  have e : (fun k => PointedPattern.iota ((rising H).mark k)) = rung := funext (rising_mark H)
  refine (classify R).mpr ⟨?_,fun c x => ?_,fun i x => ?_,fun x i => ?_,fun _ _ _ => Iff.rfl⟩
  · rw [e]; exact Rail.of_mono rung_mono (fun k => (rung_roof k).trans roof_core) gap_grow
  · rw [e,rising_act]
  · rw [e,rising_skip]
  · change _ ↔ ¬ ((rising H).skip i x).iota = ((rising H).skip (i+1) x).iota
    rw [rising_skip,rising_skip]
    rfl

/-- The arrows preserve and reflect both relations. -/
theorem rising_keeps {f : PointedPattern → PointedPattern} (h : (rising H).Arrow f) (x y : PointedPattern) :
    (R1 (f x).iota (f y).iota ↔ R1 x.iota y.iota) ∧ (R2 (f x).iota (f y).iota ↔ R2 x.iota y.iota) := by
  rcases h with ⟨c,rfl⟩|⟨i,rfl⟩
  · rw [rising_act,rising_act]; exact rise_rel (point_mono c) _ _
  · rw [rising_skip,rising_skip]; exact rise_rel (slot_mono H i) _ _

/-- **An action that moves only the upper points of some R₂-pairs.** The laws `Frame`, `Least`, `Clean` hold, the arrows preserve and reflect R₁ and R₂, and
there is a name x that no arrow moves and that lies below all marks and is ≤₂ each of them; and the omission of 0 moves every mark. -/
theorem rising_action : Frame H (rising H) ∧ Least (rising H) ∧ Clean (rising H) ∧
    (∀ f, (rising H).Arrow f → ∀ x y : PointedPattern, (R1 (f x).iota (f y).iota ↔ R1 x.iota y.iota) ∧
      (R2 (f x).iota (f y).iota ↔ R2 x.iota y.iota)) ∧
    ∃ x : PointedPattern, (∀ f, (rising H).Arrow f → (f x).iota = x.iota) ∧
      ∀ k, x.iota < ((rising H).mark k).iota ∧ R2 x.iota ((rising H).mark k).iota ∧
        ((rising H).mark k).iota < ((rising H).skip 0 ((rising H).mark k)).iota := by
  obtain ⟨T,l,c⟩ := rising_laws H
  obtain ⟨x,hx⟩ := named (roof_feet.2.1.trans roof_core)
  refine ⟨T,l,c,fun f h => rising_keeps H h,x,?_,fun k => ⟨?_,?_,?_⟩⟩
  · rintro f (⟨c,rfl⟩|⟨i,rfl⟩)
    · rw [rising_act,hx,rise_foot]
    · rw [rising_skip,hx,rise_foot]
  · rw [hx,rising_mark]; exact foot_rung k
  · rw [hx,rising_mark]; exact rung_two k
  · rw [rising_skip,rising_mark,rise,go_mark rung_mono]; exact rung_mono (slot_zero k)

/-! ### `Least` is needed -/

section
variable (n : ℕ) (τ : Ordinal.{0}) (hτ : τ < block n)

/-- `towered n H` with the marks at place τ in the blocks. -/
noncomputable def offset : Family.{0} :=
  { towered n H with mark := fun k => (named (((in_block (n := n) k hτ).trans (post_lt n (k+1))).trans (tip_core n))).choose }

theorem offset_mark (k : ℕ) : ((offset H n τ hτ).mark k).iota = post n k + τ :=
  (named (((in_block (n := n) k hτ).trans (post_lt n (k+1))).trans (tip_core n))).choose_spec

theorem offset_frame : Frame H (offset H n τ hτ) := by
  have T := (towered_new n H).1
  exact { equiv := T.equiv, act_same := T.act_same, skip_same := T.skip_same, below_same := T.below_same, apart := T.apart, linear := T.linear
          below_trans := T.below_trans
          mark_below := fun i j => by
            change ((offset H n τ hτ).mark i).iota < ((offset H n τ hτ).mark j).iota ↔ i < j
            rw [offset_mark,offset_mark]
            have M : StrictMono fun k => post n k + τ := strictMono_nat_of_lt_succ fun k => (in_block k hτ).trans_le le_self_add
            exact M.lt_iff_lt
          mark_act := fun c k => by
            change ((towered n H).act c ((offset H n τ hτ).mark k)).iota = ((offset H n τ hτ).mark (point H c k)).iota
            rw [towered_act,offset_mark,offset_mark,shove_at k hτ]
          mark_skip := fun i k => by
            change ((towered n H).skip i ((offset H n τ hτ).mark k)).iota = ((offset H n τ hτ).mark (slot H i k)).iota
            rw [towered_skip,offset_mark,offset_mark,shove_at k hτ]
          act_below := T.act_below, skip_below := T.skip_below, faces := T.faces, reuse := T.reuse, supp_iff := T.supp_iff
          fresh_iff := T.fresh_iff }

theorem offset_clean : Clean (offset H n τ hτ) := by
  have key {h : ℕ → ℕ} {a : Ordinal.{0}} {k : ℕ} (e : shove n h a = post n k + τ) : ∃ j, a = post n j + τ := by
    have M := post_mono n
    rcases spots (n := n) a with l|⟨i,ρ,l,rfl⟩|l
    · rw [shove,go_low M (by rwa [post_zero])] at e
      exact absurd (e ▸ l) (not_lt.mpr ((post_zero n).symm.le.trans ((M.monotone (Nat.zero_le k)).trans le_self_add)))
    · rw [shove_at i l] at e
      exact ⟨i,by rw [(cell_inj M (by rwa [post_gap]) (by rwa [post_gap]) e).2]⟩
    · rw [shove,go_high M l] at e
      exact absurd (l (k+1)) (not_le.mpr (e ▸ in_block k hτ))
  rintro f (⟨c,rfl⟩|⟨i,rfl⟩) x ⟨k,q⟩
  · have q' : ((towered n H).act c x).iota = ((offset H n τ hτ).mark k).iota := q
    rw [towered_act,offset_mark] at q'
    obtain ⟨j,e⟩ := key q'
    exact ⟨j,show x.iota = ((offset H n τ hτ).mark j).iota by rw [offset_mark,e]⟩
  · have q' : ((towered n H).skip i x).iota = ((offset H n τ hτ).mark k).iota := q
    rw [towered_skip,offset_mark] at q'
    obtain ⟨j,e⟩ := key q'
    exact ⟨j,show x.iota = ((offset H n τ hτ).mark j).iota by rw [offset_mark,e]⟩

end

/-- **`one_mark` fails without `Least`.** There is a family whose names are the ordinals below C, with the laws `Frame` and `Clean` and with arrows that preserve and
reflect R₁ and R₂, and there are x ≤₂ y with x behind mark 0, before mark 1, and y = mark 1. -/
theorem one_mark_least : ∃ F : Family.{0}, ∃ val : F.Name → Ordinal.{0}, Reads F coreBound val ∧ Frame H F ∧ Clean F ∧
    (∀ f, F.Arrow f → ∀ x y, (R1 (val (f x)) (val (f y)) ↔ R1 (val x) (val y)) ∧ (R2 (val (f x)) (val (f y)) ↔ R2 (val x) (val y))) ∧
    ∃ x, val (F.mark 0) < val x ∧ val x < val (F.mark 1) ∧ R2 (val x) (val (F.mark 1)) := by
  obtain ⟨Y,card,b,k⟩ := block_chain 1
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp (show 1 < Y.card by omega)
  wlog lt : u < v generalizing u v
  · exact this v hv u hu uv.symm (lt_of_le_of_ne (not_lt.mp lt) uv.symm)
  have r := k u hu v hv lt.le
  have pu : 0 < u := by
    rcases zero_or u with p|rfl
    · exact p
    · exact (zero_free lt (R2_R1 r)).elim
  refine ⟨offset H 1 v (b v hv),PointedPattern.iota,⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun p => p.lt_coreBound,fun _ l => named l⟩,
    offset_frame H 1 v (b v hv),offset_clean H 1 v (b v hv),fun f h => towered_keeps 1 H h,?_⟩
  obtain ⟨x,hx⟩ := named (((in_block (n := 1) 1 (b u hu)).trans (post_lt 1 2)).trans (tip_core 1))
  refine ⟨x,?_,?_,?_⟩
  · rw [offset_mark,hx]; exact (in_block 0 (b v hv)).trans_le le_self_add
  · rw [offset_mark,hx]; exact (add_lt_add_iff_left _).mpr lt
  · rw [offset_mark,hx]; exact (move_iff (post_wall 1 1) pu lt.le).2.mpr r

end Chain

end LogicUnity.CrossRepo.MainTrack
