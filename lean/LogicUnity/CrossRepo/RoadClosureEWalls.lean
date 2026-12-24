import LogicUnity.CrossRepo.RoadClosureETwoPins
import LogicUnity.CrossRepo.JointPinsEps0ShiftPinning

/-!
# From one wall of E to a larger one

Walls are defined in `RoadClosureETwoPins`. The immediate successor of a wall is a wall. At a limit
of walls, a guarded point is a wall unless some row with a higher roof moves an entry strictly
between the limit and that point (`wall_or_moved`). On the ordinals, `p+1+q` is a wall iff `q` is,
for every wall `p` (`wall_add`); this gives all walls below `(ε₀·ω+3)·ω` (`wall_iff`).
Whether walls are cofinal below the first stage is not decided here.
-/

namespace LogicUnity.CrossRepo.RoadClosureEWalls

open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.RoadELeast
open LogicUnity.CrossRepo.RoadClosureETwoPins

set_option linter.unusedSectionVars false

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {p p' q D t l e : Ω} {n m k : ℕ} {x y a d : ℕ → Ω} {F : Finset Ω}

/-! ### One step up -/

/-- The immediate successor of a wall is a wall. -/
theorem wall_succ (W : Wall p) (cov : p ⋖ q) : Wall q := by
  classical
  obtain ⟨V, pV, low, gd⟩ := W.top
  refine ⟨⟨insert q V, Finset.mem_insert_self _ _, fun z hz => ?_, fun g hg => ?_⟩,
    fun n x y r qy i hi yq => ?_⟩
  · rcases Finset.mem_insert.mp hz with rfl | hz
    exacts [le_rfl, (low z hz).trans cov.le]
  · have up := gd g (hg.sub (Finset.subset_insert _ _))
    have := hg.mono p (Finset.mem_insert_of_mem pV) q (Finset.mem_insert_self _ _) cov.lt
    exact cov.ge_of_gt (up.trans_lt this)
  · have py := cov.lt.trans qy
    rcases yq.lt_or_eq with h | h
    · exact W.still n x y r py i hi (cov.le_of_lt h)
    · refine (r.shape.le i hi.le).eq_or_lt.resolve_right fun lt => lt.ne ?_
      exact (W.split r py).2 i hi.le (cov.le_of_lt (lt.trans_eq h))

/-- **The step at a limit of walls.** Let walls be cofinal below `l`, and let `t ≥ l` be guarded by
points up to `t`. Then `t` is a wall, or a row with roof above `t` moves an entry strictly between
`l` and `t`, from a place not below `l`. -/
theorem wall_or_moved (cof : ∀ e < l, ∃ w, e ≤ w ∧ w < l ∧ Wall w) (lt : l ≤ t) (G : Guard t t) :
    Wall t ∨ ∃ n x y i, E n x y ∧ i < n ∧ t < y n ∧ l ≤ x i ∧ x i < y i ∧ y i < t := by
  classical
  refine or_iff_not_imp_right.mpr fun N => ⟨G, fun n x y r ty i hi yt => ?_⟩
  refine (r.shape.le i hi.le).eq_or_lt.resolve_right fun xy => ?_
  have lx : l ≤ x i := le_of_not_gt fun h => by
    obtain ⟨w, xw, wl, W⟩ := cof _ h
    exact xy.ne ((W.split r ((wl.trans_le lt).trans ty)).2 i hi.le xw)
  refine N ⟨n, x, y, i, r, hi, ty, lx, xy, yt.lt_of_ne fun h => ?_⟩
  obtain ⟨V, tV, low, gd⟩ := G
  obtain ⟨f, R⟩ := r.respond V fun z hz => (low z hz).trans_lt ty
  have := gd f (posMap_of_response R)
  rw [← h] at this tV
  rw [R.pin i hi.le tV] at this
  exact xy.not_ge this

/-- If `S < C`, there is a point `l < S` where the step fails: walls are cofinal below `l`, no
wall lies in `[l,S)`, and for every guarded `t` there a row with roof above `t` moves an entry
between `l` and `t`. -/
theorem gap_stuck (hreg : OmegaRegular Ω) (gap : (iterCore hreg 1).1 < coreLimit hreg) :
    ∃ l < (iterCore hreg 1).1, (∀ e < l, ∃ w, e ≤ w ∧ w < l ∧ Wall w) ∧
      ∀ t < (iterCore hreg 1).1, l ≤ t → ¬ Wall t ∧ (Guard t t →
        ∃ n x y i, E n x y ∧ i < n ∧ t < y n ∧ l ≤ x i ∧ x i < y i ∧ y i < t) := by
  have ex : ∃ e, e < (iterCore hreg 1).1 ∧ ∀ w, e ≤ w → w < (iterCore hreg 1).1 → ¬ Wall w := by
    by_contra h
    push Not at h
    exact gap.ne (stageOne_eq_coreLimit_of_cofinal_walls hreg h)
  obtain ⟨l, ⟨lS, none⟩, least⟩ :=
    (wellFounded_lt : WellFounded ((· < ·) : Ω → Ω → Prop)).has_min _ ex
  have cof : ∀ e < l, ∃ w, e ≤ w ∧ w < l ∧ Wall w := by
    intro e el
    by_contra h
    push Not at h
    exact least e ⟨el.trans lS, fun w ew wS => (lt_or_ge w l).elim (h w ew)
      fun lw => none w lw wS⟩ el
  exact ⟨l, lS, cof, fun t tS lt => ⟨none t lt tS,
    fun G => (wall_or_moved cof lt G).resolve_left (none t lt tS)⟩⟩

/-! ### Rows above a wall -/

theorem shape_map {G : Ω → Ω} (mG : ∀ z ∈ F, ∀ w ∈ F, z < w → G z < G w) (s : Shape k a d)
    (inF : ∀ i ≤ k, a i ∈ F ∧ d i ∈ F) : Shape k (G ∘ a) (G ∘ d) := by
  refine ⟨fun i j ij jk => ?_, fun i j ij jk => ?_, fun i hk => ?_⟩
  · exact mG _ (inF i (by omega)).1 _ (inF j jk).1 (s.left i j ij jk)
  · exact mG _ (inF i (by omega)).2 _ (inF j jk).2 (s.right i j ij jk)
  · rcases (s.le i hk).eq_or_lt with h | h
    · exact (congrArg G h).le
    · exact (mG _ (inF i hk).1 _ (inF i hk).2 h).le

/-- A row that moves nothing. -/
theorem refl_row (s : Shape k a a) : E k a a :=
  unfold_E.mpr ⟨s, fun _ low => ⟨id, fun _ _ _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl,
    low, fun _ _ _ h _ => h⟩⟩

/-- Above a wall `D`, the entries up to `D` may be exchanged for the one pin `D`. -/
theorem wall_tail (W : Wall D) (t : E k a d) (Dk : D < d k) :
    ∃ j ≤ k, (∀ i < j, a i ≤ D ∧ a i = d i) ∧ (∀ i, j ≤ i → i ≤ k → D < a i) ∧
      E (k - j + 1) (cons D fun i => a (j + i)) (cons D fun i => d (j + i)) := by
  classical
  obtain ⟨top, sp⟩ := W.split t Dk
  have ex : ∃ i, D < a i := ⟨k, top⟩
  have jk : Nat.find ex ≤ k := Nat.find_min' ex top
  set j := Nat.find ex with hj
  have lo : ∀ i < j, a i ≤ D := fun i hi => not_lt.mp (Nat.find_min ex hi)
  have hi : ∀ i, j ≤ i → i ≤ k → D < a i := fun i ji ik => by
    rcases ji.eq_or_lt with h | h
    · rw [← h]; exact Nat.find_spec ex
    · exact (Nat.find_spec ex).trans (t.shape.left j i h ik)
  have e : j + (k - j) = k := by omega
  refine ⟨j, jk, fun i h => ⟨lo i h, sp i (by omega) (lo i h)⟩, hi, ?_⟩
  refine W.exchange _ rfl t Dk ⟨?_, ?_, ?_⟩ (by simp [cons, e]) (by simp [cons, e])
    (.inl le_rfl) ?_
  · intro r s rs sk
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rcases r with _ | r
    · exact hi _ (by omega) (by omega)
    · exact t.shape.left _ _ (by omega) (by omega)
  · intro r s rs sk
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rcases r with _ | r
    · exact (hi _ (by omega) (by omega)).trans_le (t.shape.le _ (by omega))
    · exact t.shape.right _ _ (by omega) (by omega)
  · rintro (_ | r) rk
    · exact le_rfl
    · exact t.shape.le _ (by omega)
  · rintro (_ | r) rk
    · exact .inl ⟨rfl, le_rfl⟩
    · exact .inr ⟨j + r, by omega,
        (hi _ (by omega) (by omega)).trans_le (t.shape.le _ (by omega)), rfl, rfl⟩

/-- `g` up to `p`, `H` above. -/
noncomputable def glue (p : Ω) (g H : Ω → Ω) (z : Ω) : Ω := if z ≤ p then g z else H z

theorem glue_low {g H : Ω → Ω} {z : Ω} (h : z ≤ p) : glue p g H z = g z := if_pos h
theorem glue_high {g H : Ω → Ω} {z : Ω} (h : p < z) : glue p g H z = H z := if_neg h.not_ge

/-- What a map must do to be glued at a wall. -/
structure Parts (p D p' : Ω) (F : Finset Ω) (g H : Ω → Ω) : Prop where
  mem : D ∈ F
  keep : ∀ m u v, E m u v → (∀ i ≤ m, (u i ∈ F ∧ v i ∈ F) ∧ D ≤ u i ∧ D ≤ v i) →
    E m (H ∘ u) (H ∘ v)
  high : ∀ z ∈ F, ∀ w ∈ F, D ≤ z → z < w → H z < H w
  base : p' < H D
  low : ∀ z ∈ F, ∀ w ∈ F, z < w → w ≤ p → g z < g w
  bound : ∀ z ∈ F, z ≤ p → g z ≤ p'

theorem Parts.above {g H : Ω → Ω} (P : Parts p D p' F g H) {z : Ω} (hz : z ∈ F) (h : D ≤ z) :
    p' < H z :=
  h.eq_or_lt.elim (fun e => e ▸ P.base) fun l => P.base.trans (P.high D P.mem z hz le_rfl l)

theorem Parts.mono {g H : Ω → Ω} (P : Parts p D p' F g H) (cov : p ⋖ D) :
    ∀ z ∈ F, ∀ w ∈ F, z < w → glue p g H z < glue p g H w := by
  intro z hz w hw zw
  rcases le_or_gt w p with h | h
  · rw [glue_low h, glue_low (zw.le.trans h)]; exact P.low z hz w hw zw h
  · rcases le_or_gt z p with k | k
    · rw [glue_low k, glue_high h]
      exact (P.bound z hz k).trans_lt (P.above hw (cov.ge_of_gt h))
    · rw [glue_high k, glue_high h]; exact P.high z hz w hw (cov.ge_of_gt k) zw

/-- A row with roof above the wall `p` is kept by a map glued at `p`. -/
theorem Parts.row {g H : Ω → Ω} (P : Parts p D p' F g H) (cov : p ⋖ D) (W : Wall p)
    (W' : Wall p') (t : E k a d) (inF : ∀ i ≤ k, a i ∈ F ∧ d i ∈ F) (pk : p < d k) :
    E k (glue p g H ∘ a) (glue p g H ∘ d) := by
  classical
  have sh := shape_map (P.mono cov) t.shape inF
  have WD := wall_succ W cov
  rcases (cov.ge_of_gt pk).eq_or_lt with h | h
  · obtain ⟨pa, -⟩ := W.split t pk
    have same : ∀ i ≤ k, a i = d i := by
      intro i hk
      rcases hk.eq_or_lt with rfl | hk
      · exact le_antisymm (t.shape.le i le_rfl) (h ▸ cov.ge_of_gt pa)
      · exact W.still k a d t pk i hk (cov.le_of_lt ((t.shape.right i k hk le_rfl).trans_eq h.symm))
    have s' : Shape k (glue p g H ∘ d) (glue p g H ∘ d) := ⟨sh.right, sh.right, fun _ _ => le_rfl⟩
    exact (refl_row s').congr (fun i hk => congrArg (glue p g H) (same i hk).symm) fun _ _ => rfl
  · obtain ⟨j, jk, lo, hi, r⟩ := wall_tail WD t h
    have hd : ∀ i, j ≤ i → i ≤ k → D < d i := fun i ji ik => (hi i ji ik).trans_le (t.shape.le i ik)
    rcases Nat.eq_zero_or_pos j with j0 | j0
    · subst j0
      refine (P.keep k a d t fun i hk => ⟨inF i hk, (hi i (Nat.zero_le _) hk).le,
        (hd i (Nat.zero_le _) hk).le⟩).congr (fun i hk => ?_) fun i hk => ?_
      · exact (glue_high (cov.lt.trans (hi i (Nat.zero_le _) hk))).symm
      · exact (glue_high (cov.lt.trans (hd i (Nat.zero_le _) hk))).symm
    · have e : j + (k - j) = k := by omega
      have r2 := P.keep _ _ _ r (by
        rintro (_ | i) hk
        · exact ⟨⟨P.mem, P.mem⟩, le_rfl, le_rfl⟩
        · exact ⟨⟨(inF _ (by omega)).1, (inF _ (by omega)).2⟩, (hi _ (by omega) (by omega)).le,
            (hd _ (by omega) (by omega)).le⟩)
      have kF := inF k le_rfl
      have ak := hi k jk le_rfl
      refine W'.exchange _ rfl r2 ?_ sh ?_ ?_ ?_ ?_
      · simp only [Function.comp, cons, e]; exact P.above kF.2 h.le
      · simp only [Function.comp, cons, e]; exact glue_high (cov.lt.trans ak)
      · simp only [Function.comp, cons, e]; exact glue_high pk
      · rcases le_or_gt (a 0) p with h0 | h0
        · left; simp only [Function.comp, glue_low h0]; exact P.bound _ (inF 0 (Nat.zero_le _)).1 h0
        · right
          have : a 0 = D := le_antisymm (lo 0 j0).1 (cov.ge_of_gt h0)
          simp only [Function.comp, cons, this, glue_high cov.lt]
      · intro i hk
        rcases lt_or_ge i j with ij | ij
        · obtain ⟨iD, eq⟩ := lo i ij
          rcases le_or_gt (a i) p with h0 | h0
          · left
            simp only [Function.comp, ← eq, glue_low h0, true_and]
            exact P.bound _ (inF i hk).1 h0
          · right
            have : a i = D := le_antisymm iD (cov.ge_of_gt h0)
            refine ⟨0, Nat.zero_le _, P.base, ?_, ?_⟩
            · simp only [Function.comp, cons, this, glue_high cov.lt]
            · simp only [Function.comp, cons, ← eq, this, glue_high cov.lt]
        · right
          have e' : j + (i - j) = i := by omega
          refine ⟨i - j + 1, by omega, ?_, ?_, ?_⟩
          · simp only [Function.comp, cons, e']; exact P.above (inF i hk).2 (hd i ij hk).le
          · simp only [Function.comp, cons, e']; exact glue_high (cov.lt.trans (hi i ij hk))
          · simp only [Function.comp, cons, e']; exact glue_high (cov.lt.trans (hd i ij hk))

/-! ### Ordinals: addition of walls -/

section Ordinals

open Ordinal
open JointPinsCutClosureAlgebra (ShiftIsoE)
open JointPinsZfcEps0Calibration (eps0)

abbrev O := Ordinal.{0}

theorem add_sub {D z : O} (h : D ≤ z) : D + (z - D) = z := Ordinal.add_sub_cancel_of_le h

theorem sub_lt {D z c : O} (h : D ≤ z) (l : z < D + c) : z - D < c := by
  rw [← add_sub h] at l; exact lt_of_add_lt_add_left l

/-- Moving the points above `p` along with a map `h` of the ordinals. -/
noncomputable def lift (D : O) (h : O → O) (z : O) : O := D + h (z - D)

/-- **At a wall `p`, the rows above `p` are the rows from `0` on, moved by `p+1`.** -/
theorem wall_shift {p : O} (W : Wall p) : ShiftIsoE (p + 1) := by
  classical
  have cov : p ⋖ p + 1 := Order.covBy_add_one p
  suffices main : ∀ (c : O) (m : ℕ) (u v : ℕ → O), v m = c →
      (E m (fun i => p + 1 + u i) (fun i => p + 1 + v i) ↔ E m u v) from
    fun m u v => main _ m u v rfl
  intro c
  induction c using WellFoundedLT.induction with
  | _ c ih =>
  intro m u v vc
  subst vc
  set D := p + 1 with hD
  have addl {a b : O} : D + a < D + b ↔ a < b := add_lt_add_iff_left D
  constructor
  · intro r
    refine unfold_E.mpr ⟨⟨fun i j ij jm => addl.mp (r.shape.left i j ij jm),
      fun i j ij jm => addl.mp (r.shape.right i j ij jm),
      fun i im => (add_le_add_iff_left D).mp (r.shape.le i im)⟩, fun F low => ?_⟩
    obtain ⟨V, pV, lowV, gd⟩ := W.top
    obtain ⟨f, R⟩ := r.respond (F.image (D + ·) ∪ V) fun z hz => by
      rcases Finset.mem_union.mp hz with hz | hz
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        exact addl.mpr (low w hw)
      · exact (lowV z hz).trans_lt (cov.lt.trans_le le_self_add)
    have pp : p ≤ f p := gd f ((posMap_of_response R).sub Finset.subset_union_right)
    have inn {z} (hz : z ∈ F) : D + z ∈ F.image (D + ·) ∪ V :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
    have hf {z} (hz : z ∈ F) : D + (f (D + z) - D) = f (D + z) :=
      add_sub (cov.ge_of_gt (pp.trans_lt
        (R.mono p (Finset.mem_union_right _ pV) _ (inn hz) (cov.lt.trans_le le_self_add))))
    refine ⟨fun z => f (D + z) - D, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz w hw zw
      refine addl.mp ?_
      rw [hf hz, hf hw]
      exact R.mono _ (inn hz) _ (inn hw) (addl.mpr zw)
    · intro z hz l
      refine (add_right_inj D).mp ?_
      rw [hf hz]
      exact R.fix _ (inn hz) (addl.mpr l)
    · intro i im hy
      refine (add_right_inj D).mp ?_
      rw [hf hy]
      exact R.pin i im (inn hy)
    · intro z hz
      refine addl.mp ?_
      rw [hf hz]
      exact R.bound _ (inn hz)
    · intro k a d t inF
      have up := (ih (d k) (low _ (inF k le_rfl).2) k a d rfl).mpr t
      have im := R.keep k _ _ up fun i hk => ⟨inn (inF i hk).1, inn (inF i hk).2⟩
      refine (ih _ ?_ k _ _ rfl).mp (im.congr (fun i hk => (hf (inF i hk).1).symm)
        fun i hk => (hf (inF i hk).2).symm)
      refine addl.mp ?_
      change D + (f (D + d k) - D) < _
      rw [hf (inF k le_rfl).2]
      exact (R.bound _ (inn (inF k le_rfl).2)).trans_le (r.shape.le m le_rfl)
  · intro r
    have sh : Shape m (fun i => D + u i) (fun i => D + v i) :=
      ⟨fun i j ij jm => addl.mpr (r.shape.left i j ij jm),
        fun i j ij jm => addl.mpr (r.shape.right i j ij jm),
        fun i im => (add_le_add_iff_left D).mpr (r.shape.le i im)⟩
    rcases (bot_le : (0 : O) ≤ v m).eq_or_lt with v0 | v0
    · have m0 : m = 0 := by
        by_contra h
        have := r.shape.right 0 m (by omega) le_rfl
        rw [← v0] at this
        exact not_lt_zero this
      subst m0
      have u0 : u 0 = v 0 := le_antisymm (r.shape.le 0 le_rfl) (v0 ▸ (bot_le : (0 : O) ≤ u 0))
      refine (refl_row (a := fun i => D + v i) ⟨sh.right, sh.right, fun _ _ => le_rfl⟩).congr
        (fun i hi => ?_) fun _ _ => rfl
      obtain rfl : i = 0 := by omega
      exact congrArg (D + ·) u0.symm
    refine unfold_E.mpr ⟨sh, fun F low => ?_⟩
    let F' := insert D F
    have low' : ∀ z ∈ F', z < D + v m := fun z hz => by
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact lt_add_of_pos_right _ v0
      · exact low z hz
    have FF : F ⊆ F' := Finset.subset_insert _ _
    obtain ⟨h, R⟩ := r.respond ((F'.filter (D ≤ ·)).image (· - D)) fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hw, Dw⟩ := Finset.mem_filter.mp hw
      exact sub_lt Dw (low' w hw)
    have inn {z} (hz : z ∈ F') (Dz : D ≤ z) : z - D ∈ (F'.filter (D ≤ ·)).image (· - D) :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz, Dz⟩)
    have P : Parts p D p F' _root_.id (lift D h) := by
      refine ⟨Finset.mem_insert_self _ _, fun k a d t inF => ?_, fun z hz w hw Dz zw => ?_,
        cov.lt.trans_le le_self_add, fun z _ w _ zw _ => zw, fun z _ zp => zp⟩
      · have dk := inF k le_rfl
        have t' := (ih (d k - D) (sub_lt dk.2.2 (low' _ dk.1.2)) k (fun i => a i - D)
          (fun i => d i - D) rfl).mp (t.congr (fun i hk => (add_sub (inF i hk).2.1).symm)
            fun i hk => (add_sub (inF i hk).2.2).symm)
        have im := R.keep k _ _ t' fun i hk =>
          ⟨inn (inF i hk).1.1 (inF i hk).2.1, inn (inF i hk).1.2 (inF i hk).2.2⟩
        exact (ih _ ((R.bound _ (inn dk.1.2 dk.2.2)).trans_le (r.shape.le m le_rfl)) k _ _
          rfl).mpr im
      · refine addl.mpr (R.mono _ (inn hz Dz) _ (inn hw (Dz.trans zw.le)) ?_)
        refine addl.mp ?_
        rwa [add_sub Dz, add_sub (Dz.trans zw.le)]
    refine ⟨glue p _root_.id (lift D h), fun z hz w hw => P.mono cov z (FF hz) w (FF hw),
      fun z hz l => ?_, fun i im hy => ?_, fun z hz => ?_, fun k a d t inF => ?_⟩
    · rcases le_or_gt z p with k | k
      · exact glue_low k
      · have Dz := cov.ge_of_gt k
        rw [glue_high k, lift, R.fix _ (inn (FF hz) Dz) (sub_lt Dz l), add_sub Dz]
    · have k : p < D + v i := cov.lt.trans_le le_self_add
      have e : D + v i - D = v i := Ordinal.add_sub_cancel _ _
      have := inn (FF hy) le_self_add
      rw [e] at this
      rw [glue_high k, lift, e, R.pin i im this]
    · rcases le_or_gt z p with k | k
      · rw [glue_low k]; exact k.trans_lt (cov.lt.trans_le le_self_add)
      · rw [glue_high k]
        exact addl.mpr (R.bound _ (inn (FF hz) (cov.ge_of_gt k)))
    · rcases le_or_gt (d k) p with l | l
      · have dl (i) (hk : i ≤ k) : d i ≤ p := by
          rcases hk.eq_or_lt with rfl | h
          exacts [l, (t.shape.right i k h le_rfl).le.trans l]
        exact t.congr
          (fun i hk => (glue_low (g := _root_.id) ((t.shape.le i hk).trans (dl i hk))).symm)
          (fun i hk => (glue_low (g := _root_.id) (dl i hk)).symm)
      · exact P.row cov W W t (fun i hk => ⟨FF (inF i hk).1, FF (inF i hk).2⟩) l

/-- **Addition of walls.** If `p` is a wall, then `p+1+q` is a wall iff `q` is. -/
theorem wall_add {p q : O} (W : Wall p) : Wall (p + 1 + q) ↔ Wall q := by
  classical
  have cov : p ⋖ p + 1 := Order.covBy_add_one p
  have sh := wall_shift W
  set D := p + 1 with hD
  have addl {a b : O} : D + a < D + b ↔ a < b := add_lt_add_iff_left D
  have pD (z : O) : p < D + z := cov.lt.trans_le le_self_add
  constructor
  · intro H
    refine ⟨?_, fun n x y r qy i hi yq => ?_⟩
    · obtain ⟨V, qV, low, gd⟩ := H.top
      let V' := insert D V
      refine ⟨(V'.filter (D ≤ ·)).image (· - D), ?_, ?_, fun h hh => ?_⟩
      · have := Finset.mem_image_of_mem (· - D) (Finset.mem_filter.mpr
          ⟨Finset.mem_insert_of_mem (b := D) qV, (le_self_add : D ≤ D + q)⟩)
        rwa [Ordinal.add_sub_cancel] at this
      · intro z hz
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨hw, Dw⟩ := Finset.mem_filter.mp hw
        have : w ≤ D + q := (Finset.mem_insert.mp hw).elim (fun e => e ▸ le_self_add) (low w)
        exact Ordinal.sub_le.mpr this
      · have inn {z} (hz : z ∈ V') (Dz : D ≤ z) : z - D ∈ (V'.filter (D ≤ ·)).image (· - D) :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz, Dz⟩)
        have P : Parts p D p V' _root_.id (lift D h) := by
          refine ⟨Finset.mem_insert_self _ _, fun k a d t inF => ?_, fun z hz w hw Dz zw => ?_,
            cov.lt.trans_le le_self_add, fun z _ w _ zw _ => zw, fun z _ zp => zp⟩
          · have t' := (sh k (fun i => a i - D) (fun i => d i - D)).mp
              (t.congr (fun i hk => (add_sub (inF i hk).2.1).symm)
                fun i hk => (add_sub (inF i hk).2.2).symm)
            exact (sh k _ _).mpr (hh.keep k _ _ t' fun i hk =>
              ⟨inn (inF i hk).1.1 (inF i hk).2.1, inn (inF i hk).1.2 (inF i hk).2.2⟩)
          · refine addl.mpr (hh.mono _ (inn hz Dz) _ (inn hw (Dz.trans zw.le)) ?_)
            refine addl.mp ?_
            rwa [add_sub Dz, add_sub (Dz.trans zw.le)]
        have G : PosMap V' (glue p _root_.id (lift D h)) := ⟨P.mono cov, fun k a d t inF => by
          rcases le_or_gt (d k) p with l | l
          · have dl (i) (hk : i ≤ k) : d i ≤ p := by
              rcases hk.eq_or_lt with rfl | h
              exacts [l, (t.shape.right i k h le_rfl).le.trans l]
            exact t.congr
              (fun i hk => (glue_low (g := _root_.id) ((t.shape.le i hk).trans (dl i hk))).symm)
              (fun i hk => (glue_low (g := _root_.id) (dl i hk)).symm)
          · exact P.row cov W W t inF l⟩
        have := gd _ (G.sub (Finset.subset_insert _ _))
        rw [glue_high (pD q), lift, Ordinal.add_sub_cancel] at this
        exact (add_le_add_iff_left D).mp this
    · exact (add_right_inj D).mp (H.still n _ _ ((sh n x y).mpr r) (addl.mpr qy) i hi
        ((add_le_add_iff_left D).mpr yq))
  · intro H
    refine ⟨?_, fun n x y r qy i hi yq => ?_⟩
    · obtain ⟨V, pV, lowV, gd⟩ := W.top
      obtain ⟨U, qU, lowU, gu⟩ := H.top
      have inn {z} (hz : z ∈ U) : D + z ∈ U.image (D + ·) ∪ V :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
      refine ⟨U.image (D + ·) ∪ V, inn qU, fun z hz => ?_, fun g hg => ?_⟩
      · rcases Finset.mem_union.mp hz with hz | hz
        · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
          exact (add_le_add_iff_left D).mpr (lowU w hw)
        · exact (lowV z hz).trans (pD q).le
      · have pp := gd g (hg.sub Finset.subset_union_right)
        have hf {z} (hz : z ∈ U) : D + (g (D + z) - D) = g (D + z) :=
          add_sub (cov.ge_of_gt (pp.trans_lt
            (hg.mono p (Finset.mem_union_right _ pV) _ (inn hz) (pD z))))
        have := gu (fun z => g (D + z) - D) ⟨fun z hz w hw zw => addl.mp (by
            rw [hf hz, hf hw]; exact hg.mono _ (inn hz) _ (inn hw) (addl.mpr zw)),
          fun k a d t inF => (sh k _ _).mp ((hg.keep k _ _ ((sh k a d).mpr t) fun i hk =>
            ⟨inn (inF i hk).1, inn (inF i hk).2⟩).congr (fun i hk => (hf (inF i hk).1).symm)
              fun i hk => (hf (inF i hk).2).symm)⟩
        rw [← hf qU]
        exact (add_le_add_iff_left D).mpr this
    · have Dy : D < y n := lt_of_le_of_lt le_self_add qy
      obtain ⟨j, jn, lo, hi', t⟩ := wall_tail (wall_succ W cov) r Dy
      rcases lt_or_ge i j with ij | ij
      · exact (lo i ij).2
      have hx : ∀ s ≤ n - j + 1, D ≤ (cons D fun i => x (j + i)) s := by
        rintro (_ | s) hs
        exacts [le_rfl, (hi' _ (by omega) (by omega)).le]
      have hy : ∀ s ≤ n - j + 1, D ≤ (cons D fun i => y (j + i)) s := fun s hs =>
        (hx s hs).trans (t.shape.le s hs)
      have t' := (sh _ (fun s => (cons D fun i => x (j + i)) s - D)
        (fun s => (cons D fun i => y (j + i)) s - D)).mp
          (t.congr (fun s hs => (add_sub (hx s hs)).symm) fun s hs => (add_sub (hy s hs)).symm)
      have e : j + (n - j) = n := by omega
      have e' : j + (i - j) = i := by omega
      have := H.still _ _ _ t' (by
          simp only [cons, e]
          refine addl.mp ?_
          rwa [add_sub Dy.le]) (i - j + 1) (by omega) (by
          simp only [cons, e']; exact Ordinal.sub_le.mpr yq)
      simp only [cons, e'] at this
      have a1 := hx (i - j + 1) (by omega)
      have a2 := hy (i - j + 1) (by omega)
      simp only [cons, e'] at a1 a2
      rw [← add_sub a1, this, add_sub a2]

/-- A wall is a hard wall for `Reach`. -/
theorem hardWall_of_wall {p : O} (W : Wall p) : JointPinsCoreHardWalls.HardWallE p :=
  fun _ up _ pc r => (W.split r pc).1.not_ge up

/-- Below `ε₀·ω+3`, walls and hard walls for `Reach` are the same points. -/
theorem wall_iff_hard {r : O} (hr : r ≤ eps0 * ω + 2) :
    Wall r ↔ JointPinsCoreHardWalls.HardWallE r := by
  refine ⟨hardWall_of_wall, fun H => ?_⟩
  rcases lt_or_ge r eps0 with h | h
  · exact wall_of_pinnedDownIn (Order.covBy_add_one r)
      (JointPinsCutClosureAlgebra.pinnedDownIn_succ_of_hardWallE_lt_eps0 h H)
  · rcases hr.lt_or_eq with l | rfl
    · exact absurd JointPinsEps0ShiftPinning.reach_eps0_to_eps0_mul_omega_add_two (H _ h _ l)
    · exact wall_eps0_mul_omega_add_two

theorem mul_step (D : O) (n : ℕ) : D * ((n + 1 : ℕ) : O) = D + D * (n : O) := by
  rw [Nat.add_comm, Nat.cast_add, Nat.cast_one, mul_add, mul_one]

/-- All walls below `(ε₀·ω+3)·ω`. -/
theorem wall_iff (n : ℕ) {r : O} (hr : r ≤ eps0 * ω + 2) :
    Wall ((eps0 * ω + 2 + 1) * (n : O) + r) ↔ JointPinsCoreHardWalls.HardWallE r := by
  induction n with
  | zero => simpa using wall_iff_hard hr
  | succ n ih => rw [mul_step, add_assoc, wall_add wall_eps0_mul_omega_add_two, ih]

/-- Walls are cofinal below `(ε₀·ω+3)·ω`. -/
theorem wall_mul (n : ℕ) : Wall ((eps0 * ω + 2 + 1) * (n : O) + (eps0 * ω + 2)) :=
  (wall_iff n le_rfl).mpr (hardWall_of_wall wall_eps0_mul_omega_add_two)

/-- Below `(ε₀·ω+3)·ω`, `p` is a wall iff `PinnedDownIn (p+1)`: every point up to `p` is pinned by a
demand realized below `p+1`. -/
theorem wall_iff_pinned (n : ℕ) {r : O} (hr : r ≤ eps0 * ω + 2) :
    Wall ((eps0 * ω + 2 + 1) * (n : O) + r) ↔
      JointPinsCutPrefixLowering.PinnedDownIn ((eps0 * ω + 2 + 1) * (n : O) + r + 1) := by
  refine ⟨fun W => ?_, wall_of_pinnedDownIn (Order.covBy_add_one _)⟩
  have H := (wall_iff n hr).mp W
  have base : JointPinsOpusLowerCut.LowerCut (r + 1) := by
    rcases lt_or_ge r eps0 with h | h
    · have c := (JointPinsCutClosureAlgebra.cutLowerData_succ_iff_hardWallE_of_lt_eps0 h).mpr H
      exact JointPinsOpusLowerCut.lowerCut_of_cutLowerData ⟨c.1, c.2, c.3⟩
    · rcases hr.lt_or_eq with l | rfl
      · exact absurd JointPinsEps0ShiftPinning.reach_eps0_to_eps0_mul_omega_add_two (H _ h _ l)
      · exact JointPinsLowerCutAlgebra.lowerCut_eps0_mul_omega_add_two_succ
  have all : ∀ n : ℕ, JointPinsOpusLowerCut.LowerCut
      ((eps0 * ω + 2 + 1) * (n : O) + (r + 1)) := by
    intro n
    induction n with
    | zero => simpa using base
    | succ n ih =>
      rw [mul_step, add_assoc]
      exact JointPinsLowerCutAlgebra.lowerCut_add_of_succ
        JointPinsLowerCutAlgebra.lowerCut_eps0_mul_omega_add_two_succ ih
  rw [add_assoc]
  exact (all n).pinnedDownIn

/-- `PinnedDownIn (p+1)` says that every point up to `p` is guarded by points up to `p`. -/
theorem pinnedDownIn_iff {p : O} :
    JointPinsCutPrefixLowering.PinnedDownIn (p + 1) ↔ ∀ e ≤ p, Guard p e := by
  classical
  constructor
  · intro H e ep
    obtain ⟨k, Q, i, least, v, hv, vi, top⟩ := H e (Order.lt_add_one_iff.mpr ep)
    refine ⟨Finset.univ.image v, vi ▸ Finset.mem_image_of_mem v (Finset.mem_univ i),
      fun w hw => ?_, fun g hg => ?_⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
      exact Order.le_of_lt_add_one ((hv.1.monotone (Fin.le_last j)).trans_lt top)
    · have := least.2 (g ∘ v)
        (hv.map (fun j => Finset.mem_image_of_mem v (Finset.mem_univ j)) hg.mono hg.keep)
      simpa [Function.comp, vi] using this
  · intro H e ep
    obtain ⟨V, eV, low, gd⟩ := H e (Order.le_of_lt_add_one ep)
    obtain ⟨k, Q, v, hv, vV, surj, lift⟩ := exists_diagram V ⟨e, eV⟩
    obtain ⟨i, rfl⟩ := surj e eV
    refine ⟨k, Q, i, ⟨⟨v, hv, rfl⟩, fun w hw => ?_⟩, v, hv, rfl,
      Order.lt_add_one_iff.mpr (low _ (vV _))⟩
    obtain ⟨g, pos, hg⟩ := lift w hw
    exact (gd g pos).trans_eq (hg i)

/-- If walls are cofinal below `S`, then at a wall `p` every pinned `e ≤ p` is guarded by points up
to `p`. So there `PinnedDownIn (p+1)` holds iff all points up to `p` are pinned, by any finite sets. -/
theorem guard_of_pin (hreg : OmegaRegular O)
    (cof : ∀ b < (iterCore hreg 1).1, ∃ w, b ≤ w ∧ w < (iterCore hreg 1).1 ∧ Wall w)
    {p e : O} (W : Wall p) (pS : p < (iterCore hreg 1).1) (ep : e ≤ p) (H : Pin e) :
    Guard p e := by
  classical
  have cov : p ⋖ p + 1 := Order.covBy_add_one p
  obtain ⟨U, eU, hU⟩ := H
  obtain ⟨V, pV, lowV, gV⟩ := W.top
  by_contra N
  have : ∃ g, PosMap (U.filter (· ≤ p) ∪ V) g ∧ g e < e := by
    by_contra h
    push Not at h
    exact N ⟨U.filter (· ≤ p) ∪ V, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨eU, ep⟩),
      fun z hz => (Finset.mem_union.mp hz).elim (fun h => (Finset.mem_filter.mp h).2) (lowV z), h⟩
  obtain ⟨g, hg, ge⟩ := this
  set L := U.filter (· ≤ p) ∪ V with hL
  have pL : p ∈ L := Finset.mem_union_right _ pV
  have eL : e ∈ L := Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨eU, ep⟩)
  have lowL : ∀ z ∈ L, z ≤ p := fun z hz =>
    (Finset.mem_union.mp hz).elim (fun h => (Finset.mem_filter.mp h).2) (lowV z)
  have maxL : ∀ z ∈ L, ∀ f, PosMap L f → f z ≤ f p := fun z hz f hf =>
    (lowL z hz).eq_or_lt.elim (fun h => h ▸ le_rfl) fun h => (hf.mono z hz p pL h).le
  -- bring the image below `S`, with `g e` fixed
  set b := max (iterCore hreg 1).1 (g p + 1) with hb
  have Sb : (iterCore hreg 1).1 ≤ b := le_max_left _ _
  have ep' : g e ≤ p := ge.le.trans ep
  have row : E 1 (cons (g e) fun _ => (iterCore hreg 1).1) (cons (g e) fun _ => b) := by
    refine W.exchange _ rfl (fixedParam_stageOne_bot hreg b Sb) (pS.trans_le Sb) ?_ rfl rfl
      (.inl ep') fun i i1 => ?_
    · refine ⟨fun i j ij j1 => ?_, fun i j ij j1 => ?_, fun i i1 => ?_⟩
      · interval_cases j <;> interval_cases i
        exact ep'.trans_lt pS
      · interval_cases j <;> interval_cases i
        exact (ep'.trans_lt pS).trans_le Sb
      · interval_cases i
        exacts [le_rfl, Sb]
    · interval_cases i
      exacts [.inl ⟨rfl, ep'⟩, .inr ⟨1, le_rfl, pS.trans_le Sb, rfl, rfl⟩]
  obtain ⟨q, R⟩ := row.respond (L.image g) fun z hz => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact ((maxL w hw g hg).trans_lt (Order.lt_add_one_iff.mpr le_rfl)).trans_le (le_max_right _ _)
  have qe : q (g e) = g e := R.pin 0 (by omega) (Finset.mem_image_of_mem g eL)
  have hf : PosMap L (q ∘ g) := ⟨fun z hz w hw zw =>
      R.mono _ (Finset.mem_image_of_mem g hz) _ (Finset.mem_image_of_mem g hw) (hg.mono z hz w hw zw),
    fun m u v t inF => R.keep m _ _ (hg.keep m u v t inF) fun i hi =>
      ⟨Finset.mem_image_of_mem g (inF i hi).1, Finset.mem_image_of_mem g (inF i hi).2⟩⟩
  obtain ⟨p', le', -, W'⟩ := cof _ (R.bound _ (Finset.mem_image_of_mem g pL))
  have UL {z} (hz : z ∈ insert (p + 1) U) (zp : z ≤ p) : z ∈ L := by
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact absurd zp cov.lt.not_ge
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hz, zp⟩)
  have P : Parts p (p + 1) p' (insert (p + 1) U) (q ∘ g) (fun z => p' + 1 + (z - (p + 1))) := by
    refine ⟨Finset.mem_insert_self _ _, fun k a d t inF => ?_, fun z hz w hw Dz zw => ?_,
      (Order.lt_add_one_iff.mpr le_rfl).trans_le le_self_add,
      fun z hz w hw zw wp => hf.mono z (UL hz (zw.le.trans wp)) w (UL hw wp) zw,
      fun z hz zp => (maxL z (UL hz zp) _ hf).trans le'⟩
    · exact (wall_shift W' k _ _).mpr ((wall_shift W k (fun i => a i - (p + 1))
        (fun i => d i - (p + 1))).mp (t.congr (fun i hk => (add_sub (inF i hk).2.1).symm)
          fun i hk => (add_sub (inF i hk).2.2).symm))
    · refine (add_lt_add_iff_left _).mpr ((add_lt_add_iff_left (p + 1)).mp ?_)
      rwa [add_sub Dz, add_sub (Dz.trans zw.le)]
  have G : PosMap (insert (p + 1) U) (glue p (q ∘ g) (fun z => p' + 1 + (z - (p + 1)))) :=
    ⟨P.mono cov, fun k a d t inF => by
      rcases le_or_gt (d k) p with l | l
      · have dl (i) (hk : i ≤ k) : d i ≤ p := by
          rcases hk.eq_or_lt with rfl | h
          exacts [l, (t.shape.right i k h le_rfl).le.trans l]
        have al (i) (hk : i ≤ k) : a i ≤ p := (t.shape.le i hk).trans (dl i hk)
        exact (hf.keep k a d t fun i hk => ⟨UL (inF i hk).1 (al i hk), UL (inF i hk).2 (dl i hk)⟩).congr
          (fun i hk => (glue_low (al i hk)).symm) (fun i hk => (glue_low (dl i hk)).symm)
      · exact P.row cov W W' t inF l⟩
  have := hU _ (G.sub (Finset.subset_insert _ _))
  rw [glue_low ep, Function.comp, qe] at this
  exact ge.not_ge this

end Ordinals

#print axioms wall_shift
#print axioms wall_add
#print axioms wall_iff_hard
#print axioms wall_iff
#print axioms wall_mul
#print axioms wall_iff_pinned
#print axioms pinnedDownIn_iff
#print axioms guard_of_pin
#print axioms wall_succ
#print axioms wall_or_moved
#print axioms gap_stuck
#print axioms Parts.row

end LogicUnity.CrossRepo.RoadClosureEWalls
