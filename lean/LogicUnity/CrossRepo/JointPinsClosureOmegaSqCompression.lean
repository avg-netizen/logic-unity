import LogicUnity.CrossRepo.JointPinsClosureOmegaMulTower

/-!
# Resolution of the `ε₀ · ω^(ω²)` Structural Bottleneck via 7-Point Guard Compression

Resolves the structural bottleneck identified in the wall-tower programme (`CLOSURE on E`,
`S_E = C_E`): at the limits `L_{ω·(m+1)} = ε₀ · ω^(ω · (m + 1))`, the explicit self-pumping guards
grow linearly as `4 + 2(m + 1)` points (`6, 8, 10, ...`), so their naive union at the limit of
limits `L_{ω²} = ⨆ m, L_{ω·(m+1)} = ε₀ · ω^(ω²)` is infinite.

We prove unconditionally in ZFC:

1. **Exact Cantor normal form and closure:** `LOmSq = ε₀ · ω^(ω²)` (`LOmSq_eq`) and
   `ClosedUnderD LOmSq` (`closedUnderD_LOmSq`).
2. **Shift from `+1` to `+2` at `Q₀ = L_{ω²} + (ε₀ · ω + ω²)`:**
   Unlike `L_ω` and `L_{ω·2}` (where `T + 1` is already a wall), at `L_{ω²}` BOTH
   `Reach Q₀ (Q₀ + 1)` (`reach_Q0_add_one`) AND `Reach Q₀ (Q₀ + 2)` (`reach_Q0_add_two`) hold,
   whence `Reach L_{ω²} (Q₀ + 2)` (`reach_LOmSq_WOmSq`). Consequently `Q₀ + 1` is **neither**
   guarded **nor** a wall (`not_guard_Q0_add_one`, `not_wall_Q0_add_one`), and no ordinal in
   `[L_{ω²}, Q₀ + 2)` is guarded (`not_guard_LOmSq_lt_WOmSq`).
3. **7-Point Guard Compression (`guard_seven_points_WOmSq`):**
   The **7-point** set
   `V_{ω²} = {L_{ω²}, L_{ω²} + ε₀·ω, L_{ω²} + ε₀·ω + 1, L_{ω²} + ε₀·ω + 2, Q₀, Q₀ + 1, Q₀ + 2}`
   (strictly smaller than the 8-point guard at `L_{ω·2}`) simultaneously guards `L_{ω²}`, `Q₀`,
   `Q₀ + 1`, and `W_{ω²} = Q₀ + 2`: `Reach Q₀ (Q₀ + 2)` iteratively reflects `Reach Q₀ (Q₀ + 1)`
   below `Q₀` to generate `PumpTower m 0` for every `m : ℕ`.
4. **Exact First Wall and Periodicity:** `Wall (ε₀ · ω^(ω²) + (ε₀ · ω + ω²) + 2)` (`wall_WOmSq`)
   and full periodicity `Wall (DOmSq * n + r) ↔ Wall r` (`wall_DOmSq_mul_add_iff`).
-/

namespace LogicUnity.CrossRepo.JointPinsClosureOmegaSqCompression

open Ordinal Order
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsCoreHardWalls
  (HardWallE reach_refl reach_trans reach_le)
open LogicUnity.CrossRepo.JointPinsZfcEps0Calibration (eps0)
open LogicUnity.CrossRepo.JointPinsEps0MulOmega (eps0_pos)
open LogicUnity.CrossRepo.RoadELeast
open LogicUnity.CrossRepo.RoadClosureETwoPins
open LogicUnity.CrossRepo.RoadClosureEWalls
open LogicUnity.CrossRepo.GeminiClosureEWallTower
open LogicUnity.CrossRepo.GeminiClosureEOmegaAddKTower (E_lower_roof)
open LogicUnity.CrossRepo.JointPinsClosureWallLimit
open LogicUnity.CrossRepo.JointPinsClosureTransfiniteEngine
open LogicUnity.CrossRepo.JointPinsClosureOmegaMulTower
open scoped Ordinal

set_option linter.unusedSectionVars false

abbrev O := Ordinal.{0}

/-! ### Section 1: Definitions and Cantor normal forms -/

noncomputable def LOmSq : O := ⨆ m : ℕ, LOmM m
noncomputable def Q0 : O := LOmSq + (eps0 * ω + ω ^ (2 : O))
noncomputable def WOmSq : O := Q0 + 2
noncomputable def DOmSq : O := WOmSq + 1

lemma omega_sq_eq_iSup : (ω : O) ^ (2 : O) = ⨆ m : ℕ, ω * ((m + 1 : ℕ) : O) := by
  have hsq : (ω : O) ^ (2 : O) = ω * ω := by
    rw [show (2 : O) = ((2 : ℕ) : O) by norm_num, Ordinal.opow_natCast, sq]
  rw [hsq]
  refine le_antisymm ?_ (Ordinal.iSup_le fun m =>
    (Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone (Ordinal.natCast_lt_omega0 (m + 1)).le)
  have hsup : (ω : O) * ω = ⨆ m : ℕ, ω * (m : O) := by
    conv_lhs => arg 2; rw [← Ordinal.iSup_natCast]
    exact (Ordinal.isNormal_mul_right Ordinal.omega0_pos).map_iSup Ordinal.bddAbove_of_small
  rw [hsup]
  exact Ordinal.iSup_le fun m =>
    ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).monotone (Nat.cast_le.mpr (Nat.le_succ m))).trans
      (Ordinal.le_iSup (fun j : ℕ => ω * ((j + 1 : ℕ) : O)) m)

theorem LOmSq_eq : LOmSq = eps0 * (ω ^ (ω ^ (2 : O))) := by
  rw [LOmSq]
  have hnorm : Order.IsNormal (fun x : O => eps0 * (ω ^ x)) :=
    (Ordinal.isNormal_mul_right eps0_pos).comp (Ordinal.isNormal_opow Ordinal.one_lt_omega0)
  rw [omega_sq_eq_iSup, hnorm.map_iSup Ordinal.bddAbove_of_small]
  congr 1; funext m; exact LOmM_eq m

theorem WOmSq_eq : WOmSq = eps0 * (ω ^ (ω ^ (2 : O))) + (eps0 * ω + ω ^ (2 : O)) + 2 := by
  rw [WOmSq, Q0, LOmSq_eq]

lemma LOmM_lt_LOmSq (m : ℕ) : LOmM m < LOmSq :=
  (LOmM_strictMono (Nat.lt_succ_self m)).trans_le (Ordinal.le_iSup LOmM (m + 1))

lemma Q0_eq_iSup : Q0 = ⨆ m : ℕ, (LOmSq + (eps0 * ω + ω * ((m + 1 : ℕ) : O))) := by
  rw [Q0, omega_sq_eq_iSup,
    (Ordinal.isNormal_add_right (eps0 * ω)).map_iSup Ordinal.bddAbove_of_small,
    (Ordinal.isNormal_add_right LOmSq).map_iSup Ordinal.bddAbove_of_small]

lemma LOmSq_add_deltaLim_lt_Q0 (m k : ℕ) : LOmSq + deltaLim m k < Q0 := by
  rw [Q0_eq_iSup]
  have hlt : LOmSq + deltaLim m k < LOmSq + (eps0 * ω + ω * ((m + 2 : ℕ) : O)) := by
    rw [TOmM_succ_eq_iSup m LOmSq]
    have h1 : LOmSq + deltaLim m k < LOmSq + deltaLim m (k + 1) := by
      rw [deltaLim_succ, ← add_assoc]; exact lt_add_one _
    exact h1.trans_le (Ordinal.le_iSup (fun t : ℕ => LOmSq + deltaLim m t) (k + 1))
  exact hlt.trans_le (Ordinal.le_iSup (fun j : ℕ => LOmSq + (eps0 * ω + ω * ((j + 1 : ℕ) : O))) (m + 1))

lemma LOmSq_lt_Q0 : LOmSq < Q0 :=
  (lt_add_of_pos_right LOmSq (deltaLim_pos 0 0)).trans (LOmSq_add_deltaLim_lt_Q0 0 0)

theorem closedUnderD_LOmSq : ClosedUnderD LOmSq :=
  closedUnderD_iSup closedUnderD_LOmM

/-! ### Section 2: Reachability up to `Q₀`, rigidity at `Q₀`, and `Reach Q₀ (Q₀ + 1)` -/

lemma reach_LOmSq_add_deltaLim (m k : ℕ) : Reach LOmSq (LOmSq + deltaLim m k + 1) := by
  have hblocks : ∀ z < LOmSq, ∃ w : O, z < w + 1 ∧ Wall w ∧
      (w + 1) + (LOmMK m k + deltaLim m k) < LOmSq := by
    intro z hz
    rw [LOmSq, Ordinal.lt_iSup_iff] at hz
    obtain ⟨r, hr⟩ := hz
    set s := max r (m + 1)
    have hz_s : z < LOmM s :=
      hr.trans_le (LOmM_strictMono.monotone (le_max_left r (m + 1)))
    have hpos_s : 0 < DOmM s :=
      (deltaLim_pos s 0).trans_le (le_add_self.trans (lt_add_one _).le)
    refine ⟨WOmM s, ?_, wall_WOmM s, ?_⟩
    · exact hz_s.trans ((lt_add_of_pos_right _ (deltaLim_pos s 0)).trans (lt_add_one _))
    · have hle1 : WOmMK m k < DOmM s := by
        have h1 : WOmMK m k < LOmMK m (k + 1) :=
          (lt_add_one _).trans (DOmMK_lt_LOmMK_succ m k)
        have h2 : LOmMK m (k + 1) < LOmM (m + 1) := LOmMK_lt_LOmM_succ m (k + 1)
        have h3 : LOmM (m + 1) ≤ LOmM s := LOmM_strictMono.monotone (le_max_right r (m + 1))
        exact ((h1.trans h2).trans_le h3).trans
          ((lt_add_of_pos_right _ (deltaLim_pos s 0)).trans (lt_add_one _))
      calc DOmM s + WOmMK m k
          < DOmM s + DOmM s := add_lt_add_right hle1 _
        _ = DOmM s * ((2 : ℕ) : O) := by
            rw [show ((2 : ℕ) : O) = 1 + 1 by norm_num, mul_add, mul_one]
        _ < DOmM s * ω :=
            (Ordinal.isNormal_mul_right hpos_s).strictMono (Ordinal.natCast_lt_omega0 2)
        _ = LOmMK s 1 := (LOmMK_succ s 0).symm
        _ < LOmM (s + 1) := LOmMK_lt_LOmM_succ s 1
        _ < LOmSq := LOmM_lt_LOmSq (s + 1)
  exact reach_of_blocks_transfinite (closedUnderD_LOmMK m k) closedUnderD_LOmSq
    (deltaLim_pos m k) (reach_LOmMK_WOmMK m k) hblocks

theorem reach_LOmSq_Q0 : Reach LOmSq Q0 := by
  classical
  have hsh : Shape 0 (fun _ => LOmSq) (fun _ => Q0) :=
    ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => LOmSq_lt_Q0.le⟩
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  have hF_m : ∃ m : ℕ, ∀ z ∈ F, z < LOmSq + deltaLim m 0 + 1 := by
    by_cases hne : F.Nonempty
    · have hmax : F.max' hne < Q0 := hlow _ (F.max'_mem hne)
      rw [Q0_eq_iSup, Ordinal.lt_iSup_iff] at hmax
      obtain ⟨m, hm⟩ := hmax
      refine ⟨m, fun z hz => (F.le_max' z hz).trans_lt (hm.trans ?_)⟩
      rw [deltaLim_zero, add_assoc]
      exact add_lt_add_right ((lt_add_one _).trans (lt_add_one _)) LOmSq
    · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hne⟩
  obtain ⟨m, hm⟩ := hF_m
  obtain ⟨f, rf⟩ := (reach_LOmSq_add_deltaLim m 0).respond F hm
  exact ⟨f, rf.mono, rf.fix,
    fun i hi hy => by
      obtain rfl := Nat.le_zero.mp hi
      exact absurd (hlow _ hy) (lt_irrefl _),
    rf.bound, rf.keep⟩

lemma jumps_LOmSq (m : ℕ) :
    Reach (LOmSq + (eps0 * ω + ω * ((m + 1 : ℕ) : O)))
          (LOmSq + (eps0 * ω + ω * ((m + 1 : ℕ) : O)) + 1) := by
  have hRB0 : Reach LOmSq (LOmSq + deltaLim m 0) :=
    Reach.lower (reach_LOmSq_add_deltaLim m 0) le_self_add (lt_add_one _).le
  have hAg := agreeBelow_succ (closedUnderD_LOmM m) closedUnderD_LOmSq
    (reach_LOmMK_WOmMK m 0) hRB0 (deltaLim_pos m 0)
    (agreeBelow_of_reach (closedUnderD_LOmM m) closedUnderD_LOmSq (deltaLim m 0)
      (reach_LOmMK_WOmMK m 0) hRB0)
  have hsh : Shape 0 (fun _ => eps0 * ω + ω * ((m + 1 : ℕ) : O))
      (fun _ => (eps0 * ω + ω * ((m + 1 : ℕ) : O)) + 1) :=
    ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => (lt_add_one _).le⟩
  have hpos : 0 < (eps0 * ω + ω * ((m + 1 : ℕ) : O)) + 1 :=
    (zero_le : (0 : O) ≤ _).trans_lt (lt_add_one _)
  have hlt : (eps0 * ω + ω * ((m + 1 : ℕ) : O)) + 1 < deltaLim m 0 + 1 := by
    rw [deltaLim_zero]; exact lt_add_one _
  have htr := (hAg.iff_E hsh hpos hlt).mp
    ((jumps_LOmMK m 0 m le_rfl).congr (fun _ _ => by simp [LOmMK_zero])
      (fun _ _ => by simp [LOmMK_zero, add_assoc]))
  exact htr.congr (fun _ _ => rfl) (fun _ _ => by simp [add_assoc])

theorem E_eq_at_Q0 {n : ℕ} {u v : ℕ → O} (hE : E n u v) (htop : v n = Q0)
    {i : ℕ} (hi : i < n) : u i = v i := by
  classical
  have hvi_lt_Q0 : v i < Q0 := htop ▸ hE.shape.right i n hi le_rfl
  rcases le_or_gt (u i) LOmSq with hui_le | hui_gt
  · exact no_move_across_L_of_reach closedUnderD_LOmSq reach_LOmSq_Q0 hE
      (htop ▸ LOmSq_lt_Q0) hi hui_le hvi_lt_Q0.le
  · rw [Q0_eq_iSup, Ordinal.lt_iSup_iff] at hvi_lt_Q0
    obtain ⟨m, hm⟩ := hvi_lt_Q0
    have hvi_le_d : v i ≤ LOmSq + deltaLim m 0 :=
      hm.le.trans (by rw [deltaLim_zero]; exact add_le_add_right (lt_add_one _).le LOmSq)
    have hRm : Reach LOmSq (LOmSq + deltaLim m 0) :=
      Reach.lower (reach_LOmSq_add_deltaLim m 0) le_self_add (lt_add_one _).le
    have hresp : ∀ F : Finset O, (∀ z ∈ F, z < v n) → LOmSq ∈ F →
        ∃ f, Response n u v E E F f ∧ LOmSq ≤ f LOmSq := by
      intro F hlowF hLF
      let F' := insert (v i) F
      have hlowF' : ∀ z ∈ F', z < v n := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hE.shape.right i n hi le_rfl
        · exact hlowF z hz
      obtain ⟨f, rf'⟩ := hE.respond F' hlowF'
      have hfL : LOmSq ≤ f LOmSq := by
        by_contra hlt
        push Not at hlt
        obtain ⟨w, hfw, hwL, W⟩ := closedUnderD_LOmSq.walls_cofinal (f LOmSq) hlt
        have hRvi : Reach LOmSq (v i) :=
          Reach.lower hRm (hui_gt.le.trans (hE.shape.le i hi.le)) hvi_le_d
        have hRf : Reach (f LOmSq) (u i) := by
          have h := rf'.keep 0 (fun _ => LOmSq) (fun _ => v i) hRvi
            (fun _ _ => ⟨Finset.mem_insert_of_mem hLF, Finset.mem_insert_self _ _⟩)
          exact h.congr (fun _ _ => rfl)
            (fun _ _ => rf'.pin i hi.le (Finset.mem_insert_self _ _))
        exact (W.split hRf (hwL.trans hui_gt)).1.not_ge hfw
      have rf : Response n u v E E F f :=
        ⟨fun a ha b hb => rf'.mono a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb),
         fun z hz => rf'.fix z (Finset.mem_insert_of_mem hz),
         fun j hj hmem => rf'.pin j hj (Finset.mem_insert_of_mem hmem),
         fun z hz => rf'.bound z (Finset.mem_insert_of_mem hz),
         fun k' a b hEab inF => rf'.keep k' a b hEab fun s hs =>
           ⟨Finset.mem_insert_of_mem (inF s hs).1, Finset.mem_insert_of_mem (inF s hs).2⟩⟩
      exact ⟨f, rf, hfL⟩
    exact E_eq_of_le_deltaLim_of_resp closedUnderD_LOmSq hRm (fun j _ => jumps_LOmSq j)
      hE (htop ▸ LOmSq_add_deltaLim_lt_Q0 m 0) hresp hi hvi_le_d

lemma Q0_isLimit : ∀ x < Q0, ∃ c < Q0, x < c := by
  intro x hx
  rw [Q0_eq_iSup, Ordinal.lt_iSup_iff] at hx
  obtain ⟨m, hm⟩ := hx
  refine ⟨LOmSq + deltaLim m 0, LOmSq_add_deltaLim_lt_Q0 m 0, ?_⟩
  exact hm.trans (by rw [deltaLim_zero]; exact add_lt_add_right (lt_add_one _) LOmSq)

theorem reach_Q0_add_one : Reach Q0 (Q0 + 1) :=
  reach_succ_of_limit_eq Q0_isLimit (closedUnderD_LOmSq.pos.trans LOmSq_lt_Q0)
    fun hE _ hqk _ hi => E_eq_at_Q0 hE hqk hi

theorem reach_LOmSq_Q0_add_one : Reach LOmSq (Q0 + 1) :=
  reach_trans reach_LOmSq_Q0 reach_Q0_add_one

/-! ### Section 3: Rigidity at `Q₀ + 1`, `Reach Q₀ (Q₀ + 2)`, and `Reach L_{ω²} W_{ω²}` -/

theorem E_eq_at_Q0_add_one {n : ℕ} {u v : ℕ → O} (hE : E n u v) (htop : v n = Q0 + 1)
    {i : ℕ} (hi : i < n) : u i = v i := by
  classical
  have hvi_le_Q0 : v i ≤ Q0 := Order.le_of_lt_add_one (htop ▸ hE.shape.right i n hi le_rfl)
  rcases le_or_gt (u i) LOmSq with hui_le | hui_gt
  · exact no_move_across_L_of_reach closedUnderD_LOmSq reach_LOmSq_Q0_add_one hE
      (htop ▸ LOmSq_lt_Q0.trans (lt_add_one Q0)) hi hui_le (hvi_le_Q0.trans (lt_add_one Q0).le)
  · have hresp : ∀ F : Finset O, (∀ z ∈ F, z < v n) → LOmSq ∈ F →
        ∃ f, Response n u v E E F f ∧ LOmSq ≤ f LOmSq := by
      intro F hlowF hLF
      let F' := insert (v i) F
      have hlowF' : ∀ z ∈ F', z < v n := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hE.shape.right i n hi le_rfl
        · exact hlowF z hz
      obtain ⟨f, rf'⟩ := hE.respond F' hlowF'
      have hfL : LOmSq ≤ f LOmSq := by
        by_contra hlt
        push Not at hlt
        obtain ⟨w, hfw, hwL, W⟩ := closedUnderD_LOmSq.walls_cofinal (f LOmSq) hlt
        have hRvi : Reach LOmSq (v i) :=
          Reach.lower reach_LOmSq_Q0 (hui_gt.le.trans (hE.shape.le i hi.le)) hvi_le_Q0
        have hRf : Reach (f LOmSq) (u i) := by
          have h := rf'.keep 0 (fun _ => LOmSq) (fun _ => v i) hRvi
            (fun _ _ => ⟨Finset.mem_insert_of_mem hLF, Finset.mem_insert_self _ _⟩)
          exact h.congr (fun _ _ => rfl)
            (fun _ _ => rf'.pin i hi.le (Finset.mem_insert_self _ _))
        exact (W.split hRf (hwL.trans hui_gt)).1.not_ge hfw
      have rf : Response n u v E E F f :=
        ⟨fun a ha b hb => rf'.mono a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb),
         fun z hz => rf'.fix z (Finset.mem_insert_of_mem hz),
         fun j hj hmem => rf'.pin j hj (Finset.mem_insert_of_mem hmem),
         fun z hz => rf'.bound z (Finset.mem_insert_of_mem hz),
         fun k' a b hEab inF => rf'.keep k' a b hEab fun s hs =>
           ⟨Finset.mem_insert_of_mem (inF s hs).1, Finset.mem_insert_of_mem (inF s hs).2⟩⟩
      exact ⟨f, rf, hfL⟩
    rcases hvi_le_Q0.lt_or_eq with hvi_lt_Q0 | hvi_eq_Q0
    · rw [Q0_eq_iSup, Ordinal.lt_iSup_iff] at hvi_lt_Q0
      obtain ⟨m, hm⟩ := hvi_lt_Q0
      have hvi_le_d : v i ≤ LOmSq + deltaLim m 0 :=
        hm.le.trans (by rw [deltaLim_zero]; exact add_le_add_right (lt_add_one _).le LOmSq)
      have hRm : Reach LOmSq (LOmSq + deltaLim m 0) :=
        Reach.lower (reach_LOmSq_add_deltaLim m 0) le_self_add (lt_add_one _).le
      exact E_eq_of_le_deltaLim_of_resp closedUnderD_LOmSq hRm (fun j _ => jumps_LOmSq j)
        hE (htop ▸ (LOmSq_add_deltaLim_lt_Q0 m 0).trans (lt_add_one Q0)) hresp hi hvi_le_d
    · -- `v i = Q0`: any strict drop `u i < Q0` falls below some `LOmSq + (ε₀ · ω + ω * (m + 1))`,
      -- contradicting `PumpTower m 0` monotonicity below `Q0`.
      by_contra hne
      have hui_lt_Q0 : u i < Q0 := hvi_eq_Q0 ▸ (hE.shape.le i hi.le).lt_of_ne hne
      rw [Q0_eq_iSup, Ordinal.lt_iSup_iff] at hui_lt_Q0
      obtain ⟨m, hm⟩ := hui_lt_Q0
      let Vr : Finset O := insert Q0 ((Finset.range (6 + 2 * m)).image (ptsTower LOmSq m))
      have hsub : ∀ t ≤ 5 + 2 * m, ptsTower LOmSq m t ∈ Vr := fun t ht =>
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩)
      have hlowVr : ∀ z ∈ Vr, z < v n := fun z hz => by
        rw [htop]
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact lt_add_one Q0
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
          rw [Finset.mem_range] at ht
          have hle := (ptsTower_strictMono LOmSq m).monotone (by omega : t ≤ 5 + 2 * m)
          have htail : ptsTower LOmSq m (5 + 2 * m) = LOmSq + deltaLim m 0 := by
            simpa using ptsTower_tail LOmSq m 0
          rw [htail] at hle
          exact (hle.trans_lt (LOmSq_add_deltaLim_lt_Q0 m 0)).trans (lt_add_one Q0)
      obtain ⟨f, rf, hfl⟩ := hresp Vr hlowVr (ptsTower_zero LOmSq m ▸ hsub 0 (by omega))
      have hRm : Reach LOmSq (LOmSq + deltaLim m 0) :=
        Reach.lower (reach_LOmSq_add_deltaLim m 0) le_self_add (lt_add_one _).le
      have hpt := pumpTower_of_posMap closedUnderD_LOmSq hRm (fun j _ => jumps_LOmSq j)
        (by simpa using hsub) (posMap_of_response rf)
      have hge := (hpt.above_L closedUnderD_LOmSq (by simpa [ptsTower_zero] using hfl)).1 m le_rfl
      have hlt_fQ0 : f (ptsTower LOmSq m (4 + 2 * m)) < f Q0 :=
        rf.mono _ (hsub (4 + 2 * m) (by omega)) _ (Finset.mem_insert_self _ _) (by
          rw [ptsTower_even LOmSq m m le_rfl]
          exact (lt_add_one _).trans (by
            have h1 := LOmSq_add_deltaLim_lt_Q0 m 0
            rwa [deltaLim_zero, ← add_assoc] at h1))
      have hfQ0 : f Q0 = u i := hvi_eq_Q0 ▸ rf.pin i hi.le (hvi_eq_Q0 ▸ Finset.mem_insert_self _ _)
      exact (hge.1.trans_lt (hfQ0 ▸ hlt_fQ0)).not_ge hm.le

/-- Adding `k` fixed pins `< a` in front of `Reach a b` produces `E k (z₀, ..., z_{k-1}, a) (..., b)`. -/
private lemma E_of_reach_pins {k : ℕ} {z : ℕ → O} {a b : O}
    (hz_mono : ∀ i j, i < j → j < k → z i < z j) (hz_lt : ∀ i < k, z i < a) (hR : Reach a b) :
    E k (fun i => if i < k then z i else a) (fun i => if i < k then z i else b) := by
  induction k generalizing z with
  | zero => exact hR.congr (fun _ _ => by simp) (fun _ _ => by simp)
  | succ k ih =>
    have hrec := ih (z := fun i => z (i + 1))
      (fun i j hij hj => hz_mono (i + 1) (j + 1) (by omega) (by omega))
      (fun i hi => hz_lt (i + 1) (by omega))
    have h0 : z 0 < (fun i => if i < k then z (i + 1) else a) 0 := by
      by_cases hk : 0 < k
      · simp only [if_pos hk]; exact hz_mono 0 1 (by omega) (by omega)
      · simp only [if_neg hk]; exact hz_lt 0 (by omega)
    exact (hrec.param (p := z 0) h0).congr
      (fun i hi => by
        cases i with
        | zero => simp [cons]
        | succ i =>
          by_cases hik : i < k
          · simp [cons, hik, show i + 1 < k + 1 by omega]
          · simp [cons, hik, show ¬ (i + 1 < k + 1) by omega])
      (fun i hi => by
        cases i with
        | zero => simp [cons]
        | succ i =>
          by_cases hik : i < k
          · simp [cons, hik, show i + 1 < k + 1 by omega]
          · simp [cons, hik, show ¬ (i + 1 < k + 1) by omega])

/-- **Key Leap at `L_{ω²}`:** `Reach Q₀ (Q₀ + 2)` holds unconditionally. -/
theorem reach_Q0_add_two : Reach Q0 WOmSq := by
  classical
  have hQ0_lt_W : Q0 < WOmSq := by
    rw [WOmSq, show (2 : O) = 1 + 1 by norm_num, ← add_assoc]
    exact (lt_add_one Q0).trans (lt_add_one (Q0 + 1))
  have hsh : Shape 0 (fun _ => Q0) (fun _ => WOmSq) :=
    ⟨fun _ _ _ _ => by omega, fun _ _ _ _ => by omega, fun _ _ => hQ0_lt_W.le⟩
  refine unfold_E.mpr ⟨hsh, fun F hlow => ?_⟩
  -- Pick `M : ℕ` strictly above `F ∩ [0, Q0)`.
  have hM_exists : ∃ M : ℕ, ∀ x ∈ F, x < Q0 → x < LOmSq + (eps0 * ω + ω * ((M + 1 : ℕ) : O)) := by
    by_cases hne : (F.filter (· < Q0)).Nonempty
    · set M0 := (F.filter (· < Q0)).max' hne
      have hmax : M0 < Q0 :=
        (Finset.mem_filter.mp ((F.filter (· < Q0)).max'_mem hne)).2
      rw [Q0_eq_iSup, Ordinal.lt_iSup_iff] at hmax
      obtain ⟨M, hM⟩ := hmax
      exact ⟨M, fun x hx hxQ =>
        ((F.filter (· < Q0)).le_max' x (Finset.mem_filter.mpr ⟨hx, hxQ⟩)).trans_lt hM⟩
    · exact ⟨0, fun x hx hxQ => absurd ⟨x, Finset.mem_filter.mpr ⟨hx, hxQ⟩⟩ hne⟩
  obtain ⟨M, hM_bound⟩ := hM_exists
  let q_next : O := LOmSq + (eps0 * ω + ω * ((M + 2 : ℕ) : O))
  have hM_lt_qn : LOmSq + (eps0 * ω + ω * ((M + 1 : ℕ) : O)) < q_next := by
    dsimp only [q_next]
    exact add_lt_add_right (add_lt_add_right
      ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (Nat.cast_lt.mpr (by omega))) _) _
  have hqn_add_one_lt : q_next + 1 < Q0 := by
    have h1 := LOmSq_add_deltaLim_lt_Q0 (M + 1) 0
    simpa [q_next, deltaLim_zero, add_assoc] using h1
  let h : O → O := fun x => if x < Q0 then x else if x = Q0 then q_next else q_next + 1
  have hx_le_Q1 : ∀ x ∈ F, x ≤ Q0 + 1 := fun x hx => by
    have hxlt : x < (Q0 + 1) + 1 := by
      have := hlow x hx
      rwa [WOmSq, show (2 : O) = 1 + 1 by norm_num, ← add_assoc] at this
    exact Order.le_of_lt_add_one hxlt
  have hh_mono : ∀ a ∈ F, ∀ b ∈ F, a < b → h a < h b := fun a ha b hb hab => by
    have ha_le := hx_le_Q1 a ha
    have hb_le := hx_le_Q1 b hb
    dsimp only [h]
    rcases lt_trichotomy a Q0 with haQ | haQ | haQ
    · rcases lt_trichotomy b Q0 with hbQ | hbQ | hbQ
      · simp only [if_pos haQ, if_pos hbQ]; exact hab
      · simp only [if_pos haQ, if_neg hbQ.not_lt, if_pos hbQ]
        exact (hM_bound a ha haQ).trans hM_lt_qn
      · simp only [if_pos haQ, if_neg hbQ.not_gt, if_neg hbQ.ne']
        exact ((hM_bound a ha haQ).trans hM_lt_qn).trans (lt_add_one q_next)
    · have hb_gt : Q0 < b := haQ ▸ hab
      simp only [if_neg haQ.not_lt, if_pos haQ, if_neg hb_gt.not_gt, if_neg hb_gt.ne']
      exact lt_add_one q_next
    · have ha1 : a = Q0 + 1 := le_antisymm ha_le (Order.add_one_le_of_lt haQ)
      exact absurd (ha1 ▸ hab) hb_le.not_gt
  refine ⟨h, hh_mono, fun x _ hxQ => if_pos hxQ, ?_, ?_, ?_⟩
  · intro i hi hmem
    obtain rfl := Nat.le_zero.mp hi
    exact absurd (hlow _ hmem) (lt_irrefl _)
  · intro x _
    dsimp only [h]
    split_ifs with hxQ hx0
    · exact hxQ
    · exact (lt_add_one q_next).trans hqn_add_one_lt
    · exact hqn_add_one_lt
  · intro k p q hEpq inF
    have hsh_h : Shape k (h ∘ p) (h ∘ q) := shape_map hh_mono hEpq.shape inF
    have hqk_le : q k ≤ Q0 + 1 := hx_le_Q1 (q k) (inF k le_rfl).2
    rcases lt_trichotomy (q k) Q0 with hqk_lt | hqk_eq | hqk_gt
    · have hlt_all : ∀ i ≤ k, p i < Q0 ∧ q i < Q0 := fun i hi => by
        have hqi : q i < Q0 := by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hqk_lt
          · exact (hEpq.shape.right i k hlt le_rfl).trans hqk_lt
        exact ⟨(hEpq.shape.le i hi).trans_lt hqi, hqi⟩
      exact hEpq.congr
        (fun i hi => (if_pos (hlt_all i hi).1).symm)
        (fun i hi => (if_pos (hlt_all i hi).2).symm)
    · rcases (hEpq.shape.le k le_rfl).lt_or_eq with hpk_lt | hpk_eq
      · have hpk_lt_qn : p k < q_next :=
          (hM_bound (p k) (inF k le_rfl).1 (hqk_eq ▸ hpk_lt)).trans hM_lt_qn
        have hqi_lt_qn : ∀ i < k, q i < q_next := fun i hi =>
          (hM_bound (q i) (inF i hi.le).2 (hqk_eq ▸ hEpq.shape.right i k hi le_rfl)).trans hM_lt_qn
        let q' : ℕ → O := fun i => if i = k then q_next else q i
        have hEpq' : E k p q' :=
          E_lower_roof hEpq hpk_lt_qn.le
            (hqk_eq ▸ ((lt_add_one q_next).trans hqn_add_one_lt).le) hqi_lt_qn
        exact hEpq'.congr
          (fun i hi => by
            have hpi_lt : p i < Q0 := by
              rcases hi.eq_or_lt with rfl | hlt
              · exact hqk_eq ▸ hpk_lt
              · exact (hEpq.shape.le i hi).trans_lt (hqk_eq ▸ hEpq.shape.right i k hlt le_rfl)
            exact (if_pos hpi_lt).symm)
          (fun i hi => by
            by_cases hik : i = k
            · subst hik; simp [q', h, hqk_eq]
            · have hqi_lt : q i < Q0 := hqk_eq ▸ hEpq.shape.right i k (lt_of_le_of_ne hi hik) le_rfl
              simp [q', h, hik, hqi_lt])
      · have heq_all : ∀ i ≤ k, p i = q i := fun i hi => by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hpk_eq
          · exact E_eq_at_Q0 hEpq hqk_eq hlt
        exact (refl_row ⟨hsh_h.left, hsh_h.left, fun _ _ => le_rfl⟩).congr
          (fun _ _ => rfl) (fun i hi => congrArg h (heq_all i hi))
    · have hqk_eq : q k = Q0 + 1 := le_antisymm hqk_le (Order.add_one_le_of_lt hqk_gt)
      have heq_below : ∀ i < k, p i = q i := fun i hi => E_eq_at_Q0_add_one hEpq hqk_eq hi
      have hpk_le : p k ≤ Q0 + 1 := hqk_eq ▸ hEpq.shape.le k le_rfl
      rcases lt_trichotomy (p k) Q0 with hpk_lt | hpk_eq | hpk_gt
      · -- `p k < Q0` and `q k = Q0 + 1`: all `q i = p i < p k < Q0`, so lower roof to `q_next + 1`!
        have hpk_lt_qn1 : p k < q_next + 1 :=
          ((hM_bound (p k) (inF k le_rfl).1 hpk_lt).trans hM_lt_qn).trans (lt_add_one q_next)
        have hqi_lt_qn1 : ∀ i < k, q i < q_next + 1 := fun i hi => by
          have hqi_lt_Q0 : q i < Q0 := (heq_below i hi) ▸ (hEpq.shape.left i k hi le_rfl).trans hpk_lt
          exact ((hM_bound (q i) (inF i hi.le).2 hqi_lt_Q0).trans hM_lt_qn).trans (lt_add_one q_next)
        let q' : ℕ → O := fun i => if i = k then q_next + 1 else q i
        have hEpq' : E k p q' :=
          E_lower_roof hEpq hpk_lt_qn1.le
            (hqk_eq ▸ (hqn_add_one_lt.trans (lt_add_one Q0)).le) hqi_lt_qn1
        exact hEpq'.congr
          (fun i hi => by
            have hpi_lt : p i < Q0 := by
              rcases hi.eq_or_lt with rfl | hlt
              · exact hpk_lt
              · exact (hEpq.shape.left i k hlt le_rfl).trans hpk_lt
            exact (if_pos hpi_lt).symm)
          (fun i hi => by
            by_cases hik : i = k
            · subst hik; simp [q', h, hqk_eq, (lt_add_one Q0).ne']
            · have hqi_lt : q i < Q0 :=
                (heq_below i (lt_of_le_of_ne hi hik)) ▸
                  (hEpq.shape.left i k (lt_of_le_of_ne hi hik) le_rfl).trans hpk_lt
              simp [q', h, hik, hqi_lt])
      · -- `p k = Q0`, `q k = Q0 + 1`, and `p i = q i < Q0` for all `i < k`.
        have hpi_lt : ∀ i < k, p i < Q0 := fun i hi => hpk_eq ▸ hEpq.shape.left i k hi le_rfl
        have hE_pins := E_of_reach_pins (k := k) (z := p)
          (fun i j hij hj => hEpq.shape.left i j hij hj.le)
          (fun i hi => (hM_bound (p i) (inF i hi.le).1 (hpi_lt i hi)).trans hM_lt_qn)
          (jumps_LOmSq (M + 1))
        exact hE_pins.congr
          (fun i hi => by
            rcases hi.eq_or_lt with rfl | hlt
            · simp [h, hpk_eq]
            · simp [h, hlt, hpi_lt i hlt])
          (fun i hi => by
            rcases hi.eq_or_lt with rfl | hlt
            · simp [h, q_next, hqk_eq, (lt_add_one Q0).ne', add_assoc]
            · simp [h, hlt, ← heq_below i hlt, hpi_lt i hlt])
      · -- `p k = q k = Q0 + 1`: reflexive row!
        have hpk_eq : p k = Q0 + 1 := le_antisymm hpk_le (Order.add_one_le_of_lt hpk_gt)
        have heq_all : ∀ i ≤ k, p i = q i := fun i hi => by
          rcases hi.eq_or_lt with rfl | hlt
          · exact hpk_eq.trans hqk_eq.symm
          · exact heq_below i hlt
        exact (refl_row ⟨hsh_h.left, hsh_h.left, fun _ _ => le_rfl⟩).congr
          (fun _ _ => rfl) (fun i hi => congrArg h (heq_all i hi))

/-- **Main Theorem 1:** `L_{ω²}` reaches `W_{ω²} = Q₀ + 2`, refuting `Guard` and `Wall` at `Q₀ + 1`. -/
theorem reach_LOmSq_WOmSq : Reach LOmSq WOmSq :=
  reach_trans reach_LOmSq_Q0 reach_Q0_add_two

theorem not_guard_LOmSq_lt_WOmSq {α : O} (hL : LOmSq ≤ α) (hW : α < WOmSq) : ¬ Guard α α :=
  not_guard_of_reach_lt reach_LOmSq_WOmSq hL hW

theorem not_guard_Q0_add_one : ¬ Guard (Q0 + 1) (Q0 + 1) :=
  not_guard_LOmSq_lt_WOmSq (LOmSq_lt_Q0.le.trans (lt_add_one Q0).le)
    (by rw [WOmSq, show (2 : O) = 1 + 1 by norm_num, ← add_assoc]; exact lt_add_one _)

theorem not_wall_Q0_add_one : ¬ Wall (Q0 + 1) := fun hW => not_guard_Q0_add_one hW.top

/-! ### Section 4: 7-Point Compressed Guard, Exact First Wall `W_{ω²}`, and Periodicity -/

/-- The **7-point** compressed guard set at `W_{ω²} = Q₀ + 2`:
`{L_{ω²}, L_{ω²} + ε₀·ω, L_{ω²} + ε₀·ω + 1, L_{ω²} + ε₀·ω + 2, Q₀, Q₀ + 1, Q₀ + 2}`. -/
noncomputable def ptsWOmSq (i : ℕ) : O :=
  if i = 0 then LOmSq
  else if i = 1 then LOmSq + eps0 * ω
  else if i = 2 then LOmSq + (eps0 * ω + 1)
  else if i = 3 then LOmSq + (eps0 * ω + 2)
  else if i = 4 then Q0
  else if i = 5 then Q0 + 1
  else WOmSq

lemma ptsWOmSq_strict : ∀ i j, i < j → j ≤ 6 → ptsWOmSq i < ptsWOmSq j := by
  have h01 : ptsWOmSq 0 < ptsWOmSq 1 := by
    simp only [ptsWOmSq, ↓reduceIte]
    have hpos : (0 : O) < eps0 * ω := mul_pos eps0_pos Ordinal.omega0_pos
    simpa using add_lt_add_right hpos LOmSq
  have h12 : ptsWOmSq 1 < ptsWOmSq 2 := by
    simp only [ptsWOmSq, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    exact add_lt_add_right (lt_add_one _) LOmSq
  have h23 : ptsWOmSq 2 < ptsWOmSq 3 := by
    simp only [ptsWOmSq, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    exact add_lt_add_right (by rw [add_two_eq]; exact lt_add_one _) LOmSq
  have h34 : ptsWOmSq 3 < ptsWOmSq 4 := by
    simp only [ptsWOmSq, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    have h1 : LOmSq + (eps0 * ω + 2) < LOmSq + deltaLim 0 0 := by
      apply add_lt_add_right
      unfold deltaLim
      have h2om : (2 : O) < ω * ((0 + 1 : ℕ) : O) := by
        simpa using Ordinal.natCast_lt_omega0 2
      exact (add_lt_add_right h2om (eps0 * ω)).trans_le ((lt_add_one _).le.trans le_self_add)
    exact h1.trans (LOmSq_add_deltaLim_lt_Q0 0 0)
  have h45 : ptsWOmSq 4 < ptsWOmSq 5 := by
    simp only [ptsWOmSq, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    exact lt_add_one Q0
  have h56 : ptsWOmSq 5 < ptsWOmSq 6 := by
    simp only [ptsWOmSq, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
    rw [WOmSq, show (2 : O) = 1 + 1 by norm_num, ← add_assoc]; exact lt_add_one _
  have hstep : ∀ i < 6, ptsWOmSq i < ptsWOmSq (i + 1) := fun i hi => by
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with
      rfl | rfl | rfl | rfl | rfl | rfl
    exacts [h01, h12, h23, h34, h45, h56]
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (by omega : i = j ∨ i < j) with rfl | hlt
    · exact hstep i (by omega)
    · exact (ih hlt (by omega)).trans (hstep j (by omega))

noncomputable def VWOmSq : Finset O := (Finset.range 7).image ptsWOmSq

lemma ptsWOmSq_mem (i : ℕ) (hi : i ≤ 6) : ptsWOmSq i ∈ VWOmSq :=
  Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

lemma VWOmSq_le : ∀ z ∈ VWOmSq, z ≤ WOmSq := by
  intro z hz
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
  rw [Finset.mem_range] at hi
  rcases (by omega : i = 6 ∨ i < 6) with rfl | hlt
  · simp [ptsWOmSq]
  · exact (ptsWOmSq_strict i 6 hlt le_rfl).le

/-- **Main Theorem 2 (7-Point Guard Compression at `L_{ω²} = ε₀ · ω^(ω²)`):**
Every `PosMap` on the 7-point set `VWOmSq` simultaneously guards `LOmSq`, `Q0`, `Q0 + 1`, and
`WOmSq = Q0 + 2` by pumping `PumpTower m 0` for all `m : ℕ`. -/
theorem guard_seven_points_WOmSq (g : O → O) (hg : PosMap VWOmSq g) :
    LOmSq ≤ g LOmSq ∧ Q0 ≤ g Q0 ∧ Q0 + 1 ≤ g (Q0 + 1) ∧ WOmSq ≤ g WOmSq := by
  classical
  let a : ℕ → O := fun i => g (ptsWOmSq i)
  have ha_strict : ∀ i j, i < j → j ≤ 6 → a i < a j := fun i j hij hj =>
    hg.mono _ (ptsWOmSq_mem i (by omega)) _ (ptsWOmSq_mem j hj) (ptsWOmSq_strict i j hij hj)
  have hshift : E 1 (fun s => if s = 0 then a 1 else a 2) (fun s => if s = 0 then a 2 else a 3) :=
    (hg.keep 1 (fun s => if s = 0 then ptsWOmSq 1 else ptsWOmSq 2)
      (fun s => if s = 0 then ptsWOmSq 2 else ptsWOmSq 3)
      (shiftRow_L closedUnderD_LOmSq) (fun s hs => by
        rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl
        · exact ⟨ptsWOmSq_mem 1 (by omega), ptsWOmSq_mem 2 (by omega)⟩
        · exact ⟨ptsWOmSq_mem 2 (by omega), ptsWOmSq_mem 3 (by omega)⟩)).congr
      (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [a, ptsWOmSq])
      (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [a, ptsWOmSq])
  have hreach : Reach (a 0) (a 6) :=
    (hg.keep 0 (fun _ => ptsWOmSq 0) (fun _ => ptsWOmSq 6)
      (reach_LOmSq_WOmSq.congr (fun _ _ => by simp [ptsWOmSq]) (fun _ _ => by simp [ptsWOmSq]))
      (fun _ _ => ⟨ptsWOmSq_mem 0 (by omega), ptsWOmSq_mem 6 le_rfl⟩)).congr
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hR45 : Reach (a 4) (a 5) :=
    (hg.keep 0 (fun _ => ptsWOmSq 4) (fun _ => ptsWOmSq 5)
      (reach_Q0_add_one.congr (fun _ _ => by simp [ptsWOmSq]) (fun _ _ => by simp [ptsWOmSq]))
      (fun _ _ => ⟨ptsWOmSq_mem 4 (by omega), ptsWOmSq_mem 5 (by omega)⟩)).congr
      (fun _ _ => rfl) (fun _ _ => rfl)
  have hR46 : Reach (a 4) (a 6) :=
    (hg.keep 0 (fun _ => ptsWOmSq 4) (fun _ => ptsWOmSq 6)
      (reach_Q0_add_two.congr (fun _ _ => by simp [ptsWOmSq]) (fun _ _ => by simp [ptsWOmSq]))
      (fun _ _ => ⟨ptsWOmSq_mem 4 (by omega), ptsWOmSq_mem 6 le_rfl⟩)).congr
      (fun _ _ => rfl) (fun _ _ => rfl)
  -- Iteratively reflect `Reach (a 4) (a 5)` via `Reach (a 4) (a 6)` to build `PumpTower m 0` below `a 4`!
  have hpairs : ∀ m : ℕ, ∃ c : ℕ → O,
      a 3 < c 0 ∧
      (∀ i j, i < j → j ≤ 2 * m + 1 → c i < c j) ∧
      c (2 * m + 1) < a 4 ∧
      ∀ j ≤ m, Reach (c (2 * j)) (c (2 * j + 1)) := by
    intro m
    induction m with
    | zero =>
      let F : Finset O := {a 3, a 4, a 5}
      have hlowF : ∀ z ∈ F, z < a 6 := fun z hz => by
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        exacts [ha_strict 3 6 (by omega) le_rfl, ha_strict 4 6 (by omega) le_rfl,
                ha_strict 5 6 (by omega) le_rfl]
      obtain ⟨f, rf⟩ := hR46.respond F hlowF
      have h3F : a 3 ∈ F := by simp [F]
      have h4F : a 4 ∈ F := by simp [F]
      have h5F : a 5 ∈ F := by simp [F]
      have hf3 : f (a 3) = a 3 := rf.fix (a 3) h3F (ha_strict 3 4 (by omega) (by omega))
      let c : ℕ → O := fun i => if i = 0 then f (a 4) else f (a 5)
      refine ⟨c, ?_, ?_, ?_, ?_⟩
      · simpa [c, hf3] using rf.mono _ h3F _ h4F (ha_strict 3 4 (by omega) (by omega))
      · intro i j hij hj
        have hi0 : i = 0 := by omega
        have hj1 : j = 1 := by omega
        subst hi0; subst hj1
        simpa [c] using rf.mono _ h4F _ h5F (ha_strict 4 5 (by omega) (by omega))
      · simpa [c] using rf.bound (a 5) h5F
      · intro j hj
        obtain rfl : j = 0 := Nat.le_zero.mp hj
        exact (rf.keep 0 (fun _ => a 4) (fun _ => a 5) hR45 (fun _ _ => ⟨h4F, h5F⟩)).congr
          (fun _ _ => by simp [c]) (fun _ _ => by simp [c])
    | succ m ihm =>
      obtain ⟨c, hc0, hc_mono, hc_lt, hc_R⟩ := ihm
      let F : Finset O := {c (2 * m + 1), a 4, a 5}
      have hlowF : ∀ z ∈ F, z < a 6 := fun z hz => by
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        exacts [hc_lt.trans (ha_strict 4 6 (by omega) le_rfl), ha_strict 4 6 (by omega) le_rfl,
                ha_strict 5 6 (by omega) le_rfl]
      obtain ⟨f, rf⟩ := hR46.respond F hlowF
      have hcF : c (2 * m + 1) ∈ F := by simp [F]
      have h4F : a 4 ∈ F := by simp [F]
      have h5F : a 5 ∈ F := by simp [F]
      have hfc : f (c (2 * m + 1)) = c (2 * m + 1) := rf.fix _ hcF hc_lt
      have hlt_new : c (2 * m + 1) < f (a 4) :=
        hfc ▸ rf.mono _ hcF _ h4F hc_lt
      have h45_new : f (a 4) < f (a 5) :=
        rf.mono _ h4F _ h5F (ha_strict 4 5 (by omega) (by omega))
      have hR_new : Reach (f (a 4)) (f (a 5)) :=
        rf.keep 0 (fun _ => a 4) (fun _ => a 5) hR45 (fun _ _ => ⟨h4F, h5F⟩)
      let c' : ℕ → O := fun i =>
        if i ≤ 2 * m + 1 then c i
        else if i = 2 * m + 2 then f (a 4)
        else f (a 5)
      refine ⟨c', by simpa [c'] using hc0, ?_, ?_, ?_⟩
      · intro i j hij hj
        by_cases hj_old : j ≤ 2 * m + 1
        · simp only [c', if_pos (hij.le.trans hj_old), if_pos hj_old]
          exact hc_mono i j hij hj_old
        · by_cases hi_old : i ≤ 2 * m + 1
          · have hle_top : c i ≤ c (2 * m + 1) := by
              rcases hi_old.eq_or_lt with rfl | hlt
              · exact le_rfl
              · exact (hc_mono i (2 * m + 1) hlt le_rfl).le
            simp only [c', if_pos hi_old, if_neg hj_old]
            split_ifs
            · exact hle_top.trans_lt hlt_new
            · exact (hle_top.trans_lt hlt_new).trans h45_new
          · have hi2 : i = 2 * m + 2 := by omega
            have hj3 : j = 2 * m + 3 := by omega
            subst hi2; subst hj3
            simp [c', h45_new]
      · simpa [c', show ¬ (2 * (m + 1) + 1 ≤ 2 * m + 1) by omega,
          show 2 * (m + 1) ≠ 2 * m + 1 by omega] using rf.bound (a 5) h5F
      · intro j hj
        rcases hj.eq_or_lt with rfl | hlt
        · simpa [c', show ¬ (2 * (m + 1) ≤ 2 * m + 1) by omega,
            show 2 * (m + 1) = 2 * m + 2 by omega,
            show ¬ (2 * (m + 1) + 1 ≤ 2 * m + 1) by omega,
            show 2 * (m + 1) + 1 ≠ 2 * m + 2 by omega] using hR_new
        · have hj1 : 2 * j ≤ 2 * m + 1 := by omega
          have hj2 : 2 * j + 1 ≤ 2 * m + 1 := by omega
          simpa [c', if_pos hj1, if_pos hj2] using hc_R j (by omega)
  -- For every `m : ℕ`, build `PumpTower m 0` from `a 0..a 3` and `c 0..c (2*m+1)`.
  have hbuild : ∀ m : ℕ, ∃ b : ℕ → O, b 0 = a 0 ∧ b (4 + 2 * m) < a 4 ∧ PumpTower m 0 b := by
    intro m
    obtain ⟨c, hc0, hc_mono, hc_lt, hc_R⟩ := hpairs m
    let b : ℕ → O := fun i => if i < 4 then a i else c (i - 4)
    have hb_pt : PumpTower m 0 b := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i j hij hj
        by_cases hj4 : j < 4
        · simp only [b, if_pos (hij.trans hj4), if_pos hj4]
          exact ha_strict i j hij (by omega)
        · by_cases hi4 : i < 4
          · simp only [b, if_pos hi4, if_neg hj4]
            have hle3 : a i ≤ a 3 := by
              rcases (by omega : i = 3 ∨ i < 3) with rfl | hlt
              · exact le_rfl
              · exact (ha_strict i 3 hlt (by omega)).le
            have hc0_le : c 0 ≤ c (j - 4) := by
              rcases (Nat.zero_le (j - 4)).eq_or_lt with h0 | hpos
              · rw [← h0]
              · exact (hc_mono 0 (j - 4) hpos (by omega)).le
            exact (hle3.trans_lt hc0).trans_le hc0_le
          · simp only [b, if_neg hi4, if_neg hj4]
            exact hc_mono (i - 4) (j - 4) (by omega) (by omega)
      · exact hshift.congr
          (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [b])
          (fun s hs => by rcases (by omega : s = 0 ∨ s = 1) with rfl | rfl <;> simp [b])
      · have h0_le : a 0 ≤ c (2 * m + 1) := by
          have hc0_le : c 0 ≤ c (2 * m + 1) := (hc_mono 0 (2 * m + 1) (by omega) le_rfl).le
          exact ((ha_strict 0 3 (by omega) (by omega)).trans hc0).le.trans hc0_le
        have htop_le : c (2 * m + 1) ≤ a 6 :=
          (hc_lt.trans (ha_strict 4 6 (by omega) le_rfl)).le
        have hR := Reach.lower hreach h0_le htop_le
        exact hR.congr
          (fun _ _ => by simp [b])
          (fun _ _ => by
            simp [b, show ¬ (5 + 2 * m < 4) by omega, show 5 + 2 * m - 4 = 2 * m + 1 by omega])
      · intro j hj
        exact (hc_R j hj).congr
          (fun _ _ => by simp [b, show ¬ (4 + 2 * j < 4) by omega, show 4 + 2 * j - 4 = 2 * j by omega])
          (fun _ _ => by simp [b, show ¬ (5 + 2 * j < 4) by omega, show 5 + 2 * j - 4 = 2 * j + 1 by omega])
    have hb4 : b (4 + 2 * m) < a 4 := by
      have h1 : b (4 + 2 * m) < b (5 + 2 * m) := hb_pt.strict (4 + 2 * m) (5 + 2 * m) (by omega) (by omega)
      have h2 : b (5 + 2 * m) = c (2 * m + 1) := by
        simp [b, show ¬ (5 + 2 * m < 4) by omega, show 5 + 2 * m - 4 = 2 * m + 1 by omega]
      exact h1.trans (h2 ▸ hc_lt)
    exact ⟨b, by simp [b], hb4, hb_pt⟩
  have hL_le : LOmSq ≤ a 0 := by
    rw [LOmSq]
    refine Ordinal.iSup_le fun m => ?_
    obtain ⟨b, hb0, _, hb_pt⟩ := hbuild m
    rw [← hb0]
    exact (pumpTower_lower m 0 hb_pt).1
  have hQ0_le : Q0 ≤ a 4 := by
    rw [Q0_eq_iSup]
    refine Ordinal.iSup_le fun m => ?_
    obtain ⟨b, hb0, hb4, hb_pt⟩ := hbuild m
    have hge := (hb_pt.above_L closedUnderD_LOmSq (hb0 ▸ hL_le)).1 m le_rfl
    exact hge.1.trans hb4.le
  have hQ1_le : Q0 + 1 ≤ a 5 :=
    Order.add_one_le_of_lt (hQ0_le.trans_lt (ha_strict 4 5 (by omega) (by omega)))
  have hW_le : WOmSq ≤ a 6 := by
    rw [WOmSq, show (2 : O) = 1 + 1 by norm_num, ← add_assoc]
    exact Order.add_one_le_of_lt (hQ1_le.trans_lt (ha_strict 5 6 (by omega) le_rfl))
  exact ⟨by simpa [a, ptsWOmSq] using hL_le,
         by simpa [a, ptsWOmSq] using hQ0_le,
         by simpa [a, ptsWOmSq] using hQ1_le,
         by simpa [a, ptsWOmSq] using hW_le⟩

/-- **Main Theorem 3 (Exact First Wall above `L_{ω²} = ε₀ · ω^(ω²)`):**
`Wall (ε₀ · ω^(ω²) + (ε₀ · ω + ω²) + 2)` holds unconditionally in ZFC. -/
theorem wall_WOmSq : Wall WOmSq where
  top := ⟨VWOmSq, by simpa [ptsWOmSq] using ptsWOmSq_mem 6 le_rfl, VWOmSq_le,
    fun g hg => (guard_seven_points_WOmSq g hg).2.2.2⟩
  still := by
    classical
    intro n x y hE htop i hi hyi
    have hresp : ∀ F : Finset O, (∀ z ∈ F, z < y n) → LOmSq ∈ F →
        ∃ f, Response n x y E E F f ∧ LOmSq ≤ f LOmSq := by
      intro F hlowF _
      let F' := F ∪ VWOmSq
      have hlowF' : ∀ z ∈ F', z < y n := fun z hz => by
        rcases Finset.mem_union.mp hz with hz | hz
        · exact hlowF z hz
        · exact (VWOmSq_le z hz).trans_lt htop
      obtain ⟨f, rf'⟩ := hE.respond F' hlowF'
      have hpm : PosMap VWOmSq f := (posMap_of_response rf').sub Finset.subset_union_right
      have hfl := (guard_seven_points_WOmSq f hpm).1
      have rf : Response n x y E E F f :=
        ⟨fun a ha b hb => rf'.mono a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb),
         fun z hz => rf'.fix z (Finset.mem_union_left _ hz),
         fun j hj hmem => rf'.pin j hj (Finset.mem_union_left _ hmem),
         fun z hz => rf'.bound z (Finset.mem_union_left _ hz),
         fun k' a b hEab inF => rf'.keep k' a b hEab fun s hs =>
           ⟨Finset.mem_union_left _ (inF s hs).1, Finset.mem_union_left _ (inF s hs).2⟩⟩
      exact ⟨f, rf, hfl⟩
    rcases hyi.lt_or_eq with hyi_lt_W | hyi_eq_W
    · have hyi_le_Q1 : y i ≤ Q0 + 1 := Order.le_of_lt_add_one (by
        rwa [WOmSq, show (2 : O) = 1 + 1 by norm_num, ← add_assoc] at hyi_lt_W)
      rcases hyi_le_Q1.lt_or_eq with hyi_lt_Q1 | hyi_eq_Q1
      · have hyi_le_Q0 : y i ≤ Q0 := Order.le_of_lt_add_one hyi_lt_Q1
        rcases hyi_le_Q0.lt_or_eq with hyi_lt_Q0 | hyi_eq_Q0
        · rw [Q0_eq_iSup, Ordinal.lt_iSup_iff] at hyi_lt_Q0
          obtain ⟨m, hm⟩ := hyi_lt_Q0
          have hyi_le_d : y i ≤ LOmSq + deltaLim m 0 :=
            hm.le.trans (by rw [deltaLim_zero]; exact add_le_add_right (lt_add_one _).le LOmSq)
          have hRm : Reach LOmSq (LOmSq + deltaLim m 0) :=
            Reach.lower (reach_LOmSq_add_deltaLim m 0) le_self_add (lt_add_one _).le
          have htop_m : LOmSq + deltaLim m 0 < y n :=
            ((LOmSq_add_deltaLim_lt_Q0 m 0).trans (by
              rw [WOmSq, show (2 : O) = 1 + 1 by norm_num, ← add_assoc]
              exact (lt_add_one Q0).trans (lt_add_one _))).trans htop
          exact E_eq_of_le_deltaLim_of_resp closedUnderD_LOmSq hRm (fun j _ => jumps_LOmSq j)
            hE htop_m hresp hi hyi_le_d
        · obtain ⟨f, rf⟩ := hE.respond VWOmSq (fun z hz => (VWOmSq_le z hz).trans_lt htop)
          have hge := (guard_seven_points_WOmSq f (posMap_of_response rf)).2.1
          have hpin : f Q0 = x i :=
            hyi_eq_Q0 ▸ rf.pin i hi.le (by rw [hyi_eq_Q0]; simpa [ptsWOmSq] using ptsWOmSq_mem 4 (by omega))
          exact le_antisymm (hE.shape.le i hi.le) (hyi_eq_Q0 ▸ hpin ▸ hge)
      · obtain ⟨f, rf⟩ := hE.respond VWOmSq (fun z hz => (VWOmSq_le z hz).trans_lt htop)
        have hge := (guard_seven_points_WOmSq f (posMap_of_response rf)).2.2.1
        have hpin : f (Q0 + 1) = x i :=
          hyi_eq_Q1 ▸ rf.pin i hi.le (by rw [hyi_eq_Q1]; simpa [ptsWOmSq] using ptsWOmSq_mem 5 (by omega))
        exact le_antisymm (hE.shape.le i hi.le) (hyi_eq_Q1 ▸ hpin ▸ hge)
    · obtain ⟨f, rf⟩ := hE.respond VWOmSq (fun z hz => (VWOmSq_le z hz).trans_lt htop)
      have hge := (guard_seven_points_WOmSq f (posMap_of_response rf)).2.2.2
      have hpin : f WOmSq = x i :=
        hyi_eq_W ▸ rf.pin i hi.le (by rw [hyi_eq_W]; simpa [ptsWOmSq] using ptsWOmSq_mem 6 le_rfl)
      exact le_antisymm (hE.shape.le i hi.le) (hyi_eq_W ▸ hpin ▸ hge)

/-- **Main Theorem 4 (Periodicity above `W_{ω²}`):**
For every `n : ℕ` and `r : O`, `Wall (DOmSq * n + r) ↔ Wall r`. -/
theorem wall_DOmSq_mul_add_iff (n : ℕ) (r : O) : Wall (DOmSq * (n : O) + r) ↔ Wall r :=
  wall_mul_add_iff wall_WOmSq n r

#print axioms LOmSq_eq
#print axioms WOmSq_eq
#print axioms closedUnderD_LOmSq
#print axioms reach_LOmSq_Q0
#print axioms reach_Q0_add_one
#print axioms reach_Q0_add_two
#print axioms reach_LOmSq_WOmSq
#print axioms not_guard_LOmSq_lt_WOmSq
#print axioms not_guard_Q0_add_one
#print axioms not_wall_Q0_add_one
#print axioms guard_seven_points_WOmSq
#print axioms wall_WOmSq
#print axioms wall_DOmSq_mul_add_iff

end LogicUnity.CrossRepo.JointPinsClosureOmegaSqCompression
