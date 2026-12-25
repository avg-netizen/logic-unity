import LogicUnity.CrossRepo.DotWalls3EpsilonRoofFiniteDepthExact
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCoreHierarchy RnGeneralKappaRecursion
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw Walls3LaneMin1Source Walls3LocalizedIsoReflection
open RnCarlsonRecurrence (NoRow2Across)
open LogicUnity.CrossRepo.RnKappaIndex (Wall Min1 IsLh)
open scoped Ordinal
variable {R:Rows} {n:ℕ} {L:O}
theorem no_rowTwo_past_cap (B:Base R n L) : ∀ e,0<e → e<L → ¬ R 2 (L*ω) (L*ω+L+e) := by
  intro e
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro e0 eL h
    have N:NoRow2Across R (L*ω+L) e:=by
      intro u hu y uy ye r
      rcases lt_trichotomy u (L*ω) with l|eq|high
      · exact B.cut_top u l y (le_self_add.trans uy.le) r
      · subst u
        obtain ⟨a,rfl⟩:=exists_add_of_le uy.le
        have al:a<e:=(add_lt_add_iff_left _).1 ye
        exact ih a al (by simpa using uy) (al.trans eL) r
      rcases hu.lt_or_eq with l|eq
      · obtain ⟨a,rfl⟩:=exists_add_of_le high.le
        have a0:0<a:=by simpa using high
        have aL:a<L:=(add_lt_add_iff_left _).1 l
        exact Base.after_root_cap_type B a0 aL le_rfl B.n1
          ((rowsN_laws1 B.hR B.n1).between (rowsN_mono B.hR le_rfl (by decide) B.hn r) l.le uy.le)
      · subst u
        exact cap_no_successor B
          ((rowsN_laws1 B.hR B.n1).between (rowsN_mono B.hR le_rfl (by decide) B.hn r) le_self_add (Order.add_one_le_of_lt uy))
    obtain ⟨W, ⟨q, D, ⟨w, sat, wW⟩, least⟩, eW, WL⟩ := B.lim e eL
    let P : (ℕ → O) → Prop := fun v => v (q + 1) < v 0 ∧ SatPos R n q D (fun i => v i.val)
    obtain ⟨χ, χs, χP⟩ := definableN (rows := R) (level := n) (N := q + 1 + 1) (by omega) Set.univ P (by
      intro u _ v _ s
      have lt : ∀ i < q + 1 + 1, ∀ j < q + 1 + 1, (u i < u j ↔ v i < v j) := fun i hi j hj => by
        rw [← not_le, ← not_le, (s j hj i hi).1]
      refine and_congr (lt _ (by omega) _ (by omega)) (and_congr ?_ ?_)
      · exact forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ =>
          lt _ (by omega) _ (by omega)
      · exact forall_congr' fun i => forall_congr' fun j => forall_congr' fun r => imp_congr_right fun _ =>
          (s i (by omega) j (by omega)).2 _ (by omega) (by omega))
    have key := ((B.hR.2 2 (by decide) B.hn _ _).1 h).2 [1, q + 1] le_rfl 0 (.neg χ)
      (by simpa [OriginalProblems.Patterns.Matrix.inScope, Nat.add_comm, Nat.add_left_comm] using χs)
      (fun _ => 0) (fun i hi => absurd hi (Nat.not_lt_zero i))
    rw [sigma_two, sigma_two] at key
    have ev : ∀ (y : Fin (q + 1) → O) (x : Fin 1 → O),
        (OriginalProblems.Patterns.Matrix.neg χ).eval R (· ≤ n) false (push (q + 1) y (push 1 x fun _ => 0)) ↔
          ¬ (x 0 < y 0 ∧ SatPos R n q D y) := by
      intro y x
      refine not_congr ((χP _ trivial).trans ?_)
      have e1 : push (q + 1) y (push 1 x fun _ => 0) (q + 1) = x 0 := by
        rw [push_ge_N _ _ le_rfl, Nat.sub_self, push_lt_N _ _ Nat.one_pos]; rfl
      have e2 : (fun i : Fin (q + 1) => push (q + 1) y (push 1 x fun _ => 0) i.val) = y := by
        funext i; rw [push_lt_N _ _ i.2]
      have e3 : push (q + 1) y (push 1 x fun _ => 0) 0 = y 0 := by rw [push_lt_N _ _ (Nat.succ_pos q)]; rfl
      show _ ∧ _ ↔ _
      rw [e1, e2, e3]
    obtain ⟨x, xM, hx⟩ := key.2 ⟨fun _ => L * ω+L, fun _ => lt_add_of_pos_right _ e0, fun y yM => by
      rw [ev]
      rintro ⟨y0, ysat⟩
      have ge : ∀ i, (L * ω+L) ≤ y i := fun i => y0.le.trans (ysat.1.monotone (Fin.zero_le i))
      have gt : ∀ i, (L * ω+L) < y i := fun i => y0.trans_le (ysat.1.monotone (Fin.zero_le i))
      have ye : ∀ i, (L * ω+L) + (y i - (L * ω+L)) = y i := fun i => Ordinal.add_sub_cancel_of_le (ge i)
      have small : ∀ i, y i - (L * ω+L) < e := fun i => (add_lt_add_iff_left ((L * ω+L))).1 (by rw [ye]; exact yM i)
      have mono : StrictMono fun i => y i - (L * ω+L) := fun i j ij =>
        (add_lt_add_iff_left ((L * ω+L))).1 (by simp only [ye]; exact ysat.1 ij)
      refine (least (fun i => y i - (L * ω+L)) ⟨mono, fun i j r d => ?_⟩).not_gt ((small _).trans eW)
      have rel := ysat.2 i j r d
      have le := rowsN_le B.hR (by omega) rel
      rw [← ye i, ← ye j] at rel
      exact (mainStructuralLemmaN B.hR B.hn e N _ _ ((add_lt_add_iff_left ((L * ω+L))).1 (by simpa [ye] using gt i))
        ((add_le_add_iff_left ((L * ω+L))).1 (by rwa [ye, ye])) (small j).le _ (by omega) (by omega)).1 rel⟩
    obtain ⟨k, hk⟩ := lt_mul_nat (xM 0)
    have wL : ∀ i, 1 + w i < L := fun i =>
      B.one_add_lt (((sat.1.monotone (Fin.le_last i)).trans_eq wW).trans_lt WL)
    refine (ev _ x).1 (hx (fun i => L * (k : O) + (1 + w i)) fun i => B.add_lt_top ((wL i).trans B.L_lt_top)) ⟨?_, ?_, ?_⟩
    · exact hk.trans_le le_self_add
    · exact fun i j ij => (add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 (sat.1 ij))
    · intro i j r d
      have rel := sat.2 i j r d
      have le := rowsN_le B.hR (by omega) rel
      exact (B.up k (zero_lt_one.trans_le le_self_add) ((add_le_add_iff_left _).2 le) (by omega) (by omega)).2
        ((hardWall_shiftN B.hR B.hn B.wall_one le (by omega) (by omega)).2 rel)


theorem no_rowTwo_across_cap (B:Base R n L):NoRow2Across R (L*ω+L) L:=by
  intro u hu y uy ye r
  rcases lt_trichotomy u (L*ω) with l|eq|high
  · exact B.cut_top u l y (le_self_add.trans uy.le) r
  · subst u
    obtain ⟨a,rfl⟩:=exists_add_of_le uy.le
    exact no_rowTwo_past_cap B a (by simpa using uy) ((add_lt_add_iff_left _).1 ye) r
  rcases hu.lt_or_eq with l|eq
  · obtain ⟨a,rfl⟩:=exists_add_of_le high.le
    have a0:0<a:=by simpa using high
    have aL:a<L:=(add_lt_add_iff_left _).1 l
    exact Base.after_root_cap_type B a0 aL le_rfl B.n1
      ((rowsN_laws1 B.hR B.n1).between (rowsN_mono B.hR le_rfl (by decide) B.hn r) l.le uy.le)
  · subst u
    exact cap_no_successor B
      ((rowsN_laws1 B.hR B.n1).between (rowsN_mono B.hR le_rfl (by decide) B.hn r) le_self_add (Order.add_one_le_of_lt uy))

/-- The entire initial segment through L occurs again just AFTER
the first cap. For positive offsets this is Carlson's shift lemma;
at offset zero the cap and zero both have no proper row-one edge. -/
theorem postcap_shift (B:Base R n L) {a b:O} (ab:a≤b) (bL:b≤L)
    {j:ℕ} (j1:1≤j) (jn:j≤n):
    R j (L*ω+L+a) (L*ω+L+b) ↔ R j a b := by
  rcases eq_zero_or_pos a with rfl|a0
  · rcases eq_zero_or_pos b with rfl|b0
    · exact iff_of_true (rowsN_refl B.hR jn _) (rowsN_refl B.hR jn _)
    have no:¬R j (L*ω+L+0) (L*ω+L+b):=fun T=>cap_no_successor B
      ((rowsN_laws1 B.hR B.n1).between (rowsN_mono B.hR le_rfl j1 jn (by simpa using T))
        le_self_add (Order.add_one_le_of_lt (lt_add_of_pos_right _ b0)))
    have no0:¬R j 0 b:=fun T=>(strict_row_source_isLimit B.hR (j:=j) (by omega) jn b0 T).bot_lt.false
    exact iff_of_false no no0
  exact mainStructuralLemmaN B.hR B.hn L (no_rowTwo_across_cap B) a b a0 ab bL j j1 jn

#print axioms no_rowTwo_past_cap
#print axioms postcap_shift
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
