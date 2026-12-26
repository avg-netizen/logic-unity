-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadOrderThreePlainProof; 147 of 195 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadOrderThreePlainSets
import LogicUnity.CrossRepo.RoadWalls3Law
import LogicUnity.CrossRepo.RoadWalls3LawBelow
import LogicUnity.CrossRepo.RoadWallsAddGap

/-! # RoadOrderThreePlainProof

18 of the 18 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.OrderThree:
`orderThree`.
-/

namespace LogicUnity.OrderThree

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61 LogicUnity.CrossRepo

open RoadWallsAddHat (Ind Frame ACov AMin)

open RnGeneralCoreHierarchy

open RnGeneralCarlsonRecurrence (thetaB lhB kappaB)

open RoadWalls3Levels (lastE lastE_add lastE_zero lastE_le)

set_option autoImplicit false

local notation "R₃" => canon (· ≤ 3) false

local notation "C" => coreBoundN 3

lemma wall_iff {n : ℕ} {plus : Bool} (n1 : 1 ≤ n) (H : Ord) : Wall n plus H ↔ RnSerialCalibration.HardWall (canon (· ≤ n) plus) H :=
  ⟨fun h u hu y hy r => h ⟨u, y, hu, hy, (le_canon le_rfl n1 _ _).2 r⟩, fun h ⟨u, y, hu, hy, r⟩ => h u hu y hy ((le_canon le_rfl n1 _ _).1 r)⟩

/-! ### Walls and values -/

theorem wallsAreValues : WallsAreValues := by
  intro H
  have hR := hQ 3 false
  rw [wall_iff (by decide), RoadWalls3Patterns.hardWall_iff_top hR]
  constructor
  · rintro ⟨U, HU, top, m⟩
    let η := U.orderEmbOfFin rfl
    have mem : ∀ i, η i ∈ U := fun i => U.orderEmbOfFin_mem rfl i
    have sur : ∀ x ∈ U, ∃ i, η i = x := fun x hx => by
      have : x ∈ Set.range η := by rw [Finset.range_orderEmbOfFin]; exact hx
      exact this
    refine ⟨Fin U.card, inferInstance, inferInstance, fun k i j => Le 3 false k (η i) (η j), η, pattern_of_rows false η.strictMono fun _ _ _ _ _ => Iff.rfl,
      ⟨⟨η.strictMono, fun _ _ _ _ _ h => h⟩, fun g hg le => funext fun i => ?_⟩, ?_⟩
    · let G : Ord → Ord := fun x => if h : ∃ i, η i = x then g h.choose else 0
      have hG : ∀ i, G (η i) = g i := fun i => by
        have h : ∃ j, η j = η i := ⟨i, rfl⟩
        simp only [G, dif_pos h]
        rw [η.injective h.choose_spec]
      refine le_antisymm (le i) ((m.2 G ⟨fun x hx y hy l => ?_, fun x hx y hy k k1 k3 r => ?_⟩ (fun x hx => ?_) _ (mem i)).trans_eq (hG i))
      · obtain ⟨i, rfl⟩ := sur x hx
        obtain ⟨j, rfl⟩ := sur y hy
        rw [hG, hG]; exact hg.mono (η.lt_iff_lt.1 l)
      · obtain ⟨i, rfl⟩ := sur x hx
        obtain ⟨j, rfl⟩ := sur y hy
        rw [hG, hG]; exact (le_canon k1 k3 _ _).1 (hg.rel k k1 k3 i j ((le_canon k1 k3 _ _).2 r))
      · obtain ⟨i, rfl⟩ := sur x hx
        rw [hG]; exact le i
    · refine ⟨sur H HU, ?_⟩
      rintro _ ⟨i, rfl⟩; exact top _ (mem i)
  · rintro ⟨ι, _, _, P, f, -, m, ⟨t, rfl⟩, top⟩
    have := Fintype.ofFinite ι
    refine ⟨Finset.univ.image f, by simp, fun x hx => ?_, Walls3OpusCoveringReflection.isCoveringN_id _, fun g hg le x hx => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact top ⟨i, rfl⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      have mem : ∀ i, f i ∈ Finset.univ.image f := fun i => by simp
      exact (congrFun (m.2 (g ∘ f) ⟨fun i j l => hg.1 _ (mem i) _ (mem j) (m.1.mono l), fun k k1 k3 i j r =>
        (le_canon k1 k3 _ _).2 (hg.2 _ (mem i) _ (mem j) k k1 k3 ((le_canon k1 k3 _ _).1 (m.1.rel k k1 k3 i j r)))⟩ fun i => le _ (mem i)) i).ge

/-- The image of a covering is closed, with the same lists of terms. -/
lemma frame_of_covers {ι : Type} [LinearOrder ι] [Fintype ι] {n : ℕ} {tm : ι → List ι} {P : ℕ → ι → ι → Prop} {Q : Rows} {f : ι → Ord}
    (p : RoadWallsAddPat.Pattern n tm P) (c : RoadWallsAddPat.Covers n tm P Q f) : Frame (Finset.univ.image f) f tm := by
  obtain ⟨U, η, F⟩ := RoadWallsAddPat.frame_iff.1 p.toArith
  have c' := (RoadWallsAddPat.covers_iff F).1 c
  exact RoadWallsAddPat.frame_of_cv F c' fun i hi => ⟨pos_iff_ne_zero.2 (c'.ind i hi).1, fun j hj ij => (c'.ind j hj).absorb (c'.mono ij)⟩

/-- A value is the largest point of a least set of ordinals. -/
lemma value_of_valueAdd {n : ℕ} (n2 : 2 ≤ n) {H : Ord} (h : ValueAdd n H) : RoadWallsAddCore.Value (canon (· ≤ n) true) n H := by
  obtain ⟨ι, _, _, tm, P, f, p, m, ⟨t, rfl⟩, top⟩ := h
  have := Fintype.ofFinite ι
  have F := frame_of_covers (p.pat n2) (coversAdd_iff.1 m.1)
  have mem : ∀ i, f i ∈ Finset.univ.image f := fun i => by simp
  refine ⟨Finset.univ.image f, ⟨F.cl, RoadWallsAddCore.cov_id _, fun g hg le x hx => ?_⟩, mem t, fun x hx => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    have c := coversAdd_iff.1 m.1
    exact (congrFun (m.2 (g ∘ f) (coversAdd_iff.2 ⟨fun i j l => hg.mono _ (mem i) _ (mem j) (c.mono l), fun i h => hg.ind _ (mem i) (c.ind i h),
      fun i => (F.cov_eq hg i).symm, fun i j k k1 kn r => hg.row _ (mem i) _ (mem j) k k1 kn (c.row i j k k1 kn r)⟩) fun i => le _ (mem i)) i).ge
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact top ⟨i, rfl⟩

theorem wallsNotValues : WallsNotValues := by
  intro n n3
  obtain ⟨H, h1, ⟨c, hc, l⟩, h2⟩ := RoadWallsAddGap.wall_not_value (hQ n true) n3
  exact ⟨H, (wall_iff (by omega) H).2 h1, ⟨c, covCore_sub ((covCore_add c).2 hc), l⟩, fun h => h2 (value_of_valueAdd (by omega) h)⟩

/-! ### The core -/

theorem gap : Gap := by
  have key : ∀ n, 3 ≤ n → ∃ a b, a < b ∧ a ∉ CovCore n true ∧ b ∈ CovCore n true := fun n n3 => by
    obtain ⟨a, b, ab, ha, hb, -⟩ := RoadWallsAddGap.core_not_initial (hQ n true) n3
    exact ⟨a, b, ab, fun h => ha ((covCore_add a).1 h), (covCore_add b).2 hb⟩
  refine ⟨gap_pure, key, ?_⟩
  rw [coresAgree true]; exact key 3 le_rfl

lemma core_three (a : Ord) : a ∈ Core 3 false ↔ a ∈ sourceCore 3 false R₃ := by
  rw [coresAgree false, (RoadWalls3Values.core_three (hQ 3 false)).1 a]
  exact exists_congr fun U => by rw [covMinimal_pure, and_comm]

theorem coreBound : CoreBound := by
  obtain ⟨-, lt, cof⟩ := RoadWalls3Values.core_three (hQ 3 false)
  refine ⟨C, ⟨fun a ha => (lt a ((core_three a).1 ha)).le, fun b hb => ?_⟩, fun h => (lt _ ((core_three _).1 h)).false, ?_⟩
  · by_contra h
    obtain ⟨a, ha, l⟩ := cof b (not_le.1 h)
    exact (hb ((core_three a).2 ha)).not_gt l
  · have := RoadWalls3Values.core_isLeast_three (hQ 3 false)
    exact ⟨fun y hy => (le_canon le_rfl (by decide) _ _).2 (this.1 y hy), fun κ hκ => this.2 fun y hy => (le_canon le_rfl (by decide) _ _).1 (hκ y hy)⟩

/-! ### The enumeration of the walls and the law -/

lemma enum_lt {Θ Θ' : Ord} {w w' : Ord → Ord} (h : EnumWalls Θ w) (h' : EnumWalls Θ' w') (i : Ord) : i < Θ → i < Θ' ∧ w' i = w i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    have : w i ∈ w' '' Set.Iio Θ' := by rw [h'.2, ← h.2]; exact ⟨i, hi, rfl⟩
    obtain ⟨m, hm, e⟩ := this
    rcases lt_trichotomy m i with l | rfl | l
    · have := (ih m l (l.trans hi)).2
      exact absurd (this.symm.trans e) (h.1 (l.trans hi) hi l).ne
    · exact ⟨hm, e⟩
    · exfalso
      have hi' : i < Θ' := l.trans hm
      have : w' i ∈ w '' Set.Iio Θ := by rw [h.2, ← h'.2]; exact ⟨i, hi', rfl⟩
      obtain ⟨p, hp, e'⟩ := this
      have lt : w p < w i := by rw [e', ← e]; exact h'.1 hi' hm l
      have pi : p < i := (h.1.lt_iff_lt hp hi).1 lt
      have := (ih p pi hp).2
      exact (h'.1 (pi.trans hi') hi' pi).ne (this.trans e')

lemma enum_unique {Θ Θ' : Ord} {w w' : Ord → Ord} (h : EnumWalls Θ w) (h' : EnumWalls Θ' w') : Θ' = Θ ∧ ∀ i < Θ, w' i = w i :=
  ⟨le_antisymm (le_of_forall_lt fun i hi => (enum_lt h' h i hi).1) (le_of_forall_lt fun i hi => (enum_lt h h' i hi).1), fun i hi => (enum_lt h h' i hi).2⟩

lemma theta_eq : thetaB R₃ C = canonicalAnswer 3 := RoadWalls3Values.thetaB_eq (RoadWalls3Values.exact_three (hQ 3 false)) (hQ 3 false) (by decide)

lemma enum_lh : EnumWalls (canonicalAnswer 3) (lhB R₃ C) := by
  rw [← theta_eq]
  refine ⟨fun i _ j hj l => RnGeneralCarlsonRecurrence.lhB_strictMono l hj, Set.ext fun H => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨i, hi, rfl⟩
    exact (wall_iff (by decide) _).2 (RnGeneralCarlsonRecurrence.lhB_wall hi)
  · have hH := (wall_iff (by decide) _).1 h
    refine RnGeneralCarlsonRecurrence.exists_index_of_mem_wallsBelow ⟨?_, hH⟩
    by_contra no
    exact hH C (not_lt.1 no) (H + 1) (lt_add_one H) ((RoadWalls3Values.core_isLeast_three (hQ 3 false)).1 _ ((not_lt.1 no).trans le_self_add))

theorem wallsEnumerated : WallsEnumerated := ⟨_, _, enum_lh, RoadWalls3Law.gamma_below, fun _ _ h => enum_unique enum_lh h⟩

/-- `First` in the notation of the project. -/
lemma first_root (H : Ord) : First H (RnKappaIndex.root (R₃ 1) H) := by
  have e : {u | Le 3 false 1 u H} = {κ | R₃ 1 κ H} := Set.ext fun u => le_canon le_rfl (by decide) u H
  have ne : {κ | R₃ 1 κ H}.Nonempty := ⟨H, RnHardWall.rows_refl_of_allowed (hQ 3 false) one_pos (by decide) H⟩
  unfold First; rw [e]
  exact ⟨csInf_mem ne, fun u hu => csInf_le' hu⟩

lemma first_eq {i κ : Ord} (h : First (lhB R₃ C i) κ) : κ = kappaB R₃ C i := h.unique (first_root _)

lemma lastExp_eq {ζ e : Ord} (h : LastExp ζ e) : e = lastE ζ := by
  rcases h with ⟨rfl, rfl⟩ | ⟨γ, rfl⟩
  exacts [lastE_zero.symm, (lastE_add γ e).symm]

theorem wallLaw : WallLaw := by
  intro Θ w hw
  obtain ⟨rfl, eq⟩ := enum_unique enum_lh hw
  refine ⟨fun γ α κ hi hα hκ => ?_, fun ζ x κ e d p hζ hx hi hκ he hd => ?_, fun i => ?_, fun i hi e => ?_, fun i hi => ?_⟩
  · rw [eq _ hi] at hκ ⊢
    rw [eq _ (hα.trans hi), first_eq hκ]
    exact RoadWalls3Values.sum_law hi
  · obtain rfl := lastExp_eq he
    obtain rfl := lastExp_eq hd
    rw [eq _ hi] at hκ ⊢
    rw [eq _ (((lastE_le ζ).trans_lt hζ).trans hi), eq _ (((lastE_le x).trans_lt hx).trans hi), first_eq hκ]
    exact RoadWalls3Law.law_phi p hζ hx hi
  · rcases RoadWalls3Law.cases_all i with h | h | ⟨ζ, x, h1, h2, h3, h4⟩ | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨ζ, x, h1, h2, h3, h4.symm⟩))
    · exact .inr (.inr (.inr h))
  · have k := RoadWalls3Law.kappa_fixed (hi.trans (HeightStopsSmallMuClosure.gamma0_lt_nativeChainIndex_one R3FirstBound.S2_presents).le) e
    rw [eq _ k.1]
    have := first_root (lhB R₃ C i)
    rwa [show RnKappaIndex.root (R₃ 1) (lhB R₃ C i) = i from k.2] at this
  · rw [eq _ (hi.trans RoadWalls3Law.gamma_below)]
    exact RoadWalls3Law.closed_gamma hi

/-- **All statements of `RoadOrderThreePlain` hold.** -/
theorem orderThree : Results := ⟨leastCopy, minimalExactUnique, occurs, leastCopyAdd, minimalExactUniqueAdd, occursAdd, leastCopySet, sameNotion, coresAgree,
  wallsAreValues, wallsNotValues, gap, coreBound, wallsEnumerated, wallLaw⟩

end LogicUnity.OrderThree
