-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadOrderThreePlainSets; 281 of 357 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadOrderThreePlainBase
import LogicUnity.CrossRepo.RoadStrength
import LogicUnity.CrossRepo.RoadWalls3CoreGap
import LogicUnity.CrossRepo.RoadWallsAddPatOccurs

/-! # RoadOrderThreePlainSets

31 of the 31 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.OrderThree:
`hQ`, `pattern_of_rows`, `PatternAdd.pat`, `coversAdd_iff`, `leastCopy`, `minimalExactUnique`, `occurs`,
`leastCopyAdd`, `minimalExactUniqueAdd`, `closed_iff`, `occursAdd`, `covMinimal_pure`, `leastCopySet`,
`isominimal_iff`, `sameNotion`, `coresAgree`, `covCore_add`, `covCore_sub`, `gap_pure`.
-/

namespace LogicUnity.OrderThree

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61 LogicUnity.CrossRepo

open RoadWallsAddHat (Ind Frame ACov AMin)

set_option autoImplicit false

local notation "Q" => fun n plus => canon (· ≤ n) plus

lemma hQ (n : ℕ) (plus : Bool) : presents (· ≤ n) plus (canon (· ≤ n) plus) := presents_canon _ _

section Pat

variable {ι : Type} [LinearOrder ι] {P : ℕ → ι → ι → Prop} {n : ℕ} {tm : ι → List ι} {f g : ι → Ord}

/-- Coherence with the weaker premise x ≤ y. -/
lemma Pattern.resp (h : Pattern n P) : ∀ {k : ℕ}, 1 ≤ k → k + 1 ≤ n → ∀ {x y z : ι}, x ≤ y → P (k + 1) x z → P k y z → P (k + 1) x y := by
  intro k k1
  induction k, k1 using Nat.le_induction with
  | base => exact fun kn x y z a b c => h.respects 1 le_rfl kn x y z (h.respects_le (by omega) x y z a (h.sub_le (by omega) _ _ c) (h.sub 1 le_rfl kn _ _ b)) c b
  | succ k k1 ih =>
    intro kn x y z a b c
    exact h.respects (k + 1) (by omega) kn x y z (ih (by omega) a (h.sub (k + 1) (by omega) kn _ _ b) (h.sub k k1 (by omega) _ _ c)) c b

lemma Pattern.laws (h : Pattern 3 P) : RoadWalls3Patterns.Laws P where
  le := fun r => h.sub_le (by decide) _ _ r
  bet := fun a b r => h.respects_le (by decide) _ _ _ a b r
  resp := fun k1 k3 _ _ _ a b c => h.resp k1 k3 a b c

lemma Pattern.row3 (h : Pattern 3 P) : RoadWalls3Patterns.Row3 P where
  refl := fun k1 k3 x => h.refl _ k1 k3 x
  tr := fun k1 k3 _ _ _ a b => h.trans _ k1 k3 _ _ _ a b
  dn {k l} k1 kl := by
    induction l, kl using Nat.le_induction with
    | base => exact fun _ _ _ h => h
    | succ l kl ih => exact fun l3 _ _ r => ih (by omega) (h.sub l (by omega) l3 _ _ r)

lemma covers_iff_cov : Covers 3 P f ↔ RoadWalls3Patterns.Cov P (canon (· ≤ 3) false) f :=
  ⟨fun c => ⟨c.mono, fun i j k k1 k3 r => (le_canon k1 k3 _ _).1 (c.rel k k1 k3 i j r)⟩, fun c => ⟨c.1, fun k k1 k3 i j r => (le_canon k1 k3 _ _).2 (c.2 i j k k1 k3 r)⟩⟩

/-- The relations of a finite set of ordinals form a pattern, in both languages. -/
lemma pattern_of_rows (plus : Bool) (hf : StrictMono f) (e : ∀ k, 1 ≤ k → k ≤ n → ∀ x y, Le n plus k (f x) (f y) ↔ P k x y) : Pattern n P := by
  have hR := hQ n plus
  have e' : ∀ k, 1 ≤ k → k ≤ n → ∀ x y, P k x y ↔ canon (· ≤ n) plus k (f x) (f y) := fun k k1 kn x y => (e k k1 kn x y).symm.trans (le_canon k1 kn _ _)
  refine ⟨fun k k1 kn x => (e' k k1 kn _ _).2 (RnHardWall.rows_refl_of_allowed hR k1 kn _), fun k k1 kn x y z a b => ?_, fun n1 x y a => ?_,
    fun k k1 kn x y a => ?_, fun n1 x y z a b c => ?_, fun k k1 kn x y z a b c => ?_⟩
  · exact (e' k k1 kn _ _).2 (presented_row_trans hR kn ((e' k k1 kn _ _).1 a) ((e' k k1 kn _ _).1 b))
  · exact hf.le_iff_le.1 (presented_row_le hR n1 ((e' 1 le_rfl n1 _ _).1 a))
  · exact (e' k k1 (by omega) _ _).2 (presented_row_down hR (show k ≤ n by omega) kn (Nat.le_succ k) ((e' _ (by omega) kn _ _).1 a))
  · exact (e' 1 le_rfl n1 _ _).2 (rowOne_between hR n1 (hf.monotone a) (hf.monotone b) ((e' 1 le_rfl n1 _ _).1 c))
  · have a' := presented_row_le hR (show k ≤ n by omega) ((e' k k1 (by omega) _ _).1 a)
    exact (e' _ (by omega) kn _ _).2 (R3FirstLaws.row_succ_respects hR k1 (show k ≤ n by omega) kn a' ((e' _ (by omega) kn _ _).1 c) ((e' k k1 (by omega) _ _).1 b))

omit [LinearOrder ι] in
/-- A least covering is the only minimal one. -/
lemma unique_of_least {C : (ι → Ord) → Prop} (hf : C f) (le : ∀ g, C g → ∀ x, f x ≤ g x) (hg : IsMinimal C g) : f = g := hg.2 f hf (le g hg.1)

lemma indec_iff (x : Ord) : Indec x ↔ Ind x := and_congr_right fun _ => isPrincipal_add_iff_add_lt_ne_self.symm

lemma PatternAdd.pat (h : PatternAdd n tm P) (n2 : 2 ≤ n) : RoadWallsAddPat.Pattern n tm P where
  ent := h.terms
  srt := h.sorted
  lex := h.lex
  cl := h.closed
  refl := fun k1 kn x => h.refl _ k1 kn x
  tr := fun k1 kn _ _ _ a b => h.trans _ k1 kn _ _ _ a b
  dn := fun k1 kn _ _ a => h.sub _ k1 kn _ _ a
  le := fun a => h.sub_le (by omega) _ _ a
  bet := fun a b c => h.respects_le (by omega) _ _ _ a b c
  resp := fun k1 kn _ _ _ a b c => h.toPattern.resp k1 kn a b c
  src := fun a l => h.source (by omega) _ _ a l
  trg := fun a l => h.target n2 _ _ a l

lemma coversAdd_iff : CoversAdd n tm P f ↔ RoadWallsAddPat.Covers n tm P (canon (· ≤ n) true) f :=
  ⟨fun c => ⟨c.mono, fun i h => (indec_iff _).1 (c.ind i h), fun i => (c.sum i).symm, fun i j k k1 kn r => (le_canon k1 kn _ _).1 (c.rel k k1 kn i j r)⟩,
    fun c => ⟨⟨fun i h => (indec_iff _).2 (c.ind i h), fun i => (c.sum i).symm⟩, c.mono, fun k k1 kn i j r => (le_canon k1 kn _ _).2 (c.row i j k k1 kn r)⟩⟩

end Pat

/-! ### Patterns -/

theorem leastCopy : LeastCopy := by
  intro ι _ _ P h
  have := Fintype.ofFinite ι
  have hR := hQ 3 false
  have := h.row3
  have := RoadWalls3Patterns.row3_of_presents hR
  obtain ⟨e, e1, e2⟩ := RoadStrength.exists_chain hR
  have g0 : RoadWalls3Patterns.Cov P (canon (· ≤ 3) false) fun t => e (RoadWallsAddPat.rk t) := by
    refine ⟨fun i j ij => e1 (RoadWallsAddPat.rk_lt ij), fun i j k k1 k3 r => ?_⟩
    rcases (h.laws.le (RoadWalls3Patterns.Row3.dn le_rfl k1 k3 r)).eq_or_lt with rfl | l
    · exact RnHardWall.rows_refl_of_allowed hR k1 k3 _
    · exact e2 k k1 k3 _ _ (RoadWallsAddPat.rk_lt l)
  obtain ⟨f, hf, le⟩ := RoadWalls3Unique.least h.laws hR le_rfl g0
  have m : RoadWalls3Patterns.Min P (canon (· ≤ 3) false) f := ⟨hf, fun g hg _ => le g hg⟩
  exact ⟨f, ⟨hf.1, fun k k1 k3 x y => (le_canon k1 k3 _ _).trans (RoadWalls3Patterns.min_exact h.laws hR m k1 k3)⟩, fun g hg => le g (covers_iff_cov.1 hg)⟩

theorem minimalExactUnique : MinimalExactUnique := by
  intro ι _ _ P h f hf
  obtain ⟨e, he, le⟩ := leastCopy ι P h
  have he' : Covers 3 P e := ⟨he.mono, fun k k1 k3 x y r => (he.rel k k1 k3 x y).2 r⟩
  obtain rfl := unique_of_least he' le hf
  exact ⟨he, fun g hg => (unique_of_least he' le hg).symm⟩

theorem occurs : Occurs := fun ι _ _ P => ⟨fun h => let ⟨f, hf, _⟩ := leastCopy ι P h; ⟨f, hf⟩, fun ⟨_, hf⟩ => pattern_of_rows false hf.mono hf.rel⟩

theorem leastCopyAdd : LeastCopyAdd := by
  intro n hn ι _ _ tm P h
  have := Fintype.ofFinite ι
  obtain ⟨f, F, ex, -, le⟩ := RoadWallsAddPat.occurs (hQ n true) (by omega) (by omega) (h.pat (by omega))
  exact ⟨f, ⟨⟨fun x hx => (indec_iff _).2 ((RoadWallsAddPat.ind_iff F x).2 hx), fun x => (F.sum x).symm⟩, F.inc, fun k k1 kn x y => (le_canon k1 kn _ _).trans (ex x y k k1 kn)⟩,
    fun g hg => le g (coversAdd_iff.1 hg)⟩

theorem minimalExactUniqueAdd : MinimalExactUniqueAdd := by
  intro n hn ι _ _ tm P h f hf
  obtain ⟨e, he, le⟩ := leastCopyAdd n hn ι tm P h
  have he' : CoversAdd n tm P e := ⟨he.toKeepsSums, he.mono, fun k k1 k3 x y r => (he.rel k k1 k3 x y).2 r⟩
  obtain rfl := unique_of_least he' le hf
  exact ⟨he, fun g hg => (unique_of_least he' le hg).symm⟩

lemma closed_iff (U : Finset Ord) : Closed true U ↔ AddClosed (U : Set Ord) := ⟨fun h => h rfl, fun h _ => h⟩

theorem occursAdd : OccursAdd := by
  intro n hn ι _ _ tm P
  constructor
  · intro h
    obtain ⟨f, F, ex, -, le⟩ := RoadWallsAddPat.occurs (hQ n true) (by omega) (by omega) (h.pat (by omega))
    exact ⟨f, ⟨⟨fun x hx => (indec_iff _).2 ((RoadWallsAddPat.ind_iff F x).2 hx), fun x => (F.sum x).symm⟩, F.inc, fun k k1 kn x y => (le_canon k1 kn _ _).trans (ex x y k k1 kn)⟩,
      fun x t ht => (indec_iff _).2 (F.ind x t ht), (closed_iff _).2 F.cl, F.srt⟩
  · rintro ⟨f, hf, h1, h2, h3⟩
    have F : Frame (Finset.univ.image f) f tm := ⟨hf.mono, fun x => by simp, (closed_iff _).1 h2, fun x t ht => (indec_iff _).1 (h1 x t ht), h3, fun x => (hf.sum x).symm⟩
    have p := RoadWallsAddPat.pattern_of_frame (P := P) (hQ n true) (by omega) F fun i j k k1 kn => (le_canon k1 kn _ _).symm.trans (hf.rel k k1 kn i j)
    exact ⟨pattern_of_rows true hf.mono hf.rel, ⟨p.ent, p.srt, p.lex, p.cl⟩, fun _ _ _ r l => p.src r l, fun _ _ _ r l => p.trg r l⟩

/-! ### Finite sets of ordinals -/

section Sets

variable {n : ℕ} {plus : Bool} {U V : Finset Ord} {f g : Ord → Ord}

lemma SetCopies.covers (h : SetCopies n plus U f) : SetCovers n plus U f := ⟨h.toSetMap, fun x hx y hy k k1 kn => (h.rel x hx y hy k k1 kn).1⟩

lemma setCovers_pure : SetCovers n false U f ↔ Walls3IsominimalCore.IsCoveringN (canon (· ≤ n) false) n U f :=
  ⟨fun c => ⟨c.mono, fun x hx y hy k k1 kn r => (le_canon k1 kn _ _).1 (c.rel x hx y hy k k1 kn ((le_canon k1 kn _ _).2 r))⟩,
    fun c => ⟨⟨c.1, fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim⟩,
      fun x hx y hy k k1 kn r => (le_canon k1 kn _ _).2 (c.2 x hx y hy k k1 kn ((le_canon k1 kn _ _).1 r))⟩⟩

lemma setCovers_add (hU : Closed true U) : SetCovers n true U f ↔ ACov (canon (· ≤ n) true) n U f := by
  constructor
  · intro c
    have back : ∀ x ∈ U, ∀ y ∈ U, f x < f y → x < y := fun x hx y hy l => by
      rcases lt_trichotomy x y with h | rfl | h
      · exact h
      · exact l.false.elim
      · exact (c.mono y hy x hx h).not_gt l |>.elim
    refine ⟨c.mono, fun h0 => ?_, fun x hx y hy z hz => (c.sums rfl x hx y hy z hz).1, fun x hx ix => ?_, fun x hx y hy k k1 kn r =>
      (le_canon k1 kn _ _).1 (c.rel x hx y hy k k1 kn ((le_canon k1 kn _ _).2 r))⟩
    · have := (c.sums rfl 0 h0 0 h0 0 h0).1 (add_zero 0)
      exact add_left_cancel (this.trans (add_zero _).symm)
    · rw [← indec_iff] at ix ⊢
      refine ⟨fun h0 => ix.1 ?_, fun a la b lb e => ?_⟩
      · exact add_left_cancel (((c.sums rfl x hx x hx x hx).2 (by rw [h0, add_zero])).trans (add_zero _).symm)
      · obtain ⟨a, ha, b, hb, la, lb, e⟩ := c.closed rfl _ (Finset.mem_image_of_mem f hx) ⟨a, b, la, lb, e⟩
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ha
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hb
        exact ix.2 u (back u hu x hx la) v (back v hv x hx lb) ((c.sums rfl u hu v hv x hx).2 e)
  · intro c
    have hU' := (closed_iff _).1 hU
    refine ⟨⟨c.mono, fun _ x hx y hy z hz => (RoadWallsAddCore.add_iff hU' c hx hy hz).symm, (closed_iff _).2 ?_⟩, fun x hx y hy k k1 kn r =>
      (le_canon k1 kn _ _).2 (c.row x hx y hy k k1 kn ((le_canon k1 kn _ _).1 r))⟩
    rintro z hz d
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
    have h0 : x ≠ 0 := fun h => by
      obtain ⟨a, _, l, -⟩ := d
      rw [h, c.zero (h ▸ hx)] at l; exact absurd l not_lt_zero
    have ni : ¬ Ind x := fun hi => by
      obtain ⟨a, b, l1, l2, e⟩ := d
      exact RoadWallsAddCore.Ind.not_split (c.ind x hx hi) l1 l2 e
    obtain ⟨a, ha, b, hb, l1, l2, e⟩ := hU' x hx (RoadWallsAddCore.split h0 ni)
    exact ⟨_, Finset.mem_image_of_mem f ha, _, Finset.mem_image_of_mem f hb, c.mono a ha x hx l1, c.mono b hb x hx l2, c.add a ha b hb x hx e⟩

lemma CovMinimal.iso (h : CovMinimal n plus U) : Isominimal n plus U := ⟨h.1, fun f hf => h.2 f hf.covers⟩

lemma covMinimal_add : CovMinimal n true U ↔ RoadWallsAddCore.MinSet (canon (· ≤ n) true) n U := by
  constructor
  · exact fun h => ⟨(closed_iff _).1 h.1, RoadWallsAddCore.cov_id _, fun g c le x hx => (h.2 g ((setCovers_add h.1).2 c) le x hx).ge⟩
  · exact fun h => ⟨(closed_iff _).2 h.1, fun f c le x hx => h.fix ((setCovers_add ((closed_iff _).2 h.1)).1 c) le x hx⟩

lemma covMinimal_pure : CovMinimal n false U ↔ Walls3CoverRepair.Minimal (canon (· ≤ n) false) n U id := by
  constructor
  · exact fun h => ⟨Walls3OpusCoveringReflection.isCoveringN_id U, fun g c le x hx => (h.2 g (setCovers_pure.2 c) le x hx).ge⟩
  · exact fun h => ⟨fun h => (Bool.false_ne_true h).elim, fun f c le x hx => le_antisymm (le x hx) (h.2 f (setCovers_pure.1 c) le x hx)⟩

theorem leastCopySet : LeastCopySet := by
  intro n plus hn U hU
  cases plus with
  | true =>
    have n2 : 2 ≤ n := by omega
    have n3 : n ≤ 3 := by omega
    obtain ⟨u, cu, le, -, ex, sm⟩ := RoadWallsAddUnique.isoCopy_add (hQ n true) n2 n3 ((closed_iff _).1 hU)
    have c := (setCovers_add hU).2 cu
    exact ⟨u, ⟨c.toSetMap, fun x hx y hy k k1 kn => (le_canon k1 kn _ _).trans ((ex x hx y hy k k1 kn).symm.trans (le_canon k1 kn _ _).symm)⟩,
      (covMinimal_add.2 (RoadWallsAddCore.image_minSet ((closed_iff _).1 hU) ⟨cu, fun g hg _ => le g hg⟩)).iso, fun g hg => le g ((setCovers_add hU).1 hg)⟩
  | false =>
    obtain rfl : n = 3 := by rcases hn with h | ⟨-, h⟩; exacts [h, (Bool.false_ne_true h).elim]
    obtain ⟨u, cu, le⟩ := RoadWalls3Unique.least_three (hQ 3 false) U
    have ex := RoadWalls3Values.exact_three (hQ 3 false) U u ⟨cu, fun g hg _ => le g hg⟩
    have c := setCovers_pure.2 cu
    refine ⟨u, ⟨c.toSetMap, fun x hx y hy k k1 kn => (le_canon k1 kn _ _).trans ((ex.2 x hx y hy k k1 kn).symm.trans (le_canon k1 kn _ _).symm)⟩,
      (covMinimal_pure.2 ⟨Walls3OpusCoveringReflection.isCoveringN_id _, fun g hg _ z hz => ?_⟩).iso, fun g hg => le g (setCovers_pure.1 hg)⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact le (g ∘ u) (Walls3OpusCoveringReflection.covering_comp cu hg) x hx

lemma isominimal_iff (hn : n = 3 ∨ (n = 2 ∧ plus = true)) : Isominimal n plus U ↔ CovMinimal n plus U := by
  refine ⟨fun h => ⟨h.1, fun g hg le x hx => ?_⟩, CovMinimal.iso⟩
  obtain ⟨f, hf, -, lf⟩ := leastCopySet n plus hn U h.1
  have idc : SetCovers n plus U id := ⟨⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ => Iff.rfl, by simpa using h.1⟩, fun _ _ _ _ _ _ _ h => h⟩
  exact le_antisymm (le x hx) ((h.2 f hf (lf id idc) x hx).symm.trans_le (lf g hg x hx))

theorem sameNotion : SameNotion := by
  refine fun n plus hn U => ⟨fun h => ⟨h.1, fun g hg x hx => ?_⟩, fun h => ⟨h.1, fun f hf le x hx => le_antisymm (le x hx) (h.2 f hf x hx)⟩⟩
  obtain ⟨f, hf, -, lf⟩ := leastCopySet n plus hn U h.1
  have idc : SetCovers n plus U id := ⟨⟨fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ => Iff.rfl, by simpa using h.1⟩, fun _ _ _ _ _ _ _ h => h⟩
  exact (h.2 f hf (lf id idc) x hx).symm.trans_le (lf g hg.covers x hx)

theorem coresAgree : CoresAgree := fun _ => Set.ext fun _ => exists_congr fun _ => and_congr_left fun _ => isominimal_iff (.inl rfl)

lemma covCore_add (a : Ord) : a ∈ CovCore n true ↔ RoadWallsAddCore.Core (canon (· ≤ n) true) n a := exists_congr fun _ => and_congr_left fun _ => covMinimal_add

lemma covCore_sub : CovCore n plus ⊆ Core n plus := fun _ ⟨U, h, ha⟩ => ⟨U, h.iso, ha⟩

end Sets

/-! ### The gap -/

/-- If x ≤ₗ a and x ≤ₗ y for x arbitrarily close to a, then a ≤ₗ y. -/
lemma le_of_cofinal {n : ℕ} {plus : Bool} {l : ℕ} {a y : Ord} (a0 : 0 < a) (ay : a ≤ y) (h : ∀ q < a, ∃ x, q < x ∧ x < a ∧ Le n plus l x a ∧ Le n plus l x y) :
    Le n plus l a y := by
  refine (le_iff ..).2 ⟨ay, fun m φ hφ v => ?_⟩
  obtain ⟨q, qa, hq⟩ : ∃ q < a, ∀ i, (v i).1 ≤ q := by
    rcases isEmpty_or_nonempty (Fin m) with e | e
    · exact ⟨0, a0, fun i => e.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_max fun i => (v i).1
      exact ⟨_, (v i).2, hi⟩
  obtain ⟨x, qx, xa, h1, h2⟩ := h q qa
  obtain ⟨l1, E1⟩ := (le_iff ..).1 h1
  obtain ⟨l2, E2⟩ := (le_iff ..).1 h2
  let u : Fin m → Set.Iio x := fun i => ⟨(v i).1, (hq i).trans_lt qx⟩
  exact (E1 m φ hφ u).symm.trans (E2 m φ hφ u)

/-- **The pure core has a gap for every order n ≥ 3**, also if it is defined by isomorphisms: a limit of its ≤₂-predecessors below all ≤₃-pairs can be moved
down so that all relations to a given finite set stay the same. -/
theorem gap_pure (n : ℕ) (n3 : 3 ≤ n) : ∃ a b, a < b ∧ a ∉ Core n false ∧ b ∈ Core n false ∧ b ∈ LeastCore n false := by
  have hR := hQ n false
  obtain ⟨a, b, ab, na, ⟨V, bV, iV⟩, lim, -, src⟩ := RoadWalls3CoreGap.core_not_initial hR n3
  refine ⟨a, b, ab, ?_, covCore_sub ⟨V, covMinimal_pure.2 ⟨Walls3OpusCoveringReflection.isCoveringN_id V, fun g hg _ => iV g hg⟩, bV⟩,
    V, ⟨fun h => (Bool.false_ne_true h).elim, fun g hg x hx => iV g (setCovers_pure.1 hg.covers) x hx⟩, bV⟩
  rintro ⟨U, iU, aU⟩
  have n1 : 1 ≤ n := by omega
  have n2 : 2 ≤ n := by omega
  have c : ∀ {k : ℕ}, 1 ≤ k → k ≤ n → ∀ {x y : Ord}, Le n false k x y ↔ canon (· ≤ n) false k x y := fun {_} k1 kn {x y} => le_canon k1 kn x y
  have a0 : 0 < a := pos_iff_ne_zero.2 fun h => na ⟨{a}, by simp, fun f _ x hx => by rw [Finset.mem_singleton.1 hx, h]; exact zero_le⟩
  have no3 : ∀ {k : ℕ}, 3 ≤ k → k ≤ n → ∀ {x y : Ord}, x < b → x < y → ¬ Le n false k x y := fun {_} k3 kn {x y} xb xy r =>
    src x xb y xy (presented_row_down hR n3 kn k3 ((c (by omega) kn).1 r))
  have tr : ∀ {k : ℕ}, 1 ≤ k → k ≤ n → ∀ {x y z : Ord}, Le n false k x y → Le n false k y z → Le n false k x z := fun {_} k1 kn {x y z} r s =>
    (c k1 kn).2 (presented_row_trans hR kn ((c k1 kn).1 r) ((c k1 kn).1 s))
  have refl : ∀ {k : ℕ}, 1 ≤ k → k ≤ n → ∀ x : Ord, Le n false k x x := fun k1 kn x => (c k1 kn).2 (RnHardWall.rows_refl_of_allowed hR k1 kn _)
  have le : ∀ {k : ℕ} {x y : Ord}, Le n false k x y → x ≤ y := fun r => ((le_iff ..).1 r).choose
  have dn : ∀ {x y : Ord}, Le n false 2 x y → Le n false 1 x y := fun r => (c le_rfl n1).2 (presented_row_down hR n1 n2 one_le_two ((c one_le_two n2).1 r))
  -- a bound below a for one point y
  have bd : ∀ (k : ℕ) (y : Ord), ∃ q < a, ∀ x, q < x → x < a → Le n false 2 x a → k = 1 ∨ k = 2 → a ≤ y → Le n false k x y → Le n false k a y := by
    intro k y
    by_contra no
    push Not at no
    obtain ⟨-, -, -, -, k2, ay, -, na⟩ := no 0 a0
    refine na (le_of_cofinal a0 ay fun q hq => ?_)
    obtain ⟨x, h1, h2, h3, -, -, h4, -⟩ := no q hq
    refine ⟨x, h1, h2, ?_, h4⟩
    rcases k2 with rfl | rfl
    exacts [dn h3, h3]
  choose q qa hq using bd
  obtain ⟨m, ma, hm⟩ : ∃ m < a, ∀ x ∈ U, (x < a → x ≤ m) ∧ q 1 x ≤ m ∧ q 2 x ≤ m := by
    let F : Ord → Ord := fun x => max (if x < a then x else 0) (max (q 1 x) (q 2 x))
    have Fa : ∀ x, F x < a := fun x => max_lt (by split_ifs with h; exacts [h, a0]) (max_lt (qa 1 x) (qa 2 x))
    obtain ⟨u, hu, h⟩ := Finset.exists_max_image U F ⟨a, aU⟩
    refine ⟨F u, Fa u, fun x hx => ⟨fun xa => ?_, ?_, ?_⟩⟩
    · have := (le_max_left _ _).trans (h x hx)
      rwa [if_pos xa] at this
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (h x hx)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (h x hx)
  obtain ⟨z, mz, za, r⟩ := lim m ma
  have r2 : Le n false 2 z a := (c one_le_two n2).2 r
  have up : ∀ y ∈ U, a ≤ y → ∀ k, k = 1 ∨ k = 2 → (Le n false k z y ↔ Le n false k a y) := by
    intro y hy ay k hk
    refine ⟨hq k y z ?_ za r2 hk ay, fun h => ?_⟩
    · rcases hk with rfl | rfl
      exacts [(hm y hy).2.1.trans_lt mz, (hm y hy).2.2.trans_lt mz]
    · rcases hk with rfl | rfl
      exacts [tr le_rfl n1 (dn r2) h, tr one_le_two n2 r2 h]
  let G : Ord → Ord := fun x => if x = a then z else x
  have Ga : G a = z := if_pos rfl
  have Gn : ∀ {x}, x ≠ a → G x = x := fun h => if_neg h
  have low : ∀ x ∈ U, x < a → x < z := fun x hx xa => ((hm x hx).1 xa).trans_lt mz
  have cp : SetCopies n false U G := by
    refine ⟨⟨fun x hx y hy xy => ?_, fun h => (Bool.false_ne_true h).elim, fun h => (Bool.false_ne_true h).elim⟩, fun x hx y hy k k1 kn => ?_⟩
    · by_cases ex : x = a
      · subst ex; rw [Ga, Gn xy.ne']; exact za.trans xy
      by_cases ey : y = a
      · subst ey; rw [Ga, Gn ex]; exact low x hx xy
      · rw [Gn ex, Gn ey]; exact xy
    · by_cases ex : x = a
      · subst ex
        by_cases ey : y = x
        · subst ey; exact iff_of_true (refl k1 kn _) (refl k1 kn _)
        rw [Ga, Gn ey]
        rcases lt_or_gt_of_ne ey with l | l
        · exact iff_of_false (fun h => (le h).not_gt l) fun h => (le h).not_gt (low y hy l)
        by_cases k3 : 3 ≤ k
        · exact iff_of_false (no3 k3 kn ab l) (no3 k3 kn (za.trans ab) (za.trans l))
        · exact (up y hy l.le k (by omega)).symm
      by_cases ey : y = a
      · subst ey
        rw [Ga, Gn ex]
        rcases lt_or_gt_of_ne ex with l | l
        · have lz := low x hx l
          by_cases k3 : 3 ≤ k
          · exact iff_of_false (no3 k3 kn (l.trans ab) l) (no3 k3 kn (l.trans ab) lz)
          obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
          · exact ⟨fun h => (c le_rfl n1).2 (rowOne_between hR n1 lz.le za.le ((c le_rfl n1).1 h)), fun h => tr le_rfl n1 h (dn r2)⟩
          · exact ⟨fun h => (c one_le_two n2).2 (R3FirstLaws.row_succ_respects hR one_pos n1 n2 lz.le ((c one_le_two n2).1 h) ((c le_rfl n1).1 (dn r2))),
              fun h => tr one_le_two n2 h r2⟩
        · exact iff_of_false (fun h => (le h).not_gt l) fun h => (le h).not_gt (za.trans l)
      · rw [Gn ex, Gn ey]
  have := iU.2 G cp (fun x _ => by
    by_cases ex : x = a
    · rw [ex, Ga]; exact za.le
    · rw [Gn ex]) a aU
  rw [Ga] at this
  exact za.ne this

end LogicUnity.OrderThree
