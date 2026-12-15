import LogicUnity.CrossRepo.RnSharedRootSource
import LogicUnity.CrossRepo.RnCorrespondenceCap
import LogicUnity.CrossRepo.RnEncoderUnitForest
import LogicUnity.TrackA.PairLimit

/-!
# Kruskal embedding of unit forests versus Carlson coverings of their codes

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-KRUSKAL-COVER-draft.md`
(I-1 component 5).

`Emb x y` is an ordered homeomorphic (Kruskal-type) embedding of `UnitForest.U` terms.
On unit-free terms it is exactly the image of A-R993's `PatternCoverings.Emb`
(`emb_ofF`); a unit item goes only to a unit item. The one restriction is that a
block sent below a single child root (`split`) has no unit at its top level. That
restriction is necessary: `split_unrestricted_not_monotone`.

Main results.

* `t_mono` — `Emb` is rank-monotone on all of `U`: `Emb x y → U.t x ≤ U.t y`.
  Hence the A-R1053 value encoder is monotone under `Emb` (`encoder_mono`).
* `nu_mono`, `w_mono` — the number of unit items and the leaf count are monotone.
* `covers_not_emb` — the converse fails on the serial image (codes forget the leaf count
  beyond `3k+n`).
* `emb_codeCovers` — on the serial encoder image (all nonempty unit lists) and the
  shared-root encoder image (at least two units): if `x` embeds in `y`, the code of
  `x` covers into the code of `y` (`RnCorrespondenceCap.PCov`: strictly increasing,
  rows one and two carried forward; Carlson's covering, pure case).
* `emb_value_le` — the original unmarked values are then ordered.
* `shared_one_not_covers` — at one unit the shared-root code does not cover into the
  serial code of the *same* term, so the two encoders must not be merged at `k = 1`.
-/

namespace LogicUnity.CrossRepo.RnKruskalCover

open Ordinal
open OriginalProblems.Patterns
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnUnitWrapping
open LogicUnity.CrossRepo.RnCompositionalSource
open LogicUnity.CrossRepo.RnCompositionalCode (serialCode serialCode_size serialCode_first
  serialCode_second serialCode_pattern)
open LogicUnity.CrossRepo.RnSharedRootCode (sharedCode sharedCode_size sharedCode_first
  sharedCode_second sharedCode_pattern)
open LogicUnity.CrossRepo.RnCrossBlockSource (rootedSource rootedSource_value
  rootedSource_singleton serial_key_lt_rooted)
open LogicUnity.CrossRepo.RnCorrespondenceCap (Pat2 PCov)

/-! ### The embedding -/

/-- Concatenation of item lists: the items of `y` after those of `x`. -/
def app (x : U) : U → U
  | .nil => x
  | .child i c => .child (app x i) c
  | .unit i l => .unit (app x i) l

/-- No unit item at the top level. -/
def TopChild : U → Prop
  | .nil => True
  | .child i _ => TopChild i
  | .unit _ _ => False

/-- Ordered homeomorphic embedding of unit forests (items in order, ancestor relation
preserved and reflected, units to units).
* `split`: an initial block of items goes into the earlier items of the target, the
  rest (no top-level unit) strictly below the last child root;
* `child`, `unit`: last item to last item of the same kind;
* `dive`: everything strictly below the last child root;
* `skipUnit`: the last unit item of the target is unused. -/
inductive Emb : U → U → Prop
  | nil (y : U) : Emb .nil y
  | split {x₁ x₂ j d : U} : TopChild x₂ → Emb x₁ j → Emb x₂ d → Emb (app x₁ x₂) (.child j d)
  | child {i c j d : U} : Emb i j → Emb c d → Emb (.child i c) (.child j d)
  | unit {i l j m : U} : Emb i j → Emb l m → Emb (.unit i l) (.unit j m)
  | dive {x j d : U} : Emb x d → Emb x (.child j d)
  | skipUnit {x j m : U} : Emb x j → Emb x (.unit j m)

theorem Emb.refl : ∀ x : U, Emb x x
  | .nil => .nil _
  | .child i c => .child (Emb.refl i) (Emb.refl c)
  | .unit i l => .unit (Emb.refl i) (Emb.refl l)

theorem Emb.skipChild {x j : U} (d : U) (h : Emb x j) : Emb x (.child j d) :=
  .split (x₂ := .nil) trivial h (.nil d)

/-! ### Rank monotonicity -/

theorem t_app (x : U) : ∀ y : U, TopChild y → U.t (app x y) = U.t x + U.t y
  | .nil, _ => by simp [app, U.t]
  | .child i c, h => by
    simp only [app, U.t, t_app x i h, add_assoc]
  | .unit _ _, h => h.elim

/-- **Rank monotonicity** of `Emb` on all unit forests. -/
theorem t_mono {x y : U} (h : Emb x y) : U.t x ≤ U.t y := by
  induction h with
  | nil y => simp [U.t]
  | @split x₁ x₂ j d hx _ _ ih1 ih2 =>
    rw [t_app _ _ hx]
    show U.t x₁ + U.t x₂ ≤ U.t j + ω ^ U.t d
    exact add_le_add ih1 (ih2.trans (right_le_opow _ one_lt_omega0))
  | @child i c j d _ _ ih1 ih2 =>
    show U.t i + ω ^ U.t c ≤ U.t j + ω ^ U.t d
    exact add_le_add ih1 (opow_le_opow_right omega0_pos ih2)
  | @unit i l j m _ _ ih1 ih2 =>
    show J (U.t l) (U.t i) ≤ J (U.t m) (U.t j)
    exact (J_mono_right _ ih1).trans (J_mono _ ih2)
  | @dive x j d _ ih =>
    show U.t x ≤ U.t j + ω ^ U.t d
    exact ih.trans ((right_le_opow _ one_lt_omega0).trans le_add_self)
  | @skipUnit x j m _ ih =>
    show U.t x ≤ J (U.t m) (U.t j)
    exact ih.trans (lt_J _ _).le

/-- The A-R1053 value encoder is monotone under `Emb`. -/
theorem encoder_mono {n : ℕ} {x y : U} (h : Emb x y)
    (hx : U.t x < Proofs.N61.canonicalAnswer n) (hy : U.t y < Proofs.N61.canonicalAnswer n) :
    RnEncoderUnitForest.encoder n x hx ≤ RnEncoderUnitForest.encoder n y hy :=
  (RnEncoderUnitForest.encoder_le_iff hx hy).2 (t_mono h)

/-- The side condition of `split` is necessary: without it, two leaves followed by an
empty unit (rank `ω^2`) would embed below a root of rank `ω`. -/
theorem split_unrestricted_not_monotone :
    let x₁ : U := U.rep 2 .nil .nil
    let x₂ : U := .unit .nil .nil
    Emb x₁ x₁ ∧ Emb x₂ x₂ ∧ U.t (.child x₁ x₂) < U.t (app x₁ x₂) := by
  refine ⟨Emb.refl _, Emb.refl _, ?_⟩
  simp only [app, U.t, U.rep, J_zero, opow_zero, zero_add]
  exact (add_lt_add_iff_left _).2 ((opow_lt_opow_iff_right one_lt_omega0).2 (by norm_num))

/-! ### Width and unit count -/

/-- Leaf count, reading a unit's limit forest as lying below the unit node. -/
def w : U → ℕ
  | .nil => 0
  | .child i c => w i + max 1 (w c)
  | .unit i l => w i + max 1 (w l)

/-- Number of unit items. -/
def nu : U → ℕ
  | .nil => 0
  | .child i c => nu i + nu c
  | .unit i l => nu i + 1 + nu l

theorem w_app (x : U) : ∀ y : U, w (app x y) = w x + w y
  | .nil => by simp [app, w]
  | .child i c => by simp only [app, w, w_app x i]; omega
  | .unit i l => by simp only [app, w, w_app x i]; omega

theorem nu_app (x : U) : ∀ y : U, nu (app x y) = nu x + nu y
  | .nil => by simp [app, nu]
  | .child i c => by simp only [app, nu, nu_app x i]; omega
  | .unit i l => by simp only [app, nu, nu_app x i]; omega

theorem w_mono {x y : U} (h : Emb x y) : w x ≤ w y := by
  induction h with
  | nil y => simp [w]
  | split _ _ _ ih1 ih2 => rw [w_app]; simp only [w]; omega
  | child _ _ ih1 ih2 => simp only [w]; omega
  | unit _ _ ih1 ih2 => simp only [w]; omega
  | dive _ ih => simp only [w]; omega
  | skipUnit _ ih => simp only [w]; omega

theorem nu_mono {x y : U} (h : Emb x y) : nu x ≤ nu y := by
  induction h with
  | nil y => simp [nu]
  | split _ _ _ ih1 ih2 => rw [nu_app]; simp only [nu]; omega
  | child _ _ ih1 ih2 => simp only [nu]; omega
  | unit _ _ ih1 ih2 => simp only [nu]; omega
  | dive _ ih => simp only [nu]; omega
  | skipUnit _ ih => simp only [nu]; omega

/-! ### Invariants on the encoder images -/

theorem w_wrap (m : ℕ) : w (RnUnitWrapping.wrap m unitKids) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [RnUnitWrapping.wrap, w, ih]; rfl

theorem nu_wrap (m : ℕ) : nu (RnUnitWrapping.wrap m unitKids) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [RnUnitWrapping.wrap, nu, ih]

theorem w_units (ms : List ℕ) : w (units ms) = ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [units, snocUnit, w, ih, w_wrap, List.length_cons]; omega

theorem nu_units (ms : List ℕ) : nu (units ms) = ms.length := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [units, snocUnit, nu, ih, nu_wrap, List.length_cons]

theorem w_rep (n : ℕ) (x : U) : w (U.rep n x .nil) = w x + n := by
  induction n with
  | zero => simp [U.rep]
  | succ n ih => simp only [U.rep, w, ih]; omega

theorem nu_rep (n : ℕ) (x : U) : nu (U.rep n x .nil) = nu x := by
  induction n with
  | zero => simp [U.rep]
  | succ n ih => simp only [U.rep, nu, ih]; omega

theorem w_source (ms : List ℕ) (n : ℕ) : w (source ms n) = ms.length + n := by
  rw [source, w_rep, w_units]

theorem nu_source (ms : List ℕ) (n : ℕ) : nu (source ms n) = ms.length := by
  rw [source, nu_rep, nu_units]

theorem w_rooted (ms : List ℕ) (n : ℕ) : w (rootedSource ms n) = max 1 ms.length + n := by
  rw [rootedSource, w_rep]; simp only [w, w_units]; omega

theorem nu_rooted (ms : List ℕ) (n : ℕ) : nu (rootedSource ms n) = ms.length := by
  rw [rootedSource, nu_rep]; simp only [nu, nu_units]; omega

/-! ### Coverings of original codes -/

/-- The finite order-two pattern of an original code. -/
def pat (c : ℕ) : Pat2 := ⟨size c, fun k i j => rel c k i j⟩

/-- `c` covers into `d`: Carlson's covering of finite patterns (pure case). -/
def CodeCovers (c d : ℕ) : Prop := ∃ h, PCov (pat c) (pat d) h

theorem codeCovers_of {c d : ℕ} (g : ℕ → ℕ) (hg : ∀ i < size c, g i < size d)
    (hmono : ∀ i j, i < j → j < size c → g i < g j)
    (hrel : ∀ r, (r = 1 ∨ r = 2) → ∀ i < size c, ∀ j < size c, rel c r i j →
      rel d r (g i) (g j)) : CodeCovers c d :=
  ⟨fun i => ⟨g i, hg i i.2⟩, fun a b hab => Fin.mk_lt_mk.mpr (hmono a b hab b.2),
    fun r hr i j h => hrel r hr i i.2 j j.2 h⟩

theorem serial_covers_serial {k n l m : ℕ} (hkl : k ≤ l) (hs : 3*k+n ≤ 3*l+m) :
    CodeCovers (serialCode k n) (serialCode l m) := by
  refine codeCovers_of (fun i => if i < 3*k then i else i + (3*l+m-(3*k+n))) ?_ ?_ ?_
  · intro i hi
    rw [serialCode_size] at hi ⊢
    split_ifs <;> omega
  · intro i j hij hj
    rw [serialCode_size] at hj
    split_ifs <;> omega
  · intro r hr i hi j hj h
    have hi' := hi; have hj' := hj
    rw [serialCode_size] at hi' hj'
    have gi : (if i < 3*k then i else i + (3*l+m-(3*k+n))) < 3*l+m := by split_ifs <;> omega
    have gj : (if j < 3*k then j else j + (3*l+m-(3*k+n))) < 3*l+m := by split_ifs <;> omega
    rcases hr with rfl | rfl
    · rw [serialCode_first hi' hj'] at h
      rw [serialCode_first gi gj]
      unfold RnCompositionalCode.first at h ⊢
      split_ifs <;> omega
    · rw [serialCode_second hi' hj'] at h
      rw [serialCode_second gi gj]
      unfold RnCompositionalCode.second at h ⊢
      split_ifs <;> omega

theorem serial_covers_shared {k n l m : ℕ} (hkl : k ≤ l) (hs : 3*k+n ≤ 3*l+m) :
    CodeCovers (serialCode k n) (sharedCode l m) := by
  refine codeCovers_of (fun i => if i < 3*k then i+1 else i + (3*l+1+m-(3*k+n))) ?_ ?_ ?_
  · intro i hi
    rw [serialCode_size] at hi
    rw [sharedCode_size]
    split_ifs <;> omega
  · intro i j hij hj
    rw [serialCode_size] at hj
    split_ifs <;> omega
  · intro r hr i hi j hj h
    have hi' := hi; have hj' := hj
    rw [serialCode_size] at hi' hj'
    have gi : (if i < 3*k then i+1 else i + (3*l+1+m-(3*k+n))) < 3*l+1+m := by
      split_ifs <;> omega
    have gj : (if j < 3*k then j+1 else j + (3*l+1+m-(3*k+n))) < 3*l+1+m := by
      split_ifs <;> omega
    rcases hr with rfl | rfl
    · rw [serialCode_first hi' hj'] at h
      rw [sharedCode_first gi gj]
      unfold RnCompositionalCode.first at h
      unfold RnSharedRootCode.first
      split_ifs <;> omega
    · rw [serialCode_second hi' hj'] at h
      rw [sharedCode_second gi gj]
      unfold RnCompositionalCode.second at h
      unfold RnSharedRootCode.second
      split_ifs <;> omega

theorem shared_covers_shared {k n l m : ℕ} (hkl : k ≤ l) (hs : 3*k+n ≤ 3*l+m) :
    CodeCovers (sharedCode k n) (sharedCode l m) := by
  refine codeCovers_of (fun i => if i ≤ 3*k then i else i + (3*l+m-(3*k+n))) ?_ ?_ ?_
  · intro i hi
    rw [sharedCode_size] at hi ⊢
    split_ifs <;> omega
  · intro i j hij hj
    rw [sharedCode_size] at hj
    split_ifs <;> omega
  · intro r hr i hi j hj h
    have hi' := hi; have hj' := hj
    rw [sharedCode_size] at hi' hj'
    have gi : (if i ≤ 3*k then i else i + (3*l+m-(3*k+n))) < 3*l+1+m := by
      split_ifs <;> omega
    have gj : (if j ≤ 3*k then j else j + (3*l+m-(3*k+n))) < 3*l+1+m := by
      split_ifs <;> omega
    rcases hr with rfl | rfl
    · rw [sharedCode_first hi' hj'] at h
      rw [sharedCode_first gi gj]
      unfold RnSharedRootCode.first at h ⊢
      split_ifs <;> omega
    · rw [sharedCode_second hi' hj'] at h
      rw [sharedCode_second gi gj]
      unfold RnSharedRootCode.second at h ⊢
      split_ifs <;> omega

/-! ### The main implication -/

/-- The source fragment and its encoder: serial codes for every nonempty unit list,
shared-root codes for at least two units under the common root. -/
inductive Enc : U → ℕ → Prop
  | serial (ms : List ℕ) (n : ℕ) : ms ≠ [] → Enc (source ms n) (serialCode ms.length n)
  | shared (ms : List ℕ) (n : ℕ) : 2 ≤ ms.length →
      Enc (rootedSource ms n) (sharedCode ms.length n)

/-- No shared-root term with at least two units embeds into a serial term. -/
theorem not_emb_shared_serial {ms ns : List ℕ} (hk : 2 ≤ ms.length) (n m : ℕ) :
    ¬ Emb (rootedSource ms n) (source ns m) := by
  intro h
  have ht := t_mono h
  rw [rootedSource_value, source_value] at ht
  exact absurd ht (not_le.mpr (serial_key_lt_rooted hk n ns.length m))

/-- **Kruskal embedding implies covering** on the serial and shared-root encoder images. -/
theorem emb_codeCovers {x y : U} {c d : ℕ} (hx : Enc x c) (hy : Enc y d) (h : Emb x y) :
    CodeCovers c d := by
  have hw := w_mono h
  have hu := nu_mono h
  cases hx with
  | serial ms n hms =>
    have hk : 0 < ms.length := List.length_pos_iff.mpr hms
    cases hy with
    | serial ns m hns =>
      rw [w_source, w_source] at hw
      rw [nu_source, nu_source] at hu
      exact serial_covers_serial hu (by omega)
    | shared ns m hns =>
      rw [w_source, w_rooted] at hw
      rw [nu_source, nu_rooted] at hu
      exact serial_covers_shared hu (by omega)
  | shared ms n hms =>
    cases hy with
    | serial ns m hns => exact absurd h (not_emb_shared_serial hms n m)
    | shared ns m hns =>
      rw [w_rooted, w_rooted] at hw
      rw [nu_rooted, nu_rooted] at hu
      exact shared_covers_shared hu (by omega)

/-! ### Values -/

/-- Least values are monotone under coverings of original codes. -/
theorem value_le_of_codeCovers {rows : Rows} {c d : ℕ} {α β : Ord} (hc : 0 < size c)
    (hcov : CodeCovers c d) (hα : valueIs rows 2 c α) (hβ : valueIs rows 2 d β) : α ≤ β := by
  obtain ⟨g, hg, hgr⟩ := hcov
  obtain ⟨f, hf, hfg⟩ := hβ.1
  have hcf : covers rows 2 c (f ∘ g) := by
    refine ⟨hf.1.comp hg, fun r hr i j hij => ?_⟩
    rcases Nat.lt_or_ge 0 r with hr0 | hr0
    · exact hf.2 r hr _ _ (hgr r (by omega) i j hij)
    · have hr0 : r = 0 := by omega
      subst hr0
      refine hf.2 0 hr _ _ ?_
      have hij' : i ≤ j := by simpa [rel] using hij
      have hle : ((g i : ℕ)) ≤ (g j : ℕ) := hg.monotone hij'
      rw [rel, if_pos rfl]
      exact hle
  let top : Fin (pat c).n := ⟨size c - 1, by change size c - 1 < size c; omega⟩
  have hgreat : IsGreatest (Set.range (f ∘ g)) (f (g top)) :=
    ⟨⟨top, rfl⟩, by
      rintro _ ⟨i, rfl⟩
      exact (hf.1.comp hg).monotone (Fin.mk_le_mk.mpr (by have h := i.2; change i.1 < size c at h; omega))⟩
  exact (hα.2 ⟨f ∘ g, hcf, hgreat⟩).trans (hfg.2 ⟨g top, rfl⟩)

theorem Enc.pattern {x : U} {c : ℕ} (h : Enc x c) : pattern 2 c := by
  cases h with
  | serial ms n hms =>
    exact serialCode_pattern (by have := List.length_pos_iff.mpr hms; omega)
  | shared ms n _ => exact sharedCode_pattern _ _

/-- **Embedding orders the original unmarked values** on the encoder images. -/
theorem emb_value_le {rows : Rows} (hR : presents (· ≤ 2) false rows) {x y : U} {c d : ℕ}
    (hx : Enc x c) (hy : Enc y d) (h : Emb x y) :
    Proofs.N61.canonicalValue 2 c ≤ Proofs.N61.canonicalValue 2 d := by
  have vs : ∀ {z e}, Enc z e → valueIs rows 2 e (Proofs.N61.canonicalValue 2 e) := by
    intro z e he
    rw [← RnCodedMinima.codeValue_eq_canonical hR he.pattern]
    exact RnCodedMinima.codeValue_valueIs hR he.pattern
  exact value_le_of_codeCovers hx.pattern.1 (emb_codeCovers hx hy h) (vs hx) (vs hy)

/-! ### The one-unit overlap -/

/-- At one unit the two encoders disagree on the same term: the shared-root code has four
points in one row-one chain and cannot cover into the three-point serial code. -/
theorem shared_one_not_covers :
    rootedSource [0] 0 = source [1] 0 ∧ Emb (rootedSource [0] 0) (source [1] 0) ∧
      ¬ CodeCovers (sharedCode 1 0) (serialCode 1 0) := by
  refine ⟨rootedSource_singleton 0 0, ?_, ?_⟩
  · rw [rootedSource_singleton]; exact Emb.refl _
  · rintro ⟨g, hg, -⟩
    have := Fintype.card_le_of_injective g hg.injective
    simp [pat, sharedCode_size, serialCode_size] at this


/-! ### The implication is strict -/

/-- Covering does not give embedding back: the codes forget the leaf width. -/
theorem covers_not_emb :
    CodeCovers (serialCode 1 2) (serialCode 2 0) ∧ ¬ Emb (source [0] 2) (source [0, 0] 0) := by
  refine ⟨serial_covers_serial (by decide) (by decide), fun h => ?_⟩
  have := w_mono h
  rw [w_source, w_source] at this
  simp at this

/-! ### A-R993's forests -/

/-- A-R993's ordered forests as unit-free unit forests. -/
def ofF : F → U
  | .nil => .nil
  | .snoc i c => .child (ofF i) (ofF c)

theorem t_ofF : ∀ x : F, U.t (ofF x) = x.o
  | .nil => by simp [ofF, U.t, F.o]
  | .snoc i c => by simp only [ofF, U.t, F.o, t_ofF i, t_ofF c]

theorem topChild_ofF : ∀ x : F, TopChild (ofF x)
  | .nil => trivial
  | .snoc i _ => topChild_ofF i

theorem ofF_app (x : F) : ∀ y : F, ofF (PatternCoverings.app x y) = app (ofF x) (ofF y)
  | .nil => rfl
  | .snoc i c => by simp only [PatternCoverings.app, ofF, app, ofF_app x i]

/-- `Emb` extends A-R993's rank-monotone forest embedding. -/
theorem emb_ofF {x y : F} (h : PatternCoverings.Emb x y) : Emb (ofF x) (ofF y) := by
  induction h with
  | nil y => exact .nil _
  | split _ _ ih1 ih2 => rw [ofF_app]; exact .split (topChild_ofF _) ih1 ih2
  | root _ _ ih1 ih2 => exact .child ih1 ih2

end LogicUnity.CrossRepo.RnKruskalCover

#print axioms LogicUnity.CrossRepo.RnKruskalCover.t_mono
#print axioms LogicUnity.CrossRepo.RnKruskalCover.encoder_mono
#print axioms LogicUnity.CrossRepo.RnKruskalCover.split_unrestricted_not_monotone
#print axioms LogicUnity.CrossRepo.RnKruskalCover.emb_codeCovers
#print axioms LogicUnity.CrossRepo.RnKruskalCover.emb_value_le
#print axioms LogicUnity.CrossRepo.RnKruskalCover.shared_one_not_covers
#print axioms LogicUnity.CrossRepo.RnKruskalCover.covers_not_emb
#print axioms LogicUnity.CrossRepo.RnKruskalCover.emb_ofF
