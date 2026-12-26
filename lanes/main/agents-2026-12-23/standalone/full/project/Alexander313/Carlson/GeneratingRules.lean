-- Origin: alexander-open-problems-results, module Alexander313.Carlson.GeneratingRules; 182 of 354 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.CoveringRigidity
import Alexander313.Carlson.GeneratingTransport
import Alexander313.Carlson.LiftingCofinality
import Alexander313.Carlson.PatternLiftingExistence
import Alexander313.Carlson.UpwardCofinality

/-! # GeneratingRules

35 of the 48 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.Str:
`IsSub.reverse_of_same_universe`, `GeneratingRule`, `GeneratingRule.sound`, `GeneratingRule.source_pattern`,
`GeneratingRule.target_pattern`, `GeneratingRule.continuous`, `GeneratingRule.cofinallyValid`,
`GeneratingRule.isSub`, `GeneratingRule.valid`, `GeneratingRule.refl`, `GeneratingRule.exactlyGenerates`,
`GeneratingRule.of_isIso`, `ExactlyGenerates.source_pattern`, `ExactlyGenerates.target_pattern`,
`ExactlyGenerates.continuous`, `ExactlyGenerates.cofinallyValid`, `ExactlyGenerates.isSub`,
`ExactlyGenerates.valid`, `ExactlyGenerates.trans`, `Generates` and 9 more.
-/

noncomputable section

namespace Alexander313.Carlson

namespace Str

variable {α : Type*} [LinearOrder α]

/-- A pure arithmetic extension has the same finite structure, even when
its irrelevant off-carrier relations are presented differently. -/
theorem IsSub.reverse_of_same_universe {P Q : Str α} (h : IsSub P Q)
    (hU : Q.U = P.U) : IsSub Q P := by
  refine ⟨hU.le, ?_⟩
  intro x hx y hy
  have hxP : x ∈ P.U := hU ▸ hx
  have hyP : y ∈ P.U := hU ▸ hy
  exact ⟨(h.2 x hxP y hyP).1.symm, (h.2 x hxP y hyP).2.symm⟩

/-- Same-carrier extensions are continuous in the pure language. -/
theorem Continuous.of_same_universe {P Q : Str α} (h : IsSub P Q)
    (hU : Q.U = P.U) : Continuous P Q :=
  (Continuous.refl P).restrict (h.reverse_of_same_universe hU) h.1

/-- Same-carrier extensions are cofinally valid: the covering is
unchanged, and there are no new points below any old anchor. -/
theorem CofinallyValid.of_same_universe {P Q : Str α} (h : IsSub P Q)
    (hU : Q.U = P.U) : CofinallyValid P Q := by
  refine ⟨h, fun t ht _ _ => ⟨t, ht.mono (h.reverse_of_same_universe hU),
    fun _ _ => rfl, ?_⟩⟩
  intro a b hb hab
  exact (hab.not_mem (hU ▸ hb)).elim

mutual

/-- Definition 13.10, pure case. This is the least calculus closed under
the five displayed constructors, rather than a semantic validity predicate. -/
inductive GeneratingRule : Str α → Str α → Prop where
  /-- Clause 1: arithmetic extensions in the pure language add no points. -/
  | arithmetic {P Q : Str α} (pattern : P.IsPattern) (sub : IsSub P Q)
      (same_universe : Q.U = P.U) : GeneratingRule P Q
  /-- Clause 2: downward reflection at level one or level two. -/
  | downward {P : Str α} {k : Lvl} {a b : α} {X N : Finset α} {g : α → α}
      (data : DownData P k a b X N g) : GeneratingRule P (P.downward k a b N g)
  /-- Clause 3: upward 2-reflection of a rule already in the calculus. -/
  | upward {P Q : Str α} {a b : α} {N : Finset α} {g : α → α}
      (rule : GeneratingRule P Q) (data : UpData P Q a b N g) :
      GeneratingRule P (P.upward Q a b N g)
  /-- Clause 4: restrict a finite chain to an extension at one old point. -/
  | finiteRestriction {P Q R : Str α} {a : α}
      (chain : ExactlyGenerates P R) (sub : IsSub Q R) (extension_at : ExtensionAt P Q a) :
      GeneratingRule P Q
  /-- Clause 5: lift an earlier rule minimally along a continuous embedding. -/
  | lifting {P Pplus Q Qplus : Str α} {h f : α → α}
      (rule : GeneratingRule P Pplus) (embedding : ContinuousEmbedding P Q h)
      (lift : PatternLifting P Pplus Q Qplus h f)
      (minimal : PatternLifting.IsMinimal P Pplus Q Qplus h) : GeneratingRule Q Qplus

/-- Definition 14.2: a finite chain of generating rules, including the
length-zero chain at any pattern. This relation also supplies the finite
chain used by Definition 13.10(4). -/
inductive ExactlyGenerates : Str α → Str α → Prop where
  | refl {P : Str α} (pattern : P.IsPattern) : ExactlyGenerates P P
  | tail {P Q R : Str α} (chain : ExactlyGenerates P Q) (rule : GeneratingRule Q R) :
      ExactlyGenerates P R

end

/-- Lemma 13.11(2): a generating rule has pattern endpoints, is continuous,
and is cofinally valid. Each ordinal-semantic premise is supplied by a
strictly earlier derivation, rather than by the generating-rule definition. -/
theorem GeneratingRule.sound {P Q : Str α} (d : GeneratingRule P Q) :
    P.IsPattern ∧ Q.IsPattern ∧ Continuous P Q ∧ CofinallyValid P Q := by
  induction d using GeneratingRule.rec
    (motive_2 := fun P Q _ =>
      P.IsPattern ∧ Q.IsPattern ∧ Continuous P Q ∧ CofinallyValid P Q)
  · rename_i hP hsub hU
    exact ⟨hP, hP.mono (hsub.reverse_of_same_universe hU),
      Continuous.of_same_universe hsub hU, CofinallyValid.of_same_universe hsub hU⟩
  · rename_i D
    exact ⟨D.pat, D.isPattern, D.continuous, D.cofinallyValid⟩
  · rename_i d D ih
    exact ⟨ih.1, D.isPattern, D.continuous, D.cofinallyValid ih.2.2.2⟩
  · rename_i c hsub hAt ih
    exact ⟨ih.1, ih.2.1.mono hsub, ih.2.2.1.restrict hsub hAt.1.1,
      ih.2.2.2.restrict hsub hAt.1.1⟩
  · rename_i d he L hM ih
    exact ⟨L.base_target_pattern, L.target_pattern,
      hM.continuous_of_continuous_source L ih.2.2.1 he, L.cofinallyValid hM ih.2.2.2⟩
  · rename_i S hS
    exact ⟨hS, hS, Continuous.refl S,
      CofinallyValid.of_same_universe (IsSub.refl S) rfl⟩
  · rename_i c d hc hd
    exact ⟨hc.1, hd.2.1, hc.2.2.1.trans hd.2.2.1,
      hc.2.2.2.trans hd.2.2.2 hc.2.2.1.2.1⟩

/-- Finite chains preserve pattern endpoints, continuity and cofinal
validity. The middle structure is bounded by continuity, exactly as needed
by the cofinal-composition theorem. -/
theorem ExactlyGenerates.sound {P Q : Str α} (d : ExactlyGenerates P Q) :
    P.IsPattern ∧ Q.IsPattern ∧ Continuous P Q ∧ CofinallyValid P Q := by
  induction d using ExactlyGenerates.rec (motive_1 := fun _ _ _ => True)
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · rename_i S hS
    exact ⟨hS, hS, Continuous.refl S,
      CofinallyValid.of_same_universe (IsSub.refl S) rfl⟩
  · rename_i c d hc _
    have hd := d.sound
    exact ⟨hc.1, hd.2.1, hc.2.2.1.trans hd.2.2.1,
      hc.2.2.2.trans hd.2.2.2 hc.2.2.1.2.1⟩

namespace GeneratingRule

variable {P Q R : Str α}

theorem source_pattern (d : GeneratingRule P Q) : P.IsPattern := d.sound.1

theorem target_pattern (d : GeneratingRule P Q) : Q.IsPattern := d.sound.2.1

theorem continuous (d : GeneratingRule P Q) : Continuous P Q := d.sound.2.2.1

theorem cofinallyValid (d : GeneratingRule P Q) : CofinallyValid P Q := d.sound.2.2.2

theorem isSub (d : GeneratingRule P Q) : IsSub P Q := d.continuous.1

theorem valid (d : GeneratingRule P Q) : Valid P Q := d.cofinallyValid.valid

/-- Identity is the pure arithmetic rule at a pattern. -/
theorem refl (hP : P.IsPattern) : GeneratingRule P P :=
  .arithmetic hP (IsSub.refl P) rfl

/-- A single generating rule is a finite generating chain. -/
theorem exactlyGenerates (d : GeneratingRule P Q) : ExactlyGenerates P Q :=
  .tail (.refl d.source_pattern) d

/-- Lemma 13.11(1): compatible isomorphisms preserve generating rules.
The new presentation is a minimal lifting along the base isomorphism,
so this is a consequence of clause 5 rather than an additional constructor. -/
theorem of_isIso {P Pplus Q Qplus : Str α} {h f : α → α}
    (d : GeneratingRule P Pplus) (e : IsIso P Q h) (eplus : IsIso Pplus Qplus f)
    (hfix : ∀ x ∈ P.U, f x = h x) : GeneratingRule Q Qplus := by
  have L := PatternLifting.of_isIso d.target_pattern d.continuous e eplus hfix
  exact .lifting d e.continuousEmbedding L (L.isMinimal_of_isIso eplus)

end GeneratingRule

namespace ExactlyGenerates

variable {P Q R : Str α}

theorem source_pattern (d : ExactlyGenerates P Q) : P.IsPattern := d.sound.1

theorem target_pattern (d : ExactlyGenerates P Q) : Q.IsPattern := d.sound.2.1

theorem continuous (d : ExactlyGenerates P Q) : Continuous P Q := d.sound.2.2.1

theorem cofinallyValid (d : ExactlyGenerates P Q) : CofinallyValid P Q := d.sound.2.2.2

theorem isSub (d : ExactlyGenerates P Q) : IsSub P Q := d.continuous.1

theorem valid (d : ExactlyGenerates P Q) : Valid P Q := d.cofinallyValid.valid

/-- Concatenate two finite chains. This closure belongs to exact
generation; it is not an unrestricted generating-rule constructor. -/
theorem trans (d : ExactlyGenerates P Q) (e : ExactlyGenerates Q R) :
    ExactlyGenerates P R := by
  induction e using ExactlyGenerates.rec (motive_1 := fun _ _ _ => True) generalizing P
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · exact d
  · rename_i c r ih _
    exact .tail (ih d) r

end ExactlyGenerates

/-- Definition 14.2: an intermediate structure of a pattern obtained by a
finite chain of generating rules. -/
def Generates (P Q : Str α) : Prop :=
  ∃ R : Str α, ExactlyGenerates P R ∧ IsSub Q R ∧ P.U ⊆ Q.U

namespace Generates

variable {P Q R : Str α}

/-- Lemma 14.3, pure case: generation is continuous and cofinally valid. -/
theorem sound (d : Generates P Q) :
    P.IsPattern ∧ Q.IsPattern ∧ Continuous P Q ∧ CofinallyValid P Q := by
  obtain ⟨R, c, hsub, hPQ⟩ := d
  exact ⟨c.source_pattern, c.target_pattern.mono hsub,
    c.continuous.restrict hsub hPQ, c.cofinallyValid.restrict hsub hPQ⟩

theorem source_pattern (d : Generates P Q) : P.IsPattern := d.sound.1

theorem target_pattern (d : Generates P Q) : Q.IsPattern := d.sound.2.1

theorem continuous (d : Generates P Q) : Continuous P Q := d.sound.2.2.1

theorem cofinallyValid (d : Generates P Q) : CofinallyValid P Q := d.sound.2.2.2

theorem isSub (d : Generates P Q) : IsSub P Q := d.continuous.1

theorem valid (d : Generates P Q) : Valid P Q := d.cofinallyValid.valid

end Generates

theorem ExactlyGenerates.generates {P Q : Str α} (d : ExactlyGenerates P Q) : Generates P Q :=
  ⟨Q, d, IsSub.refl Q, d.isSub.1⟩

/-- Valid extension rules preserve the existence of an ordinal covering. -/
theorem Valid.covered {P Q : Str α} (d : Valid P Q) (hP : Covered P) : Covered Q := by
  obtain ⟨h, hh⟩ := hP
  obtain ⟨h', hh', _⟩ := d.2 h hh
  exact ⟨h', hh'⟩

/-- Lemma 14.6: every covering of a covered pattern into a pattern it
generates is pointwise inflationary on the old carrier. -/
theorem Generates.le_of_coversInto {P Q : Str α} (d : Generates P Q)
    (hP : Covered P) {f : α → α} (hf : CoversInto P Q f) {x : α} (hx : x ∈ P.U) :
    x ≤ f x :=
  d.valid.le_of_coversInto hP hf hx

theorem ExactlyGenerates.le_of_coversInto {P Q : Str α} (d : ExactlyGenerates P Q)
    (hP : Covered P) {f : α → α} (hf : CoversInto P Q f) {x : α} (hx : x ∈ P.U) :
    x ≤ f x :=
  d.generates.le_of_coversInto hP hf hx

namespace GeneratingRule

/-- The lifting rule on rational labels is available along every continuous
embedding into a pattern; its arithmetic carrier is constructed rather
than supplied as an additional existence hypothesis. -/
theorem exists_lifting_rat {P Pplus Q : Str ℚ} {h : ℚ → ℚ}
    (d : GeneratingRule P Pplus) (hQ : Q.IsPattern) (he : ContinuousEmbedding P Q h) :
    ∃ (Qplus : Str ℚ) (f : ℚ → ℚ), PatternLifting P Pplus Q Qplus h f ∧
      PatternLifting.IsMinimal P Pplus Q Qplus h ∧ GeneratingRule Q Qplus := by
  obtain ⟨Qplus, f, L, hM, _⟩ :=
    PatternLifting.exists_minimal_continuous_rat d.target_pattern hQ d.continuous he
  exact ⟨Qplus, f, L, hM, .lifting d he L hM⟩

end GeneratingRule

end Str

end Alexander313.Carlson

end
