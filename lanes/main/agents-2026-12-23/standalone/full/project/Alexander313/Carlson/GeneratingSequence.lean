-- Origin: alexander-open-problems-results, module Alexander313.Carlson.GeneratingSequence; 145 of 250 lines, cut by cut.py.
-- Author: AI systems at the direction of the repository owner, by its README.
import Alexander313.Carlson.FiniteRelabeling
import Alexander313.Carlson.GeneratingRules

/-! # GeneratingSequence

24 of the 30 declarations of the library file are kept. Used by other files, or end theorems, in the namespace Alexander313.Carlson.GeneratingSequence:
`Alexander313.Carlson.Str.Continuous.inclusionEmbedding`, `Alexander313.Carlson.GeneratingSequence`,
`pattern`, `exactlyGenerates`, `isSub`, `continuous`, `mem_mono`, `carrier`, `Limit`, `mem_carrier`,
`finite_capture`, `rel`, `limitRel`, `rel_iff`, `restrict`, `restrict_isSub`, `stage_isSub_restrict`,
`bounded`, `rel_le`, `rel_two_one` and 4 more.
-/

noncomputable section

namespace Alexander313.Carlson

/-- The inclusion of a continuous subpattern is a continuous embedding.
This is the base embedding used when lifting an earlier sequence rule to
a later stage in Carlson's fairness condition. -/
theorem Str.Continuous.inclusionEmbedding {α : Type*} [LinearOrder α]
    {P Q : Str α} (h : Str.Continuous P Q) : Str.ContinuousEmbedding P Q id := by
  have e : Str.IsIso P (Q.restrict P.U) id := by
    refine ⟨by simp only [Finset.image_id, Str.restrict], ?_, ?_⟩
    · intro x hx y hy hxy
      exact hxy
    · intro x hx y hy
      exact h.1.2 x hx y hy
  unfold Str.ContinuousEmbedding
  rw [Finset.image_id]
  exact ⟨e, h.of_isIso e (Str.IsIso.refl Q) (fun _ _ => rfl)⟩

/-- A sequence with a generating rule at every successor step. Patternhood
and compatibility of the stages are consequences of the rule calculus. -/
structure GeneratingSequence (α : Type*) [LinearOrder α] where
  stage : ℕ → Str α
  step : ∀ n, Str.GeneratingRule (stage n) (stage (n + 1))

namespace GeneratingSequence

variable {α : Type*} [LinearOrder α] (S : GeneratingSequence α)

/-- Every stage is a pattern, including an empty initial stage. -/
theorem pattern (n : ℕ) : (S.stage n).IsPattern :=
  (S.step n).source_pattern

/-- Any interval of stages is a finite generating chain. -/
theorem exactlyGenerates {m n : ℕ} (h : m ≤ n) :
    Str.ExactlyGenerates (S.stage m) (S.stage n) := by
  induction n, h using Nat.le_induction with
  | base => exact .refl (S.pattern m)
  | succ n _ ih => exact .tail ih (S.step n)

theorem isSub {m n : ℕ} (h : m ≤ n) :
    Str.IsSub (S.stage m) (S.stage n) :=
  (S.exactlyGenerates h).isSub

theorem continuous {m n : ℕ} (h : m ≤ n) :
    Str.Continuous (S.stage m) (S.stage n) :=
  (S.exactlyGenerates h).continuous

theorem mem_mono {m n : ℕ} (h : m ≤ n) {x : α}
    (hx : x ∈ (S.stage m).U) : x ∈ (S.stage n).U :=
  (S.isSub h).1 hx

/-- The union of the finite stage carriers. -/
def carrier : Set α := {x | ∃ n, x ∈ (S.stage n).U}

/-- The limit carrier with the order inherited from the ambient order. -/
abbrev Limit := {x : α // x ∈ S.carrier}

theorem mem_carrier (n : ℕ) {x : α} (hx : x ∈ (S.stage n).U) :
    x ∈ S.carrier :=
  ⟨n, hx⟩

/-- Every finite subset of the union is contained in a single stage. -/
theorem finite_capture (F : Finset α) (hF : ∀ x ∈ F, x ∈ S.carrier) :
    ∃ n, F ⊆ (S.stage n).U := by
  classical
  revert hF
  induction F using Finset.induction_on with
  | empty =>
      intro _
      exact ⟨0, Finset.empty_subset _⟩
  | @insert a F ha ih =>
      intro hF
      obtain ⟨m, hm⟩ := hF a (Finset.mem_insert_self a F)
      obtain ⟨n, hn⟩ := ih (fun x hx => hF x (Finset.mem_insert_of_mem hx))
      refine ⟨max m n, Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
      · exact S.mem_mono (Nat.le_max_left m n) hm
      · exact hn.trans (S.isSub (Nat.le_max_right m n)).1

/-- Carrier-restricted union relations. In particular, off-carrier
relation values in individual stages create no edges in the union. -/
def rel (k : Lvl) (x y : α) : Prop :=
  ∃ n, x ∈ (S.stage n).U ∧ y ∈ (S.stage n).U ∧ (S.stage n).rel k x y

/-- The same union relations viewed on the limit subtype. -/
def limitRel (k : Lvl) (x y : S.Limit) : Prop := S.rel k x.val y.val

/-- The union agrees exactly with a stage on that stage's carrier. -/
theorem rel_iff (n : ℕ) {x y : α} (hx : x ∈ (S.stage n).U)
    (hy : y ∈ (S.stage n).U) (k : Lvl) :
    S.rel k x y ↔ (S.stage n).rel k x y := by
  constructor
  · rintro ⟨m, hxm, hym, hrel⟩
    have hm := S.isSub (Nat.le_max_left m n)
    have hn := S.isSub (Nat.le_max_right m n)
    exact (hn.rel_iff hx hy k).mpr ((hm.rel_iff hxm hym k).mp hrel)
  · intro hrel
    exact ⟨n, hx, hy, hrel⟩

/-- The finite induced structure on `F` using the union's relations. -/
def restrict (F : Finset α) : Str α := ⟨F, S.rel .one, S.rel .two⟩

theorem restrict_isSub {n : ℕ} {F : Finset α} (hF : F ⊆ (S.stage n).U) :
    Str.IsSub (S.restrict F) (S.stage n) := by
  refine ⟨hF, ?_⟩
  intro x hx y hy
  exact ⟨S.rel_iff n (hF hx) (hF hy) .one, S.rel_iff n (hF hx) (hF hy) .two⟩

theorem stage_isSub_restrict {n : ℕ} {F : Finset α} (hF : (S.stage n).U ⊆ F) :
    Str.IsSub (S.stage n) (S.restrict F) := by
  refine ⟨hF, ?_⟩
  intro x hx y hy
  exact ⟨(S.rel_iff n hx hy .one).symm, (S.rel_iff n hx hy .two).symm⟩

/-- Each point of the union lies below an old point of any given stage.
In particular a sequence starting with the empty pattern stays empty. -/
theorem bounded (n : ℕ) {x : α} (hx : x ∈ S.carrier) :
    ∃ p ∈ (S.stage n).U, x ≤ p := by
  obtain ⟨m, hm⟩ := hx
  exact (S.continuous (Nat.le_max_left n m)).2.1 x
    (S.mem_mono (Nat.le_max_right n m) hm)

/-- Both union relations are contained in the ambient order. -/
theorem rel_le {k : Lvl} {x y : α} (h : S.rel k x y) : x ≤ y := by
  obtain ⟨n, hx, hy, hrel⟩ := h
  cases k with
  | one => exact (S.pattern n).le₁ x hx y hy hrel
  | two => exact (S.pattern n).le₁ x hx y hy ((S.pattern n).sub₂ x hx y hy hrel)

theorem rel_two_one {x y : α} (h : S.rel .two x y) : S.rel .one x y := by
  obtain ⟨n, hx, hy, hrel⟩ := h
  exact ⟨n, hx, hy, (S.pattern n).sub₂ x hx y hy hrel⟩

theorem rel_refl (k : Lvl) {x : α} (hx : x ∈ S.carrier) : S.rel k x x := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, hn, hn, ?_⟩
  cases k with
  | one => exact (S.pattern n).refl₁ x hn
  | two => exact (S.pattern n).refl₂ x hn

theorem rel_trans {k : Lvl} {x y z : α} (hxy : S.rel k x y) (hyz : S.rel k y z) :
    S.rel k x z := by
  obtain ⟨m, hxm, hym, hxy⟩ := hxy
  obtain ⟨n, hyn, hzn, hyz⟩ := hyz
  have hm := S.isSub (Nat.le_max_left m n)
  have hn := S.isSub (Nat.le_max_right m n)
  have hxy' := (hm.rel_iff hxm hym k).mp hxy
  have hyz' := (hn.rel_iff hyn hzn k).mp hyz
  refine ⟨max m n, hm.1 hxm, hn.1 hzn, ?_⟩
  cases k with
  | one =>
      exact (S.pattern (max m n)).trans₁ x (hm.1 hxm) y (hm.1 hym) z
        (hn.1 hzn) hxy' hyz'
  | two =>
      exact (S.pattern (max m n)).trans₂ x (hm.1 hxm) y (hm.1 hym) z
        (hn.1 hzn) hxy' hyz'

theorem rel_convex_one {x y z : α} (hy : y ∈ S.carrier) (hxy : x ≤ y)
    (hyz : y ≤ z) (hxz : S.rel .one x z) : S.rel .one x y := by
  obtain ⟨m, hxm, hzm, hxz⟩ := hxz
  obtain ⟨n, hyn⟩ := hy
  have hm := S.isSub (Nat.le_max_left m n)
  have hn := S.isSub (Nat.le_max_right m n)
  refine ⟨max m n, hm.1 hxm, hn.1 hyn, ?_⟩
  exact (S.pattern (max m n)).convex₁ x (hm.1 hxm) y (hn.1 hyn) z (hm.1 hzm)
    hxy hyz ((hm.rel_iff hxm hzm .one).mp hxz)

theorem rel_respect_two {x y z : α} (hxy : x ≤ y) (hyz : y ≤ z)
    (hxz : S.rel .two x z) (hyz' : S.rel .one y z) : S.rel .two x y := by
  obtain ⟨m, hxm, hzm, hxz⟩ := hxz
  obtain ⟨n, hyn, hzn, hyz'⟩ := hyz'
  have hm := S.isSub (Nat.le_max_left m n)
  have hn := S.isSub (Nat.le_max_right m n)
  refine ⟨max m n, hm.1 hxm, hn.1 hyn, ?_⟩
  exact (S.pattern (max m n)).respect₂ x (hm.1 hxm) y (hn.1 hyn) z (hm.1 hzm)
    hxy hyz ((hm.rel_iff hxm hzm .two).mp hxz) ((hn.rel_iff hyn hzn .one).mp hyz')

end GeneratingSequence

end Alexander313.Carlson

end
