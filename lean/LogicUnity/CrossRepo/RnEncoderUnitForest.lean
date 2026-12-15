import LogicUnity.CrossRepo.RnEncoderCore
import LogicUnity.TrackA.UnitRange
import Proofs.N61.BoundedCalibration

/-!
# The order-type continuous encoder of Candidate A unit forests

Draft note: `tracks/A-reflection-algebra/notes/drafts/I1-RN-ENCODER-draft.md`.

`HasValueU n x v` is the value-side analogue of Qi's rank recursion `HasRankU`
(Definition 4.10), with one clause per rank step:

* `nil`   ↦ the least image value;
* `child i nil` (successor; `del`) ↦ the next image value after the value of `i`;
* transient `x` (`M`) ↦ the value of `M x`;
* limit `x` (`E`) ↦ the least image value strictly above every value of `E (m+1) x`
  (Gemini's order-type continuity).

Main results.

* `hasValueU_iff` (**value-side Theorem J**): `HasValueU n x v ↔ valueIndex v = U.t x`.
  So the recursion has a solution at `x` iff `U.t x < canonicalAnswer n`, it is then
  unique, and it is the position-faithful encoder `encoder x = enumValue (U.t x)`.
* `encoder_lt_iff`, `encoder_eq_iff`: rank order ⟺ value order (strict, both ways).
* `encoder_lim`: order-type continuity at every limit source of the domain; at order
  two also in the raw-supremum form (`encoder_lim_iSup`).
* `eq_encoder_of_recursion`: any encoder satisfying the four recursion clauses on a
  step-closed source class *is* this encoder there.
* `index_ge_rank_of_stepClosed` (**obstruction**): every rank-strictly-monotone encoder on
  a step-closed class (no continuity assumed) satisfies `U.t x ≤ ι (H x)`.  Hence
  `exists_strictMono_iff`: a strictly monotone encoder of all of `U` exists iff
  `veblen 2 0 ≤ canonicalAnswer n`, and then `encoder` is one, order-type continuous.
* `pureSecondCut_le_canonicalAnswer`: unconditionally `ω^ω·ω ≤ canonicalAnswer 2`
  (from the bounded calibration of `Proofs.N61`), so `encoder` is defined on every
  source of rank below `ω^(ω+1)`.
-/

namespace LogicUnity.CrossRepo.RnEncoderUnitForest

open OriginalProblems.Patterns Ordinal Proofs.N61
open LogicUnity.TrackA
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnEncoderCore

/-! ### 1. Rank steps and downward closure -/

/-- One step of Qi's rank recursion. -/
inductive Step : U → U → Prop
  | del (i : U) : Step (U.child i U.nil) i
  | trans {x : U} : U.steps x ≠ 0 → Step x (U.M x)
  | lim {x : U} : U.Lim x → ∀ m : ℕ, Step x (U.E (m+1) x)

/-- Reachability by rank steps. -/
def Reach : U → U → Prop := Relation.ReflTransGen Step

/-- A source class closed under the rank steps (`del`, `M`, `E`). -/
def StepClosed (D : Set U) : Prop := ∀ x ∈ D, ∀ y, Step x y → y ∈ D

theorem t_child_nil (i : U) : U.t (U.child i U.nil) = U.t i + 1 := by
  simp [U.t]

theorem step_rank_le {x y : U} (h : Step x y) : U.t y ≤ U.t x := by
  cases h with
  | del i => rw [t_child_nil]; exact le_self_add
  | trans hs => exact (U.t_M _ hs).le
  | lim hx m => exact ((U.E_facts _ hx).1 (m+1)).le

theorem reach_rank_le {x y : U} (h : Reach x y) : U.t y ≤ U.t x := by
  induction h with
  | refl => exact le_rfl
  | tail _ hst ih => exact (step_rank_le hst).trans ih

/-- **Downward closure.** Every ordinal below the rank of `x` is the rank of a source
reachable from `x` by rank steps. -/
theorem reach_down (x : U) : ∀ β < U.t x, ∃ y, Reach x y ∧ U.t y = β := by
  suffices key : ∀ α, HasRankU x α → ∀ β < α, ∃ y, Reach x y ∧ U.t y = β from
    key _ (theorem_J x)
  intro α h
  induction h with
  | nil => intro β hβ; exact absurd hβ (not_lt.2 (zero_le))
  | @succ i α hi ih =>
    intro β hβ
    have hst : Reach (U.child i U.nil) i := Relation.ReflTransGen.single (Step.del i)
    rcases (Order.lt_add_one_iff.1 hβ).lt_or_eq with h | h
    · obtain ⟨y, hy, hty⟩ := ih β h
      exact ⟨y, hst.trans hy, hty⟩
    · exact ⟨i, hst, by rw [h]; exact ((hasRankU_iff i α).1 hi).symm⟩
  | @trans x α hs _ ih =>
    intro β hβ
    obtain ⟨y, hy, hty⟩ := ih β hβ
    exact ⟨y, (Relation.ReflTransGen.single (Step.trans hs)).trans hy, hty⟩
  | @lim x hx f _ ih =>
    intro β hβ
    obtain ⟨m, hm⟩ := Ordinal.lt_iSup_iff.1 hβ
    obtain ⟨y, hy, hty⟩ := ih m β hm
    exact ⟨y, (Relation.ReflTransGen.single (Step.lim hx m)).trans hy, hty⟩

theorem StepClosed.reach {D : Set U} (hD : StepClosed D) {x y : U} (hx : x ∈ D)
    (h : Reach x y) : y ∈ D := by
  induction h with
  | refl => exact hx
  | tail _ hst ih => exact hD _ ih _ hst

theorem StepClosed.down {D : Set U} (hD : StepClosed D) :
    ∀ x ∈ D, ∀ β < U.t x, ∃ y ∈ D, U.t y = β := by
  intro x hx β hβ
  obtain ⟨y, hy, hty⟩ := reach_down x β hβ
  exact ⟨y, hD.reach hx hy, hty⟩

theorem stepClosed_univ : StepClosed (Set.univ : Set U) := fun _ _ _ _ => trivial

/-- The step closure of one source. -/
theorem stepClosed_reach (x : U) : StepClosed {y | Reach x y} :=
  fun _ hy _ hst => Relation.ReflTransGen.tail hy hst

/-- The rank-bounded class is step closed. -/
theorem stepClosed_rank_lt (θ : Ord) : StepClosed {x : U | U.t x < θ} :=
  fun _ hx _ hst => (step_rank_le hst).trans_lt hx

/-! ### 2. The value-side recursion -/

/-- Value-side analogue of `HasRankU`: order-type continuity at limits. -/
inductive HasValueU (n : ℕ) : U → canonicalRange n → Prop
  | nil {v : canonicalRange n} : IsLeast Set.univ v → HasValueU n U.nil v
  | succ {i : U} {w v : canonicalRange n} :
      HasValueU n i w → IsLeast {z | w < z} v → HasValueU n (U.child i U.nil) v
  | trans {x : U} {v : canonicalRange n} :
      U.steps x ≠ 0 → HasValueU n (U.M x) v → HasValueU n x v
  | lim {x : U} {v : canonicalRange n} (hx : U.Lim x) (g : ℕ → canonicalRange n) :
      (∀ m, HasValueU n (U.E (m+1) x) (g m)) → IsLeastAbove g v → HasValueU n x v

theorem hasValueU_index {n : ℕ} {x : U} {v : canonicalRange n} (h : HasValueU n x v) :
    valueIndex v = U.t x := by
  induction h with
  | nil hv => rw [(isLeast_univ_iff_valueIndex _).1 hv]; simp [U.t]
  | @succ i w v _ hv ih => rw [(isLeast_gt_iff_valueIndex w v).1 hv, ih, t_child_nil]
  | @trans x v hs _ ih => rw [ih, U.t_M _ hs]
  | @lim x v hx g _ hv ih =>
    obtain ⟨h1, h2⟩ := U.E_facts x hx
    have hg : NoMax g := by
      intro m
      have hm : U.t (U.E (m+1) x) < ⨆ k : ℕ, U.t (U.E (k+1) x) := h2.symm ▸ h1 (m+1)
      obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hm
      refine ⟨k, (idx_lt _ _).1 ?_⟩
      rw [ih m, ih k]; exact hk
    rw [(isLeastAbove_iff_valueIndex hg v).1 hv, ← h2]
    exact congrArg _ (funext ih)

theorem hasValueU_of_index {n : ℕ} {x : U} {v : canonicalRange n}
    (h : valueIndex v = U.t x) : HasValueU n x v := by
  suffices key : ∀ α, HasRankU x α → ∀ v : canonicalRange n, valueIndex v = α →
      HasValueU n x v from key _ (theorem_J x) v h
  clear h v
  intro α hα
  induction hα with
  | nil =>
    intro v hv
    exact HasValueU.nil ((isLeast_univ_iff_valueIndex v).2 hv)
  | @succ i α _ ih =>
    intro v hv
    have hA : α < canonicalAnswer n :=
      (Order.lt_add_one_iff.2 le_rfl).trans (hv ▸ valueIndex_lt_answer v)
    refine HasValueU.succ (ih (enumValue n α hA) (valueIndex_enumValue _ _ _)) ?_
    rw [isLeast_gt_iff_valueIndex, valueIndex_enumValue, hv]
  | @trans x α hs _ ih =>
    intro v hv
    exact HasValueU.trans hs (ih v hv)
  | @lim x hx f hf ih =>
    intro v hv
    have htx : (⨆ m, f m) = U.t x := (hasRankU_iff x _).1 (HasRankU.lim hx f hf)
    have hfm : ∀ m, f m = U.t (U.E (m+1) x) := fun m => (hasRankU_iff _ _).1 (hf m)
    have hflt : ∀ m, f m < ⨆ k, f k := fun m => by
      rw [htx, hfm]; exact (U.E_facts x hx).1 (m+1)
    have hA : ∀ m, f m < canonicalAnswer n := fun m =>
      (hflt m).trans (hv ▸ valueIndex_lt_answer v)
    let g : ℕ → canonicalRange n := fun m => enumValue n (f m) (hA m)
    have hg : NoMax g := by
      intro m
      obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 (hflt m)
      exact ⟨k, (enumValue_lt_iff _ _).2 hk⟩
    refine HasValueU.lim hx g (fun m => ih m _ (valueIndex_enumValue _ _ _)) ?_
    rw [isLeastAbove_iff_valueIndex hg, hv]
    exact congrArg _ (funext fun m => (valueIndex_enumValue _ _ _).symm)

/-- **Value-side Theorem J.** The recursion assigns `v` to `x` exactly when `v` sits at
position `U.t x` of the complete canonical image. -/
theorem hasValueU_iff {n : ℕ} (x : U) (v : canonicalRange n) :
    HasValueU n x v ↔ valueIndex v = U.t x :=
  ⟨hasValueU_index, hasValueU_of_index⟩

theorem hasValueU_unique {n : ℕ} {x : U} {v w : canonicalRange n}
    (hv : HasValueU n x v) (hw : HasValueU n x w) : v = w :=
  (eq_iff_valueIndex_eq v w).2 ((hasValueU_index hv).trans (hasValueU_index hw).symm)

theorem exists_hasValueU_iff {n : ℕ} (x : U) :
    (∃ v, HasValueU n x v) ↔ U.t x < canonicalAnswer n := by
  constructor
  · rintro ⟨v, hv⟩
    exact hasValueU_index hv ▸ valueIndex_lt_answer v
  · intro h
    exact ⟨enumValue n _ h, hasValueU_of_index (valueIndex_enumValue _ _ _)⟩

/-! ### 3. The encoder -/

/-- The order-type continuous encoder, on sources of rank below `canonicalAnswer n`. -/
noncomputable def encoder (n : ℕ) (x : U) (h : U.t x < canonicalAnswer n) : canonicalRange n :=
  enumValue n (U.t x) h

theorem valueIndex_encoder {n : ℕ} (x : U) (h : U.t x < canonicalAnswer n) :
    valueIndex (encoder n x h) = U.t x := valueIndex_enumValue _ _ _

theorem encoder_hasValueU {n : ℕ} (x : U) (h : U.t x < canonicalAnswer n) :
    HasValueU n x (encoder n x h) := hasValueU_of_index (valueIndex_encoder x h)

/-- **Strict monotonicity, both directions.** -/
theorem encoder_lt_iff {n : ℕ} {x y : U} (hx : U.t x < canonicalAnswer n)
    (hy : U.t y < canonicalAnswer n) : encoder n x hx < encoder n y hy ↔ U.t x < U.t y :=
  enumValue_lt_iff _ _

theorem encoder_le_iff {n : ℕ} {x y : U} (hx : U.t x < canonicalAnswer n)
    (hy : U.t y < canonicalAnswer n) : encoder n x hx ≤ encoder n y hy ↔ U.t x ≤ U.t y :=
  enumValue_le_iff _ _

theorem encoder_eq_iff {n : ℕ} {x y : U} (hx : U.t x < canonicalAnswer n)
    (hy : U.t y < canonicalAnswer n) : encoder n x hx = encoder n y hy ↔ U.t x = U.t y := by
  rw [eq_iff_valueIndex_eq, valueIndex_encoder, valueIndex_encoder]

theorem E_lt_answer {n : ℕ} {x : U} (hx : U.Lim x) (h : U.t x < canonicalAnswer n) (m : ℕ) :
    U.t (U.E m x) < canonicalAnswer n := ((U.E_facts x hx).1 m).trans h

/-- **Order-type continuity** at every limit source of the domain. -/
theorem encoder_lim {n : ℕ} {x : U} (hx : U.Lim x) (h : U.t x < canonicalAnswer n) :
    IsLeastAbove (fun m => encoder n (U.E (m+1) x) (E_lt_answer hx h _)) (encoder n x h) := by
  have hv := encoder_hasValueU (n := n) x h
  have hm : ∀ m, HasValueU n (U.E (m+1) x) (encoder n (U.E (m+1) x) (E_lt_answer hx h _)) :=
    fun m => encoder_hasValueU _ _
  obtain ⟨h1, h2⟩ := U.E_facts x hx
  have hg : NoMax (fun m => encoder n (U.E (m+1) x) (E_lt_answer hx h _)) := by
    intro m
    have hm' : U.t (U.E (m+1) x) < ⨆ k : ℕ, U.t (U.E (k+1) x) := h2.symm ▸ h1 (m+1)
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hm'
    exact ⟨k, (encoder_lt_iff _ _).2 hk⟩
  rw [isLeastAbove_iff_valueIndex hg, valueIndex_encoder, ← h2]
  exact congrArg _ (funext fun m => (valueIndex_encoder _ _).symm)

/-- Gemini's raw-supremum form of order-type continuity, at order two. -/
theorem encoder_lim_iSup {x : U} (hx : U.Lim x) (h : U.t x < canonicalAnswer 2) :
    IsLeast {w : canonicalRange 2 |
      (⨆ m, (encoder 2 (U.E (m+1) x) (E_lt_answer hx h _)).val) < w.val} (encoder 2 x h) := by
  obtain ⟨h1, h2⟩ := U.E_facts x hx
  have hg : NoMax (fun m => encoder 2 (U.E (m+1) x) (E_lt_answer hx h _)) := by
    intro m
    have hm' : U.t (U.E (m+1) x) < ⨆ k : ℕ, U.t (U.E (k+1) x) := h2.symm ▸ h1 (m+1)
    obtain ⟨k, hk⟩ := Ordinal.lt_iSup_iff.1 hm'
    exact ⟨k, (encoder_lt_iff _ _).2 hk⟩
  exact (isLeastAbove_iff_iSup hg _).1 (encoder_lim hx h)

/-- Successor clause: deleting a final leaf moves to the previous image value. -/
theorem encoder_succ {n : ℕ} (i : U) (h : U.t (U.child i U.nil) < canonicalAnswer n) :
    IsLeast {z | encoder n i ((le_self_add.trans_lt (t_child_nil i ▸ h))) < z}
      (encoder n (U.child i U.nil) h) := by
  rw [isLeast_gt_iff_valueIndex, valueIndex_encoder, valueIndex_encoder, t_child_nil]

/-- Transient clause. -/
theorem encoder_M {n : ℕ} {x : U} (hs : U.steps x ≠ 0) (h : U.t x < canonicalAnswer n) :
    encoder n (U.M x) (U.t_M x hs ▸ h) = encoder n x h := by
  rw [encoder_eq_iff, U.t_M x hs]

/-- **Uniqueness of the recursive encoder.** Any encoder obeying the four recursion
clauses on a step-closed class agrees with `encoder` there (in particular its ranks lie
below `canonicalAnswer n`). -/
theorem hasValueU_of_recursion {n : ℕ} (D : Set U) (hD : StepClosed D)
    (H : U → canonicalRange n)
    (hnil : U.nil ∈ D → IsLeast Set.univ (H U.nil))
    (hsucc : ∀ i, U.child i U.nil ∈ D → IsLeast {z | H i < z} (H (U.child i U.nil)))
    (htrans : ∀ x ∈ D, U.steps x ≠ 0 → H x = H (U.M x))
    (hlim : ∀ x ∈ D, U.Lim x → IsLeastAbove (fun m => H (U.E (m+1) x)) (H x)) :
    ∀ x ∈ D, HasValueU n x (H x) := by
  intro x hxD
  have key : ∀ α, HasRankU x α → x ∈ D → HasValueU n x (H x) := by
    clear hxD
    intro α hα
    induction hα with
    | nil => intro hD0; exact HasValueU.nil (hnil hD0)
    | @succ i α _ ih =>
      intro hD0
      exact HasValueU.succ (ih (hD _ hD0 _ (Step.del i))) (hsucc i hD0)
    | @trans x α hs _ ih =>
      intro hD0
      rw [htrans x hD0 hs]
      exact HasValueU.trans hs (ih (hD _ hD0 _ (Step.trans hs)))
    | @lim x hx f _ ih =>
      intro hD0
      exact HasValueU.lim hx _ (fun m => ih m (hD _ hD0 _ (Step.lim hx m))) (hlim x hD0 hx)
  exact key _ (theorem_J x) hxD

theorem eq_encoder_of_recursion {n : ℕ} (D : Set U) (hD : StepClosed D)
    (H : U → canonicalRange n)
    (hnil : U.nil ∈ D → IsLeast Set.univ (H U.nil))
    (hsucc : ∀ i, U.child i U.nil ∈ D → IsLeast {z | H i < z} (H (U.child i U.nil)))
    (htrans : ∀ x ∈ D, U.steps x ≠ 0 → H x = H (U.M x))
    (hlim : ∀ x ∈ D, U.Lim x → IsLeastAbove (fun m => H (U.E (m+1) x)) (H x))
    {x : U} (hx : x ∈ D) (h : U.t x < canonicalAnswer n) : H x = encoder n x h := by
  have := hasValueU_of_recursion D hD H hnil hsucc htrans hlim x hx
  exact hasValueU_unique this (encoder_hasValueU x h)

/-! ### 4. The general obstruction and the all-source criterion -/

/-- **Obstruction.** Every encoder strictly monotone in rank on a step-closed class
(no continuity assumed) places each source at or above its rank. -/
theorem index_ge_rank_of_stepClosed {n : ℕ} (D : Set U) (hD : StepClosed D)
    (H : U → canonicalRange n) (hH : ∀ x ∈ D, ∀ y ∈ D, U.t x < U.t y → H x < H y) :
    ∀ x ∈ D, U.t x ≤ valueIndex (H x) :=
  index_ge_rank U.t D hD.down H hH

theorem rank_lt_answer_of_stepClosed {n : ℕ} (D : Set U) (hD : StepClosed D)
    (H : U → canonicalRange n) (hH : ∀ x ∈ D, ∀ y ∈ D, U.t x < U.t y → H x < H y)
    {x : U} (hx : x ∈ D) : U.t x < canonicalAnswer n :=
  (index_ge_rank_of_stepClosed D hD H hH x hx).trans_lt (valueIndex_lt_answer _)

/-- The encoder is the pointwise least strictly monotone encoder of a step-closed class. -/
theorem encoder_le_of_strictMono {n : ℕ} (D : Set U) (hD : StepClosed D)
    (H : U → canonicalRange n) (hH : ∀ x ∈ D, ∀ y ∈ D, U.t x < U.t y → H x < H y)
    {x : U} (hx : x ∈ D) (h : U.t x < canonicalAnswer n) : encoder n x h ≤ H x := by
  rw [← idx_le, valueIndex_encoder]
  exact index_ge_rank_of_stepClosed D hD H hH x hx

/-- **All-source criterion.** A rank-strictly-monotone encoder of the whole of `U` exists
iff `veblen 2 0 ≤ canonicalAnswer n`. -/
theorem exists_strictMono_iff (n : ℕ) :
    (∃ H : U → canonicalRange n, ∀ x y : U, U.t x < U.t y → H x < H y) ↔
      veblen 2 0 ≤ canonicalAnswer n := by
  constructor
  · rintro ⟨H, hH⟩
    apply le_of_forall_lt
    intro α hα
    obtain ⟨x, hx⟩ := (rank_range α).2 hα
    rw [(hasRankU_iff x α).1 hx]
    exact rank_lt_answer_of_stepClosed Set.univ stepClosed_univ H
      (fun x _ y _ h => hH x y h) (Set.mem_univ x)
  · intro h
    have hx : ∀ x : U, U.t x < canonicalAnswer n := fun x => (t_lt_phi20 x).trans_le h
    exact ⟨fun x => encoder n x (hx x), fun x y hxy => (encoder_lt_iff _ _).2 hxy⟩

/-- Under the all-source criterion the encoder is total, satisfies the recursion and is
order-type continuous at every limit. -/
theorem total_encoder {n : ℕ} (h : veblen 2 0 ≤ canonicalAnswer n) :
    ∃ H : U → canonicalRange n,
      (∀ x, valueIndex (H x) = U.t x) ∧ (∀ x, HasValueU n x (H x)) ∧
      (∀ x y, H x < H y ↔ U.t x < U.t y) ∧
      (∀ x, U.Lim x → IsLeastAbove (fun m => H (U.E (m+1) x)) (H x)) := by
  have hx : ∀ x : U, U.t x < canonicalAnswer n := fun x => (t_lt_phi20 x).trans_le h
  refine ⟨fun x => encoder n x (hx x), fun x => valueIndex_encoder _ _,
    fun x => encoder_hasValueU _ _, fun x y => encoder_lt_iff _ _, fun x hL => ?_⟩
  exact encoder_lim hL (hx x)

/-! ### 5. Unconditional domain -/

/-- From the bounded calibration of `Proofs.N61`: the complete order-two image has order
type at least `ω^ω·ω = ω^(ω+1)`. -/
theorem pureSecondCut_le_canonicalAnswer : PureSecondCut ≤ canonicalAnswer 2 := by
  let F := gridEmbedding (n := 2) (by decide)
  let H : Set.Iio PureSecondCut → canonicalRange 2 := fun x => ⟨(F x).val, (F x).property.1⟩
  have hH : ∀ x ∈ (Set.univ : Set (Set.Iio PureSecondCut)), ∀ y ∈ Set.univ,
      x.val < y.val → H x < H y := fun x _ y _ hxy => by
    show (F x).val < (F y).val
    exact F.strictMono hxy
  apply le_of_forall_lt
  intro α hα
  have hdown : ∀ s ∈ (Set.univ : Set (Set.Iio PureSecondCut)), ∀ β < s.val,
      ∃ t ∈ (Set.univ : Set (Set.Iio PureSecondCut)), t.val = β :=
    fun s _ β hβ => ⟨⟨β, hβ.trans s.property⟩, Set.mem_univ _, rfl⟩
  exact rank_lt_answer_of_strictMono (fun s : Set.Iio PureSecondCut => s.val) Set.univ hdown H hH
    (s := ⟨α, hα⟩) (Set.mem_univ _)

theorem pureSecondCut_eq' : PureSecondCut = (ω : Ord) ^ (ω : Ord) * ω := pureSecondCut_eq

/-- The encoder is unconditionally defined on every source of rank below `ω^(ω+1)`. -/
theorem lt_answer_of_lt_pureSecondCut {x : U} (h : U.t x < PureSecondCut) :
    U.t x < canonicalAnswer 2 := h.trans_le pureSecondCut_le_canonicalAnswer

end LogicUnity.CrossRepo.RnEncoderUnitForest

#print axioms LogicUnity.CrossRepo.RnEncoderUnitForest.hasValueU_iff
#print axioms LogicUnity.CrossRepo.RnEncoderUnitForest.encoder_lim
#print axioms LogicUnity.CrossRepo.RnEncoderUnitForest.encoder_lim_iSup
#print axioms LogicUnity.CrossRepo.RnEncoderUnitForest.eq_encoder_of_recursion
#print axioms LogicUnity.CrossRepo.RnEncoderUnitForest.exists_strictMono_iff
#print axioms LogicUnity.CrossRepo.RnEncoderUnitForest.total_encoder
#print axioms LogicUnity.CrossRepo.RnEncoderUnitForest.pureSecondCut_le_canonicalAnswer
