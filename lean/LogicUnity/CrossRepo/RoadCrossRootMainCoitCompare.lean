import LogicUnity.CrossRepo.RoadCrossRootMainCoitIterate

/-!
# Two small structures with one measure each, compared at a regular cardinal

* `compare`: if both frames have fewer than θ functions, θ regular and uncountable, then both iterates
  have the ordinals below θ, and a set of ordinals that has a name in both is large in both or in neither.
* `size_needed`: at θ = ℵ₁, with one normal measure for both structures, the statement is false if one
  frame has ℵ₁ functions.
* `countable_stage_fails`: at each countable stage it is false for two countable frames. This has content at
  limit stages only: at the stage 0 and at stages with a last index one frame already disagrees with itself.
  So the agreement is not automatic at limit stages, unlike `StageAgreed`.
* `initial_part`: if levels of one hierarchy that is defined from the measure are contained in the sets of the
  two iterates, the lower level is a part of the higher one. This is a hypothesis on the structures.
-/

namespace LogicUnity.CrossRepo.MainCoit
open Cardinal Ordinal Order Set
open SubtleOmega MixedIter

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### Agreement on the common sets -/

section Compare
variable {Ω Λ : Type u} [LinearOrder Ω] [WellFoundedLT Ω] [LinearOrder Λ] [WellFoundedLT Λ]
  {θ : Cardinal.{u}} (F : Frame Ω) (U : NormalMeasure Ω) (H : Frame Λ) (V : NormalMeasure Λ)
  {n m : ℕ} (S : (Fin n → Ω) → Set Ω) (a : Fin n ↪o Stage θ)
  (T : (Fin m → Λ) → Set Λ) (b : Fin m ↪o Stage θ)

/-- If the first set is a part of the second, the second is large when the first is. -/
theorem compare_sub (r : θ.IsRegular) (h : ℵ₀ < θ) (f : #F.fn < θ) (g : #H.fn < θ)
    (e : F.shadow U S a ⊆ H.shadow V T b) (l : Large U S a) : Large V T b := by
  obtain ⟨C, hC, s⟩ := (large_iff_club F U S a r h f).mp l
  exact (large_iff_club H V T b r h g).mpr ⟨C, hC, s.trans e⟩

/-- **Comparison at θ.** Two frames, each with a normal measure and fewer than θ functions; θ regular and
uncountable. Both iterates have height θ, and the image measures agree on the common sets. -/
theorem compare (r : θ.IsRegular) (h : ℵ₀ < θ) (f : #F.fn < θ) (g : #H.fn < θ) :
    F.height U (Stage θ) = θ.ord ∧ H.height V (Stage θ) = θ.ord ∧
      (F.shadow U S a = H.shadow V T b → (Large U S a ↔ Large V T b)) :=
  ⟨type_iter F U h f, type_iter H V h g, fun e =>
    ⟨compare_sub F U H V S a T b r h f g e.subset, compare_sub H V F U T b S a r h g f e.superset⟩⟩

end Compare

/-! ### All functions: the iterate of the library -/

section Full
variable {Ω : Type u} [LinearOrder Ω] (U : NormalMeasure Ω)

/-- The frame of all functions of finitely many variables. -/
def full (Ω : Type u) : Frame Ω := ⟨univ, trivial⟩

/-- With all functions the iterate is the whole iterated ultrapower `Power U I` of the library. -/
theorem iter_full {I : Type u} [LinearOrder I] : (full Ω).iter U I = Set.univ := by
  refine eq_univ_of_forall fun p => ?_
  let K := support (uniform U I) p
  let a : Fin K.card ↪o I := K.orderEmbOfFin rfl
  obtain ⟨q, hq, -⟩ := descend (uniform U _) (uniform U I) (up_strict a) (fun _ => rfl) p (by
    intro j hj
    obtain ⟨i, hi⟩ : j ∈ range a := by rw [Finset.range_orderEmbOfFin]; exact hj
    exact ⟨⟨i⟩, hi⟩)
  refine ⟨⟨K.card, fun t => (out _ q).f fun i => t i.down⟩, trivial, a, ?_⟩
  rw [← hq]
  unfold point
  congr 1
  exact (mk_out _ q).symm.trans ((mk_eq _).mpr (ae_of_forall _ fun _ => rfl))

/-- If θ is uncountable and larger than the number of functions Ωⁿ → Ω, the order type of the iterated
ultrapower along θ is θ. For θ regular the image measure is then the club filter, by `large_iff_club`. -/
theorem type_full [WellFoundedLT Ω] {θ : Cardinal.{u}} (h : ℵ₀ < θ)
    (f : #(Σ n : ℕ, (Fin n → Ω) → Ω) < θ) : stages U θ.ord = θ.ord := by
  have e : (full Ω).height U (Stage θ) = typeLT (Power U (Stage θ)) := by
    let g : (full Ω).iter U (Stage θ) ≃o Power U (Stage θ) :=
      ⟨Equiv.subtypeUnivEquiv fun p => by rw [iter_full U]; exact mem_univ p, Iff.rfl⟩
    exact g.toRelIsoLT.ordinalType_congr
  have t := type_iter (full Ω) U h (by simpa [full] using f)
  exact e.symm.trans t

end Full

/-! ### The size condition is needed -/

section Example
variable {Ω : Type u} [LinearOrder Ω]

/-- The identity and the constants in C. -/
def constFrame (C : Set Ω) : Frame Ω where
  fn := insert ⟨1, fun s => s 0⟩ ((fun d => ⟨0, fun _ => d⟩) '' C)
  id_mem := Set.mem_insert _ _

theorem constFrame_card (C : Set Ω) : #(constFrame C).fn ≤ #C + 1 :=
  mk_insert_le.trans (by gcongr; exact mk_image_le)

variable (U : NormalMeasure Ω) {I : Type u} [LinearOrder I]

theorem point_const (d : Ω) (a : Fin 0 ↪o I) : point U (fun _ => d) a = konst (uniform U I) d :=
  (eq_iff_ae _ _ _).mpr (((val_point U (fun _ : Fin 0 → Ω => d) a).inter
    (val_konst (uniform U I) d)).mono fun _ e => Eq.trans e.1 (Eq.symm e.2))

theorem point_id (a : Fin 1 ↪o I) : point U (fun s => s 0) a = seed (uniform U I) (a 0) :=
  (eq_iff_ae _ _ _).mpr (((val_point U (fun s : Fin 1 → Ω => s 0) a).inter
    (val_seed (uniform U I) (a 0))).mono fun _ e => Eq.trans e.1 (Eq.symm e.2))

def noArg : Fin 0 ↪o I := OrderEmbedding.ofStrictMono (fun i => i.elim0) fun i => i.elim0

theorem mem_constFrame (C : Set Ω) (p : (constFrame C).iter U I) :
    (∃ i, p = (constFrame C).seedAt U i) ∨ ∃ d ∈ C, p.1 = konst (uniform U I) d := by
  obtain ⟨p, x, hx, a, rfl⟩ := p
  rcases hx with rfl | ⟨d, hd, rfl⟩
  · exact .inl ⟨a 0, Subtype.ext (point_id U a)⟩
  · exact .inr ⟨d, hd, point_const U d a⟩

variable [WellFoundedLT Ω] [WellFoundedLT I]

/-- The value of a constant below c. -/
noncomputable def constAt (c : Ω) (d : Iio c) : (constFrame (Iio c)).iter U I :=
  ⟨konst (uniform U I) d.1, _, Set.mem_insert_of_mem _ ⟨d.1, d.2, rfl⟩, noArg, (point_const U d.1 _).symm⟩

theorem constAt_lt (c : Ω) {d e : Iio c} : constAt U (I := I) c d < constAt U c e ↔ d < e :=
  konst_lt (uniform U I)

/-- The constants are the first part of the iterate. -/
noncomputable def constSeg (c : Ω) :
    InitialSeg ((· < ·) : Iio c → Iio c → Prop) ((· < ·) : (constFrame (Iio c)).iter U I → _ → Prop) where
  toRelEmbedding := (OrderEmbedding.ofStrictMono _ fun _ _ l => (constAt_lt U (I := I) c).mpr l).ltEmbedding
  mem_range_of_rel' := by
    intro d p l
    change p < constAt U c d at l
    rcases mem_constFrame U _ p with ⟨i, rfl⟩ | ⟨e, he, q⟩
    · exact absurd l (not_lt.mpr (konst_lt_seed (uniform U I) d.1 i).le)
    · exact ⟨⟨e, he⟩, Subtype.ext q.symm⟩

theorem shadow_const (c : Ω) :
    (constFrame (Iio c)).shadow U (fun _ => Iio c) (noArg (I := I)) = Iio (typeLT (Iio c)) := by
  have place (d : Iio c) : (constFrame (Iio c)).pos U (constAt U (I := I) c d) = typein (α := Iio c) (· < ·) d :=
    typein_apply (constSeg U c) d
  ext o
  constructor
  · rintro ⟨p, m, rfl⟩
    rcases mem_constFrame U _ p with ⟨i, rfl⟩ | ⟨d, hd, q⟩
    · have m' : seed (uniform U I) i < konst (uniform U I) c := (lt_iff_ae _ _ _).mpr
        ((m.inter (val_konst (uniform U I) c)).mono fun s (e : _ ∧ _) => by
          change val _ _ s < val _ _ s
          rw [show val _ (konst _ c) s = c from e.2]; exact e.1)
      exact absurd m' (not_lt.mpr (konst_lt_seed (uniform U I) c i).le)
    · have : p = constAt U c ⟨d, hd⟩ := Subtype.ext q
      rw [this, place]
      exact typein_lt_type _ _
  · intro ho
    obtain ⟨d, rfl⟩ := typein_surj (α := Iio c) (· < ·) ho
    refine ⟨constAt U c d, ?_, place d⟩
    exact (val_konst (uniform U I) d.1).mono fun s e => by
      change val (uniform U I) (konst (uniform U I) d.1) s < c
      rw [show val (uniform U I) (konst (uniform U I) d.1) s = d.1 from e]; exact d.2

theorem shadow_all : (constFrame (∅ : Set Ω)).shadow U (fun _ => univ) (noArg (I := I)) =
    Iio (typeLT I) := by
  have onto : Function.Surjective ((constFrame (∅ : Set Ω)).seedAt U (I := I)) := by
    intro p
    rcases mem_constFrame U _ p with ⟨i, rfl⟩ | ⟨d, hd, -⟩
    · exact ⟨i, rfl⟩
    · exact hd.elim
  have t : (constFrame (∅ : Set Ω)).height U I = typeLT I :=
    (RelIso.ofSurjective (OrderEmbedding.ofStrictMono _
      ((constFrame (∅ : Set Ω)).seedAt_strict U (I := I))).ltEmbedding onto).ordinalType_congr.symm
  rw [← t]
  ext o
  constructor
  · rintro ⟨p, -, rfl⟩
    exact Frame.pos_lt_height _ _ _
  · intro ho
    obtain ⟨p, e⟩ := Frame.pos_onto _ U ho
    exact ⟨p, ae_of_forall _ fun _ => mem_univ _, e⟩

/-- One measure, two frames: the identity alone, and the identity with the constants below c. At a stage
of the order type of c, the set of all ordinals of the first iterate is a bounded set of the second. -/
theorem disagree (c : Ω) (e : typeLT I = typeLT (Iio c)) :
    (constFrame (∅ : Set Ω)).shadow U (fun _ => univ) (noArg (I := I)) =
      (constFrame (Iio c)).shadow U (fun _ => Iio c) (noArg (I := I)) ∧
    Large U (fun _ => univ) (noArg (I := I)) ∧ ¬ Large U (fun _ => Iio c) (noArg (I := I)) := by
  refine ⟨by rw [shadow_all, shadow_const, e], ae_of_forall _ fun _ => Filter.univ_mem, fun l => ?_⟩
  obtain ⟨s, m⟩ := l.ne
  obtain ⟨x, h1, h2⟩ := U.U.nonempty_of_mem (U.U.inter_mem m (U.tail c))
  exact lt_asymm (show x < c from h1) h2

include U in
/-- A normal measure lives on more than ω₁ points: some point has uncountably many points below. -/
theorem uncountable_below : ∃ x : Ω, ¬ (Iio x).Countable := by
  by_contra no
  push Not at no
  obtain ⟨x₀, -⟩ := U.U.nonempty_of_mem Filter.univ_mem
  have ex (x : Ω) : ∃ f : ℕ → Ω, Iio x ⊆ range f :=
    ⟨_, subset_range_enumerate (no x) x₀⟩
  choose f hf using ex
  let g (k : ℕ) (x : Ω) : Ω := if f x k < x then f x k else x₀
  have reg (k : ℕ) {x : Ω} (hx : x₀ < x) : g k x < x := by
    by_cases h : f x k < x
    · simp [g, h]
    · simpa [g, h] using hx
  have fix (k : ℕ) : ∃ c, {x | g k x = c} ∈ U.U :=
    TriplesMeasureSeeds.fodor U (Filter.mem_of_superset (U.tail x₀) fun x hx => reg k hx)
  choose c hc using fix
  have big := U.U.inter_mem (U.countable _ hc) (U.tail x₀)
  obtain ⟨x, hx, -⟩ := U.above big x₀
  obtain ⟨y, hy, xy⟩ := U.above big x
  obtain ⟨k, hk⟩ := hf y xy
  have e1 : g k y = x := by
    have : f y k < y := by rw [hk]; exact xy
    simp only [g, if_pos this]; exact hk
  have e2 : g k y = c k := mem_iInter.mp hy.1 k
  have e3 : g k x = c k := mem_iInter.mp hx.1 k
  have := reg k hx.2
  rw [e3, ← e2, e1] at this
  exact lt_irrefl _ this

theorem typein_segment (c : Ω) : typein (α := Ω) (· < ·) c = typeLT (Iio c) :=
  typein_top (PrincipalSeg.ofElement _ c)

include U in
/-- Every ordinal up to ω₁ is the order type of the points below some point. -/
theorem segment_of_type {α : Ordinal.{u}} (h : α ≤ (ℵ₁ : Cardinal.{u}).ord) :
    ∃ c : Ω, typeLT (Iio c) = α := by
  obtain ⟨x, hx⟩ := uncountable_below U
  have l : (ℵ₁ : Cardinal.{u}).ord ≤ typein (α := Ω) (· < ·) x := by
    rw [ord_le, typein_segment, card_type]
    by_contra c
    exact hx (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp (not_le.mp c)))
  obtain ⟨c, hc⟩ := typein_surj (α := Ω) (· < ·) ((h.trans l).trans_lt (typein_lt_type _ x))
  exact ⟨c, (typein_segment c).symm.trans hc⟩

/-- Some set of ordinals has a name in both iterates along I, is large in the first and not in the second.
Both use the same measure. -/
def Disagree (F H : Frame Ω) (I : Type u) [LinearOrder I] [WellFoundedLT I] : Prop :=
  ∃ (n m : ℕ) (S : (Fin n → Ω) → Set Ω) (a : Fin n ↪o I) (T : (Fin m → Ω) → Set Ω) (b : Fin m ↪o I),
    F.shadow U S a = H.shadow U T b ∧ Large U S a ∧ ¬ Large U T b

/-- **The size condition cannot be dropped, nor weakened to "at most θ".** For every normal measure, at
θ = ℵ₁: a frame with one function and a frame with at most ℵ₁ functions disagree. -/
theorem size_needed : ∃ F H : Frame Ω, #F.fn ≤ 1 ∧ #H.fn ≤ ℵ₁ ∧
    Disagree U F H (Stage (ℵ₁ : Cardinal.{u})) := by
  obtain ⟨c, hc⟩ := segment_of_type U (Ω := Ω) le_rfl
  refine ⟨constFrame ∅, constFrame (Iio c), (constFrame_card _).trans (by simp),
    (constFrame_card _).trans ?_, 0, 0, _, _, _, _, disagree U c ((type_toType _).trans hc.symm)⟩
  have : #(Iio c) = ℵ₁ := by rw [← card_type (α := Iio c) (· < ·), hc, card_ord]
  rw [this]
  exact (add_one_eq (aleph0_le_aleph 1)).le

/-- **At a countable stage the agreement fails for countable frames**, at limit stages too. (At other stages one
frame already disagrees with itself, so the content is at limit stages.) By `compare` the same two frames agree at ℵ₁. -/
theorem countable_stage_fails {α : Ordinal.{u}} (h : α < (ℵ₁ : Cardinal.{u}).ord) :
    ∃ F H : Frame Ω, #F.fn < ℵ₁ ∧ #H.fn < ℵ₁ ∧ Disagree U F H α.ToType := by
  obtain ⟨c, hc⟩ := segment_of_type U (Ω := Ω) h.le
  have one : (1 : Cardinal.{u}) < ℵ₁ := one_lt_aleph0.trans aleph0_lt_aleph_one
  refine ⟨constFrame ∅, constFrame (Iio c), (constFrame_card _).trans_lt (by simp),
    (constFrame_card _).trans_lt ?_, 0, 0, _, _, _, _, disagree U c ((type_toType _).trans hc.symm)⟩
  refine add_lt_of_lt aleph0_lt_aleph_one.le ?_ one
  rw [← card_type (α := Iio c) (· < ·), hc]
  exact lt_ord.mp h

/-- For countable frames, all stages together: the least stage that works for every pair is ℵ₁. -/
theorem countable_frames_agree {F H : Frame Ω} (f : #F.fn < ℵ₁) (h : #H.fn < ℵ₁) :
    ¬ Disagree U F H (Stage (ℵ₁ : Cardinal.{u})) := by
  rintro ⟨n, m, S, a, T, b, e, l, nl⟩
  exact nl (((compare F U H U S a T b isRegular_aleph_one aleph0_lt_aleph_one f h).2.2 e).mp l)

end Example

/-! ### When one iterate is a part of the other -/

section Hierarchy
variable {X : Type*}

/-- A hierarchy of sets over a predicate N. Each step adds what the operation G makes of the earlier level
and of the part of N in it. -/
def lev (G : Set X → Set X → Set X) (N : Set X) (α : Ordinal.{u}) : Set X :=
  ⋃ β : Iio α, lev G N β.1 ∪ G (lev G N β.1) (N ∩ lev G N β.1)
termination_by α
decreasing_by all_goals exact β.2

theorem lev_mono (G : Set X → Set X → Set X) (N : Set X) {α β : Ordinal.{u}} (h : α ≤ β) :
    lev G N α ⊆ lev G N β := by
  rcases h.lt_or_eq with l | rfl
  · intro x hx
    rw [lev]
    exact mem_iUnion.mpr ⟨⟨α, l⟩, .inl hx⟩
  · exact subset_rfl

/-- A level depends only on the predicate inside it. -/
theorem lev_local (G : Set X → Set X → Set X) {N M : Set X} : ∀ α : Ordinal.{u},
    (∀ x ∈ lev G N α, (x ∈ N ↔ x ∈ M)) → lev G N α = lev G M α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro h
    have e (β : Iio α) : lev G N β.1 = lev G M β.1 :=
      ih β.1 β.2 fun x hx => h x (lev_mono G N (le_of_lt β.2) hx)
    have k (β : Iio α) : N ∩ lev G N β.1 = M ∩ lev G M β.1 := by
      rw [← e β]
      ext x
      exact ⟨fun m => ⟨(h x (lev_mono G N (le_of_lt β.2) m.2)).mp m.1, m.2⟩,
        fun m => ⟨(h x (lev_mono G N (le_of_lt β.2) m.2)).mpr m.1, m.2⟩⟩
    rw [lev, lev]
    exact iUnion_congr fun β => by rw [k β, e β]

end Hierarchy

section Initial
variable {Ω Λ : Type u} [LinearOrder Ω] [WellFoundedLT Ω] [LinearOrder Λ] [WellFoundedLT Λ]
  {θ : Cardinal.{u}}

/-- The sets of ordinals with a name in the iterate. -/
def named (F : Frame Ω) (U : NormalMeasure Ω) (θ : Cardinal.{u}) : Set (Set Ordinal.{u}) :=
  {X | ∃ (n : ℕ) (S : (Fin n → Ω) → Set Ω) (a : Fin n ↪o Stage θ), X = F.shadow U S a}

/-- The image measure on them. -/
def measured (F : Frame Ω) (U : NormalMeasure Ω) (θ : Cardinal.{u}) : Set (Set Ordinal.{u}) :=
  {X | ∃ (n : ℕ) (S : (Fin n → Ω) → Set Ω) (a : Fin n ↪o Stage θ), X = F.shadow U S a ∧ Large U S a}

/-- The sets that contain a club of θ. -/
def clubs (θ : Cardinal.{u}) : Set (Set Ordinal.{u}) := {X | ∃ C, ClubIn θ C ∧ C ⊆ X}

theorem measured_iff (F : Frame Ω) (U : NormalMeasure Ω) (r : θ.IsRegular) (h : ℵ₀ < θ) (f : #F.fn < θ)
    {X : Set Ordinal.{u}} (hX : X ∈ named F U θ) : X ∈ measured F U θ ↔ X ∈ clubs θ := by
  constructor
  · rintro ⟨n, S, a, rfl, l⟩
    exact (large_iff_club F U S a r h f).mp l
  · intro c
    obtain ⟨n, S, a, rfl⟩ := hX
    exact ⟨n, S, a, rfl, (large_iff_club F U S a r h f).mpr c⟩

/-- If a family of sets of the iterate is a level of a hierarchy over the image measure, it is the same
level over the club filter. -/
theorem level_club (F : Frame Ω) (U : NormalMeasure Ω) (r : θ.IsRegular) (h : ℵ₀ < θ) (f : #F.fn < θ)
    (G : Set (Set Ordinal.{u}) → Set (Set Ordinal.{u}) → Set (Set Ordinal.{u})) (α : Ordinal.{u})
    (s : lev G (measured F U θ) α ⊆ named F U θ) :
    lev G (measured F U θ) α = lev G (clubs θ) α :=
  lev_local G α fun _ hx => measured_iff F U r h f (s hx)

/-- **One is an initial part of the other.** Hypothesis: the levels α and β of one hierarchy, each over
the image measure of its iterate, are contained in the families of named sets. Then the lower level is a part of the
higher one, with the same measure. If the families are these levels, this speaks about the families. For models of
the form L[U] that is a theorem; the frames here do not give it. -/
theorem initial_part (F : Frame Ω) (U : NormalMeasure Ω) (H : Frame Λ) (V : NormalMeasure Λ)
    (r : θ.IsRegular) (h : ℵ₀ < θ) (f : #F.fn < θ) (g : #H.fn < θ)
    (G : Set (Set Ordinal.{u}) → Set (Set Ordinal.{u}) → Set (Set Ordinal.{u})) {α β : Ordinal.{u}}
    (s : lev G (measured F U θ) α ⊆ named F U θ) (t : lev G (measured H V θ) β ⊆ named H V θ)
    (l : α ≤ β) :
    lev G (measured F U θ) α ⊆ lev G (measured H V θ) β ∧
      ∀ X ∈ lev G (measured F U θ) α, (X ∈ measured F U θ ↔ X ∈ measured H V θ) := by
  have sub : lev G (measured F U θ) α ⊆ lev G (measured H V θ) β := by
    rw [level_club F U r h f G α s, level_club H V r h g G β t]
    exact lev_mono G _ l
  exact ⟨sub, fun X hX => (measured_iff F U r h f (s hX)).trans
    (measured_iff H V r h g (t (sub hX))).symm⟩

/-- The hypotheses of `initial_part` can hold with two different levels: the first level has the set of all
ordinals below θ, the second one adds the empty set when the first is large. -/
theorem initial_part_witness (F : Frame Ω) (U : NormalMeasure Ω) (h : ℵ₀ < θ) (f : #F.fn < θ) :
    ∃ G, lev G (measured F U θ) (1 : Ordinal.{u}) ⊆ named F U θ ∧
      lev G (measured F U θ) (2 : Ordinal.{u}) ⊆ named F U θ ∧
      lev G (measured F U θ) (1 : Ordinal.{u}) ≠ lev G (measured F U θ) (2 : Ordinal.{u}) := by
  let A : Set Ordinal.{u} := Iio θ.ord
  let G (_ N : Set (Set Ordinal.{u})) : Set (Set Ordinal.{u}) := insert A {X | X = ∅ ∧ A ∈ N}
  have all : F.shadow U (fun _ => univ) (noArg (I := Stage θ)) = A := by
    ext o
    constructor
    · rintro ⟨p, -, rfl⟩
      exact pos_lt_theta F U h f p
    · intro ho
      obtain ⟨p, e⟩ := F.pos_onto U (I := Stage θ) (by rw [type_iter F U h f]; exact ho)
      exact ⟨p, ae_of_forall _ fun _ => mem_univ _, e⟩
  have none : F.shadow U (fun _ => ∅) (noArg (I := Stage θ)) = ∅ := by
    ext o
    refine ⟨?_, fun x => x.elim⟩
    rintro ⟨p, m, -⟩
    obtain ⟨s, hs⟩ := m.ne
    exact hs
  have nA : A ∈ named F U θ := ⟨0, _, _, all.symm⟩
  have mA : A ∈ measured F U θ := ⟨0, _, _, all.symm, ae_of_forall _ fun _ => Filter.univ_mem⟩
  have nE : (∅ : Set Ordinal.{u}) ∈ named F U θ := ⟨0, _, _, none.symm⟩
  have inG (α : Ordinal.{u}) : lev G (measured F U θ) α ⊆ named F U θ := by
    intro X hX
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      rw [lev] at hX
      obtain ⟨β, hX | rfl | ⟨rfl, -⟩⟩ := mem_iUnion.mp hX
      · exact ih β.1 β.2 hX
      · exact nA
      · exact nE
  have zero : lev G (measured F U θ) (0 : Ordinal.{u}) = ∅ := by
    rw [lev]; simp
  have one : lev G (measured F U θ) (1 : Ordinal.{u}) = {A} := by
    rw [lev]
    ext X
    constructor
    · intro hX
      obtain ⟨⟨β, hβ⟩, hX⟩ := mem_iUnion.mp hX
      obtain rfl : β = 0 := Order.lt_one_iff.mp hβ
      rw [zero] at hX
      rcases hX with hX | rfl | ⟨-, hX, hX'⟩
      · exact hX.elim
      · rfl
      · exact hX'.elim
    · rintro rfl
      exact mem_iUnion.mpr ⟨⟨0, mem_Iio.mpr zero_lt_one⟩, .inr (.inl rfl)⟩
  refine ⟨G, inG 1, inG 2, fun e => ?_⟩
  have : (∅ : Set Ordinal.{u}) ∈ lev G (measured F U θ) (2 : Ordinal.{u}) := by
    rw [lev]
    refine mem_iUnion.mpr ⟨⟨1, mem_Iio.mpr one_lt_two⟩, .inr (.inr ⟨rfl, mA, ?_⟩)⟩
    rw [one]; rfl
  rw [← e, one] at this
  have z : (0 : Ordinal.{u}) ∈ A := by
    change (0 : Ordinal.{u}) < θ.ord
    rw [← ord_zero]; exact ord_lt_ord.mpr (aleph0_pos.trans h)
  rw [← (show (∅ : Set Ordinal.{u}) = A from this)] at z
  exact z

end Initial
end LogicUnity.CrossRepo.MainCoit
