import LogicUnity.CrossRepo.RoadCrossRootMainTrackOrd

/-!
# Track A over all linear orders: which families have such a form

A form of a family over ℕ is a family over all orders with the laws whose part over ℕ is the given one.
Every family with the laws over ℕ has a form (`hasForm_iff`), so the pins, the tables and the idempotents have
one. A form with the support condition of a predilator (a name lives over its support) is a stronger demand: for
these three it exists iff `Limit.Exact` holds for the initial model (`four_whole_iff`), and there is only one such
family with the laws, up to natural isomorphism, the critical names.

Forms preserve well-orders iff the critical predilator is a dilator (`wf_iff`), whatever the family is.
The law on the repeated witness follows from the other laws iff `Limit.Exact` holds (`reuse_follows_iff`).
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison RealizeLaverLists
open JointPinsRoom.Full
open JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
open RnDilatorIteratedCollapse (Predilator idEmb compEmb)
open Limit (skipEmb)

universe u v w

variable {H : Leveled}

/-! ### Parts of the critical names -/

/-- A part of the critical names over all orders. -/
noncomputable def part (P : ∀ (X : Type) [LinearOrder X], (ordCritical H).Name X → Prop)
    (m : ∀ {X Y : Type} [LinearOrder X] [LinearOrder Y] (p : X ↪o Y) x, P X x → P Y ((ordCritical H).map p x))
    (b : ∀ n, P ℕ ((ordCritical H).mark n)) (a : ∀ c x, P ℕ x → P ℕ ((ordCritical H).act c x)) :
    OrdFamily.{0} where
  Name X _ := {x // P X x}
  same x y := x.val = y.val
  below x y := (ordCritical H).below x.val y.val
  map p x := ⟨_,m p x.val x.property⟩
  supp x := (ordCritical H).supp x.val
  fresh x y z := (ordCritical H).fresh x.val y.val z.val
  mark n := ⟨_,b n⟩
  act c x := ⟨_,a c x.val x.property⟩

variable {P : ∀ (X : Type) [LinearOrder X], (ordCritical H).Name X → Prop}
  {m : ∀ {X Y : Type} [LinearOrder X] [LinearOrder Y] (p : X ↪o Y) x, P X x → P Y ((ordCritical H).map p x)}
  {b : ∀ n, P ℕ ((ordCritical H).mark n)} {a : ∀ c x, P ℕ x → P ℕ ((ordCritical H).act c x)}

theorem part_map : OrdMap (part P m b a) (ordCritical H) (fun _ _ x => x.val) :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => Iff.rfl,fun _ => rfl,
    fun _ _ => rfl⟩

theorem part_laws : OrdLaws H (part P m b a) := ordLaws_of_map (ordCritical_laws H) part_map

/-! ### Every family over ℕ has a form over all orders -/

section
variable {F : Family.{u}} (T : Laws H F)

/-- The names over X that come from the family: beside X there is a copy of ℕ, and the name is there a
relabelled name of the family. -/
def Laws.Comes (X : Type) [LinearOrder X] (y : (ordCritical H).Name X) : Prop :=
  ∃ (q : ℕ ↪o X ⊕ₗ ℕ) (x : F.Name),
    (ordCritical H).map (Limit.leftEmb X) y = (ordCritical H).map q (T.into x)

theorem Laws.comes_map {X Y : Type} [LinearOrder X] [LinearOrder Y] (p : X ↪o Y) (y : (ordCritical H).Name X)
    (h : T.Comes X y) : T.Comes Y ((ordCritical H).map p y) := by
  obtain ⟨q,x,e⟩ := h
  have S := ordCritical_laws H
  refine ⟨compEmb (Limit.augment p) q,x,?_⟩
  refine (S.map_comp (Limit.leftEmb Y) p y).symm.trans (Eq.trans ?_ (S.map_comp (Limit.augment p) q _).symm)
  rw [← e]
  exact (S.map_comp (Limit.augment p) (Limit.leftEmb X) y)

theorem Laws.comes_into (x : F.Name) : T.Comes ℕ (T.into x) := ⟨Limit.leftEmb ℕ,x,rfl⟩

/-- An embedding of ℕ into ℕ + ℕ whose value at n is in the first part. -/
theorem first_part {q : ℕ ↪o ℕ ⊕ₗ ℕ} {n k : ℕ} (h : q n = Limit.leftEmb ℕ k) :
    ∃ w, ∀ i ≤ n, Limit.leftEmb ℕ (routing w i) = q i := by
  have g (i : ℕ) (l : i ≤ n) : ∃ j, q i = Limit.leftEmb ℕ j := by
    have t := q.monotone l
    rw [h] at t
    generalize q i = c at t ⊢
    induction c using Lex.rec with | _ c => ?_
    cases c with
    | inl j => exact ⟨j,rfl⟩
    | inr j => exact (Sum.Lex.not_inr_le_inl t).elim
  choose! s e using g
  have mono : StrictMono (fun i => if i ≤ n then s i else s n + (i-n)) := by
    have t (i j : ℕ) (l : i < j) (r : j ≤ n) : s i < s j := by
      have v := q.strictMono l
      rw [e i (l.le.trans r),e j r] at v
      exact (Limit.leftEmb ℕ).lt_iff_lt.mp v
    intro i j l
    dsimp only
    split_ifs with x y y
    · exact t i j l y
    · rcases x.eq_or_lt with rfl|x
      · omega
      · have := t i n x le_rfl
        omega
    · omega
    · omega
  refine ⟨Limit.Stages.Hierarchy.Reindex.word mono n,fun i l => ?_⟩
  rw [e i l]
  congr 1
  change Limit.Stages.Hierarchy.Reindex.route _ i = _
  rw [Limit.Stages.Hierarchy.Reindex.match_word mono l,if_pos l]

/-- Over ℕ nothing is added. -/
theorem Laws.comes_iff (y : (ordCritical H).Name ℕ) : T.Comes ℕ y ↔ ∃ x, T.into x = y := by
  refine ⟨fun ⟨q,x,e⟩ => ?_,fun ⟨x,e⟩ => e ▸ T.comes_into x⟩
  have S := ordCritical_laws H
  have s := S.supp_same e
  rw [S.supp_map,S.supp_map] at s
  have ne : ((ordCritical H).supp (T.into x)).Nonempty := critical_support (T.into x)
  let n := ((ordCritical H).supp (T.into x)).max' ne
  have t := (Finset.ext_iff.mp s (q n)).mpr (Finset.mem_image.mpr ⟨n,Finset.max'_mem _ ne,rfl⟩)
  obtain ⟨k,-,g⟩ := Finset.mem_image.mp t
  obtain ⟨w,r⟩ := first_part g.symm
  refine ⟨F.skips w x,?_⟩
  refine (skips_map (critical_laws H) T.into_map w x).trans ((critical_skips w _).trans ?_)
  apply (S.map_iff (Limit.leftEmb ℕ) _ _).mp
  refine Eq.trans ?_ e.symm
  refine (S.map_comp (Limit.leftEmb ℕ) (routing w) _).symm.trans ?_
  exact (S.supp_iff _ _ _).mpr fun i l => r i (Finset.le_max' _ _ l)

/-- The form of a family over all orders. -/
noncomputable def Laws.extend : OrdFamily.{0} :=
  part T.Comes T.comes_map (fun n => ⟨Limit.leftEmb ℕ,F.mark n,congrArg _ (T.into_map.mark n).symm⟩)
    (fun c y h => by
      obtain ⟨x,rfl⟩ := (T.comes_iff y).mp h
      exact (T.comes_iff _).mpr ⟨F.act c x,T.into_map.act c x⟩)

theorem Laws.extend_laws : OrdLaws H T.extend := part_laws

theorem Laws.extend_map : IsMap F T.extend.atNat (fun x => ⟨T.into x,T.comes_into x⟩) :=
  IsMap.cancel (critical_laws H) T.into_map (part_map.atNat) fun _ => rfl

theorem Laws.extend_onto (y : T.extend.atNat.Name) :
    ∃ x, T.extend.atNat.same (⟨T.into x,T.comes_into x⟩ : T.extend.atNat.Name) y :=
  (T.comes_iff y.val).mp y.property

end

variable (H) in
/-- F is, up to equality of names, the part over ℕ of a family over all orders with the laws. -/
def HasForm (F : Family.{u}) : Prop :=
  ∃ G : OrdFamily.{0}, OrdLaws H G ∧ ∃ f, IsMap F G.atNat f ∧ ∀ y, ∃ x, G.atNat.same (f x) y

variable (H) in
/-- The same with the support condition of a predilator. -/
def HasWholeForm (F : Family.{u}) : Prop :=
  ∃ G : OrdFamily.{0}, OrdLaws H G ∧ G.Whole ∧ ∃ f, IsMap F G.atNat f ∧ ∀ y, ∃ x, G.atNat.same (f x) y

/-- **The laws over ℕ are exactly what is left over ℕ of the laws over all orders.** -/
theorem hasForm_iff (F : Family.{u}) : HasForm H F ↔ Laws H F :=
  ⟨fun ⟨_,T,_,m,_⟩ => laws_of_map T.atNat m,fun T => ⟨_,T.extend_laws,_,T.extend_map,T.extend_onto⟩⟩

theorem IsMap.comp {F : Family.{u}} {G : Family.{v}} {K : Family.{w}} {f : F.Name → G.Name}
    {g : G.Name → K.Name} (T : Laws H K) (n : IsMap G K g) (m : IsMap F G f) : IsMap F K (g ∘ f) where
  same _ _ := (n.same _ _).trans (m.same _ _)
  below _ _ := (n.below _ _).trans (m.below _ _)
  act c x := T.equiv.trans ((n.same _ _).mpr (m.act c x)) (n.act c _)
  skip i x := T.equiv.trans ((n.same _ _).mpr (m.skip i x)) (n.skip i _)
  mark k := T.equiv.trans ((n.same _ _).mpr (m.mark k)) (n.mark k)
  supp x := (n.supp _).trans (m.supp x)
  fresh _ _ _ := (n.fresh _ _ _).trans (m.fresh _ _ _)

/-- A family has a form with the support condition iff it has a name for every critical name over ℕ. -/
theorem Laws.whole_iff {F : Family.{u}} (T : Laws H F) :
    HasWholeForm H F ↔ ∀ y : Critical H, ∃ x, T.into x = y := by
  constructor
  · rintro ⟨G,S,h,f,m,o⟩ y
    obtain ⟨g,e⟩ := S.whole_iff.mp h ℕ y
    obtain ⟨x,d⟩ := o g
    refine ⟨x,?_⟩
    rw [← T.into_unique (IsMap.comp (critical_laws H) S.into_map.atNat m)]
    exact ((S.into_map.same _ _).mpr d).trans e
  · exact fun h => ⟨_,ordCritical_laws H,ordCritical_whole H,_,T.into_map,h⟩

/-! ### The four families -/

variable (H)

/-- **All four families have a form over all orders.** -/
theorem four_hasForm (k : Kind) : HasForm H (four H k) := (hasForm_iff _).mpr (four_laws H k)

theorem dilators_whole : HasWholeForm H (four H .dilators) :=
  ⟨_,ordCritical_laws H,ordCritical_whole H,id,
    ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,
      fun _ _ _ => Iff.rfl⟩,fun y => ⟨y,rfl⟩⟩

variable {H} in
theorem Laws.whole_exact {F : Family.{u}} (T : Laws H F) (h : ∀ x, ∃ n, F.same x (F.mark n)) :
    HasWholeForm H F ↔ Limit.Exact (D := initial H) (root H) := by
  rw [T.whole_iff,← Limit.onto_iff]
  constructor
  · intro o y
    obtain ⟨x,rfl⟩ := o y
    obtain ⟨n,e⟩ := h x
    exact ⟨n,(T.into_map.mark n).symm.trans ((T.into_map.same _ _).mpr e).symm⟩
  · intro o y
    obtain ⟨n,rfl⟩ := o y
    exact ⟨F.mark n,T.into_map.mark n⟩

/-- **Pins, tables and idempotents have a form with the support condition of a predilator iff the open question
`Limit.Exact` has a positive answer.** -/
theorem four_whole_iff (k : Kind) (h : k ≠ .dilators) :
    HasWholeForm H (four H k) ↔ Limit.Exact (D := initial H) (root H) := by
  refine (four_laws H k).whole_exact ?_
  cases k with
  | patterns => exact pins_marks H
  | tables => exact tables_marks H
  | idempotents => exact idempotents_marks H
  | dilators => exact (h rfl).elim

/-- The forms of the four families over all orders. -/
noncomputable def fourOrd (k : Kind) : OrdFamily.{0} := (four_laws H k).extend

/-- **The common construction over all orders, for the four families.** -/
theorem fourOrd_common : OrdCommon H (fourOrd H) := (ordCommon_iff _).mpr fun k => (four_laws H k).extend_laws

/-- Without the support condition a form is not determined by the part over ℕ: the critical names over infinite
orders only are another form of the critical names. -/
theorem forms_not_unique : ∃ G : OrdFamily.{0}, OrdLaws H G ∧
    (∃ f, IsMap (critical H) G.atNat f ∧ ∀ y, ∃ x, G.atNat.same (f x) y) ∧
    IsEmpty (G.Name Unit) ∧ Nonempty ((ordCritical H).Name Unit) := by
  refine ⟨part (H := H) (fun X _ _ => Infinite X)
    (fun p _ h => haveI := h; Infinite.of_injective p p.injective) (fun _ => inferInstance)
    (fun _ _ h => h),part_laws,⟨fun x => ⟨x,inferInstance⟩,?_,fun y => ⟨y.val,rfl⟩⟩,?_,
      ⟨Limit.axis (D := initial H) (root H) ()⟩⟩
  · exact ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,
      fun _ _ _ => Iff.rfl⟩
  · exact ⟨fun x => (not_infinite_iff_finite.mpr inferInstance) x.property⟩

/-! ### Well-foundedness -/

variable {H}

/-- **A family with the laws is well-founded over every well-order iff the critical predilator is a dilator.**
This holds for every family, also for one whose names over ℕ are all marks. -/
theorem OrdLaws.wf_iff {G : OrdFamily.{u}} (T : OrdLaws H G) :
    (∀ (X : Type) [LinearOrder X] [WellFoundedLT X], WellFounded (G.below (X := X))) ↔
      Limit.CountableTest (D := initial H) (root H) := by
  constructor
  · intro h
    refine (Limit.realizes_iff _).mp ((Limit.preserves_iff _).mp fun X _ _ => ?_)
    let f (o : Limit.Obj (D := initial H) (root H) X) : G.Name (Limit.Room X ⊕ₗ ℕ) :=
      G.map (Limit.generated o).choose_spec.choose (G.mark (Limit.generated o).choose)
    have e (o : Limit.Obj (D := initial H) (root H) X) :
        T.into _ (f o) = (ordCritical H).map (Limit.Faces.place X) o := by
      refine (T.into_map.map _ _).trans ?_
      refine Eq.trans ?_ (Limit.generated o).choose_spec.choose_spec.symm
      exact congrArg _ (T.into_map.mark _)
    haveI : WellFoundedLT (Limit.Room X ⊕ₗ ℕ) :=
      ⟨InvImage.wf ofLex (Sum.lex_wf (wellFounded_lt (α := Limit.Room X)) (wellFounded_lt (α := ℕ)))⟩
    refine ⟨Subrelation.wf ?_ (InvImage.wf f (h (Limit.Room X ⊕ₗ ℕ)))⟩
    intro x y l
    refine (T.into_map.below _ _).mp ?_
    rw [e,e]
    exact ((ordCritical_laws H).map_below _ x y).mpr l
  · intro h X _ _
    haveI := Limit.preserves (z := root H) h (X := X)
    have w : WellFounded ((ordCritical H).below (X := X)) := (wellFounded_lt (α := Limit.Obj (root H) X))
    exact Subrelation.wf (fun {x y} l => (T.into_map.below x y).mpr l) (InvImage.wf (T.into X) w)

/-- Over ℕ a family whose names are all marks is well-founded. -/
theorem Laws.wf_of_marks {F : Family.{u}} (T : Laws H F) (h : ∀ x, ∃ n, F.same x (F.mark n)) :
    WellFounded F.below := by
  choose f e using h
  refine Subrelation.wf (fun {x y} l => ?_) (InvImage.wf f Nat.lt_wfRel.wf)
  exact (T.mark_below _ _).mp (T.below_same (e x) (e y) l)

/-! ### Is the law on the repeated witness independent? -/

variable (H) in
/-- All laws of `Laws` except `reuse`. -/
structure OtherLaws (F : Family.{u}) : Prop where
  equiv : Equivalence F.same
  act_same : ∀ c {x y}, F.same x y → F.same (F.act c x) (F.act c y)
  skip_same : ∀ i {x y}, F.same x y → F.same (F.skip i x) (F.skip i y)
  below_same : ∀ {x y x' y'}, F.same x x' → F.same y y' → F.below x y → F.below x' y'
  apart : ∀ {x y}, F.same x y → ¬ F.below x y
  linear : ∀ x y, F.below x y ∨ F.same x y ∨ F.below y x
  mark_below : ∀ m n, F.below (F.mark m) (F.mark n) ↔ m < n
  mark_act : ∀ c n, F.same (F.act c (F.mark n)) (F.mark (point H c n))
  mark_skip : ∀ i n, F.same (F.skip i (F.mark n)) (F.mark (slot H i n))
  skip_below : ∀ i x y, F.below (F.skip i x) (F.skip i y) ↔ F.below x y
  faces : ∀ {i j}, i ≤ j → ∀ x, F.same (F.skip (j+1) (F.skip i x)) (F.skip i (F.skip j x))
  reached : ∀ x, ∃ w n, F.same (F.skips w x) (F.mark n)
  supp_iff : ∀ x i, i ∈ F.supp x ↔ ¬ F.same (F.skip i x) (F.skip (i+1) x)
  fresh_iff : ∀ x y z, F.fresh x y z ↔ (¬ F.below y x ∧ F.same z x) ∨ (F.below y x ∧ F.same z y)

variable (H) in
/-- The reuse law of a family. -/
def Reuse (F : Family.{u}) : Prop :=
  ∀ i c x, F.same (F.skip i (F.act c x)) (F.act (.app (orbitWord i) c) (F.skip i x))

theorem laws_split (F : Family.{u}) : Laws H F ↔ OtherLaws H F ∧ Reuse F :=
  ⟨fun T => ⟨⟨T.equiv,T.act_same,T.skip_same,T.below_same,T.apart,T.linear,T.mark_below,T.mark_act,T.mark_skip,
    T.skip_below,T.faces,T.reached,T.supp_iff,T.fresh_iff⟩,T.reuse⟩,
    fun ⟨T,r⟩ => ⟨T.equiv,T.act_same,T.skip_same,T.below_same,T.apart,T.linear,T.mark_below,T.mark_act,T.mark_skip,
      T.skip_below,T.faces,r,T.reached,T.supp_iff,T.fresh_iff⟩⟩

/-- If `Limit.Exact` holds, the other laws leave only marks. -/
theorem OtherLaws.marks {F : Family.{u}} (T : OtherLaws H F) (h : Limit.Exact (D := initial H) (root H))
    (x : F.Name) : ∃ n, F.same x (F.mark n) := by
  have E := T.equiv
  have inj (i : ℕ) (x y : F.Name) (k : F.same (F.skip i x) (F.skip i y)) : F.same x y := by
    rcases T.linear x y with l|l|l
    · exact (T.apart k ((T.skip_below i x y).mpr l)).elim
    · exact l
    · exact (T.apart (E.symm k) ((T.skip_below i y x).mpr l)).elim
  have minj (m n : ℕ) (k : F.same (F.mark m) (F.mark n)) : m = n := by
    rcases lt_trichotomy m n with l|l|l
    · exact (T.apart k ((T.mark_below m n).mpr l)).elim
    · exact l
    · exact (T.apart (E.symm k) ((T.mark_below n m).mpr l)).elim
  obtain ⟨w,n,e⟩ := T.reached x
  induction w generalizing n with
  | nil => exact ⟨n,e⟩
  | cons i w ih =>
    have k : slot H (i+1) n = slot H i n := by
      apply minj
      refine E.trans (E.symm (T.mark_skip _ n)) (E.trans (T.skip_same _ (E.symm e)) ?_)
      exact E.trans (T.faces le_rfl _) (E.trans (T.skip_same i e) (T.mark_skip i n))
    obtain ⟨m,r⟩ := h i n (fun c => c k.symm)
    refine ih m (inj i _ _ (E.trans e (E.symm (E.trans (T.mark_skip i m) ?_))))
    rw [show slot H i m = n from r]
    exact E.refl _

/-- The marks have the reuse law. -/
theorem reuse_points (i : ℕ) (c : Code) (n : ℕ) :
    slot H i (point H c n) = point H (.app (orbitWord i) c) (slot H i n) := (points_laws H).reuse i c n

/-- The arrows changed: they act on marks as before and fix every other critical name. -/
noncomputable def still : Family.{0} :=
  open Classical in
  { critical H with act := fun c x => if x ∈ Set.range (critical H).mark then (critical H).act c x else x }

theorem still_laws : OtherLaws H (still (H := H)) := by
  have T := critical_laws H
  exact ⟨T.equiv,fun _ _ _ h => congrArg _ h,T.skip_same,T.below_same,T.apart,T.linear,T.mark_below,
    fun c n => (if_pos ⟨n,rfl⟩).trans (T.mark_act c n),T.mark_skip,T.skip_below,T.faces,
    fun x => by
      obtain ⟨w,n,e⟩ := T.reached x
      refine ⟨w,n,?_⟩
      have s (w : List ℕ) : (still (H := H)).skips w x = (critical H).skips w x := by
        induction w with
        | nil => rfl
        | cons i w ih => exact congrArg ((critical H).skip i) ih
      exact (s w).trans e,T.supp_iff,T.fresh_iff⟩

theorem still_reuse (r : Reuse (still (H := H))) : Limit.Exact (D := initial H) (root H) := by
  classical
  have T := critical_laws H
  by_contra h
  rw [Limit.Exact] at h
  push Not at h
  obtain ⟨i,n,c,d⟩ := h
  -- a name x that is no mark, with the omission of i equal to the mark n
  obtain ⟨x,e⟩ : ∃ x : Critical H, (critical H).skip i x = (critical H).mark n := by
    apply (Limit.relabel_range _ _).mpr
    intro j l
    have g : j ≠ i := fun t => ((Limit.anchor_support _ n j).mp l) (t ▸ c)
    exact (JointPinsRoom.PairSlots.skip_range i j).mpr g
  have nm : x ∉ Set.range (critical H).mark := by
    rintro ⟨k,rfl⟩
    exact d ⟨k,(T.mark_same _ _).mp ((T.mark_skip i k).symm.trans e)⟩
  -- the generator, sent through the omission of i, moves the mark n
  have q := r i .gen x
  change (critical H).skip i (if x ∈ Set.range (critical H).mark then _ else x) =
    (if (critical H).skip i x ∈ Set.range (critical H).mark then _ else _) at q
  rw [if_neg nm,if_pos ⟨n,e.symm⟩,e] at q
  replace q : (critical H).mark n = (critical H).act (.app (orbitWord i) .gen) ((critical H).mark n) :=
    q.trans (congrArg _ e)
  have f := (T.mark_same _ _).mp (q.trans (T.mark_act _ n))
  have low := (point_fixed _ _).mp f.symm
  rw [index_app,← slot_eq_point] at low
  have z : index H .gen = 0 := index_numeral H 0
  rw [z] at low
  have zero : ∀ i, 0 < i → slot H i 0 = 0 := by
    intro i l
    rw [slot_eq_point,point_fixed]
    have k := kappa_strictMono (initial H) (root H) l
    rw [show index H (orbitWord i) = kappa (initial H) (root H) i by
      rw [← crit_build,← crit_uWord]; exact congrArg _ (eval_orbit _ _ i)]
    exact (Nat.zero_le _).trans_lt k
  rcases Nat.eq_zero_or_pos i with rfl|l
  · -- then n = 0, and the mark 0 has the support {0}
    have t : slot H 0 0 = kappa (initial H) (root H) 1 := by
      have b := Limit.base (D := initial H) (root H) 0 0
      have k0 : kappa (initial H) (root H) 0 = 0 := by
        change (initial H).crit (build H .gen) = 0
        rw [crit_build]; exact z
      rw [k0] at b
      exact b
    have m := Limit.care_last (D := initial H) (root H) (n := n) (i := 0)
    refine m ?_ ?_ c
    · have k0 : kappa (initial H) (root H) 0 = 0 := by
        change (initial H).crit (build H .gen) = 0
        rw [crit_build]; exact z
      rw [k0]; exact Nat.zero_le _
    · rw [← t]; exact low
  · rw [zero i l] at low
    exact Nat.not_lt_zero _ low

/-- **The law on the repeated witness follows from the other laws iff `Limit.Exact` holds.** So it is independent
exactly when some critical name over ℕ is no critical point. -/
theorem reuse_follows_iff :
    (∀ F : Family.{0}, OtherLaws H F → Reuse F) ↔ Limit.Exact (D := initial H) (root H) := by
  constructor
  · exact fun h => still_reuse (h _ still_laws)
  · intro h F T i c x
    have E := T.equiv
    obtain ⟨n,e⟩ := T.marks h x
    refine E.trans (T.skip_same i (E.trans (T.act_same c e) (T.mark_act c n))) (E.trans (T.mark_skip i _) ?_)
    rw [reuse_points]
    exact E.symm (E.trans (T.act_same _ (E.trans (T.skip_same i e) (T.mark_skip i n))) (T.mark_act _ _))

end LogicUnity.CrossRepo.MainTrack

#print axioms LogicUnity.CrossRepo.MainTrack.hasForm_iff
#print axioms LogicUnity.CrossRepo.MainTrack.four_hasForm
#print axioms LogicUnity.CrossRepo.MainTrack.dilators_whole
#print axioms LogicUnity.CrossRepo.MainTrack.four_whole_iff
#print axioms LogicUnity.CrossRepo.MainTrack.fourOrd_common
#print axioms LogicUnity.CrossRepo.MainTrack.forms_not_unique
#print axioms LogicUnity.CrossRepo.MainTrack.OrdLaws.wf_iff
#print axioms LogicUnity.CrossRepo.MainTrack.reuse_follows_iff
