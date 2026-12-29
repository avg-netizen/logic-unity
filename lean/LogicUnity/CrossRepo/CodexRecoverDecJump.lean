import LogicUnity.CrossRepo.CodexRecoverProfile

/-!
# RECOVER: weak inverse closure below a least failed comparison

For any number of labels, preserve every weak comparison at one
point plus one specified strict comparison. A least failure must be
a jump with equal lower images and no weak inverse landing from below.
-/

namespace LogicUnity.CrossRepo.CodexRecoverDecJump

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverTwo
open CodexRecoverProfile
open CodexRecoverProjection CodexRecoverRules DotRecoverFullOreActual
open DotRecoverFullActualOrbitIff DotRecoverFullOrbitAtlas
open DotRecoverFullGapQuotient DotRecoverFullActualThreshold
open scoped Classical
universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "O" => Set.Iio o
local notation "O'" => Set.Iio o'
local notation "F" => atPoint
variable (z : Self ho) (z' : Self ho')

noncomputable def low (a : Code) (x : O) : O := lowerImage (actual z) a x

/-- Retaining every weak comparison may require countably many tests. -/
def Weak (x : O) (y : O') : Prop :=
  ∀ a b : Code, F z a x ≤ F z b x → F z' a y ≤ F z' b y

def Pass (x : O) : Prop :=
  ∀ a b : Code, F z a x < F z b x →
    ∃ y : O', Weak z z' x y ∧ F z' a y < F z' b y

theorem next_act (a : Code) (x : O) :
    F z a ((data z).next x) = (data z).next (F z a x) :=
  DotRecoverFullOrdinalSeed.image_next (data z) (arithmetic z) (some a) x

/-- Weak inverse of a word value on a successor seed. -/
noncomputable def cutAt (a b : Code) (x : O) : O :=
  pre (actual z) a (F z b ((data z).next x))

theorem cutAt_le (a b : Code) (x y : O) :
    cutAt z a b x ≤ y ↔ F z b ((data z).next x) ≤ F z a y :=
  pre_iff (actual z) _ _ _

theorem self_cut (x : O) : cutAt z .gen .gen x = (data z).next x :=
  pre_act (actual z) _ _

theorem act_cut (a b c : Code) (x : O) :
    F z c (cutAt z a b x) = cutAt z (.app c a) (.comp c b) x := by
  unfold cutAt
  rw [point_comp]
  exact actual_transports z c a (F z b ((data z).next x))

/-- All comparisons of such cuts are ordinary comparisons at the seed.
No uniform bound on the length or the shift of the words is required. -/
theorem cutAt_iff (a b c d : Code) (x : O) :
    cutAt z a b x ≤ cutAt z c d x ↔
      F z (.comp (.app a c) b) x ≤ F z (.comp a d) x := by
  rw [cutAt_le,act_cut,next_act,← (data z).next_iff,← not_le (a := cutAt z _ _ x),
    cutAt_le,next_act,← (data z).next_iff,not_lt,point_comp z (.app a c)]

theorem weak_cut {x : O} {y : O'} (h : Weak z z' x y) (a b : Code) :
    Weak z z' (cutAt z a b x) (cutAt z' a b y) := by
  intro c d p
  rw [act_cut,act_cut,cutAt_iff] at p ⊢
  exact h _ _ p

theorem pass_cut {x : O} (h : Pass z z' x) (a b : Code) :
    Pass z z' (cutAt z a b x) := by
  intro c d lt
  rw [←not_le,act_cut,act_cut,cutAt_iff,not_le] at lt
  obtain ⟨y,g,l⟩ := h _ _ lt
  refine ⟨_,weak_cut z z' g a b,?_⟩
  rw [←not_le,act_cut,act_cut,cutAt_iff,not_le]
  exact l

/-- A single step of weak inequality closure in normalized coordinates. -/
theorem pull_step (a b i j : Code) (x y : O) :
    cutAt z (.comp (.app i a) j) (.comp i b) x ≤ y ↔
      F z i (cutAt z a b x) ≤ F z j y := by
  rw [act_cut,cutAt_le,cutAt_le,point_comp z (.app i a)]

def Miss (x : O) : Prop :=
  ∀ (b : O), b < x → ∀ a c, cutAt z a c b ≠ x

theorem miss_of_first {x : O} (bad : ¬ Pass z z' x)
    (first : ∀ b < x, Pass z z' b) : Miss z x := by
  intro b hb a c e
  exact bad (e ▸ pass_cut z z' (first b hb) a c)

theorem seed_below {x b : O} (m : Miss z x) (h : b < x) : (data z).next b < x :=
  lt_of_le_of_ne (((data z).next_iff b x).mp h) (by rw [←self_cut];exact m _ h _ _)

theorem low_weak {x : O} (m : Miss z x) {f g : Code}
    (h : F z f x ≤ F z g x) : low z f x ≤ low z g x := by
  apply (lower_spec _ _ _ _).mpr
  intro b hb
  have p : cutAt z g f b < x := lt_of_le_of_ne
    ((cutAt_le z _ _ _ _).mpr (((point_mono z f) (seed_below z m hb)).le.trans h)) (m b hb _ _)
  have k := (cutAt_le z g f b _).mp le_rfl
  exact ((point_mono z f) ((data z).rise b)).trans_le k |>.trans
    ((lower_spec (actual z) g _ _).mp le_rfl _ p)

/-- All cuts of the target seed corresponding to a source cut below x. -/
def imageCuts (x b : O) (s : O') : Set O' :=
  (fun p : Code × Code => cutAt z' p.1 p.2 s) ''
    {p : Code × Code | cutAt z p.1 p.2 b < x}

theorem image_countable (x b : O) (s : O') :
    (imageCuts z z' x b s).Countable := by
  letI : _root_.Countable Code := words_countable
  exact (Set.to_countable _).image _

theorem closed_solution {x b : O} {s y : O'} (m : Miss z x) (hb : b < x)
    (lub : IsLUB (imageCuts z z' x b s) y) : Weak z z' x y := by
  intro i j p
  apply act_lub (word z' i) (image_countable z z' x b s) lub
  rintro _ ⟨⟨a,c⟩,ac,rfl⟩
  change cutAt z a c b < x at ac
  apply (pull_step z' a c i j s y).mp
  apply lub.1
  refine ⟨(.comp (.app i a) j,.comp i c),?_,rfl⟩
  exact lt_of_le_of_ne ((pull_step z a c i j b x).mpr
    (((point_mono z i) ac).le.trans p)) (m b hb _ _)

/-- Below a strict split of lower images, a single smaller seed suffices
to keep one strict comparison while enforcing the entire weak diagram. -/
theorem strict_of_low {x : O} (m : Miss z x) (first : ∀ b < x, Pass z z' b)
    (f g : Code) (l : low z f x < low z g x) :
    ∃ y : O', Weak z z' x y ∧ F z' f y < F z' g y := by
  obtain ⟨b,hb,bnd⟩ : ∃ b < x, low z f x ≤ F z g b := by
    by_contra! h
    exact l.not_ge ((lower_spec (actual z) g _ _).mpr h)
  have bound (t : O) (lt : t < x) : F z f t < F z g b :=
    ((lower_spec (actual z) f _ _).mp le_rfl t lt).trans_le bnd
  obtain ⟨s,w,gap⟩ := first b hb f g (bound b hb)
  let U := imageCuts z z' x b s
  have seed : (data z').next s ∈ U :=
    ⟨(.gen,.gen),by change cutAt z .gen .gen b < x;rw [self_cut];exact seed_below z m hb,
      self_cut z' s⟩
  have cap : ∀ t ∈ U, F z' f t ≤ F z' g ((data z').next s) := by
    rintro _ ⟨⟨a,c⟩,ac,rfl⟩
    change F z' f (cutAt z' a c s) ≤ _
    rw [act_cut,←self_cut z' s,act_cut,cutAt_iff]
    apply w
    rw [←cutAt_iff z,←act_cut,←act_cut,self_cut]
    exact (bound _ ac).le.trans ((point_mono z g) ((data z).rise b)).le
  have bounded : BddAbove U :=
    ⟨F z' g ((data z').next s), fun t u => (point_mono z' f).le_apply.trans (cap t u)⟩
  let y := WellFounded.min wellFounded_lt (upperBounds U) bounded
  have lub : IsLUB U y :=
    ⟨WellFounded.min_mem wellFounded_lt _ _,
      fun _ h => WellFounded.min_le wellFounded_lt (s := upperBounds U) h⟩
  refine ⟨y,closed_solution z z' m hb lub,?_⟩
  rcases (lub.1 seed).eq_or_lt with eq|lt
  · rw [←eq,next_act,next_act]
    exact (data z').next_mono gap
  exact (act_lub (word z' f) (image_countable z z' x b s) lub cap).trans_lt
    ((point_mono z' g) lt)

#print axioms cutAt_iff
#print axioms strict_of_low

/-- If an earlier orbit gets up to the lower image, it clears the
actual image. No word on a smaller point lands inside a jump. -/
theorem no_landing {x t : O} (m : Miss z x) (h : t < x) (a b : Code)
    (p : low z a x ≤ F z b t) : F z a x ≤ F z b t := by
  by_contra! gt
  have hx : cutAt z a b t ≤ x := (cutAt_le z _ _ _ _).mpr
    (by rw [next_act];exact ((data z).next_iff _ _).mp gt)
  have lt := lt_of_le_of_ne hx (m _ h _ _)
  have e := (cutAt_le z a b t _).mp le_rfl
  have k := ((lower_spec (actual z) a _ _).mp p _ lt)
  exact k.not_ge (((point_mono z b) ((data z).rise t)).le.trans e)

def Tall (x : O) : Prop :=
  ∀ U : Set O, U.Countable → (∀ t ∈ U, t < x) → ¬ IsLUB U x

theorem tall_of_jump {x : O} {b : Code} (l : low z b x < F z b x) :
    Tall (o:=o) x := by
  intro U cnt sub lub
  apply l.not_ge
  exact act_lub (word z b) cnt lub
    (fun t h => ((lower_spec (actual z) b _ _).mp le_rfl t (sub t h)).le)

theorem projected_tie {x : O} {a b : Code} (lt : F z a x < F z b x)
    (bad : ¬ ∃ y, Weak z z' x y ∧ F z' a y < F z' b y) :
    proj z z (F z a x) = proj z z (F z b x) := by
  have w : Weak z z' x (proj z z' x) := fun _ _ p => proj_cmp z z' p
  have e : proj z z' (F z a x) = proj z z' (F z b x) := by
    rw [proj_act,proj_act]
    exact le_antisymm (w _ _ lt.le) (le_of_not_gt fun g => bad ⟨_,w,g⟩)
  rw [←proj_comp z z' z,←proj_comp z z' z (F z b x),e]

theorem pass_act {x : O} (h : Pass z z' x) (i : Code) :
    Pass z z' (F z i x) := by
  intro c d l
  rw [←point_comp,←point_comp] at l
  obtain ⟨s,w,r⟩ := h _ _ l
  rw [point_comp,point_comp] at r
  refine ⟨_,?_,r⟩
  intro a b p
  rw [←point_comp,←point_comp] at p ⊢
  exact w _ _ p

/-- The remaining test is stated on the two movers. The quantified
positive constraints in Weak range over all codes. -/
structure Obstruction (x : O) (a b : Code) : Prop where
  above : F z a x < F z b x
  tie : low z a x = low z b x
  jump : low z b x < F z b x
  projected : proj z z (F z a x) = proj z z (F z b x)
  tall : Tall (o:=o) x
  miss : Miss z x
  root : ∀ t < x, ∀ a, F z a t ≠ x
  smaller : ∀ t < x, Pass z z' t
  lower : ∀ c d, F z c x ≤ F z d x → low z c x ≤ low z d x
  hole : ∀ t < x, ∀ c d, low z c x ≤ F z d t → F z c x ≤ F z d t
  failure : ¬ ∃ y, Weak z z' x y ∧ F z' a y < F z' b y

theorem first_jump (bad : ¬ ∀ x, Pass z z' x) :
    ∃ x a b, Obstruction z z' x a b := by
  have ne : {x | ¬ Pass z z' x}.Nonempty := not_forall.mp bad
  let x := WellFounded.min wellFounded_lt _ ne
  have fail : ¬ Pass z z' x := WellFounded.min_mem wellFounded_lt _ ne
  have first (y : O) (hy : y < x) : Pass z z' y := by
    by_contra h
    exact hy.not_ge (WellFounded.min_le wellFounded_lt (s:={x | ¬ Pass z z' x}) h)
  have m := miss_of_first z z' fail first
  unfold Pass at fail
  obtain ⟨a,h⟩ := not_forall.mp fail
  obtain ⟨b,h⟩ := not_forall.mp h
  obtain ⟨lt,ng⟩ := Classical.not_imp.mp h
  have eq : low z a x = low z b x :=
    le_antisymm (low_weak z m lt.le) (le_of_not_gt fun l =>
      ng (strict_of_low z z' m first a b l))
  have j : low z b x < F z b x :=
    eq.symm.trans_lt ((lower_bound (actual z) a x).trans_lt lt)
  refine ⟨x,a,b,lt,eq,j,projected_tie z z' lt ng,tall_of_jump z j,m,?_,first,?_,?_,ng⟩
  · intro t ht c e
    exact fail (e ▸ pass_act z z' (first t ht) c)
  · exact fun _ _ p => low_weak z m p
  exact fun _ p => no_landing z m p

#print axioms first_jump

theorem weak_live {x : O} {y : O'} (w : Weak z z' x y) (n : ℕ) (a : Code)
    (h : F z a x < gamma (universeAlgebra ho) z n) :
    F z' a y < gamma (universeAlgebra ho') z' n := by
  have eq := (guard_fix z n _).mpr h
  have e : F z (.comp (guard n) a) x ≤ F z a x := (point_comp z _ _ _).le.trans eq.le
  apply (guard_fix z' n _).mp
  rw [←point_comp]
  exact le_antisymm (w _ _ e)
    ((point_mono z' (guard n)).le_apply.trans (point_comp z' _ _ _).ge)

/-- The infinitary comparison property implies the original finite
signed pattern inclusion, using one separate witness for each strict pair. -/
theorem full_of_pass (h : ∀ x, Pass z z' x) : CodexRecoverProfile.Full z z' := by
  apply (CodexRecoverWeak.recover_iff_transfer z z').mpr
  rintro n A R i hi j hj ⟨x,hx,neq⟩
  have pair : ∃ y, Weak z z' x y ∧ output z' n i y ≠ output z' n j y := by
    rw [←letter_act,←letter_act] at neq
    rcases neq.lt_or_gt with l|l
    · obtain ⟨y,w,r⟩ := h x _ _ l
      exact ⟨y,w,by rw [←letter_act,←letter_act];exact r.ne⟩
    obtain ⟨y,w,r⟩ := h x _ _ l
    exact ⟨y,w,by rw [←letter_act,←letter_act];exact r.ne'⟩
  obtain ⟨y,w,r⟩ := pair
  refine ⟨y,⟨?_,?_⟩,r⟩
  · intro a ha
    rw [←letter_act]
    apply weak_live z z' w
    rw [letter_act]
    exact hx.1 _ ha
  intro a ha b hb p
  rw [←letter_act,←letter_act]
  apply w
  rw [letter_act,letter_act]
  exact hx.2 _ ha _ hb p

/-- A necessary condition for any failure, without a bound on stages,
labels, arity or ambient rank. The converse is not asserted. -/
theorem jump_of_not_full (bad : ¬ CodexRecoverProfile.Full z z') :
    ∃ x a b, Obstruction z z' x a b :=
  first_jump z z' (mt (full_of_pass z z') bad)

#print axioms full_of_pass
#print axioms jump_of_not_full

/-- A jump obstruction may itself still satisfy every finite profile.
In that case the target has a countable approximation from below:
every finite profile reappears cofinally, but the selected split is
lost at the least upper bound. -/
def LimitLoss (x : O) (a b : Code) : Prop :=
  ∃ y : O', Weak z z' x y ∧ F z' a y = F z' b y ∧
    (∃ S : Set O', S.Countable ∧ (∀ t ∈ S, t < y) ∧ IsLUB S y) ∧
    ∀ t < y, ∀ W : Finset Code, ∃ s : O', t < s ∧ s < y ∧
      F z' a s < F z' b s ∧ Match z z' true (W : Set Code) x s

theorem limit_of_copies {x : O} {a b : Code} (jump : Obstruction z z' x a b)
    (good : Copies z z' true x) : LimitLoss z z' x a b := by
  obtain ⟨n,live⟩ := (data z).cofinal (F z a x)
  let U := gamma (universeAlgebra ho') z' n
  let R (W : Finset Code) : Set O' := {y | F z' a y < U ∧ F z' a y < F z' b y ∧
    Match z z' true (W : Set Code) x y}
  have ne (W : Finset Code) : (R W).Nonempty := by
    let V : Set Code := insert a (insert b (insert (.comp (guard n) a) (W : Set Code)))
    obtain ⟨y,h⟩ := good V ((((Finset.finite_toSet W).insert _).insert _).insert _)
    have ha : a ∈ V := by simp [V]
    have hb : b ∈ V := by simp [V]
    have hg : Code.comp (guard n) a ∈ V := by simp [V]
    refine ⟨y,?_,((h a ha b hb).2 rfl).mp jump.above,?_⟩
    · apply (guard_fix z' n _).mp
      rw [←point_comp]
      apply (h _ hg _ ha).1.mp
      rw [point_comp]
      exact (guard_fix z n _).mpr live
    · intro c hc d hd
      exact h c (by simp [V,hc]) d (by simp [V,hd])
  let f (W : Finset Code) := WellFounded.min wellFounded_lt (R W) (ne W)
  have ok (W : Finset Code) : f W ∈ R W := WellFounded.min_mem wellFounded_lt _ _
  have mono {V W : Finset Code} (h : V ⊆ W) : f V ≤ f W := by
    apply WellFounded.min_le wellFounded_lt (s:=R V)
    exact ⟨(ok W).1,(ok W).2.1,fun i hi j hj => (ok W).2.2 _ (h hi) _ (h hj)⟩
  have bd : BddAbove (Set.range f) := by
    refine ⟨U,?_⟩
    rintro _ ⟨W,rfl⟩
    exact (point_mono z' a).le_apply.trans (ok W).1.le
  let y := WellFounded.min wellFounded_lt _ bd
  have lub : IsLUB (Set.range f) y :=
    ⟨WellFounded.min_mem wellFounded_lt _ _,
      fun _ h => WellFounded.min_le wellFounded_lt (s := upperBounds (Set.range f)) h⟩
  letI : _root_.Countable Code := words_countable
  have cnt := Set.countable_range f
  have weak : Weak z z' x y := by
    intro c d p
    apply act_lub (word z' c) cnt lub
    rintro _ ⟨W,rfl⟩
    let V := insert c (insert d W)
    have wv : W ⊆ V := by intro i hi; simp [V,hi]
    have cd := ((ok V).2.2 d (by simp [V]) c (by simp [V])).2 rfl
    exact ((point_mono z' c).monotone (mono wv)).trans
      ((le_of_not_gt (mt cd.mpr p.not_gt)).trans
        ((point_mono z' d).monotone (lub.1 (Set.mem_range_self V))))
  have eq := le_antisymm (weak _ _ jump.above.le)
    (le_of_not_gt fun lt => jump.failure ⟨y,weak,lt⟩)
  have lt (W : Finset Code) : f W < y :=
    lt_of_le_of_ne (lub.1 (Set.mem_range_self W)) (fun p => by
      have h := (ok W).2.1
      rw [p,eq] at h
      exact lt_irrefl _ h)
  refine ⟨y,weak,eq,⟨_,cnt,?_,lub⟩,?_⟩
  · rintro _ ⟨W,rfl⟩
    exact lt W
  intro t ht W
  obtain ⟨V,hV⟩ : ∃ V, t < f V := by
    by_contra! h
    exact ht.not_ge (lub.2 (by rintro _ ⟨V,rfl⟩; exact h V))
  refine ⟨f (V ∪ W),hV.trans_le (mono Finset.subset_union_left),lt _,(ok _).2.1,?_⟩
  exact fun _ hi _ hj => (ok (V ∪ W)).2.2 _ (Finset.mem_union_right _ hi)
    _ (Finset.mem_union_right _ hj)

theorem alternatives (bad : ¬ CodexRecoverProfile.Full z z') :
    ∃ x a b, Obstruction z z' x a b ∧
      (¬ Copies z z' true x ∨ LimitLoss z z' x a b) := by
  obtain ⟨x,a,b,h⟩ := jump_of_not_full z z' bad
  refine ⟨x,a,b,h,?_⟩
  by_cases c : Copies z z' true x
  · exact Or.inr (limit_of_copies z z' h c)
  exact Or.inl c

#print axioms alternatives

end LogicUnity.CrossRepo.CodexRecoverDecJump

