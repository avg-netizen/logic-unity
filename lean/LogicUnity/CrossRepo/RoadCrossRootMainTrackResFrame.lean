import LogicUnity.CrossRepo.RoadCrossRootMainTrackRes

/-!
# Track A: what is left of the laws without "every name becomes a mark"

`Frame` is `Laws` without the law `reached`, and with two properties that follow from the laws otherwise
(`below_trans`, `act_below`). `laws_iff_frame`: the laws are `Frame` and `reached`.

* The names that become marks (`Reached`) form a family with all laws (`Frame.part_laws`), so they map in exactly
  one way into the critical names (`Frame.part_map`).
* `Split`: every name becomes a mark or is fixed by all arrows. `split_iff` describes these families completely: a
  linear order below, a family with the laws in the middle, a linear order on top, and the two orders are
  arbitrary (`sand_frame`, `sand_split`). So these laws say nothing about the names that do not become marks.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

universe u v w

variable (H : Leveled)

/-- `Laws` without `reached`. Transitivity and the order of the arrows of words are listed, since they no longer
follow. -/
structure Frame (F : Family.{u}) : Prop where
  equiv : Equivalence F.same
  act_same : ∀ c {x y}, F.same x y → F.same (F.act c x) (F.act c y)
  skip_same : ∀ i {x y}, F.same x y → F.same (F.skip i x) (F.skip i y)
  below_same : ∀ {x y x' y'}, F.same x x' → F.same y y' → F.below x y → F.below x' y'
  apart : ∀ {x y}, F.same x y → ¬ F.below x y
  linear : ∀ x y, F.below x y ∨ F.same x y ∨ F.below y x
  below_trans : ∀ {x y z}, F.below x y → F.below y z → F.below x z
  mark_below : ∀ m n, F.below (F.mark m) (F.mark n) ↔ m < n
  mark_act : ∀ c n, F.same (F.act c (F.mark n)) (F.mark (point H c n))
  mark_skip : ∀ i n, F.same (F.skip i (F.mark n)) (F.mark (slot H i n))
  act_below : ∀ c x y, F.below (F.act c x) (F.act c y) ↔ F.below x y
  skip_below : ∀ i x y, F.below (F.skip i x) (F.skip i y) ↔ F.below x y
  faces : ∀ {i j}, i ≤ j → ∀ x, F.same (F.skip (j+1) (F.skip i x)) (F.skip i (F.skip j x))
  reuse : ∀ i c x, F.same (F.skip i (F.act c x)) (F.act (.app (orbitWord i) c) (F.skip i x))
  supp_iff : ∀ x i, i ∈ F.supp x ↔ ¬ F.same (F.skip i x) (F.skip (i+1) x)
  fresh_iff : ∀ x y z, F.fresh x y z ↔ (¬ F.below y x ∧ F.same z x) ∨ (F.below y x ∧ F.same z y)

/-- The name becomes a mark after finitely many omissions. -/
def Family.Reached (F : Family.{u}) (x : F.Name) : Prop := ∃ w n, F.same (F.skips w x) (F.mark n)

/-- No arrow moves the name. -/
def Family.Fixed (F : Family.{u}) (x : F.Name) : Prop :=
  (∀ c, F.same (F.act c x) x) ∧ ∀ i, F.same (F.skip i x) x

/-- Every name becomes a mark or is fixed by all arrows. -/
def Family.Split (F : Family.{u}) : Prop := ∀ x, F.Reached x ∨ F.Fixed x

variable {H}

theorem Laws.act_below {F : Family.{u}} (T : Laws H F) (c : Code) (x y : F.Name) :
    F.below (F.act c x) (F.act c y) ↔ F.below x y := by
  obtain ⟨w,m,n,p,q⟩ := T.pair x y
  have a := T.equiv.trans (T.skips_act w c x) (T.equiv.trans (T.act_same _ p) (T.mark_act _ _))
  have b := T.equiv.trans (T.skips_act w c y) (T.equiv.trans (T.act_same _ q) (T.mark_act _ _))
  rw [← T.skips_below w,← T.skips_below w x y]
  have l : F.below (F.skips w (F.act c x)) (F.skips w (F.act c y)) ↔
      F.below (F.mark (point H (carry w c) m)) (F.mark (point H (carry w c) n)) :=
    ⟨T.below_same a b,T.below_same (T.equiv.symm a) (T.equiv.symm b)⟩
  have r : F.below (F.skips w x) (F.skips w y) ↔ F.below (F.mark m) (F.mark n) :=
    ⟨T.below_same p q,T.below_same (T.equiv.symm p) (T.equiv.symm q)⟩
  rw [l,r,T.mark_below,T.mark_below]
  exact (point_mono _).lt_iff_lt

theorem Laws.below_trans {F : Family.{u}} (T : Laws H F) {x y z : F.Name} (h : F.below x y) (k : F.below y z) :
    F.below x z := by
  have m := T.into_map
  exact (m.below _ _).mp (lt_trans (α := Critical H) ((m.below _ _).mpr h) ((m.below _ _).mpr k))

/-- The laws are the frame and the law that every name becomes a mark. -/
theorem laws_iff_frame (F : Family.{u}) : Laws H F ↔ Frame H F ∧ ∀ x, F.Reached x := by
  constructor
  · intro T
    exact ⟨⟨T.equiv,T.act_same,T.skip_same,T.below_same,T.apart,T.linear,T.below_trans,T.mark_below,T.mark_act,
      T.mark_skip,T.act_below,T.skip_below,T.faces,T.reuse,T.supp_iff,T.fresh_iff⟩,T.reached⟩
  · rintro ⟨T,r⟩
    exact ⟨T.equiv,T.act_same,T.skip_same,T.below_same,T.apart,T.linear,T.mark_below,T.mark_act,T.mark_skip,
      T.skip_below,T.faces,T.reuse,r,T.supp_iff,T.fresh_iff⟩

/-! ### The names that become marks -/

section
variable {F : Family.{u}} (T : Frame H F)
include T

theorem Frame.skip_inj (i : ℕ) (x y : F.Name) : F.same (F.skip i x) (F.skip i y) ↔ F.same x y := by
  refine ⟨fun h => ?_,T.skip_same i⟩
  rcases T.linear x y with l|l|l
  · exact (T.apart h ((T.skip_below i x y).mpr l)).elim
  · exact l
  · exact (T.apart (T.equiv.symm h) ((T.skip_below i y x).mpr l)).elim

theorem Frame.mark_same (m n : ℕ) : F.same (F.mark m) (F.mark n) ↔ m = n := by
  refine ⟨fun h => ?_,fun h => h ▸ T.equiv.refl _⟩
  rcases lt_trichotomy m n with l|l|l
  · exact (T.apart h ((T.mark_below m n).mpr l)).elim
  · exact l
  · exact (T.apart (T.equiv.symm h) ((T.mark_below n m).mpr l)).elim

theorem Frame.skips_same (w : List ℕ) (x y : F.Name) : F.same (F.skips w x) (F.skips w y) ↔ F.same x y := by
  induction w with
  | nil => rfl
  | cons i w ih => exact (T.skip_inj i _ _).trans ih

theorem Frame.skips_below (w : List ℕ) (x y : F.Name) : F.below (F.skips w x) (F.skips w y) ↔ F.below x y := by
  induction w with
  | nil => rfl
  | cons i w ih => exact (T.skip_below i _ _).trans ih

theorem Frame.skips_mark (w : List ℕ) (n : ℕ) : F.same (F.skips w (F.mark n)) (F.mark (slots H w n)) := by
  induction w with
  | nil => exact T.equiv.refl _
  | cons i w ih => exact T.equiv.trans (T.skip_same i ih) (T.mark_skip i _)

theorem Frame.skips_act (w : List ℕ) (c : Code) (x : F.Name) :
    F.same (F.skips w (F.act c x)) (F.act (carry w c) (F.skips w x)) := by
  induction w with
  | nil => exact T.equiv.refl _
  | cons i w ih => exact T.equiv.trans (T.skip_same i ih) (T.reuse i _ _)

theorem Frame.join (l r : List ℕ) (x : F.Name) :
    F.same (F.skips (joinWords l r).1 (F.skips l x)) (F.skips (joinWords l r).2 (F.skips r x)) := by
  let S : Setoid F.Name := ⟨F.same,T.equiv⟩
  let s : Limit.Stages.Insertion (Quotient S) :=
    { jump := fun i => Quotient.map (F.skip i) (fun _ _ h => T.skip_same i h)
      diamond := by
        intro i j l p
        refine Quotient.inductionOn p fun x => ?_
        exact Quotient.sound (T.faces l x) }
  have at' (w : List ℕ) (x : F.Name) : traverse s w (Quotient.mk S x) = Quotient.mk S (F.skips w x) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      change s.jump i (traverse s w _) = _
      rw [ih]
      rfl
  have h := join_eq s l r (Quotient.mk S x)
  simp only [at'] at h
  exact Quotient.exact h

theorem Frame.reached_mark (n : ℕ) : F.Reached (F.mark n) := ⟨[],n,T.equiv.refl _⟩

theorem Frame.reached_same {x y : F.Name} (h : F.same x y) (r : F.Reached x) : F.Reached y :=
  r.elim fun w r => r.elim fun n e => ⟨w,n,T.equiv.trans (T.equiv.symm ((T.skips_same w _ _).mpr h)) e⟩

theorem Frame.reached_act (c : Code) {x : F.Name} (r : F.Reached x) : F.Reached (F.act c x) := by
  obtain ⟨w,n,e⟩ := r
  exact ⟨w,_,T.equiv.trans (T.skips_act w c x) (T.equiv.trans (T.act_same _ e) (T.mark_act _ _))⟩

theorem Frame.reached_skip (i : ℕ) {x : F.Name} (r : F.Reached x) : F.Reached (F.skip i x) := by
  obtain ⟨w,n,e⟩ := r
  exact ⟨(joinWords w [i]).2,_,T.equiv.trans (T.equiv.symm (T.join w [i] x))
    (T.equiv.trans ((T.skips_same _ _ _).mpr e) (T.skips_mark _ _))⟩

/-- The names that become marks, with all data of the family. -/
def Frame.part : Family.{u} where
  Name := {x // F.Reached x}
  same x y := F.same x.val y.val
  below x y := F.below x.val y.val
  act c x := ⟨F.act c x.val,T.reached_act c x.property⟩
  skip i x := ⟨F.skip i x.val,T.reached_skip i x.property⟩
  mark n := ⟨F.mark n,T.reached_mark n⟩
  supp x := F.supp x.val
  fresh x y z := F.fresh x.val y.val z.val

theorem Frame.part_skips (w : List ℕ) (x : T.part.Name) : (T.part.skips w x).val = F.skips w x.val := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change F.skip i (T.part.skips w x).val = F.skip i _
    rw [ih]

/-- **The names that become marks have all laws.** -/
theorem Frame.part_laws : Laws H T.part where
  equiv := ⟨fun _ => T.equiv.refl _,T.equiv.symm,T.equiv.trans⟩
  act_same c _ _ h := T.act_same c h
  skip_same i _ _ h := T.skip_same i h
  below_same h k l := T.below_same h k l
  apart h := T.apart h
  linear _ _ := T.linear _ _
  mark_below := T.mark_below
  mark_act := T.mark_act
  mark_skip := T.mark_skip
  skip_below i _ _ := T.skip_below i _ _
  faces h _ := T.faces h _
  reuse i c _ := T.reuse i c _
  reached x := by
    obtain ⟨w,n,e⟩ := x.property
    refine ⟨w,n,?_⟩
    change F.same (T.part.skips w x).val _
    rw [T.part_skips]
    exact e
  supp_iff _ i := T.supp_iff _ i
  fresh_iff _ _ _ := T.fresh_iff _ _ _

/-- They map in exactly one way into the critical names. -/
theorem Frame.part_map : ∃! f : T.part.Name → Critical H, IsMap T.part (critical H) f := (laws_iff H _).mp T.part_laws

/-! ### Fixed names -/

theorem Frame.skips_fixed {x : F.Name} (h : F.Fixed x) (w : List ℕ) : F.same (F.skips w x) x := by
  induction w with
  | nil => exact T.equiv.refl _
  | cons i w ih => exact T.equiv.trans (T.skip_same i ih) (h.2 i)

theorem Frame.not_both {x : F.Name} (r : F.Reached x) (h : F.Fixed x) : False := by
  obtain ⟨w,n,e⟩ := r
  have m : F.same x (F.mark n) := T.equiv.trans (T.equiv.symm (T.skips_fixed h w)) e
  have k := T.equiv.trans (T.equiv.symm (T.skip_same 0 m)) (T.equiv.trans (h.2 0) m)
  exact (slot_zero (H := H) n).ne' ((T.mark_same _ _).mp (T.equiv.trans (T.equiv.symm (T.mark_skip 0 n)) k))

theorem Frame.above_marks {x : F.Name} (h : F.Fixed x) (l : F.below (F.mark 0) x) (n : ℕ) : F.below (F.mark n) x := by
  have k : ∀ n, ∃ m, n ≤ m ∧ F.below (F.mark m) x := by
    intro n
    induction n with
    | zero => exact ⟨0,le_rfl,l⟩
    | succ n ih =>
      obtain ⟨m,a,b⟩ := ih
      exact ⟨slot H 0 m,Nat.succ_le_of_lt (a.trans_lt (slot_zero m)),
        T.below_same (T.mark_skip 0 m) (h.2 0) ((T.skip_below 0 _ _).mpr b)⟩
  obtain ⟨m,a,b⟩ := k n
  rcases a.lt_or_eq with a|rfl
  · exact T.below_trans ((T.mark_below _ _).mpr a) b
  · exact b

/-- A fixed name lies above all names that become marks, or below all of them. -/
theorem Frame.fixed_above {x y : F.Name} (h : F.Fixed x) (r : F.Reached y) (l : F.below (F.mark 0) x) :
    F.below y x := by
  obtain ⟨w,n,e⟩ := r
  exact (T.skips_below w _ _).mp (T.below_same (T.equiv.symm e) (T.equiv.symm (T.skips_fixed h w))
    (T.above_marks h l n))

theorem Frame.fixed_below {x y : F.Name} (h : F.Fixed x) (r : F.Reached y) (l : ¬ F.below (F.mark 0) x) :
    F.below x y := by
  have b : F.below x (F.mark 0) := by
    rcases T.linear x (F.mark 0) with k|k|k
    · exact k
    · exact (T.not_both (T.reached_same (T.equiv.symm k) (T.reached_mark 0)) h).elim
    · exact (l k).elim
  obtain ⟨w,n,e⟩ := r
  refine (T.skips_below w _ _).mp (T.below_same (T.equiv.symm (T.skips_fixed h w)) (T.equiv.symm e) ?_)
  rcases Nat.eq_zero_or_pos n with rfl|p
  · exact b
  · exact T.below_trans b ((T.mark_below _ _).mpr p)

end

/-! ### All families whose names become marks or are fixed -/

/-- A linear order up to equality. -/
structure Line where
  Name : Type u
  same : Name → Name → Prop
  below : Name → Name → Prop
  equiv : Equivalence same
  below_same : ∀ {x y x' y'}, same x x' → same y y' → below x y → below x' y'
  apart : ∀ {x y}, same x y → ¬ below x y
  linear : ∀ x y, below x y ∨ same x y ∨ below y x
  below_trans : ∀ {x y z}, below x y → below y z → below x z

/-- Any linear order. -/
def Line.of (L : Type u) [LinearOrder L] : Line.{u} :=
  ⟨L,Eq,(· < ·),⟨fun _ => rfl,Eq.symm,Eq.trans⟩,by rintro _ _ _ _ rfl rfl h; exact h,
    fun h l => (ne_of_lt l) h,lt_trichotomy,lt_trans⟩

inductive Three (B : Type u) (M : Type v) (U : Type w) where
  | low : B → Three B M U
  | mid : M → Three B M U
  | high : U → Three B M U

section
variable (B : Line.{u}) (K : Family.{v}) (U : Line.{w})

def sandSame : Three B.Name K.Name U.Name → Three B.Name K.Name U.Name → Prop
  | .low x, .low y => B.same x y
  | .mid x, .mid y => K.same x y
  | .high x, .high y => U.same x y
  | _, _ => False

def sandBelow : Three B.Name K.Name U.Name → Three B.Name K.Name U.Name → Prop
  | .low x, .low y => B.below x y
  | .low _, _ => True
  | .mid _, .low _ => False
  | .mid x, .mid y => K.below x y
  | .mid _, .high _ => True
  | .high x, .high y => U.below x y
  | .high _, _ => False

def sandMove (f : K.Name → K.Name) : Three B.Name K.Name U.Name → Three B.Name K.Name U.Name
  | .low x => .low x
  | .mid x => .mid (f x)
  | .high x => .high x

/-- The family K between two linear orders; the arrows move K only. -/
def sand : Family where
  Name := Three B.Name K.Name U.Name
  same := sandSame B K U
  below := sandBelow B K U
  act c := sandMove B K U (K.act c)
  skip i := sandMove B K U (K.skip i)
  mark n := .mid (K.mark n)
  supp x := match x with
    | .mid x => K.supp x
    | _ => ∅
  fresh x y z := (¬ sandBelow B K U y x ∧ sandSame B K U z x) ∨ (sandBelow B K U y x ∧ sandSame B K U z y)

variable {K}

theorem sand_frame (T : Frame H K) : Frame H (sand B K U) where
  equiv := by
    refine ⟨?_,?_,?_⟩
    · rintro (x|x|x)
      exacts [B.equiv.refl x,T.equiv.refl x,U.equiv.refl x]
    · rintro (x|x|x) (y|y|y) h
      exacts [B.equiv.symm h,h.elim,h.elim,h.elim,T.equiv.symm h,h.elim,h.elim,h.elim,U.equiv.symm h]
    · rintro (x|x|x) (y|y|y) (z|z|z) h k <;>
        first | exact h.elim | exact k.elim | exact B.equiv.trans h k | exact T.equiv.trans h k | exact U.equiv.trans h k
  act_same c := by
    rintro (x|x|x) (y|y|y) h
    exacts [h,h.elim,h.elim,h.elim,T.act_same c h,h.elim,h.elim,h.elim,h]
  skip_same i := by
    rintro (x|x|x) (y|y|y) h
    exacts [h,h.elim,h.elim,h.elim,T.skip_same i h,h.elim,h.elim,h.elim,h]
  below_same := by
    rintro (x|x|x) (y|y|y) (z|z|z) (t|t|t) h k l <;>
      first | exact h.elim | exact k.elim | exact l.elim | exact trivial | exact B.below_same h k l |
        exact T.below_same h k l | exact U.below_same h k l
  apart := by
    rintro (x|x|x) (y|y|y) h l <;>
      first | exact h.elim | exact l.elim | exact B.apart h l | exact T.apart h l | exact U.apart h l
  linear := by
    rintro (x|x|x) (y|y|y) <;>
      first | exact B.linear x y | exact T.linear x y | exact U.linear x y | exact Or.inl trivial |
        exact Or.inr (Or.inr trivial)
  below_trans := by
    rintro (x|x|x) (y|y|y) (z|z|z) h k <;>
      first | exact h.elim | exact k.elim | exact trivial | exact B.below_trans h k | exact T.below_trans h k |
        exact U.below_trans h k
  mark_below := T.mark_below
  mark_act := T.mark_act
  mark_skip := T.mark_skip
  act_below c := by
    rintro (x|x|x) (y|y|y) <;> first | exact Iff.rfl | exact T.act_below c x y
  skip_below i := by
    rintro (x|x|x) (y|y|y) <;> first | exact Iff.rfl | exact T.skip_below i x y
  faces h := by
    rintro (x|x|x)
    exacts [B.equiv.refl x,T.faces h x,U.equiv.refl x]
  reuse i c := by
    rintro (x|x|x)
    exacts [B.equiv.refl x,T.reuse i c x,U.equiv.refl x]
  supp_iff := by
    rintro (x|x|x) i
    · exact ⟨fun h => h.elim,fun h => h (B.equiv.refl x)⟩
    · exact T.supp_iff x i
    · exact ⟨fun h => h.elim,fun h => h (U.equiv.refl x)⟩
  fresh_iff _ _ _ := Iff.rfl

theorem sand_skips (w : List ℕ) (x : K.Name) : (sand B K U).skips w (.mid x) = .mid (K.skips w x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (sand B K U).skip i ((sand B K U).skips w _) = _
    rw [ih]
    rfl

theorem sand_split (T : Laws H K) : (sand B K U).Split := by
  rintro (x|x|x)
  · exact Or.inr ⟨fun _ => B.equiv.refl x,fun _ => B.equiv.refl x⟩
  · obtain ⟨w,n,e⟩ := T.reached x
    refine Or.inl ⟨w,n,?_⟩
    rw [sand_skips]
    exact e
  · exact Or.inr ⟨fun _ => U.equiv.refl x,fun _ => U.equiv.refl x⟩

end

/-- The frame and the splitting pass to every family with a map into one that has them. -/
theorem frame_of_map {F : Family.{u}} {G : Family.{v}} {f : F.Name → G.Name} (T : Frame H G) (m : IsMap F G f) :
    Frame H F where
  equiv := ⟨fun x => (m.same x x).mp (T.equiv.refl _),
    fun {x y} h => (m.same y x).mp (T.equiv.symm ((m.same x y).mpr h)),
    fun {x y z} h k => (m.same x z).mp (T.equiv.trans ((m.same x y).mpr h) ((m.same y z).mpr k))⟩
  act_same c x y h := (m.same _ _).mp (T.equiv.trans (m.act c x) (T.equiv.trans
    (T.act_same c ((m.same x y).mpr h)) (T.equiv.symm (m.act c y))))
  skip_same i x y h := (m.same _ _).mp (T.equiv.trans (m.skip i x) (T.equiv.trans
    (T.skip_same i ((m.same x y).mpr h)) (T.equiv.symm (m.skip i y))))
  below_same h k l := (m.below _ _).mp
    (T.below_same ((m.same _ _).mpr h) ((m.same _ _).mpr k) ((m.below _ _).mpr l))
  apart h l := T.apart ((m.same _ _).mpr h) ((m.below _ _).mpr l)
  linear x y := by
    have h := T.linear (f x) (f y)
    rwa [m.below,m.same,m.below] at h
  below_trans h k := (m.below _ _).mp (T.below_trans ((m.below _ _).mpr h) ((m.below _ _).mpr k))
  mark_below a b := by
    rw [← m.below]
    exact ⟨fun h => (T.mark_below a b).mp (T.below_same (m.mark a) (m.mark b) h),
      fun h => T.below_same (T.equiv.symm (m.mark a)) (T.equiv.symm (m.mark b)) ((T.mark_below a b).mpr h)⟩
  mark_act c n := (m.same _ _).mp (T.equiv.trans (m.act c _) (T.equiv.trans
    (T.act_same c (m.mark n)) (T.equiv.trans (T.mark_act c n) (T.equiv.symm (m.mark _)))))
  mark_skip i n := (m.same _ _).mp (T.equiv.trans (m.skip i _) (T.equiv.trans
    (T.skip_same i (m.mark n)) (T.equiv.trans (T.mark_skip i n) (T.equiv.symm (m.mark _)))))
  act_below c x y := by
    rw [← m.below,← m.below]
    exact ⟨fun h => (T.act_below c _ _).mp (T.below_same (m.act c x) (m.act c y) h),
      fun h => T.below_same (T.equiv.symm (m.act c x)) (T.equiv.symm (m.act c y)) ((T.act_below c _ _).mpr h)⟩
  skip_below i x y := by
    rw [← m.below,← m.below]
    exact ⟨fun h => (T.skip_below i _ _).mp (T.below_same (m.skip i x) (m.skip i y) h),
      fun h => T.below_same (T.equiv.symm (m.skip i x)) (T.equiv.symm (m.skip i y)) ((T.skip_below i _ _).mpr h)⟩
  faces {i j} l x := by
    have two (a b : ℕ) : G.same (f (F.skip a (F.skip b x))) (G.skip a (G.skip b (f x))) :=
      T.equiv.trans (m.skip a _) (T.skip_same a (m.skip b x))
    exact (m.same _ _).mp (T.equiv.trans (two _ _) (T.equiv.trans (T.faces l (f x)) (T.equiv.symm (two _ _))))
  reuse i c x := (m.same _ _).mp (T.equiv.trans (T.equiv.trans (m.skip i _)
    (T.skip_same i (m.act c x))) (T.equiv.trans (T.reuse i c (f x)) (T.equiv.symm
      (T.equiv.trans (m.act _ _) (T.act_same _ (m.skip i x))))))
  supp_iff x i := by
    rw [← m.supp,T.supp_iff,← m.same]
    exact not_congr ⟨fun h => T.equiv.trans (m.skip _ _) (T.equiv.trans h (T.equiv.symm (m.skip _ _))),
      fun h => T.equiv.trans (T.equiv.symm (m.skip _ _)) (T.equiv.trans h (m.skip _ _))⟩
  fresh_iff x y z := by rw [← m.fresh,T.fresh_iff,m.below,m.same,m.same]

theorem split_of_map {F : Family.{u}} {G : Family.{v}} {f : F.Name → G.Name} (T : Frame H G) (m : IsMap F G f)
    (s : G.Split) : F.Split := by
  have k (w : List ℕ) (x : F.Name) : G.same (f (F.skips w x)) (G.skips w (f x)) := by
    induction w with
    | nil => exact T.equiv.refl _
    | cons i w ih => exact T.equiv.trans (m.skip i _) (T.skip_same i ih)
  intro x
  rcases s (f x) with ⟨w,n,e⟩|⟨a,b⟩
  · exact Or.inl ⟨w,n,(m.same _ _).mp (T.equiv.trans (k w x) (T.equiv.trans e (T.equiv.symm (m.mark n))))⟩
  · exact Or.inr ⟨fun c => (m.same _ _).mp (T.equiv.trans (m.act c x) (a c)),
      fun i => (m.same _ _).mp (T.equiv.trans (m.skip i x) (b i))⟩

/-- A part of a family as a linear order. -/
def Frame.line {F : Family.{u}} (T : Frame H F) (p : F.Name → Prop) : Line.{u} :=
  ⟨{x // p x},fun x y => F.same x.val y.val,fun x y => F.below x.val y.val,
    ⟨fun _ => T.equiv.refl _,T.equiv.symm,T.equiv.trans⟩,fun h k l => T.below_same h k l,fun h => T.apart h,
    fun _ _ => T.linear _ _,fun h k => T.below_trans h k⟩

/-- **The families whose names become marks or are fixed**: a linear order below, a family with all laws in the
middle, a linear order on top. By `sand_frame` and `sand_split` the two orders are arbitrary. -/
theorem split_iff (F : Family.{u}) : Frame H F ∧ F.Split ↔ ∃ (B U : Line.{u}) (K : Family.{u}), Laws H K ∧
    ∃ f : F.Name → (sand B K U).Name, IsMap F (sand B K U) f := by
  constructor
  · rintro ⟨T,s⟩
    classical
    refine ⟨T.line fun x => F.Fixed x ∧ ¬ F.below (F.mark 0) x,T.line fun x => F.Fixed x ∧ F.below (F.mark 0) x,
      T.part,T.part_laws,fun x => if r : F.Reached x then .mid ⟨x,r⟩ else
        if l : F.below (F.mark 0) x then .high ⟨x,(s x).resolve_left r,l⟩ else .low ⟨x,(s x).resolve_left r,l⟩,?_⟩
    set f : F.Name → (sand (T.line fun x => F.Fixed x ∧ ¬ F.below (F.mark 0) x) T.part
      (T.line fun x => F.Fixed x ∧ F.below (F.mark 0) x)).Name := fun x =>
        if r : F.Reached x then .mid ⟨x,r⟩ else
        if l : F.below (F.mark 0) x then .high ⟨x,(s x).resolve_left r,l⟩ else .low ⟨x,(s x).resolve_left r,l⟩ with hf
    have mid {x : F.Name} (r : F.Reached x) : f x = .mid ⟨x,r⟩ := dif_pos r
    have high {x : F.Name} (h : F.Fixed x) (l : F.below (F.mark 0) x) : f x = .high ⟨x,h,l⟩ := by
      rw [hf]
      simp only [dif_neg (fun r => T.not_both r h),dif_pos l]
    have low {x : F.Name} (h : F.Fixed x) (l : ¬ F.below (F.mark 0) x) : f x = .low ⟨x,h,l⟩ := by
      rw [hf]
      simp only [dif_neg (fun r => T.not_both r h),dif_neg l]
    have asym {x y : F.Name} (h : F.below x y) (k : F.below y x) : False :=
      T.apart (T.equiv.refl _) (T.below_trans h k)
    have three (x : F.Name) : F.Reached x ∨ (F.Fixed x ∧ ¬ F.below (F.mark 0) x) ∨
        (F.Fixed x ∧ F.below (F.mark 0) x) := by
      rcases s x with r|h
      · exact Or.inl r
      · by_cases l : F.below (F.mark 0) x
        · exact Or.inr (Or.inr ⟨h,l⟩)
        · exact Or.inr (Or.inl ⟨h,l⟩)
    have S := sand_frame (H := H) (T.line fun x => F.Fixed x ∧ ¬ F.below (F.mark 0) x)
      (T.line fun x => F.Fixed x ∧ F.below (F.mark 0) x) ((laws_iff_frame T.part).mp T.part_laws).1
    have below (x y : F.Name) : (sand _ T.part _).below (f x) (f y) ↔ F.below x y := by
      rcases three x with r|⟨h,l⟩|⟨h,l⟩ <;> rcases three y with r'|⟨h',l'⟩|⟨h',l'⟩
      · rw [mid r,mid r']; exact Iff.rfl
      · rw [mid r,low h' l']; exact ⟨fun h => h.elim,fun k => asym k (T.fixed_below h' r l')⟩
      · rw [mid r,high h' l']; exact ⟨fun _ => T.fixed_above h' r l',fun _ => trivial⟩
      · rw [low h l,mid r']; exact ⟨fun _ => T.fixed_below h r' l,fun _ => trivial⟩
      · rw [low h l,low h' l']; exact Iff.rfl
      · rw [low h l,high h' l']
        exact ⟨fun _ => T.below_trans (T.fixed_below h (T.reached_mark 0) l) l',fun _ => trivial⟩
      · rw [high h l,mid r']; exact ⟨fun h => h.elim,fun k => asym k (T.fixed_above h r' l)⟩
      · rw [high h l,low h' l']
        exact ⟨fun h => h.elim,fun k => asym k (T.below_trans (T.fixed_below h' (T.reached_mark 0) l') l)⟩
      · rw [high h l,high h' l']; exact Iff.rfl
    have same (x y : F.Name) : (sand _ T.part _).same (f x) (f y) ↔ F.same x y := by
      constructor
      · intro h
        rcases T.linear x y with l|l|l
        · exact (S.apart h ((below x y).mpr l)).elim
        · exact l
        · exact (S.apart (S.equiv.symm h) ((below y x).mpr l)).elim
      · intro h
        rcases S.linear (f x) (f y) with l|l|l
        · exact (T.apart h ((below x y).mp l)).elim
        · exact l
        · exact (T.apart (T.equiv.symm h) ((below y x).mp l)).elim
    refine ⟨same,below,?_,?_,?_,?_,?_⟩
    · intro c x
      rcases three x with r|⟨h,l⟩|⟨h,l⟩
      · rw [mid r,mid (T.reached_act c r)]; exact T.equiv.refl _
      · refine S.equiv.trans ((same _ _).mpr (h.1 c)) ?_
        rw [low h l]; exact T.equiv.refl _
      · refine S.equiv.trans ((same _ _).mpr (h.1 c)) ?_
        rw [high h l]; exact T.equiv.refl _
    · intro i x
      rcases three x with r|⟨h,l⟩|⟨h,l⟩
      · rw [mid r,mid (T.reached_skip i r)]; exact T.equiv.refl _
      · refine S.equiv.trans ((same _ _).mpr (h.2 i)) ?_
        rw [low h l]; exact T.equiv.refl _
      · refine S.equiv.trans ((same _ _).mpr (h.2 i)) ?_
        rw [high h l]; exact T.equiv.refl _
    · intro n
      rw [mid (T.reached_mark n)]; exact T.equiv.refl _
    · intro x
      have e (h : F.Fixed x) : F.supp x = ∅ := by
        ext i
        rw [T.supp_iff]
        exact ⟨fun k => k (T.equiv.trans (h.2 i) (T.equiv.symm (h.2 (i+1)))),fun k => k.elim⟩
      rcases three x with r|⟨h,l⟩|⟨h,l⟩
      · rw [mid r]; rfl
      · rw [low h l,e h]; rfl
      · rw [high h l,e h]; rfl
    · intro x y z
      rw [S.fresh_iff,T.fresh_iff,below,same,same]
  · rintro ⟨B,U,K,L,f,m⟩
    have S := sand_frame B U ((laws_iff_frame K).mp L).1
    exact ⟨frame_of_map S m,split_of_map S m (sand_split B U L)⟩

/-- The laws are the case without fixed names. -/
theorem laws_iff_split (F : Family.{u}) : Laws H F ↔ (Frame H F ∧ F.Split) ∧ ∀ x, ¬ F.Fixed x := by
  rw [laws_iff_frame]
  exact ⟨fun ⟨T,r⟩ => ⟨⟨T,fun x => Or.inl (r x)⟩,fun x h => T.not_both (r x) h⟩,
    fun ⟨⟨T,s⟩,n⟩ => ⟨T,fun x => (s x).resolve_right (n x)⟩⟩

end LogicUnity.CrossRepo.MainTrack
