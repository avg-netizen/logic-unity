import LogicUnity.CrossRepo.JointPinsWellorderPieceAlgebra
import LogicUnity.CrossRepo.JointPinsFullLimitProfile
import LogicUnity.CrossRepo.JointPinsFullLimitNoExtra

/-!
# Track A: which maps, supports and repeated witnesses a common construction must preserve

`Family` is the raw data that each of the four families supplies: names with their own equality and order,
the arrows (words of the compiler, and the omission of one position), the marks, the supports, and the
name that a product of two independent copies gets. `Laws` says what has to hold. `Common` is the
statement that the row TRACK A of the roadmap waits for, and `Same` is its strong form.

The main theorem `laws_iff` says that the laws describe exactly the parts of one object, the critical
names of the initial model over ℕ (the predilator of A-R1745 at the order ℕ).
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces

universe u v

/-! ### The data and the laws -/

/-- What a family has to supply. Nothing is required here. -/
structure Family where
  /-- the names -/
  Name : Type u
  /-- when two names count as equal -/
  same : Name → Name → Prop
  below : Name → Name → Prop
  /-- the arrow given by a word of the compiler (generator, application, composition) -/
  act : Code → Name → Name
  /-- the arrow of positions that leaves out position i (for words, tables and idempotents defined by the word uᵢ) -/
  skip : ℕ → Name → Name
  /-- the name of the n-th critical point -/
  mark : ℕ → Name
  /-- the positions on which a name depends, as the family defines them (for words, tables and idempotents by the words uᵢ) -/
  supp : Name → Set ℕ
  /-- `fresh x y z`: z names the product of two independent copies, first x, then y -/
  fresh : Name → Name → Name → Prop

variable (H : Leveled)

/-- Where the word c sends the n-th critical point, in the initial model. -/
noncomputable def point (c : Code) (n : ℕ) : ℕ := (initial H).act (build H c) n

/-- Where the omission of position i sends the n-th critical point: the action of the word uᵢ. -/
noncomputable def slot (i n : ℕ) : ℕ := Limit.step (D := initial H) (root H) i n

/-- Several omissions, the last one of the list first. -/
def Family.skips (F : Family.{u}) : List ℕ → F.Name → F.Name
  | [], x => x
  | i :: w, x => F.skip i (F.skips w x)

/-- The laws. -/
structure Laws (F : Family.{u}) : Prop where
  equiv : Equivalence F.same
  act_same : ∀ c {x y}, F.same x y → F.same (F.act c x) (F.act c y)
  skip_same : ∀ i {x y}, F.same x y → F.same (F.skip i x) (F.skip i y)
  below_same : ∀ {x y x' y'}, F.same x x' → F.same y y' → F.below x y → F.below x' y'
  /-- names are linearly ordered up to `same` -/
  apart : ∀ {x y}, F.same x y → ¬ F.below x y
  linear : ∀ x y, F.below x y ∨ F.same x y ∨ F.below y x
  /-- marks are ordered as the critical points of the initial model, and arrows move them in the same way -/
  mark_below : ∀ m n, F.below (F.mark m) (F.mark n) ↔ m < n
  mark_act : ∀ c n, F.same (F.act c (F.mark n)) (F.mark (point H c n))
  mark_skip : ∀ i n, F.same (F.skip i (F.mark n)) (F.mark (slot H i n))
  skip_below : ∀ i x y, F.below (F.skip i x) (F.skip i y) ↔ F.below x y
  /-- the relation between two omissions -/
  faces : ∀ {i j}, i ≤ j → ∀ x, F.same (F.skip (j+1) (F.skip i x)) (F.skip i (F.skip j x))
  /-- the repeated witness: one and the same arrow (the omission of i, on words the application of uᵢ)
  is used on the actor and on the name -/
  reuse : ∀ i c x, F.same (F.skip i (F.act c x)) (F.act (.app (orbitWord i) c) (F.skip i x))
  /-- every name becomes a mark after finitely many omissions -/
  reached : ∀ x, ∃ w n, F.same (F.skips w x) (F.mark n)
  /-- a name depends on i iff it distinguishes the omission of i from the omission of i+1 -/
  supp_iff : ∀ x i, i ∈ F.supp x ↔ ¬ F.same (F.skip i x) (F.skip (i+1) x)
  /-- two independent copies give the lower of the two names; in particular `fresh x x x` -/
  fresh_iff : ∀ x y z, F.fresh x y z ↔ (¬ F.below y x ∧ F.same z x) ∨ (F.below y x ∧ F.same z y)

/-- A map between two families: it preserves and reflects equality, order, supports and fresh products,
and commutes with all arrows and marks. -/
structure IsMap (F : Family.{u}) (G : Family.{v}) (f : F.Name → G.Name) : Prop where
  same : ∀ x y, G.same (f x) (f y) ↔ F.same x y
  below : ∀ x y, G.below (f x) (f y) ↔ F.below x y
  act : ∀ c x, G.same (f (F.act c x)) (G.act c (f x))
  skip : ∀ i x, G.same (f (F.skip i x)) (G.skip i (f x))
  mark : ∀ n, G.same (f (F.mark n)) (G.mark n)
  supp : ∀ x, G.supp (f x) = F.supp x
  fresh : ∀ x y z, G.fresh (f x) (f y) (f z) ↔ F.fresh x y z

/-- **The statement for TRACK A.** One object with the laws, and a map of each family into it. -/
def Common {ι : Type v} (F : ι → Family.{u}) : Prop :=
  ∃ T : Family.{0}, Laws H T ∧ ∀ i, ∃ f, IsMap (F i) T f

/-- **The strong form.** The maps are also onto: every name of the common object occurs in each family. -/
def Same {ι : Type v} (F : ι → Family.{u}) : Prop :=
  ∃ T : Family.{0}, Laws H T ∧ ∀ i, ∃ f, IsMap (F i) T f ∧ ∀ y, ∃ x, T.same (f x) y

/-! ### Consequences of the laws -/

variable {H}

theorem skips_map {F : Family.{u}} {G : Family.{v}} {f : F.Name → G.Name} (T : Laws H G)
    (m : IsMap F G f) (w : List ℕ) (x : F.Name) : G.same (f (F.skips w x)) (G.skips w (f x)) := by
  induction w with
  | nil => exact T.equiv.refl _
  | cons i w ih => exact T.equiv.trans (m.skip i _) (T.skip_same i ih)

/-- The laws pass to every family that has a map into one with the laws. -/
theorem laws_of_map {F : Family.{u}} {G : Family.{v}} {f : F.Name → G.Name} (T : Laws H G)
    (m : IsMap F G f) : Laws H F where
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
  mark_below a b := by
    rw [← m.below]
    exact ⟨fun h => (T.mark_below a b).mp (T.below_same (m.mark a) (m.mark b) h),
      fun h => T.below_same (T.equiv.symm (m.mark a)) (T.equiv.symm (m.mark b))
        ((T.mark_below a b).mpr h)⟩
  mark_act c n := (m.same _ _).mp (T.equiv.trans (m.act c _) (T.equiv.trans
    (T.act_same c (m.mark n)) (T.equiv.trans (T.mark_act c n) (T.equiv.symm (m.mark _)))))
  mark_skip i n := (m.same _ _).mp (T.equiv.trans (m.skip i _) (T.equiv.trans
    (T.skip_same i (m.mark n)) (T.equiv.trans (T.mark_skip i n) (T.equiv.symm (m.mark _)))))
  skip_below i x y := by
    rw [← m.below,← m.below]
    exact ⟨fun h => (T.skip_below i _ _).mp (T.below_same (m.skip i x) (m.skip i y) h),
      fun h => T.below_same (T.equiv.symm (m.skip i x)) (T.equiv.symm (m.skip i y))
        ((T.skip_below i _ _).mpr h)⟩
  faces {i j} l x := by
    have two (a b : ℕ) : G.same (f (F.skip a (F.skip b x))) (G.skip a (G.skip b (f x))) :=
      T.equiv.trans (m.skip a _) (T.skip_same a (m.skip b x))
    exact (m.same _ _).mp (T.equiv.trans (two _ _) (T.equiv.trans (T.faces l (f x))
      (T.equiv.symm (two _ _))))
  reuse i c x := (m.same _ _).mp (T.equiv.trans (T.equiv.trans (m.skip i _)
    (T.skip_same i (m.act c x))) (T.equiv.trans (T.reuse i c (f x)) (T.equiv.symm
      (T.equiv.trans (m.act _ _) (T.act_same _ (m.skip i x))))))
  reached x := by
    obtain ⟨w,n,h⟩ := T.reached (f x)
    exact ⟨w,n,(m.same _ _).mp (T.equiv.trans (skips_map T m w x)
      (T.equiv.trans h (T.equiv.symm (m.mark n))))⟩
  supp_iff x i := by
    rw [← m.supp,T.supp_iff,← m.same]
    exact not_congr ⟨fun h => T.equiv.trans (m.skip _ _) (T.equiv.trans h (T.equiv.symm (m.skip _ _))),
      fun h => T.equiv.trans (T.equiv.symm (m.skip _ _)) (T.equiv.trans h (m.skip _ _))⟩
  fresh_iff x y z := by rw [← m.fresh,T.fresh_iff,m.below,m.same,m.same]

theorem Laws.skip_inj {F : Family.{u}} (T : Laws H F) (i : ℕ) (x y : F.Name) :
    F.same (F.skip i x) (F.skip i y) ↔ F.same x y := by
  refine ⟨fun h => ?_,T.skip_same i⟩
  rcases T.linear x y with l|l|l
  · exact (T.apart h ((T.skip_below i x y).mpr l)).elim
  · exact l
  · exact (T.apart (T.equiv.symm h) ((T.skip_below i y x).mpr l)).elim

theorem Laws.mark_same {F : Family.{u}} (T : Laws H F) (m n : ℕ) :
    F.same (F.mark m) (F.mark n) ↔ m = n := by
  refine ⟨fun h => ?_,fun h => h ▸ T.equiv.refl _⟩
  rcases lt_trichotomy m n with l|l|l
  · exact (T.apart h ((T.mark_below m n).mpr l)).elim
  · exact l
  · exact (T.apart (T.equiv.symm h) ((T.mark_below n m).mpr l)).elim

theorem Family.skips_append (F : Family.{u}) (l r : List ℕ) (x : F.Name) :
    F.skips (l ++ r) x = F.skips l (F.skips r x) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.cons_append,Family.skips,Family.skips,ih]

theorem Laws.skips_same {F : Family.{u}} (T : Laws H F) (w : List ℕ) (x y : F.Name) :
    F.same (F.skips w x) (F.skips w y) ↔ F.same x y := by
  induction w with
  | nil => rfl
  | cons i w ih => exact (T.skip_inj i _ _).trans ih

theorem Laws.skips_below {F : Family.{u}} (T : Laws H F) (w : List ℕ) (x y : F.Name) :
    F.below (F.skips w x) (F.skips w y) ↔ F.below x y := by
  induction w with
  | nil => rfl
  | cons i w ih => exact (T.skip_below i _ _).trans ih

variable (H) in
/-- The marks under several omissions. -/
noncomputable def slots (w : List ℕ) (n : ℕ) : ℕ :=
  traverse (Limit.Stages.points (D := initial H) (root H)) w n

theorem Laws.skips_mark {F : Family.{u}} (T : Laws H F) (w : List ℕ) (n : ℕ) :
    F.same (F.skips w (F.mark n)) (F.mark (slots H w n)) := by
  induction w with
  | nil => exact T.equiv.refl _
  | cons i w ih => exact T.equiv.trans (T.skip_same i ih) (T.mark_skip i _)

/-- The word c after several omissions: each omission is applied to it. -/
def carry : List ℕ → Code → Code
  | [], c => c
  | i :: w, c => .app (orbitWord i) (carry w c)

theorem Laws.skips_act {F : Family.{u}} (T : Laws H F) (w : List ℕ) (c : Code) (x : F.Name) :
    F.same (F.skips w (F.act c x)) (F.act (carry w c) (F.skips w x)) := by
  induction w with
  | nil => exact T.equiv.refl _
  | cons i w ih => exact T.equiv.trans (T.skip_same i ih) (T.reuse i _ _)

theorem build_carry (w : List ℕ) (c : Code) : build H (carry w c) =
    traverse (Limit.Stages.maps (D := initial H) (root H)) w (build H c) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (initial H).app (build H (orbitWord i)) (build H (carry w c)) = _
    rw [ih,build,eval_orbit]
    rfl

/-! ### The insertion system of a family -/

/-- Names up to `same`. -/
def Laws.setoid {F : Family.{u}} (T : Laws H F) : Setoid F.Name := ⟨F.same,T.equiv⟩

/-- The omissions of a family as one of the systems of A-R2355. -/
def Laws.system {F : Family.{u}} (T : Laws H F) : Limit.Stages.Insertion (Quotient T.setoid) where
  jump i := Quotient.map (F.skip i) (fun _ _ h => T.skip_same i h)
  diamond := by
    intro i j l p
    refine Quotient.inductionOn p fun x => ?_
    exact Quotient.sound (T.faces l x)

theorem Laws.system_at {F : Family.{u}} (T : Laws H F) (w : List ℕ) (x : F.Name) :
    traverse T.system w (Quotient.mk T.setoid x) = Quotient.mk T.setoid (F.skips w x) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change T.system.jump i (traverse T.system w _) = _
    rw [ih]
    rfl

/-- Two sequences of omissions have a common continuation. -/
theorem Laws.join {F : Family.{u}} (T : Laws H F) (l r : List ℕ) (x : F.Name) :
    F.same (F.skips (joinWords l r).1 (F.skips l x)) (F.skips (joinWords l r).2 (F.skips r x)) := by
  have h := join_eq T.system l r (Quotient.mk T.setoid x)
  simp only [T.system_at] at h
  exact Quotient.exact h

/-- Any two names become marks under the same omissions. -/
theorem Laws.pair {F : Family.{u}} (T : Laws H F) (x y : F.Name) :
    ∃ w m n, F.same (F.skips w x) (F.mark m) ∧ F.same (F.skips w y) (F.mark n) := by
  obtain ⟨l,i,p⟩ := T.reached x
  obtain ⟨r,j,q⟩ := T.reached y
  refine ⟨(joinWords l r).1 ++ l,slots H (joinWords l r).1 i,slots H (joinWords l r).2 j,?_,?_⟩
  · rw [F.skips_append]
    exact T.equiv.trans ((T.skips_same _ _ _).mpr p) (T.skips_mark _ _)
  rw [F.skips_append]
  exact T.equiv.trans (T.join l r y) (T.equiv.trans ((T.skips_same _ _ _).mpr q) (T.skips_mark _ _))

/-! ### The critical names -/

variable (H)

/-- The names of the critical predilator of the initial model over the order ℕ. -/
abbrev Critical := Limit.Obj (D := initial H) (root H) ℕ

theorem self_match : Matches (B := initial H) (E := initial H) (root H) (root H) := fun _ _ => rfl

/-- The action of the elements of the initial model on all critical names (A-R2355). -/
noncomputable def run (a : (initial H).A) : Critical H → Critical H :=
  Respects.act (self_match H).exchange a

/-- **The common object**: the critical names over ℕ with their own order, relabelling and support. -/
noncomputable def critical : Family.{0} where
  Name := Critical H
  same := Eq
  below := (· < ·)
  act c := run H (build H c)
  skip i := Limit.relabel (D := initial H) (root H) (Limit.skipEmb i)
  mark := Limit.anchor (D := initial H) (root H)
  supp x := ↑(Limit.supp x)
  fresh x y z := z = min x y

variable {H}

theorem critical_skips (w : List ℕ) (x : Critical H) : (critical H).skips w x =
    Limit.relabel (D := initial H) (root H) (routing w) x := by
  induction w with
  | nil => exact (Limit.relabel_id _).symm
  | cons i w ih =>
    change Limit.relabel (D := initial H) (root H) (Limit.skipEmb i) ((critical H).skips w x) = _
    rw [ih,← Limit.relabel_comp]
    rfl

variable (H) in
/-- The critical names satisfy the laws. -/
theorem critical_laws : Laws H (critical H) where
  equiv := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  act_same _ _ _ h := congrArg _ h
  skip_same _ _ _ h := congrArg _ h
  below_same := by rintro _ _ _ _ rfl rfl h; exact h
  apart h l := (ne_of_lt l) h
  linear x y := lt_trichotomy (α := Critical H) x y
  mark_below _ _ := (Limit.anchor_mono (D := initial H) (root H)).lt_iff_lt
  mark_act c n := (self_match H).exchange.base (build H c) n
  mark_skip i n := Limit.anchor_step (D := initial H) (root H) i n
  skip_below i _ _ := (Limit.relabel (D := initial H) (root H) (Limit.skipEmb i)).lt_iff_lt
  faces l x := by
    have h := fun i j => critical_skips (H := H) [i,j] x
    change (critical H).skips [_,_] x = (critical H).skips [_,_] x
    rw [h,h]
    refine Limit.pred (D := initial H) (root H) |>.map_congr (fun n => ?_) x
    exact indices.diamond l n
  reuse i c x := by
    have h := (self_match H).exchange.step (build H c) i x
    refine h.trans ?_
    change run H _ _ = run H (build H (carry [i] c)) _
    rw [build_carry]
    rfl
  reached x := by
    obtain ⟨w,n,h⟩ := reaches_point (B := initial H) (root H) x
    exact ⟨w,n,(critical_skips w x).trans h⟩
  supp_iff x i := by
    have h := Limit.face_test (Limit.pred (D := initial H) (root H)) x i
    exact (not_iff_not.mpr h).trans not_not |>.symm
  fresh_iff x y z := by
    have h (x y z : Critical H) : z = min x y ↔ (¬ y < x ∧ z = x) ∨ (y < x ∧ z = y) := by
      rcases lt_or_ge y x with l|l
      · simp [l,min_eq_right l.le]
      · simp [l.not_gt,min_eq_left l]
    exact h x y z

/-! ### The critical names contain every family with the laws, in exactly one way -/

theorem Laws.descend {F : Family.{u}} (T : Laws H F) {w : List ℕ} {n : ℕ} {x : F.Name}
    (e : F.same (F.skips w x) (F.mark n)) :
    ∃ y : Critical H, (critical H).skips w y = (critical H).mark n := by
  simp only [critical_skips]
  apply (Limit.relabel_range _ _).mpr
  intro i v
  by_contra d
  have g : i ∉ Set.range (routing w) := d
  apply (Limit.anchor_support _ _ _).mp v
  have h := traverse_hole T.system g (Quotient.mk T.setoid x)
  rw [T.system_at] at h
  have k : F.same (F.skip i (F.skips w x)) (F.skip (i+1) (F.skips w x)) := Quotient.exact h
  apply (T.mark_same _ _).mp
  exact T.equiv.trans (T.equiv.symm (T.mark_skip i n)) (T.equiv.trans (T.skip_same _ (T.equiv.symm e))
    (T.equiv.trans k (T.equiv.trans (T.skip_same _ e) (T.mark_skip _ n))))

theorem Laws.assigned {F : Family.{u}} (T : Laws H F) (x : F.Name) : ∃! y : Critical H,
    ∀ w n, F.same (F.skips w x) (F.mark n) → (critical H).skips w y = (critical H).mark n := by
  have K := critical_laws H
  obtain ⟨w,n,e⟩ := T.reached x
  obtain ⟨y,d⟩ := T.descend e
  refine ⟨y,fun v m g => ?_,fun a h => (K.skips_same w _ _).mp ((h w n e).trans d.symm)⟩
  have t := T.equiv.trans (T.equiv.symm (T.equiv.trans ((T.skips_same _ _ _).mpr e) (T.skips_mark _ _)))
    (T.equiv.trans (T.join w v x) (T.equiv.trans ((T.skips_same _ _ _).mpr g) (T.skips_mark _ _)))
  have q := (T.mark_same _ _).mp t
  apply (K.skips_same (joinWords w v).2 _ _).mp
  refine (K.join w v y).symm.trans ((K.equiv.trans ((K.skips_same _ _ _).mpr d) (K.skips_mark _ _)).trans ?_)
  rw [q]
  exact (K.skips_mark _ _).symm

/-- The critical name of a name. -/
noncomputable def Laws.into {F : Family.{u}} (T : Laws H F) (x : F.Name) : Critical H :=
  (T.assigned x).exists.choose

theorem Laws.into_at {F : Family.{u}} (T : Laws H F) {x : F.Name} {w : List ℕ} {n : ℕ}
    (e : F.same (F.skips w x) (F.mark n)) : (critical H).skips w (T.into x) = (critical H).mark n :=
  (T.assigned x).exists.choose_spec w n e

theorem Laws.into_map {F : Family.{u}} (T : Laws H F) : IsMap F (critical H) T.into := by
  have K := critical_laws H
  have same (x y : F.Name) : T.into x = T.into y ↔ F.same x y := by
    obtain ⟨w,m,n,p,q⟩ := T.pair x y
    rw [← T.skips_same w]
    refine Iff.trans (K.skips_same w (T.into x) (T.into y)).symm ?_
    change (critical H).skips w _ = (critical H).skips w _ ↔ _
    rw [T.into_at p,T.into_at q]
    refine (K.mark_same m n).trans ((T.mark_same m n).symm.trans ?_)
    exact ⟨fun h => T.equiv.trans p (T.equiv.trans h (T.equiv.symm q)),
      fun h => T.equiv.trans (T.equiv.symm p) (T.equiv.trans h q)⟩
  have below (x y : F.Name) : T.into x < T.into y ↔ F.below x y := by
    obtain ⟨w,m,n,p,q⟩ := T.pair x y
    rw [← T.skips_below w]
    refine Iff.trans (K.skips_below w (T.into x) (T.into y)).symm ?_
    rw [T.into_at p,T.into_at q]
    refine (K.mark_below m n).trans ((T.mark_below m n).symm.trans ?_)
    exact ⟨T.below_same (T.equiv.symm p) (T.equiv.symm q),T.below_same p q⟩
  have om (i : ℕ) (x : F.Name) : T.into (F.skip i x) = (critical H).skip i (T.into x) := by
    obtain ⟨w,n,e⟩ := T.reached (F.skip i x)
    apply (K.skips_same w _ _).mp
    refine (T.into_at e).trans ?_
    have h : F.same (F.skips (w ++ [i]) x) (F.mark n) := by rw [F.skips_append]; exact e
    have r := T.into_at h
    rw [Family.skips_append] at r
    exact r.symm
  refine ⟨same,below,?_,om,?_,?_,?_⟩
  · intro c x
    obtain ⟨w,n,e⟩ := T.reached x
    apply (K.skips_same w _ _).mp
    refine (T.into_at (n := point H (carry w c) n) (T.equiv.trans (T.skips_act w c x)
      (T.equiv.trans (T.act_same _ e) (T.mark_act _ _)))).trans ?_
    refine Eq.symm ((K.skips_act w c (T.into x)).trans ?_)
    rw [T.into_at e]
    exact K.mark_act _ _
  · intro n
    exact T.into_at (w := []) (T.equiv.refl _)
  · intro x
    ext i
    rw [K.supp_iff,T.supp_iff,← same,om,om]
    rfl
  · intro x y z
    rw [K.fresh_iff,T.fresh_iff,← below,← same,← same]
    rfl

/-- The map into the critical names is unique. -/
theorem Laws.into_unique {F : Family.{u}} (T : Laws H F) {f : F.Name → Critical H}
    (m : IsMap F (critical H) f) : f = T.into := by
  have K := critical_laws H
  funext x
  refine (T.assigned x).unique (fun w n e => ?_) (fun w n e => T.into_at e)
  exact (skips_map K m w x).symm.trans (((m.same _ _).mpr e).trans (m.mark n))

variable (H)

/-- **The laws describe exactly the parts of the critical names**: a family satisfies them iff it has a
map into the critical names, and the map is then unique. -/
theorem laws_iff (F : Family.{u}) :
    Laws H F ↔ ∃! f : F.Name → Critical H, IsMap F (critical H) f :=
  ⟨fun T => ⟨T.into,T.into_map,fun _ m => T.into_unique m⟩,
    fun ⟨_,m,_⟩ => laws_of_map (critical_laws H) m⟩

/-- A common object exists iff each family satisfies the laws. The critical names then serve for all. -/
theorem common_iff {ι : Type v} (F : ι → Family.{u}) : Common H F ↔ ∀ i, Laws H (F i) :=
  ⟨fun ⟨_,T,h⟩ i => laws_of_map T (h i).choose_spec,
    fun h => ⟨_,critical_laws H,fun i => ⟨_,(h i).into_map⟩⟩⟩

end LogicUnity.CrossRepo.MainTrack

#print axioms LogicUnity.CrossRepo.MainTrack.laws_iff
#print axioms LogicUnity.CrossRepo.MainTrack.common_iff
