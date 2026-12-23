import LogicUnity.CrossRepo.RoadCrossRootMainTrackChainFamily

/-!
# Track A: arrows that are least extensions

* `Least F`: every arrow of F is nowhere above a strictly increasing map that has the same values on the marks.
  `LeastR F`: the same with the names that become marks in place of the marks. `Least.weaken`: the first implies the second.
* `arrows_unique`, `arrows_unique_reached`: **what these laws say**: the arrows are determined by the order of the names
  and by their values on the marks (on the names that become marks).
* `Laws.leastR`: with the old laws `LeastR` is empty, since every name becomes a mark.
* `least_of_cover`: a test for least extensions.
* `thick K A`: each name of K is followed by a copy of A. `any_blocks`: **the new laws are still weak**: for each family
  K with the laws and all well-orders B, A, U the family with B below, U above and a copy of A behind each name of K has them.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full

universe u v w

variable {H : Leveled}

/-! ### The law -/

/-- An arrow of the family: that of a word or an omission. -/
def Family.Arrow (F : Family.{u}) (f : F.Name → F.Name) : Prop := (∃ c, f = F.act c) ∨ ∃ i, f = F.skip i

/-- A strictly increasing map of the names. -/
def Family.Rises (F : Family.{u}) (g : F.Name → F.Name) : Prop := ∀ x y, F.below x y → F.below (g x) (g y)

/-- No strictly increasing map with the same values on P is anywhere below f. -/
def Family.LeastOn (F : Family.{u}) (P : F.Name → Prop) (f : F.Name → F.Name) : Prop :=
  ∀ g, F.Rises g → (∀ x, P x → F.same (g x) (f x)) → ∀ x, ¬ F.below (g x) (f x)

/-- The name is a mark. -/
def Family.Marked (F : Family.{u}) (x : F.Name) : Prop := ∃ n, F.same x (F.mark n)

/-- Each arrow is the least strictly increasing map with its values on the marks. -/
def Least (F : Family.{u}) : Prop := ∀ f, F.Arrow f → F.LeastOn F.Marked f

/-- Each arrow is the least strictly increasing map with its values on the names that become marks. -/
def LeastR (F : Family.{u}) : Prop := ∀ f, F.Arrow f → F.LeastOn F.Reached f

theorem Family.LeastOn.weaken {F : Family.{u}} {P Q : F.Name → Prop} (h : ∀ x, P x → Q x) {f : F.Name → F.Name}
    (l : F.LeastOn P f) : F.LeastOn Q f := fun g r e => l g r fun x p => e x (h x p)

section
variable {F : Family.{u}} (T : Frame H F)
include T

theorem Frame.marked_reached {x : F.Name} (h : F.Marked x) : F.Reached x :=
  h.elim fun n e => T.reached_same (T.equiv.symm e) (T.reached_mark n)

theorem Least.weaken (h : Least F) : LeastR F := fun f a => (h f a).weaken fun _ => T.marked_reached

theorem Frame.rises {f : F.Name → F.Name} (a : F.Arrow f) : F.Rises f := by
  rcases a with ⟨c,rfl⟩|⟨i,rfl⟩
  · exact fun x y => (T.act_below c x y).mpr
  · exact fun x y => (T.skip_below i x y).mpr

theorem Frame.arrow_same {f : F.Name → F.Name} (a : F.Arrow f) {x y : F.Name} (h : F.same x y) : F.same (f x) (f y) := by
  rcases a with ⟨c,rfl⟩|⟨i,rfl⟩
  · exact T.act_same c h
  · exact T.skip_same i h

/-- Two least maps with the same values on P are the same. -/
theorem Family.LeastOn.unique {P : F.Name → Prop} {f g : F.Name → F.Name} (hf : F.LeastOn P f) (hg : F.LeastOn P g)
    (rf : F.Rises f) (rg : F.Rises g) (e : ∀ x, P x → F.same (f x) (g x)) (x : F.Name) : F.same (f x) (g x) := by
  rcases T.linear (f x) (g x) with l|l|l
  · exact (hg f rf e x l).elim
  · exact l
  · exact (hf g rg (fun x p => T.equiv.symm (e x p)) x l).elim

omit T in
/-- With the old laws the law is empty. -/
theorem Laws.leastR (L : Laws H F) : LeastR F := fun _ _ _ _ e x l => L.apart (e x (L.reached x)) l

/-- If each name is a mark, then so is the stronger one. -/
theorem least_of_marked (h : ∀ x, F.Marked x) : Least F := fun _ _ _ _ e x l => T.apart (e x (h x)) l

/-- **A test for least extensions.** Let r be well-founded. If each y below f(x), for x outside P, is reached by a value of
f at an earlier name, which lies in P or is smaller for r, then f is least. -/
theorem least_of_cover {P : F.Name → Prop} {f : F.Name → F.Name} {r : F.Name → F.Name → Prop} (w : WellFounded r)
    (h : ∀ x, ¬ P x → ∀ y, F.below y (f x) → ∃ z, F.below z x ∧ (P z ∨ r z x) ∧ ¬ F.below (f z) y) : F.LeastOn P f := by
  intro g rg e x
  induction x using w.induction with
  | h x ih =>
    intro l
    by_cases p : P x
    · exact T.apart (e x p) l
    · obtain ⟨z,zx,k,n⟩ := h x p _ l
      have q := rg _ _ zx
      rcases k with k|k
      · exact n (T.below_same (e z k) (T.equiv.refl _) q)
      · rcases T.linear (f z) (g z) with t|t|t
        · exact n (T.below_trans t q)
        · exact n (T.below_same (T.equiv.symm t) (T.equiv.refl _) q)
        · exact ih z k t

end

/-! ### What the law determines -/

section
variable {F G : Family.{u}}

/-- F with the arrows of another family on the same names. -/
def Family.With (F : Family.{u}) (act : Code → F.Name → F.Name) (skip : ℕ → F.Name → F.Name) : Family.{u} :=
  { F with act := act, skip := skip }

/-- **The arrows are determined by the order and the marks.** Two families on the same names, with the same equality,
order and marks, with the weaker laws and `Least`, have the same arrows up to `same`. -/
theorem arrows_unique {act : Code → F.Name → F.Name} {skip : ℕ → F.Name → F.Name} (T : Frame H F) (S : Frame H (F.With act skip))
    (l : Least F) (k : Least (F.With act skip)) :
    (∀ c x, F.same (F.act c x) (act c x)) ∧ ∀ i x, F.same (F.skip i x) (skip i x) := by
  constructor
  · intro c
    refine Family.LeastOn.unique T (l _ (Or.inl ⟨c,rfl⟩)) (k (act c) (Or.inl ⟨c,rfl⟩)) (T.rises (Or.inl ⟨c,rfl⟩))
      (S.rises (f := act c) (Or.inl ⟨c,rfl⟩)) ?_
    rintro x ⟨n,e⟩
    exact T.equiv.trans (T.equiv.trans (T.act_same c e) (T.mark_act c n))
      (T.equiv.symm (T.equiv.trans (S.act_same c e) (S.mark_act c n)))
  · intro i
    refine Family.LeastOn.unique T (l _ (Or.inr ⟨i,rfl⟩)) (k (skip i) (Or.inr ⟨i,rfl⟩)) (T.rises (Or.inr ⟨i,rfl⟩))
      (S.rises (f := skip i) (Or.inr ⟨i,rfl⟩)) ?_
    rintro x ⟨n,e⟩
    exact T.equiv.trans (T.equiv.trans (T.skip_same i e) (T.mark_skip i n))
      (T.equiv.symm (T.equiv.trans (S.skip_same i e) (S.mark_skip i n)))

/-- With `LeastR`: the arrows are determined by the order and by their values on the names that become marks. -/
theorem arrows_unique_reached {act : Code → F.Name → F.Name} {skip : ℕ → F.Name → F.Name} (T : Frame H F)
    (S : Frame H (F.With act skip)) (l : LeastR F) (k : LeastR (F.With act skip))
    (r : ∀ x, F.Reached x ↔ (F.With act skip).Reached x) (a : ∀ c x, F.Reached x → F.same (F.act c x) (act c x))
    (b : ∀ i x, F.Reached x → F.same (F.skip i x) (skip i x)) :
    (∀ c x, F.same (F.act c x) (act c x)) ∧ ∀ i x, F.same (F.skip i x) (skip i x) := by
  constructor
  · intro c
    exact Family.LeastOn.unique T (l _ (Or.inl ⟨c,rfl⟩)) ((k (act c) (Or.inl ⟨c,rfl⟩)).weaken fun x => (r x).mpr)
      (T.rises (Or.inl ⟨c,rfl⟩)) (S.rises (f := act c) (Or.inl ⟨c,rfl⟩)) (a c)
  · intro i
    exact Family.LeastOn.unique T (l _ (Or.inr ⟨i,rfl⟩)) ((k (skip i) (Or.inr ⟨i,rfl⟩)).weaken fun x => (r x).mpr)
      (T.rises (Or.inr ⟨i,rfl⟩)) (S.rises (f := skip i) (Or.inr ⟨i,rfl⟩)) (b i)

end

/-! ### Blocks behind the names of a family -/

section
variable (K : Family.{u}) (A : Type u) [LinearOrder A] [OrderBot A]

/-- Each name of K is followed by a copy of A; the arrows carry the copies along. -/
def thick : Family.{u} where
  Name := K.Name × A
  same x y := K.same x.1 y.1 ∧ x.2 = y.2
  below x y := K.below x.1 y.1 ∨ (K.same x.1 y.1 ∧ x.2 < y.2)
  act c x := (K.act c x.1,x.2)
  skip i x := (K.skip i x.1,x.2)
  mark n := (K.mark n,⊥)
  supp x := K.supp x.1
  fresh x y z := (¬ (K.below y.1 x.1 ∨ (K.same y.1 x.1 ∧ y.2 < x.2)) ∧ K.same z.1 x.1 ∧ z.2 = x.2) ∨
    ((K.below y.1 x.1 ∨ (K.same y.1 x.1 ∧ y.2 < x.2)) ∧ K.same z.1 y.1 ∧ z.2 = y.2)

variable {K}

theorem thick_frame (T : Frame H K) : Frame H (thick K A) where
  equiv := ⟨fun _ => ⟨T.equiv.refl _,rfl⟩,fun h => ⟨T.equiv.symm h.1,h.2.symm⟩,
    fun h k => ⟨T.equiv.trans h.1 k.1,h.2.trans k.2⟩⟩
  act_same c _ _ h := ⟨T.act_same c h.1,h.2⟩
  skip_same i _ _ h := ⟨T.skip_same i h.1,h.2⟩
  below_same := by
    rintro ⟨x,a⟩ ⟨y,b⟩ ⟨x',a'⟩ ⟨y',b'⟩ ⟨h,rfl⟩ ⟨k,rfl⟩ (l|⟨l,m⟩)
    · exact Or.inl (T.below_same h k l)
    · exact Or.inr ⟨T.equiv.trans (T.equiv.symm h) (T.equiv.trans l k),m⟩
  apart := by
    rintro ⟨x,a⟩ ⟨y,b⟩ ⟨h,k⟩ (l|⟨-,l⟩)
    · exact T.apart h l
    · exact l.ne k
  linear := by
    rintro ⟨x,a⟩ ⟨y,b⟩
    rcases T.linear x y with l|l|l
    · exact Or.inl (Or.inl l)
    · rcases lt_trichotomy a b with m|m|m
      · exact Or.inl (Or.inr ⟨l,m⟩)
      · exact Or.inr (Or.inl ⟨l,m⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨T.equiv.symm l,m⟩))
    · exact Or.inr (Or.inr (Or.inl l))
  below_trans := by
    rintro ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩ (l|⟨l,m⟩) (l'|⟨l',m'⟩)
    · exact Or.inl (T.below_trans l l')
    · exact Or.inl (T.below_same (T.equiv.refl _) l' l)
    · exact Or.inl (T.below_same (T.equiv.symm l) (T.equiv.refl _) l')
    · exact Or.inr ⟨T.equiv.trans l l',m.trans m'⟩
  mark_below m n := ⟨fun h => h.elim (T.mark_below m n).mp fun h => absurd h.2 (lt_irrefl _),
    fun h => Or.inl ((T.mark_below m n).mpr h)⟩
  mark_act c n := ⟨T.mark_act c n,rfl⟩
  mark_skip i n := ⟨T.mark_skip i n,rfl⟩
  act_below c x y := by
    have inj : K.same (K.act c x.1) (K.act c y.1) ↔ K.same x.1 y.1 := by
      refine ⟨fun h => ?_,T.act_same c⟩
      rcases T.linear x.1 y.1 with l|l|l
      · exact (T.apart h ((T.act_below c _ _).mpr l)).elim
      · exact l
      · exact (T.apart (T.equiv.symm h) ((T.act_below c _ _).mpr l)).elim
    exact or_congr (T.act_below c _ _) (and_congr inj Iff.rfl)
  skip_below i x y := or_congr (T.skip_below i _ _) (and_congr (T.skip_inj i _ _) Iff.rfl)
  faces l x := ⟨T.faces l _,rfl⟩
  reuse i c x := ⟨T.reuse i c _,rfl⟩
  supp_iff x i := (T.supp_iff x.1 i).trans (not_congr ⟨fun h => ⟨h,rfl⟩,fun h => h.1⟩)
  fresh_iff _ _ _ := Iff.rfl

variable {A}

theorem thick_reached {x : K.Name} (h : K.Reached x) : (thick K A).Reached (x,⊥) := by
  obtain ⟨w,n,e⟩ := h
  have k : (thick K A).skips w (x,⊥) = (K.skips w x,⊥) := by
    clear e
    induction w with
    | nil => rfl
    | cons i w ih => change (thick K A).skip i ((thick K A).skips w _) = _; rw [ih]; rfl
  exact ⟨w,n,by rw [k]; exact ⟨e,rfl⟩⟩

end

/-- In a family with the laws no name lies above all marks. -/
theorem Laws.bounded {F : Family.{u}} (T : Laws H F) (x : F.Name) : ∃ n, F.below x (F.mark n) := by
  obtain ⟨w,n,e⟩ := T.reached x
  have up (m : ℕ) : m ≤ slots H w m := by
    have mono : StrictMono (slots H w) := fun a b l => by
      rw [← T.mark_below]
      exact T.below_same (T.skips_mark w a) (T.skips_mark w b) ((T.skips_below w _ _).mpr ((T.mark_below a b).mpr l))
    exact mono.le_apply
  refine ⟨n+1,(T.skips_below w _ _).mp (T.below_same (T.equiv.symm e) (T.equiv.symm (T.skips_mark w _)) ?_)⟩
  exact (T.mark_below _ _).mpr ((Nat.lt_succ_self n).trans_le (up _))

section
variable (B A U : Type u) [LinearOrder B] [WellFoundedLT B] [LinearOrder A] [WellFoundedLT A] [OrderBot A]
  [LinearOrder U] [WellFoundedLT U]

/-- B, then the names of K with a copy of A behind each, then U. -/
def brick (K : Family.{u}) : Family.{u} := sand (Line.of B) (thick K A) (Line.of U)

variable {B A U}

omit [WellFoundedLT B] [WellFoundedLT A] [WellFoundedLT U] in
theorem brick_frame {K : Family.{u}} (T : Frame H K) : Frame H (brick B A U K) := sand_frame _ _ (thick_frame A T)

/-- The arrows of a brick are least on each set that contains the first points of the blocks. -/
theorem brick_least {K : Family.{u}} (T : Laws H K) {P : (brick B A U K).Name → Prop} (h : ∀ k : K.Name, P (.mid (k,⊥)))
    {f : (brick B A U K).Name → (brick B A U K).Name} (a : (brick B A U K).Arrow f) : (brick B A U K).LeastOn P f := by
  have S := (laws_iff_frame K).mp T |>.1
  have R := brick_frame (B := B) (A := A) (U := U) S
  obtain ⟨d,dl,dm,du,dk⟩ : ∃ d : K.Name → K.Name, (∀ b, f (.low b) = .low b) ∧ (∀ x, f (.mid x) = .mid (d x.1,x.2)) ∧
      (∀ t, f (.high t) = .high t) ∧ ∀ n, ∃ m, n ≤ m ∧ K.same (d (K.mark n)) (K.mark m) := by
    rcases a with ⟨c,rfl⟩|⟨i,rfl⟩
    · exact ⟨K.act c,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun n => ⟨_,(point_mono c).le_apply,T.mark_act c n⟩⟩
    · exact ⟨K.skip i,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun n => ⟨_,(slot_mono H i).le_apply,T.mark_skip i n⟩⟩
  let code : (brick B A U K).Name → B ⊕ (A ⊕ U) := fun x => match x with
    | .low b => .inl b
    | .mid x => .inr (.inl x.2)
    | .high t => .inr (.inr t)
  have wf : WellFounded (Sum.Lex (· < ·) (Sum.Lex (· < ·) (· < ·)) : B ⊕ (A ⊕ U) → B ⊕ (A ⊕ U) → Prop) :=
    Sum.lex_wf wellFounded_lt (Sum.lex_wf wellFounded_lt wellFounded_lt)
  refine least_of_cover R (InvImage.wf code wf) fun x p y l => ?_
  rcases x with b|⟨k,t⟩|t
  · rw [dl] at l
    rcases y with y|y|y
    · exact ⟨.low y,l,Or.inr (Sum.Lex.inl l),by rw [dl]; exact lt_irrefl _⟩
    · exact l.elim
    · exact l.elim
  · rw [dm] at l
    have pos : (⊥ : A) < t := by
      rcases eq_or_ne t ⊥ with rfl|q
      · exact (p (h k)).elim
      · exact bot_lt_iff_ne_bot.mpr q
    have first : (brick B A U K).below (.mid (k,⊥)) (.mid (k,t)) := Or.inr ⟨T.equiv.refl _,pos⟩
    rcases y with y|⟨k',t'⟩|y
    · exact ⟨_,first,Or.inl (h k),by rw [dm]; exact id⟩
    · rcases l with l|⟨l,m⟩
      · refine ⟨_,first,Or.inl (h k),?_⟩
        rw [dm]
        rintro (n|⟨n,-⟩)
        · exact T.apart (T.equiv.refl _) (S.below_trans n l)
        · exact T.apart (T.equiv.symm n) l
      · refine ⟨.mid (k,t'),Or.inr ⟨T.equiv.refl _,m⟩,Or.inr ?_,?_⟩
        · exact Sum.Lex.inr (Sum.Lex.inl m)
        · rw [dm]
          rintro (n|⟨-,n⟩)
          · exact T.apart (T.equiv.symm l) n
          · exact lt_irrefl _ n
    · exact l.elim
  · rw [du] at l
    rcases y with y|⟨k,s⟩|y
    · exact ⟨.mid (K.mark 0,⊥),trivial,Or.inl (h _),by rw [dm]; exact id⟩
    · obtain ⟨n,q⟩ := T.bounded k
      obtain ⟨m,nm,e⟩ := dk n
      refine ⟨.mid (K.mark n,⊥),trivial,Or.inl (h _),?_⟩
      rw [dm]
      have q' : K.below k (d (K.mark n)) := by
        refine T.below_same (T.equiv.refl _) (T.equiv.symm e) ?_
        rcases nm.lt_or_eq with o|rfl
        · exact S.below_trans q ((T.mark_below _ _).mpr o)
        · exact q
      rintro (o|⟨o,-⟩)
      · exact T.apart (T.equiv.refl _) (S.below_trans q' o)
      · exact T.apart (T.equiv.symm o) q'
    · exact ⟨.high y,l,Or.inr (Sum.Lex.inr (Sum.Lex.inr l)),by rw [du]; exact lt_irrefl _⟩

/-- **The new laws are still weak**: any well-orders may stand below, above, and behind each name. If each name of K is
a mark, then even `Least` holds. -/
theorem any_blocks {K : Family.{u}} (T : Laws H K) : Frame H (brick B A U K) ∧ LeastR (brick B A U K) ∧
    ((∀ x, K.Marked x) → Least (brick B A U K)) := by
  have S := (laws_iff_frame K).mp T |>.1
  refine ⟨brick_frame S,fun f a => brick_least T (fun k => ?_) a,fun m f a => brick_least T (fun k => ?_) a⟩
  · obtain ⟨w,n,e⟩ := thick_reached (A := A) (T.reached k)
    have q : (brick B A U K).skips w (.mid (k,⊥)) = .mid ((thick K A).skips w (k,⊥)) := sand_skips _ _ w _
    exact ⟨w,n,by rw [q]; exact e⟩
  · obtain ⟨n,e⟩ := m k
    exact ⟨n,e,rfl⟩

end

end LogicUnity.CrossRepo.MainTrack
