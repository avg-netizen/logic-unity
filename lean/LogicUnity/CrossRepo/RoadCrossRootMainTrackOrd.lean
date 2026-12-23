import LogicUnity.CrossRepo.RoadCrossRootMainTrackStatement

/-!
# Track A over all linear orders: the laws, and the map into the critical names

`OrdFamily` is a family given over every linear order X, with a map for each order embedding in place of the
omissions. The words of the compiler act over ℕ only; that they cannot do more is a theorem of the module
`…OrdTests`. `OrdLaws` says what has to hold. The main theorem `ordLaws_iff` is the counterpart of `laws_iff`: a
family has the laws iff exactly one natural map leads from it into the names of the critical predilator.

Well-foundedness is not used in this module.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
open RnDilatorIteratedCollapse (Predilator idEmb compEmb)
open Limit (skipEmb)

universe u v w

/-! ### Two order embeddings can be joined over finitely many points -/

section
variable {X Y Y' W : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Y'] [LinearOrder W]

open Classical in
/-- Number the points of Y by the points of p(F) up to them; the points of p(F) come first in their cell. -/
noncomputable def cell (F : Finset X) (p : X ↪o Y) (j : Y ↪o W) (y : Y) : ℕ ×ₗ WithBot W :=
  toLex ((F.filter (fun a => p a ≤ y)).card,if ∃ a ∈ F, p a = y then ⊥ else ↑(j y))

theorem cell_mono (F : Finset X) (p : X ↪o Y) (j : Y ↪o W) : StrictMono (cell F p j) := by
  classical
  intro y y' l
  have s : F.filter (fun a => p a ≤ y) ⊆ F.filter (fun a => p a ≤ y') :=
    Finset.monotone_filter_right _ fun _ _ h => le_trans h l.le
  apply Prod.Lex.toLex_lt_toLex.mpr
  rcases (Finset.card_le_card s).lt_or_eq with h|h
  · exact Or.inl h
  refine Or.inr ⟨h,?_⟩
  have e := Finset.eq_of_subset_of_card_le s h.ge
  have n : ¬ ∃ a ∈ F, p a = y' := by
    rintro ⟨a,m,rfl⟩
    have t : a ∈ F.filter (fun b => p b ≤ y) := e ▸ Finset.mem_filter.mpr ⟨m,le_rfl⟩
    exact l.not_ge (Finset.mem_filter.mp t).2
  change (if ∃ a ∈ F, p a = y then (⊥ : WithBot W) else ↑(j y)) < if ∃ a ∈ F, p a = y' then ⊥ else ↑(j y')
  rw [if_neg n]
  split
  · exact WithBot.bot_lt_coe _
  · exact WithBot.coe_lt_coe.mpr (j.strictMono l)

theorem cell_at {F : Finset X} (p : X ↪o Y) (j : Y ↪o W) {a : X} (h : a ∈ F) :
    cell F p j (p a) = toLex ((F.filter (· ≤ a)).card,⊥) := by
  classical
  rw [cell,if_pos ⟨a,h,rfl⟩]
  simp only [p.le_iff_le]

def rightEmb (Y Y' : Type) [LinearOrder Y] [LinearOrder Y'] : Y' ↪o Y ⊕ₗ Y' :=
  OrderEmbedding.ofStrictMono (fun y => toLex (Sum.inr y)) fun _ _ l => Sum.Lex.inr_lt_inr_iff.mpr l

def leftIn (Y Y' : Type) [LinearOrder Y] [LinearOrder Y'] : Y ↪o Y ⊕ₗ Y' :=
  OrderEmbedding.ofStrictMono (fun y => toLex (Sum.inl y)) fun _ _ l => Sum.Lex.inl_lt_inl_iff.mpr l

/-- Two embeddings of X can be continued into one order so that they agree on a finite set. -/
theorem amalgam (F : Finset X) (p : X ↪o Y) (p' : X ↪o Y') :
    ∃ (Z : Type) (_ : LinearOrder Z) (r : Y ↪o Z) (r' : Y' ↪o Z), ∀ a ∈ F, r (p a) = r' (p' a) :=
  ⟨_,inferInstance,OrderEmbedding.ofStrictMono _ (cell_mono F p (leftIn Y Y')),
    OrderEmbedding.ofStrictMono _ (cell_mono F p' (rightEmb Y Y')),
    fun _ h => (cell_at p _ h).trans (cell_at p' _ h).symm⟩

open Classical in
/-- Move the single point e. -/
noncomputable def lift (e : Y) (y : Y) : Y ×ₗ Bool := toLex (y,decide (y = e))

theorem lift_mono (e : Y) : StrictMono (lift e) := fun _ _ l => Prod.Lex.toLex_lt_toLex.mpr (Or.inl l)

def flat (y : Y) : Y ×ₗ Bool := toLex (y,false)

theorem flat_mono : StrictMono (flat (Y := Y)) := fun _ _ l => Prod.Lex.toLex_lt_toLex.mpr (Or.inl l)

theorem flat_lift (e y : Y) : flat y = lift e y ↔ y ≠ e := by
  classical
  rw [flat,lift,toLex_inj,Prod.mk.injEq]
  simp

/-- A finite set is determined by the pairs of embeddings that agree on it. -/
theorem finset_of_agree {S S' : Finset Y}
    (h : ∀ (Z : Type) [LinearOrder Z] (q q' : Y ↪o Z), (∀ a ∈ S, q a = q' a) ↔ ∀ a ∈ S', q a = q' a) :
    S = S' := by
  have k (S : Finset Y) (e : Y) : (∀ a ∈ S, OrderEmbedding.ofStrictMono _ flat_mono a =
      OrderEmbedding.ofStrictMono _ (lift_mono e) a) ↔ e ∉ S := by
    change (∀ a ∈ S, flat a = lift e a) ↔ _
    simp only [flat_lift]
    exact ⟨fun h m => h e m rfl,fun h a m t => h (t ▸ m)⟩
  ext e
  exact not_iff_not.mp ((k S e).symm.trans ((h _ _ _).trans (k S' e)))

end

/-! ### The data and the laws -/

/-- What a family over all linear orders has to supply. -/
structure OrdFamily where
  /-- the names over X -/
  Name : (X : Type) → [LinearOrder X] → Type u
  same : {X : Type} → [LinearOrder X] → Name X → Name X → Prop
  below : {X : Type} → [LinearOrder X] → Name X → Name X → Prop
  /-- the relabelling along an order embedding -/
  map : {X Y : Type} → [LinearOrder X] → [LinearOrder Y] → (X ↪o Y) → Name X → Name Y
  /-- the finite support -/
  supp : {X : Type} → [LinearOrder X] → Name X → Finset X
  /-- z names the product of two independent copies, first x, then y -/
  fresh : {X : Type} → [LinearOrder X] → Name X → Name X → Name X → Prop
  /-- the name of the n-th critical point -/
  mark : ℕ → Name ℕ
  /-- the arrow of a word -/
  act : Code → Name ℕ → Name ℕ

variable (H : Leveled)

/-- The laws over all linear orders. -/
structure OrdLaws (G : OrdFamily.{u}) : Prop where
  equiv : ∀ (X : Type) [LinearOrder X], Equivalence (G.same (X := X))
  below_same : ∀ {X : Type} [LinearOrder X] {x y x' y' : G.Name X},
    G.same x x' → G.same y y' → G.below x y → G.below x' y'
  apart : ∀ {X : Type} [LinearOrder X] {x y : G.Name X}, G.same x y → ¬ G.below x y
  linear : ∀ {X : Type} [LinearOrder X] (x y : G.Name X), G.below x y ∨ G.same x y ∨ G.below y x
  map_same : ∀ {X Y : Type} [LinearOrder X] [LinearOrder Y] (p : X ↪o Y) {x y : G.Name X},
    G.same x y → G.same (G.map p x) (G.map p y)
  map_below : ∀ {X Y : Type} [LinearOrder X] [LinearOrder Y] (p : X ↪o Y) (x y : G.Name X),
    G.below (G.map p x) (G.map p y) ↔ G.below x y
  map_id : ∀ {X : Type} [LinearOrder X] (x : G.Name X), G.same (G.map (idEmb X) x) x
  map_comp : ∀ {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z] (q : Y ↪o Z) (p : X ↪o Y)
    (x : G.Name X), G.same (G.map (compEmb q p) x) (G.map q (G.map p x))
  /-- a name depends exactly on its support -/
  supp_iff : ∀ {X Y : Type} [LinearOrder X] [LinearOrder Y] (p q : X ↪o Y) (x : G.Name X),
    G.same (G.map p x) (G.map q x) ↔ ∀ a ∈ G.supp x, p a = q a
  fresh_iff : ∀ {X : Type} [LinearOrder X] (x y z : G.Name X),
    G.fresh x y z ↔ (¬ G.below y x ∧ G.same z x) ∨ (G.below y x ∧ G.same z y)
  mark_below : ∀ m n, G.below (G.mark m) (G.mark n) ↔ m < n
  mark_skip : ∀ i n, G.same (G.map (skipEmb i) (G.mark n)) (G.mark (slot H i n))
  mark_act : ∀ c n, G.same (G.act c (G.mark n)) (G.mark (point H c n))
  act_same : ∀ c {x y : G.Name ℕ}, G.same x y → G.same (G.act c x) (G.act c y)
  /-- the repeated witness: the omission of i is applied to the actor and to the name -/
  reuse : ∀ i c (x : G.Name ℕ),
    G.same (G.map (skipEmb i) (G.act c x)) (G.act (.app (orbitWord i) c) (G.map (skipEmb i) x))
  /-- over some larger order each name is a relabelled mark -/
  reached : ∀ {X : Type} [LinearOrder X] (x : G.Name X), ∃ (Y : Type) (_ : LinearOrder Y) (p : X ↪o Y)
    (q : ℕ ↪o Y) (n : ℕ), G.same (G.map p x) (G.map q (G.mark n))

/-- The support condition of a predilator: a name whose support lies in the range of p comes from there. -/
def OrdFamily.Whole (G : OrdFamily.{u}) : Prop :=
  ∀ {X Y : Type} [LinearOrder X] [LinearOrder Y] (p : X ↪o Y) (y : G.Name Y),
    (∀ a ∈ G.supp y, a ∈ Set.range p) → ∃ x, G.same (G.map p x) y

/-- A natural map between two families over all orders. -/
structure OrdMap (G : OrdFamily.{u}) (K : OrdFamily.{v})
    (f : ∀ (X : Type) [LinearOrder X], G.Name X → K.Name X) : Prop where
  same : ∀ {X : Type} [LinearOrder X] (x y : G.Name X), K.same (f X x) (f X y) ↔ G.same x y
  below : ∀ {X : Type} [LinearOrder X] (x y : G.Name X), K.below (f X x) (f X y) ↔ G.below x y
  /-- naturality in the order -/
  map : ∀ {X Y : Type} [LinearOrder X] [LinearOrder Y] (p : X ↪o Y) (x : G.Name X),
    K.same (f Y (G.map p x)) (K.map p (f X x))
  supp : ∀ {X : Type} [LinearOrder X] (x : G.Name X), K.supp (f X x) = G.supp x
  fresh : ∀ {X : Type} [LinearOrder X] (x y z : G.Name X),
    K.fresh (f X x) (f X y) (f X z) ↔ G.fresh x y z
  mark : ∀ n, K.same (f ℕ (G.mark n)) (K.mark n)
  act : ∀ c (x : G.Name ℕ), K.same (f ℕ (G.act c x)) (K.act c (f ℕ x))

/-- The part over ℕ, as a family in the sense of `Laws`: the omission of i is the relabelling that leaves
out i. -/
def OrdFamily.atNat (G : OrdFamily.{u}) : Family.{u} where
  Name := G.Name ℕ
  same := G.same
  below := G.below
  act := G.act
  skip i := G.map (skipEmb i)
  mark := G.mark
  supp x := ↑(G.supp x)
  fresh := G.fresh

/-- The names of the critical predilator of the initial model over all orders. -/
noncomputable def ordCritical : OrdFamily.{0} where
  Name X _ := Limit.Obj (D := initial H) (root H) X
  same := Eq
  below := (· < ·)
  map p := Limit.relabel (D := initial H) (root H) p
  supp := Limit.supp
  fresh x y z := z = min x y
  mark := Limit.anchor (D := initial H) (root H)
  act c := run H (build H c)

theorem ordCritical_atNat : (ordCritical H).atNat = critical H := rfl

/-! ### The critical names have the laws -/

theorem ordCritical_laws : OrdLaws H (ordCritical H) where
  equiv _ _ := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  below_same := by rintro _ _ _ _ _ _ rfl rfl h; exact h
  apart h l := (ne_of_lt l) h
  linear {X _} x y := lt_trichotomy (α := Limit.Obj (D := initial H) (root H) X) x y
  map_same _ _ _ h := congrArg _ h
  map_below p _ _ := (Limit.relabel (D := initial H) (root H) p).lt_iff_lt
  map_id x := Limit.relabel_id x
  map_comp q p x := Limit.relabel_comp q p x
  supp_iff p q x := Limit.map_essential (Limit.pred (D := initial H) (root H)) x p q
  fresh_iff {X _} x y z := by
    have h (x y z : Limit.Obj (D := initial H) (root H) X) :
        z = min x y ↔ (¬ y < x ∧ z = x) ∨ (y < x ∧ z = y) := by
      rcases lt_or_ge y x with l|l
      · simp [l,min_eq_right l.le]
      · simp [l.not_gt,min_eq_left l]
    exact h x y z
  mark_below := (critical_laws H).mark_below
  mark_skip := (critical_laws H).mark_skip
  mark_act := (critical_laws H).mark_act
  act_same := (critical_laws H).act_same
  reuse := (critical_laws H).reuse
  reached x := by
    obtain ⟨n,b,h⟩ := Limit.generated (D := initial H) (z := root H) x
    exact ⟨_,inferInstance,_,b,n,h⟩

theorem ordCritical_whole : (ordCritical H).Whole := fun p y h => Limit.supp_cond p y h

/-! ### The laws pass along natural maps -/

variable {H}

theorem ordLaws_of_map {G : OrdFamily.{u}} {K : OrdFamily.{v}}
    {f : ∀ (X : Type) [LinearOrder X], G.Name X → K.Name X} (T : OrdLaws H K) (m : OrdMap G K f) :
    OrdLaws H G where
  equiv X _ := ⟨fun x => (m.same x x).mp ((T.equiv X).refl _),
    fun {x y} h => (m.same y x).mp ((T.equiv X).symm ((m.same x y).mpr h)),
    fun {x y z} h k => (m.same x z).mp ((T.equiv X).trans ((m.same x y).mpr h) ((m.same y z).mpr k))⟩
  below_same h k l := (m.below _ _).mp
    (T.below_same ((m.same _ _).mpr h) ((m.same _ _).mpr k) ((m.below _ _).mpr l))
  apart h l := T.apart ((m.same _ _).mpr h) ((m.below _ _).mpr l)
  linear {X _} x y := by
    have h := T.linear (f X x) (f X y)
    rwa [m.below,m.same,m.below] at h
  map_same {X Y _ _} p x y h := (m.same _ _).mp ((T.equiv Y).trans (m.map p x) ((T.equiv Y).trans
    (T.map_same p ((m.same x y).mpr h)) ((T.equiv Y).symm (m.map p y))))
  map_below {X Y _ _} p x y := by
    rw [← m.below,← m.below]
    exact ⟨fun h => (T.map_below p _ _).mp (T.below_same (m.map p x) (m.map p y) h),
      fun h => T.below_same ((T.equiv Y).symm (m.map p x)) ((T.equiv Y).symm (m.map p y))
        ((T.map_below p _ _).mpr h)⟩
  map_id {X _} x := (m.same _ _).mp ((T.equiv X).trans (m.map _ x) (T.map_id _))
  map_comp {X Y Z _ _ _} q p x := (m.same _ _).mp ((T.equiv Z).trans (m.map _ x) ((T.equiv Z).trans
    (T.map_comp q p _) ((T.equiv Z).symm ((T.equiv Z).trans (m.map q _) (T.map_same q (m.map p x))))))
  supp_iff {X Y _ _} p q x := by
    rw [← m.supp,← T.supp_iff,← m.same]
    exact ⟨fun h => (T.equiv Y).trans ((T.equiv Y).symm (m.map p x)) ((T.equiv Y).trans h (m.map q x)),
      fun h => (T.equiv Y).trans (m.map p x) ((T.equiv Y).trans h ((T.equiv Y).symm (m.map q x)))⟩
  fresh_iff x y z := by rw [← m.fresh,T.fresh_iff,m.below,m.same,m.same]
  mark_below a b := by
    rw [← m.below]
    exact ⟨fun h => (T.mark_below a b).mp (T.below_same (m.mark a) (m.mark b) h),
      fun h => T.below_same ((T.equiv ℕ).symm (m.mark a)) ((T.equiv ℕ).symm (m.mark b))
        ((T.mark_below a b).mpr h)⟩
  mark_skip i n := (m.same _ _).mp ((T.equiv ℕ).trans (m.map _ _) ((T.equiv ℕ).trans
    (T.map_same _ (m.mark n)) ((T.equiv ℕ).trans (T.mark_skip i n) ((T.equiv ℕ).symm (m.mark _)))))
  mark_act c n := (m.same _ _).mp ((T.equiv ℕ).trans (m.act c _) ((T.equiv ℕ).trans
    (T.act_same c (m.mark n)) ((T.equiv ℕ).trans (T.mark_act c n) ((T.equiv ℕ).symm (m.mark _)))))
  act_same c x y h := (m.same _ _).mp ((T.equiv ℕ).trans (m.act c x) ((T.equiv ℕ).trans
    (T.act_same c ((m.same x y).mpr h)) ((T.equiv ℕ).symm (m.act c y))))
  reuse i c x := (m.same _ _).mp ((T.equiv ℕ).trans ((T.equiv ℕ).trans (m.map _ _)
    (T.map_same _ (m.act c x))) ((T.equiv ℕ).trans (T.reuse i c (f ℕ x)) ((T.equiv ℕ).symm
      ((T.equiv ℕ).trans (m.act _ _) (T.act_same _ (m.map _ x))))))
  reached {X _} x := by
    obtain ⟨Y,_,p,q,n,h⟩ := T.reached (f X x)
    refine ⟨Y,_,p,q,n,(m.same _ _).mp ?_⟩
    exact (T.equiv Y).trans (m.map p x) ((T.equiv Y).trans h ((T.equiv Y).symm
      ((T.equiv Y).trans (m.map q _) (T.map_same q (m.mark n)))))

/-! ### Supports are natural, by the laws -/

namespace OrdLaws
variable {G : OrdFamily.{u}} (T : OrdLaws H G)
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]
include T

theorem map_iff (p : X ↪o Y) (x y : G.Name X) : G.same (G.map p x) (G.map p y) ↔ G.same x y := by
  refine ⟨fun h => ?_,T.map_same p⟩
  rcases T.linear x y with l|l|l
  · exact (T.apart h ((T.map_below p x y).mpr l)).elim
  · exact l
  · exact (T.apart ((T.equiv Y).symm h) ((T.map_below p y x).mpr l)).elim

theorem supp_same {x y : G.Name X} (h : G.same x y) : G.supp x = G.supp y := by
  apply finset_of_agree
  intro Z _ q q'
  rw [← T.supp_iff,← T.supp_iff]
  have E := T.equiv Z
  exact ⟨fun k => E.trans (E.symm (T.map_same q h)) (E.trans k (T.map_same q' h)),
    fun k => E.trans (T.map_same q h) (E.trans k (E.symm (T.map_same q' h)))⟩

/-- **Supports are natural.** -/
theorem supp_map (p : X ↪o Y) (x : G.Name X) : G.supp (G.map p x) = (G.supp x).image p := by
  apply finset_of_agree
  intro Z _ q q'
  rw [← T.supp_iff,Finset.forall_mem_image]
  refine Iff.trans ?_ (T.supp_iff (compEmb q p) (compEmb q' p) x)
  have E := T.equiv Z
  exact ⟨fun k => E.trans (T.map_comp q p x) (E.trans k (E.symm (T.map_comp q' p x))),
    fun k => E.trans (E.symm (T.map_comp q p x)) (E.trans k (T.map_comp q' p x))⟩

theorem mark_iff (m n : ℕ) : G.same (G.mark m) (G.mark n) ↔ m = n := by
  refine ⟨fun h => ?_,fun h => h ▸ (T.equiv ℕ).refl _⟩
  rcases lt_trichotomy m n with l|l|l
  · exact (T.apart h ((T.mark_below m n).mpr l)).elim
  · exact l
  · exact (T.apart ((T.equiv ℕ).symm h) ((T.mark_below n m).mpr l)).elim

/-- The support of a mark is the same in all families. -/
theorem supp_mark (n i : ℕ) : i ∈ G.supp (G.mark n) ↔ slot H i n ≠ slot H (i+1) n := by
  have h := T.supp_iff (skipEmb i) (skipEmb (i+1)) (G.mark n)
  have E := T.equiv ℕ
  have k : G.same (G.map (skipEmb i) (G.mark n)) (G.map (skipEmb (i+1)) (G.mark n)) ↔
      slot H i n = slot H (i+1) n := by
    rw [← T.mark_iff]
    exact ⟨fun e => E.trans (E.symm (T.mark_skip i n)) (E.trans e (T.mark_skip _ n)),
      fun e => E.trans (T.mark_skip i n) (E.trans e (E.symm (T.mark_skip _ n)))⟩
  rw [ne_eq,← k,h]
  constructor
  · exact fun m v => (JointPinsRoom.skipAt_test i i).mp (v i m) rfl
  · intro v
    by_contra m
    exact v fun a l => (JointPinsRoom.skipAt_test i a).mpr fun t => m (t ▸ l)

theorem supp_mark_eq (n : ℕ) :
    G.supp (G.mark n) = Limit.supp (Limit.anchor (D := initial H) (root H) n) := by
  ext i
  rw [T.supp_mark,Limit.anchor_support]
  rfl

theorem supp_mark_lt {n i : ℕ} (h : i ∈ G.supp (G.mark n)) : i < n+1 := by
  rw [T.supp_mark_eq] at h
  exact (Limit.own (D := initial H) (root H)).bound (Limit.enough _ n) i h

/-! ### Relabelled marks are compared in the same way in all families -/

theorem map_word (w : List ℕ) (x : G.Name ℕ) : G.same (G.map (routing w) x) (G.atNat.skips w x) := by
  have E := T.equiv ℕ
  induction w with
  | nil => exact T.map_id x
  | cons i w ih => exact E.trans (T.map_comp (skipEmb i) (routing w) x) (T.map_same _ ih)

theorem word_mark (w : List ℕ) (n : ℕ) : G.same (G.atNat.skips w (G.mark n)) (G.mark (slots H w n)) := by
  have E := T.equiv ℕ
  induction w with
  | nil => exact E.refl _
  | cons i w ih => exact E.trans (T.map_same (skipEmb i) ih) (T.mark_skip i _)

end OrdLaws

/-- The position in F of the i-th value of q, for i ≤ n; after n it goes on in steps of one. -/
noncomputable def follow {Z : Type} [LinearOrder Z] (F : Finset Z) (q : ℕ ↪o Z) (n i : ℕ) : ℕ :=
  if i ≤ n then Limit.pos F (q i) else Limit.pos F (q n) + (i-n)

theorem follow_mono {Z : Type} [LinearOrder Z] {F : Finset Z} {q : ℕ ↪o Z} {n : ℕ}
    (h : ∀ i ≤ n, q i ∈ F) : StrictMono (follow F q n) := by
  intro i j l
  unfold follow
  split_ifs with a b b
  · exact Limit.pos_less (h i a) (q.strictMono l)
  · exact (Limit.pos_mono F (q.monotone a)).trans_lt (by omega)
  · omega
  · omega

/-- A word that moves the first positions as q does, read in the finite set F. It does not depend on a family. -/
theorem follow_word {Z : Type} [LinearOrder Z] (F : Finset Z) (q : ℕ ↪o Z) (n : ℕ)
    (h : ∀ i ≤ n, q i ∈ F) : ∃ w, ∀ i ≤ n, Limit.embed F (routing w i) = Limit.leftEmb Z (q i) := by
  refine ⟨Limit.Stages.Hierarchy.Reindex.word (follow_mono h) n,fun i l => ?_⟩
  change Limit.pad F (Limit.Stages.Hierarchy.Reindex.route _ i) = toLex (Sum.inl (q i))
  rw [Limit.Stages.Hierarchy.Reindex.match_word (follow_mono h) l,follow,if_pos l,Limit.pad_at (h i l)]

theorem OrdLaws.normal {G : OrdFamily.{u}} (T : OrdLaws H G) {Z : Type} [LinearOrder Z] {F : Finset Z}
    {q : ℕ ↪o Z} {n : ℕ} {w : List ℕ}
    (h : ∀ i ≤ n, Limit.embed F (routing w i) = Limit.leftEmb Z (q i)) :
    G.same (G.map (Limit.leftEmb Z) (G.map q (G.mark n))) (G.map (Limit.embed F) (G.mark (slots H w n))) := by
  have E := T.equiv (Z ⊕ₗ ℕ)
  refine E.trans (E.symm (T.map_comp _ q _)) (E.trans ?_ (T.map_same _
    ((T.equiv ℕ).trans (T.map_word w _) (T.word_mark w n))))
  refine E.trans ?_ (T.map_comp _ (routing w) _)
  exact (T.supp_iff _ _ _).mpr fun i m => (h i (Nat.le_of_lt_succ (T.supp_mark_lt m))).symm

theorem OrdLaws.marks_at {G : OrdFamily.{u}} (T : OrdLaws H G) {Z : Type} [LinearOrder Z] {F : Finset Z}
    {q q' : ℕ ↪o Z} {n n' : ℕ} {w w' : List ℕ}
    (h : ∀ i ≤ n, Limit.embed F (routing w i) = Limit.leftEmb Z (q i))
    (h' : ∀ i ≤ n', Limit.embed F (routing w' i) = Limit.leftEmb Z (q' i)) :
    (G.same (G.map q (G.mark n)) (G.map q' (G.mark n')) ↔ slots H w n = slots H w' n') ∧
      (G.below (G.map q (G.mark n)) (G.map q' (G.mark n')) ↔ slots H w n < slots H w' n') := by
  have E := T.equiv (Z ⊕ₗ ℕ)
  have a := T.normal h
  have b := T.normal h'
  constructor
  · rw [← T.map_iff (Limit.leftEmb Z),← T.mark_iff,← T.map_iff (Limit.embed F)]
    exact ⟨fun k => E.trans (E.symm a) (E.trans k b),fun k => E.trans a (E.trans k (E.symm b))⟩
  · rw [← T.map_below (Limit.leftEmb Z),← T.mark_below,← T.map_below (Limit.embed F)]
    exact ⟨T.below_same a b,T.below_same (E.symm a) (E.symm b)⟩

/-- Relabelled marks over one order are compared in the same way in any two families with the laws. -/
theorem marks_agree {G : OrdFamily.{u}} {K : OrdFamily.{v}} (T : OrdLaws H G) (S : OrdLaws H K)
    {Z : Type} [LinearOrder Z] (q q' : ℕ ↪o Z) (n n' : ℕ) :
    (G.same (G.map q (G.mark n)) (G.map q' (G.mark n')) ↔
        K.same (K.map q (K.mark n)) (K.map q' (K.mark n'))) ∧
      (G.below (G.map q (G.mark n)) (G.map q' (G.mark n')) ↔
        K.below (K.map q (K.mark n)) (K.map q' (K.mark n'))) := by
  classical
  let F := (Finset.range (n+1)).image q ∪ (Finset.range (n'+1)).image q'
  obtain ⟨w,h⟩ := follow_word F q n fun i l => Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le l)))
  obtain ⟨w',h'⟩ := follow_word F q' n' fun i l => Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le l)))
  exact ⟨(T.marks_at h h').1.trans (S.marks_at h h').1.symm,(T.marks_at h h').2.trans (S.marks_at h h').2.symm⟩

/-! ### The same name in two families -/

/-- x and y become the same relabelled mark along the same maps. -/
def Match (G : OrdFamily.{u}) (K : OrdFamily.{v}) {X : Type} [LinearOrder X] (x : G.Name X)
    (y : K.Name X) : Prop :=
  ∃ (Y : Type) (_ : LinearOrder Y) (p : X ↪o Y) (q : ℕ ↪o Y) (n : ℕ),
    G.same (G.map p x) (G.map q (G.mark n)) ∧ K.same (K.map p y) (K.map q (K.mark n))

section
variable {G : OrdFamily.{u}} {K : OrdFamily.{v}} (T : OrdLaws H G) (S : OrdLaws H K)
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]

/-- Push an equation with a mark to a larger order, and change the map outside the support. -/
theorem OrdLaws.push (T : OrdLaws H G) {x : G.Name X} {p : X ↪o Y} {q : ℕ ↪o Y} {n : ℕ}
    (h : G.same (G.map p x) (G.map q (G.mark n))) (r : Y ↪o Z) (p' : X ↪o Z)
    (e : ∀ a ∈ G.supp x, r (p a) = p' a) :
    G.same (G.map p' x) (G.map (compEmb r q) (G.mark n)) := by
  have E := T.equiv Z
  have a : G.same (G.map (compEmb r p) x) (G.map p' x) := (T.supp_iff _ _ _).mpr e
  exact E.trans (E.symm a) (E.trans (T.map_comp r p x) (E.trans (T.map_same r h)
    (E.symm (T.map_comp r q _))))

include T S

theorem marks_supp (n : ℕ) : G.supp (G.mark n) = K.supp (K.mark n) :=
  (T.supp_mark_eq n).trans (S.supp_mark_eq n).symm

theorem Match.supp {x : G.Name X} {y : K.Name X} (h : Match G K x y) : K.supp y = G.supp x := by
  obtain ⟨Y,_,p,q,n,a,b⟩ := h
  have u := T.supp_same a
  have v := S.supp_same b
  rw [T.supp_map,T.supp_map] at u
  rw [S.supp_map,S.supp_map] at v
  apply Finset.image_injective p.injective
  rw [u,v,marks_supp T S]

theorem Match.compare {x x' : G.Name X} {y y' : K.Name X} (h : Match G K x y) (h' : Match G K x' y') :
    (G.same x x' ↔ K.same y y') ∧ (G.below x x' ↔ K.below y y') := by
  have s := h.supp T S
  have s' := h'.supp T S
  obtain ⟨Y,_,p,q,n,a,b⟩ := h
  obtain ⟨Y',_,p',q',n',a',b'⟩ := h'
  obtain ⟨Z,_,r,r',e⟩ := amalgam (G.supp x') p p'
  have a := T.push a r (compEmb r p) fun _ _ => rfl
  have b := S.push b r (compEmb r p) fun _ _ => rfl
  have a' := T.push a' r' (compEmb r p) fun i m => (e i m).symm
  have b' := S.push b' r' (compEmb r p) fun i m => (e i (s' ▸ m)).symm
  have E := T.equiv Z
  have L := S.equiv Z
  obtain ⟨u,v⟩ := marks_agree T S (compEmb r q) (compEmb r' q') n n'
  constructor
  · rw [← T.map_iff (compEmb r p),← S.map_iff (compEmb r p)]
    refine Iff.trans ⟨fun k => E.trans (E.symm a) (E.trans k a'),fun k => E.trans a (E.trans k (E.symm a'))⟩
      (u.trans ⟨fun k => L.trans b (L.trans k (L.symm b')),fun k => L.trans (L.symm b) (L.trans k b')⟩)
  · rw [← T.map_below (compEmb r p),← S.map_below (compEmb r p)]
    exact Iff.trans ⟨T.below_same a a',T.below_same (E.symm a) (E.symm a')⟩
      (v.trans ⟨S.below_same (L.symm b) (L.symm b'),S.below_same b b'⟩)

theorem Match.map {x : G.Name X} {y : K.Name X} (h : Match G K x y) (p' : X ↪o Z) :
    Match G K (G.map p' x) (K.map p' y) := by
  have s := h.supp T S
  obtain ⟨Y,_,p,q,n,a,b⟩ := h
  obtain ⟨W,_,r,r',e⟩ := amalgam (G.supp x) p p'
  have E := T.equiv W
  have L := S.equiv W
  exact ⟨W,_,r',compEmb r q,n,
    E.trans (E.symm (T.map_comp r' p' x)) (T.push a r (compEmb r' p') e),
    L.trans (L.symm (S.map_comp r' p' y)) (S.push b r (compEmb r' p') fun i m => e i (s ▸ m))⟩

theorem match_mark (n : ℕ) : Match G K (G.mark n) (K.mark n) :=
  ⟨ℕ,_,idEmb ℕ,idEmb ℕ,n,(T.equiv ℕ).refl _,(S.equiv ℕ).refl _⟩

theorem Match.skips {x : G.Name ℕ} {y : K.Name ℕ} (h : Match G K x y) (w : List ℕ) :
    Match G K (G.atNat.skips w x) (K.atNat.skips w y) := by
  induction w with
  | nil => exact h
  | cons i w ih => exact ih.map T S (skipEmb i)

end

theorem OrdLaws.skips_act {G : OrdFamily.{u}} (T : OrdLaws H G) (w : List ℕ) (c : Code) (x : G.Name ℕ) :
    G.same (G.atNat.skips w (G.act c x)) (G.act (carry w c) (G.atNat.skips w x)) := by
  induction w with
  | nil => exact (T.equiv ℕ).refl _
  | cons i w ih => exact (T.equiv ℕ).trans (T.map_same (skipEmb i) ih) (T.reuse i _ _)

theorem OrdLaws.act_at {G : OrdFamily.{u}} (T : OrdLaws H G) (c : Code) {x : G.Name ℕ} {w : List ℕ} {n : ℕ}
    (k : G.same (G.atNat.skips w x) (G.mark n)) :
    G.same (G.map (routing w) (G.act c x)) (G.map (idEmb ℕ) (G.mark (point H (carry w c) n))) := by
  have E := T.equiv ℕ
  exact E.trans (T.map_word w _) (E.trans (T.skips_act w c x) (E.trans (T.act_same _ k)
    (E.trans (T.mark_act _ _) (E.symm (T.map_id _)))))

/-! ### The map into the critical names -/

section
variable {G : OrdFamily.{u}} (T : OrdLaws H G) {X : Type} [LinearOrder X]
include T

theorem OrdLaws.assigned (x : G.Name X) : ∃ y, Match G (ordCritical H) x y := by
  obtain ⟨Y,_,p,q,n,h⟩ := T.reached x
  have S := ordCritical_laws H
  obtain ⟨y,e⟩ := ordCritical_whole H p ((ordCritical H).map q ((ordCritical H).mark n)) (by
    intro a m
    rw [S.supp_map,← marks_supp T S,← T.supp_map,← T.supp_same h,T.supp_map] at m
    obtain ⟨b,-,rfl⟩ := Finset.mem_image.mp m
    exact ⟨b,rfl⟩)
  exact ⟨y,Y,_,p,q,n,h,e⟩

/-- The critical name of a name. -/
noncomputable def OrdLaws.into (X : Type) [LinearOrder X] (x : G.Name X) : (ordCritical H).Name X :=
  (T.assigned x).choose

theorem OrdLaws.into_match (x : G.Name X) : Match G (ordCritical H) x (T.into X x) :=
  (T.assigned x).choose_spec

theorem OrdLaws.eq_into {x : G.Name X} {y : (ordCritical H).Name X} (h : Match G (ordCritical H) x y) :
    y = T.into X x :=
  (h.compare T (ordCritical_laws H) (T.into_match x)).1.mp ((T.equiv X).refl x)

theorem OrdLaws.match_act {x : G.Name ℕ} {y : (ordCritical H).Name ℕ} (h : Match G (ordCritical H) x y)
    (c : Code) : Match G (ordCritical H) (G.act c x) ((ordCritical H).act c y) := by
  have S := ordCritical_laws H
  obtain ⟨w,n,e⟩ := (critical_laws H).reached y
  have k : G.same (G.atNat.skips w x) (G.mark n) :=
    ((h.skips T S w).compare T S (match_mark T S n)).1.mpr e
  exact ⟨ℕ,_,routing w,idEmb ℕ,_,T.act_at c k,S.act_at c e⟩

theorem OrdLaws.into_map : OrdMap G (ordCritical H) T.into := by
  have S := ordCritical_laws H
  have same {X : Type} [LinearOrder X] (x y : G.Name X) :=
    ((T.into_match x).compare T S (T.into_match y)).1.symm
  have below {X : Type} [LinearOrder X] (x y : G.Name X) :=
    ((T.into_match x).compare T S (T.into_match y)).2.symm
  refine ⟨same,below,?_,?_,?_,?_,?_⟩
  · intro X Y _ _ p x
    exact (T.eq_into ((T.into_match x).map T S p)).symm
  · intro X _ x
    exact (T.into_match x).supp T S
  · intro X _ x y z
    rw [S.fresh_iff,T.fresh_iff,same,same,below]
  · intro n
    exact (T.eq_into (match_mark T S n)).symm
  · intro c x
    exact (T.eq_into (T.match_act (T.into_match x) c)).symm

theorem OrdLaws.into_unique {f : ∀ (X : Type) [LinearOrder X], G.Name X → (ordCritical H).Name X}
    (m : OrdMap G (ordCritical H) f) : f = T.into := by
  have S := ordCritical_laws H
  funext X _ x
  apply T.eq_into
  obtain ⟨Y,_,p,q,n,h⟩ := T.reached x
  refine ⟨Y,_,p,q,n,h,?_⟩
  exact (m.map p x).symm.trans (((m.same _ _).mpr h).trans ((m.map q _).trans (S.map_same q (m.mark n))))

end

variable (H)

/-- **A family over all linear orders has the laws iff exactly one natural map leads from it into the
critical names.** -/
theorem ordLaws_iff (G : OrdFamily.{u}) : OrdLaws H G ↔
    ∃! f : ∀ (X : Type) [LinearOrder X], G.Name X → (ordCritical H).Name X, OrdMap G (ordCritical H) f :=
  ⟨fun T => ⟨T.into,T.into_map,fun _ m => T.into_unique m⟩,
    fun ⟨_,m,_⟩ => ordLaws_of_map (ordCritical_laws H) m⟩

variable {H}

theorem OrdMap.atNat {G : OrdFamily.{u}} {K : OrdFamily.{v}}
    {f : ∀ (X : Type) [LinearOrder X], G.Name X → K.Name X} (m : OrdMap G K f) :
    IsMap G.atNat K.atNat (f ℕ) where
  same := m.same
  below := m.below
  act := m.act
  skip i x := m.map (skipEmb i) x
  mark := m.mark
  supp x := congrArg (fun s : Finset ℕ => (↑s : Set ℕ)) (m.supp x)
  fresh := m.fresh

/-- **Over ℕ the laws give back `Laws`.** -/
theorem OrdLaws.atNat {G : OrdFamily.{u}} (T : OrdLaws H G) : Laws H G.atNat :=
  laws_of_map (critical_laws H) T.into_map.atNat

/-- With the support condition of a predilator the map is onto, over every order: there is only one such
family with the laws, up to natural isomorphism. -/
theorem OrdLaws.whole_iff {G : OrdFamily.{u}} (T : OrdLaws H G) :
    G.Whole ↔ ∀ (X : Type) [LinearOrder X] (y : (ordCritical H).Name X), ∃ x, T.into X x = y := by
  have S := ordCritical_laws H
  constructor
  · intro h X _ y
    obtain ⟨Y,_,p,q,n,e⟩ := S.reached y
    obtain ⟨x,d⟩ := h p (G.map q (G.mark n)) (by
      intro a m
      rw [T.supp_map,marks_supp T S,← S.supp_map,← S.supp_same e,S.supp_map] at m
      obtain ⟨b,-,rfl⟩ := Finset.mem_image.mp m
      exact ⟨b,rfl⟩)
    exact ⟨x,(T.eq_into ⟨Y,_,p,q,n,d,e⟩).symm⟩
  · intro h X Y _ _ p y v
    obtain ⟨z,e⟩ := ordCritical_whole H p (T.into Y y) (by rw [T.into_map.supp]; exact v)
    obtain ⟨x,rfl⟩ := h X z
    exact ⟨x,(T.into_map.same _ _).mp ((T.into_map.map p x).trans e)⟩

/-! ### The common construction -/

variable (H) in
/-- **The statement over all orders.** One object with the laws and a natural map of each family into it. -/
def OrdCommon {ι : Type v} (G : ι → OrdFamily.{u}) : Prop :=
  ∃ K : OrdFamily.{0}, OrdLaws H K ∧ ∀ i, ∃ f, OrdMap (G i) K f

theorem ordCommon_iff {ι : Type v} (G : ι → OrdFamily.{u}) : OrdCommon H G ↔ ∀ i, OrdLaws H (G i) :=
  ⟨fun ⟨_,T,h⟩ i => ordLaws_of_map T (h i).choose_spec,
    fun h => ⟨_,ordCritical_laws H,fun i => ⟨_,(h i).into_map⟩⟩⟩

end LogicUnity.CrossRepo.MainTrack

#print axioms LogicUnity.CrossRepo.MainTrack.ordLaws_iff
#print axioms LogicUnity.CrossRepo.MainTrack.OrdLaws.atNat
#print axioms LogicUnity.CrossRepo.MainTrack.OrdLaws.whole_iff
#print axioms LogicUnity.CrossRepo.MainTrack.ordCommon_iff
