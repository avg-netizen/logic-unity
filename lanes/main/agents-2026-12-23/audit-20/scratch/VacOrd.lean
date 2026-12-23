import LogicUnity.CrossRepo.RoadCrossRootMainTrackOrdTests

/-! audit-20: the two entries [hand] of track-a-2. `Rest` and `RestStill` are cut from the text of `OrdLaws`:
the first without `reached`, the second without `reuse`. -/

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
variable (H : Leveled)

/-- All laws but the last. -/
structure Rest (G : OrdFamily.{u}) : Prop where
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

variable {H} in
/-- With the last law these are the laws. -/
theorem rest_iff (G : OrdFamily.{u}) : OrdLaws H G ↔ Rest H G ∧
    ∀ {X : Type} [LinearOrder X] (x : G.Name X), ∃ (Y : Type) (_ : LinearOrder Y) (p : X ↪o Y)
      (q : ℕ ↪o Y) (n : ℕ), G.same (G.map p x) (G.map q (G.mark n)) :=
  ⟨fun T => ⟨⟨T.equiv,T.below_same,T.apart,T.linear,T.map_same,T.map_below,T.map_id,T.map_comp,T.supp_iff,
    T.fresh_iff,T.mark_below,T.mark_skip,T.mark_act,T.act_same,T.reuse⟩,T.reached⟩,
   fun ⟨T,r⟩ => ⟨T.equiv,T.below_same,T.apart,T.linear,T.map_same,T.map_below,T.map_id,T.map_comp,T.supp_iff,
    T.fresh_iff,T.mark_below,T.mark_skip,T.mark_act,T.act_same,T.reuse,r⟩⟩

/-- The critical names over X with a copy of X above them; words fix the new names. -/
noncomputable def top : OrdFamily.{0} where
  Name X _ := (ordCritical H).Name X ⊕ X
  same := Eq
  below x y := match x, y with
    | .inl a, .inl b => (ordCritical H).below a b
    | .inl _, .inr _ => True
    | .inr _, .inl _ => False
    | .inr a, .inr b => a < b
  map p := Sum.map ((ordCritical H).map p) p
  supp x := match x with
    | .inl a => (ordCritical H).supp a
    | .inr a => {a}
  fresh x y z := z = x ∧ (match x, y with
      | .inl a, .inl b => ¬ (ordCritical H).below b a
      | .inl _, .inr _ => True
      | .inr _, .inl _ => False
      | .inr a, .inr b => ¬ b < a) ∨ z = y ∧ (match x, y with
      | .inl a, .inl b => (ordCritical H).below b a
      | .inl _, .inr _ => False
      | .inr _, .inl _ => True
      | .inr a, .inr b => b < a)
  mark n := .inl ((ordCritical H).mark n)
  act c := Sum.map ((ordCritical H).act c) id

/-- All other laws hold. -/
theorem top_rest : Rest H (top H) := by
  have T := ordCritical_laws H
  refine ⟨fun _ _ => ⟨fun _ => rfl,Eq.symm,Eq.trans⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro X _ x y _ _ rfl rfl h; exact h
  · rintro X _ (a|a) _ rfl h
    · exact T.apart rfl h
    · exact lt_irrefl a h
  · rintro X _ (a|a) (b|b)
    · rcases T.linear a b with h|h|h
      · exact .inl h
      · exact .inr (.inl (congrArg Sum.inl h))
      · exact .inr (.inr h)
    · exact .inl trivial
    · exact .inr (.inr trivial)
    · rcases lt_trichotomy a b with h|h|h
      · exact .inl h
      · exact .inr (.inl (congrArg Sum.inr h))
      · exact .inr (.inr h)
  · rintro X Y _ _ p x _ rfl; rfl
  · rintro X Y _ _ p (a|a) (b|b)
    · exact T.map_below p a b
    · exact Iff.rfl
    · exact Iff.rfl
    · exact p.lt_iff_lt
  · rintro X _ (a|a)
    · exact congrArg Sum.inl (T.map_id a)
    · rfl
  · rintro X Y Z _ _ _ q p (a|a)
    · exact congrArg Sum.inl (T.map_comp q p a)
    · rfl
  · rintro X Y _ _ p q (a|a)
    · exact Iff.trans ⟨fun h => Sum.inl_injective h,fun h => congrArg Sum.inl h⟩ (T.supp_iff p q a)
    · change Sum.inr (p a) = Sum.inr (q a) ↔ ∀ b ∈ ({a} : Finset X), p b = q b
      simp
  · rintro X _ (a|a) (b|b) z
    · exact ⟨fun h => h.imp (fun h => ⟨h.2,h.1⟩) fun h => ⟨h.2,h.1⟩,fun h => h.imp (fun h => ⟨h.2,h.1⟩) fun h => ⟨h.2,h.1⟩⟩
    · exact ⟨fun h => h.elim (fun h => .inl ⟨id,h.1⟩) fun h => h.2.elim,fun h => h.elim (fun h => .inl ⟨h.2,trivial⟩) fun h => h.1.elim⟩
    · exact ⟨fun h => h.elim (fun h => h.2.elim) fun h => .inr ⟨trivial,h.1⟩,fun h => h.elim (fun h => (h.1 trivial).elim) fun h => .inr ⟨h.2,trivial⟩⟩
    · exact ⟨fun h => h.imp (fun h => ⟨h.2,h.1⟩) fun h => ⟨h.2,h.1⟩,fun h => h.imp (fun h => ⟨h.2,h.1⟩) fun h => ⟨h.2,h.1⟩⟩
  · exact T.mark_below
  · exact fun i n => congrArg Sum.inl (T.mark_skip i n)
  · exact fun c n => congrArg Sum.inl (T.mark_act c n)
  · rintro c x _ rfl; rfl
  · rintro i c (a|a)
    · exact congrArg Sum.inl (T.reuse i c a)
    · rfl

/-- It has even the support condition of a predilator. -/
theorem top_whole : (top H).Whole := by
  rintro X Y _ _ p (a|a) h
  · obtain ⟨x,e⟩ := ordCritical_whole H p a h
    exact ⟨.inl x,congrArg Sum.inl e⟩
  · obtain ⟨x,e⟩ := h a (Finset.mem_singleton_self a)
    exact ⟨.inr x,congrArg Sum.inr e⟩

/-- **No natural map leads from it into the critical names.** -/
theorem top_no_map : ¬ ∃ f, OrdMap (top H) (ordCritical H) f := by
  rintro ⟨f,m⟩
  have T := ordCritical_laws H
  -- the part below is embedded, hence by the identity
  have g : OrdMap (ordCritical H) (ordCritical H) fun X _ x => f X (.inl x) :=
    ⟨fun x y => (m.same _ _).trans ⟨fun h => Sum.inl_injective h,fun h => congrArg Sum.inl h⟩,fun x y => m.below _ _,
      fun p x => m.map p (.inl x),fun x => m.supp _,
      fun x y z => (m.fresh _ _ _).trans (((top_rest H).fresh_iff _ _ _).trans (Iff.trans
        (or_congr (and_congr Iff.rfl ⟨fun h => Sum.inl_injective h,fun h => congrArg Sum.inl h⟩)
          (and_congr Iff.rfl ⟨fun h => Sum.inl_injective h,fun h => congrArg Sum.inl h⟩)) (T.fresh_iff _ _ _).symm)),
      m.mark,fun c x => m.act c (.inl x)⟩
  have i : OrdMap (ordCritical H) (ordCritical H) fun _ _ x => x :=
    ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ _ => Iff.rfl,fun _ => rfl,fun _ _ => rfl⟩
  have e := (T.into_unique g).trans (T.into_unique i).symm
  have e (x : (ordCritical H).Name ℕ) : f ℕ (.inl x) = x := congrFun (congrFun (congrFun e ℕ) _) x
  have l : (ordCritical H).below (f ℕ (.inl (f ℕ (.inr 0)))) (f ℕ (.inr 0)) := (m.below _ _).mpr trivial
  rw [e] at l
  exact T.apart rfl l

/-! ### The other entry: the arrows changed -/

/-- All laws over all orders but reuse. -/
structure RestStill (G : OrdFamily.{u}) : Prop where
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
  reached : ∀ {X : Type} [LinearOrder X] (x : G.Name X), ∃ (Y : Type) (_ : LinearOrder Y) (p : X ↪o Y)
    (q : ℕ ↪o Y) (n : ℕ), G.same (G.map p x) (G.map q (G.mark n))

open Classical in
/-- The critical names over all orders; words act on marks as before and fix all other names. -/
noncomputable def ordStill : OrdFamily.{0} :=
  { ordCritical H with act := fun c x => if x ∈ Set.range (ordCritical H).mark then (ordCritical H).act c x else x }

theorem ordStill_laws : RestStill H (ordStill H) := by
  have T := ordCritical_laws H
  refine ⟨T.equiv,T.below_same,T.apart,T.linear,T.map_same,T.map_below,T.map_id,T.map_comp,T.supp_iff,
    T.fresh_iff,T.mark_below,T.mark_skip,fun c n => ?_,?_,T.reached⟩
  · exact (if_pos ⟨n,rfl⟩).trans (T.mark_act c n)
  · rintro c x _ rfl; rfl

/-- With reuse over ℕ it would follow that `Exact` holds; nothing is said here about `Exact`. -/
theorem ordStill_reuse (r : Reuse (ordStill H).atNat) : Limit.Exact (D := initial H) (root H) :=
  still_reuse (H := H) r

end LogicUnity.CrossRepo.MainTrack
#print axioms LogicUnity.CrossRepo.MainTrack.rest_iff
#print axioms LogicUnity.CrossRepo.MainTrack.top_rest
#print axioms LogicUnity.CrossRepo.MainTrack.top_whole
#print axioms LogicUnity.CrossRepo.MainTrack.top_no_map
#print axioms LogicUnity.CrossRepo.MainTrack.ordStill_laws
#print axioms LogicUnity.CrossRepo.MainTrack.ordStill_reuse
