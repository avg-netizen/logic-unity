import LogicUnity.CrossRepo.RoadCrossRootMainTrack
import LogicUnity.CrossRepo.RealizeObserverRaw
import LogicUnity.CrossRepo.RealizeObserverTransport
import LogicUnity.CrossRepo.RealizeObserverNames

/-!
# Track A: the four families, and two more, satisfy the laws

* `pins`: the names of positions in the decks of the pattern calculus (A-R1627, 1629), read in any pointed
  algebra on a well-order. A name is a word; its value is the critical point of the word.
* `tables`: the idempotents `edge n` of the inverse limit of the Laver tables.
* `idempotents`: the free idempotent ultrafilters on ordered lists with a profile other than the identity
  (A-R1671, 1672).
* `critical` (module `MainTrack`): the names of the critical predilator over ℕ (A-R1745 to 1750).
* `ordinals`: the critical points themselves, in any pointed algebra on a well-order.
* `seeds`: the marks in a represented model over one normal measure.

Only total F (`H : Leveled`) is assumed for the first four.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy AppDyadicCritical
open RealizeQiSource RealizeQiUniversality RealizeQiComparison RealizeLaverLists
open JointPinsRoom.Full

universe u v w

variable (H : Leveled)

theorem crit_build (c : Code) : (initial H).crit (build H c) = index H c := computes_initial H c

/-- The action on marks, computed from the words. -/
theorem point_eq (c : Code) (n : ℕ) : point H c n = index H (.app c (numeral n)) := by
  have h : n = (initial H).crit (build H (numeral n)) := by rw [crit_build,index_numeral]
  rw [← crit_build,point]
  conv_lhs => rw [h]
  exact ((initial H).crit_app _ _).symm

theorem slot_eq_point (i n : ℕ) : slot H i n = point H (orbitWord i) n := by
  rw [slot,Limit.step,point,build,eval_orbit]

/-- On words: the index of c applied to w depends on the index of w only. -/
theorem index_app (c w : Code) : index H (.app c w) = point H c (index H w) := by
  rw [← crit_build,← crit_build,point]
  exact (initial H).crit_app _ _

theorem index_comp (a b : Code) : index H (.comp a b) = min (index H a) (index H b) := by
  rw [← crit_build,← crit_build,← crit_build]
  exact (ops H).crit_comp _ _

/-- The initial model satisfies Laver's laws. -/
theorem envelope_laws : Laver (initial H) (ops H) := RealizeLaverLists.laver _

/-! ### The marks alone -/

/-- The critical points of the initial model: the smallest family. -/
noncomputable def points : Family.{0} where
  Name := ℕ
  same := Eq
  below := (· < ·)
  act := point H
  skip := slot H
  mark := id
  supp n := {i | slot H i n ≠ slot H (i+1) n}
  fresh x y z := z = min x y

/-- The marks as critical names. -/
theorem points_map : IsMap (points H) (critical H) (critical H).mark where
  same _ _ := (critical_laws H).mark_same _ _
  below _ _ := (critical_laws H).mark_below _ _
  act c n := ((critical_laws H).mark_act c n).symm
  skip i n := ((critical_laws H).mark_skip i n).symm
  mark _ := rfl
  supp n := by
    ext i
    exact Limit.anchor_support (D := initial H) (root H) n i
  fresh := by
    intro (x : ℕ) (y : ℕ) (z : ℕ)
    have m := Limit.anchor_mono (D := initial H) (root H)
    change Limit.anchor _ z = min (Limit.anchor _ x) (Limit.anchor _ y) ↔ z = min x y
    rw [← m.monotone.map_min,m.injective.eq_iff]

theorem points_laws : Laws H (points H) := laws_of_map (critical_laws H) (points_map H)

variable {H} in
/-- A family whose names are all marks: it is enough to give the number of each name. -/
theorem laws_of_level {F : Family.{u}} {l : F.Name → ℕ} (m : IsMap F (points H) l) : Laws H F :=
  laws_of_map (points_laws H) m

variable {H} in
/-- A family with an onto map from a lawful family satisfies the laws. -/
theorem laws_of_onto {F : Family.{u}} {G : Family.{v}} {f : F.Name → G.Name}
    (T : Laws H F) (e : Equivalence G.same) (m : IsMap F G f)
    (as : ∀ c {x y}, G.same x y → G.same (G.act c x) (G.act c y))
    (os : ∀ i {x y}, G.same x y → G.same (G.skip i x) (G.skip i y))
    (bs : ∀ {x y x' y'}, G.same x x' → G.same y y' → G.below x y → G.below x' y')
    (ss : ∀ {x y}, G.same x y → G.supp x = G.supp y)
    (fs : ∀ {x y z x' y' z'}, G.same x x' → G.same y y' → G.same z z' → G.fresh x y z → G.fresh x' y' z')
    (on : ∀ y, ∃ x, G.same (f x) y) : Laws H G := by
  choose g hg using on
  have fg (x : F.Name) : F.same (g (f x)) x := (m.same _ _).mp (hg (f x))
  refine laws_of_map (f := g) T ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y
    rw [← m.same]
    exact ⟨fun h => e.trans (e.symm (hg x)) (e.trans h (hg y)),
      fun h => e.trans (hg x) (e.trans h (e.symm (hg y)))⟩
  · intro x y
    rw [← m.below]
    exact ⟨bs (hg x) (hg y),bs (e.symm (hg x)) (e.symm (hg y))⟩
  · intro c x
    rw [← m.same]
    exact e.trans (hg _) (e.symm (e.trans (m.act c _) (as c (hg x))))
  · intro i x
    rw [← m.same]
    exact e.trans (hg _) (e.symm (e.trans (m.skip i _) (os i (hg x))))
  · intro n
    rw [← m.same]
    exact e.trans (hg _) (e.symm (m.mark n))
  · intro x
    rw [← m.supp,ss (hg x)]
  · intro x y z
    rw [← m.fresh]
    exact ⟨fs (hg x) (hg y) (hg z),fs (e.symm (hg x)) (e.symm (hg y)) (e.symm (hg z))⟩

/-! ### Patterns: the names of positions in a deck -/

section
variable {α : Type v} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra.{v,w} α} (C : ComposeLaws E)
  (j : E.A)

/-- Names of positions as the pattern calculus writes them. An arrow is written in front of the name; the
product of two names is their composition. -/
noncomputable def pins : Family.{0} where
  Name := Code
  same a b := RealizeQiTrace.pin C j a = RealizeQiTrace.pin C j b
  below a b := RealizeQiTrace.pin C j a < RealizeQiTrace.pin C j b
  act := Code.app
  skip i := Code.app (orbitWord i)
  mark := numeral
  supp a := {i | RealizeQiTrace.pin C j (.app (orbitWord i) a) ≠
    RealizeQiTrace.pin C j (.app (orbitWord (i+1)) a)}
  fresh a b c := RealizeQiTrace.pin C j c = RealizeQiTrace.pin C j (.comp a b)

variable {C j}

theorem pins_map (L : Laver E C) : IsMap (pins C j) (points H) (index H) where
  same a b := (pin_equal H j L a b).symm
  below a b := (pin_order H j L a b).symm
  act c a := index_app H c a
  skip i a := (index_app H _ a).trans (slot_eq_point H i _).symm
  mark := index_numeral H
  supp a := by
    ext i
    change slot H i _ ≠ slot H (i+1) _ ↔ RealizeQiTrace.pin C j _ ≠ RealizeQiTrace.pin C j _
    rw [ne_eq,ne_eq,pin_equal H j L,index_app,index_app,slot_eq_point,slot_eq_point]
  fresh a b c := by
    change index H c = min _ _ ↔ RealizeQiTrace.pin C j c = RealizeQiTrace.pin C j _
    rw [pin_equal H j L,index_comp]

theorem pins_laws (L : Laver E C) : Laws H (pins C j) := laws_of_level (pins_map H L)

theorem act_gamma (L : Laver E C) (c : Code) (n : ℕ) : E.act (eval C j c) (RealizeAbstractTables.gamma E j n) =
    RealizeAbstractTables.gamma E j (point H c n) := by
  rw [RealizeQiUniversality.action H j L,point_eq]

theorem act_u_gamma (L : Laver E C) (i n : ℕ) : E.act (uWord E j i) (RealizeAbstractTables.gamma E j n) =
    RealizeAbstractTables.gamma E j (slot H i n) := by
  rw [slot_eq_point,← act_gamma H L,eval_orbit]

variable (j) in
/-- The critical points themselves as names, for example those of a mover of a rank. The arrows are the
actual maps. -/
noncomputable def ordinals (L : Laver E C) : Family.{v} where
  Name := {x : α // ∃ n, x = RealizeAbstractTables.gamma E j n}
  same := Eq
  below x y := x.val < y.val
  act c x := ⟨E.act (eval C j c) x.val,by
    obtain ⟨_,n,rfl⟩ := x
    exact ⟨_,act_gamma H L c n⟩⟩
  skip i x := ⟨E.act (uWord E j i) x.val,by
    obtain ⟨_,n,rfl⟩ := x
    exact ⟨_,act_u_gamma H L i n⟩⟩
  mark n := ⟨_,n,rfl⟩
  supp x := {i | E.act (uWord E j i) x.val ≠ E.act (uWord E j (i+1)) x.val}
  fresh x y z := z.val = min x.val y.val

theorem ordinals_map (L : Laver E C) :
    IsMap (points H) (ordinals H j L) (ordinals H j L).mark := by
  have mono := RealizeAbstractTables.strict E j
  refine ⟨?_,?_,?_,?_,fun _ => rfl,?_,?_⟩
  · intro (m : ℕ) (n : ℕ)
    change (⟨_,_⟩ : {x : α // ∃ n, x = RealizeAbstractTables.gamma E j n}) = ⟨_,_⟩ ↔ m = n
    rw [Subtype.mk.injEq,mono.injective.eq_iff]
  · intro (m : ℕ) (n : ℕ)
    exact mono.lt_iff_lt
  · intro c (n : ℕ)
    exact Subtype.ext (act_gamma H L c n).symm
  · intro i (n : ℕ)
    exact Subtype.ext (act_u_gamma H L i n).symm
  · intro (n : ℕ)
    ext i
    change E.act _ (RealizeAbstractTables.gamma E j n) ≠ E.act _ (RealizeAbstractTables.gamma E j n) ↔
      slot H i n ≠ slot H (i+1) n
    rw [act_u_gamma H L,act_u_gamma H L,ne_eq,ne_eq,mono.injective.eq_iff]
  · intro (m : ℕ) (n : ℕ) (k : ℕ)
    change RealizeAbstractTables.gamma E j k = min (RealizeAbstractTables.gamma E j m)
      (RealizeAbstractTables.gamma E j n) ↔ k = min m n
    rw [← mono.monotone.map_min,mono.injective.eq_iff]

end

/-! ### Laver tables: the idempotents of the inverse limit -/

section
open RealizeObservers RealizeLaverLimit

variable {H}

theorem im_eq (c : Code) (n : ℕ) : RealizeQiLeast.image H c n = point H c n := (point_eq H c n).symm

variable (H)

/-- The idempotents other than the identity in the inverse limit of the tables. The product is the
composition of the limit. -/
noncomputable def tables : Family.{0} where
  Name := {p : RealizeLaverLimit.Point // ∃ n, p = edge n}
  same := Eq
  below p q := RealizeLaverLimit.comp p.val q.val = p.val ∧ p ≠ q
  act c p := ⟨app (codePoint c) p.val,by
    obtain ⟨_,n,rfl⟩ := p
    exact ⟨_,edge_image H c n⟩⟩
  skip i p := ⟨app (codePoint (orbitWord i)) p.val,by
    obtain ⟨_,n,rfl⟩ := p
    exact ⟨_,edge_image H (orbitWord i) n⟩⟩
  mark n := ⟨edge n,n,rfl⟩
  supp p := {i | app (codePoint (orbitWord i)) p.val ≠ app (codePoint (orbitWord (i+1))) p.val}
  fresh p q r := r.val = RealizeLaverLimit.comp p.val q.val

theorem tables_map : IsMap (points H) (tables H) (tables H).mark where
  same := by
    intro (m : ℕ) (n : ℕ)
    change (⟨edge m,_⟩ : {p : RealizeLaverLimit.Point // ∃ n, p = edge n}) = ⟨edge n,_⟩ ↔ m = n
    rw [Subtype.mk.injEq,edge_inj]
  below := by
    intro (m : ℕ) (n : ℕ)
    have h : (⟨edge m,m,rfl⟩ : {p : RealizeLaverLimit.Point // ∃ n, p = edge n}) = ⟨edge n,n,rfl⟩ ↔ m = n := by
      rw [Subtype.mk.injEq,edge_inj]
    refine (and_congr Iff.rfl (not_congr h) : _ ↔ RealizeLaverLimit.comp (edge m) (edge n) = edge m ∧ ¬ m = n).trans ?_
    rw [edge_comp,edge_inj]
    exact (and_congr min_eq_left_iff Iff.rfl).trans lt_iff_le_and_ne.symm
  act c := by
    intro (n : ℕ)
    refine Subtype.ext ?_
    change edge (point H c n) = app (codePoint c) (edge n)
    rw [edge_image H,im_eq]
  skip i := by
    intro (n : ℕ)
    refine Subtype.ext ?_
    change edge (slot H i n) = app (codePoint (orbitWord i)) (edge n)
    rw [edge_image H,im_eq,slot_eq_point]
  mark _ := rfl
  supp := by
    intro (n : ℕ)
    ext i
    change app _ (edge n) ≠ app _ (edge n) ↔ slot H i n ≠ slot H (i+1) n
    rw [edge_image H,edge_image H,im_eq,im_eq,← slot_eq_point,← slot_eq_point,ne_eq,ne_eq,edge_inj]
  fresh := by
    intro (m : ℕ) (n : ℕ) (k : ℕ)
    change edge k = RealizeLaverLimit.comp (edge m) (edge n) ↔ k = min m n
    rw [edge_comp,edge_inj]

theorem ordinals_laws {α : Type v} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra.{v,w} α}
    {C : ComposeLaws E} {j : E.A} (L : Laver E C) : Laws H (ordinals H j L) := by
  refine laws_of_onto (points_laws H) ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ (ordinals_map H L)
    (fun _ _ _ h => congrArg _ h) (fun _ _ _ h => congrArg _ h) ?_ (fun h => congrArg _ h) ?_ ?_
  · rintro _ _ _ _ rfl rfl h; exact h
  · rintro _ _ _ _ _ _ rfl rfl rfl h; exact h
  · rintro ⟨_,n,rfl⟩
    exact ⟨n,rfl⟩

theorem tables_laws : Laws H (tables H) := by
  refine laws_of_onto (points_laws H) ⟨fun _ => rfl,Eq.symm,Eq.trans⟩ (tables_map H)
    (fun _ _ _ h => congrArg _ h) (fun _ _ _ h => congrArg _ h) ?_ (fun h => congrArg _ h) ?_ ?_
  · rintro _ _ _ _ rfl rfl h; exact h
  · rintro _ _ _ _ _ _ rfl rfl rfl h; exact h
  · rintro ⟨_,n,rfl⟩
    exact ⟨n,rfl⟩

/-! ### Idempotent ultrafilters on ordered lists -/

attribute [local instance] Ultrafilter.semigroup

include H in
theorem proper_lift (c : Code) {P : Ultrafilter Stack} (h : proper P) : proper (liftList c P) := by
  obtain ⟨n,p,e⟩ := proper_iff.mp h
  exact proper_iff.mpr ⟨_,lift_idempotent c p,by rw [lift_profile,e,edge_image H]⟩

/-- The proper names of A-R1672. Equality and order are read from the profiles; the arrow of a word acts
on every letter of every list; the product is the product of ultrafilters, a list drawn by P followed by
an independent list drawn by Q. -/
noncomputable def idempotents : Family.{0} where
  Name := {P : Ultrafilter Stack // proper P}
  same P Q := RealizeObservers.Same P.val Q.val
  below P Q := Before P.val Q.val
  act c P := ⟨liftList c P.val,proper_lift H c P.property⟩
  skip i P := ⟨liftList (orbitWord i) P.val,proper_lift H _ P.property⟩
  mark n := ⟨(attainable n).choose,proper_iff.mpr ⟨n,(attainable n).choose_spec⟩⟩
  supp P := {i | ¬ RealizeObservers.Same (liftList (orbitWord i) P.val) (liftList (orbitWord (i+1)) P.val)}
  fresh P Q R := RealizeObservers.Same R.val (P.val * Q.val)

theorem idem_edge_of (P : (idempotents H).Name) : ∃ n, lim P.val profile = edge n := by
  obtain ⟨n,h⟩ := proper_iff.mp P.property
  exact ⟨n,h.2⟩

theorem idempotents_map : IsMap (idempotents H) (tables H)
    (fun P => ⟨lim P.val profile,idem_edge_of H P⟩) where
  same P Q := by
    change (⟨_,_⟩ : {p : RealizeLaverLimit.Point // ∃ n, p = edge n}) = ⟨_,_⟩ ↔ _
    rw [Subtype.mk.injEq]
    rfl
  below P Q := by
    refine and_congr Iff.rfl (not_congr ?_)
    rw [Subtype.mk.injEq]
    rfl
  act c P := Subtype.ext (lift_profile c P.val)
  skip i P := Subtype.ext (lift_profile _ P.val)
  mark n := Subtype.ext (attainable n).choose_spec.2
  supp P := by
    ext i
    change app _ _ ≠ app _ _ ↔ ¬ (lim (liftList _ _) profile = lim (liftList _ _) profile)
    rw [lift_profile,lift_profile]
  fresh P Q R := by
    change lim R.val profile = RealizeLaverLimit.comp _ _ ↔ lim R.val profile = lim (P.val * Q.val) profile
    rw [RealizeLaverLimit.lim_mul _ profile_mul]

theorem idempotents_laws : Laws H (idempotents H) := laws_of_map (tables_laws H) (idempotents_map H)

end

end LogicUnity.CrossRepo.MainTrack

#print axioms LogicUnity.CrossRepo.MainTrack.pins_laws
#print axioms LogicUnity.CrossRepo.MainTrack.ordinals_laws
#print axioms LogicUnity.CrossRepo.MainTrack.tables_laws
#print axioms LogicUnity.CrossRepo.MainTrack.idempotents_laws
