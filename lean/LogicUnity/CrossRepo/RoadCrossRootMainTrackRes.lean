import LogicUnity.CrossRepo.RoadCrossRootMainTrackOrdTests
import LogicUnity.CrossRepo.RnUnmarkedCore313

/-!
# Track A and patterns of resemblance: names, values, relabelling

A name is a finite pattern of order two (order, R₁, R₂) with a marked point; its value is the ordinal of the point
in the least copy of the pattern. Two names count as equal if their values are equal.

* `PatName X`, `value`: such names over any linear order X; over ℚ the value is Carlson's (`value_eq_iota`).
* `value_map`: relabelling the points does not change the value. So the maps of `OrdFamily` move nothing, and the
  laws for marks fail for every choice of marks, words, supports and fresh products (`patterns_ord_fail`,
  `patterns_fail`). All laws without marks hold (`patOrd_rest`).
* `value_covering`: an arrow between patterns in Carlson's sense (a covering) can only raise the value.
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open RnDilatorIteratedCollapse (idEmb compEmb)
open Limit (skipEmb)
open Alexander313.Carlson

universe u

/-! ### Laws with marks need maps that move -/

section
variable {H : Leveled}

theorem slot_moves (i n : ℕ) (h : kappa (initial H) (root H) i ≤ n) : n < slot H i n := by
  have mono : StrictMono (slot H i) := fun a b l =>
    ((points_laws H).skip_below i a b).mpr l
  have at' : kappa (initial H) (root H) i < slot H i (kappa (initial H) (root H) i) := by
    rw [slot_kappa]
    exact kappa_strictMono (initial H) (root H) (by simp [JointPinsRoom.skipAt])
  induction n, h using Nat.le_induction with
  | base => exact at'
  | succ n _ ih => exact Nat.lt_of_le_of_lt ih (mono (Nat.lt_succ_self n))

/-- The omission of 0 moves every mark up. -/
theorem slot_zero (n : ℕ) : n < slot H 0 n := slot_moves 0 n (by rw [kappa_zero]; exact Nat.zero_le _)

/-- Every name of a family with the laws is moved by some omission. -/
theorem Laws.skip_moves {F : Family.{u}} (T : Laws H F) (x : F.Name) : ∃ i, ¬ F.same (F.skip i x) x := by
  by_contra c
  push Not at c
  have fix (w : List ℕ) : F.same (F.skips w x) x := by
    induction w with
    | nil => exact T.equiv.refl _
    | cons i w ih => exact T.equiv.trans (T.skip_same i ih) (c i)
  obtain ⟨w,n,h⟩ := T.reached x
  have m : F.same x (F.mark n) := T.equiv.trans (T.equiv.symm (fix w)) h
  have k := T.equiv.trans (T.equiv.symm (T.skip_same 0 m)) (T.equiv.trans (c 0) m)
  exact (slot_zero (H := H) n).ne' ((T.mark_same _ _).mp (T.equiv.trans (T.equiv.symm (T.mark_skip 0 n)) k))

/-- The relabelling that leaves out 0 moves every mark. -/
theorem OrdLaws.map_moves {G : OrdFamily.{u}} (T : OrdLaws H G) (n : ℕ) :
    ¬ G.same (G.map (skipEmb 0) (G.mark n)) (G.mark n) := fun h =>
  (slot_zero (H := H) n).ne' ((T.mark_iff _ _).mp ((T.equiv ℕ).trans ((T.equiv ℕ).symm (T.mark_skip 0 n)) h))

end

/-! ### Names of patterns over a linear order -/

/-- A pattern on finitely many points of X, with a marked point. -/
structure PatName (X : Type) [LinearOrder X] where
  str : Str X
  isPattern : str.IsPattern
  point : X
  mem : point ∈ str.U

section
variable {X Y : Type} [LinearOrder X] [LinearOrder Y]

/-- The least ordinal that the marked point takes in a covering of the pattern into the ordinals. -/
noncomputable def PatName.value (p : PatName X) : Ordinal.{0} :=
  sInf {a | ∃ h : X → Ordinal.{0}, p.str.CoveringR h ∧ h p.point = a}

theorem PatName.value_le (p : PatName X) {h : X → Ordinal.{0}} (c : p.str.CoveringR h) :
    p.value ≤ h p.point := csInf_le' ⟨h,c,rfl⟩

theorem PatName.value_mem (p : PatName X) : ∃ h : X → Ordinal.{0}, p.str.CoveringR h ∧ h p.point = p.value := by
  obtain ⟨h,c⟩ := every_pattern_covered p.str p.isPattern
  exact csInf_mem (s := {a | ∃ h : X → Ordinal.{0}, p.str.CoveringR h ∧ h p.point = a}) ⟨_,h,c,rfl⟩

/-- **A covering between two patterns can only raise the value.** -/
theorem value_covering (p : PatName X) (q : PatName Y) {h : X → Y} (c : p.str.CoversInto q.str h)
    (e : h p.point = q.point) : p.value ≤ q.value := by
  obtain ⟨g,k,v⟩ := q.value_mem
  rw [← v,← e]
  refine p.value_le (h := g ∘ h) ⟨?_,?_,?_⟩
  · intro x hx y hy l
    exact k.1 _ (c.1 x hx) _ (c.1 y hy) (c.2.1 x hx y hy l)
  · intro x hx y hy l
    exact k.2.1 _ (c.1 x hx) _ (c.1 y hy) (c.2.2.1 x hx y hy l)
  · intro x hx y hy l
    exact k.2.2 _ (c.1 x hx) _ (c.1 y hy) (c.2.2.2 x hx y hy l)

/-- Relabelling along an order embedding. -/
def PatName.map (f : X ↪o Y) (p : PatName X) : PatName Y where
  str := p.str.map f
  isPattern := (p.str.map_isIso f fun _ _ _ _ l => f.strictMono l).isPattern p.isPattern
  point := f p.point
  mem := Finset.mem_image_of_mem _ p.mem

/-- **Relabelling does not change the value.** -/
theorem value_map (f : X ↪o Y) (p : PatName X) : (p.map f).value = p.value := by
  have e : p.str.IsIso (p.str.map f) f := p.str.map_isIso f fun _ _ _ _ l => f.strictMono l
  apply le_antisymm
  · haveI : Nonempty X := ⟨p.point⟩
    have inv (x : X) : Function.invFun f (f x) = x := Function.leftInverse_invFun f.injective x
    refine value_covering (p.map f) p (h := Function.invFun f) ⟨?_,?_,?_,?_⟩ (inv _)
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := e.preimage hy
      rwa [inv]
    · intro y hy z hz l
      obtain ⟨x,hx,rfl⟩ := e.preimage hy
      obtain ⟨w,hw,rfl⟩ := e.preimage hz
      rw [inv,inv]
      exact f.lt_iff_lt.mp l
    · intro y hy z hz l
      obtain ⟨x,hx,rfl⟩ := e.preimage hy
      obtain ⟨w,hw,rfl⟩ := e.preimage hz
      rw [inv,inv]
      exact (e.2.2 x hx w hw).1.mpr l
    · intro y hy z hz l
      obtain ⟨x,hx,rfl⟩ := e.preimage hy
      obtain ⟨w,hw,rfl⟩ := e.preimage hz
      rw [inv,inv]
      exact (e.2.2 x hx w hw).2.mpr l
  · exact value_covering p (p.map f) (h := f) ⟨fun x hx => e.mem hx,fun x _ y _ l => f.strictMono l,
      fun x hx y hy l => (e.2.2 x hx y hy).1.mp l,fun x hx y hy l => (e.2.2 x hx y hy).2.mp l⟩ rfl

end

/-- Carlson's names over ℚ, as such a name. -/
def ofPointed (p : PointedPattern) : PatName ℚ := ⟨p.seed.1.toStr,p.seed.2,p.point,p.mem⟩

/-- Over ℚ the value is the ordinal of the point in the least copy of the pattern. -/
theorem value_eq_iota (p : PointedPattern) : (ofPointed p).value = p.iota := by
  apply le_antisymm
  · exact (ofPointed p).value_le (coreRealization p.seed).seed_covering
  · obtain ⟨h,c,e⟩ := (ofPointed p).value_mem
    rw [← e]
    exact (coreRealization p.seed).seed_minimal c p.mem

/-! ### The laws for names of patterns -/

/-- The patterns over all linear orders as a family: equality and order by the values, the maps relabel the points.
Marks, words, supports and fresh products are free. -/
noncomputable def patOrd (mark : ℕ → PatName ℕ) (act : Code → PatName ℕ → PatName ℕ)
    (supp : ∀ (X : Type) [LinearOrder X], PatName X → Finset X)
    (fresh : ∀ (X : Type) [LinearOrder X], PatName X → PatName X → PatName X → Prop) : OrdFamily.{0} where
  Name X _ := PatName X
  same p q := p.value = q.value
  below p q := p.value < q.value
  map f p := p.map f
  supp {X _} := supp X
  fresh {X _} := fresh X
  mark := mark
  act := act

/-- **Relabelling is no arrow of the laws**: they fail for names of patterns, whatever the marks, the words, the
supports and the fresh products are. -/
theorem patterns_ord_fail (H : Leveled) (mark : ℕ → PatName ℕ) (act : Code → PatName ℕ → PatName ℕ)
    (supp : ∀ (X : Type) [LinearOrder X], PatName X → Finset X)
    (fresh : ∀ (X : Type) [LinearOrder X], PatName X → PatName X → PatName X → Prop) :
    ¬ OrdLaws H (patOrd mark act supp fresh) := fun T => T.map_moves 0 (value_map _ _)

/-- The laws of `OrdLaws` that do not mention marks. -/
structure OrdRest (G : OrdFamily.{u}) : Prop where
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
  supp_iff : ∀ {X Y : Type} [LinearOrder X] [LinearOrder Y] (p q : X ↪o Y) (x : G.Name X),
    G.same (G.map p x) (G.map q x) ↔ ∀ a ∈ G.supp x, p a = q a
  fresh_iff : ∀ {X : Type} [LinearOrder X] (x y z : G.Name X),
    G.fresh x y z ↔ (¬ G.below y x ∧ G.same z x) ∨ (G.below y x ∧ G.same z y)

/-- With empty supports and the lower name as fresh product, all laws without marks hold for patterns. -/
theorem patOrd_rest (mark : ℕ → PatName ℕ) (act : Code → PatName ℕ → PatName ℕ) :
    OrdRest (patOrd mark act (fun _ _ _ => ∅) fun _ _ x y z =>
      (¬ y.value < x.value ∧ z.value = x.value) ∨ (y.value < x.value ∧ z.value = y.value)) where
  equiv _ _ := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  below_same {_ _ x y x' y'} h k l := by
    change x'.value < y'.value
    rw [← show x.value = x'.value from h,← show y.value = y'.value from k]
    exact l
  apart {_ _ x y} h l := (ne_of_lt (show x.value < y.value from l)) h
  linear x y := lt_trichotomy (PatName.value x) (PatName.value y)
  map_same p x y h := (value_map p x).trans (Eq.trans h (value_map p y).symm)
  map_below p x y := by
    change (PatName.map p x).value < (PatName.map p y).value ↔ _
    rw [value_map,value_map]
    rfl
  map_id x := value_map _ x
  map_comp q p x := (value_map _ x).trans ((value_map q (PatName.map p x)).trans (value_map p x)).symm
  supp_iff p q x := by
    refine ⟨fun _ a h => absurd h (Finset.notMem_empty a),fun _ => ?_⟩
    exact (value_map p x).trans (value_map q x).symm
  fresh_iff _ _ _ := Iff.rfl

/-- The laws over ℕ fail for every family in which some name is moved by no omission; so they fail for names of
patterns if the omissions relabel the points. -/
theorem patterns_fail (H : Leveled) {F : Family.{u}} (x : F.Name) (h : ∀ i, F.same (F.skip i x) x) : ¬ Laws H F :=
  fun T => (T.skip_moves x).elim fun i k => k (h i)

end LogicUnity.CrossRepo.MainTrack
