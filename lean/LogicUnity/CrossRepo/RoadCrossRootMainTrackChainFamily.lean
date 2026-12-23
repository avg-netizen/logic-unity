import LogicUnity.CrossRepo.RoadCrossRootMainTrackChainValue

/-!
# Names over all linear orders: patterns with the points of X as parameters

* `Named X`: a diagram over X with one of its points. Its value (`Named.value`) lies in the linear order `Val X`:
  low ordinals, then pairs (x,ρ) for x in X, then `base` and `top`. So the value depends on X.
* `value_map`: the rule moves the value by `Val.map`; `value_supp`: two maps give the same value iff they agree on the
  support, which is the set of the (at most one) parameter in the value. So these names, unlike the names in
  `patOrd`, are not fixed by all maps.
* `Val.one`: the relation R₁ between values, defined by cases (for infinite X the values are no ordinals). `one_value`: within a diagram it is the relation of the rule; `one_map`: all
  maps preserve and reflect it. `value_ord`: over ℕ the values are the ordinals of `lab`.
* `chainOrd H`: the parameters are the critical names over X. **All laws of `OrdLaws` except `reached` hold**
  (`chainOrd_frame`), also the support condition (`chainOrd_whole`). The critical names are the marks (`chainOrd_critical`),
  any two marks are related by `Val.one` (`chainOrd_related`), and a name in a block never becomes a mark (`chainOrd_unreached`).
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open Alexander313.Carlson Ordinal
open Limit (skipEmb)
open RnDilatorIteratedCollapse (idEmb compEmb)

universe u v w

namespace Chain

/-! ### Values -/

/-- The values over X. -/
inductive Val (X : Type u) where
  | low (a : Ordinal.{0})
  | mid (x : X) (a : Ordinal.{0})
  | base
  | top

namespace Val
variable {X : Type u} {Y : Type v} {Z : Type w}

def enc : Val X → Ordinal.{0} ⊕ₗ ((X ×ₗ Ordinal.{0}) ⊕ₗ Bool)
  | .low a => toLex (.inl a)
  | .mid x a => toLex (.inr (toLex (.inl (toLex (x,a)))))
  | .base => toLex (.inr (toLex (.inr false)))
  | .top => toLex (.inr (toLex (.inr true)))

theorem enc_injective : Function.Injective (enc (X := X)) := by
  intro a b h
  cases a <;> cases b <;> simp_all [enc]

noncomputable instance [LinearOrder X] : LinearOrder (Val X) := LinearOrder.lift' enc enc_injective

/-- The move of the values. -/
def map (e : X → Y) : Val X → Val Y
  | .low a => .low a
  | .mid x a => .mid (e x) a
  | .base => .base
  | .top => .top

theorem map_id (a : Val X) : a.map id = a := by cases a <;> rfl
theorem map_comp (d : Y → Z) (e : X → Y) (a : Val X) : a.map (d ∘ e) = (a.map e).map d := by cases a <;> rfl

variable [LinearOrder X] [LinearOrder Y]

theorem lt_def (a b : Val X) : a < b ↔ enc a < enc b := Iff.rfl

theorem map_lt (e : X ↪o Y) (a b : Val X) : a.map e < b.map e ↔ a < b := by
  cases a <;> cases b <;> simp [lt_def,map,enc,Prod.Lex.toLex_lt_toLex]

theorem map_inj (e : X ↪o Y) {a b : Val X} (h : a.map e = b.map e) : a = b := by
  cases a <;> cases b <;> simp_all [map]

/-- The relation R₁ between values. -/
def one : Val X → Val X → Prop
  | .low a, .low b => R1 a b
  | .mid x a, .mid y b => (a = 0 ∧ x ≤ y) ∨ (x = y ∧ 0 < a ∧ R1 a b)
  | .mid _ a, .base => a = 0
  | .mid _ a, .top => a = 0
  | .base, .base => True
  | .base, .top => True
  | .top, .top => True
  | _, _ => False

/-- **All maps preserve and reflect the relation.** -/
theorem one_map (e : X ↪o Y) (a b : Val X) : one (a.map e) (b.map e) ↔ one a b := by
  cases a <;> cases b <;> simp [one,map]

/-- The parameters in a value. -/
def supp : Val X → Set X
  | .mid x _ => {x}
  | _ => ∅

omit [LinearOrder X] [LinearOrder Y] in
theorem map_supp (p q : X → Y) (a : Val X) : a.map p = a.map q ↔ ∀ x ∈ a.supp, p x = q x := by
  cases a <;> simp [map,supp]

/-- The ordinal of a value over ℕ. -/
noncomputable def ord : Val ℕ → Ordinal.{0}
  | .low a => a
  | .mid n a => Chain.mark n + a
  | .base => Chain.base
  | .top => Chain.top

end Val

/-! ### Names -/

/-- A diagram over X with one of its points. -/
structure Named (X : Type u) [LinearOrder X] where
  D : Diag X
  point : Pt X
  mem : ∃ S, point ∈ (full D S).U

section
variable {X : Type u} {Y : Type v} {Z : Type w} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]

noncomputable def value (D : Diag X) : Pt X → Val X
  | .low q => .low (D.low.lab q)
  | .mark x => .mid x 0
  | .inner x q => .mid x (1 + (D.block x).lab q)
  | .base => .base
  | .top => .top

noncomputable def Named.value (N : Named X) : Val X := Chain.value N.D N.point

/-- The rule on names. -/
noncomputable def Named.map (e : X ↪o Y) (N : Named X) : Named Y :=
  ⟨N.D.map e,N.point.map e,by
    classical
    obtain ⟨S,h⟩ := N.mem
    exact ⟨S.image e,mem_map e N.D (fun x hx => Finset.mem_image_of_mem _ hx) h⟩⟩

/-- **The rule moves the value.** -/
theorem value_map (e : X ↪o Y) (N : Named X) : (N.map e).value = N.value.map e := by
  obtain ⟨D,p,h⟩ := N
  change value (D.map e) (p.map e) = (value D p).map e
  cases p with
  | inner x q =>
    change Val.mid (e x) (1 + ((D.map e).block (e x)).lab q) = Val.mid (e x) _
    rw [Diag.map_block]
  | _ => rfl

theorem value_supp (p q : X ↪o Y) (N : Named X) :
    (N.map p).value = (N.map q).value ↔ ∀ x ∈ N.value.supp, p x = q x := by
  rw [value_map,value_map]; exact Val.map_supp _ _ _

/-- Within a diagram the relation of the values is the relation of the rule. -/
theorem one_value {D : Diag X} {S : Finset X} {a b : Pt X} (ha : a ∈ (full D S).U) (hb : b ∈ (full D S).U) :
    (value D a).one (value D b) ↔ rule₁ D a b := by
  have n (c : Ordinal.{0}) : (1 : Ordinal.{0}) + c ≠ 0 := (one_add_pos c).ne'
  cases a <;> cases b <;> try simp only [mem_low,mem_mark,mem_inner] at ha hb <;> try simp only [value,Val.one,rule₁]
  case low.low => exact (Small.lab_one ha hb).symm
  case mark.mark => simp
  case mark.inner => simp
  case inner.mark x q y =>
    refine iff_of_false ?_ id
    rintro (h|⟨-,-,h⟩)
    · exact n _ h.1
    · exact absurd (R1_le h) (not_le.mpr (one_add_pos _))
  case inner.inner x p y q =>
    constructor
    · rintro (h|⟨rfl,-,h⟩)
      · exact (n _ h.1).elim
      · exact ⟨rfl,(Small.lab_one ha.2 hb.2).mpr ((one_add_one _ _).mp h)⟩
    · rintro ⟨rfl,h⟩
      exact Or.inr ⟨rfl,one_add_pos _,(one_add_one _ _).mpr ((Small.lab_one ha.2 hb.2).mp h)⟩
  case inner.base => exact iff_of_false (n _) id
  case inner.top => exact iff_of_false (n _) id
  case base.base => exact Iff.rfl
  case base.top => exact Iff.rfl
  case top.base => exact Iff.rfl
  case top.top => exact Iff.rfl

end

theorem value_ord (D : Diag ℕ) (a : Pt ℕ) : (value D a).ord = lab id D a := by
  cases a with
  | mark n => exact add_zero _
  | _ => rfl

/-! ### The family over all linear orders -/

/-- The laws of `OrdLaws` without the law that each name becomes a mark. -/
structure OrdFrame (H : Leveled) (G : OrdFamily.{u}) : Prop extends OrdRest G where
  mark_below : ∀ m n, G.below (G.mark m) (G.mark n) ↔ m < n
  mark_skip : ∀ i n, G.same (G.map (skipEmb i) (G.mark n)) (G.mark (slot H i n))
  mark_act : ∀ c n, G.same (G.act c (G.mark n)) (G.mark (point H c n))
  act_same : ∀ c {x y : G.Name ℕ}, G.same x y → G.same (G.act c x) (G.act c y)
  reuse : ∀ i c (x : G.Name ℕ),
    G.same (G.map (skipEmb i) (G.act c x)) (G.act (.app (orbitWord i) c) (G.map (skipEmb i) x))

/-- A name is reached if over some larger order it is a relabelled mark. -/
def OrdReached (G : OrdFamily.{u}) {X : Type} [LinearOrder X] (x : G.Name X) : Prop :=
  ∃ (Y : Type) (_ : LinearOrder Y) (p : X ↪o Y) (q : ℕ ↪o Y) (n : ℕ), G.same (G.map p x) (G.map q (G.mark n))

theorem ordLaws_iff_ordFrame (H : Leveled) (G : OrdFamily.{u}) :
    OrdLaws H G ↔ OrdFrame H G ∧ ∀ (X : Type) [LinearOrder X] (x : G.Name X), OrdReached G x :=
  ⟨fun T => ⟨⟨⟨T.equiv,T.below_same,T.apart,T.linear,T.map_same,T.map_below,T.map_id,T.map_comp,T.supp_iff,T.fresh_iff⟩,
    T.mark_below,T.mark_skip,T.mark_act,T.act_same,T.reuse⟩,fun _ _ x => T.reached x⟩,
  fun ⟨T,r⟩ => ⟨T.equiv,T.below_same,T.apart,T.linear,T.map_same,T.map_below,T.map_id,T.map_comp,T.supp_iff,T.fresh_iff,
    T.mark_below,T.mark_skip,T.mark_act,T.act_same,T.reuse,fun x => r _ x⟩⟩

variable (H : Leveled)

/-- The critical names over X. -/
abbrev Crit (X : Type) [LinearOrder X] : Type := Limit.Obj (D := initial H) (root H) X

noncomputable def move {X Y : Type} [LinearOrder X] [LinearOrder Y] (p : X ↪o Y) : Crit H X ↪o Crit H Y :=
  Limit.relabel (D := initial H) (root H) p

/-- The arrow of a word on the critical names, as an embedding. -/
noncomputable def turn (c : Code) : Crit H ℕ ↪o Crit H ℕ :=
  OrderEmbedding.ofStrictMono (run H (build H c)) fun a b l => ((critical_laws H).act_below c a b).mpr l

/-- A mark at the parameter x. -/
def atMark {X : Type u} [LinearOrder X] (x : X) : Named X :=
  ⟨⟨none,fun _ => none⟩,.mark x,⟨{x},mem_mark.mpr (Finset.mem_singleton_self x)⟩⟩

theorem atMark_value {X : Type u} [LinearOrder X] (x : X) : (atMark x).value = .mid x 0 := rfl

/-- The support of a value over the critical names. -/
noncomputable def under {X : Type} [LinearOrder X] : Val (Crit H X) → Finset X
  | .mid x _ => Limit.supp x
  | _ => ∅

/-- Diagrams around a chain of points indexed by the critical names over X. -/
noncomputable def chainOrd : OrdFamily.{0} where
  Name X _ := Named (Crit H X)
  same x y := x.value = y.value
  below x y := x.value < y.value
  map p := Named.map (move H p)
  supp x := under H x.value
  fresh x y z := (¬ y.value < x.value ∧ z.value = x.value) ∨ (y.value < x.value ∧ z.value = y.value)
  mark n := atMark ((ordCritical H).mark n)
  act c := Named.map (turn H c)

theorem under_iff {X Y : Type} [LinearOrder X] [LinearOrder Y] (p q : X ↪o Y) (a : Val (Crit H X)) :
    a.map (move H p) = a.map (move H q) ↔ ∀ x ∈ under H a, p x = q x := by
  rw [Val.map_supp]
  cases a with
  | mid x a =>
    refine Iff.trans ⟨fun h => h x rfl,?_⟩ ((ordCritical_laws H).supp_iff p q x)
    rintro h _ rfl
    exact h
  | _ => simp [Val.supp,under]

theorem mid_lt {X : Type u} [LinearOrder X] (x y : X) : Val.mid x 0 < Val.mid y 0 ↔ x < y := by
  simp [Val.lt_def,Val.enc,Prod.Lex.toLex_lt_toLex]

/-- **All laws over all linear orders hold, except that each name becomes a mark.** -/
theorem chainOrd_frame : OrdFrame H (chainOrd H) where
  equiv _ _ := ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
  below_same {_ _ x y x' y'} h k l := by
    change x'.value < y'.value
    rw [← show x.value = x'.value from h,← show y.value = y'.value from k]
    exact l
  apart {_ _ x y} h l := (ne_of_lt (show x.value < y.value from l)) h
  linear x y := lt_trichotomy (Named.value x) (Named.value y)
  map_same p x y h := by
    change (Named.map (move H p) x).value = (Named.map (move H p) y).value
    rw [value_map,value_map,show Named.value x = Named.value y from h]
  map_below p x y := by
    change (Named.map (move H p) x).value < (Named.map (move H p) y).value ↔ _
    rw [value_map,value_map]
    exact Val.map_lt _ _ _
  map_id {X _} x := by
    change (Named.map (move H (idEmb X)) x).value = Named.value x
    rw [value_map]
    refine Eq.trans (congrArg (fun f => Val.map f (Named.value x)) (funext fun y => ?_)) (Val.map_id _)
    exact (ordCritical_laws H).map_id y
  map_comp q p x := by
    change (Named.map (move H (compEmb q p)) x).value = (Named.map (move H q) (Named.map (move H p) x)).value
    rw [value_map,value_map,value_map,← Val.map_comp]
    exact congrArg (fun f => Val.map f (Named.value x)) (funext fun y => (ordCritical_laws H).map_comp q p y)
  supp_iff p q x := by
    change (Named.map (move H p) x).value = (Named.map (move H q) x).value ↔ _
    rw [value_map,value_map]
    exact under_iff H p q _
  fresh_iff _ _ _ := Iff.rfl
  mark_below m n := (mid_lt (X := Crit H ℕ) _ _).trans ((ordCritical_laws H).mark_below m n)
  mark_skip i n := congrArg (fun x => Val.mid x 0) ((ordCritical_laws H).mark_skip i n)
  mark_act c n := congrArg (fun x => Val.mid x 0) ((ordCritical_laws H).mark_act c n)
  act_same c x y h := by
    change (Named.map (turn H c) x).value = (Named.map (turn H c) y).value
    rw [value_map,value_map,show Named.value x = Named.value y from h]
  reuse i c x := by
    change (Named.map (move H (skipEmb i)) (Named.map (turn H c) x)).value =
      (Named.map (turn H _) (Named.map (move H (skipEmb i)) x)).value
    rw [value_map,value_map,value_map,value_map,← Val.map_comp,← Val.map_comp]
    exact congrArg (fun f => Val.map f (Named.value x)) (funext fun y => (ordCritical_laws H).reuse i c y)

/-- The support condition: a name whose support lies in the range of p comes from there. -/
theorem chainOrd_whole : (chainOrd H).Whole := by
  intro X Y _ _ p N h
  obtain ⟨D,a,m⟩ := N
  suffices k : ∃ M : Named (Crit H X), M.value.map (move H p) = value D a from
    k.elim fun M e => ⟨M,(value_map _ _).trans e⟩
  obtain ⟨S,m⟩ := m
  cases a with
  | low q => exact ⟨⟨⟨D.low,fun _ => none⟩,.low q,⟨∅,mem_low.mpr ((mem_low (D := D)).mp m)⟩⟩,rfl⟩
  | mark y =>
    obtain ⟨x,rfl⟩ := ordCritical_whole H p y h
    exact ⟨atMark x,rfl⟩
  | inner y q =>
    obtain ⟨x,e⟩ := ordCritical_whole H p y h
    exact ⟨⟨⟨D.low,fun _ => D.block y⟩,.inner x q,⟨{x},mem_inner.mpr ⟨Finset.mem_singleton_self x,(mem_inner.mp m).2⟩⟩⟩,
      congrArg (fun z => Val.mid z _) e⟩
  | base => exact ⟨⟨⟨none,fun _ => none⟩,.base,⟨∅,mem_base⟩⟩,rfl⟩
  | top => exact ⟨⟨⟨none,fun _ => none⟩,.top,⟨∅,mem_top⟩⟩,rfl⟩

/-- **The critical names are the marks of the family**: a natural embedding with all data. -/
theorem chainOrd_critical : OrdMap (ordCritical H) (chainOrd H) (fun _ _ x => atMark x) where
  same x y := ⟨fun h => (Val.mid.inj h).1,fun h => congrArg (fun x => Val.mid x 0) h⟩
  below {X _} x y := mid_lt (X := Crit H X) x y
  map _ _ := rfl
  supp _ := rfl
  fresh {X _} x y z := by
    have eq (x y : Crit H X) : Val.mid x 0 = Val.mid y 0 ↔ x = y :=
      ⟨fun h => (Val.mid.inj h).1,fun h => congrArg (fun x => Val.mid x 0) h⟩
    exact Iff.trans (or_congr (and_congr (not_congr (mid_lt (X := Crit H X) y x)) (eq z x))
      (and_congr (mid_lt (X := Crit H X) y x) (eq z y))) ((ordCritical_laws H).fresh_iff x y z).symm
  mark _ := rfl
  act _ _ := rfl

/-- **Any two marks are related by `Val.one`**, over each linear order. Over ℕ this is the relation R₁ between the ordinals below
C that the marks denote; over other orders it is a definition by cases. That all maps keep it is `one_map`. -/
theorem chainOrd_related {X : Type} [LinearOrder X] (x y : Crit H X) :
    (atMark x).value.one (atMark y).value ↔ x ≤ y := by
  change (0 = 0 ∧ x ≤ y) ∨ (x = y ∧ (0 : Ordinal.{0}) < 0 ∧ R1 0 0) ↔ x ≤ y
  simp

/-- A name in a block never becomes a mark, over no larger order. -/
theorem chainOrd_unreached {X : Type} [LinearOrder X] {N : Named (Crit H X)} {x : Crit H X} {a : Ordinal.{0}}
    (p : 0 < a) (e : N.value = .mid x a) : ¬ OrdReached (chainOrd H) (X := X) N := by
  rintro ⟨Y,_,r,q,n,h⟩
  have h' : (Named.map (move H r) N).value = (Named.map (move H q) (atMark ((ordCritical H).mark n))).value := h
  rw [value_map,value_map,e] at h'
  exact p.ne' (Val.mid.inj h').2

/-- There are such names over ℕ, and an omission moves them. -/
theorem chainOrd_inner : ∃ N : Named (Crit H ℕ), ¬ OrdReached (chainOrd H) (X := ℕ) N ∧
    ∃ i, ¬ (chainOrd H).same ((chainOrd H).map (skipEmb i) N) N := by
  obtain ⟨A,q,hq,-⟩ := low_named first_pos
  let x : Crit H ℕ := (ordCritical H).mark 0
  let N : Named (Crit H ℕ) := ⟨constant A,.inner x q,⟨{x},mem_inner.mpr ⟨Finset.mem_singleton_self x,hq⟩⟩⟩
  refine ⟨N,chainOrd_unreached H (one_add_pos _) rfl,0,fun h => ?_⟩
  have h' : (Named.map (move H (skipEmb 0)) N).value = N.value := h
  rw [value_map] at h'
  have k : (ordCritical H).map (skipEmb 0) ((ordCritical H).mark 0) = (ordCritical H).mark 0 := (Val.mid.inj h').1
  have k' := (((ordCritical_laws H).mark_skip 0 0).symm.trans k : (ordCritical H).mark (slot H 0 0) = (ordCritical H).mark 0)
  have l := ((ordCritical_laws H).mark_below 0 (slot H 0 0)).mpr (slot_zero 0)
  exact (ordCritical_laws H).apart k'.symm l

/-- So the family does not have all laws. -/
theorem chainOrd_not_laws : ¬ OrdLaws H (chainOrd H) := by
  intro T
  obtain ⟨N,h,-⟩ := chainOrd_inner H
  exact h (((ordLaws_iff_ordFrame H _).mp T).2 ℕ N)

end Chain

end LogicUnity.CrossRepo.MainTrack
