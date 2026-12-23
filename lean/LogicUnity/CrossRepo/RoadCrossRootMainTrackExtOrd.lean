import LogicUnity.CrossRepo.RoadCrossRootMainTrackExtFive

/-!
# From ℕ to all linear orders

* `Spread`: every name over X becomes, over some larger order, the relabelling of a name over ℕ. It takes the place of
  "every name becomes a mark". `Whole.spread`: it follows from the support condition of a predilator.
* `extend_map`: **a map between the parts over ℕ extends in exactly one way to all orders**, if the source is spread and
  the target has the support condition. `extend_onto`: if it is onto over ℕ, it is onto over all orders. So a family with
  the support condition is determined by its part over ℕ. The law about least arrows is not used.
* `ord_least_fails`: **over all orders the law about least arrows fails for patterns**: the relabelling of the empty order
  into ℕ is not the least one, since `base` may go to a mark. For the critical names it is empty (`ord_least_critical`).
-/

namespace LogicUnity.CrossRepo.MainTrack

set_option autoImplicit false

open LogicUnity.TrackA LaverFBridge AppRibbonCopy
open AppDyadicCritical hiding read
open RealizeQiSource RealizeQiUniversality RealizeQiComparison
open JointPinsRoom.Full
open JointPinsRoom.Full.Limit.Stages.Hierarchy.OrdinalTest.RankIteration.Direct.Demands.Pieces
open Limit (skipEmb)
open RnDilatorIteratedCollapse (idEmb compEmb)

universe u v

variable {H : Leveled}

/-- Every name comes, over a larger order, from a name over ℕ. -/
def OrdFamily.Spread (G : OrdFamily.{u}) : Prop :=
  ∀ {X : Type} [LinearOrder X] (x : G.Name X), ∃ (Y : Type) (_ : LinearOrder Y) (p : X ↪o Y) (q : ℕ ↪o Y)
    (y : G.Name ℕ), G.same (G.map p x) (G.map q y)

namespace OrdRest
variable {G : OrdFamily.{u}} (T : OrdRest G)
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

theorem supp_map (p : X ↪o Y) (x : G.Name X) : G.supp (G.map p x) = (G.supp x).image p := by
  apply finset_of_agree
  intro Z _ q q'
  rw [← T.supp_iff,Finset.forall_mem_image]
  refine Iff.trans ?_ (T.supp_iff (compEmb q p) (compEmb q' p) x)
  have E := T.equiv Z
  exact ⟨fun k => E.trans (T.map_comp q p x) (E.trans k (E.symm (T.map_comp q' p x))),
    fun k => E.trans (E.symm (T.map_comp q p x)) (E.trans k (T.map_comp q' p x))⟩

theorem map_word (w : List ℕ) (x : G.Name ℕ) : G.same (G.map (routing w) x) (G.atNat.skips w x) := by
  have E := T.equiv ℕ
  induction w with
  | nil => exact T.map_id x
  | cons i w ih => exact E.trans (T.map_comp (skipEmb i) (routing w) x) (T.map_same _ ih)

theorem push {x : G.Name X} {p : X ↪o Y} {q : ℕ ↪o Y} {y : G.Name ℕ} (h : G.same (G.map p x) (G.map q y))
    (r : Y ↪o Z) (p' : X ↪o Z) (e : ∀ a ∈ G.supp x, r (p a) = p' a) : G.same (G.map p' x) (G.map (compEmb r q) y) := by
  have E := T.equiv Z
  exact E.trans (E.symm ((T.supp_iff (compEmb r p) p' x).mpr e)) (E.trans (T.map_comp r p x) (E.trans (T.map_same r h)
    (E.symm (T.map_comp r q _))))

theorem normal {F : Finset Z} {q : ℕ ↪o Z} {n : ℕ} {w : List ℕ} {y : G.Name ℕ} (b : ∀ i ∈ G.supp y, i ≤ n)
    (h : ∀ i ≤ n, Limit.embed F (routing w i) = Limit.leftEmb Z (q i)) :
    G.same (G.map (Limit.leftEmb Z) (G.map q y)) (G.map (Limit.embed F) (G.atNat.skips w y)) := by
  have E := T.equiv (Z ⊕ₗ ℕ)
  refine E.trans (E.symm (T.map_comp _ q _)) (E.trans ?_ (T.map_same _ (T.map_word w _)))
  refine E.trans ?_ (T.map_comp _ (routing w) _)
  exact (T.supp_iff _ _ _).mpr fun i m => (h i (b i m)).symm

theorem names_at {F : Finset Z} {q q' : ℕ ↪o Z} {n : ℕ} {w w' : List ℕ} {y y' : G.Name ℕ}
    (b : ∀ i ∈ G.supp y, i ≤ n) (b' : ∀ i ∈ G.supp y', i ≤ n)
    (h : ∀ i ≤ n, Limit.embed F (routing w i) = Limit.leftEmb Z (q i))
    (h' : ∀ i ≤ n, Limit.embed F (routing w' i) = Limit.leftEmb Z (q' i)) :
    (G.same (G.map q y) (G.map q' y') ↔ G.same (G.atNat.skips w y) (G.atNat.skips w' y')) ∧
      (G.below (G.map q y) (G.map q' y') ↔ G.below (G.atNat.skips w y) (G.atNat.skips w' y')) := by
  have E := T.equiv (Z ⊕ₗ ℕ)
  have a := T.normal b h
  have c := T.normal b' h'
  constructor
  · rw [← T.map_iff (Limit.leftEmb Z),← T.map_iff (Limit.embed F)]
    exact ⟨fun k => E.trans (E.symm a) (E.trans k c),fun k => E.trans a (E.trans k (E.symm c))⟩
  · rw [← T.map_below (Limit.leftEmb Z),← T.map_below (Limit.embed F)]
    exact ⟨T.below_same a c,T.below_same (E.symm a) (E.symm c)⟩

end OrdRest

/-- The support condition gives `Spread`. -/
theorem OrdFamily.Whole.spread {G : OrdFamily.{u}} (T : OrdRest G) (h : G.Whole) : G.Spread := by
  classical
  intro X _ x
  let F := G.supp x
  let k := F.card
  let q : ℕ → X ⊕ₗ ℕ := fun i => if l : i < k then toLex (.inl (F.orderEmbOfFin rfl ⟨i,l⟩)) else toLex (.inr i)
  have mq : StrictMono q := by
    intro i j l
    by_cases a : j < k
    · have b := l.trans a
      simp only [q,dif_pos a,dif_pos b]
      exact Sum.Lex.toLex_lt_toLex.mpr (Sum.Lex.inl ((F.orderEmbOfFin rfl).strictMono l))
    · by_cases b : i < k
      · simp only [q,dif_neg a,dif_pos b]
        exact Sum.Lex.toLex_lt_toLex.mpr (Sum.Lex.sep _ _)
      · simp only [q,dif_neg a,dif_neg b]
        exact Sum.Lex.toLex_lt_toLex.mpr (Sum.Lex.inr l)
  obtain ⟨y,e⟩ := h (OrderEmbedding.ofStrictMono q mq) (G.map (Limit.leftEmb X) x) (by
    intro a m
    rw [T.supp_map] at m
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp m
    have r : b ∈ Set.range (F.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact hb
    obtain ⟨i,rfl⟩ := r
    exact ⟨i.val,dif_pos i.isLt⟩)
  exact ⟨_,inferInstance,Limit.leftEmb X,OrderEmbedding.ofStrictMono q mq,y,(T.equiv _).symm e⟩

/-! ### Extension of maps -/

section
variable {G : OrdFamily.{u}} {K : OrdFamily.{v}} (T : OrdRest G) (S : OrdRest K) {f : G.Name ℕ → K.Name ℕ}
  (m : IsMap G.atNat K.atNat f)
variable {X Y Z : Type} [LinearOrder X] [LinearOrder Y] [LinearOrder Z]

include m in
theorem supp_at (y : G.Name ℕ) : K.supp (f y) = G.supp y := Finset.coe_injective (m.supp y)

include S m in
theorem skips_at (w : List ℕ) (y : G.Name ℕ) : K.same (f (G.atNat.skips w y)) (K.atNat.skips w (f y)) := by
  induction w with
  | nil => exact (S.equiv ℕ).refl _
  | cons i w ih => exact (S.equiv ℕ).trans (m.skip i _) (S.map_same (skipEmb i) ih)

include T S m

/-- Relabelled names over ℕ are compared in the same way in both families. -/
theorem names_agree (q q' : ℕ ↪o Z) (y y' : G.Name ℕ) :
    (G.same (G.map q y) (G.map q' y') ↔ K.same (K.map q (f y)) (K.map q' (f y'))) ∧
      (G.below (G.map q y) (G.map q' y') ↔ K.below (K.map q (f y)) (K.map q' (f y'))) := by
  classical
  let n := (G.supp y ∪ G.supp y').sup id
  have b : ∀ i ∈ G.supp y, i ≤ n := fun i h => Finset.le_sup (f := id) (Finset.mem_union_left _ h)
  have b' : ∀ i ∈ G.supp y', i ≤ n := fun i h => Finset.le_sup (f := id) (Finset.mem_union_right _ h)
  let F := (Finset.range (n+1)).image q ∪ (Finset.range (n+1)).image q'
  obtain ⟨w,h⟩ := follow_word F q n fun i l => Finset.mem_union_left _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le l)))
  obtain ⟨w',h'⟩ := follow_word F q' n fun i l => Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le l)))
  have g := T.names_at b b' h h'
  have k := S.names_at (y := f y) (y' := f y') (by rw [supp_at m]; exact b) (by rw [supp_at m]; exact b') h h'
  have L := S.equiv ℕ
  have e := skips_at S m w y
  have e' := skips_at S m w' y'
  constructor
  · refine g.1.trans (Iff.trans ?_ k.1.symm)
    refine (m.same _ _).symm.trans ?_
    exact ⟨fun r => L.trans (L.symm e) (L.trans r e'),fun r => L.trans e (L.trans r (L.symm e'))⟩
  · refine g.2.trans (Iff.trans ?_ k.2.symm)
    refine (m.below _ _).symm.trans ?_
    exact ⟨S.below_same e e',S.below_same (L.symm e) (L.symm e')⟩

omit T S m in
/-- x and z come from the same name over ℕ along the same maps. -/
def Joint (f : G.Name ℕ → K.Name ℕ) (x : G.Name X) (z : K.Name X) : Prop :=
  ∃ (Y : Type) (_ : LinearOrder Y) (p : X ↪o Y) (q : ℕ ↪o Y) (y : G.Name ℕ),
    G.same (G.map p x) (G.map q y) ∧ K.same (K.map p z) (K.map q (f y))

theorem common_supp {x : G.Name X} {z : K.Name X} (h : Joint f x z) : K.supp z = G.supp x := by
  obtain ⟨Y,_,p,q,y,a,b⟩ := h
  have u := T.supp_same a
  have v := S.supp_same b
  rw [T.supp_map,T.supp_map] at u
  rw [S.supp_map,S.supp_map] at v
  apply Finset.image_injective p.injective
  rw [u,v,supp_at m]

theorem common_compare {x x' : G.Name X} {z z' : K.Name X} (h : Joint f x z) (h' : Joint f x' z') :
    (G.same x x' ↔ K.same z z') ∧ (G.below x x' ↔ K.below z z') := by
  have s' := common_supp T S m h'
  obtain ⟨Y,_,p,q,n,a,b⟩ := h
  obtain ⟨Y',_,p',q',n',a',b'⟩ := h'
  obtain ⟨Z,_,r,r',e⟩ := amalgam (G.supp x') p p'
  have a := T.push a r (compEmb r p) fun _ _ => rfl
  have b := S.push b r (compEmb r p) fun _ _ => rfl
  have a' := T.push a' r' (compEmb r p) fun i m => (e i m).symm
  have b' := S.push b' r' (compEmb r p) fun i m => (e i (s' ▸ m)).symm
  have E := T.equiv Z
  have L := S.equiv Z
  obtain ⟨u,v⟩ := names_agree T S m (compEmb r q) (compEmb r' q') n n'
  constructor
  · rw [← T.map_iff (compEmb r p),← S.map_iff (compEmb r p)]
    refine Iff.trans ⟨fun k => E.trans (E.symm a) (E.trans k a'),fun k => E.trans a (E.trans k (E.symm a'))⟩
      (u.trans ⟨fun k => L.trans b (L.trans k (L.symm b')),fun k => L.trans (L.symm b) (L.trans k b')⟩)
  · rw [← T.map_below (compEmb r p),← S.map_below (compEmb r p)]
    exact Iff.trans ⟨T.below_same a a',T.below_same (E.symm a) (E.symm a')⟩
      (v.trans ⟨S.below_same (L.symm b) (L.symm b'),S.below_same b b'⟩)

theorem common_map {x : G.Name X} {z : K.Name X} (h : Joint f x z) (p' : X ↪o Z) :
    Joint f (G.map p' x) (K.map p' z) := by
  have s := common_supp T S m h
  obtain ⟨Y,_,p,q,y,a,b⟩ := h
  obtain ⟨W,_,r,r',e⟩ := amalgam (G.supp x) p p'
  have E := T.equiv W
  have L := S.equiv W
  exact ⟨W,_,r',compEmb r q,y,
    E.trans (E.symm (T.map_comp r' p' x)) (T.push a r (compEmb r' p') e),
    L.trans (L.symm (S.map_comp r' p' z)) (S.push b r (compEmb r' p') fun i m => e i (s ▸ m))⟩

omit m in
theorem common_nat (y : G.Name ℕ) : Joint f y (f y) :=
  ⟨ℕ,_,idEmb ℕ,idEmb ℕ,y,(T.equiv ℕ).refl _,(S.equiv ℕ).refl _⟩

/-- **A map over ℕ extends in exactly one way to all linear orders**, up to equality of names. -/
theorem extend_map (sp : G.Spread) (wh : K.Whole)
    (ac : ∀ c {x y : K.Name ℕ}, K.same x y → K.same (K.act c x) (K.act c y)) :
    ∃ e : ∀ (X : Type) [LinearOrder X], G.Name X → K.Name X, OrdMap G K e ∧ (∀ y, K.same (e ℕ y) (f y)) ∧
      ∀ e' : ∀ (X : Type) [LinearOrder X], G.Name X → K.Name X, OrdMap G K e' → (∀ y, K.same (e' ℕ y) (f y)) →
        ∀ (X : Type) [LinearOrder X] (x : G.Name X), K.same (e X x) (e' X x) := by
  have ex : ∀ (X : Type) [LinearOrder X] (x : G.Name X), ∃ z : K.Name X, Joint f x z := by
    intro X _ x
    obtain ⟨Y,_,p,q,y,h⟩ := sp x
    obtain ⟨z,k⟩ := wh p (K.map q (f y)) (by
      intro a t
      rw [S.supp_map,supp_at m,← T.supp_map,← T.supp_same h,T.supp_map] at t
      obtain ⟨b,-,rfl⟩ := Finset.mem_image.mp t
      exact ⟨b,rfl⟩)
    exact ⟨z,Y,_,p,q,y,h,k⟩
  let e : ∀ (X : Type) [LinearOrder X], G.Name X → K.Name X := fun X _ x => (ex X x).choose
  have ce {X : Type} [LinearOrder X] (x : G.Name X) : Joint f x (e X x) := (ex X x).choose_spec
  have uniq {X : Type} [LinearOrder X] {x : G.Name X} {z z' : K.Name X} (h : Joint f x z) (h' : Joint f x z') :
      K.same z z' := (common_compare T S m h h').1.mp ((T.equiv X).refl x)
  have en (y : G.Name ℕ) : K.same (e ℕ y) (f y) := uniq (ce y) (common_nat T S y)
  have sa {X : Type} [LinearOrder X] (x y : G.Name X) : K.same (e X x) (e X y) ↔ G.same x y :=
    (common_compare T S m (ce x) (ce y)).1.symm
  have be {X : Type} [LinearOrder X] (x y : G.Name X) : K.below (e X x) (e X y) ↔ G.below x y :=
    (common_compare T S m (ce x) (ce y)).2.symm
  refine ⟨e,⟨sa,be,?_,?_,?_,?_,?_⟩,en,?_⟩
  · intro X Y _ _ p x
    exact uniq (ce _) (common_map T S m (ce x) p)
  · intro X _ x
    exact common_supp T S m (ce x)
  · intro X _ x y z
    rw [S.fresh_iff,T.fresh_iff,sa,sa,be]
  · intro n
    exact (S.equiv ℕ).trans (en _) (m.mark n)
  · intro c x
    exact (S.equiv ℕ).trans (en _) ((S.equiv ℕ).trans (m.act c x) (ac c ((S.equiv ℕ).symm (en x))))
  · intro e' m' h X _ x
    refine uniq (ce x) ?_
    obtain ⟨Y,_,p,q,y,k⟩ := sp x
    refine ⟨Y,_,p,q,y,k,?_⟩
    have L := S.equiv Y
    exact L.trans (L.symm (m'.map p x)) (L.trans ((m'.same _ _).mpr k) (L.trans (m'.map q y) (S.map_same q (h y))))

/-- If the map over ℕ is onto, so is the extension, over every order. -/
theorem extend_onto (wg : G.Whole) (wh : K.Whole) (o : ∀ z, ∃ y, K.same (f y) z)
    {e : ∀ (X : Type) [LinearOrder X], G.Name X → K.Name X} (me : OrdMap G K e) (en : ∀ y, K.same (e ℕ y) (f y))
    (z : K.Name X) : ∃ x, K.same (e X x) z := by
  obtain ⟨Y,_,p,q,y',h⟩ := OrdFamily.Whole.spread S wh z
  obtain ⟨y,hy⟩ := o y'
  have L := S.equiv Y
  have k : K.same (K.map p z) (K.map q (f y)) := L.trans h (S.map_same q ((S.equiv ℕ).symm hy))
  obtain ⟨x,hx⟩ := wg p (G.map q y) (by
    intro a t
    rw [T.supp_map,← supp_at m,← S.supp_map,← S.supp_same k,S.supp_map] at t
    obtain ⟨b,-,rfl⟩ := Finset.mem_image.mp t
    exact ⟨b,rfl⟩)
  refine ⟨x,(S.map_iff p _ _).mp ?_⟩
  exact L.trans (L.symm (me.map p x)) (L.trans ((me.same _ _).mpr hx) (L.trans (me.map q y)
    (L.trans (S.map_same q (en y)) (L.symm k))))

end

/-! ### Least relabellings over all orders -/

/-- Each relabelling is the least strictly increasing map with its values on the names that become marks. -/
def OrdLeast (G : OrdFamily.{u}) : Prop :=
  ∀ {X Y : Type} [LinearOrder X] [LinearOrder Y] (p : X ↪o Y) (g : G.Name X → G.Name Y),
    (∀ x y, G.below x y → G.below (g x) (g y)) → (∀ x, Chain.OrdReached G x → G.same (g x) (G.map p x)) →
      ∀ x, ¬ G.below (g x) (G.map p x)

variable (H)

theorem ord_least_critical : OrdLeast (ordCritical H) := fun _ _ _ e x l =>
  (ordCritical_laws H).apart (e x ((ordCritical_laws H).reached x)) l

/-- There is no critical name over the empty order. -/
theorem crit_empty : IsEmpty (Chain.Crit H Empty) := by
  refine ⟨fun x => ?_⟩
  have T := ordCritical_laws H
  let p : Empty ↪o ℕ := ⟨⟨Empty.elim,fun a => a.elim⟩,fun {a} => a.elim⟩
  obtain ⟨i,h⟩ := (critical_laws H).skip_moves ((ordCritical H).map p x)
  exact h (((T.map_comp (skipEmb i) p x).symm).trans ((T.supp_iff (compEmb (skipEmb i) p) p x).mpr fun a => a.elim))

/-- **Over all orders the law fails for the patterns.** -/
theorem ord_least_fails : ¬ OrdLeast (Chain.chainOrd H) := by
  intro h
  haveI := crit_empty H
  let p : Empty ↪o ℕ := ⟨⟨Empty.elim,fun a => a.elim⟩,fun {a} => a.elim⟩
  let N (y : Chain.Pt (Chain.Crit H ℕ)) (k : ∃ S, y ∈ (Chain.full (Chain.constant Chain.none) S).U) :
      Chain.Named (Chain.Crit H ℕ) := ⟨Chain.constant Chain.none,y,k⟩
  let a₀ : Chain.Named (Chain.Crit H ℕ) := Chain.atMark ((ordCritical H).mark 0)
  let b₀ := N .base ⟨∅,Chain.mem_base⟩
  let g : Chain.Named (Chain.Crit H Empty) → Chain.Named (Chain.Crit H ℕ) := fun x =>
    match x.value with
    | .low _ => Chain.Named.map (Chain.move H p) x
    | .mid k _ => (IsEmpty.false k).elim
    | .base => a₀
    | .top => b₀
  have gl {x a} (e : x.value = .low a) : (g x).value = .low a := by
    simp only [g,e,Chain.value_map]; rfl
  have gb {x} (e : x.value = .base) : g x = a₀ := by simp only [g,e]
  have gt {x} (e : x.value = .top) : g x = b₀ := by simp only [g,e]
  let bx : Chain.Named (Chain.Crit H Empty) := ⟨⟨Chain.none,fun _ => Chain.none⟩,.base,⟨∅,Chain.mem_base⟩⟩
  refine h (X := Empty) (Y := ℕ) p g ?_ ?_ bx ?_
  · intro x y l
    have l : x.value < y.value := l
    change (g x).value < (g y).value
    cases ex : x.value with
    | mid k _ => exact (IsEmpty.false k).elim
    | low a =>
      rw [gl ex]
      cases ey : y.value with
      | mid k _ => exact (IsEmpty.false k).elim
      | low b => rw [gl ey]; rw [ex,ey] at l; simpa [Chain.Val.lt_def,Chain.Val.enc] using l
      | base => rw [gb ey,Chain.atMark_value]; simp [Chain.Val.lt_def,Chain.Val.enc]
      | top =>
        rw [gt ey]; change _ < Chain.Val.base; simp [Chain.Val.lt_def,Chain.Val.enc]
    | base =>
      rw [gb ex,Chain.atMark_value]
      cases ey : y.value with
      | mid k _ => exact (IsEmpty.false k).elim
      | low b => rw [ex,ey] at l; simp [Chain.Val.lt_def,Chain.Val.enc] at l
      | base => rw [ex,ey] at l; exact (lt_irrefl _ l).elim
      | top => rw [gt ey]; change _ < Chain.Val.base; simp [Chain.Val.lt_def,Chain.Val.enc]
    | top =>
      cases ey : y.value with
      | mid k _ => exact (IsEmpty.false k).elim
      | low b => rw [ex,ey] at l; simp [Chain.Val.lt_def,Chain.Val.enc] at l
      | base =>
        rw [ex,ey] at l
        exact (lt_asymm l (by simp [Chain.Val.lt_def,Chain.Val.enc])).elim
      | top => rw [ex,ey] at l; exact (lt_irrefl _ l).elim
  · rintro x ⟨Y,_,r,q,n,e⟩
    have e : (Chain.Named.map (Chain.move H r) x).value =
      (Chain.Named.map (Chain.move H q) (Chain.atMark ((ordCritical H).mark n))).value := e
    rw [Chain.value_map,Chain.value_map,Chain.atMark_value] at e
    cases ex : x.value with
    | mid k _ => exact (IsEmpty.false k).elim
    | low a => rw [ex] at e; simp [Chain.Val.map] at e
    | base => rw [ex] at e; simp [Chain.Val.map] at e
    | top => rw [ex] at e; simp [Chain.Val.map] at e
  · change (g bx).value < (Chain.Named.map (Chain.move H p) bx).value
    rw [gb rfl,Chain.value_map,Chain.atMark_value]
    change _ < Chain.Val.base
    simp [Chain.Val.lt_def,Chain.Val.enc]

end LogicUnity.CrossRepo.MainTrack
