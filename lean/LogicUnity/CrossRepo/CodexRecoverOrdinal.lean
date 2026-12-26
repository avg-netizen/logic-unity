import LogicUnity.CrossRepo.GeminiRecoverKappaShiftCoinc
import LogicUnity.CrossRepo.JointPinsRankNames

/-!
# Ordinal actions distinguish all generated strong maps

Laver's argument for one generator uses a well-order of the rank which the
generator preserves (math/9204204, p. 14). Here bounded injections into the ordinals suffice.
Every word acts by its eventual shift on high iterates of **any object**.
Thus any two words of equal shift agree on the images of a code
labelling a requested bounded rank, and of its domain. The two words then
agree on any object there exactly when they agree on its ordinal label.
-/

namespace LogicUnity.CrossRepo.CodexRecoverOrdinal

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open GeminiRecoverKappaShiftCoinc
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o

/-- A graph codes an injection from a set of objects into the levels. -/
def Labels (L : Universe o) (d c : Space o) : Prop :=
  (∀ x, objMem x d → ∃ i, belongs L i ∧ Hierarchy.read c x = i) ∧
  ∀ x y i, objMem x d → objMem y d →
    Hierarchy.read c x = i → Hierarchy.read c y = i → x = y

theorem labels_form {I J : Type} (l : J) (d c : I) :
    Form (o := o) (fun x y => Labels (y l) (x d) (x c)) := by
  unfold Labels
  apply Form.conj
  · apply Form.allObj
    apply Form.imp (Form.member _ _)
    apply Form.exObj
    exact Form.conj (Form.hold _ _) (Form.value _ _ _)
  · apply Form.allObj
    apply Form.allObj
    apply Form.allObj
    apply Form.imp (Form.member _ _)
    apply Form.imp (Form.member _ _)
    apply Form.imp (Form.value _ _ _)
    exact Form.imp (Form.value _ _ _) (Form.eq _ _)

/-- There are more level indices below a critical level than there are
objects in any earlier rank. -/
theorem labels_below (k : Self ho) {d : O} (hd : d < (Alg).crit k) :
    ∃ c, Labels (hierarchy o) (levels o d) c := by
  let κ := firstMove k.val
  haveI : Nonempty (Set.Iio κ) := ⟨d, hd⟩
  obtain ⟨e⟩ : Nonempty (Cut d ↪ Set.Iio κ) := by
    apply (Embedding.total (Cut d) (Set.Iio κ)).resolve_right
    rintro ⟨f⟩
    exact Strong.no_surjection (a := k.val) k.prop hd (invFun f)
      (leftInverse_invFun f.injective).surjective
  let F : Space o → Space o := fun x =>
    if hx : objMem x (levels o d) then levels o (e ⟨x,hx⟩).val else x
  have fe (x) (hx : objMem x (levels o d)) :
      F x = levels o (e ⟨x,hx⟩).val := dif_pos hx
  obtain ⟨c, hc⟩ := graph_code ho d κ F (by
    intro x hx
    rw [fe x hx]
    exact level_lt.mpr (e ⟨x,hx⟩).prop)
  have r (x) (hx : objMem x (levels o d)) :
      Hierarchy.read c x = levels o (e ⟨x,hx⟩).val := (hc x hx).trans (fe x hx)
  refine ⟨c, fun x hx => ⟨_, in_hierarchy.mpr ⟨_,rfl⟩, r x hx⟩, ?_⟩
  intro x y i hx hy rx ry
  have eq := (r x hx).symm.trans (rx.trans (ry.symm.trans (r y hy)))
  exact congrArg Subtype.val (e.injective (Subtype.ext ((levels o).injective eq)))

theorem Labels.transport (z : Self ho) {d c : Space o}
    (h : Labels (hierarchy o) d c) :
    Labels (hierarchy o) (z.val.val d) (z.val.val c) :=
  (Strong.form z.prop (labels_form () (0 : Fin 2) 1) ![d,c]).mp h

noncomputable def orbit (z : Self ho) (x : Space o) : ℕ → Space o
  | 0 => x
  | n+1 => z.val.val (orbit z x n)

theorem Labels.orbit_of (z : Self ho) {d c : Space o}
    (h : Labels (hierarchy o) d c) (n : ℕ) :
    Labels (hierarchy o) (orbit z d n) (orbit z c n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.transport z

theorem orbit_contains (z : Self ho) (i : O) (n : ℕ) {x : Space o}
    (hx : objMem x (levels o i)) :
    objMem x (orbit z (levels o i) n) := by
  suffices ∃ j, i ≤ j ∧ orbit z (levels o i) n = levels o j by
    obtain ⟨j, h, e⟩ := this
    rw [e]
    exact rank_lt.mpr ((rank_lt.mp hx).trans_le h)
  induction n with
  | zero => exact ⟨i, le_rfl, rfl⟩
  | succ n ih =>
    obtain ⟨j, hj, e⟩ := ih
    refine ⟨(Alg).act z j, hj.trans ((Alg).act_strictMono z).le_apply, ?_⟩
    rw [orbit,e]
    exact (Horizon.point_index z.val j).symm

/-- The object map computed by a word. -/
noncomputable def obj (z : Self ho) (a : Code) : Space o → Space o :=
  (RealizeQiSource.eval Cmp z a : Self ho).val.val

theorem obj_app (z : Self ho) (a b : Code) (x : Space o) :
    obj z (.app a b) (obj z a x) = obj z a (obj z b x) := by
  exact congrArg (fun h : (horizon ho).Arrow => h.val x)
    (compose_braid (RealizeQiSource.eval Cmp z a : Self ho).val
      (RealizeQiSource.eval Cmp z b : Self ho).val).symm

/-- The shift bound works on arbitrary objects, including bounded graphs. -/
theorem obj_eventually (z : Self ho) (x : Space o) (a : Code) :
    ∀ n, codeThreshold a ≤ n →
      obj z a (orbit z x n) = orbit z x (n + codeShift a) := by
  induction a with
  | gen => exact fun _ _ => rfl
  | comp a b ha hb =>
    intro n hn
    simp only [codeThreshold] at hn
    change obj z a (obj z b (orbit z x n)) = _
    rw [hb n (by omega), ha (n + codeShift b) (by omega), codeShift]
    congr 1
    omega
  | app a b ha hb =>
    intro n hn
    simp only [codeThreshold] at hn
    let m := n - codeShift a
    have em : obj z a (orbit z x m) = orbit z x n := by
      rw [ha m (by omega), show m + codeShift a = n by omega]
    rw [← em, obj_app, hb m (by omega), ha (m + codeShift b) (by omega), codeShift]
    congr 1
    omega

/-- Uniform translation into a single ordinal. For **all** pairs of words
of equal shift and threshold at most n, equality on x is precisely equality
on the translated ordinal i. The words need not be fixed in advance. -/
theorem ordinal_label (z : Self ho) (x : Space o) (n : ℕ) :
    ∃ i : O, ∀ a b : Code, codeThreshold a ≤ n → codeThreshold b ≤ n →
      codeShift a = codeShift b →
      ((Alg).act (RealizeQiSource.eval Cmp z a) i =
        (Alg).act (RealizeQiSource.eval Cmp z b) i ↔ obj z a x = obj z b x) := by
  obtain ⟨d,hx⟩ := (horizon ho).exhaustive x
  obtain ⟨k,hk⟩ := chart_cofinal z d
  obtain ⟨c,hc⟩ := labels_below (num Alg z (2^k)) (d := d) hk
  let D := orbit z (levels o d) n
  let C := orbit z c n
  have hD : objMem x D := orbit_contains z d n hx
  have hC : Labels (hierarchy o) D C := hc.orbit_of z n
  obtain ⟨t,ht,rx⟩ := hC.1 x hD
  obtain ⟨i,rfl⟩ := in_hierarchy.mp ht
  refine ⟨i, fun a b ha hb es => ?_⟩
  let f : Self ho := RealizeQiSource.eval Cmp z a
  let g : Self ho := RealizeQiSource.eval Cmp z b
  have agree (y : Space o) :
      f.val.val (orbit z y n) = g.val.val (orbit z y n) := by
    change obj z a _ = obj z b _
    rw [obj_eventually z y a n ha, obj_eventually z y b n hb, es]
  have ec : f.val.val C = g.val.val C := agree c
  have ed : f.val.val D = g.val.val D := agree (levels o d)
  have F : Hierarchy.read (f.val.val C) (f.val.val x) = levels o ((Alg).act f i) :=
    (Horizon.Logical.value f.val.prop.1 C x).trans
      ((congrArg f.val.val rx).trans (Horizon.point_index f.val i).symm)
  have G : Hierarchy.read (g.val.val C) (g.val.val x) = levels o ((Alg).act g i) :=
    (Horizon.Logical.value g.val.prop.1 C x).trans
      ((congrArg g.val.val rx).trans (Horizon.point_index g.val i).symm)
  rw [ec] at F
  change ((Alg).act f i = (Alg).act g i ↔ f.val.val x = g.val.val x)
  constructor
  · intro e
    have hfx : objMem (f.val.val x) (f.val.val D) :=
      (Horizon.Logical.member f.val.prop.1 x D).mp hD
    have hgx : objMem (g.val.val x) (g.val.val D) :=
      (Horizon.Logical.member g.val.prop.1 x D).mp hD
    rw [ed] at hfx
    exact (hC.transport g).2 _ _ _ hfx hgx (F.trans (congrArg (levels o) e)) G
  · intro e
    rw [e,G] at F
    exact (levels o).injective F.symm

theorem shift_eq_of_action_eq (z : Self ho) (a b : Code)
    (e : ∀ i, (Alg).act (RealizeQiSource.eval Cmp z a) i =
        (Alg).act (RealizeQiSource.eval Cmp z b) i) :
    codeShift a = codeShift b := by
  let n := max (codeThreshold a) (codeThreshold b)
  have eq := e (kappa Alg z n)
  rw [eval_kappa_eventually z a (le_max_left _ _),
    eval_kappa_eventually z b (le_max_right _ _)] at eq
  exact Nat.add_left_cancel ((GeminiRecoverCompCoinc.kappa_strictMono z).injective eq)

/-- Ordinal equality of two words in one strong mover implies equality
on the whole rank, including all objects outside the ordinal predicate. -/
theorem faithful (z : Self ho) (a b : Code) :
    (∀ i, (Alg).act (RealizeQiSource.eval Cmp z a) i =
        (Alg).act (RealizeQiSource.eval Cmp z b) i) ↔
      RealizeQiSource.eval Cmp z a = RealizeQiSource.eval Cmp z b := by
  refine ⟨fun e => ?_, fun h _ => by rw [h]⟩
  have hs := shift_eq_of_action_eq z a b e
  let f : Self ho := RealizeQiSource.eval Cmp z a
  let g : Self ho := RealizeQiSource.eval Cmp z b
  change f = g
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨i,h⟩ := ordinal_label z x (max (codeThreshold a) (codeThreshold b))
  exact (h a b (le_max_left _ _) (le_max_right _ _) hs).mp (e i)

/-- Action on ordinal indices. -/
noncomputable abbrev atPoint (z : Self ho) (a : Code) :=
  (Alg).act (RealizeQiSource.eval Cmp z a)

theorem kappa_add_lt_next (z : Self ho) (k : ℕ) {x : O}
    (hx : x < kappa Alg z k) :
    (kappa Alg z k).val + x.val < (kappa Alg z (k+1)).val := by
  have h : kappa Alg z k < kappa Alg z (k+1) :=
    GeminiRecoverCompCoinc.kappa_strictMono z (Nat.lt_succ_self k)
  exact GeminiRecoverCompCoinc.add_lt_of_isCrit
    ⟨_, crit_eval_rightIter Cmp z .gen (k+1)⟩ h (hx.trans h)

/-- Put a high critical point in front of an ordinal. Word outputs then
sort by shift, with the original order preserved inside each shift. -/
theorem translate (z : Self ho) (x r : O) (n : ℕ) :
    ∃ y : O, r < y ∧ ∀ a b : Code, codeThreshold a ≤ n → codeThreshold b ≤ n →
      (atPoint z a y < atPoint z b y ↔ codeShift a < codeShift b ∨
        codeShift a = codeShift b ∧ atPoint z a x < atPoint z b x) := by
  obtain ⟨m,hm⟩ := orbit_cofinal z (max x r)
  let k := max m n
  have high : max x r < kappa Alg z k :=
    hm.trans_le ((GeminiRecoverCompCoinc.kappa_strictMono z).monotone (le_max_left _ _))
  have hx := (le_max_left _ _).trans_lt high
  have hs := kappa_add_lt_next z k hx
  let y : O := ⟨_,hs.trans (kappa Alg z (k+1)).prop⟩
  have lo : kappa Alg z k ≤ y := by
    change (kappa Alg z k).val ≤ (kappa Alg z k).val + x.val
    exact le_self_add
  have inc {a b : Code} (ha : codeThreshold a ≤ n) (hb : codeThreshold b ≤ n)
      (lt : codeShift a < codeShift b) : atPoint z a y < atPoint z b y := by
    have uk : atPoint z a y < atPoint z a (kappa Alg z (k+1)) :=
      (Alg).act_strictMono _ (show y < kappa Alg z (k+1) from hs)
    have lk : atPoint z b (kappa Alg z k) ≤ atPoint z b y := ((Alg).act_strictMono _).monotone lo
    refine uk.trans_le (le_trans ?_ lk)
    unfold atPoint
    rw [eval_kappa_eventually z a (by unfold k; omega),
      eval_kappa_eventually z b (by unfold k; omega)]
    exact (GeminiRecoverCompCoinc.kappa_strictMono z).monotone (by omega)
  refine ⟨y, ((le_max_right _ _).trans_lt high).trans_le lo, fun a b ha hb => ?_⟩
  rcases lt_trichotomy (codeShift a) (codeShift b) with lt|eq|gt
  · exact iff_of_true (inc ha hb lt) (.inl lt)
  · rw [or_iff_right eq.not_lt, and_iff_right eq]
    change (atPoint z a y).val < (atPoint z b y).val ↔ (atPoint z a x).val < (atPoint z b x).val
    unfold atPoint y
    rw [GeminiRecoverUnrelatedMovers2.act_add _ (kappa Alg z k) x,
      GeminiRecoverUnrelatedMovers2.act_add _ (kappa Alg z k) x,
      eval_kappa_eventually z a (by unfold k; omega),
      eval_kappa_eventually z b (by unfold k; omega), eq, add_lt_add_iff_left]
  · exact iff_of_false (inc hb ha gt).not_gt (by simp [gt.not_gt, gt.ne'])

/-- Pairing collects constraints. Equality of images of a pair means
equality of both components. -/
theorem obj_couple (z : Self ho) (a : Code) (x y : Space o) :
    obj z a (couple ho x y) = couple ho (obj z a x) (obj z a y) := by
  let f : Self ho := RealizeQiSource.eval Cmp z a
  apply Subtype.ext
  exact (Strong.form f.prop (Form.ordered (0 : Fin 3) 1 2) ![couple ho x y,x,y]).mp rfl

theorem obj_finite (z : Self ho) {X : Set (Space o)} (hX : X.Finite) :
    ∃ y : Space o, ∀ a b, obj z a y = obj z b y ↔ ∀ x ∈ X, obj z a x = obj z b x := by
  induction X, hX using Set.Finite.induction_on with
  | empty =>
    let i : O := ⟨0, (omega0_pos.trans (Strong.above_omega (a := z.val) z.prop)).trans
      ((Alg).crit z).prop⟩
    have fixed (a : Code) : obj z a (levels o i) = levels o i := by
      let f : Self ho := RealizeQiSource.eval Cmp z a
      exact Strong.below (a := f.val) f.prop (show i < firstMove f.val from
        omega0_pos.trans (Strong.above_omega (a := f.val) f.prop))
    exact ⟨levels o i, fun a b => by simp [fixed]⟩
  | @insert x s _ _ ih =>
    obtain ⟨y,hy⟩ := ih
    refine ⟨couple ho x y, fun a b => ?_⟩
    rw [obj_couple,obj_couple,Set.forall_mem_insert,← hy]
    exact ⟨pair_inj_code ho,fun h => congrArg₂ (couple ho) h.1 h.2⟩

/-- At arbitrarily high points, equality of outputs can record equality
of shifts together with any finite conjunction of object-image equalities.
The construction is uniform in all words of bounded threshold. -/
theorem finite_conjunction (z : Self ho) (n : ℕ) (r : O)
    {X : Set (Space o)} (hX : X.Finite) :
    ∃ y : O, r < y ∧ ∀ a b : Code, codeThreshold a ≤ n → codeThreshold b ≤ n →
      (atPoint z a y = atPoint z b y ↔
        codeShift a = codeShift b ∧ ∀ x ∈ X, obj z a x = obj z b x) := by
  obtain ⟨p,hp⟩ := obj_finite z hX
  obtain ⟨x,hx⟩ := ordinal_label z p n
  obtain ⟨y,hy,rel⟩ := translate z x r n
  refine ⟨y,hy,fun a b ha hb => ?_⟩
  constructor
  · intro e
    have es : codeShift a = codeShift b := by
      rcases lt_trichotomy (codeShift a) (codeShift b) with lt|eq|gt
      · exact (e.not_lt ((rel a b ha hb).mpr (.inl lt))).elim
      · exact eq
      · exact (e.not_gt ((rel b a hb ha).mpr (.inl gt))).elim
    refine ⟨es, (hp a b).mp ((hx a b ha hb es).mp ?_)⟩
    exact le_antisymm
      (le_of_not_gt fun h => e.not_gt ((rel b a hb ha).mpr (.inr ⟨es.symm,h⟩)))
      (le_of_not_gt fun h => e.not_lt ((rel a b ha hb).mpr (.inr ⟨es,h⟩)))
  · rintro ⟨es,all⟩
    have e : atPoint z a x = atPoint z b x := (hx a b ha hb es).mpr ((hp a b).mpr all)
    exact le_antisymm
      (le_of_not_gt fun h => ((rel b a hb ha).mp h).elim es.not_gt (fun t => e.not_gt t.2))
      (le_of_not_gt fun h => ((rel a b ha hb).mp h).elim es.not_lt (fun t => e.not_lt t.2))

/-- A single point simultaneously distinguishes *all* unequal words in
a finite family, even when compositions and applications are mixed. -/
theorem separates (z : Self ho) {W : Set Code} (hW : W.Finite) (r : O) :
    ∃ y : O, r < y ∧ ∀ a ∈ W, ∀ b ∈ W,
      (atPoint z a y = atPoint z b y ↔
        RealizeQiSource.eval Cmp z a = RealizeQiSource.eval Cmp z b) := by
  have witness (p : Code × Code) : ∃ x : Space o, obj z p.1 x = obj z p.2 x →
      RealizeQiSource.eval Cmp z p.1 = RealizeQiSource.eval Cmp z p.2 := by
    by_contra! h
    exact (h (levels o ((Alg).crit z))).2
      (Subtype.ext (Subtype.ext (funext fun x => (h x).1)))
  choose w hw using witness
  obtain ⟨n,hn⟩ := (hW.image codeThreshold).bddAbove
  obtain ⟨y,hy,rel⟩ := finite_conjunction z n r ((hW.prod hW).image w)
  refine ⟨y,hy,fun a ha b hb => ?_⟩
  constructor
  · intro e
    have hh := (rel a b (hn (Set.mem_image_of_mem _ ha)) (hn (Set.mem_image_of_mem _ hb))).mp e
    exact hw (a,b) (hh.2 _ (Set.mem_image_of_mem _ (show (a,b) ∈ W ×ˢ W from ⟨ha,hb⟩)))
  · intro e
    unfold atPoint
    rw [e]

#print axioms ordinal_label
#print axioms faithful
#print axioms translate
#print axioms finite_conjunction
#print axioms separates

end LogicUnity.CrossRepo.CodexRecoverOrdinal
