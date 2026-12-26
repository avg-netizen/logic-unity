import LogicUnity.CrossRepo.CodexRecoverTwo
import LogicUnity.CrossRepo.JointPinsRankFinite
import Mathlib.Tactic.DeriveCountable

/-!
# A single projection between arbitrary ordinal actions

Use ordinary suprema of the transported inverse thresholds. Every such
supremum is countably generated. Elementary embeddings preserve these
suprema, so the projection now intertwines the original actions directly.
No restriction on the number of words or points is needed.
-/

namespace LogicUnity.CrossRepo.CodexRecoverProjection

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open CodexRecoverOrdinal CodexRecoverPairs CodexRecoverCuts CodexRecoverTwo
open DotRecoverFullOreActual DotRecoverFullGapQuotient
open scoped Classical

universe u v w
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
variable {o'' : Ordinal.{w}} {ho'' : IsSuccPrelimit o''}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o
local notation "O'" => Set.Iio o'
local notation "H" => horizon ho

private inductive Tree where
  | leaf
  | node (b : Bool) (s t : Tree)
  deriving Countable

private def Tree.decode : Tree → Code
  | .leaf => .gen
  | .node true s t => .app (decode s) (decode t)
  | .node false s t => .comp (decode s) (decode t)

theorem words_countable : _root_.Countable Code := by
  have sur : Function.Surjective Tree.decode := by
    intro w
    induction w with
    | gen => exact ⟨.leaf,rfl⟩
    | app _ _ ha hb =>
      obtain ⟨s,rfl⟩ := ha
      obtain ⟨t,rfl⟩ := hb
      exact ⟨.node true s t,rfl⟩
    | comp _ _ ha hb =>
      obtain ⟨s,rfl⟩ := ha
      obtain ⟨t,rfl⟩ := hb
      exact ⟨.node false s t,rfl⟩
  exact sur.countable

private theorem form_cofinal :
    Form (o := o) (I := Fin 3) (J := Unit)
      (fun p y => ∀ u : Space o, belongs (y ()) u → objMem u (p 2) →
        ∃ i, belongs (y ()) i ∧ objMem i (p 1) ∧
          ∃ w, Hierarchy.read (p 0) i = w ∧ objMem u w) := by
  apply Form.allObj
  apply Form.imp (Form.hold () (Sum.inr ()))
  apply Form.imp (Form.member (Sum.inr ()) (Sum.inl 2))
  apply Form.exObj
  apply Form.conj (Form.hold () (Sum.inr ()))
  apply Form.conj (Form.member (Sum.inr ()) (Sum.inl (Sum.inl 1)))
  apply Form.exObj
  exact Form.conj (Form.value (Sum.inl (Sum.inl (Sum.inl 0))) (Sum.inl (Sum.inr ())) (Sum.inr ()))
    (Form.member (Sum.inl (Sum.inl (Sum.inr ()))) (Sum.inr ()))

/-- A bounded countable sequence truly cofinal in the weak sense stays
cofinal at the image of its supremum. No normality on arbitrary cuts. -/
theorem act_cofinal (g : Self ho) (x : ℕ → O) (s : O) (le : ∀ i, x i ≤ s)
    (cof : ∀ t : O, t < s → ∃ i, t < x i)
    {y : O} (hy : y < (Alg).act g s) : ∃ i, y < (Alg).act g (x i) := by
  have h : Strong g.val.val := g.property
  let d : O := ⟨succ s.val,ho.succ_lt s.prop⟩
  obtain ⟨r,hr⟩ := Strong.sequence h d (fun i => levels o (x i))
    (fun i => (rank_lt.mp (level_lt.mpr (show x i < d from (le i).trans_lt (lt_succ s.val)))).le)
  have base : ∀ u : Space o, belongs (hierarchy o) u → objMem u (levels o s) →
      ∃ i, belongs (hierarchy o) i ∧ objMem i (levels o (Strong.omegaIndex h)) ∧
        ∃ w, Hierarchy.read r i = w ∧ objMem u w := by
    intro u hu hs
    obtain ⟨t,rfl⟩ := in_hierarchy.mp hu
    obtain ⟨i,hi⟩ := cof t (level_lt.mp hs)
    exact ⟨Strong.slot h i,in_hierarchy.mpr ⟨_,rfl⟩,Strong.slot_lt h i,
      _,hr i,level_lt.mpr hi⟩
  have step := (Strong.form h (form_cofinal (o := o))
    ![r,levels o (Strong.omegaIndex h),levels o s]).mp base
  have ys : objMem (levels o y) (g.val.val (levels o s)) := by
    change (H).inside ((H).point y) (g.val.val ((H).point s))
    rw [← Horizon.point_index]
    exact level_lt.mpr hy
  obtain ⟨t,ht,hs,w,hw,l⟩ := step (levels o y) (in_hierarchy.mpr ⟨y,rfl⟩) ys
  have fix : g.val.val (levels o (Strong.omegaIndex h)) = levels o (Strong.omegaIndex h) :=
    Strong.below h (Strong.above_omega h)
  change objMem t (g.val.val (levels o (Strong.omegaIndex h))) at hs
  rw [fix] at hs
  obtain ⟨i,rfl⟩ := Strong.slot_of h ht hs
  have e : Hierarchy.read (g.val.val r) (g.val.val (Strong.slot h i)) =
      levels o ((Alg).act g (x i)) :=
    (Horizon.Logical.value g.val.prop.1 r _).trans
      ((congrArg g.val.val (hr i)).trans (Horizon.point_index g.val _).symm)
  rw [Strong.slot_fixed h i] at e
  have hw' : w = levels o ((Alg).act g (x i)) := hw.symm.trans e
  rw [hw'] at l
  exact ⟨i,level_lt.mp l⟩

/-- Every strong mover preserves every bounded countable supremum. -/
theorem act_lub (g : Self ho) {S : Set O} (cnt : S.Countable) {s : O} (lub : IsLUB S s)
    {y : O} (bound : ∀ t ∈ S, (Alg).act g t ≤ y) : (Alg).act g s ≤ y := by
  rcases S.eq_empty_or_nonempty with h|h
  · have hs : s ≤ (⟨0,(Strong.positive g.prop).trans ((Alg).crit g).prop⟩ : O) :=
      lub.2 (by subst S; simp)
    rw [(Alg).crit_fix g s (hs.trans_lt (Strong.positive g.prop))]
    exact lub.2 (by subst S; simp)
  obtain ⟨x,rfl⟩ := cnt.exists_eq_range h
  have cof (t : O) (lt : t < s) : ∃ i, t < x i := by
    by_contra! bad
    exact lt.not_ge (lub.2 (by rintro _ ⟨i,rfl⟩; exact bad i))
  apply le_of_not_gt
  intro hy
  obtain ⟨i,hi⟩ := act_cofinal g x s (fun i => lub.1 (Set.mem_range_self i)) cof hy
  exact hi.not_ge (bound _ (Set.mem_range_self i))

#print axioms act_cofinal
#print axioms act_lub

def values (z : Self ho) (z' : Self ho') (x : O) : Set O' :=
  (fun p : Code × Code => val z' p.1 p.2) '' {p : Code × Code | val z p.1 p.2 ≤ x}

theorem values_countable (z : Self ho) (z' : Self ho') (x : O) :
    (values z z' x).Countable := by
  letI : _root_.Countable Code := words_countable
  exact (Set.to_countable _).image _

theorem values_bounded (z : Self ho) (z' : Self ho') (x : O) : BddAbove (values z z' x) := by
  refine ⟨project z z' x, ?_⟩
  rintro _ ⟨⟨u,v⟩,h,rfl⟩
  exact (project_above z z' (u := u) (v := v) h).le

/-- The ordinary supremum, including the empty case. -/
noncomputable def proj (z : Self ho) (z' : Self ho') (x : O) : O' :=
  WellFounded.min wellFounded_lt (upperBounds (values z z' x)) (values_bounded z z' x)

theorem proj_lub (z : Self ho) (z' : Self ho') (x : O) : IsLUB (values z z' x) (proj z z' x) :=
  ⟨WellFounded.min_mem wellFounded_lt _ _,
    fun _ h => WellFounded.min_le wellFounded_lt (s := upperBounds (values z z' x)) h⟩

theorem proj_above (z : Self ho) (z' : Self ho') {u v : Code} {x : O}
    (h : val z u v ≤ x) : val z' u v ≤ proj z z' x :=
  (proj_lub z z' x).1 ⟨(u,v),h,rfl⟩

theorem proj_le (z : Self ho) (z' : Self ho') {x : O} {y : O'}
    (h : ∀ u v, val z u v ≤ x → val z' u v ≤ y) : proj z z' x ≤ y := by
  apply (proj_lub z z' x).2
  rintro _ ⟨⟨u,v⟩,p,rfl⟩
  exact h u v p

theorem proj_mono (z : Self ho) (z' : Self ho') : Monotone (proj z z') :=
  fun _ _ h => proj_le z z' fun _ _ p => proj_above z z' (p.trans h)

theorem proj_cmp (z : Self ho) (z' : Self ho') {a b : Code} {x y : O}
    (h : atPoint z a x ≤ atPoint z b y) :
    atPoint z' a (proj z z' x) ≤ atPoint z' b (proj z z' y) := by
  apply act_lub (word z' a) (values_countable z z' x) (proj_lub z z' x)
  rintro _ ⟨⟨u,v⟩,p,rfl⟩
  have ps : val z (.comp (.app a u) b) (.app a v) ≤ y := by
    rw [val_step,pre_iff]
    exact (((actual z).strict a).monotone p).trans h
  have pt := proj_above z z' ps
  rw [val_step,pre_iff] at pt
  exact pt

/-- A single monotone function commutes with all programs, on all
ordinals, between the two original actions. -/
theorem proj_act (z : Self ho) (z' : Self ho') (a : Code) (x : O) :
    proj z z' (atPoint z a x) = atPoint z' a (proj z z' x) := by
  have he : atPoint z .gen (atPoint z a x) = atPoint z (.comp .gen a) x :=
    (point_comp z _ _ _).symm
  have eq := le_antisymm (proj_cmp z z' he.le) (proj_cmp z z' he.ge)
  rw [point_comp] at eq
  exact ((actual z').strict .gen).injective eq

theorem crit_val (z : Self ho) (a : Code) : val z .gen (.app .gen a) = cp z a := by
  rw [val,cp_app]
  exact pre_act _ _ _

theorem proj_cp (z : Self ho) (z' : Self ho') (c : Code) :
    proj z z' (cp z c) = cp z' c := by
  apply le_antisymm
  · exact proj_le z z' fun u v h => (val_le_named z z' u v c).mp h
  · rw [← crit_val z' c]
    exact proj_above z z' (crit_val z c).le

theorem proj_crit (z : Self ho) (z' : Self ho') (c : Code) (x : O) :
    cp z' c ≤ proj z z' x ↔ cp z c ≤ x := by
  constructor
  · intro h
    by_contra! bad
    have e : atPoint z c x = x := (Alg).crit_fix _ _ bad
    have he := proj_act z z' c x
    rw [e] at he
    exact (GeminiRecoverCompCoinc.act_gt_self_of_crit_le (word z' c) h).ne he
  · intro h
    rw [← proj_cp z z' c]
    exact proj_mono z z' h

theorem proj_test (z : Self ho) (z' : Self ho') (u v : Code) (x : O) :
    val z' u v ≤ proj z z' x ↔ val z u v ≤ x := by
  rw [val_le,val_le,← proj_act,proj_crit]

theorem proj_comp (z : Self ho) (z' : Self ho') (z'' : Self ho'') (x : O) :
    proj z' z'' (proj z z' x) = proj z z'' x := by
  refine le_antisymm (proj_le z' z'' (fun u v h => ?_)) (proj_le z z'' (fun u v h => ?_))
  · exact proj_above z z'' ((proj_test z z' u v x).mp h)
  · exact proj_above z' z'' (proj_above z z' h)

theorem proj_val (z : Self ho) (z' : Self ho') (a b : Code) :
    proj z z' (val z a b) = val z' a b :=
  le_antisymm
    (proj_le z z' (fun u v h =>
      le_of_not_gt (fun bad => h.not_gt ((val_lt_iff z z' a b u v).mpr bad))))
    (proj_above z z' le_rfl)

theorem proj_lt (z : Self ho) (z' : Self ho') (x y : O) :
    proj z z' x < proj z z' y ↔ Split z x y := by
  constructor
  · intro h
    by_contra bad
    apply h.not_ge
    apply proj_le z z'
    intro u v p
    apply proj_above z z'
    apply (val_le z u v x).mpr
    exact le_of_not_gt fun k => bad ⟨u,v,k,(val_le z u v y).mp p⟩
  · rintro ⟨u,v,l,r⟩
    have hi := (proj_test z z' u v y).mpr ((val_le _ _ _ _).mpr r)
    exact lt_of_lt_of_le (lt_of_not_ge fun h =>
      l.not_ge ((val_le _ _ _ _).mp ((proj_test z z' u v x).mp h))) hi

#print axioms proj_act
#print axioms proj_cp
#print axioms proj_comp
#print axioms proj_val
#print axioms proj_lt
end LogicUnity.CrossRepo.CodexRecoverProjection
