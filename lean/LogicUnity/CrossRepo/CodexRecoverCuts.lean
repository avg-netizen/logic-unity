import LogicUnity.CrossRepo.CodexRecoverPairs
import LogicUnity.CrossRepo.DotRecoverFullActualLowerAge

/-!
# Transferring all weak comparisons from critical lower bounds

Close under the bounds of the form `pre u (crit v)`. Its comparison with an upper critical
bound therefore transfers, even if its value itself is unnamed. Take the
least *strict* upper bounds of these values in the target. These solve
the original weak constraints in the lower action. All tests of movement
by any word are preserved exactly.
-/

namespace LogicUnity.CrossRepo.CodexRecoverCuts

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open GeminiRecoverKappaShiftCoinc CodexRecoverOrdinal CodexRecoverPairs
open DotRecoverFullOreActual DotRecoverFullActualThreshold DotRecoverFullActualLowerAge
open DotRecoverFullThresholdMonoid DotRecoverFullGapQuotient
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
variable {ι : Type*}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o
local notation "O'" => Set.Iio o'

noncomputable abbrev low (z : Self ho) := lowerImage (actual z)
noncomputable abbrev val (z : Self ho) (u v : Code) := pre (actual z) u (cp z v)

theorem low_comp (z : Self ho) (a b : Code) (x : O) :
    low z (.comp a b) x = low z a (low z b x) :=
  lower_comp (actual z) Code.comp (fun _ _ _ => (Cmp).act_comp _ _ _) _ _ _

theorem point_comp (z : Self ho) (a b : Code) (x : O) :
    atPoint z (.comp a b) x = atPoint z a (atPoint z b x) := (Cmp).act_comp _ _ _

theorem cp_app (z : Self ho) (a b : Code) :
    cp z (.app a b) = atPoint z a (cp z b) := (Alg).crit_app _ _

theorem val_le (z : Self ho) (u v : Code) (x : O) :
    val z u v ≤ x ↔ cp z v ≤ atPoint z u x := pre_iff _ _ _ _

theorem cp_less (z : Self ho) (z' : Self ho') (a b : Code) :
    cp z a < cp z b ↔ cp z' a < cp z' b := by
  unfold cp word
  exact (programs_invariant (levelled z) z (universeLaws ho) z' (universeLaws ho') a b).2

theorem val_le_named (z : Self ho) (z' : Self ho') (u v t : Code) :
    val z u v ≤ cp z t ↔ val z' u v ≤ cp z' t := by
  have p := cp_less z z' (.app u t) v
  rw [val_le z,val_le z',← cp_app z,← cp_app z']
  exact not_lt.symm.trans ((not_congr p).trans not_lt)

theorem val_step (z : Self ho) (u v a b : Code) :
    val z (.comp (.app a u) b) (.app a v) =
      pre (actual z) b (atPoint z a (val z u v)) := by
  have h (x : O) : val z (.comp (.app a u) b) (.app a v) ≤ x ↔
      pre (actual z) b (atPoint z a (val z u v)) ≤ x := by
    rw [val_le,cp_app,point_comp,pre_iff]
    have t : atPoint z a (val z u v) = pre (actual z) (.app a u) (atPoint z a (cp z v)) :=
      actual_transports z a u (cp z v)
    rw [t,pre_iff]
    rfl
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem bounded (z : Self ho) (z' : Self ho') (x : O) :
    ∃ y : O', ∀ u v, val z u v ≤ x → val z' u v < y := by
  obtain ⟨m,hm⟩ := orbit_cofinal z x
  let t := rightIter .gen m
  have e : cp z t = kappa Alg z m := crit_eval_rightIter Cmp z .gen m
  let b := cp z' t
  refine ⟨⟨succ b.val, ho'.succ_lt b.prop⟩, fun u v p => ?_⟩
  have h : val z' u v ≤ b := (val_le_named z z' u v t).mp (p.trans (hm.trans_eq e.symm).le)
  exact h.trans_lt (lt_succ b.val)

theorem cut (z : Self ho) (z' : Self ho') (x : O) :
    ∃ y : O', (∀ u v, val z u v ≤ x → val z' u v < y) ∧
      ∀ t : O', t < y → ∃ u v, val z u v ≤ x ∧ t ≤ val z' u v := by
  let B := {y : O' | ∀ u v, val z u v ≤ x → val z' u v < y}
  have h : B.Nonempty := bounded z z' x
  refine ⟨WellFounded.min wellFounded_lt B h, WellFounded.min_mem wellFounded_lt B h, ?_⟩
  intro t ht
  by_contra! he
  exact ht.not_ge (WellFounded.min_le wellFounded_lt (s := B) he)

theorem low_moves (z : Self ho) (a : Code) {x : O} (h : cp z a < x) :
    x < low z a x := by
  by_contra! hx
  have below := (lower_spec (actual z) a x x).mp hx
  have hκ (n : ℕ) : kappa Alg (word z a) n < x := by
    induction n with
    | zero => exact h
    | succ n ih => exact below _ ih
  obtain ⟨m,hm⟩ := orbit_cofinal (word z a) x
  exact hm.not_ge (hκ m).le

theorem low_fix_iff (z : Self ho) (a : Code) (x : O) :
    low z a x = x ↔ x ≤ cp z a :=
  ⟨fun e => le_of_not_gt (fun h => (low_moves z a h).ne' e),
    DotRecoverFullActualLowerTransport.lower_fixed_below z a x⟩


/-- The least strict upper bound of the transported lower bounds.
The map is global and does not depend on a finite observation. -/
noncomputable def project (z : Self ho) (z' : Self ho') (x : O) : O' :=
  Classical.choose (cut z z' x)

theorem project_above (z : Self ho) (z' : Self ho') {u v : Code} {x : O}
    (h : val z u v ≤ x) : val z' u v < project z z' x :=
  (Classical.choose_spec (cut z z' x)).1 _ _ h

theorem project_cofinal (z : Self ho) (z' : Self ho') {t : O'} {x : O}
    (h : t < project z z' x) : ∃ u v, val z u v ≤ x ∧ t ≤ val z' u v :=
  (Classical.choose_spec (cut z z' x)).2 _ h

theorem project_mono (z : Self ho) (z' : Self ho') : Monotone (project z z') := by
  intro x y h
  apply le_of_not_gt
  intro bad
  obtain ⟨u,v,p,l⟩ := project_cofinal z z' bad
  exact (project_above z z' (p.trans h)).not_ge l

theorem project_cmp (z : Self ho) (z' : Self ho') {a b : Code} {x y : O}
    (h : atPoint z a x ≤ atPoint z b y) :
    low z' a (project z z' x) ≤ low z' b (project z z' y) := by
  apply (lower_spec _ _ _ _).mpr
  intro t ht
  obtain ⟨u,v,p,l⟩ := project_cofinal z z' ht
  have ps : val z (.comp (.app a u) b) (.app a v) ≤ y := by
    rw [val_step,pre_iff]
    exact (((actual z).strict a).monotone p).trans h
  have hs := project_above z z' ps
  rw [val_step] at hs
  have ge := (pre_iff (actual z') b (atPoint z' a (val z' u v)) _).mp le_rfl
  apply ((((actual z').strict a).monotone l).trans ge).trans_lt
  exact (lower_spec _ _ _ _).mp le_rfl _ hs

theorem project_act (z : Self ho) (z' : Self ho') (a : Code) (x : O) :
    project z z' (atPoint z a x) = low z' a (project z z' x) := by
  have he : atPoint z .gen (atPoint z a x) = atPoint z (.comp .gen a) x :=
    (point_comp z _ _ _).symm
  have h := le_antisymm (project_cmp z z' he.le) (project_cmp z z' he.ge)
  rw [low_comp] at h
  exact (lower_strict _ _).injective h

theorem project_crit (z : Self ho) (z' : Self ho') (c : Code) (x : O) :
    cp z c ≤ x ↔ cp z' c < project z z' x := by
  constructor
  · intro hx
    have e (g : Self ho) : val g .gen (.app .gen c) = cp g c := by
      rw [val,cp_app]
      exact pre_act _ _ _
    have e' : val z' .gen (.app .gen c) = cp z' c := by
      rw [val,cp_app]
      exact pre_act _ _ _
    rw [← e']
    exact project_above z z' ((e z).trans_le hx)
  · intro h
    by_contra! bad
    have e : atPoint z c x = x := (Alg).crit_fix _ _ bad
    have he := project_act z z' c x
    rw [e] at he
    exact (low_moves _ _ h).ne he

theorem weak_tuple (z : Self ho) (z' : Self ho') (x : ι → O) :
    ∃ y : ι → O',
      (∀ a b i j, atPoint z a (x i) ≤ atPoint z b (x j) →
         low z' a (y i) ≤ low z' b (y j)) ∧
      (∀ a c i, cp z c ≤ atPoint z a (x i) ↔ cp z' c < low z' a (y i)) := by
  refine ⟨project z z' ∘ x, fun _ _ _ _ => project_cmp z z', fun a c i => ?_⟩
  rw [project_crit z z' c, project_act]
  rfl

#print axioms val_step
#print axioms project_act
#print axioms project_crit
#print axioms weak_tuple

/-- The family of lower bounds is transported exactly. This includes
arbitrary strings of weak inverse thresholds and forward applications. -/
theorem project_val (z : Self ho) (z' : Self ho') (u v : Code) (x : O) :
    val z u v ≤ x ↔ val z' u v < project z z' x := by
  rw [val_le z,project_crit z z' v,project_act]
  exact (not_iff_not.mp (by
    rw [not_lt,not_lt]
    exact lower_iff _ _ _ _))

theorem val_lt_transfer (z : Self ho) (z' : Self ho') {a b c d : Code}
    (h : val z a b < val z c d) : val z' a b < val z' c d := by
  have lo := project_above z z' (u := a) (v := b) le_rfl
  have hi := le_of_not_gt (fun h' => h.not_ge ((project_val z z' c d _).mpr h'))
  exact lo.trans_le hi

theorem val_lt_iff (z : Self ho) (z' : Self ho') (a b c d : Code) :
    val z a b < val z c d ↔ val z' a b < val z' c d :=
  ⟨val_lt_transfer z z', val_lt_transfer z' z⟩

/-- Exact criterion for two points to remain distinct in the projection. -/
theorem project_lt_iff (z : Self ho) (z' : Self ho') (x y : O) :
    project z z' x < project z z' y ↔ ∃ u v, atPoint z u x < cp z v ∧ cp z v ≤ atPoint z u y := by
  constructor
  · intro h
    obtain ⟨u,v,p,l⟩ := project_cofinal z z' h
    refine ⟨u,v,?_,(val_le _ _ _ _).mp p⟩
    exact lt_of_not_ge fun b => (project_above z z' ((val_le _ _ _ _).mpr b)).not_ge l
  · rintro ⟨u,v,l,r⟩
    have hi := (project_val z z' u v y).mp ((val_le _ _ _ _).mpr r)
    refine lt_of_le_of_lt (le_of_not_gt (fun h => ?_)) hi
    exact l.not_ge ((val_le _ _ _ _).mp ((project_val z z' u v x).mpr h))

#print axioms project_val
#print axioms val_lt_iff
#print axioms project_lt_iff
end LogicUnity.CrossRepo.CodexRecoverCuts
