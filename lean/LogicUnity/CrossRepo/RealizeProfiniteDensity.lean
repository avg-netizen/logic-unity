import LogicUnity.CrossRepo.RealizeProfiniteLimit
import LogicUnity.CrossRepo.RealizeLimitBaire

/-!
# The union of the stage images and its completion

A nonidentity left translation has closed nowhere dense image. A chain
can have the full profinite colimit while the stage images miss a dense
set of regular points. This occurs even for bounded iteration on slots.
-/

namespace LogicUnity.CrossRepo.RealizeLaverLimit
open Filter Topology LaverDoughertyJech AppDyadicCritical

theorem splits (y : Point) (n : ℕ) :
    ∃ z : Point, z.val n = y.val n ∧ z.val (n+1) ≠ y.val (n+1) := by
  let a := y.val n
  obtain ⟨p,b⟩ := range y n
  let x := word (shiftWord (a-1))
  let z := word (shiftWord (a+2^n-1))
  have l : x.val n = y.val n := numeral_at p b
  have j : x.val (n+1) = y.val n := numeral_at p (by rw [pow_succ];omega)
  by_cases e : x.val (n+1) = y.val (n+1)
  · have w : z.val (n+1) = y.val n + 2^n := numeral_at (by omega) (by rw [pow_succ];omega)
    have := lifts z n
    have := (range z n).2
    have := Nat.two_pow_pos n
    exact ⟨z,by omega,by omega⟩
  · exact ⟨x,l,e⟩

theorem omits_dense {x : Point} (e : x ≠ top) (h : Point → Point)
    (r : ∀ y z n, (h y).val n = (h z).val n ↔ y.val (width x n) = z.val (width x n)) :
    Dense (Set.range h)ᶜ := by
  apply density.mpr
  intro y m
  by_cases b : y ∈ Set.range h
  · obtain ⟨v,rfl⟩ := b
    obtain ⟨n,l,w⟩ := later_flat e m
    obtain ⟨z,s,t⟩ := splits (h v) n
    refine ⟨z,?_,earlier _ _ l s⟩
    rintro ⟨u,rfl⟩
    exact t ((r _ _ _).mpr (by rw [w];exact (r _ _ _).mp s))
  · exact ⟨y,b,rfl⟩

theorem closed_app (x : Point) : IsClosed (Set.range (app x)) :=
  (isCompact_range (show Continuous (app x) from End.continuous (ld x))).isClosed

theorem nowhere_app {x : Point} (e : x ≠ top) : IsNowhereDense (Set.range (app x)) := by
  rw [IsNowhereDense,(closed_app _).closure_eq,interior_eq_empty_iff_dense_compl]
  exact omits_dense e _ (app_eq_iff x)

theorem nowhere_comp {x : Point} (e : x ≠ top) : IsNowhereDense (Set.range (comp x)) := by
  have h : Continuous (comp x) := cont_comp.comp (continuous_const.prodMk continuous_id)
  rw [IsNowhereDense,(isCompact_range h).isClosed.closure_eq,interior_eq_empty_iff_dense_compl]
  exact omits_dense e _ (comp_eq_iff x)

def old (f : ℕ → Point) := ⋃ i, Set.range (Legs f i)

variable {f : ℕ → Point}

theorem old_closure : closure (old f) = {x : Point | app (cutoff f) x = x} := by
  apply Set.Subset.antisymm
  · have c : Continuous (app (cutoff f)) := End.continuous (ld _)
    apply closure_minimal _ (isClosed_eq c continuous_id)
    exact Set.iUnion_subset fun i _ ⟨x,h⟩ => h ▸ through_cutoff f i x
  · intro x a
    have t := legs_tend f x
    rw [show app (cutoff f) x = x from a] at t
    exact mem_closure_of_tendsto t (Eventually.of_forall fun i =>
      Set.mem_iUnion.mpr ⟨i,x,rfl⟩)

theorem old_dense_iff : Dense (old f) ↔ Tendsto f atTop (𝓝 top) := by
  rw [←full_iff]
  constructor
  · intro h
    have b := h gen
    rw [old_closure] at b
    exact (gen_inj _ _).mp (Eq.trans b (top_app gen).symm)
  · intro h x
    rw [old_closure,h]
    exact top_app x

theorem old_finite {k : ℕ} (h : cutoff f = edge k) :
    old f = Set.range (app (edge k)) := by
  apply Set.Subset.antisymm
  · intro x p
    have a := subset_closure p
    rw [old_closure,h] at a
    exact ⟨x,a⟩
  · obtain ⟨i,e⟩ := (eventual_edge f h).exists
    rw [←e]
    exact Set.subset_iUnion (fun i => Set.range (Legs f i)) i

theorem unit_leg_iff (s : ℕ) : infinity f s = top ↔ ∀ i ≥ s, f i = top := by
  constructor
  · intro e i l
    have h (j) (b : s ≤ j) : infinity f j = top := by
      induction j,b using Nat.le_induction with
      | base => exact e
      | succ j _ ih =>
        exact ext _ _ fun n => ((comp_at_top _ _ n).mp (by rw [infinity_cone f j,ih];rfl)).1
    exact ext _ _ fun n => ((comp_at_top _ _ n).mp (by rw [infinity_cone f i,h i l];rfl)).2
  · intro h
    have g : forward f s = fun _ => top := by
      funext i
      apply ext
      intro n
      exact forward_early (fun j b => by rw [h j b];rfl)
    exact tendsto_nhds_unique (all_forward f s) (by rw [g];exact tendsto_const_nhds)

theorem old_gen : gen ∈ old f ↔ ∀ᶠ i in atTop, f i = top := by
  rw [old,Set.mem_iUnion,eventually_atTop]
  refine ⟨?_,fun ⟨i,h⟩ => ⟨i,gen,by rw [Legs,(unit_leg_iff i).mpr h,top_app]⟩⟩
  rintro ⟨i,x,e⟩
  have h : infinity f i = top := ext _ _ (fun n =>
    app_level_of_gen (x:=infinity f i) (y:=x) (congrArg (fun p : Point => p.val n) e))
  exact ⟨i,(unit_leg_iff i).mp h⟩

theorem old_meagre (b : ¬∀ᶠ i in atTop, f i = top) : IsMeagre (old f) :=
  isMeagre_iUnion fun i => (nowhere_app (x:=infinity f i) fun h =>
    b (eventually_atTop.mpr ⟨i,(unit_leg_iff i).mp h⟩)).isMeagre

theorem missing_regular (h : Bounded f) (b : ¬∀ᶠ i in atTop, f i = top) :
    Dense (old f) ∧ Dense {x : Point | Regular x ∧ x ∉ old f} := by
  have v (i) : infinity f i ≠ top :=
    fun e => b (eventually_atTop.mpr ⟨i,(unit_leg_iff i).mp e⟩)
  have r := regular_dense.mp (criterion.mpr ⟨_,v 0,(bounded_iff f).mp h⟩)
  let U (i) := (Set.range (Legs f i))ᶜ ∩ (BoundedAt i)ᶜ
  have o (i) : IsOpen (U i) := (closed_app _).isOpen_compl.inter (bounded_closed _).isOpen_compl
  have d (i) : Dense (U i) := by
    have t : Dense (BoundedAt i)ᶜ := r.mono (by
      intro x l w
      obtain ⟨n,g⟩ := (show Regular x from l) i
      exact g.not_ge (w n))
    exact (omits_dense (v i) _ (app_eq_iff _)).inter_of_isOpen_left t (closed_app _).isOpen_compl
  refine ⟨old_dense_iff.mpr h.vanish,(dense_iInter_of_isOpen o d).mono ?_⟩
  intro x a
  have t := Set.mem_iInter.mp a
  constructor
  · intro k
    by_contra! e
    exact (t k).2 e
  · intro e
    obtain ⟨i,q⟩ := Set.mem_iUnion.mp e
    exact (t i).1 q

end LogicUnity.CrossRepo.RealizeLaverLimit

#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.nowhere_app
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.old_closure
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.old_gen
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.old_meagre
#print axioms LogicUnity.CrossRepo.RealizeLaverLimit.missing_regular
