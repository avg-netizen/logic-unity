import LogicUnity.CrossRepo.ImageCoreCrossingCrest

/-!
# Monotone terminal information between unit losses without a crossing restriction
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open ImageCoreFirstCrossingCanonicalZoneAndWideLimit
open ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection
open ImageCoreCrestTowerRestart ImageCoreIteratedCrestRestart
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r s t u v w x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h : Ω → Ω}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "T" => stepUp reg D
local notation "P" => posNext T

theorem LossLimit.cut_after (L0 : LossLimit reg d) (s : Cut r) (v : D < r) (m : r < d) : Cut d := by
  rintro xs n h j ⟨x,i,a⟩ y k
  obtain ⟨b,u,g,w⟩ := L0 _ (max_lt m a)
  obtain ⟨l,t⟩ := max_lt_iff.mp u
  exact (w.cut_above reg s v l.le h j ⟨_,i,t⟩ _ k).trans g

theorem cut_interval {v : Ω} (C : Cut v) (K : Reach v y)
    (vx : v ≤ x) (xy : x ≤ y) (a : ∀ t ∈ xs, t < v) :
    Fact (xs ++ [y]) l ↔ Fact (xs ++ [x]) l := by
  have s : ∀ t ∈ xs.toFinset, t < v :=
    fun _ j => a _ (List.mem_toFinset.mp j)
  have e := (C.low_type s K K.1 le_rfl).trans (C.low_type s K vx xy).symm
  have m := congrFun (congrFun e xs) l
  simpa [TerminalType] using m

theorem EventuallyBelow.recurs (h : EventuallyBelow d) (L0 : LossLimit reg d)
    (m : Fact (xs ++ [d]) l) : Recurs d xs l := by
  intro A v
  obtain ⟨b,g,t⟩ := h xs.toFinset (fun _ j => before_last m _ (List.mem_toFinset.mp j))
  let G := insert b A
  have n : G.Nonempty := Finset.insert_nonempty _ _
  have w : G.max' n < d :=
    (Finset.mem_insert.mp (G.max'_mem n)).elim (fun e => e.trans_lt g) (v _)
  obtain ⟨p,u,r,_⟩ := L0 _ w
  refine ⟨p,r,fun _ i => (G.le_max' _ (Finset.mem_insert_of_mem i)).trans_lt u,?_⟩
  exact (t _ ((G.le_max' _ (Finset.mem_insert_self ..)).trans_lt u) r xs l
    ⟨fun _ i => List.mem_toFinset.mpr i,m⟩).2

def StableLimits (r d : Ω) : Prop :=
  ∀ e, r < e → e ≤ d → LossLimit reg e → EventuallyBelow e

/-- For a terminal prefix below a loss, signs cannot change from
false to true before the first failure of eventual descent. -/
theorem UnitLoss.decrease (U : UnitLoss reg T r) (C : Cut r) (l : D < r)
    (E : StableLimits reg r d) (rx : r ≤ x) (xy : x ≤ y) (yd : y ≤ d)
    (lo : ∀ t ∈ xs, t < r) (h : Fact (xs ++ [y]) n) : Fact (xs ++ [x]) n := by
  induction y using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h y ih =>
    rcases xy.eq_or_lt with e|e
    · rwa [e]
    obtain ⟨b,rb,by',N,G,J⟩ := U.last_interval reg (rx.trans xy)
    rcases by'.lt_or_eq with i|rfl
    · obtain ⟨w,k⟩ := J i
      have m : Cut b := k.cut_after reg C l w
      have v := k.upgrade reg m (E _ w (i.le.trans yd) k) i.le
        (ImageCoreCrestNextLoss.local_of_no_unitLoss reg (fun p a g =>
          Classical.byContradiction (N p a g)))
      have f (z) (j : z ∈ xs) := (lo _ j).trans_le rb
      rcases lt_or_ge x b with a|a
      · exact ih b i a.le (i.le.trans yd) ((cut_interval m v le_rfl i.le f).mp h)
      exact (cut_interval m v a xy f).mp h
    by_cases t : ∃ a, a ⋖ b
    · obtain ⟨a,t⟩ := t
      have xa : x ≤ a := le_of_not_gt fun g => t.2 g e
      obtain ⟨z,i,j,u⟩ := G _ (rx.trans xa) t.1
      have ca : Cut a := by
        have f : z = a := le_antisymm (le_of_not_gt fun k => t.2 k j) i
        subst z
        intro zs m
        exact u.cut_above reg C l (rx.trans xa)
      have cb : Cut b := by
        have f : z = a := le_antisymm (le_of_not_gt fun k => t.2 k j) i
        subst z
        have p := (u.step reg)
        have eq : stepUp reg a = b := le_antisymm (le_of_not_gt ((cov_step reg a).2 t.1))
          (le_of_not_gt (t.2 (cov_step reg a).1))
        rw [eq] at p
        intro zs m
        exact p.cut_above reg C l (rx.trans xy)
      have p (z) (m : a ≤ z) (w : z ≤ b) : Cut z := by
        rcases m.eq_or_lt with rfl|m
        · exact ca
        rw [w.eq_or_lt.resolve_right (t.2 m)]
        exact cb
      exact ih _ t.1 xa (t.1.le.trans yd)
        (descend_cuts reg p t.1.le le_rfl (fun _ j => (lo _ j).trans_le (rx.trans xa)) h)
    have L : LossLimit reg b := by
      intro a i
      rcases lt_or_ge a r with j|j
      · exact ⟨_,j,rx.trans_lt e,U⟩
      obtain ⟨c,k,g,v⟩ := G a j i
      have m := cov_step reg c
      have u := (le_of_not_gt (m.2 g)).lt_of_ne fun w => t ⟨c,w ▸ m⟩
      exact ⟨_,k.trans_lt m.1,u,v.step reg⟩
    obtain ⟨a,i,j,m⟩ := ((E _ (rx.trans_lt e) yd L).recurs reg L h).above e
    exact ih a i j.le (i.le.trans yd) m

#print axioms LossLimit.cut_after
#print axioms cut_interval
#print axioms EventuallyBelow.recurs
#print axioms UnitLoss.decrease

end LogicUnity.CrossRepo.ImageCoreCofinalLift
