import LogicUnity.CrossRepo.JointPinsClosureRestart

/-!
# A local obstruction at a least top

A strict stage-one gap implies a motion in the closed initial segment
through a least top `t`. The two points have `t` as their first level.
This implication needs no supply of full charts. At the first such level
the left endpoint of the interval reaches the level, and every earlier
point can also be fixed in the motion.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

def BoundaryMotion (z t : Ω) : Prop :=
  ∃ a p q, t ⋖ a ∧ EndAt p t ∧ Motion z a p q

theorem endAt_of_le (l : Level t) (b : p ≤ t) :
    ∃ u, EndAt p u ∧ u ≤ t := by
  obtain ⟨u,⟨i,j⟩,k⟩ := (@wellFounded_lt Ω _ _).has_min
    {u | p ≤ u ∧ Level u} ⟨t,b,l⟩
  have s : EndAt p u := ⟨i,j,fun a g w => le_of_not_gt (k _ ⟨w,g⟩)⟩
  exact ⟨_,s,s.2.2 _ l b⟩

theorem motion_at_successor (e : Motion (o) b p q) (u : EndAt p t)
    (h : t < b) (w : t ⋖ a) : Motion (o) a p q := by
  classical
  have l := e.end_lt u
  refine ⟨e.1,unfold_E.mpr ⟨trip_shape e.lo e.1.le (l.trans w.lt),?_⟩⟩
  intro F low
  have A : ∀ z ∈ insert t F, z ≤ t := fun z m =>
    (Finset.mem_insert.mp m).elim Eq.le (fun i => w.le_of_lt (low z i))
  obtain ⟨g,G,Z,Q,T⟩ := e.fixed hreg u h (F:=insert t F)
    (fun _ j => (A _ j).trans_lt h)
  have B : F ⊆ insert t F := Finset.subset_insert _ _
  have R := G.restrict B
  refine ⟨g,R.mono,R.fix,?_,?_,R.keep⟩
  · intro i j m
    interval_cases i
    exacts [Z,Q,(lt_irrefl a (low _ m)).elim]
  intro r j
  rcases (A r (B j)).eq_or_lt with rfl|k
  · exact T.trans_lt w.lt
  exact (G.mono _ (B j) t (by simp) k).trans (T.trans_lt w.lt)

theorem boundary_of_mixed (l : Level t) (e : E n x y) (roof : t < y n)
    {i : ℕ} (v : i < n) (b : x i ≤ t) (moved : x i < y i) :
    ∃ u ≤ t, BoundaryMotion (o) u := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u,U,R⟩ := endAt_of_le l b
  obtain ⟨a,w⟩ := exists_covBy_of_noMaxOrder u
  have M := descend hreg e (JointPinsCoreHardWalls.reach_refl _) v
    (e.shape.right _ _ v le_rfl) moved
  exact ⟨u,R,a,x i,y i,w,U,motion_at_successor hreg M U (R.trans_lt roof) w⟩

theorem fixedThrough_of_no_boundary (l : Level t)
    (h : ∀ u ≤ t, ¬BoundaryMotion (o) u) (c : Ω) : FixedThrough t c := by
  intro n x y e r _ i v b
  refine (e.shape.le _ v.le).eq_or_lt.resolve_right ?_
  intro k
  obtain ⟨u,d,g⟩ := boundary_of_mixed hreg l e r v b k
  exact h _ d g

theorem age_over_level (l : Level t) (k : FixedThrough t c)
    (e : Age p a c) (b : t < a) (d : q ≤ t) : Age q a c := by
  have g := restart_prefix l k e le_rfl (s:=1) le_rfl b
    (by intro i v; interval_cases i; rfl) (z:=fun _ => q)
    (by omega) (fun _ _ => d)
  exact g.congr (fun i v => by interval_cases i <;> rfl)
    (fun i v => by interval_cases i <;> rfl)

theorem stageOne_eq_coreLimit_of_no_boundary
    (h : ∀ t, ¬BoundaryMotion (o) t) : S = C := by
  apply (stageOne_eq_coreLimit_iff_forall_E1 hreg).mpr
  intro p hp
  obtain ⟨t,U⟩ := endpoint hreg hp
  exact age_over_level U.2.1 (fixedThrough_of_no_boundary hreg U.2.1 (fun t _ => h t) _)
    (stageOne_E1_coreLimit_bot hreg) (U.below hreg) U.1

theorem boundary_in_gap (gap : S < C) :
    ∃ t < S, BoundaryMotion (o) t ∧ ∀ u < t, ¬BoundaryMotion (o) u := by
  have ex : ∃ t, BoundaryMotion (o) t := by
    by_contra! k
    exact gap.ne (stageOne_eq_coreLimit_of_no_boundary hreg k)
  obtain ⟨t,v,r⟩ := (@wellFounded_lt Ω _ _).has_min {z | BoundaryMotion (o) z} ex
  refine ⟨t,?_,v,fun u l m => r u m l⟩
  obtain ⟨_,_,_,_,U,_⟩ := v
  exact U.below hreg

theorem chains_in_gap (gap : S < C) :
    ∃ t p q, t < S ∧ EndAt p t ∧ q < t ∧ Motion (o) t p q ∧
      ∀ n, Chain (o) t n p := by
  obtain ⟨t,l,⟨a,p,q,w,U,M⟩,_⟩ := boundary_in_gap hreg gap
  exact ⟨t,p,q,l,U,M.end_lt U,M.at_end hreg U w.lt,M.long hreg U w.lt⟩

theorem level_bottom : Level (o) :=
  ⟨0,∅,⟨fun _ => o,⟨by intro i j ij; omega,by simp⟩,rfl⟩,fun w _ => botElem_le hreg _⟩

theorem first_point (U : EndAt p t) (h : o < p) :
    ∃ b ≤ p, o < b ∧ EndAt b t ∧ ∀ r < b, ∃ u < b, r ≤ u ∧ Level u := by
  obtain ⟨b,V,L⟩ := (@wellFounded_lt Ω _ _).has_min {z | EndAt z t} ⟨p,U⟩
  refine ⟨b,le_of_not_gt (L p U),?_,V,?_⟩
  · rcases (botElem_le hreg b).eq_or_lt with rfl|v
    · exact ((h.trans_le U.1).not_ge (V.2.2 _ (level_bottom hreg) le_rfl)).elim
    exact v
  intro r rb
  obtain ⟨u,w,z⟩ := endAt_of_le U.2.1 (rb.le.trans V.1)
  refine ⟨u,?_,w.1,w.2.1⟩
  by_contra! v
  exact L r (by rw [← le_antisymm z (V.2.2 _ w.2.1 v)]; exact w) rb

theorem reach_of_ages (h : o < b) (e : b ≤ t) (w : ∀ r < b, Age r b t) :
    Reach b t := by
  classical
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => e⟩,?_⟩
  intro F low
  let T := insert (o) (F.filter (· < b))
  have v : T.Nonempty := ⟨_,Finset.mem_insert_self _ _⟩
  have tb : T.max' v < b :=
    (Finset.mem_insert.mp (T.max'_mem v)).elim (fun i => i.trans_lt h)
      (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨f,G⟩ := E.respond (w _ tb) F low
  refine ⟨f,G.mono,?_,fun _ _ j => (lt_irrefl t (low _ j)).elim,G.bound,G.keep⟩
  intro a i r
  have u : a ≤ T.max' v := T.le_max' a (Finset.mem_insert.mpr (.inr
    (Finset.mem_filter.mpr ⟨i,r⟩)))
  rcases u.eq_or_lt with d|d
  · exact (congrArg f d).trans ((G.pin 0 (by decide) (d ▸ i)).trans d.symm)
  exact G.fix a i d

theorem first_boundary (gap : S < C) :
    ∃ b p q t a, o < b ∧ b ≤ p ∧ q < t ∧ t ⋖ a ∧ t < S ∧ EndAt b t ∧
      (∀ r < b, ∃ u < b, r ≤ u ∧ Level u) ∧ Reach b t ∧
      Motion (o) a p q ∧ ∀ r < b, Motion r a p q := by
  obtain ⟨t,l,⟨a,p,q,w,U,M⟩,K⟩ := boundary_in_gap hreg gap
  obtain ⟨b,d,h,V,Y⟩ := first_point hreg U M.lo
  have f (u : Ω) (j : u < b) (L : Level u) (c : Ω) : FixedThrough u c :=
    fixedThrough_of_no_boundary hreg L
      (fun v m => K v ((m.trans_lt j).trans_le V.1)) c
  refine ⟨b,p,q,t,a,h,d,M.end_lt U,w,l,V,Y,reach_of_ages hreg h V.1 ?_,M,?_⟩
  · intro r rb
    obtain ⟨u,j,z,L⟩ := Y _ rb
    exact age_over_level L (f _ j L _) (V.age hreg h) j z
  intro r rb
  obtain ⟨u,j,z,L⟩ := Y _ rb
  have g := restart_prefix L (f _ j L _) M.2 le_rfl (s:=1) (by decide) (j.trans_le d)
    (by intro i v; interval_cases i; rfl) (z:=fun _ => r)
    (by omega) (fun _ _ => z)
  exact ⟨M.1,g.congr (fun i v => by interval_cases i <;> rfl)
    (fun i v => by interval_cases i <;> rfl)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.stageOne_eq_coreLimit_of_no_boundary
#print axioms LogicUnity.CrossRepo.JointPinsClosure.chains_in_gap
#print axioms LogicUnity.CrossRepo.JointPinsClosure.first_boundary

