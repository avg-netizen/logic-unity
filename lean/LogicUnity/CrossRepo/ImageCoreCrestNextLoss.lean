import LogicUnity.CrossRepo.ImageCoreCofinalLiftEmptyRestart
import LogicUnity.CrossRepo.ImageCoreCofinalLiftLimitStage

/-!
# Guard-driven exclusion and forced next unit loss above a unit-loss crest

Above any unit loss `r` (for an arbitrary parameter `a`), the ceiling guard at `r`
prevents any `a`-local compression from pulling a triple starting at or above
`crest reg r` down to `crest reg r`. By well-foundedness of `<`, any failure of
`Local a p w` is witnessed by a `UnitLoss reg a q` in `[p, w)`.

Applying this at `a = stepUp reg D` to the restored pin at `crest reg r` for a
first high cut `s : NextCut D r` shows that:
1. `crest reg r < posNext (stepUp reg D)` (and `stepUp reg (crest reg r) < posNext (stepUp reg D)`),
   ruling out `crest reg r = posNext (stepUp reg D)`.
2. Every triple `Fact [crest reg r, y, z] 1` forces a strictly higher `UnitLoss` and `Cut`
   in `(y, z]` strictly below `posNext (stepUp reg D)`.
3. There is a unique `NextCut (crest reg r) r₁` with `stepUp reg (crest reg r) < r₁ < posNext (stepUp reg D)`,
   and every triple `Fact [crest reg r, y, z] 1` straddles `r₁` (`y < r₁ ≤ z`).
4. In any coherent ultrafilter `U` with `ExactHigh D U`, `crest reg r` starts a new
   component (`Initial reg U (crest reg r)`), no triple `Fact [x, y, z] 1` with
   `crest reg r ≤ x` can keep `stepUp reg z` in the component of `crest reg r`, and
   the forced higher `UnitLoss` launches another infinite sequence of component starts.
-/
namespace LogicUnity.CrossRepo.ImageCoreCrestNextLoss

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut
open ImageCoreCofinalLift

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y w : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}

open Filter
variable {U : Ultrafilter (Ω → Ω)}
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "R" => reachRoot reg
local notation "T" => stepUp reg D
local notation "P" => posNext T

/-- No triple beginning strictly above `r` can have its roof at or below `crest reg r`. -/
theorem no_triple_in_crest (rx : r < x) (zc : z ≤ crest reg r) (t : Fact [x, y, z] 1) : False := by
  have xz := (triple_shape t).1.trans (triple_shape t).2
  obtain ⟨n, k⟩ := before_crest (xz.trans_le zc)
  obtain ⟨_, e⟩ := run_limit reg rx k
  exact no_triple_succ e y z t

/-- Guard-driven exclusion above a unit-loss crest: for any parameter `a`, a unit loss at `r`
prevents any `a`-local compression from pulling a triple starting at or above `crest reg r`
down to `crest reg r`. This strengthens `EmptyBelow.excludes` from parameter `crest reg r`
to the arbitrary parameter `a`. -/
theorem crest_not_local (u : UnitLoss reg a r) (h : Fact [x, y, z] 1)
    (rx : crest reg r ≤ x) :
    ¬ Local a (stepUp reg (crest reg r)) (stepUp reg z) := by
  obtain ⟨G, w⟩ := u.guard reg
  obtain ⟨xy, yz⟩ := triple_shape h
  have rx' : r < x := (lt_crest reg r).trans_le rx
  have xz : x < z := xy.trans yz
  let F : Finset Ω := insert x (insert y (insert z G))
  have sG : G ⊆ F := fun _ i => by simp [F, i]
  have low : ∀ t ∈ F, t < stepUp reg z := by
    intro t i
    simp only [F, Finset.mem_insert] at i
    rcases i with rfl | rfl | rfl | i
    · exact xz.trans (cov_step reg z).1
    · exact yz.trans (cov_step reg z).1
    · exact (cov_step reg t).1
    · exact ((w.1 _ i).trans_lt (rx'.trans xz)).trans (cov_step reg z).1
  intro loc
  obtain ⟨f, hf, hb⟩ := loc F low
  have hr : r ≤ f r := w.2.2 f (posCopy_mono_subset hf sG)
  have hfx : r < f x := hr.trans_lt (hf.1 _ (sG w.2.1) _ (by simp [F]) rx')
  have hfz : f z ≤ crest reg r :=
    le_of_not_gt fun e => (cov_step reg (crest reg r)).2 e (hb _ (by simp [F]))
  have hft : Fact [f x, f y, f z] 1 := by
    simpa only [List.map_cons, List.map_nil] using hf.2.2 [x, y, z] 1 (by simp [F]) h
  exact no_triple_in_crest reg hfx hfz hft

/-- If there is no `a`-unit loss in `[p, w)`, then `Local a p w` holds. -/
theorem local_of_no_unitLoss (h : ∀ q, p ≤ q → q < w → Local a q (stepUp reg q)) :
    Local a p w := by
  refine WellFounded.induction (wellFounded_lt (α := Ω))
    (C := fun w => (∀ q, p ≤ q → q < w → Local a q (stepUp reg q)) → Local a p w)
    w (fun w ih h => ?_) h
  intro F low
  rcases F.eq_empty_or_nonempty with rfl | ne
  · exact ⟨id, posCopy_id _ _, by simp⟩
  let m := F.max' ne
  have hm : m < w := low _ (F.max'_mem ne)
  rcases lt_or_ge m p with mp | pm
  · exact ⟨id, posCopy_id _ _, fun t i => (F.le_max' t i).trans_lt mp⟩
  have loc1 : Local a p m := ih m hm (fun q pq qm => h q pq (qm.trans hm))
  have loc2 : Local a m (stepUp reg m) := h m pm hm
  exact (loc1.trans loc2) F (fun t i => (F.le_max' t i).trans_lt (cov_step reg m).1)

/-- Contrapositive: any failure of `Local a p w` is witnessed by a `UnitLoss` in `[p, w)`. -/
theorem exists_unitLoss_of_not_local (h : ¬ Local a p w) :
    ∃ q, p ≤ q ∧ q < w ∧ UnitLoss reg a q := by
  by_contra! hall
  exact h (local_of_no_unitLoss reg (fun q pq qw => of_not_not (hall q pq qw)))

/-- Successor-interval form: any failure of `Local a p (stepUp reg z)` yields a `UnitLoss`
in `[p, z]`. -/
theorem exists_unitLoss_of_not_local_step (h : ¬ Local a p (stepUp reg z)) :
    ∃ q, p ≤ q ∧ q ≤ z ∧ UnitLoss reg a q := by
  obtain ⟨q, pq, qw, uq⟩ := exists_unitLoss_of_not_local reg h
  exact ⟨q, pq, le_of_not_gt fun zq => (cov_step reg z).2 zq qw, uq⟩

/-- Any triple starting at or above `crest reg r` forces another `a`-unit loss in
`[stepUp reg (crest reg r), z]`. -/
theorem exists_next_loss (u : UnitLoss reg a r) (h : Fact [x, y, z] 1)
    (rx : crest reg r ≤ x) :
    ∃ q, stepUp reg (crest reg r) ≤ q ∧ q ≤ z ∧ UnitLoss reg a q :=
  exists_unitLoss_of_not_local_step reg (crest_not_local reg u h rx)

/-- At `a = stepUp reg D` above a cut `r > D`, any triple starting at or above `crest reg r`
forces a strictly higher `UnitLoss` and `Cut` below `P = posNext (stepUp reg D)`. -/
theorem next_loss_cut (u : UnitLoss reg T r) (s : Cut r) (dr : D < r)
    (h : Fact [x, y, z] 1) (rx : crest reg r ≤ x) :
    ∃ q, stepUp reg (crest reg r) ≤ q ∧ q ≤ z ∧ UnitLoss reg T q ∧ Cut q ∧ q < P := by
  obtain ⟨q, cq, qz, uq⟩ := exists_next_loss reg u h rx
  have ccut : Cut (crest reg r) := u.crest_cut reg s dr
  have dlt : D < crest reg r := dr.trans (lt_crest reg r)
  have qcut : Cut q := uq.cut_above reg ccut dlt ((cov_step reg _).1.le.trans cq)
  have qp : q < P := uq.bound reg (after_D_countable reg)
  exact ⟨q, cq, qz, uq, qcut, qp⟩

/-- For a triple starting at `crest reg r` itself, the forced `UnitLoss` and `Cut` `q`
lies strictly above the middle label `y` and at most the roof `z`. -/
theorem next_loss_past_pin (u : UnitLoss reg T r) (s : Cut r) (dr : D < r)
    (h : Fact [crest reg r, y, z] 1) :
    ∃ q, y < q ∧ q ≤ z ∧ UnitLoss reg T q ∧ Cut q ∧ q < P := by
  obtain ⟨q, cq, qz, uq, qcut, qp⟩ := next_loss_cut reg u s dr h le_rfl
  have c_lt_q : crest reg r < q := (cov_step reg _).1.trans_le cq
  have yq : y < q := qcut h (by simp) ⟨crest reg r, by simp, c_lt_q⟩ y (by simp)
  exact ⟨q, yq, qz, uq, qcut, qp⟩

/-- Uniqueness of `NextCut d`. -/
theorem nextCut_unique (s₁ : NextCut d x) (s₂ : NextCut d y) : x = y :=
  le_antisymm (s₁.least y s₂.lt s₂.right) (s₂.least x s₁.lt s₁.right)

/-- For a first high cut `s : NextCut D r` with a unit loss `u : UnitLoss reg T r`,
the crest `crest reg r` and its successor `stepUp reg (crest reg r)` lie strictly below `P`. -/
theorem crest_lt_posNext (u : UnitLoss reg T r) (s : NextCut D r) :
    crest reg r < P ∧ stepUp reg (crest reg r) < P := by
  obtain ⟨z, hz⟩ := (u.restored reg s).2
  obtain ⟨q, cq, _, _, _, qp⟩ := next_loss_cut reg u s.right s.lt hz le_rfl
  have sp : stepUp reg (crest reg r) < P := cq.trans_lt qp
  exact ⟨(cov_step reg _).1.trans sp, sp⟩

/-- Straddling theorem at the first unit-loss crest: for `s : NextCut D r` and
`u : UnitLoss reg T r`, there is a unique next cut `r₁` above `crest reg r` with
`stepUp reg (crest reg r) < r₁ < P`, and every triple `Fact [crest reg r, y, z] 1`
straddles `r₁` (`y < r₁ ≤ z`). -/
theorem crest_straddle (u : UnitLoss reg T r) (s : NextCut D r) :
    ∃ r₁, stepUp reg (crest reg r) < r₁ ∧ r₁ < P ∧ NextCut (crest reg r) r₁ ∧
      ∀ y z, Fact [crest reg r, y, z] 1 → y < r₁ ∧ r₁ ≤ z := by
  obtain ⟨z₀, hz₀⟩ := (u.restored reg s).2
  obtain ⟨q₀, sq₀, _, _, q₀cut, q₀p⟩ := next_loss_past_pin reg u s.right s.lt hz₀
  have ccut : Cut (crest reg r) := u.crest_cut reg s.right s.lt
  obtain ⟨r₁, r₁q₀, nr₁⟩ := next_cut ccut q₀cut ((cov_step reg _).1.trans sq₀)
  have sr₁ : stepUp reg (crest reg r) < r₁ :=
    nr₁.right hz₀ (by simp) ⟨crest reg r, by simp, nr₁.lt⟩ (stepUp reg (crest reg r)) (by simp)
  have r₁p : r₁ < P := r₁q₀.trans_lt q₀p
  refine ⟨r₁, sr₁, r₁p, nr₁, ?_⟩
  intro y z h
  obtain ⟨q, yq, qz, _, qcut, _⟩ := next_loss_past_pin reg u s.right s.lt h
  have yr₁ : y < r₁ :=
    nr₁.right h (by simp) ⟨crest reg r, by simp, nr₁.lt⟩ y (by simp)
  have c_lt_q : crest reg r < q := (triple_shape h).1.trans yq
  have r₁z : r₁ ≤ z := (nr₁.least q c_lt_q qcut).trans qz
  exact ⟨yr₁, r₁z⟩

/-- In a coherent ultrafilter `U` with `ExactHigh D U`, the crest of any unit loss `r ≥ D`
outside the component of `D` starts a new component. -/
theorem crest_initial (u : UnitLoss reg T r) (h : Coherent D U) (e : ExactHigh D U)
    (dr : D ≤ r) (sep : ¬ SameComponent reg U D r) :
    Initial reg U (crest reg r) := by
  intro b bc t
  obtain ⟨n, bn⟩ := before_crest bc
  have br : b < run reg r (n + 1) := bn.trans_lt (run_cov reg r n).1
  exact u.starts reg h e dr sep n b br
    (t.convex reg h br.le (run_lt_crest reg r (n + 1)).le)

/-- Under the same coherent-limit hypotheses, no triple `Fact [x, y, z] 1` starting at or
above `crest reg r` can keep `stepUp reg z` in the component of `crest reg r`. -/
theorem crest_not_sameComponent (u : UnitLoss reg T r) (h : Coherent D U) (e : ExactHigh D U)
    (dr : D ≤ r) (sep : ¬ SameComponent reg U D r)
    (hf : Fact [x, y, z] 1) (rx : crest reg r ≤ x) :
    ¬ SameComponent reg U (crest reg r) (stepUp reg z) := by
  intro sc
  have ci : Initial reg U (crest reg r) := crest_initial reg u h e dr sep
  have dc : D < crest reg r := dr.trans_lt (lt_crest reg r)
  have cz : crest reg r < stepUp reg z :=
    rx.trans_lt (((triple_shape hf).1.trans (triple_shape hf).2).trans (cov_step reg z).1)
  have loc : Local T (crest reg r) (stepUp reg z) := ci.compress reg h e dc sc cz
  exact crest_not_local reg u hf rx (loc.mono le_rfl (cov_step reg _).1.le le_rfl)

/-- Under the same coherent-limit hypotheses, any triple `Fact [x, y, z] 1` starting at or
above `crest reg r` forces a `UnitLoss` `q ∈ [stepUp reg (crest reg r), z]` below `P`
whose entire finite successor sequence starts new components in `U`. -/
theorem next_loss_starts (u : UnitLoss reg T r) (h : Coherent D U) (e : ExactHigh D U)
    (dr : D ≤ r) (sep : ¬ SameComponent reg U D r)
    (hf : Fact [x, y, z] 1) (rx : crest reg r ≤ x) :
    ∃ q, stepUp reg (crest reg r) ≤ q ∧ q ≤ z ∧ UnitLoss reg T q ∧ Cut q ∧ q < P ∧
      ∀ n, Initial reg U (run reg q (n + 1)) := by
  obtain ⟨q, cq, qz, uq⟩ := exists_next_loss reg u hf rx
  have rq : r ≤ q := (lt_crest reg r).le.trans ((cov_step reg _).1.le.trans cq)
  have dq : D ≤ q := dr.trans rq
  have sepq : ¬ SameComponent reg U D q := fun t => sep (t.convex reg h dr rq)
  exact ⟨q, cq, qz, uq, uq.is_cut reg h dq sepq, uq.bound reg (after_D_countable reg),
    uq.starts reg h e dq sepq⟩

end LogicUnity.CrossRepo.ImageCoreCrestNextLoss

#print axioms LogicUnity.CrossRepo.ImageCoreCrestNextLoss.no_triple_in_crest
#print axioms LogicUnity.CrossRepo.ImageCoreCrestNextLoss.crest_not_local
#print axioms LogicUnity.CrossRepo.ImageCoreCrestNextLoss.local_of_no_unitLoss
#print axioms LogicUnity.CrossRepo.ImageCoreCrestNextLoss.exists_unitLoss_of_not_local
#print axioms LogicUnity.CrossRepo.ImageCoreCrestNextLoss.exists_unitLoss_of_not_local_step
#print axioms LogicUnity.CrossRepo.ImageCoreCrestNextLoss.exists_next_loss
#print axioms LogicUnity.CrossRepo.ImageCoreCrestNextLoss.next_loss_cut
#print axioms LogicUnity.CrossRepo.ImageCoreCrestNextLoss.next_loss_past_pin
#print axioms LogicUnity.CrossRepo.ImageCoreCrestNextLoss.nextCut_unique
#print axioms LogicUnity.CrossRepo.ImageCoreCrestNextLoss.crest_lt_posNext
#print axioms LogicUnity.CrossRepo.ImageCoreCrestNextLoss.crest_straddle
#print axioms LogicUnity.CrossRepo.ImageCoreCrestNextLoss.crest_initial
#print axioms LogicUnity.CrossRepo.ImageCoreCrestNextLoss.crest_not_sameComponent
#print axioms LogicUnity.CrossRepo.ImageCoreCrestNextLoss.next_loss_starts
