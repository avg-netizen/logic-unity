import LogicUnity.CrossRepo.ImageCoreFirstCrossingRoofDichotomyAndUnconditionalReflection

/-!
# Finite protection below the first crossing roof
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

/-- No earlier roof of a triple from the interval crosses the cut. -/
def ClearBelow (r d z : Ω) : Prop :=
  ∀ a c w, r ≤ a → a < d → d ≤ w → w < z → ¬ Fact [a,c,w] 1

structure CrossingZone (r b q d : Ω) : Prop where
  cross : FirstLossCrossing reg r d
  lower : LossBoundary reg r b
  reach : Reach b q
  loss : UnitLoss reg T q
  end_eq : d = crest reg q

namespace CrossingZone

variable (J : CrossingZone reg r b q d)
include J

theorem base_le : b ≤ q := J.reach.1

theorem right_lt : q < d := (lt_crest reg q).trans_eq J.end_eq.symm

theorem base_lt : b < d := (J.base_le reg).trans_lt (J.right_lt reg)

theorem left_lt : r < q := J.lower.start.trans_le (J.base_le reg)

theorem cut : Cut d := J.cross.supply.cut reg J.cross.first J.cross.past

theorem quiet (hq : q ≤ x) (hd : x < d) : ¬ Active x := by
  obtain ⟨n,k⟩ := before_crest (hd.trans_eq J.end_eq)
  obtain ⟨m,_,rfl⟩ := run_member hq k
  exact (J.loss.steps reg m).inactive reg
    ((J.cross.first.lt.trans (J.left_lt reg)).trans_le (run_ge reg _ _))

theorem proper_lt (h : Fact (xs ++ [y]) l) (len : l < xs.length) (high : y < d) :
    ∀ a ∈ xs, a < q := by
  have v : l+2 ≤ (xs ++ [y]).length := by simp;omega
  have t := pivot_triple h v (c := y) List.getLast?_concat
  rw [List.getElem_append_left (by omega),List.getElem_append_left len] at t
  have e : xs[0] < q := lt_of_not_ge fun u =>
    J.quiet reg u ((before_last h _ (List.getElem_mem _)).trans high) (Pin.active ⟨_,t⟩)
  have s := J.loss.cut_above reg J.cross.first.right J.cross.first.lt (J.left_lt reg).le
    h v ⟨_,List.mem_append_left _ (List.getElem_mem _),e⟩
  rwa [List.dropLast_concat] at s

/-- The supports are bounded by q, even if the requested roof is far above d.
Each missing incoming triple is replaced by a direct pin from the lower boundary. -/
theorem protect (C : ClearBelow r d z) (k : t ≤ q) :
    ∃ A : Finset Ω, (∀ a ∈ A, a ≤ q) ∧
      ∀ f, PosCopy b A f → f b = b → (∀ a ∈ A, f a < z) → f t < d := by
  classical
  induction t using (show WellFounded ((· < ·) : Ω → Ω → Prop) from wellFounded_lt).induction with
  | h t ih =>
    rcases lt_trichotomy t b with l|l|l
    · refine ⟨{t},by simpa,?_⟩
      exact fun f h _ _ => (h.2.1 _ (Finset.mem_singleton_self _) l).trans_lt
        (l.trans (J.base_lt reg))
    · subst t
      exact ⟨∅,by simp,fun _ _ e _ => e.trans_lt (J.base_lt reg)⟩
    by_cases m : ∃ a c, b ≤ a ∧ Fact [a,c,t] 1
    · obtain ⟨a,c,j,V⟩ := m
      obtain ⟨ac,ct⟩ := triple_shape V
      obtain ⟨G,o,M⟩ := ih a (ac.trans ct) ((ac.trans ct).le.trans k)
      let A := insert b (insert a (insert c (insert t G)))
      have sub : G ⊆ A := fun _ i => by simp [A,i]
      refine ⟨A,?_,?_⟩
      · intro x i
        simp only [A,Finset.mem_insert] at i
        rcases i with rfl|rfl|rfl|rfl|i
        exacts [J.base_le reg,(ac.trans ct).le.trans k,ct.le.trans k,k,o _ i]
      intro f h e w
      have p := M f (posCopy_mono_subset h sub) e (fun _ i => w _ (sub i))
      have n : b ≤ f a := e.ge.trans (j.eq_or_lt.elim (fun v => (congrArg f v).le)
        (fun v => (h.1 _ (by simp [A]) _ (by simp [A]) v).le))
      have Y : Fact [f a,f c,f t] 1 := h.2.2 [a,c,t] 1 (by simp [A]) V
      exact lt_of_not_ge fun g => C _ _ _ (J.lower.start.le.trans n) p g (w t (by simp [A])) Y
    push Not at m
    have p := Cut.pin_of_empty_top reg (J.lower.cut reg) l (J.reach.trim l.le k) m
    have h := k.lt_of_ne fun e => by
      subst t
      exact J.loss ((p.cover reg).2.mono (J.lower.step_bound reg) J.reach.1 le_rfl)
    have s := cov_step reg t
    refine ⟨{b,t,stepUp reg t},?_,?_⟩
    · intro x i
      simp only [Finset.mem_insert,Finset.mem_singleton] at i
      rcases i with rfl|rfl|rfl
      exacts [J.base_le reg,k,le_of_not_gt (s.2 h)]
    intro f g e _
    have V : Fact [f b,f t,f (stepUp reg t)] 1 :=
      g.2.2 [b,t,stepUp reg t] 1 (by simp) (p.at_succ s)
    exact J.cut reg V (by simp) ⟨_,by simp,e.trans_lt (J.base_lt reg)⟩ _ (by simp)

end CrossingZone

#print axioms CrossingZone.quiet
#print axioms CrossingZone.proper_lt
#print axioms CrossingZone.protect

end LogicUnity.CrossRepo.ImageCoreCofinalLift
