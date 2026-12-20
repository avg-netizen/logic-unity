import LogicUnity.CrossRepo.JointPinsClosureFixedList

/-!
# Simultaneous restoration below a quiet limit

When all proper low pairs are fixed at the crossing rows, one
can restore every coordinate below the cut in a positive copy
whose high images stay high. We use this in a response fixing a
reached proper pin, where the high bound follows from that pin.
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


variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ}

theorem quiet_copy (L : LimitOfTops q) (Q : Quiet q c) (nz : o < q)
    (G : PosCopy a b F f) (D : ∀ z ∈ F, z < c) (U : q ≤ a) (V : a ≤ c)
    (B : ∀ z ∈ F, q ≤ z → q ≤ f z) :
    PosCopy a q F (resetAt q f) := by
  classical
  let A := insert (o) (F.filter (· < q))
  have m : A.Nonempty := Finset.insert_nonempty _ _
  have u : A.max' m < q := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt nz) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨v,w,_,k,h,t⟩ := L _ u
  have low (z) (j : z ∈ F) (l : z < q) : z ≤ v :=
    (A.le_max' z (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨j,l⟩))).trans k
  refine ⟨reset_order G.mono low (fun _ j g => (h.trans t).trans_le (B _ j g)),
    fun _ _ h => if_pos h,?_,?_⟩
  · intro z j
    by_cases l : z < q
    · exact (show resetAt q f z = z from if_pos l).trans_lt (l.trans_le U)
    exact (show resetAt q f z = f z from if_neg l).trans_lt (G.bound _ j)
  intro n x y e mem
  rcases lt_or_ge (y n) q with r|r
  · exact all_low e r f
  have g : q ≤ x n := le_of_not_gt fun z =>
    r.not_gt (enough_levels L _ _ _ e _ le_rfl z)
  have J := G.keep _ _ _ e mem
  refine keep_with_anchor e mem G.mono g (Q _ _ _ e r (D _ (mem _ le_rfl).2)) J w
    (fun _ j m => (low _ j m).trans_lt h)
    (fun _ j m => t.le.trans (B _ j m)) ?_
  intro s _ l fix large
  have Y := quiet_anchor L Q J ((G.bound _ (mem _ le_rfl).2).le.trans V) s l
    (B _ (mem _ l).1 (large _ le_rfl l)) (fun i j => congrArg f (fix _ j)) w t
  exact Y

include hreg in
theorem StartReach.q_iff (T : StartReach (o) q p t) (e : E n x y)
    (j : i < n) : x i = q ↔ y i = q := by
  constructor
  · intro X
    rcases (X.ge.trans (e.shape.le _ j.le)).eq_or_lt with h|h
    · exact h.symm
    have h' : y i ≤ t := le_of_not_gt fun d =>
      (X.le.trans (T.next.le.trans T.end_le)).not_gt (Level.above T.lvl e j.le d)
    exact (X.le.not_gt (T.above hreg e j h h')).elim
  intro Y
  rcases (e.shape.le _ j.le).eq_or_lt with h|h
  · exact h.trans Y
  have M := descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
    (e.shape.right _ _ j le_rfl) h
  rw [Y] at M
  exact (T.rigid _ _ M).elim

include hreg in
theorem StartReach.low_copy (T : StartReach (o) q p t) (L : LimitOfTops q)
    (Q : Quiet q c) (nz : o < q) (e : E n x y) (j : i < n)
    (u : q < y i) (v : y i ≤ t) (k : y n < c) (l : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ q ≤ f q ∧ f q ≤ t ∧
      PosCopy (x n) q F f := by
  classical
  let A := insert q (insert (y i) F)
  have r : F ⊆ A := fun _ m => by simp [A,m]
  have yy := e.shape.right _ _ j le_rfl
  have d : ∀ z ∈ A, z < y n := by
    intro z h
    simp only [A,Finset.mem_insert] at h
    rcases h with rfl|rfl|h
    exacts [u.trans yy,yy,l _ h]
  obtain ⟨f,H,g⟩ := T.guard hreg e j u v d
  have Z : q ∈ A := by simp [A]
  have Y : y i ∈ A := by simp [A]
  have K : PosCopy (x n) (x 0) A f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have J := quiet_copy hreg L Q nz K (fun _ m => (d _ m).trans k)
    (g.trans (H.bound _ Z).le) ((e.shape.le _ le_rfl).trans k.le) (by
      intro z m h
      rcases h.eq_or_lt with rfl|h
      · exact g
      exact g.trans (H.mono _ Z _ m h).le)
  have D := J.restrict r
  have fq : resetAt q f q = f q := if_neg (lt_irrefl _)
  have g' := (H.mono _ Z _ Y u).trans_eq (H.pin _ j.le Y)
  refine ⟨_,⟨D.mono,?_,?_,D.bound,D.keep⟩,g.trans_eq fq.symm,
    fq.le.trans (g'.le.trans ((e.shape.le _ j.le).trans v)),D⟩
  · intro z h m
    by_cases w : z < q
    · exact if_pos w
    exact (show resetAt q f z = f z from if_neg w).trans (H.fix _ (r h) m)
  intro s m z
  by_cases b : y s < q
  · have J' : s < n := m.lt_of_ne fun h => b.not_ge (u.le.trans (yy.le.trans_eq (congrArg y h.symm)))
    exact (show resetAt q f (y s) = y s from if_pos b).trans
      (Q _ _ _ e (u.le.trans yy.le) k
        _ J' ((e.shape.le _ m).trans_lt b)).symm
  exact (show resetAt q f (y s) = f (y s) from if_neg b).trans (H.pin _ m (r z))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.quiet_copy
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.low_copy
