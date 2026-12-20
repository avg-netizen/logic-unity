import LogicUnity.CrossRepo.JointPinsClosureFailureAfterCut

/-!
# A proper coordinate at the first untested point cannot move

Alignment turns a moved proper pair into an age relation over
the base. At the first untested point this would give a reach;
testing that reach produces an earlier starting point, contrary
to the cofinal lower levels.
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


variable {i : ℕ}

theorem Aligned.age (A : Aligned q t c)
    (e : E n x y) (b : y n < c) (j : i < n)
    (g : q < x i) (v : y i ≤ t) : Age q (x i) (y i) := by
  classical
  have h := e.shape.le _ j.le
  have k := g.trans_le h
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j l w
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact g
  · intro i j l w
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact k
  · intro i j
    interval_cases i
    exacts [le_rfl,h]
  intro F low
  have w := e.shape.right _ _ j le_rfl
  obtain ⟨f,H,V⟩ := A _ _ _ e b i j k v (insert (y i) F) (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [w,(show _ < y i from low _ m).trans w])
  have M : PosCopy (x n) (x 0) (insert (y i) F) f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have z := Finset.subset_insert (y i) F
  have R := M.restrict z
  refine ⟨f,R.mono,fun _ m l => V _ (z m) (show _ < q from l).le,?_,?_,R.keep⟩
  · intro s m d
    interval_cases s
    exacts [V _ (z d) le_rfl,(lt_irrefl (y i) (low _ d)).elim]
  intro u m
  exact (H.mono _ (z m) _ (Finset.mem_insert_self _ _) (low _ m)).trans_eq
    (H.pin _ j.le (Finset.mem_insert_self _ _))

theorem StartReach.net_held (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q c) (nz : o < q)
    (N : LevelNet q d c) (g : q < d) (v : d ≤ t)
    (e : E n x y) (b : y n < c) (j : i < n) (h : x i = d) :
    y i = d := by
  classical
  have A := T.aligned hreg L Q nz
  have k : y i ≤ t :=
    le_of_not_gt fun z => (h.le.trans v).not_gt (Level.above T.lvl e j.le z)
  have R := A.age e b j (g.trans_eq h.symm) k
  rw [h] at R
  have J := e.shape.right _ _ j le_rfl
  have V := T.net_transfer hreg L Q nz N v (J.trans b).le R
  rcases R.le.eq_or_lt with H|H
  · exact H.symm
  let F := ({q,d,y i} : Finset Ω)
  have U : q ∈ F := by simp [F]
  have X : d ∈ F := by simp [F]
  have Y : y i ∈ F := by simp [F]
  obtain ⟨f,W,K⟩ := A _ _ _ e b i j (g.trans H) k F (by
    intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|m
    exacts [g.trans (H.trans J),H.trans J,m.trans_lt J])
  have fd := (W.pin _ j.le Y).trans h
  have M : Reach (f d) (f (y i)) := W.keep _ _ _ V (fun _ _ => ⟨X,Y⟩)
  rw [fd] at M
  exact (N.clear hreg ((K _ U le_rfl).ge.trans_lt (W.mono _ U _ X g))
    ((W.mono _ X _ Y H).trans_eq fd) M).elim

theorem Frontier.no_low_motion (D : Frontier q d t) (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q c) (nz : o < q)
    (e : E n x y) (b : y n < c) (j : i < n)
    (h : d ≤ x n) (m : x i ≤ d) : x i = y i := by
  have A := T.aligned hreg L Q nz
  rcases m.eq_or_lt with k|k
  · exact k.trans (T.net_held hreg L Q nz (D.level_net hreg T A) D.low D.high e b j k).symm
  rcases lt_trichotomy (x i) q with g|g|g
  · exact Q _ _ _ e (D.low.le.trans (h.trans (e.shape.le _ le_rfl))) b _ j g
  · exact g.trans ((T.q_iff hreg e j).mp g).symm
  obtain ⟨a,u,v,_,H⟩ := D.net _ k
  exact T.tested_between hreg A (v.le.trans D.high) H _ _ _ e (v.trans_le h) b
    _ j g u.le

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.net_held
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Frontier.no_low_motion
