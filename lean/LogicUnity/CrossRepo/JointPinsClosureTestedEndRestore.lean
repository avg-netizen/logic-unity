import LogicUnity.CrossRepo.JointPinsClosureTestedEndHold

/-!
# Restoring the tested interval under a shift of the old start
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {s' : Ω}

theorem TestedEndBand.mark (D : TestedEndBand hreg q d a p c t δ b r)
    (e : E n x y) (k : r < y n) (v : y n < δ) (j : i < n)
    (g : d ≤ y i) (l : y i ≤ c) :
    Marked (Response n x y E E) (y n) d d := by
  have U := D.stuck
  have X := U.limit.floor e v j g (l.trans D.band.high)
  have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
    ((U.limit.reach hreg U.lt.le).2.lower X
      ((e.shape.le _ j.le).trans (l.trans D.band.high)))
  exact (W.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_right
    fun ⟨w,N⟩ => D.step.lt.not_ge ((w.le_of_lt k).trans (D.last _ ⟨_,N⟩ l))

theorem TestedEndBand.touch (D : TestedEndBand hreg q d a p c t δ b r)
    (e : E n x y) (v : y n < δ) (k : r < y n) (j : i < n)
    (g : d ≤ x i) (l : x i ≤ r) (h : y i ≤ c) :
    x i = y i ∧ FixThrough d n x y := by
  have M := D.mark hreg e k v j (g.trans (e.shape.le _ j.le)) h
  exact D.hold hreg e k v j g l M

theorem TestedEndBand.floor (D : TestedEndBand hreg q d a p c t δ b r)
    (e : E n x y) (k : r < y n) (v : y n < δ) (j : i < n)
    (g : a ≤ y i) (l : y i ≤ c) : a ≤ x i := by
  have X := D.stuck.limit.floor e v j (D.first.1.le.trans g) (l.trans D.band.high)
  exact le_of_not_gt fun h => h.not_ge (g.trans_eq
    (D.touch hreg e v k j X (h.le.trans (D.le hreg)) l).1.symm)

theorem TestedEndBand.terminal (D : TestedEndBand hreg q d a p c t δ b r)
    (e : E n x y) (k : r < y n) (v : y n ≤ c) (u : x n ≤ r)
    (l : d ≤ x n) (s : r < f (y n)) (z' : f (y n) ≤ c) :
    E n (restoreThrough r f ∘ x) (restoreThrough r f ∘ y) := by
  have B := D.band
  have U := D.stuck
  have t' := v.trans B.high
  have V := t'.trans_lt U.base.bound
  have h (i) (j : i < n) := (e.shape.right _ _ j le_rfl).le.trans v
  have A := D.le hreg
  rcases lt_or_ge (x n) a with x'|x'
  · obtain ⟨b',g,z,C'⟩ := B.first.below _ x'
    have L (i) (j : i < n) : y i < d := by
      by_contra! T
      have X := U.limit.floor e V j T ((h _ j).trans B.high)
      have Y := e.shape.left _ _ j le_rfl
      have Q := (D.touch hreg e V k j X (Y.le.trans u) (h _ j)).2
      exact (z.trans (A.trans_lt k)).not_ge
        (C'.level.blocks (Q.age e (X.trans_lt Y)) g.le)
    have R := (U.limit.reach hreg U.lt.le).2
    have w := D.first.1.trans_le A
    exact restore_terminal e l u k L (R.lower (w.trans k).le t')
      (R.lower (w.trans s).le (z'.trans B.high)) s
      (fun h R => (z.trans (A.trans_lt k)).not_ge (C'.level.blocks (R.param h) g.le))
  have L (i) (j : i < n) : y i < a := by
    by_contra! T
    have X := D.floor hreg e k V j T (h _ j)
    have M := D.mark hreg e k V j (D.first.1.le.trans T) (h _ j)
    have J := B.new_mark hreg U e j X (h _ j) M
    exact (u.trans_lt k).ne ((D.tests _ x' u).pin e k le_rfl J)
  exact restore_terminal e x' u k L (Reach.lower B.top.1 (A.trans_lt k).le v)
    (Reach.lower B.top.1 (A.trans_lt s).le z') s
    (fun g R => k.not_ge ((D.level hreg).blocks (R.param g) u))

theorem TestedEndBand.restore (D : TestedEndBand hreg q d a p c t δ b r)
    (H : PosCopy s' d F f)
    (D0 : d ∈ F) (P : r ∈ F) (fd : r ≤ f d)
    (src : ∀ z ∈ F, z ≤ c) (dst : ∀ z ∈ F, f z ≤ c) :
    PosCopy s' r F (restoreThrough r f) := by
  have B := D.band
  have U := D.stuck
  have l := D.first.1.trans_le (D.le hreg)
  have g := fd.trans_lt (H.mono _ D0 _ P l)
  have h := g.trans (H.bound _ P)
  refine ⟨restore_order H.mono P g.le,fun _ _ z => if_pos z.le,?_,?_⟩
  · intro z m
    rcases le_or_gt z r with u|u
    · exact (show restoreThrough r f z = z from if_pos u).trans_lt (u.trans_lt h)
    exact (show restoreThrough r f z = f z from if_neg u.not_ge).trans_lt (H.bound _ m)
  intro n x y e m
  rcases le_or_gt (y n) r with k|k
  · have Y (i) (j : i ≤ n) : y i ≤ r := j.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans k) (fun z => (e.shape.right _ _ z le_rfl).le.trans k)
    exact e.congr (fun _ j => (show restoreThrough r f _ = _ from
      if_pos ((e.shape.le _ j).trans (Y _ j))).symm)
      (fun _ j => (show restoreThrough r f _ = _ from if_pos (Y _ j)).symm)
  have V := src _ (m _ le_rfl).2
  have v := (V.trans B.high).trans_lt U.base.bound
  by_cases C' : d ≤ x n ∧ x n ≤ r
  · exact D.terminal hreg e k V C'.2 C'.1
      (g.trans (H.mono _ P _ (m _ le_rfl).2 k)) (dst _ (m _ le_rfl).2)
  by_cases W : ∃ i < n, d ≤ x i ∧ x i ≤ r
  · obtain ⟨i,j,u,w⟩ := W
    have J := e.shape.left _ _ j le_rfl
    have X : r < x n := lt_of_not_ge fun s => C' ⟨u.trans J.le,s⟩
    have Y := src _ (m _ j.le).2
    have T := (D.touch hreg e v k j u w Y).2
    have L0 : x 0 ≤ r := (Nat.zero_le i).eq_or_lt.elim
      (fun t => (congrArg x t).le.trans w)
      (fun t => (e.shape.left _ _ t j.le).le.trans w)
    refine mapped_suffix hreg H e m T D0 P l.le g.le X L0 ?_
      (fun _ _ _ e A B _ _ => through_head e (A.trans B.symm) (fd.trans_eq A.symm))
    intro s z sr
    rcases lt_or_ge (y s) d with s'|s'
    · have a' : s < i := by
        by_contra! t
        rcases t.eq_or_lt with rfl|t
        exacts [s'.not_ge (u.trans (e.shape.le _ z.le)),
          s'.not_ge ((u.trans (e.shape.le _ j.le)).trans (e.shape.right _ _ t z.le).le)]
      exact U.limit.prior e v j (u.trans (e.shape.le _ j.le)) (Y.trans B.high) a' s'
    have l' := src _ (m _ z.le).2
    exact (D.touch hreg e v k z (U.limit.floor e v z s' (l'.trans B.high)) sr l').1
  push Not at W
  have J (z) (m : z ∈ F) (h : z ≤ r → z < d) : f z = restoreThrough r f z := by
    by_cases g : z ≤ r
    · exact (H.fix _ m (h g)).trans (show restoreThrough r f z = z from if_pos g).symm
    exact (show restoreThrough r f z = f z from if_neg g).symm
  refine (H.keep _ _ _ e m).congr ?_ ?_
  · intro i j
    refine J _ (m _ j).1 ?_
    intro h
    rcases j.eq_or_lt with rfl|j
    exacts [lt_of_not_ge fun t => C' ⟨t,h⟩,lt_of_not_ge fun t => h.not_gt (W _ j t)]
  intro i j
  refine J _ (m _ j).2 ?_
  intro h
  have j' := j.lt_of_ne fun s' => k.not_ge (s' ▸ h)
  exact lt_of_not_ge fun t => ((e.shape.le _ j).trans h).not_gt
    (W _ j' (U.limit.floor e v j' t ((src _ (m _ j).2).trans B.high)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TestedEndBand.terminal
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TestedEndBand.restore
