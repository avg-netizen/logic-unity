import LogicUnity.CrossRepo.JointPinsClosureWideEdge

/-!
# Preservation when responses certify the lower part of a row

If a proper output lies in the interval, a mark supplies
fixed responses on the original row. Otherwise only the
terminal transport and unchanged entries remain.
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

variable {δ : Ω}

theorem WideCopy.untouched (P : WideCopy (o) q d b t δ a F f)
    (U : TowerBoundary q d t δ) (l : d ≤ b) (u : b ≤ t) (L : PrefixLevel d b)
    (e : E n x y) (m : On F n x y) (k : b < y n)
    (N : ∀ i < n, d ≤ x i → b < x i) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  have v := P.src _ (m _ le_rfl).2
  by_cases C' : d ≤ x n ∧ x n ≤ b
  · refine P.last hreg U l u L e m k ?_
    rcases le_or_gt (y n) t with Y|Y
    · intro i j
      exact lt_of_not_ge fun g => (N _ j (U.limit.floor e v j g
        ((e.shape.right _ _ j le_rfl).le.trans Y))).not_ge
        ((e.shape.left _ _ j le_rfl).le.trans C'.2)
    obtain ⟨A,J,_⟩ := P.out
    have O := J.2 _ _ _ e v (U.limit.1.trans_le C'.1) (C'.2.trans u) Y
    exact fun _ j => (O.2.1 _ j).trans U.limit.1
  have J (z) (p : z ∈ F) (h : z ≤ b → z < d) : f z = restoreThrough b f z := by
    by_cases g : z ≤ b
    · exact (P.copy.fix _ p (h g)).trans (show restoreThrough b f z = z from if_pos g).symm
    exact (show restoreThrough b f z = f z from if_neg g).symm
  refine (P.copy.keep _ _ _ e m).congr ?_ ?_
  · intro i j
    refine J _ (m _ j).1 ?_
    intro h
    rcases j.eq_or_lt with rfl|j
    exacts [lt_of_not_ge fun t => C' ⟨t,h⟩,lt_of_not_ge fun t => h.not_gt (N _ j t)]
  intro i j
  refine J _ (m _ j).2 ?_
  intro h
  have j' := j.lt_of_ne fun r => k.not_ge (r ▸ h)
  exact lt_of_not_ge fun t =>
    ((e.shape.le _ j).trans h).not_gt (N _ j' (U.limit.floor e v j' t (h.trans u)))

theorem WideCopy.marked (P : WideCopy (o) q d b t δ a F f)
    (U : TowerBoundary q d t δ) (B : ProperCut (o) d b t δ)
    (e : E n x y) (m : On F n x y) (k : b < y n)
    (j : i < n) (g : d ≤ x i) (h : x i ≤ b)
    (M : Marked (Response n x y E E) (y n) d d)
    (I : ∀ m X Y, E m X Y → X 0 = f d → Y 0 = f d →
      b < X m → X m < a → Y m < a → FixThrough b m X Y) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  have v := P.src _ (m _ le_rfl).2
  have Y := U.base.proper _ _ _ e v _ j (U.limit.1.le.trans g) (h.trans B.high)
  have T := (B.hold _ _ _ e k v _ j g h M).2
  have X := g.trans_lt (e.shape.left _ _ j le_rfl)
  have A : b < x n := lt_of_not_ge fun l => k.not_ge (B.level.blocks (T.age e X) l)
  have D (s) (l : s < n) (k' : x s ≤ b) : x s = y s := by
    rcases lt_or_ge (x s) d with p|p
    · have r : s < i := by
        by_contra! r
        rcases r.eq_or_lt with rfl|r
        exacts [p.not_ge g,p.not_ge (g.trans (e.shape.left _ _ r l.le).le)]
      have z := (e.shape.right _ _ r j.le).le.trans Y
      exact U.limit.prior e v j (g.trans (e.shape.le _ j.le)) Y r
        (lt_of_not_ge fun m => p.not_ge (U.limit.floor e v l m z))
    exact (B.hold _ _ _ e k v _ l p k' M).1
  have L0 : x 0 ≤ b := (Nat.zero_le i).eq_or_lt.elim
    (fun t => (congrArg x t).le.trans h)
    (fun t => (e.shape.left _ _ t j.le).le.trans h)
  refine mapped_suffix hreg P.copy e m T P.start P.cut B.low.le P.raised A L0 D ?_
  intro r X Y W x' y' X' Y'
  exact I _ _ _ W x' y' ((P.raised.trans_lt
    (P.copy.mono _ P.cut _ (m _ le_rfl).1 A)).trans_eq X'.symm)
    (X'.trans_lt (P.copy.bound _ (m _ le_rfl).1))
    (Y'.trans_lt (P.copy.bound _ (m _ le_rfl).2))

theorem WideCopy.keep (P : WideCopy (o) q d b t δ a F f)
    (U : RestartObstruction q d t δ) (B : ProperCut (o) d b t δ)
    (I : ∀ m X Y, E m X Y → X 0 = f d → Y 0 = f d →
      b < X m → X m < a → Y m < a → FixThrough b m X Y)
    (N : f d = d ∨ ∀ r, b < r → r ≤ t → ¬AnyMotion (o) d r) :
    PosCopy a b F (restoreThrough b f) := by
  have h := P.raised.trans_lt (P.copy.bound _ P.cut)
  refine ⟨restore_order P.copy.mono P.cut P.raised,fun _ _ l => if_pos l.le,?_,?_⟩
  · intro z m
    rcases le_or_gt z b with l|l
    · exact (show restoreThrough b f z = z from if_pos l).trans_lt (l.trans_lt h)
    exact (show restoreThrough b f z = f z from if_neg l.not_ge).trans_lt
      (P.copy.bound _ m)
  intro n x y e m
  rcases le_or_gt (y n) b with l|l
  · have Y (i) (j : i ≤ n) : y i ≤ b := j.eq_or_lt.elim
      (fun k => (congrArg y k).le.trans l) (fun k => (e.shape.right _ _ k le_rfl).le.trans l)
    exact e.congr (fun _ j => (show restoreThrough b f _ = _ from
      if_pos ((e.shape.le _ j).trans (Y _ j))).symm)
      (fun _ j => (show restoreThrough b f _ = _ from if_pos (Y _ j)).symm)
  by_cases J : ∃ i < n, d ≤ x i ∧ x i ≤ b
  · obtain ⟨i,j,g,z⟩ := J
    by_cases M : Marked (Response n x y E E) (y n) d d
    · exact P.marked hreg U.toTowerBoundary B e m l j g z M I
    have Y := U.base.proper _ _ _ e (P.src _ (m _ le_rfl).2) _ j (U.limit.1.le.trans g)
      (z.trans B.high)
    rcases N with r|r
    · exact P.exceptional hreg r U B.low B.still e m l j (g.trans (e.shape.le _ j.le)) Y M
    have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
      ((U.limit.reach hreg U.lt.le).2.lower g (z.trans B.high))
    obtain ⟨w,V⟩ := (W.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_left M
    have b' := (w.le_of_lt l).lt_of_ne fun h => B.still ⟨_,h.symm ▸ V⟩
    exact (r _ b' Y ⟨_,V⟩).elim
  push Not at J
  exact P.untouched hreg U.toTowerBoundary B.low.le B.high B.level e m l J

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.WideCopy.keep
