import LogicUnity.CrossRepo.JointPinsClosureRootRowGuard

/-!
# From the row test at a nonmoving start to a region and a quiet interval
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


variable {u w v : Ω} {P : Ω → Ω → Prop}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
variable (U : QuietObstruction q d t δ) (D : RowGuard d j t δ)
include U D hreg

theorem RowGuard.region (g : d < j) (N : ¬AnyMotion (o) d j)
    (G : j < l) (R : IsGreatest {z | Reach j z} l) (B : l ≤ t)
    (L : l < c) (Y : c ≤ δ) (W : ∀ z < c, ∀ b < z, b ≤ l) : Region j l c := by
  have T : Reach j l := R.1
  have A := D.control hreg U g N T B
  have K (n) (x y : ℕ → Ω) (e : E n x y) (v : y n < c)
      (i) (s : i < n) (h : j ≤ y i) : FixThrough j n x y := by
    have H := e.shape.right _ _ s le_rfl
    have Q := W _ v _ H
    obtain ⟨M,Z⟩ := D.unconditional hreg U g N e (v.trans_le Y) s h
      (Q.trans B) (T.lower h Q)
    exact A.at_edge e (h.trans_lt H) (W _ v) M Z
  refine ⟨G,L,R,fun _ _ _ e v _ s _ _ => W _ v _ (e.shape.right _ _ s le_rfl),
    fun _ _ _ e v _ s h _ => K _ _ _ e v _ s h,∅,by simp,?_⟩
  intro n x y e v b p h
  exact exterior_of_fix hreg ((botElem_le hreg _).trans_lt g) R e b p h (K _ _ _ e v)

theorem RowGuard.full (J : LeastObstructionBound δ)
    (g : d < j) (N : ¬AnyMotion (o) d j) (G : j < t) (R : Reach j t) :
    Region j t δ := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder t
  have L := (finite_end_bound hreg U J).2 _ H
  have T : IsGreatest {z | Reach j z} t :=
    ⟨R,fun _ Y => U.base.top.2 (reach_trans
      (Reach.lower U.base.top.1 (U.limit.1.trans g).le G.le) Y)⟩
  exact D.region hreg U g N G T le_rfl U.base.bound le_rfl
    fun _ v _ b => H.le_of_lt (b.trans_le (L.le_of_lt v))

theorem RowGuard.quiet (J : LeastObstructionBound δ)
    (g : d < j) (N : ¬AnyMotion (o) d j)
    (R : IsGreatest {z | Reach j z} l) (X : l < t)
    (e : E n x y) (V : y n < δ) (s : i < n) (b : j ≤ x i) (w : y i ≤ l)
    (h : l < y n) : x i = y i := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine (e.shape.le _ s.le).eq_or_lt.resolve_right fun m => ?_
  have M := descend hreg e (reach_refl _) s (e.shape.right _ _ s le_rfl) m
  have Y := b.trans m.le
  obtain ⟨A,L⟩ := D.unconditional hreg U g N M.2 V (i:=1) (by decide) Y
    (w.trans X.le) (Reach.lower R.1 Y w)
  have u := b.lt_of_ne fun eq => m.ne (L 1 (by decide) eq.ge)
  obtain ⟨r,P⟩ := exists_covBy_of_noMaxOrder l
  obtain ⟨c,K⟩ := exists_covBy_of_noMaxOrder r
  have Q := cut_motion M P h b w R A
  have Z := D.region hreg U g N ((u.trans m).trans_le w) R X.le (P.lt.trans K.lt)
    (le_of_not_gt (K.2 (U.room X.le P)))
    (fun _ v _ b => P.le_of_lt (b.trans_le (K.le_of_lt v)))
  exact (finite_end_bound hreg U J).1 _ _ X j ⟨Z,fun F =>
    m.ne (F _ _ _ Q.2 P.lt K.lt 1 (by decide) u (m.le.trans w))⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RowGuard.region
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RowGuard.full
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RowGuard.quiet
