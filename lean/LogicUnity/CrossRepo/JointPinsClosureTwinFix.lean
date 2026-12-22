import LogicUnity.CrossRepo.JointPinsClosureTwinResponse

/-!
# Restoring every shorter row through the immediate successor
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

variable (U : QuietObstruction q d t δ) (D : TwinGuard (botElem hreg) d b j k l t δ)
include hreg U D

theorem TwinGuard.fix_with (e : E n x y) (h : k < y n) (V : y n ≤ l) (s : i < n)
    (g : j ≤ y i) (M : Marked (Response n x y E E) (y n) d d)
    (N : Marked (Response n x y E E) (y n) b b)
    (A : RootPin b k n x) (T : TwinFix d b j k (y n)) : FixThrough k n x y := by
  classical
  have Z := (D.row e V s g M N).2
  have W := lt_of_not_ge fun p => h.not_ge ((Z _ le_rfl p).symm.le.trans p)
  have X : x 0 ≤ k := by
    obtain ⟨r,p,_,w⟩ := A
    exact (Nat.zero_le r).eq_or_lt.elim (fun z => (congrArg x z).le.trans w)
      (fun z => (e.shape.left _ _ z p.le).le.trans w)
  intro F low
  let G := {d,b,k} ∪ F
  have I : F ⊆ G := Finset.subset_union_right
  have K : k ∈ G := by simp [G]
  have S' (z) (m : z ∈ G) : z < y n := by
    have b' := D.pin.lt.trans (D.step.lt.trans h)
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl)|m
    exacts [D.pin.low.trans b',b',h,low _ m]
  obtain ⟨f,P,Y,R,J⟩ := D.response hreg U e h V s g M N A S'
  refine ⟨restoreThrough k f,⟨fun _ m _ p => restore_order P.mono K R _ (I m) _ (I p),
    fun _ _ v => if_pos (v.le.trans X),?_,?_,?_⟩,fun _ _ v => if_pos v⟩
  · intro z a p
    by_cases X : y z ≤ k
    · have c := Z _ a ((e.shape.le _ a).trans X)
      exact (show restoreThrough k f (y z) = y z from if_pos X).trans c.symm
    exact (show restoreThrough k f (y z) = f (y z) from if_neg X).trans (J _ a (I p) (lt_of_not_ge X))
  · intro z m
    rcases le_or_gt z k with X|X
    · exact (show restoreThrough k f z = z from if_pos X).trans_lt (X.trans_lt W)
    exact (show restoreThrough k f z = f z from if_neg X.not_ge).trans_lt (P.bound _ (I m))
  intro m x' y' E a
  have q' := I (a _ le_rfl).2
  have b' := (P.bound _ q').le.trans ((e.shape.le _ le_rfl).trans V)
  exact D.keep hreg U E (fun _ r => ⟨I (a _ r).1,I (a _ r).2⟩) P
    (by simp [G]) (by simp [G]) Y K R ((S' _ q').le.trans V) b' (S' _ q') T

theorem TwinGuard.fix_below (c : Ω) (L : ∀ z < c, z ≤ l) : TwinFix d b j k c := by
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro n x y i e h v s g M N A
    exact D.fix_with hreg U e h (L _ v) s g M N A
      (ih _ v (fun _ z => L _ (z.trans v)))

theorem TwinGuard.lower_marked
    (e : E n x y) (m : On F n x y) (P : PosCopy s' b F f)
    (V : y n ≤ l) (s : i < n) (g : j ≤ y i)
    (M : Marked (Response n x y E E) (y n) d d)
    (N : Marked (Response n x y E E) (y n) b b)
    (K : u ∈ F) (H : u ≤ f u) (L : u < j) :
    E n (restoreThrough u f ∘ x) (restoreThrough u f ∘ y) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have T := (D.row e V s g M N).2
  rcases le_or_gt (y n) k with a|a
  · have E' : ∀ z ≤ n, x z = y z := by
      intro z p
      have Y := p.eq_or_lt.elim (fun q => (congrArg y q).le.trans a)
        (fun q => (e.shape.right _ _ q le_rfl).le.trans a)
      exact T z p ((e.shape.le _ p).trans Y)
    exact (E.refl (image_shape e.shape (restore_order P.mono K H) m).left).congr
      (fun _ _ => rfl) (fun _ p => congrArg _ (E' _ p))
  have Y := L.le.trans D.step.le
  refine keep_root_pin hreg e m P K H (Y.trans_lt a) (fun _ p w => T _ p (w.trans Y)) ?_
  rintro ⟨z,p,X,Z⟩
  obtain ⟨w,C'⟩ := exists_covBy_of_noMaxOrder l
  exact (D.fix_below hreg U w (fun _ b => C'.le_of_lt b) e a (V.trans_lt C'.lt)
    s g M N ⟨z,p,X,Z.trans Y⟩).smaller Y

#print axioms TwinGuard.fix_with
#print axioms TwinGuard.fix_below
#print axioms TwinGuard.lower_marked

end LogicUnity.CrossRepo.JointPinsClosure
