import LogicUnity.CrossRepo.JointPinsClosureRootControl

/-!
# Restoring all parameters through a protected point by induction on the roof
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

variable (D : RootControl j k l)
include D

theorem RootControl.fix_with (e : E n x y) (h : k < y n)
    (L : ∀ z < y n, z ≤ l) (T : ThroughBelow j k (y n))
    (M : Marked (Response n x y E E) (y n) j j) (Z : ∀ i ≤ n, x i ≤ k → x i = y i) :
    FixThrough k n x y := by
  classical
  obtain ⟨A,B,M⟩ := M
  have W := lt_of_not_ge fun p => h.not_ge ((Z _ le_rfl p).symm.le.trans p)
  intro F low
  let G := {j,k} ∪ (A ∪ F)
  have J : j ∈ G := by simp [G]
  have K : k ∈ G := by simp [G]
  have I : F ⊆ G := fun _ m => by simp [G,m]
  have U (z) (m : z ∈ G) : z < y n := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl)|m|m
    exacts [D.finite.le.trans_lt h,h,B _ m,low _ m]
  obtain ⟨f,P⟩ := e.respond G U
  have Q : PosCopy (x n) (x 0) G f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have Y := M _ _ P (fun _ m => by simp [G,m])
  have R := D.raise P.mono J K Y
  refine ⟨restoreThrough k f,⟨fun _ m _ p => restore_order P.mono K R _ (I m) _ (I p),
    ?_,?_,?_,?_⟩,fun _ _ v => if_pos v⟩
  · intro z m p
    by_cases X : z ≤ k
    · exact if_pos X
    exact (show restoreThrough k f z = f z from if_neg X).trans (P.fix _ (I m) p)
  · intro z a p
    by_cases X : y z ≤ k
    · have c := Z _ a ((e.shape.le _ a).trans X)
      exact (show restoreThrough k f (y z) = y z from if_pos X).trans c.symm
    exact (show restoreThrough k f (y z) = f (y z) from if_neg X).trans (P.pin _ a (I p))
  · intro z m
    rcases le_or_gt z k with X|X
    · exact (show restoreThrough k f z = z from if_pos X).trans_lt (X.trans_lt W)
    exact (show restoreThrough k f z = f z from if_neg X.not_ge).trans_lt (P.bound _ (I m))
  intro m x' y' E a
  have p := I (a _ le_rfl).2
  have B' := (P.bound _ p).trans_le (e.shape.le _ le_rfl)
  exact D.keep E (fun _ r => ⟨I (a _ r).1,I (a _ r).2⟩) Q J K Y
    (L _ (U _ p)) (L _ B') B' T

theorem RootControl.fix_at (t : Ω) (L : t ≤ l) :
    ∀ ⦃n : ℕ⦄ ⦃x y : ℕ → Ω⦄ ⦃i : ℕ⦄, E n x y → k < y n → y n = t →
      i < n → j ≤ y i → FixThrough k n x y := by
  classical
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    have T : ThroughBelow j k t := by
      intro n x y i e h v s g
      exact ih (y n) v (v.le.trans L) e h rfl s g
    intro n x y i e h b s g
    have V := b.le.trans L
    obtain ⟨M,Z⟩ := D.row e h V s g
    subst t
    exact D.fix_with e h (fun _ g => g.le.trans V) T M Z

theorem RootControl.fix (e : E n x y) (h : k < y n) (v : y n ≤ l)
    (s : i < n) (g : j ≤ y i) : FixThrough k n x y :=
  D.fix_at _ v e h rfl s g

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.fix_with
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.fix_at
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootControl.fix
