import LogicUnity.CrossRepo.JointPinsClosureSiblingMark

/-!
# Cofinal tests from two consecutive reach parents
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

/-- Only a cofinal set of predecessors needs a full guard. -/
structure GuardTail (d j t δ : Ω) : Prop where
  low : d < j
  bound : j ≤ t
  tail : ∀ z < j, ∃ b, z < b ∧ b < j ∧ Reach b j ∧ RowGuard d b t δ

theorem GuardTail.cofinal (D : GuardTail d j t δ) : ReachCofinal j j := by
  intro z h
  obtain ⟨b,g,k,T,_⟩ := D.tail _ h
  exact ⟨b,g,k,T⟩

theorem ReachParent.no_cofinal (A : ReachParent p v) : ¬ReachCofinal v v := by
  intro Q
  obtain ⟨b,g,h,T⟩ := Q _ A.lt
  exact A.gap _ g h T

theorem ReachCofinal.next_parent (Q : ReachCofinal j j) (R : Reach p j) (g : p < j) :
    ∃ v, ReachParent p v ∧ Reach v j ∧ v < j := by
  obtain ⟨v,h,X,Y⟩ := first_reaching g
  have A : ReachParent p v := ⟨h,R.lower h.le (reach_le Y),X⟩
  exact ⟨v,A,Y,(reach_le Y).lt_of_ne fun e => A.no_cofinal (e.symm ▸ Q)⟩

/-- The middle point is a child and so cannot itself support
any strict direct pin. Its child is still strictly below the limit. -/
theorem ReachCofinal.guard_tail (Q : ReachCofinal j j) (g : d < j) (B : j ≤ t)
    (H : ∀ a u v, d < a → ReachParent a u → ReachParent u v → Reach v j →
      v < j → RowGuard d v t δ) : GuardTail d j t δ := by
  refine ⟨g,B,?_⟩
  intro z b
  obtain ⟨a,h,k,R⟩ := Q _ (max_lt g b)
  obtain ⟨u,A,T,L⟩ := Q.next_parent R k
  obtain ⟨v,V,W,X⟩ := Q.next_parent T L
  exact ⟨v,((le_max_right _ _).trans_lt h).trans (A.lt.trans V.lt),X,W,
    H _ _ _ ((le_max_left _ _).trans_lt h) A V W X⟩

theorem GuardTail.before (D : GuardTail d j t δ) (e : E n x y) (V : y n < δ)
    (s : i < n) (g : j ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d) (r : m ≤ n) (h : x m < j) :
    x m = y m := by
  obtain ⟨a,b,k,W,Y⟩ := D.tail _ h
  exact (Y e V s (k.le.trans g) v (reach_trans W R) M).2 m r b.le

theorem GuardTail.floor (D : GuardTail d j t δ) (e : E n x y) (V : y n < δ)
    (s : i < n) (g : j ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d) : j ≤ x i :=
  le_of_not_gt fun h => h.not_ge (g.trans_eq (D.before e V s g v R M s.le h).symm)

/-- A finite support disallowing a strict rise below the limit
when the image of the bottom reaches the limit. -/
def SpineStop (d j : Ω) :=
  ∃ A : Finset Ω, (∀ v ∈ A, v < j) ∧ ∀ ⦃F s b f⦄, A ⊆ F → PosCopy s b F f →
    (∀ v ∈ A, f v < j) → f d < j → Reach (f d) j → f d ≤ d

theorem EarlierSiblings.spine_stop (N : EarlierSiblings (o) d j)
    (U : QuietObstruction q d t δ) (B : j ≤ t) (M : AnyMotion (o) d j)
    (Q : ReachCofinal j j) : SpineStop d j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u,g,v,H⟩ := Q _ M.choose_spec.1
  obtain ⟨w,h,l,R⟩ := Q _ v
  obtain ⟨a,A⟩ := exists_covBy_of_noMaxOrder w
  have x := (le_of_not_gt (A.2 l)).lt_of_ne fun e => Q.no_step ⟨_,e ▸ A⟩
  have Z := QuietObstruction.direct hreg U (pull_reach hreg M.choose_spec R (g.trans h) A)
    (x.le.trans B)
  refine ⟨{d,u,w,a},?_,?_⟩
  · intro p i
    simp only [Finset.mem_insert,Finset.mem_singleton] at i
    rcases i with rfl|rfl|rfl|rfl
    exacts [g.trans v,v,l,x]
  intro F s b f I P _ c T
  apply le_of_not_gt
  intro e
  have D : d ∈ F := I (by simp)
  have W : u ∈ F := I (by simp)
  have V : w ∈ F := I (by simp)
  have L := N _ c ((ChainActive.before hreg (.inr M) T e.le).resolve_left e.ne')
  have E' := L.parent (Z.map P D V (I (by simp))) (P.mono _ D _ V (g.trans h))
  exact E'.gap _ (P.mono _ D _ W g) (P.mono _ W _ V h)
    (P.keep _ _ _ (H.lower h.le l.le) (fun _ _ => ⟨W,V⟩))

#print axioms ReachCofinal.guard_tail
#print axioms GuardTail.before
#print axioms EarlierSiblings.spine_stop

end LogicUnity.CrossRepo.JointPinsClosure
