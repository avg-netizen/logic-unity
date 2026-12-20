import LogicUnity.CrossRepo.JointPinsClosureClip

/-!
# Supremum of the cuts testing the interval above a common start

At a restart obstruction these cuts have no greatest member.
Their supremum is still below the common reach endpoint. At
its own roof any row with a proper upper input is the identity.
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



variable {r : Ω}

structure CutEnd (d a t : Ω) : Prop where
  lt : d < a
  bound : a < t
  below : ∀ z < a, ∃ b, z < b ∧ b < a ∧ StrongCut d b
  upper : ∀ b, StrongCut d b → b ≤ t → b < a

theorem RestartObstruction.cut_end (U : RestartObstruction q d t S) :
    ∃ a, CutEnd d a t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let B := {z | ∀ b, StrongCut d b → b ≤ t → b ≤ z}
  have T : t ∈ B := fun _ _ h => h
  obtain ⟨a,G,M⟩ := (@wellFounded_lt Ω _ _).has_min B ⟨t,T⟩
  have h := le_of_not_gt (M _ T)
  have strict (b) (A : StrongCut d b) (k : b ≤ t) : b < a := by
    obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder b
    exact w.lt.trans_le (G p (A.next w) (le_of_not_gt (w.2 (U.high hreg A k))))
  have cofinal (z) (m : z < a) : ∃ b, z < b ∧ b < a ∧ StrongCut d b := by
    have N : ¬∀ b, StrongCut d b → b ≤ t → b ≤ z := fun u => M _ u m
    push Not at N
    obtain ⟨b,A,k,u⟩ := N
    exact ⟨_,u,strict b A k,A⟩
  refine ⟨a,strict _ (StrongCut.self d) U.lt.le,h.lt_of_ne ?_,cofinal,strict⟩
  rintro rfl
  have A : StrongCut d a := by
    refine ⟨U.lt.le,?_⟩
    intro z k l
    rcases l.eq_or_lt with rfl|l
    · exact U.test hreg
    obtain ⟨b,g,u,H⟩ := cofinal z l
    exact (H.2 _ k g.le).raise u.le
  exact (lt_irrefl _) (strict _ A le_rfl)

theorem CutEnd.test (L : CutEnd d a t) (k : d ≤ r) (m : r < a) :
    RaisedTest d r a := by
  obtain ⟨b,g,u,H⟩ := L.below _ m
  exact (H.2 _ k g.le).raise u.le

theorem CutEnd.critical (L : CutEnd d a t) (w : a ⋖ p) : ¬RaisedTest d a p := by
  intro J
  have A : StrongCut d p := by
    refine ⟨L.lt.le.trans w.le,?_⟩
    intro z k l
    rcases l.eq_or_lt with rfl|l
    · exact J.next w
    rcases (w.le_of_lt l).eq_or_lt with rfl|l
    · exact J
    exact (L.test k l).raise w.le
  exact w.lt.asymm (L.upper _ A (le_of_not_gt (w.2 L.bound)))

theorem CutEnd.liftable (L : CutEnd d a t) (U : RestartObstruction q d t S) :
    LiftableRoof d a := by
  refine ⟨L.lt,?_,?_⟩
  · intro n x y e Y i j g
    have l (s) (w : s < n) := (e.shape.right _ _ w le_rfl).trans_eq Y
    have k := Y.trans_lt (L.bound.trans U.base.bound)
    have V (s) (w : s < n) (h : d ≤ y s) :=
      U.limit.floor e k w h ((l _ w).trans L.bound).le
    have G := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
      ((U.limit.reach hreg U.lt.le).2.lower (V _ j g)
        ((e.shape.le _ j.le).trans ((l _ j).trans L.bound).le))
    obtain ⟨b,f,h,_⟩ := L.below _ (l _ j)
    have M := G.interior hreg (U.limit.rigid hreg U.lt U.base.bound) f
      (h.trans_eq Y.symm)
    intro s m
    rcases lt_or_ge (y s) d with z|z
    · have s' : s < i := by
        by_contra! v
        rcases v.eq_or_lt with rfl|v
        exacts [z.not_ge g,z.not_ge (g.trans (e.shape.right _ _ v m).le)]
      exact U.limit.prior e k j g ((l _ j).trans L.bound).le s' z
    rcases (e.shape.le _ m).eq_or_lt with w|w
    · exact w
    have v : d ≤ x s := m.eq_or_lt.elim
      (fun h => (V _ j g).trans ((e.shape.left _ _ j le_rfl).le.trans_eq (congrArg x h).symm))
      (fun h => V _ h z)
    have u : y s ≤ a := m.eq_or_lt.elim
      (fun h => ((congrArg y h).trans Y).le) (fun h => (l _ h).le)
    obtain ⟨r,g',u',A⟩ := L.below _ (w.trans_le u)
    exact A.pin e (u'.trans_eq Y.symm) M m v g'.le
  intro z g v R
  obtain ⟨b,k,m,A⟩ := L.below _ v
  exact m.not_ge (A.level.blocks (R.param g) k.le)

theorem CutEnd.motion (L : CutEnd d a t) (U : RestartObstruction q d t S)
    (w : a ⋖ p) : Motion (o) p d a := by
  refine (L.liftable hreg U).motion hreg U L.bound.le w ?_
  intro z k
  obtain ⟨b,g,u,A⟩ := L.below _ k
  obtain ⟨r,j,l,M⟩ := U.later hreg A (u.trans L.bound).le
  exact ⟨_,g.trans j,l,M⟩

theorem CutEnd.recurrent (L : CutEnd d a t) (U : RestartObstruction q d t S) :
    Recurrent a := by
  classical
  intro F low
  let B := insert d F
  have m : B.Nonempty := Finset.insert_nonempty _ _
  have K : B.max' m < a := (Finset.mem_insert.mp (B.max'_mem m)).elim
    (fun e => e.trans_lt L.lt) (low _)
  obtain ⟨b,g,k,_⟩ := L.below _ K
  have D := (B.le_max' _ (Finset.mem_insert_self _ _)).trans_lt g
  refine ⟨b,k,fun _ r => (B.le_max' _ (Finset.mem_insert_of_mem r)).trans_lt g,?_⟩
  rintro n x y ⟨e,X,Y,_,i,j,u⟩
  have R := (U.limit.reach hreg U.lt.le).2.lower L.lt.le L.bound.le
  have G (s) (r : s < n) : y s < d :=
    lt_of_not_ge fun l => u.ne ((L.liftable hreg U).proper _ _ _ e Y _ r l _ j.le)
  exact shorten_terminal e (Nat.zero_lt_of_lt j) (Y.symm ▸ R)
    (L.lt.le.trans_eq X.symm) G D.le le_rfl (k.le.trans_eq Y.symm)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RestartObstruction.cut_end
#print axioms LogicUnity.CrossRepo.JointPinsClosure.CutEnd.motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.CutEnd.recurrent
