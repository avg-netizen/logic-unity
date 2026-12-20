import LogicUnity.CrossRepo.JointPinsClosureProperEnd

/-!
# Reach and motion at the supremum of the response cuts

The unrestricted restoration works on every supported row
below the ambient bound. Hence at this supremum the old parameter
and the full fixed prefix yield exactly the same reach.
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

variable {δ : Ω}

theorem ProperEnd.hold (L : ProperEnd (o) d a t δ) (e : E n x y)
    (k : a ≤ y n) (v : y n < δ) (j : i < n)
    (g : d ≤ x i) (l : x i < a) (M : Marked (Response n x y E E) (y n) d d) :
    x i = y i ∧ FixThrough d n x y := by
  obtain ⟨b,h,w,B⟩ := L.below _ l
  exact B.hold _ _ _ e (w.trans_le k) v _ j g h.le M

theorem ProperEnd.liftable (L : ProperEnd (o) d a t δ)
    (U : RestartObstruction q d t δ) : LiftableRoof d a := by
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
    rcases m.eq_or_lt with rfl|m
    · rcases (e.shape.le _ le_rfl).eq_or_lt with e'|e'
      · exact e'
      have X := V _ j g
      have T := (L.hold hreg e Y.ge k j X ((e.shape.le _ j.le).trans_lt (l _ j)) M).2
      obtain ⟨r,u,z,A⟩ := L.below _ (e'.trans_eq Y)
      exact ((z.trans_eq Y.symm).not_ge (A.level.blocks
        (T.age e (X.trans_lt (e.shape.left _ _ j le_rfl))) u.le)).elim
    rcases lt_or_ge (y s) d with z|z
    · have s' : s < i := by
        by_contra! v
        rcases v.eq_or_lt with rfl|v
        exacts [z.not_ge g,z.not_ge (g.trans (e.shape.right _ _ v m.le).le)]
      exact U.limit.prior e k j g ((l _ j).trans L.bound).le s' z
    exact (L.hold hreg e Y.ge k m (V _ m z) ((e.shape.le _ m.le).trans_lt (l _ m)) M).1
  intro z g v R
  obtain ⟨b,k,m,A⟩ := L.below _ v
  exact m.not_ge (A.level.blocks (R.param g) k.le)

theorem ProperEnd.motion (L : ProperEnd (o) d a t δ) (U : RestartObstruction q d t δ)
    (w : a ⋖ p) : Motion (o) p d a := by
  refine (L.liftable hreg U).motion hreg U L.bound.le w ?_
  intro z k
  obtain ⟨b,g,_,A⟩ := L.below _ k
  obtain ⟨r,j,l,M⟩ := A.later hreg U
  exact ⟨_,g.trans j,l,M⟩

theorem ProperEnd.recurrent (L : ProperEnd (o) d a t δ) (U : RestartObstruction q d t δ) :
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

theorem ProperEnd.transfer (L : ProperEnd (o) d a t δ)
    (U : RestartObstruction q d t δ) (R : Age d a c) (v : c < δ) : Reach a c := by
  classical
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => R.le⟩,?_⟩
  intro F low
  let G := insert d (F.filter (· < a))
  have m : G.Nonempty := Finset.insert_nonempty _ _
  have k : G.max' m < a := (Finset.mem_insert.mp (G.max'_mem m)).elim
    (fun e => e.trans_lt L.lt) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨b,g,l,B⟩ := L.below _ k
  have T := through_head (e:=R) (b:=d) rfl le_rfl
  obtain ⟨f,H,Z⟩ := B.promote hreg U.toTowerBoundary
    (B.restore hreg U (R.le.trans v.le)) R v l T F low
  refine ⟨f,H.mono,?_,?_,H.bound,H.keep⟩
  · intro z m h
    exact Z _ m ((G.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨m,h⟩))).trans g.le)
  intro i j z
  exact (lt_irrefl c (low _ z)).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperEnd.motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperEnd.transfer
