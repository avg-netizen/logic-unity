import LogicUnity.CrossRepo.JointPinsClosureAfterFailure

/-!
# An increasing sequence of first failures inside a single proposed gap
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

def SomeBound (a v : Ω) := ∃ n, AfterBound n a v

theorem passable_some : Passable SomeBound d t δ ↔ ∃ n, Passable (AfterBound n) d t δ := by
  constructor
  · rintro ⟨a,r,R,H|⟨n,Q⟩⟩
    exacts [⟨0,_,_,R,.inl H⟩,⟨n,_,_,R,.inr Q⟩]
  rintro ⟨n,a,r,R,H⟩
  exact ⟨_,_,R,H.imp_right fun Q => ⟨n,Q⟩⟩

structure AfterTower (q d t δ : Ω) (f : ℕ → Ω) : Prop where
  least : LeastObstructionBound δ
  stuck : QuietObstruction q d t δ
  prior : PriorPassages SomeBound q d t δ
  failed : ¬Passable SomeBound d t δ
  rows : ∀ n, AfterFailure n q (f n) t δ
  strict : StrictMono f
  below : ∀ n, f n < d

theorem after_tower_in_gap (gap : S < C) :
    ∃ q d t δ f, δ ≤ S ∧ AfterTower q d t δ f := by
  classical
  obtain ⟨q,d₀,t,_,δ,_,_,h,J,_,V⟩ := least_end_in_gap hreg gap
  have X : Mixed q t δ := ⟨V.base,fun D =>
    V.moving (fun _ _ _ e h v _ j g => D _ _ _ e h v _ j (V.limit.1.trans g))⟩
  obtain ⟨_,_,_,_,e,s,v,j,g,l,u⟩ := X.witness
  obtain ⟨d,U,_,K,N⟩ := V.minimal.first_unpassed hreg V.base SomeBound e s v j g l u
  have H (n) : ∃ z, AfterFailure n q z t δ := by
    obtain ⟨z,A,_,P,Q⟩ := V.minimal.first_unpassed hreg V.base (AfterBound n) e s v j g l u
    exact ⟨_,A,P,Q⟩
  choose f T using H
  have R := (U.limit.reach hreg U.lt.le).2
  have B (n) : f n < d := by
    have F := T n
    rcases lt_trichotomy (f n) d with k|k|k
    · exact k
    · exact (N (passable_some.mpr ⟨_,k ▸ F.next hreg J⟩)).elim
    obtain ⟨_,_,_,A,P,_⟩ := F.prior _ U.limit.1.le k R
    exact (N (passable_some.mpr ⟨n,_,_,A,P⟩)).elim
  exact ⟨_,_,_,_,_,h,J,U,K,N,T,fun m n g => (T m).less hreg J (T n) g,B⟩

variable {g : ℕ → Ω}

theorem AfterTower.spaces (T : AfterTower q d t δ g) (n : ℕ) :
    ∃ a p b r u w, CappedEnd hreg q (g n) a p t t δ b r u w w ∧
      Passage (g n) a w t δ ∧ AfterBound (n+1) a w ∧
      w < g (n+1) ∧ ¬Passable (AfterBound n) (g n) t δ := by
  have F := T.rows n
  obtain ⟨a,p,b,r,u,w,_,_,_,_,D,J,L,_⟩ := F.exact hreg T.least
  obtain ⟨_,_,_,V,_,W,_,k⟩ := (T.rows (n+1)).prior _ F.stuck.limit.1.le
    (T.strict (Nat.lt_succ_self _)) (F.stuck.limit.reach hreg F.stuck.lt.le).2
  have l := V.motion_bound hreg D.base.motion J.restart.upper
  exact ⟨_,_,_,_,_,_,D,J,L,l.trans_lt (W.past.trans k),F.failed⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.passable_some
#print axioms LogicUnity.CrossRepo.JointPinsClosure.after_tower_in_gap
#print axioms LogicUnity.CrossRepo.JointPinsClosure.AfterTower.spaces
