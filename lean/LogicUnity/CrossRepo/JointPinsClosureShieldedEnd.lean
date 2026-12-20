import LogicUnity.CrossRepo.JointPinsClosureShieldedRepair

/-!
# The prefix level itself blocks a displaced start from reaching past the cutoff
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

theorem ProperBand.level_guard (B : ProperBand (o) d a p c t δ)
    (I' : InputGuard d a u w c)
    (M : Motion (o) p d a) (N : Motion (o) w d u)
    (G : a < u) (k : u ≤ c) (l : w ≤ j) (L : PrefixLevel a j) :
    EndGuard d a u c j (ReachesPast j) := by
  classical
  obtain ⟨C',E,Y⟩ := I'
  let W : Finset Ω := {o,d,a,u,w} ∪ C'
  have t := N.hi.le.trans l
  refine ⟨W,?_,?_⟩
  · intro z h
    simp only [W,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with (rfl|rfl|rfl|rfl|rfl)|m
    exacts [botElem_le hreg _,N.1.le.trans t,G.le.trans t,t,l,(E _ m).trans l]
  intro F I s f H V
  have X : d ∈ F := I (by simp [W])
  have A : a ∈ F := I (by simp [W])
  have Z : u ∈ F := I (by simp [W])
  have T (h : a < f a) := by
    have fu : f u ≤ c := V.elim (fun g =>
      B.top.2 (JointPinsCoreHardWalls.reach_trans (Reach.lower B.top.1 h.le g)
        (show Reach (f a) (f u) from H.keep _ _ _
          (Reach.lower B.top.1 G.le k) (fun _ _ => ⟨A,Z⟩)))) id
    exact Y _ (fun _ i => I (by simp [W,i])) _ _ H fu
  refine ⟨fun e => le_of_not_gt fun g => g.not_ge ((T g).1 e),?_⟩
  rintro g ⟨z,p,R⟩
  have h := g.lt_of_ne (Ne.symm (T (g.trans_lt (H.mono _ X _ A M.1))).2)
  exact lt_of_not_ge (fun s => p.not_ge (L.blocks (R.param h) s))

theorem ProperBand.shielded_end (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : UniqueInputs hreg d a c)
    (J : LeastObstructionBound δ)
    (M : Motion (o) p d a) (N : Motion (o) w d u)
    (G : a < u) (k : u ≤ c)
    (last : ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ u)
    (l : w ≤ j) (H : j ≤ t) (Z : c < j → u = c ∧ w = j)
    (L : ShieldedLevel d a δ j) : c = t ∧ Passage d a j t δ := by
  have T : PreparedEnd hreg q d a p c t δ u w j :=
    ⟨B,U,J,M,G,U.immediate hreg N,N,last,l,H,Z,L.level,
      B.level_guard hreg (B.unique_final hreg U M K N G k last) M N G k l L.level,fun e h v i => L.hold e h v i⟩
  exact T.total hreg

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.level_guard
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.shielded_end
